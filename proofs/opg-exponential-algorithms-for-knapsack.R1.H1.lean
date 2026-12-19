import OMAReductions.R_opg_exponential_algorithms_for_knapsack_R1

/-!
# Proof of H1 for `opg-exponential-algorithms-for-knapsack.R1`

Explicit 25-instruction word-RAM sign-normalization wrapper and relocation compiler.
Given any word-RAM program `P`, we construct `Q := signNormPrefix ++ shiftProgram 25 P`.
When `target ≥ 0`, `signNormPrefix` clears its scratch registers in 8 steps and enters `P`
unchanged. When `target < 0`, it sets the sign word of `target` to `0`, loops over all `n`
items flipping the sign word of each nonzero item in `≤ 9 * n + 16` steps, clears all
scratch registers, and enters the relocated copy of `P` in the exact initial state of the
sign-negated instance `(items.map (-·), -target)`.
-/

open OMA.S_opg_exponential_algorithms_for_knapsack

namespace OMA.P_opg_exponential_algorithms_for_knapsack_R1_H1

private def shiftInstr (offset : ℕ) : Instruction → Instruction
  | .literal dst value => .literal dst value
  | .operate op dst lhs rhs => .operate op dst lhs rhs
  | .read dst address => .read dst address
  | .write address src => .write address src
  | .jump target => .jump (offset + target)
  | .branchLt lhs rhs target => .branchLt lhs rhs (offset + target)
  | .halt answer => .halt answer

private def shiftProgram (offset : ℕ) (P : List Instruction) : List Instruction :=
  P.map (shiftInstr offset)

private def signNormPrefix : List Instruction :=
  [ .literal 1 1              -- 0: r1 := 1
  , .read 5 1                 -- 1: r5 := mem[1] (sign of target)
  , .branchLt 5 1 20          -- 2: if mem[1] < 1 (i.e. target ≥ 0), goto cleanup
  , .write 1 0                -- 3: mem[1] := 0
  , .literal 2 2              -- 4: r2 := 2
  , .read 3 0                 -- 5: r3 := mem[0] = n
  , .operate .mul 3 3 2       -- 6: r3 := 2 * n
  , .literal 4 3              -- 7: r4 := 3 (addr)
  , .operate .add 3 3 4       -- 8: r3 := 2 * n + 3 (endAddr)
  , .branchLt 4 3 11          -- 9: if addr < endAddr, goto body
  , .jump 20                  -- 10: else goto cleanup
  , .operate .add 5 4 1       -- 11: r5 := addr + 1 (absAddr)
  , .read 5 5                 -- 12: r5 := mem[absAddr]
  , .branchLt 0 5 15          -- 13: if 0 < absVal, goto flip
  , .jump 18                  -- 14: else skip flip
  , .read 5 4                 -- 15: r5 := mem[addr] (sign of item)
  , .operate .sub 5 1 5       -- 16: r5 := 1 - sign (mod 2^w)
  , .write 4 5                -- 17: mem[addr] := r5
  , .operate .add 4 4 2       -- 18: addr := addr + 2
  , .jump 9                   -- 19: goto loop header
  , .literal 1 0              -- 20: clear r1
  , .literal 2 0              -- 21: clear r2
  , .literal 3 0              -- 22: clear r3
  , .literal 4 0              -- 23: clear r4
  , .literal 5 0              -- 24: clear r5
  ]

private lemma signNormPrefix_length : signNormPrefix.length = 25 := rfl

private lemma step_relocate (pref P : List Instruction) (width : ℕ) (s : State) :
    step (pref ++ shiftProgram pref.length P) width { s with pc := pref.length + s.pc } =
      { step P width s with pc := pref.length + (step P width s).pc } := by
  unfold step
  by_cases hans : s.answer.isSome
  · simp [hans]
  · simp only [hans, Bool.false_eq_true, ↓reduceIte]
    have hget : (pref ++ shiftProgram pref.length P)[pref.length + s.pc]? =
        (P[s.pc]?).map (shiftInstr pref.length) := by
      rw [List.getElem?_append_right (Nat.le_add_right _ _)]
      simp [shiftProgram]
    rw [hget]
    cases h : P[s.pc]? with
    | none => simp
    | some ins =>
      cases ins with
      | literal dst value => simp [shiftInstr, Nat.add_assoc]
      | operate op dst lhs rhs => simp [shiftInstr, Nat.add_assoc]
      | read dst address => simp [shiftInstr, Nat.add_assoc]
      | write address src => simp [shiftInstr, Nat.add_assoc]
      | jump target => simp [shiftInstr]
      | branchLt lhs rhs target =>
        simp only [shiftInstr, Option.map_some]
        split_ifs <;> simp [Nat.add_assoc]
      | halt answer => simp [shiftInstr]

private lemma step_iter_relocate (pref P : List Instruction) (width : ℕ) (t : ℕ) (s : State) :
    (step (pref ++ shiftProgram pref.length P) width)^[t] { s with pc := pref.length + s.pc } =
      { (step P width)^[t] s with pc := pref.length + ((step P width)^[t] s).pc } := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step_relocate]
    exact ih (step P width s)

private lemma two_mul_add_four_lt_two_pow (n width : ℕ) (h : n + 4 ≤ width) :
    2 * n + 4 < 2 ^ width := by
  have h1 : 2 * n + 4 < 2 ^ (n + 4) := by
    induction n with
    | zero => decide
    | succ k ih =>
      have : 2 ^ (k + 1 + 4) = 2 * 2 ^ (k + 4) := by
        rw [show k + 1 + 4 = (k + 4) + 1 by omega, pow_succ']
      omega
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h)

private lemma flatMap_integerWords_length (items : List ℤ) :
    (items.flatMap integerWords).length = 2 * items.length := by
  induction items with
  | nil => rfl
  | cons x tl ih =>
    simp [integerWords, ih]
    omega

private lemma flatMap_integerWords_getElem?_even (items : List ℤ) (i : ℕ) (hi : i < items.length) :
    (items.flatMap integerWords)[2 * i]? = some (if items[i] < 0 then 1 else 0) := by
  induction items generalizing i with
  | nil => cases hi
  | cons x tl ih =>
    cases i with
    | zero => simp [integerWords]
    | succ j =>
      have hj : j < tl.length := Nat.lt_of_succ_lt_succ hi
      have hidx : 2 * (j + 1) = (2 * j) + 1 + 1 := by omega
      rw [hidx, List.flatMap_cons, integerWords, List.cons_append, List.cons_append,
        List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_succ]
      simpa using ih j hj

private lemma flatMap_integerWords_getElem?_odd (items : List ℤ) (i : ℕ) (hi : i < items.length) :
    (items.flatMap integerWords)[2 * i + 1]? = some (items[i]).natAbs := by
  induction items generalizing i with
  | nil => cases hi
  | cons x tl ih =>
    cases i with
    | zero => simp [integerWords]
    | succ j =>
      have hj : j < tl.length := Nat.lt_of_succ_lt_succ hi
      have hidx : 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 := by omega
      rw [hidx, List.flatMap_cons, integerWords, List.cons_append, List.cons_append,
        List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_succ]
      simpa using ih j hj

private lemma initial_words_eq (items : List ℤ) (target : ℤ) :
    [items.length] ++ integerWords target ++ items.flatMap integerWords =
      [items.length, if target < 0 then 1 else 0, target.natAbs] ++ items.flatMap integerWords := rfl

private lemma initial_mem_zero (items : List ℤ) (target : ℤ) :
    (initial items target).memory 0 = items.length := by
  simp [initial, integerWords]

private lemma initial_mem_one (items : List ℤ) (target : ℤ) :
    (initial items target).memory 1 = if target < 0 then 1 else 0 := by
  simp [initial, integerWords]

private lemma initial_mem_two (items : List ℤ) (target : ℤ) :
    (initial items target).memory 2 = target.natAbs := by
  simp [initial, integerWords]

private lemma initial_mem_item_sign (items : List ℤ) (target : ℤ) (i : ℕ) (hi : i < items.length) :
    (initial items target).memory (3 + 2 * i) = if items[i] < 0 then 1 else 0 := by
  change ([items.length] ++ integerWords target ++ items.flatMap integerWords)[3 + 2 * i]?.getD 0 = _
  rw [initial_words_eq, List.getElem?_append_right (by simp)]
  simp only [List.length_cons, List.length_nil, show 3 + 2 * i - 3 = 2 * i by omega]
  rw [flatMap_integerWords_getElem?_even items i hi]
  rfl

private lemma initial_mem_item_abs (items : List ℤ) (target : ℤ) (i : ℕ) (hi : i < items.length) :
    (initial items target).memory (4 + 2 * i) = (items[i]).natAbs := by
  change ([items.length] ++ integerWords target ++ items.flatMap integerWords)[4 + 2 * i]?.getD 0 = _
  rw [initial_words_eq, List.getElem?_append_right (by simp; omega)]
  simp only [List.length_cons, List.length_nil, show 4 + 2 * i - 3 = 2 * i + 1 by omega]
  rw [flatMap_integerWords_getElem?_odd items i hi]
  rfl

private lemma initial_mem_ge (items : List ℤ) (target : ℤ) (a : ℕ) (ha : 3 + 2 * items.length ≤ a) :
    (initial items target).memory a = 0 := by
  change ([items.length] ++ integerWords target ++ items.flatMap integerWords)[a]?.getD 0 = 0
  rw [initial_words_eq]
  have hlen : ([items.length, if target < 0 then 1 else 0, target.natAbs] ++
      items.flatMap integerWords).length ≤ a := by
    rw [List.length_append, flatMap_integerWords_length]
    simp only [List.length_cons, List.length_nil]
    omega
  rw [List.getElem?_eq_none hlen]
  rfl

private def loopMem (items : List ℤ) (target : ℤ) (k : ℕ) (a : ℕ) : ℕ :=
  if a = 1 then 0
  else if 3 ≤ a ∧ a < 3 + 2 * k ∧ (a - 3) % 2 = 0 then
    if h : (a - 3) / 2 < items.length then
      if -items[(a - 3) / 2] < 0 then 1 else 0
    else 0
  else (initial items target).memory a

private lemma loopMem_zero (items : List ℤ) (target : ℤ) :
    Function.update (initial items target).memory 1 0 = loopMem items target 0 := by
  funext a
  by_cases ha : a = 1
  · subst ha; simp [loopMem]
  · have hno : ¬ (3 ≤ a ∧ a < 3 + 2 * 0 ∧ (a - 3) % 2 = 0) := by omega
    simp [loopMem, ha, hno]

private lemma loopMem_item_sign_ge (items : List ℤ) (target : ℤ) (k : ℕ) (hk : k < items.length) :
    loopMem items target k (3 + 2 * k) = if items[k] < 0 then 1 else 0 := by
  have h1 : 3 + 2 * k ≠ 1 := by omega
  simp [loopMem, h1, initial_mem_item_sign items target k hk]

private lemma loopMem_item_abs_ge (items : List ℤ) (target : ℤ) (k : ℕ) (hk : k < items.length) :
    loopMem items target k (4 + 2 * k) = (items[k]).natAbs := by
  have h1 : 4 + 2 * k ≠ 1 := by omega
  have h2 : ¬ (4 + 2 * k < 3 + 2 * k) := by omega
  simp [loopMem, h1, h2, initial_mem_item_abs items target k hk]

private lemma loopMem_succ_update (items : List ℤ) (target : ℤ) (k : ℕ) (hk : k < items.length) :
    Function.update (loopMem items target k) (3 + 2 * k)
      (if -items[k] < 0 then 1 else 0) = loopMem items target (k + 1) := by
  funext a
  by_cases ha : a = 3 + 2 * k
  · subst ha
    have h1 : 3 + 2 * k ≠ 1 := by omega
    have hge : 3 ≤ 3 + 2 * k := by omega
    have hlt : 3 + 2 * k < 3 + 2 * (k + 1) := by omega
    simp [Function.update_self, loopMem, h1, hge, hlt, hk]
  · simp only [Function.update_of_ne ha, loopMem]
    by_cases h1 : a = 1
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      have hcond : (3 ≤ a ∧ a < 3 + 2 * k ∧ (a - 3) % 2 = 0) ↔
          (3 ≤ a ∧ a < 3 + 2 * (k + 1) ∧ (a - 3) % 2 = 0) := by omega
      simp [hcond]

private lemma loopMem_succ_zero_item (items : List ℤ) (target : ℤ) (k : ℕ) (hk : k < items.length)
    (hz : (items[k]).natAbs = 0) :
    loopMem items target k = loopMem items target (k + 1) := by
  have hitem0 : items[k] = 0 := Int.natAbs_eq_zero.mp hz
  rw [← loopMem_succ_update items target k hk]
  funext a
  by_cases ha : a = 3 + 2 * k
  · subst ha
    rw [Function.update_self, loopMem_item_sign_ge items target k hk, hitem0]
    simp
  · simp [Function.update_of_ne ha]

private lemma loopMem_end (items : List ℤ) (target : ℤ) (ht : target < 0) :
    loopMem items target items.length = (initial (items.map (-·)) (-target)).memory := by
  funext a
  by_cases ha0 : a = 0
  · subst ha0
    simp [loopMem, initial_mem_zero]
  · by_cases ha1 : a = 1
    · subst ha1
      simp [loopMem, initial_mem_one]
      omega
    · by_cases ha2 : a = 2
      · subst ha2
        simp [loopMem, initial_mem_two]
      · by_cases hlt : a < 3 + 2 * items.length
        · have ha3 : 3 ≤ a := by omega
          by_cases heven : (a - 3) % 2 = 0
          · set i := (a - 3) / 2
            have hi : i < items.length := by omega
            have ha_eq : a = 3 + 2 * i := by omega
            have hsign : (initial (items.map (-·)) (-target)).memory (3 + 2 * i) =
                if -items[i] < 0 then 1 else 0 := by
              have hi' : i < (items.map (-·)).length := by simpa using hi
              rw [initial_mem_item_sign (items.map (-·)) (-target) i hi']
              simp
            rw [ha_eq, hsign]
            have h1 : 3 + 2 * i ≠ 1 := by omega
            have hlt' : 3 + 2 * i < 3 + 2 * items.length := by omega
            simp [loopMem, h1, hlt', hi]
          · set i := (a - 4) / 2
            have hi : i < items.length := by omega
            have ha_eq : a = 4 + 2 * i := by omega
            have habs : (initial (items.map (-·)) (-target)).memory (4 + 2 * i) =
                (items[i]).natAbs := by
              have hi' : i < (items.map (-·)).length := by simpa using hi
              rw [initial_mem_item_abs (items.map (-·)) (-target) i hi']
              simp
            have h1 : 4 + 2 * i ≠ 1 := by omega
            have hmod : (4 + 2 * i - 3) % 2 ≠ 0 := by omega
            rw [ha_eq, habs]
            simp [loopMem, h1, hmod, initial_mem_item_abs items target i hi]
        · have hge : 3 + 2 * items.length ≤ a := by omega
          have hge' : 3 + 2 * (items.map (-·)).length ≤ a := by simpa using hge
          rw [initial_mem_ge (items.map (-·)) (-target) a hge']
          have hnotlt : ¬ (a < 3 + 2 * items.length) := by omega
          simp [loopMem, ha1, hnotlt, initial_mem_ge items target a hge]

private def loopRegs (n k : ℕ) (r : ℕ) : ℕ :=
  if r = 1 then 1
  else if r = 2 then 2
  else if r = 3 then 2 * n + 3
  else if r = 4 then 3 + 2 * k
  else 0

private lemma step_prefix_eq (P : List Instruction) (width : ℕ) (s : State)
    (hpc : s.pc < 25) (hans : s.answer = none) :
    step (signNormPrefix ++ shiftProgram 25 P) width s =
      step signNormPrefix width s := by
  unfold step
  have hget : (signNormPrefix ++ shiftProgram 25 P)[s.pc]? = signNormPrefix[s.pc]? :=
    List.getElem?_append_left (by simpa [signNormPrefix_length] using hpc)
  simp [hans, hget]

private lemma cleanup_steps (P : List Instruction) (width : ℕ)
    (regs : ℕ → ℕ) (mem : ℕ → ℕ)
    (h0 : regs 0 = 0) (hhi : ∀ r, 6 ≤ r → regs r = 0) :
    (step (signNormPrefix ++ shiftProgram 25 P) width)^[5] ⟨20, regs, mem, none⟩ =
      ⟨25, fun _ => 0, mem, none⟩ := by
  let Q := signNormPrefix ++ shiftProgram 25 P
  have hstep : ∀ (pc : ℕ) (r : ℕ → ℕ), pc < 25 →
      step Q width ⟨pc, r, mem, none⟩ = step signNormPrefix width ⟨pc, r, mem, none⟩ :=
    fun pc r hpc => step_prefix_eq P width ⟨pc, r, mem, none⟩ hpc rfl
  have hg20 : signNormPrefix[20]? = some (.literal 1 0) := rfl
  have hg21 : signNormPrefix[21]? = some (.literal 2 0) := rfl
  have hg22 : signNormPrefix[22]? = some (.literal 3 0) := rfl
  have hg23 : signNormPrefix[23]? = some (.literal 4 0) := rfl
  have hg24 : signNormPrefix[24]? = some (.literal 5 0) := rfl
  let r1 := Function.update regs 1 0
  let r2 := Function.update r1 2 0
  let r3 := Function.update r2 3 0
  let r4 := Function.update r3 4 0
  let r5 := Function.update r4 5 0
  have hs20 : step Q width ⟨20, regs, mem, none⟩ = ⟨21, r1, mem, none⟩ := by
    rw [hstep 20 _ (by omega)]; simp [step, hg20, r1]
  have hs21 : step Q width ⟨21, r1, mem, none⟩ = ⟨22, r2, mem, none⟩ := by
    rw [hstep 21 _ (by omega)]; simp [step, hg21, r2]
  have hs22 : step Q width ⟨22, r2, mem, none⟩ = ⟨23, r3, mem, none⟩ := by
    rw [hstep 22 _ (by omega)]; simp [step, hg22, r3]
  have hs23 : step Q width ⟨23, r3, mem, none⟩ = ⟨24, r4, mem, none⟩ := by
    rw [hstep 23 _ (by omega)]; simp [step, hg23, r4]
  have hs24 : step Q width ⟨24, r4, mem, none⟩ = ⟨25, r5, mem, none⟩ := by
    rw [hstep 24 _ (by omega)]; simp [step, hg24, r5]
  have h5 : (step Q width)^[5] ⟨20, regs, mem, none⟩ = ⟨25, r5, mem, none⟩ := by
    rw [show (5 : ℕ) = 1 + 1 + 1 + 1 + 1 by rfl]
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [hs20, hs21, hs22, hs23, hs24]
  rw [h5]
  congr 1
  funext r
  by_cases c5 : r = 5
  · subst c5; simp [r5]
  · by_cases c4 : r = 4
    · subst c4; simp [r5, r4]
    · by_cases c3 : r = 3
      · subst c3; simp [r5, r4, r3]
      · by_cases c2 : r = 2
        · subst c2; simp [r5, r4, r3, r2]
        · by_cases c1 : r = 1
          · subst c1; simp [r5, r4, r3, r2, r1]
          · by_cases c0 : r = 0
            · subst c0; simp [r5, r4, r3, r2, r1, h0]
            · simp [r5, r4, r3, r2, r1, c5, c4, c3, c2, c1, hhi r (by omega)]

private lemma flip_sub_eval (width : ℕ) (hw : 2 ≤ 2 ^ width) (z : ℤ) (hz : z.natAbs ≠ 0) :
    WordOp.eval .sub width 1 (if z < 0 then 1 else 0) = if -z < 0 then 1 else 0 := by
  unfold WordOp.eval
  by_cases hneg : z < 0
  · have hpos : ¬ (-z < 0) := by omega
    simp only [hneg, hpos, ↓reduceIte]
    have hsub : 1 + 2 ^ width - 1 = 2 ^ width := by omega
    rw [hsub, Nat.mod_self]
  · have hpos : -z < 0 := by
      have hne : z ≠ 0 := fun h0 => hz (by simp [h0])
      omega
    simp only [hneg, hpos, ↓reduceIte]
    have hsub : 1 + 2 ^ width - 0 = 1 + 2 ^ width := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma one_iter_loop (P : List Instruction) (items : List ℤ) (target : ℤ) (width : ℕ)
    (hw : items.length + 4 ≤ width) (k : ℕ) (hk : k < items.length)
    (r5val : ℕ) :
    ∃ stepCnt : ℕ, stepCnt ≤ 9 ∧
      ∃ r5next : ℕ,
        (step (signNormPrefix ++ shiftProgram 25 P) width)^[stepCnt]
          ⟨9, Function.update (loopRegs items.length k) 5 r5val, loopMem items target k, none⟩ =
        ⟨9, Function.update (loopRegs items.length (k + 1)) 5 r5next,
          loopMem items target (k + 1), none⟩ := by
  have hpow : 2 * items.length + 4 < 2 ^ width := two_mul_add_four_lt_two_pow items.length width hw
  have h2pow : 2 ≤ 2 ^ width := by omega
  have hstep : ∀ (pc : ℕ) (r : ℕ → ℕ) (m : ℕ → ℕ), pc < 25 →
      step (signNormPrefix ++ shiftProgram 25 P) width ⟨pc, r, m, none⟩ =
        step signNormPrefix width ⟨pc, r, m, none⟩ := fun pc r m hpc =>
    step_prefix_eq P width ⟨pc, r, m, none⟩ hpc rfl
  have hg9 : signNormPrefix[9]? = some (.branchLt 4 3 11) := rfl
  have hg11 : signNormPrefix[11]? = some (.operate .add 5 4 1) := rfl
  have hg12 : signNormPrefix[12]? = some (.read 5 5) := rfl
  have hg13 : signNormPrefix[13]? = some (.branchLt 0 5 15) := rfl
  have hg14 : signNormPrefix[14]? = some (.jump 18) := rfl
  have hg15 : signNormPrefix[15]? = some (.read 5 4) := rfl
  have hg16 : signNormPrefix[16]? = some (.operate .sub 5 1 5) := rfl
  have hg17 : signNormPrefix[17]? = some (.write 4 5) := rfl
  have hg18 : signNormPrefix[18]? = some (.operate .add 4 4 2) := rfl
  have hg19 : signNormPrefix[19]? = some (.jump 9) := rfl
  let rStart := Function.update (loopRegs items.length k) 5 r5val
  let mStart := loopMem items target k
  have hrStart4 : rStart 4 = 3 + 2 * k := by simp [rStart, loopRegs]
  have hrStart3 : rStart 3 = 2 * items.length + 3 := by simp [rStart, loopRegs]
  have hrStart1 : rStart 1 = 1 := by simp [rStart, loopRegs]
  have hlt_end : rStart 4 < rStart 3 := by rw [hrStart4, hrStart3]; omega
  have h9 : step (signNormPrefix ++ shiftProgram 25 P) width ⟨9, rStart, mStart, none⟩ =
      ⟨11, rStart, mStart, none⟩ := by
    rw [hstep 9 _ _ (by omega)]
    simp [step, hg9, hlt_end]
  have hadd_abs : WordOp.eval .add width (rStart 4) (rStart 1) = 4 + 2 * k := by
    rw [hrStart4, hrStart1]
    simp only [WordOp.eval]
    rw [show 3 + 2 * k + 1 = 4 + 2 * k by omega]
    exact Nat.mod_eq_of_lt (by omega)
  let r12 := Function.update rStart 5 (4 + 2 * k)
  have h11 : step (signNormPrefix ++ shiftProgram 25 P) width ⟨11, rStart, mStart, none⟩ =
      ⟨12, r12, mStart, none⟩ := by
    rw [hstep 11 _ _ (by omega)]
    simp [step, hg11, hadd_abs, r12]
  let r13 := Function.update r12 5 (items[k]).natAbs
  have h12 : step (signNormPrefix ++ shiftProgram 25 P) width ⟨12, r12, mStart, none⟩ =
      ⟨13, r13, mStart, none⟩ := by
    rw [hstep 12 _ _ (by omega)]
    have hm : mStart (r12 5) = (items[k]).natAbs := by
      simp [r12, mStart, loopMem_item_abs_ge items target k hk]
    simp [step, hg12, hm, r13]
  have hr13_0 : r13 0 = 0 := by simp [r13, r12, rStart, loopRegs]
  have hr13_5 : r13 5 = (items[k]).natAbs := by simp [r13]
  have hr13_4 : r13 4 = 3 + 2 * k := by simp [r13, r12, hrStart4]
  have hr13_2 : r13 2 = 2 := by simp [r13, r12, rStart, loopRegs]
  have hr13_1 : r13 1 = 1 := by simp [r13, r12, hrStart1]
  have hadd_next : WordOp.eval .add width (3 + 2 * k) 2 = 3 + 2 * (k + 1) := by
    simp only [WordOp.eval]
    rw [show 3 + 2 * k + 2 = 3 + 2 * (k + 1) by omega]
    exact Nat.mod_eq_of_lt (by omega)
  by_cases hz : (items[k]).natAbs = 0
  · refine ⟨7, by omega, 0, ?_⟩
    rw [show (7 : ℕ) = 1 + 1 + 1 + 1 + 1 + 1 + 1 by rfl]
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [h9, h11, h12]
    have h13 : step (signNormPrefix ++ shiftProgram 25 P) width ⟨13, r13, mStart, none⟩ =
        ⟨14, r13, mStart, none⟩ := by
      rw [hstep 13 _ _ (by omega)]
      simp [step, hg13, hr13_0, hr13_5, hz]
    rw [h13]
    have h14 : step (signNormPrefix ++ shiftProgram 25 P) width ⟨14, r13, mStart, none⟩ =
        ⟨18, r13, mStart, none⟩ := by
      rw [hstep 14 _ _ (by omega)]
      simp [step, hg14]
    rw [h14]
    have h18 : step (signNormPrefix ++ shiftProgram 25 P) width ⟨18, r13, mStart, none⟩ =
        ⟨19, Function.update r13 4 (3 + 2 * (k + 1)), mStart, none⟩ := by
      rw [hstep 18 _ _ (by omega)]
      simp [step, hg18, hr13_4, hr13_2, hadd_next]
    rw [h18]
    rw [hstep 19 _ _ (by omega)]
    simp only [step, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hg19]
    congr 1
    · funext r
      by_cases r4 : r = 4
      · subst r4; simp [loopRegs]
      · by_cases r5 : r = 5
        · subst r5; simp [r13, hz]
        · simp [r4, r5, r13, r12, rStart, loopRegs]
    · exact loopMem_succ_zero_item items target k hk hz
  · have hpos : 0 < (items[k]).natAbs := Nat.pos_of_ne_zero hz
    let flipped : ℕ := if -items[k] < 0 then 1 else 0
    refine ⟨9, by omega, flipped, ?_⟩
    rw [show (9 : ℕ) = 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by rfl]
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [h9, h11, h12]
    have h13 : step (signNormPrefix ++ shiftProgram 25 P) width ⟨13, r13, mStart, none⟩ =
        ⟨15, r13, mStart, none⟩ := by
      rw [hstep 13 _ _ (by omega)]
      simp [step, hg13, hr13_0, hr13_5, hpos]
    rw [h13]
    let r16 := Function.update r13 5 (if items[k] < 0 then 1 else 0)
    have h15 : step (signNormPrefix ++ shiftProgram 25 P) width ⟨15, r13, mStart, none⟩ =
        ⟨16, r16, mStart, none⟩ := by
      rw [hstep 15 _ _ (by omega)]
      have hm : mStart (r13 4) = if items[k] < 0 then 1 else 0 := by
        rw [hr13_4]
        exact loopMem_item_sign_ge items target k hk
      simp [step, hg15, hm, r16]
    rw [h15]
    let r17 := Function.update r16 5 flipped
    have h16 : step (signNormPrefix ++ shiftProgram 25 P) width ⟨16, r16, mStart, none⟩ =
        ⟨17, r17, mStart, none⟩ := by
      rw [hstep 16 _ _ (by omega)]
      have hr16_1 : r16 1 = 1 := by simp [r16, hr13_1]
      have hr16_5 : r16 5 = if items[k] < 0 then 1 else 0 := by simp [r16]
      have hflip : WordOp.eval .sub width (r16 1) (r16 5) = flipped := by
        rw [hr16_1, hr16_5]
        exact flip_sub_eval width h2pow items[k] hz
      simp [step, hg16, hflip, r17]
    rw [h16]
    let mNext := loopMem items target (k + 1)
    have h17 : step (signNormPrefix ++ shiftProgram 25 P) width ⟨17, r17, mStart, none⟩ =
        ⟨18, r17, mNext, none⟩ := by
      rw [hstep 17 _ _ (by omega)]
      have hr17_4 : r17 4 = 3 + 2 * k := by simp [r17, r16, hr13_4]
      have hr17_5 : r17 5 = flipped := by simp [r17]
      have hm : Function.update mStart (r17 4) (r17 5) = mNext := by
        rw [hr17_4, hr17_5]
        exact loopMem_succ_update items target k hk
      simp [step, hg17, hm]
    rw [h17]
    have h18 : step (signNormPrefix ++ shiftProgram 25 P) width ⟨18, r17, mNext, none⟩ =
        ⟨19, Function.update r17 4 (3 + 2 * (k + 1)), mNext, none⟩ := by
      rw [hstep 18 _ _ (by omega)]
      have hr17_4 : r17 4 = 3 + 2 * k := by simp [r17, r16, hr13_4]
      have hr17_2 : r17 2 = 2 := by simp [r17, r16, hr13_2]
      simp [step, hg18, hr17_4, hr17_2, hadd_next]
    rw [h18]
    rw [hstep 19 _ _ (by omega)]
    simp only [step, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hg19]
    congr 1
    funext r
    by_cases r4 : r = 4
    · subst r4; simp [loopRegs]
    · by_cases r5 : r = 5
      · subst r5; simp [r17]
      · simp [r4, r5, r17, r16, r13, r12, rStart, loopRegs]

private lemma loop_all (P : List Instruction) (items : List ℤ) (target : ℤ) (width : ℕ)
    (hw : items.length + 4 ≤ width) (k : ℕ) (hk : k ≤ items.length) (r5val : ℕ) :
    ∃ stepCnt : ℕ, stepCnt ≤ 9 * k ∧
      ∃ r5end : ℕ,
        (step (signNormPrefix ++ shiftProgram 25 P) width)^[stepCnt]
          ⟨9, Function.update (loopRegs items.length 0) 5 r5val, loopMem items target 0, none⟩ =
        ⟨9, Function.update (loopRegs items.length k) 5 r5end, loopMem items target k, none⟩ := by
  induction k with
  | zero =>
    exact ⟨0, by omega, r5val, rfl⟩
  | succ k ih =>
    obtain ⟨t1, ht1, r5mid, hmid⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨t2, ht2, r5end, hstep⟩ := one_iter_loop P items target width hw k hk r5mid
    refine ⟨t2 + t1, by omega, r5end, ?_⟩
    rw [Function.iterate_add_apply, hmid]
    exact hstep

private lemma run_signNormPrefix (P : List Instruction) (items : List ℤ) (target : ℤ) (width : ℕ)
    (hw : items.length + 4 ≤ width) :
    ∃ t₀ : ℕ, t₀ ≤ 9 * items.length + 16 ∧
      (step (signNormPrefix ++ shiftProgram 25 P) width)^[t₀] (initial items target) =
        { initial (if target < 0 then items.map (-·) else items)
                  (if target < 0 then -target else target) with pc := 25 } := by
  let Q := signNormPrefix ++ shiftProgram 25 P
  have hpow : 2 * items.length + 4 < 2 ^ width := two_mul_add_four_lt_two_pow items.length width hw
  have hstep : ∀ (pc : ℕ) (r : ℕ → ℕ) (m : ℕ → ℕ), pc < 25 →
      step Q width ⟨pc, r, m, none⟩ = step signNormPrefix width ⟨pc, r, m, none⟩ :=
    fun pc r m hpc => step_prefix_eq P width ⟨pc, r, m, none⟩ hpc rfl
  have hg0 : signNormPrefix[0]? = some (.literal 1 1) := rfl
  have hg1 : signNormPrefix[1]? = some (.read 5 1) := rfl
  have hg2 : signNormPrefix[2]? = some (.branchLt 5 1 20) := rfl
  have hg3 : signNormPrefix[3]? = some (.write 1 0) := rfl
  have hg4 : signNormPrefix[4]? = some (.literal 2 2) := rfl
  have hg5 : signNormPrefix[5]? = some (.read 3 0) := rfl
  have hg6 : signNormPrefix[6]? = some (.operate .mul 3 3 2) := rfl
  have hg7 : signNormPrefix[7]? = some (.literal 4 3) := rfl
  have hg8 : signNormPrefix[8]? = some (.operate .add 3 3 4) := rfl
  have hg9 : signNormPrefix[9]? = some (.branchLt 4 3 11) := rfl
  have hg10 : signNormPrefix[10]? = some (.jump 20) := rfl
  let m0 := (initial items target).memory
  have h0eq : initial items target = ⟨0, fun _ => 0, m0, none⟩ := rfl
  let r1 := Function.update (fun _ : ℕ => 0) 1 1
  have hs0 : step Q width ⟨0, fun _ => 0, m0, none⟩ = ⟨1, r1, m0, none⟩ := by
    rw [hstep 0 _ _ (by omega)]
    simp [step, hg0, Nat.mod_eq_of_lt (show 1 < 2 ^ width by omega), r1]
  let r2 := Function.update r1 5 (if target < 0 then 1 else 0)
  have hs1 : step Q width ⟨1, r1, m0, none⟩ = ⟨2, r2, m0, none⟩ := by
    rw [hstep 1 _ _ (by omega)]
    have hm1 : m0 (r1 1) = if target < 0 then 1 else 0 := by
      simp [r1, m0, initial_mem_one]
    simp [step, hg1, hm1, r2]
  by_cases ht : target < 0
  · have hs2 : step Q width ⟨2, r2, m0, none⟩ = ⟨3, r2, m0, none⟩ := by
      rw [hstep 2 _ _ (by omega)]
      simp [step, hg2, r2, r1, ht]
    let m1 := loopMem items target 0
    have hs3 : step Q width ⟨3, r2, m0, none⟩ = ⟨4, r2, m1, none⟩ := by
      rw [hstep 3 _ _ (by omega)]
      have hm : Function.update m0 (r2 1) (r2 0) = m1 := by
        simp [r2, r1, m0, m1, loopMem_zero]
      simp [step, hg3, hm]
    let r4 := Function.update r2 2 2
    have hs4 : step Q width ⟨4, r2, m1, none⟩ = ⟨5, r4, m1, none⟩ := by
      rw [hstep 4 _ _ (by omega)]
      simp [step, hg4, Nat.mod_eq_of_lt (show 2 < 2 ^ width by omega), r4]
    let r5 := Function.update r4 3 items.length
    have hs5 : step Q width ⟨5, r4, m1, none⟩ = ⟨6, r5, m1, none⟩ := by
      rw [hstep 5 _ _ (by omega)]
      have hm0 : m1 (r4 0) = items.length := by
        simp [r4, r2, r1, m1, loopMem, initial_mem_zero]
      simp [step, hg5, hm0, r5]
    let r6 := Function.update r5 3 (items.length * 2)
    have hs6 : step Q width ⟨6, r5, m1, none⟩ = ⟨7, r6, m1, none⟩ := by
      rw [hstep 6 _ _ (by omega)]
      have hr5_3 : r5 3 = items.length := by simp [r5]
      have hr5_2 : r5 2 = 2 := by simp [r5, r4]
      have hmul : WordOp.eval .mul width (r5 3) (r5 2) = items.length * 2 := by
        rw [hr5_3, hr5_2]
        simp only [WordOp.eval]
        exact Nat.mod_eq_of_lt (by omega)
      simp [step, hg6, hmul, r6]
    let r7 := Function.update r6 4 3
    have hs7 : step Q width ⟨7, r6, m1, none⟩ = ⟨8, r7, m1, none⟩ := by
      rw [hstep 7 _ _ (by omega)]
      simp [step, hg7, Nat.mod_eq_of_lt (show 3 < 2 ^ width by omega), r7]
    have hs8 : step Q width ⟨8, r7, m1, none⟩ =
        ⟨9, Function.update (loopRegs items.length 0) 5 1, m1, none⟩ := by
      rw [hstep 8 _ _ (by omega)]
      have hr7_3 : r7 3 = items.length * 2 := by simp [r7, r6]
      have hr7_4 : r7 4 = 3 := by simp [r7]
      have hadd : WordOp.eval .add width (r7 3) (r7 4) = 2 * items.length + 3 := by
        rw [hr7_3, hr7_4]
        simp only [WordOp.eval]
        rw [show items.length * 2 + 3 = 2 * items.length + 3 by omega]
        exact Nat.mod_eq_of_lt (by omega)
      simp only [step, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hg8, hadd]
      congr 1
      funext r
      by_cases h3 : r = 3
      · subst h3; simp [loopRegs]
      · by_cases h4 : r = 4
        · subst h4; simp [r7, loopRegs]
        · by_cases h2 : r = 2
          · subst h2; simp [r7, r6, r5, r4, loopRegs]
          · by_cases h5 : r = 5
            · subst h5; simp [r7, r6, r5, r4, r2, ht]
            · by_cases h1 : r = 1
              · subst h1; simp [r7, r6, r5, r4, r2, r1, loopRegs]
              · simp [h3, h4, h2, h5, h1, r7, r6, r5, r4, r2, r1, loopRegs]
    have hsetup : (step Q width)^[9] (initial items target) =
        ⟨9, Function.update (loopRegs items.length 0) 5 1, m1, none⟩ := by
      rw [h0eq, show (9 : ℕ) = 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by rfl]
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
      rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8]
    obtain ⟨tLoop, htLoop, r5end, hloop⟩ :=
      loop_all P items target width hw items.length le_rfl 1
    let rEnd := Function.update (loopRegs items.length items.length) 5 r5end
    let mEnd := loopMem items target items.length
    have hs9 : step Q width ⟨9, rEnd, mEnd, none⟩ = ⟨10, rEnd, mEnd, none⟩ := by
      rw [hstep 9 _ _ (by omega)]
      have hnotlt : ¬ (rEnd 4 < rEnd 3) := by simp [rEnd, loopRegs]; omega
      simp [step, hg9, hnotlt]
    have hs10 : step Q width ⟨10, rEnd, mEnd, none⟩ = ⟨20, rEnd, mEnd, none⟩ := by
      rw [hstep 10 _ _ (by omega)]
      simp [step, hg10]
    have hclean : (step Q width)^[5] ⟨20, rEnd, mEnd, none⟩ = ⟨25, fun _ => 0, mEnd, none⟩ := by
      apply cleanup_steps
      · simp [rEnd, loopRegs]
      · intro r hr
        have h1 : r ≠ 1 := by omega
        have h2 : r ≠ 2 := by omega
        have h3 : r ≠ 3 := by omega
        have h4 : r ≠ 4 := by omega
        have h5 : r ≠ 5 := by omega
        simp [rEnd, loopRegs, h1, h2, h3, h4, h5]
    have h2steps : (step Q width)^[2] ⟨9, rEnd, mEnd, none⟩ = ⟨20, rEnd, mEnd, none⟩ := by
      rw [show (2 : ℕ) = 1 + 1 by rfl]
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
      rw [hs9, hs10]
    refine ⟨5 + (2 + (tLoop + 9)), by omega, ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
      hsetup, hloop, h2steps, hclean]
    simp only [ht, ↓reduceIte]
    have hmEq : mEnd = (initial (items.map (-·)) (-target)).memory :=
      loopMem_end items target ht
    rw [hmEq]
    rfl
  · have hs2 : step Q width ⟨2, r2, m0, none⟩ = ⟨20, r2, m0, none⟩ := by
      rw [hstep 2 _ _ (by omega)]
      simp [step, hg2, r2, r1, ht]
    have hclean : (step Q width)^[5] ⟨20, r2, m0, none⟩ = ⟨25, fun _ => 0, m0, none⟩ := by
      apply cleanup_steps
      · simp [r2, r1]
      · intro r hr
        have h1 : r ≠ 1 := by omega
        have h5 : r ≠ 5 := by omega
        simp [r2, r1, h1, h5]
    have h3steps : (step Q width)^[3] (initial items target) = ⟨20, r2, m0, none⟩ := by
      rw [h0eq, show (3 : ℕ) = 1 + 1 + 1 by rfl]
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
      rw [hs0, hs1, hs2]
    refine ⟨5 + 3, by omega, ?_⟩
    rw [Function.iterate_add_apply, h3steps, hclean]
    simp only [ht, ↓reduceIte]
    rfl

end OMA.P_opg_exponential_algorithms_for_knapsack_R1_H1

theorem OMA.solution : OMA.R_opg_exponential_algorithms_for_knapsack_R1.H1 := by
  intro P
  refine ⟨OMA.P_opg_exponential_algorithms_for_knapsack_R1_H1.signNormPrefix ++
    OMA.P_opg_exponential_algorithms_for_knapsack_R1_H1.shiftProgram 25 P, 9, 16, ?_⟩
  intro items target width hw
  obtain ⟨t₀, ht₀, hpref⟩ :=
    OMA.P_opg_exponential_algorithms_for_knapsack_R1_H1.run_signNormPrefix P items target width hw
  refine ⟨t₀, ht₀, ?_⟩
  intro t
  rw [Nat.add_comm t₀ t, Function.iterate_add_apply, hpref]
  let s' := initial (if target < 0 then items.map (-·) else items)
    (if target < 0 then -target else target)
  have hpc0 : s'.pc = 0 := rfl
  have hrel := OMA.P_opg_exponential_algorithms_for_knapsack_R1_H1.step_iter_relocate
    OMA.P_opg_exponential_algorithms_for_knapsack_R1_H1.signNormPrefix P width t s'
  have h25 : OMA.P_opg_exponential_algorithms_for_knapsack_R1_H1.signNormPrefix.length = 25 := rfl
  rw [h25, hpc0, Nat.add_zero] at hrel
  rw [hrel]

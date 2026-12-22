/-
Proof of MathOverflow 280281:
Provability in S^1_2

Four-part first-principles proof:
1. Soundness of the classical first-order Hilbert proof system for L_{S^1_2}.
2. Parikh's polynomial bit-length bound for all L_{S^1_2}-terms.
3. Parikh's Bounding Theorem for S^1_2 / S_2 (and S_2 + Th_{Pi_1}(N)) via a
   countable definable Skolem ultrapower M* and its Parikh polynomial-length
   cut I(c) |= S2Axiom (requiring no Zorn's Lemma).
4. Unconditional unprovability of totality of exponentiation in S^1_2 / S_2.
-/

import OMAStatements.S_mo_280281

namespace OMA.S_mo_280281

/-! ### Part 1: Substitution Lemmas and Soundness -/

private theorem updateEnv_self {α : Type} (ρ : Nat → α) (v : Nat) (a : α) :
    updateEnv ρ v a v = a := by
  simp [updateEnv]

private theorem updateEnv_ne {α : Type} (ρ : Nat → α) {v w : Nat} (h : w ≠ v) (a : α) :
    updateEnv ρ v a w = ρ w := by
  simp [updateEnv, h]

private theorem updateEnv_shadow {α : Type} (ρ : Nat → α) (v : Nat) (a b : α) :
    updateEnv (updateEnv ρ v a) v b = updateEnv ρ v b := by
  funext w
  by_cases h : w = v
  · simp [updateEnv, h]
  · simp [updateEnv, h]

private theorem updateEnv_comm {α : Type} (ρ : Nat → α) {v w : Nat} (h : v ≠ w) (a b : α) :
    updateEnv (updateEnv ρ v a) w b = updateEnv (updateEnv ρ w b) v a := by
  funext u
  by_cases h1 : u = w
  · subst h1
    have h2 : u ≠ v := Ne.symm h
    simp [updateEnv, h2]
  · by_cases h2 : u = v
    · subst h2
      simp [updateEnv, h1]
    · simp [updateEnv, h1, h2]

private theorem evalTerm_congr (M : Struct) {ρ₁ ρ₂ : Nat → M.Dom} (t : Term)
    (h : ∀ v, termOccurs v t = true → ρ₁ v = ρ₂ v) :
    evalTerm M ρ₁ t = evalTerm M ρ₂ t := by
  induction t with
  | var v =>
    exact h v (by simp [termOccurs])
  | zero => rfl
  | succ t ih =>
    simp only [evalTerm]
    rw [ih (fun v hv => h v hv)]
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [evalTerm]
    rw [ih₁ (fun v hv => h v (by simp [termOccurs, hv])),
        ih₂ (fun v hv => h v (by simp [termOccurs, hv]))]
  | mul t₁ t₂ ih₁ ih₂ =>
    simp only [evalTerm]
    rw [ih₁ (fun v hv => h v (by simp [termOccurs, hv])),
        ih₂ (fun v hv => h v (by simp [termOccurs, hv]))]
  | half t ih =>
    simp only [evalTerm]
    rw [ih (fun v hv => h v hv)]
  | len t ih =>
    simp only [evalTerm]
    rw [ih (fun v hv => h v hv)]
  | smash t₁ t₂ ih₁ ih₂ =>
    simp only [evalTerm]
    rw [ih₁ (fun v hv => h v (by simp [termOccurs, hv])),
        ih₂ (fun v hv => h v (by simp [termOccurs, hv]))]

private theorem evalTerm_updateEnv_not_occurs (M : Struct) (ρ : Nat → M.Dom)
    (v : Nat) (a : M.Dom) (t : Term) (h : termOccurs v t = false) :
    evalTerm M (updateEnv ρ v a) t = evalTerm M ρ t := by
  apply evalTerm_congr
  intro w hw
  have hne : w ≠ v := by
    intro heq
    subst heq
    rw [h] at hw
    cases hw
  exact updateEnv_ne ρ hne a

private theorem substTerm_not_occurs (v : Nat) (s : Term) (t : Term)
    (h : termOccurs v t = false) :
    substTerm v s t = t := by
  induction t with
  | var w =>
    simp only [termOccurs, decide_eq_false_iff_not] at h
    simp [substTerm, h]
  | zero => rfl
  | succ t ih =>
    simp only [substTerm]
    rw [ih h]
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [termOccurs, Bool.or_eq_false_iff] at h
    simp only [substTerm]
    rw [ih₁ h.1, ih₂ h.2]
  | mul t₁ t₂ ih₁ ih₂ =>
    simp only [termOccurs, Bool.or_eq_false_iff] at h
    simp only [substTerm]
    rw [ih₁ h.1, ih₂ h.2]
  | half t ih =>
    simp only [substTerm]
    rw [ih h]
  | len t ih =>
    simp only [substTerm]
    rw [ih h]
  | smash t₁ t₂ ih₁ ih₂ =>
    simp only [termOccurs, Bool.or_eq_false_iff] at h
    simp only [substTerm]
    rw [ih₁ h.1, ih₂ h.2]

private theorem substFormula_not_free (v : Nat) (s : Term) (φ : Formula)
    (h : freeIn v φ = false) :
    substFormula v s φ = φ := by
  induction φ with
  | bot => rfl
  | eq t₁ t₂ =>
    simp only [freeIn, Bool.or_eq_false_iff] at h
    simp only [substFormula]
    rw [substTerm_not_occurs v s t₁ h.1, substTerm_not_occurs v s t₂ h.2]
  | le t₁ t₂ =>
    simp only [freeIn, Bool.or_eq_false_iff] at h
    simp only [substFormula]
    rw [substTerm_not_occurs v s t₁ h.1, substTerm_not_occurs v s t₂ h.2]
  | imp φ ψ ih₁ ih₂ =>
    simp only [freeIn, Bool.or_eq_false_iff] at h
    simp only [substFormula]
    rw [ih₁ h.1, ih₂ h.2]
  | all w φ ih =>
    simp only [freeIn] at h
    simp only [substFormula]
    by_cases hw : w = v
    · simp [hw]
    · simp only [hw, ↓reduceIte] at h ⊢
      rw [ih h]
  | ball w t φ ih =>
    simp only [freeIn, Bool.or_eq_false_iff] at h
    simp only [substFormula]
    rw [substTerm_not_occurs v s t h.1]
    by_cases hw : w = v
    · simp [hw]
    · simp only [hw, ↓reduceIte] at h ⊢
      rw [ih h.2]

private theorem holds_congr (M : Struct) (φ : Formula) :
    ∀ {ρ₁ ρ₂ : Nat → M.Dom}, (∀ v, freeIn v φ = true → ρ₁ v = ρ₂ v) →
      (Holds M ρ₁ φ ↔ Holds M ρ₂ φ) := by
  induction φ with
  | bot =>
    intro _ _ _
    exact Iff.rfl
  | eq t₁ t₂ =>
    intro ρ₁ ρ₂ h
    simp only [Holds]
    rw [evalTerm_congr M t₁ (fun v hv => h v (by simp [freeIn, hv])),
        evalTerm_congr M t₂ (fun v hv => h v (by simp [freeIn, hv]))]
  | le t₁ t₂ =>
    intro ρ₁ ρ₂ h
    simp only [Holds]
    rw [evalTerm_congr M t₁ (fun v hv => h v (by simp [freeIn, hv])),
        evalTerm_congr M t₂ (fun v hv => h v (by simp [freeIn, hv]))]
  | imp φ ψ ih₁ ih₂ =>
    intro ρ₁ ρ₂ h
    simp only [Holds]
    rw [ih₁ (fun v hv => h v (by simp [freeIn, hv])),
        ih₂ (fun v hv => h v (by simp [freeIn, hv]))]
  | all w φ ih =>
    intro ρ₁ ρ₂ h
    simp only [Holds]
    constructor
    · intro h₁ a
      exact (ih (fun v hv => by
        by_cases hw : v = w
        · subst hw; simp [updateEnv]
        · have hw' : w ≠ v := Ne.symm hw
          simp only [updateEnv, hw, ↓reduceIte]
          exact h v (by simp [freeIn, hw', hv]))).mp (h₁ a)
    · intro h₂ a
      exact (ih (fun v hv => by
        by_cases hw : v = w
        · subst hw; simp [updateEnv]
        · have hw' : w ≠ v := Ne.symm hw
          simp only [updateEnv, hw, ↓reduceIte]
          exact h v (by simp [freeIn, hw', hv]))).mpr (h₂ a)
  | ball w t φ ih =>
    intro ρ₁ ρ₂ h
    simp only [Holds]
    rw [evalTerm_congr M t (fun v hv => h v (by simp [freeIn, hv]))]
    constructor
    · intro h₁ a ha
      exact (ih (fun v hv => by
        by_cases hw : v = w
        · subst hw; simp [updateEnv]
        · have hw' : w ≠ v := Ne.symm hw
          simp only [updateEnv, hw, ↓reduceIte]
          exact h v (by simp [freeIn, hw', hv]))).mp (h₁ a ha)
    · intro h₂ a ha
      exact (ih (fun v hv => by
        by_cases hw : v = w
        · subst hw; simp [updateEnv]
        · have hw' : w ≠ v := Ne.symm hw
          simp only [updateEnv, hw, ↓reduceIte]
          exact h v (by simp [freeIn, hw', hv]))).mpr (h₂ a ha)

private theorem holds_updateEnv_not_free (M : Struct) (ρ : Nat → M.Dom)
    (v : Nat) (a : M.Dom) (φ : Formula) (h : freeIn v φ = false) :
    Holds M (updateEnv ρ v a) φ ↔ Holds M ρ φ := by
  apply holds_congr
  intro w hw
  have hne : w ≠ v := by
    intro heq
    subst heq
    rw [h] at hw
    cases hw
  exact updateEnv_ne ρ hne a

private theorem evalTerm_subst (M : Struct) (ρ : Nat → M.Dom) (v : Nat) (s t : Term) :
    evalTerm M ρ (substTerm v s t) = evalTerm M (updateEnv ρ v (evalTerm M ρ s)) t := by
  induction t with
  | var w =>
    by_cases h : w = v
    · subst h; simp [substTerm, evalTerm, updateEnv]
    · simp [substTerm, evalTerm, updateEnv, h]
  | zero => rfl
  | succ t ih => simp only [substTerm, evalTerm, ih]
  | add t₁ t₂ ih₁ ih₂ => simp only [substTerm, evalTerm, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ => simp only [substTerm, evalTerm, ih₁, ih₂]
  | half t ih => simp only [substTerm, evalTerm, ih]
  | len t ih => simp only [substTerm, evalTerm, ih]
  | smash t₁ t₂ ih₁ ih₂ => simp only [substTerm, evalTerm, ih₁, ih₂]

private theorem holds_subst (M : Struct) (v : Nat) (s : Term) (φ : Formula) :
    ∀ (ρ : Nat → M.Dom), freeFor v s φ = true →
      (Holds M ρ (substFormula v s φ) ↔ Holds M (updateEnv ρ v (evalTerm M ρ s)) φ) := by
  induction φ with
  | bot =>
    intro _ _
    exact Iff.rfl
  | eq t₁ t₂ =>
    intro ρ _
    simp only [substFormula, Holds, evalTerm_subst]
  | le t₁ t₂ =>
    intro ρ _
    simp only [substFormula, Holds, evalTerm_subst]
  | imp φ ψ ih₁ ih₂ =>
    intro ρ h
    simp only [freeFor, Bool.and_eq_true] at h
    simp only [substFormula, Holds]
    rw [ih₁ ρ h.1, ih₂ ρ h.2]
  | all w φ ih =>
    intro ρ h
    simp only [freeFor] at h
    by_cases hw : w = v
    · subst hw
      simp only [substFormula, ↓reduceIte, Holds, updateEnv_shadow]
    · simp only [hw, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at h
      simp only [substFormula, hw, ↓reduceIte, Holds]
      cases h with
      | inl hnf =>
        rw [substFormula_not_free v s φ hnf]
        constructor
        · intro h₁ a
          rw [updateEnv_comm ρ (Ne.symm hw)]
          exact (holds_updateEnv_not_free M (updateEnv ρ w a) v (evalTerm M ρ s) φ hnf).mpr (h₁ a)
        · intro h₂ a
          have h₃ := h₂ a
          rw [updateEnv_comm ρ (Ne.symm hw)] at h₃
          exact (holds_updateEnv_not_free M (updateEnv ρ w a) v (evalTerm M ρ s) φ hnf).mp h₃
      | inr hff =>
        constructor
        · intro h₁ a
          have h₂ := (ih (updateEnv ρ w a) hff.2).mp (h₁ a)
          rw [evalTerm_updateEnv_not_occurs M ρ w a s hff.1] at h₂
          rw [updateEnv_comm ρ (Ne.symm hw)]
          exact h₂
        · intro h₁ a
          apply (ih (updateEnv ρ w a) hff.2).mpr
          rw [evalTerm_updateEnv_not_occurs M ρ w a s hff.1]
          rw [← updateEnv_comm ρ (Ne.symm hw)]
          exact h₁ a
  | ball w t φ ih =>
    intro ρ h
    simp only [freeFor] at h
    by_cases hw : w = v
    · subst hw
      simp only [substFormula, ↓reduceIte, Holds, evalTerm_subst, updateEnv_shadow]
    · simp only [hw, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at h
      simp only [substFormula, hw, ↓reduceIte, Holds, evalTerm_subst]
      cases h with
      | inl hnf =>
        rw [substFormula_not_free v s φ hnf]
        constructor
        · intro h₁ a ha
          rw [updateEnv_comm ρ (Ne.symm hw)]
          exact (holds_updateEnv_not_free M (updateEnv ρ w a) v (evalTerm M ρ s) φ hnf).mpr (h₁ a ha)
        · intro h₂ a ha
          have h₃ := h₂ a ha
          rw [updateEnv_comm ρ (Ne.symm hw)] at h₃
          exact (holds_updateEnv_not_free M (updateEnv ρ w a) v (evalTerm M ρ s) φ hnf).mp h₃
      | inr hff =>
        constructor
        · intro h₁ a ha
          have h₂ := (ih (updateEnv ρ w a) hff.2).mp (h₁ a ha)
          rw [evalTerm_updateEnv_not_occurs M ρ w a s hff.1] at h₂
          rw [updateEnv_comm ρ (Ne.symm hw)]
          exact h₂
        · intro h₁ a ha
          apply (ih (updateEnv ρ w a) hff.2).mpr
          rw [evalTerm_updateEnv_not_occurs M ρ w a s hff.1]
          rw [← updateEnv_comm ρ (Ne.symm hw)]
          exact h₁ a ha

private theorem soundness (Ax : Formula → Prop) (M : Struct) (φ : Formula)
    (hAx : ∀ ψ, Ax ψ → ValidIn M ψ) (hProv : Provable Ax φ) :
    ValidIn M φ := by
  induction hProv with
  | ax h => exact hAx _ h
  | propK =>
    intro _ h₁ _
    exact h₁
  | propS =>
    intro _ h₁ h₂ h₃
    exact h₁ h₃ (h₂ h₃)
  | propDN =>
    intro _ hnn
    exact Classical.byContradiction hnn
  | mp _ _ ih₁ ih₂ =>
    intro ρ
    exact ih₁ ρ (ih₂ ρ)
  | gen _ ih =>
    intro ρ a
    exact ih (updateEnv ρ _ a)
  | allDist =>
    intro _ h₁ h₂ a
    exact h₁ a (h₂ a)
  | @allVac v ψ hnf =>
    intro ρ h a
    exact (holds_updateEnv_not_free M ρ v a ψ hnf).mpr h
  | @allInst v t ψ hff =>
    intro ρ h
    exact (holds_subst M v t ψ ρ hff).mpr (h (evalTerm M ρ t))
  | @ballDefMP v t ψ hno =>
    intro ρ h a ha
    simp only [Holds, evalTerm, updateEnv_self] at ha
    rw [evalTerm_updateEnv_not_occurs M ρ v a t hno] at ha
    exact h a ha
  | @ballDefMPR v t ψ hno =>
    intro ρ h a ha
    apply h a
    simp only [Holds, evalTerm, updateEnv_self]
    rw [evalTerm_updateEnv_not_occurs M ρ v a t hno]
    exact ha
  | eqRefl =>
    intro _
    rfl
  | @eqSubst v t₁ t₂ ψ hff₁ hff₂ =>
    intro ρ heq h₁
    have h₂ := (holds_subst M v t₁ ψ ρ hff₁).mp h₁
    simp only [Holds] at heq
    rw [heq] at h₂
    exact (holds_subst M v t₂ ψ ρ hff₂).mpr h₂

/-! ### Part 2: Bit-Length Bounds and Parikh's Term Growth Bound -/

private theorem bitLen_zero : bitLen 0 = 0 := by
  rw [bitLen]

private theorem bitLen_succ_eq (n : Nat) : bitLen (n + 1) = bitLen ((n + 1) / 2) + 1 := by
  rw [bitLen]

private theorem bitLen_mono : ∀ {a b : Nat}, a ≤ b → bitLen a ≤ bitLen b := by
  intro a b
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    intro hab
    cases a with
    | zero =>
      rw [bitLen_zero]
      exact Nat.zero_le _
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        rw [bitLen_succ_eq a', bitLen_succ_eq b']
        have hlt : (b' + 1) / 2 < b' + 1 := Nat.div_lt_self (Nat.succ_pos b') (Nat.lt_succ_self 1)
        have hdiv : (a' + 1) / 2 ≤ (b' + 1) / 2 := Nat.div_le_div_right hab
        exact Nat.succ_le_succ (ih ((b' + 1) / 2) hlt hdiv)

private theorem lt_pow_bitLen : ∀ n : Nat, n < 2 ^ bitLen n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      rw [bitLen_zero]
      omega
    | succ m =>
      rw [bitLen_succ_eq m, Nat.pow_succ]
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (Nat.lt_succ_self 1)
      have hih := ih ((m + 1) / 2) hlt
      omega

private theorem bitLen_le_of_lt_pow : ∀ {k n : Nat}, n < 2 ^ k → bitLen n ≤ k := by
  intro k
  induction k with
  | zero =>
    intro n hn
    have hn0 : n = 0 := by omega
    subst hn0
    rw [bitLen_zero]
    exact Nat.le_refl 0
  | succ k ih =>
    intro n hn
    cases n with
    | zero =>
      rw [bitLen_zero]
      exact Nat.zero_le _
    | succ m =>
      rw [bitLen_succ_eq m]
      rw [Nat.pow_succ] at hn
      have hdiv : (m + 1) / 2 < 2 ^ k := by omega
      exact Nat.succ_le_succ (ih hdiv)

private theorem bitLen_pow2 (k : Nat) : bitLen (2 ^ k) = k + 1 := by
  induction k with
  | zero =>
    change bitLen (0 + 1) = 1
    rw [bitLen_succ_eq 0, bitLen_zero]
  | succ k ih =>
    have hpos : 2 ^ (k + 1) ≥ 1 := Nat.one_le_pow (k + 1) 2 (by omega)
    have hEq : 2 ^ (k + 1) = (2 ^ (k + 1) - 1) + 1 := by omega
    have hLHS : bitLen (2 ^ (k + 1)) = bitLen ((2 ^ (k + 1) - 1) + 1) := congrArg bitLen hEq
    rw [hLHS, bitLen_succ_eq (2 ^ (k + 1) - 1), ← hEq]
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
      rw [Nat.pow_succ]
      exact Nat.mul_div_cancel (2 ^ k) (by omega)
    rw [hdiv, ih]

private theorem bitLen_succ_le (n : Nat) : bitLen (n + 1) ≤ bitLen n + 1 := by
  apply bitLen_le_of_lt_pow
  rw [Nat.pow_succ]
  have h1 := lt_pow_bitLen n
  have h2 : 1 ≤ 2 ^ bitLen n := Nat.one_le_pow _ 2 (by omega)
  omega

private theorem bitLen_add_le (a b : Nat) :
    bitLen (a + b) ≤ max (bitLen a) (bitLen b) + 1 := by
  apply bitLen_le_of_lt_pow
  rw [Nat.pow_succ]
  have ha : a < 2 ^ max (bitLen a) (bitLen b) :=
    Nat.lt_of_lt_of_le (lt_pow_bitLen a) (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
  have hb : b < 2 ^ max (bitLen a) (bitLen b) :=
    Nat.lt_of_lt_of_le (lt_pow_bitLen b) (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
  omega

private theorem bitLen_mul_le (a b : Nat) :
    bitLen (a * b) ≤ bitLen a + bitLen b := by
  apply bitLen_le_of_lt_pow
  rw [Nat.pow_add]
  have ha := lt_pow_bitLen a
  have hb := lt_pow_bitLen b
  have h1 : a * b ≤ (2 ^ bitLen a - 1) * (2 ^ bitLen b - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hposA : 1 ≤ 2 ^ bitLen a := Nat.one_le_pow _ 2 (by omega)
  have hposB : 1 ≤ 2 ^ bitLen b := Nat.one_le_pow _ 2 (by omega)
  have h2 : (2 ^ bitLen a - 1) * (2 ^ bitLen b - 1) < 2 ^ bitLen a * 2 ^ bitLen b := by
    calc (2 ^ bitLen a - 1) * (2 ^ bitLen b - 1)
        ≤ (2 ^ bitLen a - 1) * 2 ^ bitLen b := Nat.mul_le_mul_left _ (by omega)
      _ < 2 ^ bitLen a * 2 ^ bitLen b := by
          have : 2 ^ bitLen a - 1 < 2 ^ bitLen a := by omega
          exact Nat.mul_lt_mul_of_pos_right this (by omega)
  exact Nat.lt_of_le_of_lt h1 h2

private theorem bitLen_half_le (n : Nat) : bitLen (n / 2) ≤ bitLen n :=
  bitLen_mono (Nat.div_le_self n 2)

private theorem bitLen_le_self : ∀ n : Nat, bitLen n ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      rw [bitLen_zero]
      exact Nat.le_refl 0
    | succ m =>
      rw [bitLen_succ_eq m]
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (Nat.lt_succ_self 1)
      have hih := ih ((m + 1) / 2) hlt
      omega

private theorem bitLen_len_le (n : Nat) : bitLen (bitLen n) ≤ bitLen n :=
  bitLen_le_self (bitLen n)

private theorem bitLen_smash (a b : Nat) :
    bitLen (natSmash a b) = bitLen a * bitLen b + 1 :=
  bitLen_pow2 (bitLen a * bitLen b)

private theorem pow_le_pow_both {a b d₁ d₂ : Nat} (ha : 1 ≤ a) (hab : a ≤ b) (hd : d₁ ≤ d₂) :
    a ^ d₁ ≤ b ^ d₂ :=
  Nat.le_trans (Nat.pow_le_pow_left hab d₁)
    (Nat.pow_le_pow_right (Nat.le_trans ha hab) hd)

private theorem term_bitLen_poly (t : Term) :
    ∃ c d : Nat, ∀ ρ : Nat → Nat,
      bitLen (evalTerm stdStruct ρ t) ≤ c * (1 + maxVarLen ρ t) ^ d := by
  induction t with
  | var v =>
    refine ⟨1, 1, fun ρ => ?_⟩
    simp only [evalTerm, maxVarLen, Nat.pow_one, Nat.one_mul]
    omega
  | zero =>
    refine ⟨0, 0, fun _ => ?_⟩
    change bitLen 0 ≤ _
    rw [bitLen_zero]
    exact Nat.zero_le _
  | succ t ih =>
    rcases ih with ⟨c, d, hc⟩
    refine ⟨c + 1, d, fun ρ => ?_⟩
    let v : Nat := evalTerm stdStruct ρ t
    change bitLen (v + 1) ≤ (c + 1) * (1 + maxVarLen ρ t) ^ d
    have h1 := bitLen_succ_le v
    have h2 : bitLen v ≤ c * (1 + maxVarLen ρ t) ^ d := hc ρ
    have h3 : 1 ≤ (1 + maxVarLen ρ t) ^ d := Nat.one_le_pow d _ (by omega)
    rw [Nat.add_mul, Nat.one_mul]
    omega
  | add t₁ t₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨c₁, d₁, h₁⟩
    rcases ih₂ with ⟨c₂, d₂, h₂⟩
    refine ⟨c₁ + c₂ + 1, max d₁ d₂, fun ρ => ?_⟩
    let v₁ : Nat := evalTerm stdStruct ρ t₁
    let v₂ : Nat := evalTerm stdStruct ρ t₂
    change bitLen (v₁ + v₂) ≤
      (c₁ + c₂ + 1) * (1 + max (maxVarLen ρ t₁) (maxVarLen ρ t₂)) ^ max d₁ d₂
    have hb := bitLen_add_le v₁ v₂
    have hp₁ : (1 + maxVarLen ρ t₁) ^ d₁ ≤
        (1 + max (maxVarLen ρ t₁) (maxVarLen ρ t₂)) ^ max d₁ d₂ :=
      pow_le_pow_both (by omega) (by omega) (Nat.le_max_left d₁ d₂)
    have hp₂ : (1 + maxVarLen ρ t₂) ^ d₂ ≤
        (1 + max (maxVarLen ρ t₁) (maxVarLen ρ t₂)) ^ max d₁ d₂ :=
      pow_le_pow_both (by omega) (by omega) (Nat.le_max_right d₁ d₂)
    have h1' : bitLen v₁ ≤
        c₁ * (1 + max (maxVarLen ρ t₁) (maxVarLen ρ t₂)) ^ max d₁ d₂ :=
      Nat.le_trans (h₁ ρ) (Nat.mul_le_mul_left c₁ hp₁)
    have h2' : bitLen v₂ ≤
        c₂ * (1 + max (maxVarLen ρ t₁) (maxVarLen ρ t₂)) ^ max d₁ d₂ :=
      Nat.le_trans (h₂ ρ) (Nat.mul_le_mul_left c₂ hp₂)
    have h3 : 1 ≤ (1 + max (maxVarLen ρ t₁) (maxVarLen ρ t₂)) ^ max d₁ d₂ :=
      Nat.one_le_pow _ _ (by omega)
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  | mul t₁ t₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨c₁, d₁, h₁⟩
    rcases ih₂ with ⟨c₂, d₂, h₂⟩
    refine ⟨c₁ + c₂, max d₁ d₂, fun ρ => ?_⟩
    let v₁ : Nat := evalTerm stdStruct ρ t₁
    let v₂ : Nat := evalTerm stdStruct ρ t₂
    change bitLen (v₁ * v₂) ≤
      (c₁ + c₂) * (1 + max (maxVarLen ρ t₁) (maxVarLen ρ t₂)) ^ max d₁ d₂
    have hb := bitLen_mul_le v₁ v₂
    have hp₁ : (1 + maxVarLen ρ t₁) ^ d₁ ≤
        (1 + max (maxVarLen ρ t₁) (maxVarLen ρ t₂)) ^ max d₁ d₂ :=
      pow_le_pow_both (by omega) (by omega) (Nat.le_max_left d₁ d₂)
    have hp₂ : (1 + maxVarLen ρ t₂) ^ d₂ ≤
        (1 + max (maxVarLen ρ t₁) (maxVarLen ρ t₂)) ^ max d₁ d₂ :=
      pow_le_pow_both (by omega) (by omega) (Nat.le_max_right d₁ d₂)
    have h1' : bitLen v₁ ≤
        c₁ * (1 + max (maxVarLen ρ t₁) (maxVarLen ρ t₂)) ^ max d₁ d₂ :=
      Nat.le_trans (h₁ ρ) (Nat.mul_le_mul_left c₁ hp₁)
    have h2' : bitLen v₂ ≤
        c₂ * (1 + max (maxVarLen ρ t₁) (maxVarLen ρ t₂)) ^ max d₁ d₂ :=
      Nat.le_trans (h₂ ρ) (Nat.mul_le_mul_left c₂ hp₂)
    rw [Nat.add_mul]
    omega
  | half t ih =>
    rcases ih with ⟨c, d, hc⟩
    refine ⟨c, d, fun ρ => ?_⟩
    let v : Nat := evalTerm stdStruct ρ t
    change bitLen (v / 2) ≤ c * (1 + maxVarLen ρ t) ^ d
    exact Nat.le_trans (bitLen_half_le v) (hc ρ)
  | len t ih =>
    rcases ih with ⟨c, d, hc⟩
    refine ⟨c, d, fun ρ => ?_⟩
    let v : Nat := evalTerm stdStruct ρ t
    change bitLen (bitLen v) ≤ c * (1 + maxVarLen ρ t) ^ d
    exact Nat.le_trans (bitLen_len_le v) (hc ρ)
  | smash t₁ t₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨c₁, d₁, h₁⟩
    rcases ih₂ with ⟨c₂, d₂, h₂⟩
    refine ⟨c₁ * c₂ + 1, d₁ + d₂, fun ρ => ?_⟩
    let v₁ : Nat := evalTerm stdStruct ρ t₁
    let v₂ : Nat := evalTerm stdStruct ρ t₂
    change bitLen (natSmash v₁ v₂) ≤
      (c₁ * c₂ + 1) * (1 + max (maxVarLen ρ t₁) (maxVarLen ρ t₂)) ^ (d₁ + d₂)
    rw [bitLen_smash]
    have hp₁ : (1 + maxVarLen ρ t₁) ^ d₁ ≤
        (1 + max (maxVarLen ρ t₁) (maxVarLen ρ t₂)) ^ d₁ :=
      Nat.pow_le_pow_left (by omega) d₁
    have hp₂ : (1 + maxVarLen ρ t₂) ^ d₂ ≤
        (1 + max (maxVarLen ρ t₁) (maxVarLen ρ t₂)) ^ d₂ :=
      Nat.pow_le_pow_left (by omega) d₂
    have hmul : bitLen v₁ * bitLen v₂ ≤
        (c₁ * (1 + max (maxVarLen ρ t₁) (maxVarLen ρ t₂)) ^ d₁) *
        (c₂ * (1 + max (maxVarLen ρ t₁) (maxVarLen ρ t₂)) ^ d₂) :=
      Nat.mul_le_mul (Nat.le_trans (h₁ ρ) (Nat.mul_le_mul_left c₁ hp₁))
                     (Nat.le_trans (h₂ ρ) (Nat.mul_le_mul_left c₂ hp₂))
    have hrearr : (c₁ * (1 + max (maxVarLen ρ t₁) (maxVarLen ρ t₂)) ^ d₁) *
        (c₂ * (1 + max (maxVarLen ρ t₁) (maxVarLen ρ t₂)) ^ d₂) =
        (c₁ * c₂) * (1 + max (maxVarLen ρ t₁) (maxVarLen ρ t₂)) ^ (d₁ + d₂) := by
      rw [Nat.pow_add]
      ac_rfl
    have h3 : 1 ≤ (1 + max (maxVarLen ρ t₁) (maxVarLen ρ t₂)) ^ (d₁ + d₂) :=
      Nat.one_le_pow _ _ (by omega)
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-! ### Part 3: Countable Definable Skolem Ultrapower and Parikh's Bounding Theorem -/

/-- Pairing function `Nat × Nat → Nat` via `2^a * (2b + 1)`. -/
private def pairNat (a b : Nat) : Nat := 2 ^ a * (2 * b + 1)

private def unpairNat : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
    if (n + 1) % 2 = 0 then
      have : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (Nat.lt_succ_self 1)
      let p := unpairNat ((n + 1) / 2)
      (p.1 + 1, p.2)
    else
      (0, n / 2)

private theorem unpairNat_even {m : Nat} (hm : 0 < m) (heven : m % 2 = 0) :
    unpairNat m = ((unpairNat (m / 2)).1 + 1, (unpairNat (m / 2)).2) := by
  cases m with
  | zero => omega
  | succ m' =>
    rw [unpairNat]
    simp only [heven, ↓reduceIte]

private theorem unpairNat_pairNat (a b : Nat) : unpairNat (pairNat a b) = (a, b) := by
  induction a with
  | zero =>
    simp only [pairNat, Nat.pow_zero, Nat.one_mul]
    rw [unpairNat]
    have hmod : (2 * b + 1) % 2 ≠ 0 := by omega
    simp only [hmod, ↓reduceIte]
    have hdiv : (2 * b) / 2 = b := by omega
    rw [hdiv]
  | succ a ih =>
    have hpos : 0 < pairNat (a + 1) b := by
      simp only [pairNat]
      have h1 : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow _ 2 (by omega)
      have h2 : 1 ≤ 2 * b + 1 := by omega
      have h3 := Nat.mul_le_mul h1 h2
      omega
    have hmul : pairNat (a + 1) b = 2 * pairNat a b := by
      simp only [pairNat, Nat.pow_succ]
      ac_rfl
    have hmod : pairNat (a + 1) b % 2 = 0 := by omega
    have hdiv : pairNat (a + 1) b / 2 = pairNat a b := by omega
    rw [unpairNat_even hpos hmod, hdiv, ih]

private theorem pairNat_inj {a₁ b₁ a₂ b₂ : Nat}
    (h : pairNat a₁ b₁ = pairNat a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 := congrArg unpairNat h
  rw [unpairNat_pairNat, unpairNat_pairNat] at h1
  exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩

private def encodeTerm : Term → Nat
  | Term.var v => pairNat 0 v
  | Term.zero => pairNat 1 0
  | Term.succ t => pairNat 2 (encodeTerm t)
  | Term.add t₁ t₂ => pairNat 3 (pairNat (encodeTerm t₁) (encodeTerm t₂))
  | Term.mul t₁ t₂ => pairNat 4 (pairNat (encodeTerm t₁) (encodeTerm t₂))
  | Term.half t => pairNat 5 (encodeTerm t)
  | Term.len t => pairNat 6 (encodeTerm t)
  | Term.smash t₁ t₂ => pairNat 7 (pairNat (encodeTerm t₁) (encodeTerm t₂))

private theorem encodeTerm_inj : ∀ {t₁ t₂ : Term}, encodeTerm t₁ = encodeTerm t₂ → t₁ = t₂ := by
  intro t₁
  induction t₁ with
  | var v₁ =>
    intro t₂ h
    cases t₂ with
    | var v₂ =>
      have hp := pairNat_inj h
      rw [hp.2]
    | _ =>
      have hp := pairNat_inj h
      omega
  | zero =>
    intro t₂ h
    cases t₂ with
    | zero => rfl
    | _ =>
      have hp := pairNat_inj h
      omega
  | succ t₁ ih =>
    intro t₂ h
    cases t₂ with
    | succ t₂ =>
      have hp := pairNat_inj h
      rw [ih hp.2]
    | _ =>
      have hp := pairNat_inj h
      omega
  | add t₁ t₁' ih₁ ih₂ =>
    intro t₂ h
    cases t₂ with
    | add t₂ t₂' =>
      have hp := pairNat_inj h
      have hp₂ := pairNat_inj hp.2
      rw [ih₁ hp₂.1, ih₂ hp₂.2]
    | _ =>
      have hp := pairNat_inj h
      omega
  | mul t₁ t₁' ih₁ ih₂ =>
    intro t₂ h
    cases t₂ with
    | mul t₂ t₂' =>
      have hp := pairNat_inj h
      have hp₂ := pairNat_inj hp.2
      rw [ih₁ hp₂.1, ih₂ hp₂.2]
    | _ =>
      have hp := pairNat_inj h
      omega
  | half t₁ ih =>
    intro t₂ h
    cases t₂ with
    | half t₂ =>
      have hp := pairNat_inj h
      rw [ih hp.2]
    | _ =>
      have hp := pairNat_inj h
      omega
  | len t₁ ih =>
    intro t₂ h
    cases t₂ with
    | len t₂ =>
      have hp := pairNat_inj h
      rw [ih hp.2]
    | _ =>
      have hp := pairNat_inj h
      omega
  | smash t₁ t₁' ih₁ ih₂ =>
    intro t₂ h
    cases t₂ with
    | smash t₂ t₂' =>
      have hp := pairNat_inj h
      have hp₂ := pairNat_inj hp.2
      rw [ih₁ hp₂.1, ih₂ hp₂.2]
    | _ =>
      have hp := pairNat_inj h
      omega

private def encodeFormula : Formula → Nat
  | Formula.bot => pairNat 0 0
  | Formula.eq t₁ t₂ => pairNat 1 (pairNat (encodeTerm t₁) (encodeTerm t₂))
  | Formula.le t₁ t₂ => pairNat 2 (pairNat (encodeTerm t₁) (encodeTerm t₂))
  | Formula.imp φ ψ => pairNat 3 (pairNat (encodeFormula φ) (encodeFormula ψ))
  | Formula.all v φ => pairNat 4 (pairNat v (encodeFormula φ))
  | Formula.ball v t φ => pairNat 5 (pairNat v (pairNat (encodeTerm t) (encodeFormula φ)))

private theorem encodeFormula_inj :
    ∀ {φ₁ φ₂ : Formula}, encodeFormula φ₁ = encodeFormula φ₂ → φ₁ = φ₂ := by
  intro φ₁
  induction φ₁ with
  | bot =>
    intro φ₂ h
    cases φ₂ with
    | bot => rfl
    | _ =>
      have hp := pairNat_inj h
      omega
  | eq t₁ t₁' =>
    intro φ₂ h
    cases φ₂ with
    | eq t₂ t₂' =>
      have hp := pairNat_inj h
      have hp₂ := pairNat_inj hp.2
      rw [encodeTerm_inj hp₂.1, encodeTerm_inj hp₂.2]
    | _ =>
      have hp := pairNat_inj h
      omega
  | le t₁ t₁' =>
    intro φ₂ h
    cases φ₂ with
    | le t₂ t₂' =>
      have hp := pairNat_inj h
      have hp₂ := pairNat_inj hp.2
      rw [encodeTerm_inj hp₂.1, encodeTerm_inj hp₂.2]
    | _ =>
      have hp := pairNat_inj h
      omega
  | imp φ₁ ψ₁ ih₁ ih₂ =>
    intro φ₂ h
    cases φ₂ with
    | imp φ₂ ψ₂ =>
      have hp := pairNat_inj h
      have hp₂ := pairNat_inj hp.2
      rw [ih₁ hp₂.1, ih₂ hp₂.2]
    | _ =>
      have hp := pairNat_inj h
      omega
  | all v₁ φ₁ ih =>
    intro φ₂ h
    cases φ₂ with
    | all v₂ φ₂ =>
      have hp := pairNat_inj h
      have hp₂ := pairNat_inj hp.2
      rw [hp₂.1, ih hp₂.2]
    | _ =>
      have hp := pairNat_inj h
      omega
  | ball v₁ t₁ φ₁ ih =>
    intro φ₂ h
    cases φ₂ with
    | ball v₂ t₂ φ₂ =>
      have hp := pairNat_inj h
      have hp₂ := pairNat_inj hp.2
      have hp₃ := pairNat_inj hp₂.2
      rw [hp₂.1, encodeTerm_inj hp₃.1, ih hp₃.2]
    | _ =>
      have hp := pairNat_inj h
      omega

/-! #### Capture-Free Rebinding and Skolem Formula Lifting -/

private def fAnd (φ ψ : Formula) : Formula :=
  Formula.neg (Formula.imp φ (Formula.neg ψ))

private def fOr (φ ψ : Formula) : Formula :=
  Formula.imp (Formula.neg φ) ψ

private theorem holds_fAnd (M : Struct) (ρ : Nat → M.Dom) (φ ψ : Formula) :
    Holds M ρ (fAnd φ ψ) ↔ Holds M ρ φ ∧ Holds M ρ ψ := by
  simp only [fAnd, Formula.neg, Holds]
  constructor
  · intro h
    constructor
    · exact Classical.byContradiction (fun h1 => h (fun h2 _ => h1 h2))
    · exact Classical.byContradiction (fun h2 => h (fun _ h3 => h2 h3))
  · intro ⟨h1, h2⟩ h3
    exact h3 h1 h2

private theorem holds_fOr (M : Struct) (ρ : Nat → M.Dom) (φ ψ : Formula) :
    Holds M ρ (fOr φ ψ) ↔ Holds M ρ φ ∨ Holds M ρ ψ := by
  simp only [fOr, Formula.neg, Holds]
  constructor
  · intro h
    by_cases h1 : Holds M ρ φ
    · exact Or.inl h1
    · exact Or.inr (h h1)
  · intro h h1
    cases h with
    | inl h2 => exact False.elim (h1 h2)
    | inr h2 => exact h2

private theorem holds_ex (M : Struct) (ρ : Nat → M.Dom) (v : Nat) (φ : Formula) :
    Holds M ρ (Formula.ex v φ) ↔ ∃ a : M.Dom, Holds M (updateEnv ρ v a) φ := by
  simp only [Formula.ex, Formula.neg, Holds]
  constructor
  · intro h
    exact Classical.byContradiction (fun hne => h (fun a ha => hne ⟨a, ha⟩))
  · intro ⟨a, ha⟩ hall
    exact hall a ha

private theorem holds_fAnd_std (ρ : Nat → Nat) (φ ψ : Formula) :
    Holds stdStruct ρ (fAnd φ ψ) ↔ Holds stdStruct ρ φ ∧ Holds stdStruct ρ ψ :=
  holds_fAnd stdStruct ρ φ ψ

private theorem holds_fOr_std (ρ : Nat → Nat) (φ ψ : Formula) :
    Holds stdStruct ρ (fOr φ ψ) ↔ Holds stdStruct ρ φ ∨ Holds stdStruct ρ ψ :=
  holds_fOr stdStruct ρ φ ψ

private theorem holds_ex_std (ρ : Nat → Nat) (v : Nat) (φ : Formula) :
    Holds stdStruct ρ (Formula.ex v φ) ↔ ∃ a : Nat, Holds stdStruct (updateEnv ρ v a) φ :=
  holds_ex stdStruct ρ v φ

private def rebindTerm (σ : Nat → Term) : Term → Term
  | Term.var v => σ v
  | Term.zero => Term.zero
  | Term.succ t => Term.succ (rebindTerm σ t)
  | Term.add t₁ t₂ => Term.add (rebindTerm σ t₁) (rebindTerm σ t₂)
  | Term.mul t₁ t₂ => Term.mul (rebindTerm σ t₁) (rebindTerm σ t₂)
  | Term.half t => Term.half (rebindTerm σ t)
  | Term.len t => Term.len (rebindTerm σ t)
  | Term.smash t₁ t₂ => Term.smash (rebindTerm σ t₁) (rebindTerm σ t₂)

private def rebindFormula (σ : Nat → Term) (B : Nat) : Formula → Formula
  | Formula.bot => Formula.bot
  | Formula.eq t₁ t₂ => Formula.eq (rebindTerm σ t₁) (rebindTerm σ t₂)
  | Formula.le t₁ t₂ => Formula.le (rebindTerm σ t₁) (rebindTerm σ t₂)
  | Formula.imp φ ψ => Formula.imp (rebindFormula σ B φ) (rebindFormula σ B ψ)
  | Formula.all w φ =>
    Formula.all B (rebindFormula (updateEnv σ w (Term.var B)) (B + 1) φ)
  | Formula.ball w t φ =>
    Formula.ball B (rebindTerm σ t) (rebindFormula (updateEnv σ w (Term.var B)) (B + 1) φ)

private theorem evalTerm_rebindTerm (M : Struct) (τ : Nat → M.Dom) (σ : Nat → Term) (t : Term) :
    evalTerm M τ (rebindTerm σ t) = evalTerm M (fun v => evalTerm M τ (σ v)) t := by
  induction t with
  | var _ => rfl
  | zero => rfl
  | succ _ ih => simp only [rebindTerm, evalTerm, ih]
  | add _ _ ih₁ ih₂ => simp only [rebindTerm, evalTerm, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp only [rebindTerm, evalTerm, ih₁, ih₂]
  | half _ ih => simp only [rebindTerm, evalTerm, ih]
  | len _ ih => simp only [rebindTerm, evalTerm, ih]
  | smash _ _ ih₁ ih₂ => simp only [rebindTerm, evalTerm, ih₁, ih₂]

private def EnvBelow (σ : Nat → Term) (B : Nat) : Prop :=
  ∀ v u : Nat, termOccurs u (σ v) = true → u < B

private theorem envBelow_update {σ : Nat → Term} {B : Nat} (hB : EnvBelow σ B) (w : Nat) :
    EnvBelow (updateEnv σ w (Term.var B)) (B + 1) := by
  intro v u hu
  by_cases hv : v = w
  · subst hv
    simp only [updateEnv_self, termOccurs, decide_eq_true_eq] at hu
    omega
  · simp only [updateEnv_ne σ hv] at hu
    have := hB v u hu
    omega

private theorem holds_rebindFormula (M : Struct) (φ : Formula) :
    ∀ (σ : Nat → Term) (B : Nat) (τ : Nat → M.Dom), EnvBelow σ B →
      (Holds M τ (rebindFormula σ B φ) ↔ Holds M (fun v => evalTerm M τ (σ v)) φ) := by
  induction φ with
  | bot =>
    intro _ _ _ _
    exact Iff.rfl
  | eq t₁ t₂ =>
    intro σ _ τ _
    simp only [rebindFormula, Holds, evalTerm_rebindTerm]
  | le t₁ t₂ =>
    intro σ _ τ _
    simp only [rebindFormula, Holds, evalTerm_rebindTerm]
  | imp φ ψ ih₁ ih₂ =>
    intro σ B τ hB
    simp only [rebindFormula, Holds]
    rw [ih₁ σ B τ hB, ih₂ σ B τ hB]
  | all w φ ih =>
    intro σ B τ hB
    simp only [rebindFormula, Holds]
    constructor
    · intro h a
      have h1 := (ih (updateEnv σ w (Term.var B)) (B + 1) (updateEnv τ B a)
        (envBelow_update hB w)).mp (h a)
      have hfun : (fun v => evalTerm M (updateEnv τ B a) (updateEnv σ w (Term.var B) v)) =
          updateEnv (fun v => evalTerm M τ (σ v)) w a := by
        funext v
        by_cases hv : v = w
        · subst hv
          simp [updateEnv, evalTerm]
        · simp only [updateEnv, hv, ↓reduceIte]
          apply evalTerm_updateEnv_not_occurs
          cases hc : termOccurs B (σ v)
          · rfl
          · have hlt := hB v B hc
            omega
      rw [hfun] at h1
      exact h1
    · intro h a
      apply (ih (updateEnv σ w (Term.var B)) (B + 1) (updateEnv τ B a)
        (envBelow_update hB w)).mpr
      have hfun : (fun v => evalTerm M (updateEnv τ B a) (updateEnv σ w (Term.var B) v)) =
          updateEnv (fun v => evalTerm M τ (σ v)) w a := by
        funext v
        by_cases hv : v = w
        · subst hv
          simp [updateEnv, evalTerm]
        · simp only [updateEnv, hv, ↓reduceIte]
          apply evalTerm_updateEnv_not_occurs
          cases hc : termOccurs B (σ v)
          · rfl
          · have hlt := hB v B hc
            omega
      rw [hfun]
      exact h a
  | ball w t φ ih =>
    intro σ B τ hB
    simp only [rebindFormula, Holds, evalTerm_rebindTerm]
    constructor
    · intro h a ha
      have h1 := (ih (updateEnv σ w (Term.var B)) (B + 1) (updateEnv τ B a)
        (envBelow_update hB w)).mp (h a ha)
      have hfun : (fun v => evalTerm M (updateEnv τ B a) (updateEnv σ w (Term.var B) v)) =
          updateEnv (fun v => evalTerm M τ (σ v)) w a := by
        funext v
        by_cases hv : v = w
        · subst hv
          simp [updateEnv, evalTerm]
        · simp only [updateEnv, hv, ↓reduceIte]
          apply evalTerm_updateEnv_not_occurs
          cases hc : termOccurs B (σ v)
          · rfl
          · have hlt := hB v B hc
            omega
      rw [hfun] at h1
      exact h1
    · intro h a ha
      apply (ih (updateEnv σ w (Term.var B)) (B + 1) (updateEnv τ B a)
        (envBelow_update hB w)).mpr
      have hfun : (fun v => evalTerm M (updateEnv τ B a) (updateEnv σ w (Term.var B) v)) =
          updateEnv (fun v => evalTerm M τ (σ v)) w a := by
        funext v
        by_cases hv : v = w
        · subst hv
          simp [updateEnv, evalTerm]
        · simp only [updateEnv, hv, ↓reduceIte]
          apply evalTerm_updateEnv_not_occurs
          cases hc : termOccurs B (σ v)
          · rfl
          · have hlt := hB v B hc
            omega
      rw [hfun]
      exact h a ha

/-- Least witness up to `m` on `Nat` using classical decidability (no `Nat.find` needed). -/
private noncomputable def leastWitnessAux (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | m + 1 =>
    letI := Classical.propDecidable
    if P (leastWitnessAux P m) then leastWitnessAux P m else m + 1

private theorem leastWitnessAux_le (P : Nat → Prop) : ∀ m : Nat, leastWitnessAux P m ≤ m := by
  intro m
  induction m with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [leastWitnessAux]
    split
    · exact Nat.le_trans ih (Nat.le_succ k)
    · exact Nat.le_refl (k + 1)

private theorem leastWitnessAux_spec (P : Nat → Prop) :
    ∀ m : Nat, (∃ y : Nat, y ≤ m ∧ P y) →
      P (leastWitnessAux P m) ∧ ∀ z : Nat, z < leastWitnessAux P m → ¬ P z := by
  intro m
  induction m with
  | zero =>
    intro ⟨y, hy, hPy⟩
    have hy0 : y = 0 := by omega
    subst hy0
    simp only [leastWitnessAux]
    exact ⟨hPy, fun _ hz => by omega⟩
  | succ m ih =>
    intro ⟨y, hy, hPy⟩
    by_cases hprev : ∃ z : Nat, z ≤ m ∧ P z
    · have hih := ih hprev
      simp only [leastWitnessAux, if_pos hih.1]
      exact hih
    · have hym : y = m + 1 :=
        Classical.byContradiction (fun hne => hprev ⟨y, by omega, hPy⟩)
      subst hym
      have hnot : ¬ P (leastWitnessAux P m) :=
        fun hP => hprev ⟨leastWitnessAux P m, leastWitnessAux_le P m, hP⟩
      simp only [leastWitnessAux, if_neg hnot]
      exact ⟨hPy, fun z hz hPz => hprev ⟨z, by omega, hPz⟩⟩

private noncomputable def leastWitness (P : Nat → Prop) : Nat :=
  letI := Classical.propDecidable
  if h : ∃ y : Nat, P y then leastWitnessAux P (Classical.choose h) else 0

private theorem leastWitness_spec {P : Nat → Prop} (h : ∃ y : Nat, P y) :
    P (leastWitness P) ∧ ∀ z : Nat, z < leastWitness P → ¬ P z := by
  simp only [leastWitness, dif_pos h]
  exact leastWitnessAux_spec P (Classical.choose h)
    ⟨Classical.choose h, Nat.le_refl _, Classical.choose_spec h⟩

private theorem leastWitness_eq_zero {P : Nat → Prop} (h : ¬ ∃ y : Nat, P y) :
    leastWitness P = 0 := by
  simp only [leastWitness, dif_neg h]

private noncomputable def quotOut {s : Setoid Formula} (q : Quotient s) : Formula :=
  Classical.choose (Quotient.exists_rep q)

private theorem quotOut_eq {s : Setoid Formula} (q : Quotient s) :
    Quotient.mk s (quotOut q) = q :=
  Classical.choose_spec (Quotient.exists_rep q)

/-- Definable Skolem function associated with a formula `ψ(x, y)`. -/
private noncomputable def skolemFun (ψ : Formula) (n : Nat) : Nat :=
  leastWitness (fun y => Holds stdStruct (pairEnv n y) ψ)

private def pairSubst (xVar yVar : Nat) : Nat → Term
  | 0 => Term.var xVar
  | 1 => Term.var yVar
  | _ => Term.zero

private theorem envBelow_pairSubst (xVar yVar B : Nat) (hx : xVar < B) (hy : yVar < B) :
    EnvBelow (pairSubst xVar yVar) B := by
  intro v u hu
  match v with
  | 0 =>
    simp only [pairSubst, termOccurs, decide_eq_true_eq] at hu
    omega
  | 1 =>
    simp only [pairSubst, termOccurs, decide_eq_true_eq] at hu
    omega
  | _ + 2 =>
    simp only [pairSubst, termOccurs] at hu
    cases hu

private theorem eval_pairSubst (τ : Nat → Nat) (xVar yVar : Nat) :
    (fun v => evalTerm stdStruct τ (pairSubst xVar yVar v)) = pairEnv (τ xVar) (τ yVar) := by
  funext v
  match v with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

/-- Formula expressing `yVar = skolemFun ψ xVar` in `stdStruct`. -/
private def isSkolemFormula (ψ : Formula) (xVar yVar : Nat) : Formula :=
  let zVar := max xVar yVar + 1
  let ψ_xy := rebindFormula (pairSubst xVar yVar) zVar ψ
  let ψ_xz := rebindFormula (pairSubst xVar zVar) (zVar + 1) ψ
  fOr
    (fAnd ψ_xy
      (Formula.ball zVar (Term.var yVar)
        (fOr (Formula.eq (Term.var zVar) (Term.var yVar)) (Formula.neg ψ_xz))))
    (fAnd (Formula.all zVar (Formula.neg ψ_xz)) (Formula.eq (Term.var yVar) Term.zero))

private theorem holds_isSkolemFormula (ψ : Formula) (xVar yVar : Nat) (τ : Nat → Nat) :
    Holds stdStruct τ (isSkolemFormula ψ xVar yVar) ↔ τ yVar = skolemFun ψ (τ xVar) := by
  let zVar := max xVar yVar + 1
  have hxz : xVar < zVar := by omega
  have hyz : yVar < zVar := by omega
  have hne_xz : xVar ≠ zVar := by omega
  have hne_yz : yVar ≠ zVar := by omega
  simp only [isSkolemFormula]
  rw [holds_fOr_std, holds_fAnd_std, holds_fAnd_std]
  simp only [Holds, Formula.neg, evalTerm]
  rw [holds_rebindFormula stdStruct ψ (pairSubst xVar yVar) zVar τ
        (envBelow_pairSubst xVar yVar zVar hxz hyz),
      eval_pairSubst]
  have hxz_eval : ∀ a : Nat,
      Holds stdStruct (updateEnv τ zVar a) (rebindFormula (pairSubst xVar zVar) (zVar + 1) ψ) ↔
      Holds stdStruct (pairEnv (τ xVar) a) ψ := by
    intro a
    rw [holds_rebindFormula stdStruct ψ (pairSubst xVar zVar) (zVar + 1) (updateEnv τ zVar a)
          (envBelow_pairSubst xVar zVar (zVar + 1) (by omega) (by omega))]
    apply holds_congr
    intro v _
    match v with
    | 0 => exact updateEnv_ne τ hne_xz a
    | 1 => exact updateEnv_self τ zVar a
    | _ + 2 => rfl
  by_cases hex : ∃ y : Nat, Holds stdStruct (pairEnv (τ xVar) y) ψ
  · have hspec := leastWitness_spec hex
    change Holds stdStruct (pairEnv (τ xVar) (skolemFun ψ (τ xVar))) ψ ∧
           ∀ z, z < skolemFun ψ (τ xVar) → ¬ Holds stdStruct (pairEnv (τ xVar) z) ψ at hspec
    constructor
    · intro h
      cases h with
      | inl hleft =>
        have hle1 : skolemFun ψ (τ xVar) ≤ τ yVar :=
          Classical.byContradiction (fun hgt => hspec.2 (τ yVar) (by omega) hleft.1)
        have hle2 : τ yVar ≤ skolemFun ψ (τ xVar) :=
          Classical.byContradiction (fun hgt => by
            have hstep := (holds_fOr stdStruct _ _ _).mp (hleft.2 (skolemFun ψ (τ xVar)) hle1)
            dsimp only [Holds, evalTerm, updateEnv] at hstep
            cases hstep with
            | inl heq =>
              have hne_yz' : yVar ≠ max xVar yVar + 1 := by omega
              have h1 : (if max xVar yVar + 1 = max xVar yVar + 1 then skolemFun ψ (τ xVar) else τ (max xVar yVar + 1)) =
                  skolemFun ψ (τ xVar) := if_pos rfl
              have h2 : (if yVar = max xVar yVar + 1 then skolemFun ψ (τ xVar) else τ yVar) = τ yVar :=
                if_neg hne_yz'
              have heq' : skolemFun ψ (τ xVar) = τ yVar := Eq.trans h1.symm (Eq.trans heq h2)
              omega
            | inr hneg =>
              exact hneg ((hxz_eval (skolemFun ψ (τ xVar))).mpr hspec.1))
        omega
      | inr hright =>
        rcases hex with ⟨y, hy⟩
        exact False.elim (hright.1 y ((hxz_eval y).mpr hy))
    · intro heq
      left
      rw [heq]
      refine ⟨hspec.1, fun (a : Nat) (ha : a ≤ skolemFun ψ (τ xVar)) => ?_⟩
      apply (holds_fOr stdStruct _ _ _).mpr
      dsimp only [Holds, evalTerm, updateEnv]
      have hne_yz' : yVar ≠ max xVar yVar + 1 := by omega
      simp only [↓reduceIte, hne_yz']
      by_cases hEq : a = skolemFun ψ (τ xVar)
      · exact Or.inl (hEq.trans heq.symm)
      · exact Or.inr (fun h => hspec.2 a (by omega) ((hxz_eval a).mp h))
  · have hzero : skolemFun ψ (τ xVar) = 0 := leastWitness_eq_zero hex
    rw [hzero]
    constructor
    · intro h
      cases h with
      | inl hleft => exact False.elim (hex ⟨τ yVar, hleft.1⟩)
      | inr hright => exact hright.2
    · intro heq
      right
      refine ⟨fun a ha => hex ⟨a, (hxz_eval a).mp ha⟩, heq⟩

private def termVarBound : Term → Nat
  | Term.var v => v + 1
  | Term.zero => 0
  | Term.succ t => termVarBound t
  | Term.add t₁ t₂ => max (termVarBound t₁) (termVarBound t₂)
  | Term.mul t₁ t₂ => max (termVarBound t₁) (termVarBound t₂)
  | Term.half t => termVarBound t
  | Term.len t => termVarBound t
  | Term.smash t₁ t₂ => max (termVarBound t₁) (termVarBound t₂)

private theorem termOccurs_lt_bound (v : Nat) (t : Term) (h : termOccurs v t = true) :
    v < termVarBound t := by
  induction t with
  | var w =>
    simp only [termOccurs, decide_eq_true_eq] at h
    simp only [termVarBound]; omega
  | zero => simp [termOccurs] at h
  | succ t ih => exact ih h
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [termOccurs, Bool.or_eq_true] at h
    simp only [termVarBound]
    cases h with
    | inl h1 => exact Nat.lt_of_lt_of_le (ih₁ h1) (Nat.le_max_left _ _)
    | inr h2 => exact Nat.lt_of_lt_of_le (ih₂ h2) (Nat.le_max_right _ _)
  | mul t₁ t₂ ih₁ ih₂ =>
    simp only [termOccurs, Bool.or_eq_true] at h
    simp only [termVarBound]
    cases h with
    | inl h1 => exact Nat.lt_of_lt_of_le (ih₁ h1) (Nat.le_max_left _ _)
    | inr h2 => exact Nat.lt_of_lt_of_le (ih₂ h2) (Nat.le_max_right _ _)
  | half t ih => exact ih h
  | len t ih => exact ih h
  | smash t₁ t₂ ih₁ ih₂ =>
    simp only [termOccurs, Bool.or_eq_true] at h
    simp only [termVarBound]
    cases h with
    | inl h1 => exact Nat.lt_of_lt_of_le (ih₁ h1) (Nat.le_max_left _ _)
    | inr h2 => exact Nat.lt_of_lt_of_le (ih₂ h2) (Nat.le_max_right _ _)

private def formulaVarBound : Formula → Nat
  | Formula.bot => 0
  | Formula.eq t₁ t₂ => max (termVarBound t₁) (termVarBound t₂)
  | Formula.le t₁ t₂ => max (termVarBound t₁) (termVarBound t₂)
  | Formula.imp φ ψ => max (formulaVarBound φ) (formulaVarBound ψ)
  | Formula.all w φ => max (w + 1) (formulaVarBound φ)
  | Formula.ball w t φ => max (w + 1) (max (termVarBound t) (formulaVarBound φ))

private theorem freeIn_lt_bound (v : Nat) (φ : Formula) (h : freeIn v φ = true) :
    v < formulaVarBound φ := by
  induction φ with
  | bot => simp [freeIn] at h
  | eq t₁ t₂ =>
    simp only [freeIn, Bool.or_eq_true] at h
    simp only [formulaVarBound]
    cases h with
    | inl h1 => exact Nat.lt_of_lt_of_le (termOccurs_lt_bound v t₁ h1) (Nat.le_max_left _ _)
    | inr h2 => exact Nat.lt_of_lt_of_le (termOccurs_lt_bound v t₂ h2) (Nat.le_max_right _ _)
  | le t₁ t₂ =>
    simp only [freeIn, Bool.or_eq_true] at h
    simp only [formulaVarBound]
    cases h with
    | inl h1 => exact Nat.lt_of_lt_of_le (termOccurs_lt_bound v t₁ h1) (Nat.le_max_left _ _)
    | inr h2 => exact Nat.lt_of_lt_of_le (termOccurs_lt_bound v t₂ h2) (Nat.le_max_right _ _)
  | imp φ ψ ih₁ ih₂ =>
    simp only [freeIn, Bool.or_eq_true] at h
    simp only [formulaVarBound]
    cases h with
    | inl h1 => exact Nat.lt_of_lt_of_le (ih₁ h1) (Nat.le_max_left _ _)
    | inr h2 => exact Nat.lt_of_lt_of_le (ih₂ h2) (Nat.le_max_right _ _)
  | all w φ ih =>
    simp only [freeIn] at h
    by_cases hw : w = v
    · simp [hw] at h
    · simp only [hw, ↓reduceIte] at h
      simp only [formulaVarBound]
      exact Nat.lt_of_lt_of_le (ih h) (Nat.le_max_right _ _)
  | ball w t φ ih =>
    simp only [freeIn, Bool.or_eq_true] at h
    simp only [formulaVarBound]
    cases h with
    | inl ht =>
      exact Nat.lt_of_lt_of_le (termOccurs_lt_bound v t ht)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    | inr hφ =>
      by_cases hw : w = v
      · simp [hw] at hφ
      · simp only [hw, ↓reduceIte] at hφ
        exact Nat.lt_of_lt_of_le (ih hφ)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

/-- Existential prefix over variables `offset, offset + 1, ..., offset + m - 1`. -/
private def exPrefix (offset : Nat) : Nat → Formula → Formula
  | 0, ψ => ψ
  | m + 1, ψ => Formula.ex (offset + m) (exPrefix offset m ψ)

private theorem holds_exPrefix (offset : Nat) :
    ∀ (m : Nat) (τ : Nat → Nat) (ψ : Formula),
      Holds stdStruct τ (exPrefix offset m ψ) ↔
      ∃ f : Nat → Nat,
        Holds stdStruct (fun v => if offset ≤ v ∧ v < offset + m then f v else τ v) ψ := by
  intro m
  induction m with
  | zero =>
    intro τ ψ
    simp only [exPrefix]
    constructor
    · intro h
      refine ⟨fun _ => 0, ?_⟩
      have hfun : (fun v => if offset ≤ v ∧ v < offset + 0 then (0 : Nat) else τ v) = τ := by
        funext v
        have hfalse : ¬ (offset ≤ v ∧ v < offset + 0) := by omega
        exact if_neg hfalse
      exact (holds_congr stdStruct ψ (fun v _ => congrFun hfun v)).mpr h
    · intro ⟨f, hf⟩
      have hfun : (fun v => if offset ≤ v ∧ v < offset + 0 then f v else τ v) = τ := by
        funext v
        have hfalse : ¬ (offset ≤ v ∧ v < offset + 0) := by omega
        exact if_neg hfalse
      exact (holds_congr stdStruct ψ (fun v _ => congrFun hfun v)).mp hf
  | succ m ih =>
    intro τ ψ
    simp only [exPrefix]
    rw [holds_ex_std]
    constructor
    · intro ⟨a, ha⟩
      rcases (ih (updateEnv τ (offset + m) a) ψ).mp ha with ⟨f, hf⟩
      refine ⟨updateEnv f (offset + m) a, ?_⟩
      have hfun : (fun v => if offset ≤ v ∧ v < offset + (m + 1) then
            updateEnv f (offset + m) a v else τ v) =
          (fun v => if offset ≤ v ∧ v < offset + m then
            f v else updateEnv τ (offset + m) a v) := by
        funext v
        by_cases h1 : offset ≤ v ∧ v < offset + m
        · have h2 : offset ≤ v ∧ v < offset + (m + 1) := by omega
          have h3 : v ≠ offset + m := by omega
          simp [h1, h2, updateEnv, h3]
        · by_cases h2 : v = offset + m
          · subst h2
            have h3 : offset ≤ offset + m ∧ offset + m < offset + (m + 1) := by omega
            simp [h3, updateEnv]
          · have h3 : ¬ (offset ≤ v ∧ v < offset + (m + 1)) := by omega
            simp [h1, h3, updateEnv, h2]
      exact (holds_congr stdStruct ψ (fun v _ => congrFun hfun v)).mpr hf
    · intro ⟨f, hf⟩
      refine ⟨f (offset + m), (ih (updateEnv τ (offset + m) (f (offset + m))) ψ).mpr ⟨f, ?_⟩⟩
      have hfun : (fun v => if offset ≤ v ∧ v < offset + m then
            f v else updateEnv τ (offset + m) (f (offset + m)) v) =
          (fun v => if offset ≤ v ∧ v < offset + (m + 1) then f v else τ v) := by
        funext v
        by_cases h1 : offset ≤ v ∧ v < offset + m
        · have h2 : offset ≤ v ∧ v < offset + (m + 1) := by omega
          simp [h1, h2]
        · by_cases h2 : v = offset + m
          · subst h2
            have h3 : offset ≤ offset + m ∧ offset + m < offset + (m + 1) := by omega
            simp [h3, updateEnv]
          · have h3 : ¬ (offset ≤ v ∧ v < offset + (m + 1)) := by omega
            simp [h1, h3, updateEnv, h2]
      exact (holds_congr stdStruct ψ (fun v _ => congrFun hfun v)).mpr hf

private def conjSkolem (offset : Nat) (ρ : Nat → Formula) : Nat → Formula
  | 0 => Formula.eq Term.zero Term.zero
  | m + 1 => fAnd (conjSkolem offset ρ m) (isSkolemFormula (ρ m) 0 (offset + m))

private theorem holds_conjSkolem (offset : Nat) (ρ : Nat → Formula) (τ : Nat → Nat) :
    ∀ m : Nat,
      Holds stdStruct τ (conjSkolem offset ρ m) ↔
      ∀ i : Nat, i < m → τ (offset + i) = skolemFun (ρ i) (τ 0) := by
  intro m
  induction m with
  | zero =>
    simp [conjSkolem, Holds]
  | succ m ih =>
    simp only [conjSkolem]
    rw [holds_fAnd_std, ih, holds_isSkolemFormula]
    constructor
    · intro ⟨h1, h2⟩ i hi
      by_cases hlt : i < m
      · exact h1 i hlt
      · have heq : i = m := by omega
        subst heq
        exact h2
    · intro h
      exact ⟨fun i hi => h i (by omega), h m (by omega)⟩

/-- Lift a formula `χ` under Skolem-formula assignment `ρ` to a 1-variable
    formula in variable `0`. -/
private def liftFormula (ρ : Nat → Formula) (χ : Formula) : Formula :=
  let K := formulaVarBound χ
  let σ : Nat → Term := fun v => if v < K then Term.var (1 + v) else Term.zero
  exPrefix 1 K (fAnd (conjSkolem 1 ρ K) (rebindFormula σ (1 + K) χ))

private theorem holds_liftFormula (ρ : Nat → Formula) (χ : Formula) (n : Nat) :
    Holds stdStruct (fun _ => n) (liftFormula ρ χ) ↔
    Holds stdStruct (fun v => skolemFun (ρ v) n) χ := by
  let K := formulaVarBound χ
  let σ : Nat → Term := fun v => if v < K then Term.var (1 + v) else Term.zero
  have hB : EnvBelow σ (1 + K) := by
    intro v u hu
    by_cases hv : v < K
    · simp only [σ, hv, ↓reduceIte, termOccurs, decide_eq_true_eq] at hu
      omega
    · simp only [σ, hv, ↓reduceIte, termOccurs] at hu
      cases hu
  simp only [liftFormula]
  rw [holds_exPrefix]
  constructor
  · intro ⟨f, hf⟩
    rcases (holds_fAnd stdStruct _ _ _).mp hf with ⟨hsk0, hreb0⟩
    have hsk := (holds_conjSkolem 1 ρ (fun v => if 1 ≤ v ∧ v < 1 + K then f v else n) K).mp hsk0
    have hreb := (holds_rebindFormula stdStruct χ σ (1 + K) _ hB).mp hreb0
    have h0 : (if 1 ≤ (0 : Nat) ∧ (0 : Nat) < 1 + K then f 0 else n) = n := by simp
    apply (holds_congr stdStruct χ (fun v hv => ?_)).mp hreb
    have hlt : v < K := freeIn_lt_bound v χ hv
    simp only [σ, hlt, ↓reduceIte, evalTerm]
    have hskv := hsk v hlt
    rw [h0] at hskv
    exact hskv
  · intro h
    refine ⟨fun u => skolemFun (ρ (u - 1)) n, (holds_fAnd stdStruct _ _ _).mpr ⟨?_, ?_⟩⟩
    · apply (holds_conjSkolem 1 ρ _ K).mpr
      intro i hi
      have hcond : 1 ≤ 1 + i ∧ 1 + i < 1 + formulaVarBound χ := by omega
      have h0 : (if 1 ≤ (0 : Nat) ∧ (0 : Nat) < 1 + formulaVarBound χ then skolemFun (ρ (0 - 1)) n else n) = n := by
        simp
      exact Eq.trans (if_pos hcond)
        (Eq.trans (congrArg (fun k => skolemFun (ρ k) n) (by omega : 1 + i - 1 = i))
          (congrArg (skolemFun (ρ i)) h0.symm))
    · apply (holds_rebindFormula stdStruct χ σ (1 + K) _ hB).mpr
      apply (holds_congr stdStruct χ (fun v hv => ?_)).mpr h
      have hlt : v < K := freeIn_lt_bound v χ hv
      simp only [σ, hlt, ↓reduceIte, evalTerm]
      have hcond : 1 ≤ 1 + v ∧ 1 + v < 1 + formulaVarBound χ := by omega
      exact Eq.trans (if_pos hcond)
        (congrArg (fun k => skolemFun (ρ k) n) (by omega : 1 + v - 1 = v))

/-- Formula in `(x=var 0, y=var 1)` expressing `Holds stdStruct (updateEnv (skolemFun ∘ ρ) v y) χ`. -/
private def witnessFormula (ρ : Nat → Formula) (v : Nat) (χ : Formula) : Formula :=
  let K := formulaVarBound χ
  let σ : Nat → Term := fun w => if w = v then Term.var 1 else if w < K then Term.var (2 + w) else Term.zero
  exPrefix 2 K (fAnd (conjSkolem 2 ρ K) (rebindFormula σ (2 + K) χ))

private theorem holds_witnessFormula (ρ : Nat → Formula) (v : Nat) (χ : Formula) (n y : Nat) :
    Holds stdStruct (pairEnv n y) (witnessFormula ρ v χ) ↔
    Holds stdStruct (updateEnv (fun w => skolemFun (ρ w) n) v y) χ := by
  let K := formulaVarBound χ
  let σ : Nat → Term := fun w => if w = v then Term.var 1 else if w < K then Term.var (2 + w) else Term.zero
  have hB : EnvBelow σ (2 + K) := by
    intro w u hu
    by_cases hwv : w = v
    · simp only [σ, hwv, ↓reduceIte, termOccurs, decide_eq_true_eq] at hu
      omega
    · by_cases hwK : w < K
      · simp only [σ, hwv, hwK, ↓reduceIte, termOccurs, decide_eq_true_eq] at hu
        omega
      · simp only [σ, hwv, hwK, ↓reduceIte, termOccurs] at hu
        cases hu
  simp only [witnessFormula]
  rw [holds_exPrefix]
  constructor
  · intro ⟨f, hf⟩
    rcases (holds_fAnd stdStruct _ _ _).mp hf with ⟨hsk0, hreb0⟩
    have hsk := (holds_conjSkolem 2 ρ (fun w => if 2 ≤ w ∧ w < 2 + K then f w else pairEnv n y w) K).mp hsk0
    have hreb := (holds_rebindFormula stdStruct χ σ (2 + K) _ hB).mp hreb0
    have h0 : (if 2 ≤ (0 : Nat) ∧ (0 : Nat) < 2 + K then f 0 else pairEnv n y 0) = n := by
      simp [pairEnv]
    have h1 : (if 2 ≤ (1 : Nat) ∧ (1 : Nat) < 2 + K then f 1 else pairEnv n y 1) = y := by
      simp [pairEnv]
    apply (holds_congr stdStruct χ (fun w hw => ?_)).mp hreb
    by_cases hwv : w = v
    · subst hwv
      dsimp only [updateEnv]
      simp only [σ, ↓reduceIte, evalTerm]
      exact h1
    · have hlt : w < K := freeIn_lt_bound w χ hw
      dsimp only [updateEnv]
      simp only [σ, hwv, hlt, ↓reduceIte, evalTerm]
      have hskw := hsk w hlt
      rw [h0] at hskw
      exact hskw
  · intro h
    refine ⟨fun u => skolemFun (ρ (u - 2)) n, (holds_fAnd stdStruct _ _ _).mpr ⟨?_, ?_⟩⟩
    · apply (holds_conjSkolem 2 ρ _ K).mpr
      intro i hi
      have h0 : (if 2 ≤ (0 : Nat) ∧ (0 : Nat) < 2 + formulaVarBound χ then skolemFun (ρ (0 - 2)) n else pairEnv n y 0) = n := by
        simp [pairEnv]
      have hcond : 2 ≤ 2 + i ∧ 2 + i < 2 + formulaVarBound χ := by omega
      exact Eq.trans (if_pos hcond)
        (Eq.trans (congrArg (fun k => skolemFun (ρ k) n) (by omega : 2 + i - 2 = i))
          (congrArg (skolemFun (ρ i)) h0.symm))
    · apply (holds_rebindFormula stdStruct χ σ (2 + K) _ hB).mpr
      have h1 : (if 2 ≤ (1 : Nat) ∧ (1 : Nat) < 2 + K then skolemFun (ρ (1 - 2)) n else pairEnv n y 1) = y := by
        simp [pairEnv]
      apply (holds_congr stdStruct χ (fun w hw => ?_)).mpr h
      by_cases hwv : w = v
      · subst hwv
        dsimp only [updateEnv]
        simp only [σ, ↓reduceIte, evalTerm]
        exact h1
      · have hlt : w < K := freeIn_lt_bound w χ hw
        dsimp only [updateEnv]
        simp only [σ, hwv, hlt, ↓reduceIte, evalTerm]
        have hcond : 2 ≤ 2 + w ∧ 2 + w < 2 + formulaVarBound χ := by omega
        exact Eq.trans (if_pos hcond)
          (congrArg (fun k => skolemFun (ρ k) n) (by omega : 2 + w - 2 = w))

/-- Formula in `(x=var 0, y=var 1)` expressing
    `y ≤ evalTerm stdStruct (skolemFun ∘ ρ) t ∧ ¬ Holds stdStruct (updateEnv (skolemFun ∘ ρ) v y) χ`. -/
private def witnessFormulaBall (ρ : Nat → Formula) (v : Nat) (t : Term) (χ : Formula) : Formula :=
  let K := max (termVarBound t) (formulaVarBound χ)
  let σt : Nat → Term := fun w => if w < K then Term.var (2 + w) else Term.zero
  let σφ : Nat → Term := fun w => if w = v then Term.var 1 else if w < K then Term.var (2 + w) else Term.zero
  exPrefix 2 K
    (fAnd (conjSkolem 2 ρ K)
      (fAnd (Formula.le (Term.var 1) (rebindTerm σt t))
            (Formula.neg (rebindFormula σφ (2 + K) χ))))

private theorem holds_witnessFormulaBall (ρ : Nat → Formula) (v : Nat) (t : Term) (χ : Formula)
    (n y : Nat) :
    Holds stdStruct (pairEnv n y) (witnessFormulaBall ρ v t χ) ↔
    y ≤ evalTerm stdStruct (fun w => skolemFun (ρ w) n) t ∧
    ¬ Holds stdStruct (updateEnv (fun w => skolemFun (ρ w) n) v y) χ := by
  let K := max (termVarBound t) (formulaVarBound χ)
  let σt : Nat → Term := fun w => if w < K then Term.var (2 + w) else Term.zero
  let σφ : Nat → Term := fun w => if w = v then Term.var 1 else if w < K then Term.var (2 + w) else Term.zero
  have hB : EnvBelow σφ (2 + K) := by
    intro w u hu
    by_cases hwv : w = v
    · simp only [σφ, hwv, ↓reduceIte, termOccurs, decide_eq_true_eq] at hu
      omega
    · by_cases hwK : w < K
      · simp only [σφ, hwv, hwK, ↓reduceIte, termOccurs, decide_eq_true_eq] at hu
        omega
      · simp only [σφ, hwv, hwK, ↓reduceIte, termOccurs] at hu
        cases hu
  simp only [witnessFormulaBall]
  rw [holds_exPrefix]
  constructor
  · intro ⟨f, hf⟩
    rcases (holds_fAnd stdStruct _ _ _).mp hf with ⟨hsk0, hrest⟩
    have hsk := (holds_conjSkolem 2 ρ (fun w => if 2 ≤ w ∧ w < 2 + K then f w else pairEnv n y w) K).mp hsk0
    rcases (holds_fAnd stdStruct _ _ _).mp hrest with ⟨hle, hneg⟩
    have h0 : (if 2 ≤ (0 : Nat) ∧ (0 : Nat) < 2 + K then f 0 else pairEnv n y 0) = n := by
      simp [pairEnv]
    have h1 : (if 2 ≤ (1 : Nat) ∧ (1 : Nat) < 2 + K then f 1 else pairEnv n y 1) = y := by
      simp [pairEnv]
    simp only [Holds, evalTerm, evalTerm_rebindTerm] at hle
    change (if 2 ≤ (1 : Nat) ∧ (1 : Nat) < 2 + K then f 1 else pairEnv n y 1) ≤ _ at hle
    rw [h1] at hle
    have ht_eq : evalTerm stdStruct (fun w => evalTerm stdStruct
        (fun u => if 2 ≤ u ∧ u < 2 + K then f u else pairEnv n y u) (σt w)) t =
        evalTerm stdStruct (fun w => skolemFun (ρ w) n) t := by
      apply evalTerm_congr
      intro w hw
      have hlt : w < K := Nat.lt_of_lt_of_le (termOccurs_lt_bound w t hw) (Nat.le_max_left _ _)
      simp only [σt, hlt, ↓reduceIte, evalTerm]
      have := hsk w hlt
      rw [h0] at this
      exact this
    rw [ht_eq] at hle
    refine ⟨hle, fun hχ => hneg ?_⟩
    rw [holds_rebindFormula stdStruct χ σφ (2 + K) _ hB]
    apply (holds_congr stdStruct χ (fun w hw => ?_)).mpr hχ
    by_cases hwv : w = v
    · subst hwv
      dsimp only [updateEnv]
      simp only [σφ, ↓reduceIte, evalTerm]
      exact h1
    · have hlt : w < K := Nat.lt_of_lt_of_le (freeIn_lt_bound w χ hw) (Nat.le_max_right _ _)
      dsimp only [updateEnv]
      simp only [σφ, hwv, hlt, ↓reduceIte, evalTerm]
      have := hsk w hlt
      rw [h0] at this
      exact this
  · intro ⟨hle, hneg⟩
    refine ⟨fun u => skolemFun (ρ (u - 2)) n,
      (holds_fAnd stdStruct _ _ _).mpr ⟨(holds_conjSkolem 2 ρ _ K).mpr ?_,
        (holds_fAnd stdStruct _ _ _).mpr ⟨?_, ?_⟩⟩⟩
    · intro i hi
      have h0 : (if 2 ≤ (0 : Nat) ∧ (0 : Nat) < 2 + max (termVarBound t) (formulaVarBound χ) then skolemFun (ρ (0 - 2)) n else pairEnv n y 0) = n := by
        simp [pairEnv]
      have hcond : 2 ≤ 2 + i ∧ 2 + i < 2 + max (termVarBound t) (formulaVarBound χ) := by omega
      exact Eq.trans (if_pos hcond)
        (Eq.trans (congrArg (fun k => skolemFun (ρ k) n) (by omega : 2 + i - 2 = i))
          (congrArg (skolemFun (ρ i)) h0.symm))
    · have h1 : (if 2 ≤ (1 : Nat) ∧ (1 : Nat) < 2 + K then skolemFun (ρ (1 - 2)) n else pairEnv n y 1) = y := by
        simp [pairEnv]
      simp only [Holds, evalTerm, evalTerm_rebindTerm]
      change (if 2 ≤ (1 : Nat) ∧ (1 : Nat) < 2 + K then skolemFun (ρ (1 - 2)) n else pairEnv n y 1) ≤ _
      rw [h1]
      have ht_eq : evalTerm stdStruct (fun w => evalTerm stdStruct
          (fun u => if 2 ≤ u ∧ u < 2 + K then skolemFun (ρ (u - 2)) n else pairEnv n y u) (σt w)) t =
          evalTerm stdStruct (fun w => skolemFun (ρ w) n) t := by
        apply evalTerm_congr
        intro w hw
        have hlt : w < K := Nat.lt_of_lt_of_le (termOccurs_lt_bound w t hw) (Nat.le_max_left _ _)
        simp only [σt, hlt, ↓reduceIte, evalTerm]
        have hcond : 2 ≤ 2 + w ∧ 2 + w < 2 + K := by omega
        exact Eq.trans (if_pos hcond)
          (congrArg (fun k => skolemFun (ρ k) n) (by omega : 2 + w - 2 = w))
      rw [ht_eq]
      exact hle
    · intro h
      have h1 : (if 2 ≤ (1 : Nat) ∧ (1 : Nat) < 2 + K then skolemFun (ρ (1 - 2)) n else pairEnv n y 1) = y := by
        simp [pairEnv]
      rw [holds_rebindFormula stdStruct χ σφ (2 + K) _ hB] at h
      apply hneg
      apply (holds_congr stdStruct χ (fun w hw => ?_)).mp h
      by_cases hwv : w = v
      · subst hwv
        dsimp only [updateEnv]
        simp only [σφ, ↓reduceIte, evalTerm]
        exact h1
      · have hlt : w < K := Nat.lt_of_lt_of_le (freeIn_lt_bound w χ hw) (Nat.le_max_right _ _)
        dsimp only [updateEnv]
        simp only [σφ, hwv, hlt, ↓reduceIte, evalTerm]
        have hcond : 2 ≤ 2 + w ∧ 2 + w < 2 + max (termVarBound t) (formulaVarBound χ) := by omega
        exact Eq.trans (if_pos hcond)
          (congrArg (fun k => skolemFun (ρ k) n) (by omega : 2 + w - 2 = w))

/-! #### Nested Cofinal Ultrafilter Chain (No Zorn's Lemma) -/

private def HasInfInter (A : Nat → Nat → Prop) (S : Nat → Prop) : Prop :=
  ∀ k B : Nat, ∃ n : Nat, B ≤ n ∧ S n ∧ A k n

private theorem hasInfInter_split {A : Nat → Nat → Prop} {S : Nat → Prop}
    (hAnti : ∀ k₁ k₂ n, k₁ ≤ k₂ → A k₂ n → A k₁ n)
    (hS : HasInfInter A S) (P : Nat → Prop) :
    HasInfInter A (fun n => S n ∧ P n) ∨ HasInfInter A (fun n => S n ∧ ¬ P n) := by
  by_cases h : HasInfInter A (fun n => S n ∧ P n)
  · exact Or.inl h
  · right
    have hnot : ∃ k₀ B₀ : Nat, ∀ n : Nat, B₀ ≤ n → S n → A k₀ n → ¬ P n :=
      Classical.byContradiction (fun hall =>
        h (fun k B => Classical.byContradiction (fun hnone =>
          hall ⟨k, B, fun n hn hSn hAn hPn => hnone ⟨n, hn, ⟨hSn, hPn⟩, hAn⟩⟩)))
    rcases hnot with ⟨k₀, B₀, hbad⟩
    intro k B
    rcases hS (max k k₀) (max B B₀) with ⟨n, hn, hSn, hAn⟩
    refine ⟨n, Nat.le_trans (Nat.le_max_left B B₀) hn,
      ⟨hSn, hbad n (Nat.le_trans (Nat.le_max_right B B₀) hn) hSn
        (hAnti k₀ (max k k₀) n (Nat.le_max_right k k₀) hAn)⟩,
      hAnti k (max k k₀) n (Nat.le_max_left k k₀) hAn⟩

private noncomputable def stepSet (A : Nat → Nat → Prop) (S : Nat → Prop) (k : Nat) : Nat → Prop :=
  letI := Classical.propDecidable
  if h : ∃ θ : Formula, encodeFormula θ = k then
    let θ := Classical.choose h
    let P : Nat → Prop := fun n => Holds stdStruct (fun _ => n) θ
    if HasInfInter A (fun n => S n ∧ P n) then
      fun n => S n ∧ P n
    else
      fun n => S n ∧ ¬ P n
  else
    S

private noncomputable def chainSet (A : Nat → Nat → Prop) : Nat → (Nat → Prop)
  | 0 => fun n => 2 ≤ n
  | k + 1 => stepSet A (chainSet A k) k

private theorem chainSet_mono (A : Nat → Nat → Prop) :
    ∀ {k₁ k₂ n : Nat}, k₁ ≤ k₂ → chainSet A k₂ n → chainSet A k₁ n := by
  intro k₁ k₂ n hle
  induction hle with
  | refl => exact id
  | @step m _ ih =>
    intro h
    apply ih
    simp only [chainSet, stepSet] at h
    split at h
    · split at h
      · exact h.1
      · exact h.1
    · exact h

private theorem chainSet_ge_two (A : Nat → Nat → Prop) (k n : Nat) (h : chainSet A k n) :
    2 ≤ n :=
  chainSet_mono A (Nat.zero_le k) h

private theorem chainSet_hasInfInter {A : Nat → Nat → Prop}
    (hAnti : ∀ k₁ k₂ n, k₁ ≤ k₂ → A k₂ n → A k₁ n)
    (hInf : ∀ k B : Nat, ∃ n : Nat, B ≤ n ∧ A k n) :
    ∀ k : Nat, HasInfInter A (chainSet A k) := by
  intro k
  induction k with
  | zero =>
    intro m B
    rcases hInf m (max B 2) with ⟨n, hn, hAn⟩
    exact ⟨n, Nat.le_trans (Nat.le_max_left B 2) hn,
      Nat.le_trans (Nat.le_max_right B 2) hn, hAn⟩
  | succ k ih =>
    simp only [chainSet, stepSet]
    split
    · rename_i hex
      split
      · assumption
      · rename_i hneg
        cases hasInfInter_split hAnti ih (fun n => Holds stdStruct (fun _ => n) (Classical.choose hex)) with
        | inl hpos => exact False.elim (hneg hpos)
        | inr hcomp => exact hcomp
    · exact ih

private theorem chainSet_decides (A : Nat → Nat → Prop) (θ : Formula) :
    ∃ k : Nat,
      (∀ n : Nat, chainSet A k n → Holds stdStruct (fun _ => n) θ) ∨
      (∀ n : Nat, chainSet A k n → ¬ Holds stdStruct (fun _ => n) θ) := by
  refine ⟨encodeFormula θ + 1, ?_⟩
  have hex : ∃ θ' : Formula, encodeFormula θ' = encodeFormula θ := ⟨θ, rfl⟩
  have hch : Classical.choose hex = θ := encodeFormula_inj (Classical.choose_spec hex)
  by_cases hpos : HasInfInter A (fun n => chainSet A (encodeFormula θ) n ∧
      Holds stdStruct (fun _ => n) (Classical.choose hex))
  · left
    intro n hn
    simp only [chainSet, stepSet, dif_pos hex, if_pos hpos] at hn
    rw [hch] at hn
    exact hn.2
  · right
    intro n hn
    simp only [chainSet, stepSet, dif_pos hex, if_neg hpos] at hn
    rw [hch] at hn
    exact hn.2

/-! #### Definable Skolem Ultrapower `M*` and Łoś's Theorem -/

private def EquivA (A : Nat → Nat → Prop) (ψ₁ ψ₂ : Formula) : Prop :=
  ∃ k : Nat, ∀ n : Nat, chainSet A k n → skolemFun ψ₁ n = skolemFun ψ₂ n

private theorem equivA_refl (A : Nat → Nat → Prop) (ψ : Formula) : EquivA A ψ ψ :=
  ⟨0, fun _ _ => rfl⟩

private theorem equivA_symm (A : Nat → Nat → Prop) {ψ₁ ψ₂ : Formula}
    (h : EquivA A ψ₁ ψ₂) : EquivA A ψ₂ ψ₁ := by
  rcases h with ⟨k, hk⟩
  exact ⟨k, fun n hn => (hk n hn).symm⟩

private theorem equivA_trans (A : Nat → Nat → Prop) {ψ₁ ψ₂ ψ₃ : Formula}
    (h₁ : EquivA A ψ₁ ψ₂) (h₂ : EquivA A ψ₂ ψ₃) : EquivA A ψ₁ ψ₃ := by
  rcases h₁ with ⟨k₁, hk₁⟩
  rcases h₂ with ⟨k₂, hk₂⟩
  refine ⟨max k₁ k₂, fun n hn => ?_⟩
  rw [hk₁ n (chainSet_mono A (Nat.le_max_left k₁ k₂) hn),
      hk₂ n (chainSet_mono A (Nat.le_max_right k₁ k₂) hn)]

private def setoidA (A : Nat → Nat → Prop) : Setoid Formula where
  r := EquivA A
  iseqv := ⟨equivA_refl A, equivA_symm A, equivA_trans A⟩

private def zeroRep : Formula := Formula.eq (Term.var 1) Term.zero
private def idRep : Formula := Formula.eq (Term.var 1) (Term.var 0)

private def unaryRep (op : Term → Term) (ψ : Formula) : Formula :=
  Formula.ex 2 (fAnd (isSkolemFormula ψ 0 2) (Formula.eq (Term.var 1) (op (Term.var 2))))

private def binaryRep (op : Term → Term → Term) (ψ₁ ψ₂ : Formula) : Formula :=
  Formula.ex 2 (Formula.ex 3
    (fAnd (isSkolemFormula ψ₁ 0 2)
      (fAnd (isSkolemFormula ψ₂ 0 3)
        (Formula.eq (Term.var 1) (op (Term.var 2) (Term.var 3))))))

private theorem skolemFun_eq_of_unique (ψ : Formula) (n val : Nat)
    (h : ∀ y : Nat, Holds stdStruct (pairEnv n y) ψ ↔ y = val) :
    skolemFun ψ n = val := by
  have hex : ∃ y : Nat, Holds stdStruct (pairEnv n y) ψ := ⟨val, (h val).mpr rfl⟩
  have hspec := leastWitness_spec hex
  exact (h (skolemFun ψ n)).mp hspec.1

private theorem skolemFun_zeroRep (n : Nat) : skolemFun zeroRep n = 0 := by
  apply skolemFun_eq_of_unique
  intro y
  simp [zeroRep, Holds, evalTerm, stdStruct, pairEnv]

private theorem skolemFun_idRep (n : Nat) : skolemFun idRep n = n := by
  apply skolemFun_eq_of_unique
  intro y
  simp [idRep, Holds, evalTerm, stdStruct, pairEnv]

private theorem skolemFun_unaryRep (op : Term → Term) (fop : Nat → Nat)
    (hop : ∀ τ : Nat → Nat, evalTerm stdStruct τ (op (Term.var 2)) = fop (τ 2))
    (ψ : Formula) (n : Nat) :
    skolemFun (unaryRep op ψ) n = fop (skolemFun ψ n) := by
  apply skolemFun_eq_of_unique
  intro y
  simp only [unaryRep]
  rw [holds_ex_std]
  constructor
  · intro ⟨a, ha⟩
    rcases (holds_fAnd stdStruct _ _ _).mp ha with ⟨ha1, ha2⟩
    have ha1' : a = skolemFun ψ n := (holds_isSkolemFormula ψ 0 2 (updateEnv (pairEnv n y) 2 a)).mp ha1
    have ha2' : y = fop a := Eq.trans ha2 (hop (updateEnv (pairEnv n y) 2 a))
    rw [ha2', ha1']
  · intro hy
    refine ⟨skolemFun ψ n, (holds_fAnd stdStruct _ _ _).mpr ⟨?_, ?_⟩⟩
    · exact (holds_isSkolemFormula ψ 0 2 (updateEnv (pairEnv n y) 2 (skolemFun ψ n))).mpr rfl
    · exact Eq.trans hy (hop (updateEnv (pairEnv n y) 2 (skolemFun ψ n))).symm

private theorem skolemFun_binaryRep (op : Term → Term → Term) (fop : Nat → Nat → Nat)
    (hop : ∀ τ : Nat → Nat, evalTerm stdStruct τ (op (Term.var 2) (Term.var 3)) = fop (τ 2) (τ 3))
    (ψ₁ ψ₂ : Formula) (n : Nat) :
    skolemFun (binaryRep op ψ₁ ψ₂) n = fop (skolemFun ψ₁ n) (skolemFun ψ₂ n) := by
  apply skolemFun_eq_of_unique
  intro y
  simp only [binaryRep]
  rw [holds_ex_std]
  constructor
  · intro ⟨a, ha⟩
    rcases (holds_ex stdStruct _ 3 _).mp ha with ⟨(b : Nat), hb⟩
    rcases (holds_fAnd stdStruct _ _ _).mp hb with ⟨ha1, hrest⟩
    rcases (holds_fAnd stdStruct _ _ _).mp hrest with ⟨hb1, hy⟩
    have ha1' : a = skolemFun ψ₁ n :=
      (holds_isSkolemFormula ψ₁ 0 2 (updateEnv (updateEnv (pairEnv n y) 2 a) 3 b)).mp ha1
    have hb1' : b = skolemFun ψ₂ n :=
      (holds_isSkolemFormula ψ₂ 0 3 (updateEnv (updateEnv (pairEnv n y) 2 a) 3 b)).mp hb1
    have hy' : y = fop a b := Eq.trans hy (hop (updateEnv (updateEnv (pairEnv n y) 2 a) 3 b))
    rw [hy', ha1', hb1']
  · intro hy
    refine ⟨skolemFun ψ₁ n, (holds_ex stdStruct _ 3 _).mpr ⟨skolemFun ψ₂ n,
      (holds_fAnd stdStruct _ _ _).mpr ⟨?_, (holds_fAnd stdStruct _ _ _).mpr ⟨?_, ?_⟩⟩⟩⟩
    · exact (holds_isSkolemFormula ψ₁ 0 2 _).mpr rfl
    · exact (holds_isSkolemFormula ψ₂ 0 3 _).mpr rfl
    · exact Eq.trans hy (hop (updateEnv (updateEnv (pairEnv n y) 2 (skolemFun ψ₁ n)) 3 (skolemFun ψ₂ n))).symm

private def ultraStruct (A : Nat → Nat → Prop) : Struct where
  Dom := Quotient (setoidA A)
  zero := Quotient.mk (setoidA A) zeroRep
  succ := Quotient.lift (fun ψ => Quotient.mk (setoidA A) (unaryRep Term.succ ψ)) (by
    intro ψ₁ ψ₂ ⟨k, hk⟩
    apply Quotient.sound
    refine ⟨k, fun n hn => ?_⟩
    rw [skolemFun_unaryRep Term.succ Nat.succ (fun _ => rfl),
        skolemFun_unaryRep Term.succ Nat.succ (fun _ => rfl), hk n hn])
  add := Quotient.lift₂ (fun ψ₁ ψ₂ => Quotient.mk (setoidA A) (binaryRep Term.add ψ₁ ψ₂)) (by
    intro a₁ b₁ a₂ b₂ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    apply Quotient.sound
    refine ⟨max k₁ k₂, fun n hn => ?_⟩
    rw [skolemFun_binaryRep Term.add Nat.add (fun _ => rfl),
        skolemFun_binaryRep Term.add Nat.add (fun _ => rfl),
        hk₁ n (chainSet_mono A (Nat.le_max_left k₁ k₂) hn),
        hk₂ n (chainSet_mono A (Nat.le_max_right k₁ k₂) hn)])
  mul := Quotient.lift₂ (fun ψ₁ ψ₂ => Quotient.mk (setoidA A) (binaryRep Term.mul ψ₁ ψ₂)) (by
    intro a₁ b₁ a₂ b₂ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    apply Quotient.sound
    refine ⟨max k₁ k₂, fun n hn => ?_⟩
    rw [skolemFun_binaryRep Term.mul Nat.mul (fun _ => rfl),
        skolemFun_binaryRep Term.mul Nat.mul (fun _ => rfl),
        hk₁ n (chainSet_mono A (Nat.le_max_left k₁ k₂) hn),
        hk₂ n (chainSet_mono A (Nat.le_max_right k₁ k₂) hn)])
  half := Quotient.lift (fun ψ => Quotient.mk (setoidA A) (unaryRep Term.half ψ)) (by
    intro ψ₁ ψ₂ ⟨k, hk⟩
    apply Quotient.sound
    refine ⟨k, fun n hn => ?_⟩
    rw [skolemFun_unaryRep Term.half (fun m => m / 2) (fun _ => rfl),
        skolemFun_unaryRep Term.half (fun m => m / 2) (fun _ => rfl), hk n hn])
  len := Quotient.lift (fun ψ => Quotient.mk (setoidA A) (unaryRep Term.len ψ)) (by
    intro ψ₁ ψ₂ ⟨k, hk⟩
    apply Quotient.sound
    refine ⟨k, fun n hn => ?_⟩
    rw [skolemFun_unaryRep Term.len bitLen (fun _ => rfl),
        skolemFun_unaryRep Term.len bitLen (fun _ => rfl), hk n hn])
  smash := Quotient.lift₂ (fun ψ₁ ψ₂ => Quotient.mk (setoidA A) (binaryRep Term.smash ψ₁ ψ₂)) (by
    intro a₁ b₁ a₂ b₂ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    apply Quotient.sound
    refine ⟨max k₁ k₂, fun n hn => ?_⟩
    rw [skolemFun_binaryRep Term.smash natSmash (fun _ => rfl),
        skolemFun_binaryRep Term.smash natSmash (fun _ => rfl),
        hk₁ n (chainSet_mono A (Nat.le_max_left k₁ k₂) hn),
        hk₂ n (chainSet_mono A (Nat.le_max_right k₁ k₂) hn)])
  le := Quotient.lift₂ (fun ψ₁ ψ₂ => ∃ k : Nat, ∀ n : Nat, chainSet A k n →
    skolemFun ψ₁ n ≤ skolemFun ψ₂ n) (by
    intro a₁ b₁ a₂ b₂ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    apply propext
    constructor
    · intro ⟨k, hk⟩
      refine ⟨max k (max k₁ k₂), fun n hn => ?_⟩
      rw [← hk₁ n (chainSet_mono A (Nat.le_trans (Nat.le_max_left k₁ k₂) (Nat.le_max_right k _)) hn),
          ← hk₂ n (chainSet_mono A (Nat.le_trans (Nat.le_max_right k₁ k₂) (Nat.le_max_right k _)) hn)]
      exact hk n (chainSet_mono A (Nat.le_max_left k _) hn)
    · intro ⟨k, hk⟩
      refine ⟨max k (max k₁ k₂), fun n hn => ?_⟩
      rw [hk₁ n (chainSet_mono A (Nat.le_trans (Nat.le_max_left k₁ k₂) (Nat.le_max_right k _)) hn),
          hk₂ n (chainSet_mono A (Nat.le_trans (Nat.le_max_right k₁ k₂) (Nat.le_max_right k _)) hn)]
      exact hk n (chainSet_mono A (Nat.le_max_left k _) hn))

private def termRep (ρ : Nat → Formula) : Term → Formula
  | Term.var v => ρ v
  | Term.zero => zeroRep
  | Term.succ t => unaryRep Term.succ (termRep ρ t)
  | Term.add t₁ t₂ => binaryRep Term.add (termRep ρ t₁) (termRep ρ t₂)
  | Term.mul t₁ t₂ => binaryRep Term.mul (termRep ρ t₁) (termRep ρ t₂)
  | Term.half t => unaryRep Term.half (termRep ρ t)
  | Term.len t => unaryRep Term.len (termRep ρ t)
  | Term.smash t₁ t₂ => binaryRep Term.smash (termRep ρ t₁) (termRep ρ t₂)

private theorem skolemFun_termRep (ρ : Nat → Formula) (t : Term) (n : Nat) :
    skolemFun (termRep ρ t) n = evalTerm stdStruct (fun v => skolemFun (ρ v) n) t := by
  induction t with
  | var _ => rfl
  | zero => exact skolemFun_zeroRep n
  | succ t ih =>
    change skolemFun (unaryRep Term.succ (termRep ρ t)) n =
      Nat.succ (evalTerm stdStruct (fun v => skolemFun (ρ v) n) t)
    rw [skolemFun_unaryRep Term.succ Nat.succ (fun _ => rfl), ih]
  | add t₁ t₂ ih₁ ih₂ =>
    change skolemFun (binaryRep Term.add (termRep ρ t₁) (termRep ρ t₂)) n =
      Nat.add (evalTerm stdStruct (fun v => skolemFun (ρ v) n) t₁)
              (evalTerm stdStruct (fun v => skolemFun (ρ v) n) t₂)
    rw [skolemFun_binaryRep Term.add Nat.add (fun _ => rfl), ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ =>
    change skolemFun (binaryRep Term.mul (termRep ρ t₁) (termRep ρ t₂)) n =
      Nat.mul (evalTerm stdStruct (fun v => skolemFun (ρ v) n) t₁)
              (evalTerm stdStruct (fun v => skolemFun (ρ v) n) t₂)
    rw [skolemFun_binaryRep Term.mul Nat.mul (fun _ => rfl), ih₁, ih₂]
  | half t ih =>
    let v : Nat := evalTerm stdStruct (fun w => skolemFun (ρ w) n) t
    change skolemFun (unaryRep Term.half (termRep ρ t)) n = v / 2
    rw [skolemFun_unaryRep Term.half (fun m => m / 2) (fun _ => rfl), ih]
  | len t ih =>
    change skolemFun (unaryRep Term.len (termRep ρ t)) n =
      bitLen (evalTerm stdStruct (fun v => skolemFun (ρ v) n) t)
    rw [skolemFun_unaryRep Term.len bitLen (fun _ => rfl), ih]
  | smash t₁ t₂ ih₁ ih₂ =>
    change skolemFun (binaryRep Term.smash (termRep ρ t₁) (termRep ρ t₂)) n =
      natSmash (evalTerm stdStruct (fun v => skolemFun (ρ v) n) t₁)
               (evalTerm stdStruct (fun v => skolemFun (ρ v) n) t₂)
    rw [skolemFun_binaryRep Term.smash natSmash (fun _ => rfl), ih₁, ih₂]

private theorem evalTerm_ultraStruct (A : Nat → Nat → Prop) (ρ : Nat → Formula) (t : Term) :
    evalTerm (ultraStruct A) (fun v => Quotient.mk (setoidA A) (ρ v)) t =
    Quotient.mk (setoidA A) (termRep ρ t) := by
  induction t with
  | var _ => rfl
  | zero => rfl
  | succ t ih => simp only [evalTerm, ih, termRep]; rfl
  | add t₁ t₂ ih₁ ih₂ => simp only [evalTerm, ih₁, ih₂, termRep]; rfl
  | mul t₁ t₂ ih₁ ih₂ => simp only [evalTerm, ih₁, ih₂, termRep]; rfl
  | half t ih => simp only [evalTerm, ih, termRep]; rfl
  | len t ih => simp only [evalTerm, ih, termRep]; rfl
  | smash t₁ t₂ ih₁ ih₂ => simp only [evalTerm, ih₁, ih₂, termRep]; rfl

private theorem los_theorem {A : Nat → Nat → Prop}
    (hAnti : ∀ k₁ k₂ n, k₁ ≤ k₂ → A k₂ n → A k₁ n)
    (hInf : ∀ k B : Nat, ∃ n : Nat, B ≤ n ∧ A k n) (χ : Formula) :
    ∀ ρ : Nat → Formula,
      Holds (ultraStruct A) (fun v => Quotient.mk (setoidA A) (ρ v)) χ ↔
      ∃ k : Nat, ∀ n : Nat, chainSet A k n →
        Holds stdStruct (fun v => skolemFun (ρ v) n) χ := by
  induction χ with
  | bot =>
    intro _
    simp only [Holds]
    constructor
    · intro h; exact False.elim h
    · intro ⟨k, hk⟩
      rcases chainSet_hasInfInter hAnti hInf k 0 0 with ⟨n, _, hSn, _⟩
      exact hk n hSn
  | eq t₁ t₂ =>
    intro ρ
    simp only [Holds, evalTerm_ultraStruct]
    constructor
    · intro h
      rcases Quotient.exact h with ⟨k, hk⟩
      refine ⟨k, fun n hn => ?_⟩
      have h1 := hk n hn
      rw [skolemFun_termRep, skolemFun_termRep] at h1
      exact h1
    · intro ⟨k, hk⟩
      apply Quotient.sound
      refine ⟨k, fun n hn => ?_⟩
      rw [skolemFun_termRep, skolemFun_termRep]
      exact hk n hn
  | le t₁ t₂ =>
    intro ρ
    simp only [Holds, evalTerm_ultraStruct]
    change (∃ k, ∀ n, chainSet A k n → skolemFun (termRep ρ t₁) n ≤ skolemFun (termRep ρ t₂) n) ↔ _
    constructor
    · intro ⟨k, hk⟩
      refine ⟨k, fun n hn => ?_⟩
      have h1 := hk n hn
      rw [skolemFun_termRep, skolemFun_termRep] at h1
      exact h1
    · intro ⟨k, hk⟩
      refine ⟨k, fun n hn => ?_⟩
      rw [skolemFun_termRep, skolemFun_termRep]
      exact hk n hn
  | imp φ ψ ih₁ ih₂ =>
    intro ρ
    simp only [Holds]
    constructor
    · intro h
      rcases chainSet_decides A (liftFormula ρ φ) with ⟨k₁, hpos | hneg⟩
      · have hφ : Holds (ultraStruct A) (fun v => Quotient.mk (setoidA A) (ρ v)) φ :=
          (ih₁ ρ).mpr ⟨k₁, fun n hn => (holds_liftFormula ρ φ n).mp (hpos n hn)⟩
        rcases (ih₂ ρ).mp (h hφ) with ⟨k₂, hk₂⟩
        exact ⟨k₂, fun n hn _ => hk₂ n hn⟩
      · exact ⟨k₁, fun n hn hφ =>
          False.elim (hneg n hn ((holds_liftFormula ρ φ n).mpr hφ))⟩
    · intro ⟨k, hk⟩ hφ
      rcases (ih₁ ρ).mp hφ with ⟨k₁, hk₁⟩
      apply (ih₂ ρ).mpr
      refine ⟨max k k₁, fun n hn =>
        hk n (chainSet_mono A (Nat.le_max_left k k₁) hn)
           (hk₁ n (chainSet_mono A (Nat.le_max_right k k₁) hn))⟩
  | all v φ ih =>
    intro ρ
    simp only [Holds]
    constructor
    · intro h
      let ψw := witnessFormula ρ v (Formula.neg φ)
      have hinst := h (Quotient.mk (setoidA A) ψw)
      have hfun : ∀ w, updateEnv (fun u => (Quotient.mk (setoidA A) (ρ u) : (ultraStruct A).Dom)) v
          (Quotient.mk (setoidA A) ψw) w = Quotient.mk (setoidA A) (updateEnv ρ v ψw w) := by
        intro w
        by_cases hw : w = v
        · subst hw; simp [updateEnv]
        · simp [updateEnv, hw]
      have hinst' := (holds_congr (ultraStruct A) φ (fun w _ => hfun w)).mp hinst
      rcases (ih (updateEnv ρ v ψw)).mp hinst' with ⟨k, hk⟩
      refine ⟨k, fun n hn a => Classical.byContradiction (fun hneg => ?_)⟩
      have hex : ∃ y : Nat, Holds stdStruct (pairEnv n y) ψw :=
        ⟨a, (holds_witnessFormula ρ v (Formula.neg φ) n a).mpr hneg⟩
      have hspec := leastWitness_spec hex
      have hbad : ¬ Holds stdStruct (updateEnv (fun w => skolemFun (ρ w) n) v (skolemFun ψw n)) φ :=
        (holds_witnessFormula ρ v (Formula.neg φ) n (skolemFun ψw n)).mp hspec.1
      have hgood := hk n hn
      have hfun2 : (fun w => skolemFun (updateEnv ρ v ψw w) n) =
          updateEnv (fun w => skolemFun (ρ w) n) v (skolemFun ψw n) := by
        funext w
        by_cases hw : w = v
        · subst hw; simp [updateEnv]
        · simp [updateEnv, hw]
      rw [hfun2] at hgood
      exact hbad hgood
    · intro ⟨k, hk⟩ a
      induction a using Quotient.ind with
      | _ ψ =>
        have hfun : ∀ w, updateEnv (fun u => (Quotient.mk (setoidA A) (ρ u) : (ultraStruct A).Dom)) v
            (Quotient.mk (setoidA A) ψ) w = Quotient.mk (setoidA A) (updateEnv ρ v ψ w) := by
          intro w
          by_cases hw : w = v
          · subst hw; simp [updateEnv]
          · simp [updateEnv, hw]
        apply (holds_congr (ultraStruct A) φ (fun w _ => hfun w)).mpr
        apply (ih (updateEnv ρ v ψ)).mpr
        refine ⟨k, fun n hn => ?_⟩
        have hfun2 : (fun w => skolemFun (updateEnv ρ v ψ w) n) =
            updateEnv (fun w => skolemFun (ρ w) n) v (skolemFun ψ n) := by
          funext w
          by_cases hw : w = v
          · subst hw; simp [updateEnv]
          · simp [updateEnv, hw]
        rw [hfun2]
        exact hk n hn (skolemFun ψ n)
  | ball v t φ ih =>
    intro ρ
    simp only [Holds]
    constructor
    · intro h
      let ψw := witnessFormulaBall ρ v t φ
      have hle : (ultraStruct A).le (Quotient.mk (setoidA A) ψw)
          (evalTerm (ultraStruct A) (fun w => Quotient.mk (setoidA A) (ρ w)) t) := by
        rw [evalTerm_ultraStruct]
        refine ⟨0, fun n _ => ?_⟩
        rw [skolemFun_termRep]
        by_cases hex : ∃ y : Nat, Holds stdStruct (pairEnv n y) ψw
        · have hspec := leastWitness_spec hex
          exact ((holds_witnessFormulaBall ρ v t φ n (skolemFun ψw n)).mp hspec.1).1
        · have hz : skolemFun ψw n = 0 := leastWitness_eq_zero hex
          rw [hz]
          exact Nat.zero_le _
      have hinst := h (Quotient.mk (setoidA A) ψw) hle
      have hfun : ∀ w, updateEnv (fun u => (Quotient.mk (setoidA A) (ρ u) : (ultraStruct A).Dom)) v
          (Quotient.mk (setoidA A) ψw) w = Quotient.mk (setoidA A) (updateEnv ρ v ψw w) := by
        intro w
        by_cases hw : w = v
        · subst hw; simp [updateEnv]
        · simp [updateEnv, hw]
      have hinst' := (holds_congr (ultraStruct A) φ (fun w _ => hfun w)).mp hinst
      rcases (ih (updateEnv ρ v ψw)).mp hinst' with ⟨k, hk⟩
      refine ⟨k, fun n hn a ha => Classical.byContradiction (fun hneg => ?_)⟩
      have hex : ∃ y : Nat, Holds stdStruct (pairEnv n y) ψw :=
        ⟨a, (holds_witnessFormulaBall ρ v t φ n a).mpr ⟨ha, hneg⟩⟩
      have hspec := leastWitness_spec hex
      have hbad := ((holds_witnessFormulaBall ρ v t φ n (skolemFun ψw n)).mp hspec.1).2
      have hgood := hk n hn
      have hfun2 : (fun w => skolemFun (updateEnv ρ v ψw w) n) =
          updateEnv (fun w => skolemFun (ρ w) n) v (skolemFun ψw n) := by
        funext w
        by_cases hw : w = v
        · subst hw; simp [updateEnv]
        · simp [updateEnv, hw]
      rw [hfun2] at hgood
      exact hbad hgood
    · intro ⟨k, hk⟩ a ha
      induction a using Quotient.ind with
      | _ ψ =>
        rw [evalTerm_ultraStruct] at ha
        rcases ha with ⟨k₂, hk₂⟩
        have hfun : ∀ w, updateEnv (fun u => (Quotient.mk (setoidA A) (ρ u) : (ultraStruct A).Dom)) v
            (Quotient.mk (setoidA A) ψ) w = Quotient.mk (setoidA A) (updateEnv ρ v ψ w) := by
          intro w
          by_cases hw : w = v
          · subst hw; simp [updateEnv]
          · simp [updateEnv, hw]
        apply (holds_congr (ultraStruct A) φ (fun w _ => hfun w)).mpr
        apply (ih (updateEnv ρ v ψ)).mpr
        refine ⟨max k k₂, fun n hn => ?_⟩
        have hfun2 : (fun w => skolemFun (updateEnv ρ v ψ w) n) =
            updateEnv (fun w => skolemFun (ρ w) n) v (skolemFun ψ n) := by
          funext w
          by_cases hw : w = v
          · subst hw; simp [updateEnv]
          · simp [updateEnv, hw]
        rw [hfun2]
        have hle := hk₂ n (chainSet_mono A (Nat.le_max_right k k₂) hn)
        rw [skolemFun_termRep] at hle
        exact hk n (chainSet_mono A (Nat.le_max_left k k₂) hn) (skolemFun ψ n) hle

/-! #### Parikh Polynomial-Length Cut `I(c)` inside `M*` -/

private def InCut (A : Nat → Nat → Prop) : (ultraStruct A).Dom → Prop :=
  Quotient.lift
    (fun ψ => ∃ d k : Nat, ∀ n : Nat, chainSet A k n →
      bitLen (skolemFun ψ n) ≤ (1 + bitLen n) ^ d)
    (by
      intro ψ₁ ψ₂ ⟨k₀, hk₀⟩
      apply propext
      constructor
      · intro ⟨d, k, hk⟩
        refine ⟨d, max k k₀, fun n hn => ?_⟩
        rw [← hk₀ n (chainSet_mono A (Nat.le_max_right k k₀) hn)]
        exact hk n (chainSet_mono A (Nat.le_max_left k k₀) hn)
      · intro ⟨d, k, hk⟩
        refine ⟨d, max k k₀, fun n hn => ?_⟩
        rw [hk₀ n (chainSet_mono A (Nat.le_max_right k k₀) hn)]
        exact hk n (chainSet_mono A (Nat.le_max_left k k₀) hn))

private theorem bitLen_ge_two_of_ge_two {n : Nat} (hn : 2 ≤ n) : 2 ≤ bitLen n := by
  have h1 : bitLen 2 = 2 := by
    have : 2 = 2 ^ 1 := rfl
    rw [this, bitLen_pow2]
  rw [← h1]
  exact bitLen_mono hn

private theorem pow_add_one_le_pow_succ {B d : Nat} (hB : 3 ≤ B) :
    B ^ d + 1 ≤ B ^ (d + 1) := by
  rw [Nat.pow_succ]
  have hpos : 1 ≤ B ^ d := Nat.one_le_pow d B (by omega)
  have hmul : 3 * B ^ d ≤ B ^ d * B := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left (B ^ d) hB
  omega

private theorem two_mul_pow_le_pow_succ {B d : Nat} (hB : 3 ≤ B) :
    2 * B ^ d ≤ B ^ (d + 1) := by
  rw [Nat.pow_succ, Nat.mul_comm (B ^ d) B]
  exact Nat.mul_le_mul_right (B ^ d) (by omega)

private theorem inCut_zero (A : Nat → Nat → Prop) : InCut A (ultraStruct A).zero := by
  refine ⟨0, 0, fun n _ => ?_⟩
  rw [skolemFun_zeroRep, bitLen_zero]
  exact Nat.zero_le _

private theorem inCut_id (A : Nat → Nat → Prop) :
    InCut A (Quotient.mk (setoidA A) idRep) := by
  refine ⟨1, 0, fun n _ => ?_⟩
  rw [skolemFun_idRep, Nat.pow_one]
  omega

private theorem inCut_succ (A : Nat → Nat → Prop) {a : (ultraStruct A).Dom}
    (ha : InCut A a) : InCut A ((ultraStruct A).succ a) := by
  induction a using Quotient.ind with
  | _ ψ =>
    rcases ha with ⟨d, k, hk⟩
    refine ⟨d + 1, k, fun n hn => ?_⟩
    rw [skolemFun_unaryRep Term.succ Nat.succ (fun _ => rfl)]
    have hge2 : 2 ≤ bitLen n := bitLen_ge_two_of_ge_two (chainSet_ge_two A k n hn)
    exact Nat.le_trans (bitLen_succ_le _)
      (Nat.le_trans (Nat.add_le_add_right (hk n hn) 1) (pow_add_one_le_pow_succ (by omega)))

private theorem inCut_add (A : Nat → Nat → Prop) {a b : (ultraStruct A).Dom}
    (ha : InCut A a) (hb : InCut A b) : InCut A ((ultraStruct A).add a b) := by
  induction a using Quotient.ind with
  | _ ψ₁ =>
    induction b using Quotient.ind with
    | _ ψ₂ =>
      rcases ha with ⟨d₁, k₁, hk₁⟩
      rcases hb with ⟨d₂, k₂, hk₂⟩
      refine ⟨max d₁ d₂ + 1, max k₁ k₂, fun n hn => ?_⟩
      rw [skolemFun_binaryRep Term.add Nat.add (fun _ => rfl)]
      have hge2 : 2 ≤ bitLen n := bitLen_ge_two_of_ge_two (chainSet_ge_two A _ n hn)
      have h1 : bitLen (skolemFun ψ₁ n) ≤ (1 + bitLen n) ^ max d₁ d₂ :=
        Nat.le_trans (hk₁ n (chainSet_mono A (Nat.le_max_left k₁ k₂) hn))
          (Nat.pow_le_pow_right (by omega) (Nat.le_max_left d₁ d₂))
      have h2 : bitLen (skolemFun ψ₂ n) ≤ (1 + bitLen n) ^ max d₁ d₂ :=
        Nat.le_trans (hk₂ n (chainSet_mono A (Nat.le_max_right k₁ k₂) hn))
          (Nat.pow_le_pow_right (by omega) (Nat.le_max_right d₁ d₂))
      have hm : max (bitLen (skolemFun ψ₁ n)) (bitLen (skolemFun ψ₂ n)) ≤
          (1 + bitLen n) ^ max d₁ d₂ := Nat.max_le.mpr ⟨h1, h2⟩
      exact Nat.le_trans (bitLen_add_le _ _)
        (Nat.le_trans (Nat.add_le_add_right hm 1) (pow_add_one_le_pow_succ (by omega)))

private theorem inCut_mul (A : Nat → Nat → Prop) {a b : (ultraStruct A).Dom}
    (ha : InCut A a) (hb : InCut A b) : InCut A ((ultraStruct A).mul a b) := by
  induction a using Quotient.ind with
  | _ ψ₁ =>
    induction b using Quotient.ind with
    | _ ψ₂ =>
      rcases ha with ⟨d₁, k₁, hk₁⟩
      rcases hb with ⟨d₂, k₂, hk₂⟩
      refine ⟨max d₁ d₂ + 1, max k₁ k₂, fun n hn => ?_⟩
      rw [skolemFun_binaryRep Term.mul Nat.mul (fun _ => rfl)]
      have hge2 : 2 ≤ bitLen n := bitLen_ge_two_of_ge_two (chainSet_ge_two A _ n hn)
      have h1 : bitLen (skolemFun ψ₁ n) ≤ (1 + bitLen n) ^ max d₁ d₂ :=
        Nat.le_trans (hk₁ n (chainSet_mono A (Nat.le_max_left k₁ k₂) hn))
          (Nat.pow_le_pow_right (by omega) (Nat.le_max_left d₁ d₂))
      have h2 : bitLen (skolemFun ψ₂ n) ≤ (1 + bitLen n) ^ max d₁ d₂ :=
        Nat.le_trans (hk₂ n (chainSet_mono A (Nat.le_max_right k₁ k₂) hn))
          (Nat.pow_le_pow_right (by omega) (Nat.le_max_right d₁ d₂))
      have hsum : bitLen (skolemFun ψ₁ n) + bitLen (skolemFun ψ₂ n) ≤
          2 * (1 + bitLen n) ^ max d₁ d₂ := by omega
      exact Nat.le_trans (bitLen_mul_le _ _)
        (Nat.le_trans hsum (two_mul_pow_le_pow_succ (by omega)))

private theorem inCut_half (A : Nat → Nat → Prop) {a : (ultraStruct A).Dom}
    (ha : InCut A a) : InCut A ((ultraStruct A).half a) := by
  induction a using Quotient.ind with
  | _ ψ =>
    rcases ha with ⟨d, k, hk⟩
    refine ⟨d, k, fun n hn => ?_⟩
    rw [skolemFun_unaryRep Term.half (fun m => m / 2) (fun _ => rfl)]
    exact Nat.le_trans (bitLen_half_le _) (hk n hn)

private theorem inCut_len (A : Nat → Nat → Prop) {a : (ultraStruct A).Dom}
    (ha : InCut A a) : InCut A ((ultraStruct A).len a) := by
  induction a using Quotient.ind with
  | _ ψ =>
    rcases ha with ⟨d, k, hk⟩
    refine ⟨d, k, fun n hn => ?_⟩
    rw [skolemFun_unaryRep Term.len bitLen (fun _ => rfl)]
    exact Nat.le_trans (bitLen_len_le _) (hk n hn)

private theorem inCut_smash (A : Nat → Nat → Prop) {a b : (ultraStruct A).Dom}
    (ha : InCut A a) (hb : InCut A b) : InCut A ((ultraStruct A).smash a b) := by
  induction a using Quotient.ind with
  | _ ψ₁ =>
    induction b using Quotient.ind with
    | _ ψ₂ =>
      rcases ha with ⟨d₁, k₁, hk₁⟩
      rcases hb with ⟨d₂, k₂, hk₂⟩
      refine ⟨d₁ + d₂ + 1, max k₁ k₂, fun n hn => ?_⟩
      rw [skolemFun_binaryRep Term.smash natSmash (fun _ => rfl), bitLen_smash]
      have hge2 : 2 ≤ bitLen n := bitLen_ge_two_of_ge_two (chainSet_ge_two A _ n hn)
      have hmul : bitLen (skolemFun ψ₁ n) * bitLen (skolemFun ψ₂ n) ≤
          (1 + bitLen n) ^ (d₁ + d₂) := by
        rw [Nat.pow_add]
        exact Nat.mul_le_mul
          (hk₁ n (chainSet_mono A (Nat.le_max_left k₁ k₂) hn))
          (hk₂ n (chainSet_mono A (Nat.le_max_right k₁ k₂) hn))
      exact Nat.le_trans (Nat.add_le_add_right hmul 1) (pow_add_one_le_pow_succ (by omega))

private theorem inCut_downward (A : Nat → Nat → Prop) {a b : (ultraStruct A).Dom}
    (hle : (ultraStruct A).le a b) (hb : InCut A b) : InCut A a := by
  induction a using Quotient.ind with
  | _ ψ₁ =>
    induction b using Quotient.ind with
    | _ ψ₂ =>
      rcases hle with ⟨k₁, hk₁⟩
      rcases hb with ⟨d, k₂, hk₂⟩
      refine ⟨d, max k₁ k₂, fun n hn => ?_⟩
      exact Nat.le_trans
        (bitLen_mono (hk₁ n (chainSet_mono A (Nat.le_max_left k₁ k₂) hn)))
        (hk₂ n (chainSet_mono A (Nat.le_max_right k₁ k₂) hn))

private def cutStruct (A : Nat → Nat → Prop) : Struct where
  Dom := { a : (ultraStruct A).Dom // InCut A a }
  zero := ⟨(ultraStruct A).zero, inCut_zero A⟩
  succ a := ⟨(ultraStruct A).succ a.val, inCut_succ A a.property⟩
  add a b := ⟨(ultraStruct A).add a.val b.val, inCut_add A a.property b.property⟩
  mul a b := ⟨(ultraStruct A).mul a.val b.val, inCut_mul A a.property b.property⟩
  half a := ⟨(ultraStruct A).half a.val, inCut_half A a.property⟩
  len a := ⟨(ultraStruct A).len a.val, inCut_len A a.property⟩
  smash a b := ⟨(ultraStruct A).smash a.val b.val, inCut_smash A a.property b.property⟩
  le a b := (ultraStruct A).le a.val b.val

private theorem evalTerm_cutStruct (A : Nat → Nat → Prop)
    (ρ : Nat → (cutStruct A).Dom) (t : Term) :
    (evalTerm (cutStruct A) ρ t).val = evalTerm (ultraStruct A) (fun v => (ρ v).val) t := by
  induction t with
  | var _ => rfl
  | zero => rfl
  | succ t ih =>
    change (ultraStruct A).succ (evalTerm (cutStruct A) ρ t).val = _
    rw [ih]; rfl
  | add t₁ t₂ ih₁ ih₂ =>
    change (ultraStruct A).add (evalTerm (cutStruct A) ρ t₁).val (evalTerm (cutStruct A) ρ t₂).val = _
    rw [ih₁, ih₂]; rfl
  | mul t₁ t₂ ih₁ ih₂ =>
    change (ultraStruct A).mul (evalTerm (cutStruct A) ρ t₁).val (evalTerm (cutStruct A) ρ t₂).val = _
    rw [ih₁, ih₂]; rfl
  | half t ih =>
    change (ultraStruct A).half (evalTerm (cutStruct A) ρ t).val = _
    rw [ih]; rfl
  | len t ih =>
    change (ultraStruct A).len (evalTerm (cutStruct A) ρ t).val = _
    rw [ih]; rfl
  | smash t₁ t₂ ih₁ ih₂ =>
    change (ultraStruct A).smash (evalTerm (cutStruct A) ρ t₁).val (evalTerm (cutStruct A) ρ t₂).val = _
    rw [ih₁, ih₂]; rfl

private theorem bounded_absoluteness (A : Nat → Nat → Prop) (χ : Formula) :
    IsBounded χ → ∀ ρ : Nat → (cutStruct A).Dom,
      Holds (cutStruct A) ρ χ ↔ Holds (ultraStruct A) (fun v => (ρ v).val) χ := by
  induction χ with
  | bot =>
    intro _ _
    exact Iff.rfl
  | eq t₁ t₂ =>
    intro _ ρ
    simp only [Holds]
    constructor
    · intro h
      rw [← evalTerm_cutStruct, ← evalTerm_cutStruct, h]
    · intro h
      apply Subtype.ext
      rw [evalTerm_cutStruct, evalTerm_cutStruct, h]
  | le t₁ t₂ =>
    intro _ ρ
    change (ultraStruct A).le (evalTerm (cutStruct A) ρ t₁).val (evalTerm (cutStruct A) ρ t₂).val ↔
      (ultraStruct A).le (evalTerm (ultraStruct A) (fun v => (ρ v).val) t₁)
        (evalTerm (ultraStruct A) (fun v => (ρ v).val) t₂)
    rw [evalTerm_cutStruct, evalTerm_cutStruct]
  | imp φ ψ ih₁ ih₂ =>
    intro ⟨h₁, h₂⟩ ρ
    simp only [Holds]
    rw [ih₁ h₁ ρ, ih₂ h₂ ρ]
  | all _ _ =>
    intro h
    exact False.elim h
  | ball w t φ ih =>
    intro ⟨_, hφ⟩ ρ
    simp only [Holds]
    constructor
    · intro h a ha
      have hcut : InCut A a := by
        rw [← evalTerm_cutStruct A ρ t] at ha
        exact inCut_downward A ha (evalTerm (cutStruct A) ρ t).property
      have hinst := h ⟨a, hcut⟩ (by
        change (ultraStruct A).le a (evalTerm (cutStruct A) ρ t).val
        rw [evalTerm_cutStruct]
        exact ha)
      have hfun : (fun v => (updateEnv ρ w ⟨a, hcut⟩ v).val) =
          updateEnv (fun v => (ρ v).val) w a := by
        funext v
        by_cases hv : v = w
        · subst hv; simp [updateEnv]
        · simp [updateEnv, hv]
      rw [← hfun]
      exact (ih hφ (updateEnv ρ w ⟨a, hcut⟩)).mp hinst
    · intro h a ha
      have ha' : (ultraStruct A).le a.val (evalTerm (ultraStruct A) (fun v => (ρ v).val) t) := by
        rw [← evalTerm_cutStruct]
        exact ha
      have hinst := h a.val ha'
      have hfun : (fun v => (updateEnv ρ w a v).val) =
          updateEnv (fun v => (ρ v).val) w a.val := by
        funext v
        by_cases hv : v = w
        · subst hv; simp [updateEnv]
        · simp [updateEnv, hv]
      rw [← hfun] at hinst
      exact (ih hφ (updateEnv ρ w a)).mpr hinst

private theorem nat_pind (P : Nat → Prop) (h0 : P 0) (m : Nat)
    (hstep : ∀ x : Nat, x ≤ m → P (x / 2) → P x) : P m := by
  suffices ∀ x : Nat, x ≤ m → P x from this m (Nat.le_refl m)
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hxm
    cases x with
    | zero => exact h0
    | succ x' =>
      have hlt : (x' + 1) / 2 < x' + 1 := Nat.div_lt_self (Nat.succ_pos x') (Nat.lt_succ_self 1)
      exact hstep (x' + 1) hxm (ih ((x' + 1) / 2) hlt (Nat.le_trans (Nat.le_of_lt hlt) hxm))

private theorem cutStruct_models_S2 {A : Nat → Nat → Prop}
    (hAnti : ∀ k₁ k₂ n, k₁ ≤ k₂ → A k₂ n → A k₁ n)
    (hInf : ∀ k B : Nat, ∃ n : Nat, B ≤ n ∧ A k n) :
    ∀ ψ : Formula, S2Axiom ψ → ValidIn (cutStruct A) ψ := by
  intro ψ hAx
  cases hAx with
  | trueBounded hB hValid =>
    intro ρ
    rw [bounded_absoluteness A ψ hB ρ]
    let ρ' : Nat → Formula := fun v => quotOut (ρ v).val
    have hρ : (fun v => (ρ v).val) = (fun v => Quotient.mk (setoidA A) (ρ' v)) := by
      funext v
      exact (quotOut_eq (ρ v).val).symm
    rw [hρ]
    exact (los_theorem hAnti hInf ψ ρ').mpr ⟨0, fun n _ => hValid (fun v => skolemFun (ρ' v) n)⟩
  | @boundedPIND v φ hB hFree0 hFreeHalf =>
    intro ρ h0 hstep a₀
    rw [holds_subst (cutStruct A) v Term.zero φ ρ hFree0] at h0
    rw [bounded_absoluteness A φ hB] at h0
    rw [bounded_absoluteness A φ hB]
    let ρ' : Nat → Formula := fun w => quotOut (ρ w).val
    let ψ₀ : Formula := quotOut a₀.val
    have ha₀ : a₀.val = Quotient.mk (setoidA A) ψ₀ := (quotOut_eq a₀.val).symm
    have hbase : ∃ k₁ : Nat, ∀ n : Nat, chainSet A k₁ n →
        Holds stdStruct (updateEnv (fun w => skolemFun (ρ' w) n) v (0 : Nat)) φ := by
      have h0' : Holds (ultraStruct A) (fun w => Quotient.mk (setoidA A) (updateEnv ρ' v zeroRep w)) φ := by
        have hfun : (fun w => (updateEnv ρ v (evalTerm (cutStruct A) ρ Term.zero) w).val) =
            (fun w => Quotient.mk (setoidA A) (updateEnv ρ' v zeroRep w)) := by
          funext w
          by_cases hw : w = v
          · subst hw; simp [updateEnv, evalTerm, cutStruct, ultraStruct]
          · simp only [updateEnv, hw, ↓reduceIte]
            exact (quotOut_eq (ρ w).val).symm
        rw [← hfun]
        exact h0
      rcases (los_theorem hAnti hInf φ (updateEnv ρ' v zeroRep)).mp h0' with ⟨k₁, hk₁⟩
      refine ⟨k₁, fun n hn => ?_⟩
      have hfun : (fun w => skolemFun (updateEnv ρ' v zeroRep w) n) =
          updateEnv (fun w => skolemFun (ρ' w) n) v (0 : Nat) := by
        funext w
        by_cases hw : w = v
        · subst hw; simp [updateEnv, skolemFun_zeroRep]
        · simp [updateEnv, hw]
      exact (holds_congr stdStruct φ (fun w _ => congrFun hfun w)).mp (hk₁ n hn)
    let u := max (v + 1) (formulaVarBound φ)
    have huv : u ≠ v := by omega
    have hu_nf : freeIn u φ = false := by
      cases hc : freeIn u φ
      · rfl
      · have := freeIn_lt_bound u φ hc
        omega
    let stepForm := Formula.ball v (Term.var u)
      (Formula.imp (substFormula v (Term.half (Term.var v)) φ) φ)
    have hstepM : Holds (ultraStruct A)
        (fun w => Quotient.mk (setoidA A) (updateEnv ρ' u ψ₀ w)) stepForm := by
      intro x hx
      simp only [evalTerm, updateEnv_self] at hx
      rw [← ha₀] at hx
      have hxcut : InCut A x := inCut_downward A hx a₀.property
      let ρu : Nat → (ultraStruct A).Dom :=
        fun w => Quotient.mk (setoidA A) (updateEnv ρ' u ψ₀ w)
      have hfun_u : ρu = updateEnv (fun w => (ρ w).val) u a₀.val := by
        funext w
        by_cases hw : w = u
        · subst hw
          simp only [ρu, updateEnv, ↓reduceIte]
          exact ha₀.symm
        · simp only [ρu, updateEnv, hw, ↓reduceIte]
          exact quotOut_eq (ρ w).val
      intro hhalf
      change Holds (ultraStruct A) (updateEnv ρu v x) (substFormula v (Term.half (Term.var v)) φ) at hhalf
      rw [holds_subst (ultraStruct A) v (Term.half (Term.var v)) φ (updateEnv ρu v x) hFreeHalf] at hhalf
      simp only [evalTerm, updateEnv_self] at hhalf
      rw [updateEnv_shadow, hfun_u, updateEnv_comm _ huv] at hhalf
      have hhalf' := (holds_updateEnv_not_free (ultraStruct A)
        (updateEnv (fun w => (ρ w).val) v ((ultraStruct A).half x)) u a₀.val φ hu_nf).mp hhalf
      have hcut_half : Holds (cutStruct A) (updateEnv ρ v ⟨x, hxcut⟩)
          (substFormula v (Term.half (Term.var v)) φ) := by
        rw [holds_subst (cutStruct A) v (Term.half (Term.var v)) φ _ hFreeHalf]
        rw [bounded_absoluteness A φ hB]
        have hfun2 : (fun w => (updateEnv (updateEnv ρ v ⟨x, hxcut⟩) v
            (evalTerm (cutStruct A) (updateEnv ρ v ⟨x, hxcut⟩) (Term.half (Term.var v))) w).val) =
            updateEnv (fun w => (ρ w).val) v ((ultraStruct A).half x) := by
          funext w
          by_cases hw : w = v
          · subst hw; simp [updateEnv, evalTerm, cutStruct]
          · simp [updateEnv, hw]
        rw [hfun2]
        exact hhalf'
      have hres := hstep ⟨x, hxcut⟩ hcut_half
      rw [bounded_absoluteness A φ hB] at hres
      have hfun3 : (fun w => (updateEnv ρ v ⟨x, hxcut⟩ w).val) =
          updateEnv (fun w => (ρ w).val) v x := by
        funext w
        by_cases hw : w = v
        · subst hw; simp [updateEnv]
        · simp [updateEnv, hw]
      rw [hfun3] at hres
      change Holds (ultraStruct A) (updateEnv ρu v x) φ
      rw [hfun_u, updateEnv_comm _ huv]
      exact (holds_updateEnv_not_free (ultraStruct A)
        (updateEnv (fun w => (ρ w).val) v x) u a₀.val φ hu_nf).mpr hres
    rcases (los_theorem hAnti hInf stepForm (updateEnv ρ' u ψ₀)).mp hstepM with ⟨k₂, hk₂⟩
    rcases hbase with ⟨k₁, hk₁⟩
    have hfun_final : (fun w => (updateEnv ρ v a₀ w).val) =
        (fun w => Quotient.mk (setoidA A) (updateEnv ρ' v ψ₀ w)) := by
      funext w
      by_cases hw : w = v
      · subst hw
        simp only [updateEnv, ↓reduceIte]
        exact ha₀
      · simp only [updateEnv, hw, ↓reduceIte]
        exact (quotOut_eq (ρ w).val).symm
    rw [hfun_final]
    apply (los_theorem hAnti hInf φ (updateEnv ρ' v ψ₀)).mpr
    refine ⟨max k₁ k₂, fun n hn => ?_⟩
    have hfun_n : (fun w => skolemFun (updateEnv ρ' v ψ₀ w) n) =
        updateEnv (fun w => skolemFun (ρ' w) n) v (skolemFun ψ₀ n) := by
      funext w
      by_cases hw : w = v
      · subst hw; simp [updateEnv]
      · simp [updateEnv, hw]
    exact (holds_congr stdStruct φ (fun w _ => congrFun hfun_n w)).mpr
      (nat_pind (fun x => Holds stdStruct (updateEnv (fun w => skolemFun (ρ' w) n) v x) φ)
        (hk₁ n (chainSet_mono A (Nat.le_max_left k₁ k₂) hn)) (skolemFun ψ₀ n) (by
          intro x hxm hprev
          have hst := hk₂ n (chainSet_mono A (Nat.le_max_right k₁ k₂) hn) x
          simp only [Holds, evalTerm, updateEnv_self] at hst
          have hst' := hst hxm
          rw [holds_subst stdStruct v (Term.half (Term.var v)) φ _ hFreeHalf] at hst'
          have hfun_un : (fun w => skolemFun (updateEnv ρ' u ψ₀ w) n) =
              updateEnv (fun w => skolemFun (ρ' w) n) u (skolemFun ψ₀ n) := by
            funext w
            by_cases hw : w = u
            · subst hw; simp [updateEnv]
            · simp [updateEnv, hw]
          have harg_env : ∀ w,
              updateEnv (updateEnv (fun z => skolemFun (updateEnv ρ' u ψ₀ z) n) v x) v
                (evalTerm stdStruct (updateEnv (fun z => skolemFun (updateEnv ρ' u ψ₀ z) n) v x)
                  (Term.half (Term.var v))) w =
              updateEnv (updateEnv (fun z => skolemFun (ρ' z) n) v (x / 2)) u (skolemFun ψ₀ n) w := by
            intro w
            by_cases hwv : w = v
            · subst hwv
              simp only [updateEnv, evalTerm, ↓reduceIte, huv.symm]
              rfl
            · by_cases hwu : w = u
              · subst hwu
                simp only [updateEnv, hwv, ↓reduceIte]
              · simp only [updateEnv, hwv, hwu, ↓reduceIte]
          have hres_env : ∀ w,
              updateEnv (fun z => skolemFun (updateEnv ρ' u ψ₀ z) n) v x w =
              updateEnv (updateEnv (fun z => skolemFun (ρ' z) n) v x) u (skolemFun ψ₀ n) w := by
            intro w
            rw [hfun_un, updateEnv_comm _ huv]
          have harg := (holds_updateEnv_not_free stdStruct
            (updateEnv (fun w => skolemFun (ρ' w) n) v (x / 2)) u (skolemFun ψ₀ n) φ hu_nf).mpr hprev
          have harg' := (holds_congr stdStruct φ (fun w _ => harg_env w)).mpr harg
          have hres' := hst' harg'
          have hres'' := (holds_congr stdStruct φ (fun w _ => hres_env w)).mp hres'
          exact (holds_updateEnv_not_free stdStruct
            (updateEnv (fun w => skolemFun (ρ' w) n) v x) u (skolemFun ψ₀ n) φ hu_nf).mp hres''))

private theorem parikh_bounding (φ : Formula) (hB : IsBounded φ)
    (hFree : ∀ v : Nat, v ≥ 2 → freeIn v φ = false)
    (hProv : Provable S2Axiom (Formula.all 0 (Formula.ex 1 φ))) :
    ∃ d N : Nat, ∀ x : Nat, N ≤ x →
      ∃ y : Nat, bitLen y ≤ (1 + bitLen x) ^ d ∧ Holds stdStruct (pairEnv x y) φ := by
  apply Classical.byContradiction
  intro hneg
  let badSet : Nat → Nat → Prop :=
    fun d x => ∀ y : Nat, bitLen y ≤ (1 + bitLen x) ^ d → ¬ Holds stdStruct (pairEnv x y) φ
  have hAnti : ∀ k₁ k₂ n, k₁ ≤ k₂ → badSet k₂ n → badSet k₁ n := by
    intro k₁ k₂ n hk h2 y hy
    exact h2 y (Nat.le_trans hy (Nat.pow_le_pow_right (by omega) hk))
  have hInf : ∀ k B : Nat, ∃ n : Nat, B ≤ n ∧ badSet k n := by
    intro k B
    exact Classical.byContradiction (fun hnone =>
      hneg ⟨k, B, fun x hx => Classical.byContradiction (fun hnoy =>
        hnone ⟨x, hx, fun y hy hφ => hnoy ⟨y, hy, hφ⟩⟩)⟩)
  have hValidCut : ValidIn (cutStruct badSet) (Formula.all 0 (Formula.ex 1 φ)) :=
    soundness S2Axiom (cutStruct badSet) _ (cutStruct_models_S2 hAnti hInf) hProv
  let cCut : (cutStruct badSet).Dom := ⟨Quotient.mk (setoidA badSet) idRep, inCut_id badSet⟩
  let ρ0 : Nat → (cutStruct badSet).Dom := fun _ => (cutStruct badSet).zero
  have hexCut := (holds_ex (cutStruct badSet) (updateEnv ρ0 0 cCut) 1 φ).mp (hValidCut ρ0 cCut)
  rcases hexCut with ⟨bCut, hbCut⟩
  let ψb : Formula := quotOut bCut.val
  have hb_eq : bCut.val = Quotient.mk (setoidA badSet) ψb := (quotOut_eq bCut.val).symm
  have hbInCut : InCut badSet (Quotient.mk (setoidA badSet) ψb) := by
    rw [← hb_eq]
    exact bCut.property
  rcases hbInCut with ⟨d, k₁, hk₁⟩
  rw [bounded_absoluteness badSet φ hB] at hbCut
  let ρM : Nat → Formula := fun v => if v = 1 then ψb else if v = 0 then idRep else zeroRep
  have hfunM : (fun v => (updateEnv (updateEnv ρ0 0 cCut) 1 bCut v).val) =
      (fun v => Quotient.mk (setoidA badSet) (ρM v)) := by
    funext v
    by_cases h1 : v = 1
    · subst h1
      simp only [updateEnv, ρM, ↓reduceIte]
      exact hb_eq
    · by_cases h0 : v = 0
      · subst h0
        simp only [updateEnv, ρM, h1, ↓reduceIte, cCut]
        rfl
      · simp [updateEnv, ρM, h1, h0, ρ0, cutStruct, ultraStruct]
  rw [hfunM] at hbCut
  rcases (los_theorem hAnti hInf φ ρM).mp hbCut with ⟨k₂, hk₂⟩
  rcases chainSet_hasInfInter hAnti hInf (max k₁ k₂) d 0 with ⟨n, _, hSn, hBad⟩
  have hlen : bitLen (skolemFun ψb n) ≤ (1 + bitLen n) ^ d :=
    hk₁ n (chainSet_mono badSet (Nat.le_max_left k₁ k₂) hSn)
  have hφn := hk₂ n (chainSet_mono badSet (Nat.le_max_right k₁ k₂) hSn)
  have hφpair : Holds stdStruct (pairEnv n (skolemFun ψb n)) φ := by
    apply (holds_congr stdStruct φ (fun v hv => ?_)).mp hφn
    match v with
    | 0 =>
      change skolemFun idRep n = n
      exact skolemFun_idRep n
    | 1 =>
      rfl
    | m + 2 =>
      have hnf := hFree (m + 2) (by omega)
      rw [hnf] at hv
      cases hv
  exact hBad (skolemFun ψb n) hlen hφpair

/-! ### Part 4: Unconditional Unprovability of Totality of Exponentiation -/

private theorem sq_le_pow2 : ∀ n : Nat, 4 ≤ n → n * n ≤ 2 ^ n := by
  intro n
  induction n with
  | zero => omega
  | succ m ih =>
    intro hm
    by_cases h4 : m < 4
    · have hm4 : m = 3 := by omega
      subst hm4
      decide
    · have hih := ih (by omega)
      rw [Nat.pow_succ]
      have hstep : (m + 1) * (m + 1) ≤ m * m * 2 := by
        have h1 : 2 * m + 1 ≤ m * m := by
          have h2 : 4 * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
          omega
        have h3 : (m + 1) * (m + 1) = m * m + (2 * m + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          omega
        omega
      exact Nat.le_trans hstep (Nat.mul_le_mul_right 2 hih)

private theorem lt_pow2_self : ∀ k : Nat, k < 2 ^ k := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

private theorem expTotality_valid : ValidIn stdStruct expTotality := by
  intro ρ (x : Nat)
  apply (holds_ex stdStruct _ 1 _).mpr
  refine ⟨(2 ^ x : Nat), ?_⟩
  simp only [Holds, evalTerm, stdStruct, updateEnv_self,
             updateEnv_ne _ (by omega : (0 : Nat) ≠ 1)]
  exact bitLen_pow2 x

private theorem expTotality_unprovable : ¬ Provable S2Axiom expTotality := by
  intro hProv
  let φ : Formula := Formula.eq (Term.len (Term.var 1)) (Term.succ (Term.var 0))
  have hB : IsBounded φ := trivial
  have hFree : ∀ v : Nat, v ≥ 2 → freeIn v φ = false := by
    intro v hv
    simp only [φ, freeIn, termOccurs, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  rcases parikh_bounding φ hB hFree hProv with ⟨d, N, hbound⟩
  let r := max (d + 3) (max N 4)
  let k := (d + 1) * r
  let x := 2 ^ k
  have hr4 : 4 ≤ r := Nat.le_trans (Nat.le_max_right N 4) (Nat.le_max_right (d + 3) _)
  have hrN : N ≤ r := Nat.le_trans (Nat.le_max_left N 4) (Nat.le_max_right (d + 3) _)
  have hrd : d + 3 ≤ r := Nat.le_max_left (d + 3) _
  have hkr : r ≤ k := by
    have : 1 * r ≤ (d + 1) * r := Nat.mul_le_mul_right r (by omega)
    omega
  have hxN : N ≤ x := Nat.le_trans hrN (Nat.le_trans hkr (Nat.le_of_lt (lt_pow2_self k)))
  rcases hbound x hxN with ⟨y, hylen, hφ⟩
  simp only [φ, Holds, evalTerm, stdStruct, pairEnv] at hφ
  rw [hφ] at hylen
  have hlenx : bitLen x = k + 1 := bitLen_pow2 k
  rw [hlenx] at hylen
  have hk2_le_rr : k + 2 ≤ r * r := by
    have h1 : (d + 1) * r + 2 * r ≤ r * r := by
      have : (d + 1 + 2) * r ≤ r * r := Nat.mul_le_mul_right r (by omega)
      rw [Nat.add_mul] at this
      exact this
    omega
  have hk2_le_pow : k + 2 ≤ 2 ^ r := Nat.le_trans hk2_le_rr (sq_le_pow2 r hr4)
  have hpow_d : (1 + (k + 1)) ^ d ≤ (2 ^ r) ^ d := by
    have : 1 + (k + 1) = k + 2 := by omega
    rw [this]
    exact Nat.pow_le_pow_left hk2_le_pow d
  have h2r_gt1 : 1 < 2 ^ r := by
    have := lt_pow2_self r
    omega
  have hpow_lt : (2 ^ r) ^ d < 2 ^ k := by
    have hpos : 1 ≤ (2 ^ r) ^ d := Nat.one_le_pow d (2 ^ r) (by omega)
    calc (2 ^ r) ^ d
        = (2 ^ r) ^ d * 1 := (Nat.mul_one _).symm
      _ < (2 ^ r) ^ d * 2 ^ r := Nat.mul_lt_mul_of_pos_left h2r_gt1 hpos
      _ = (2 ^ r) ^ (d + 1) := (Nat.pow_succ (2 ^ r) d).symm
      _ = 2 ^ (r * (d + 1)) := (Nat.pow_mul 2 r (d + 1)).symm
      _ = 2 ^ k := by rw [Nat.mul_comm]
  omega

end OMA.S_mo_280281

/-- Complete solution for `mo-280281` (*Provability in S^1_2*). -/
theorem OMA.solution : type_of% @OMA.S_mo_280281.main :=
  ⟨OMA.S_mo_280281.soundness,
   OMA.S_mo_280281.term_bitLen_poly,
   OMA.S_mo_280281.parikh_bounding,
   ⟨OMA.S_mo_280281.expTotality_valid, OMA.S_mo_280281.expTotality_unprovable⟩⟩

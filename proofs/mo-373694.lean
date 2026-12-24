import OMAStatements.S_mo_373694
import Mathlib
-- Credit: @pankajarm

namespace OMA.X246B

open OMA.S_mo_373694

/-! Infrastructure: Mathlib instances on the first-principles structures. -/

instance arAdd (A : AssocRing) : Add A.R := ⟨A.add⟩
instance arMul (A : AssocRing) : Mul A.R := ⟨A.mul⟩
instance arNeg (A : AssocRing) : Neg A.R := ⟨A.neg⟩
instance arZero (A : AssocRing) : Zero A.R := ⟨A.zero⟩
instance arOne (A : AssocRing) : One A.R := ⟨A.one⟩

instance arRing (A : AssocRing) : Ring A.R :=
  Ring.ofMinimalAxioms A.add_assoc A.zero_add A.add_left_neg A.mul_assoc A.one_mul A.mul_one
    A.left_distrib A.right_distrib

@[simp] theorem ar_add (A : AssocRing) (a b : A.R) : A.add a b = a + b := rfl
@[simp] theorem ar_mul (A : AssocRing) (a b : A.R) : A.mul a b = a * b := rfl
@[simp] theorem ar_neg (A : AssocRing) (a : A.R) : A.neg a = -a := rfl
@[simp] theorem ar_zero (A : AssocRing) : A.zero = 0 := rfl
@[simp] theorem ar_one (A : AssocRing) : A.one = 1 := rfl

instance lmAdd {A : AssocRing} (M : LeftMod A) : Add M.M := ⟨M.add⟩
instance lmNeg {A : AssocRing} (M : LeftMod A) : Neg M.M := ⟨M.neg⟩
instance lmZero {A : AssocRing} (M : LeftMod A) : Zero M.M := ⟨M.zero⟩
instance lmSMul {A : AssocRing} (M : LeftMod A) : SMul A.R M.M := ⟨M.smul⟩

instance lmACG {A : AssocRing} (M : LeftMod A) : AddCommGroup M.M :=
  { AddGroup.ofLeftAxioms M.add_assoc M.zero_add M.add_left_neg with
    add_comm := M.add_comm }

@[simp] theorem lm_add {A : AssocRing} (M : LeftMod A) (a b : M.M) : M.add a b = a + b := rfl
@[simp] theorem lm_neg {A : AssocRing} (M : LeftMod A) (a : M.M) : M.neg a = -a := rfl
@[simp] theorem lm_zero {A : AssocRing} (M : LeftMod A) : M.zero = 0 := rfl
@[simp] theorem lm_smul {A : AssocRing} (M : LeftMod A) (r : A.R) (a : M.M) :
    M.smul r a = r • a := rfl

instance lmModule {A : AssocRing} (M : LeftMod A) : Module A.R M.M where
  smul_add := M.smul_add
  add_smul := M.add_smul
  mul_smul := M.mul_smul
  one_smul := M.one_smul
  zero_smul x := by
    have h : M.smul (A.add 0 0) x = M.add (M.smul 0 x) (M.smul 0 x) := M.add_smul _ _ _
    rw [show A.add (0 : A.R) 0 = 0 from add_zero (0 : A.R)] at h
    exact (add_eq_left.mp h.symm)
  smul_zero r := by
    have h : M.smul r (M.add 0 0) = M.add (M.smul r 0) (M.smul r 0) := M.smul_add _ _ _
    rw [show M.add (0 : M.M) 0 = 0 from M.zero_add 0] at h
    exact (add_eq_left.mp h.symm)

theorem lmh_ext {A : AssocRing} {M N : LeftMod A} (f g : LeftModHom A M N)
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  congr 1
  funext x; exact h x

/-- additive group hom attached to a module hom -/
def lmhAdd {A : AssocRing} {M N : LeftMod A} (f : LeftModHom A M N) : M.M →+ N.M :=
  AddMonoidHom.mk' f.toFun f.map_add

theorem lmh_zero {A : AssocRing} {M N : LeftMod A} (f : LeftModHom A M N) :
    f.toFun 0 = 0 := (lmhAdd f).map_zero

theorem lmh_neg {A : AssocRing} {M N : LeftMod A} (f : LeftModHom A M N) (x : M.M) :
    f.toFun (-x) = -f.toFun x := (lmhAdd f).map_neg x

theorem sumMod_eq {A : AssocRing} (M : LeftMod A) {d : Nat} (f : Fin d → M.M) :
    ∀ k, sumMod M f k = ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), f i
  | 0 => by simp [sumMod]
  | k + 1 => by
    rw [sumMod]
    split_ifs with h
    · rw [sumMod_eq M f k]
      have e : Finset.univ.filter (fun i : Fin d => i.val < k + 1) =
          insert ⟨k, h⟩ (Finset.univ.filter (fun i : Fin d => i.val < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | h1
          · exact Or.inr h1
          · exact Or.inl (Fin.ext h1)
        · rintro (h1 | h1)
          · subst h1; simp
          · omega
      rw [e, Finset.sum_insert (by simp), add_comm]
      rfl
    · rw [sumMod_eq M f k]
      congr 1
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := i.isLt
      omega

theorem sumMod_full {A : AssocRing} (M : LeftMod A) {d : Nat} (f : Fin d → M.M) :
    sumMod M f d = ∑ i, f i := by
  rw [sumMod_eq]
  congr 1
  ext i; simp

theorem sumRing_eq (A : AssocRing) {d : Nat} (f : Fin d → A.R) :
    ∀ k, sumRing A f k = ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), f i
  | 0 => by simp [sumRing]
  | k + 1 => by
    rw [sumRing]
    split_ifs with h
    · rw [sumRing_eq A f k]
      have e : Finset.univ.filter (fun i : Fin d => i.val < k + 1) =
          insert ⟨k, h⟩ (Finset.univ.filter (fun i : Fin d => i.val < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | h1
          · exact Or.inr h1
          · exact Or.inl (Fin.ext h1)
        · rintro (h1 | h1)
          · subst h1; simp
          · omega
      rw [e, Finset.sum_insert (by simp), add_comm]
      rfl
    · rw [sumRing_eq A f k]
      congr 1
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := i.isLt
      omega

theorem sumRing_full (A : AssocRing) {d : Nat} (f : Fin d → A.R) :
    sumRing A f d = ∑ i, f i := by
  rw [sumRing_eq]
  congr 1
  ext i; simp

theorem applySign_eq {A : AssocRing} (M : LeftMod A) (n : Nat) (x : M.M) :
    applySign M n x = ((-1 : Int) ^ n) • x := by
  unfold applySign
  rcases Nat.even_or_odd n with h | h
  · rw [if_pos (Nat.even_iff.mp h), h.neg_one_pow, one_smul]
  · rw [if_neg (by have := Nat.odd_iff.mp h; omega), h.neg_one_pow, neg_smul, one_smul]
    rfl

theorem smul_zsmul' {A : AssocRing} (M : LeftMod A) (r : A.R) (z : Int) (x : M.M) :
    r • (z • x) = z • (r • x) :=
  map_zsmul (DistribSMul.toAddMonoidHom M.M r) z x

/-! Part 1 -/

def tEval {R S : AssocRing} {B : Bimod R S} {N : LeftMod S} {M : LeftMod R}
    (ψ : LeftModHom S N (rightAdjoint R S B M)) : TensorExpr R S B N → M.M
  | .zero => 0
  | .pure b n => (ψ.toFun n).toFun b
  | .add x y => tEval ψ x + tEval ψ y
  | .neg x => -tEval ψ x

theorem tEval_rel {R S : AssocRing} {B : Bimod R S} {N : LeftMod S} {M : LeftMod R}
    (ψ : LeftModHom S N (rightAdjoint R S B M)) {x y : TensorExpr R S B N}
    (h : TensorRel R S B N x y) : tEval ψ x = tEval ψ y := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | add_congr _ _ ih1 ih2 => simp only [tEval, ih1, ih2]
  | neg_congr _ ih => simp only [tEval, ih]
  | add_assoc _ _ _ => simp only [tEval]; abel
  | zero_add _ => simp only [tEval]; abel
  | add_comm _ _ => simp only [tEval]; abel
  | add_left_neg _ => simp only [tEval]; abel
  | add_left b1 b2 n => exact (ψ.toFun n).map_add b1 b2
  | add_right b n1 n2 =>
    simp only [tEval]
    rw [ψ.map_add]
    rfl
  | smul_mid b s n =>
    simp only [tEval]
    rw [ψ.map_smul]
    rfl

theorem tEval_smul {R S : AssocRing} {B : Bimod R S} {N : LeftMod S} {M : LeftMod R}
    (ψ : LeftModHom S N (rightAdjoint R S B M)) (r : R.R) (x : TensorExpr R S B N) :
    tEval ψ (tensorExprSmul r x) = r • tEval ψ x := by
  induction x with
  | zero => simp [tEval, tensorExprSmul]
  | pure b n => exact (ψ.toFun n).map_smul r b
  | add x y ihx ihy => simp only [tEval, tensorExprSmul, ihx, ihy, smul_add]
  | neg x ih => simp only [tEval, tensorExprSmul, ih, smul_neg]

def ofAdjF {R S : AssocRing} (B : Bimod R S) (N : LeftMod S) (M : LeftMod R)
    (ψ : LeftModHom S N (rightAdjoint R S B M)) :
    LeftModHom R (naivePullback R S B N) M where
  toFun := Quotient.lift (tEval ψ) (fun _ _ h => tEval_rel ψ h)
  map_add x y := by
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    rfl
  map_smul r x := by
    induction x using Quotient.inductionOn with
    | h e => exact tEval_smul ψ r e

def toAdjInner {R S : AssocRing} (B : Bimod R S) (N : LeftMod S) (M : LeftMod R)
    (φ : LeftModHom R (naivePullback R S B N) M) (n : N.M) :
    LeftModHom R B.toLeftMod M where
  toFun b := φ.toFun (pureTensor b n)
  map_add b1 b2 := by
    have e : (pureTensor (B.add b1 b2) n : (naivePullback R S B N).M) =
        (naivePullback R S B N).add (pureTensor b1 n) (pureTensor b2 n) :=
      Quotient.sound (TensorRel.add_left _ _ _)
    show φ.toFun (pureTensor (B.add b1 b2) n) = _
    rw [e]; exact φ.map_add _ _
  map_smul r b := by
    have e : (pureTensor (B.lsmul r b) n : (naivePullback R S B N).M) =
        (naivePullback R S B N).smul r (pureTensor b n) := rfl
    show φ.toFun (pureTensor (B.lsmul r b) n) = _
    rw [e]; exact φ.map_smul _ _

def toAdjF {R S : AssocRing} (B : Bimod R S) (N : LeftMod S) (M : LeftMod R)
    (φ : LeftModHom R (naivePullback R S B N) M) :
    LeftModHom S N (rightAdjoint R S B M) where
  toFun n := toAdjInner B N M φ n
  map_add n1 n2 := by
    apply lmh_ext
    intro b
    show φ.toFun (pureTensor b (N.add n1 n2)) = _
    have e : (pureTensor b (N.add n1 n2) : (naivePullback R S B N).M) =
        (naivePullback R S B N).add (pureTensor b n1) (pureTensor b n2) :=
      Quotient.sound (TensorRel.add_right _ _ _)
    rw [e]; exact φ.map_add _ _
  map_smul s n := by
    apply lmh_ext
    intro b
    show φ.toFun (pureTensor b (N.smul s n)) = φ.toFun (pureTensor (B.rsmul b s) n)
    have e : (pureTensor (B.rsmul b s) n : (naivePullback R S B N).M) =
        pureTensor b (N.smul s n) :=
      Quotient.sound (TensorRel.smul_mid _ _ _)
    rw [e]

theorem part1a : ∀ (R S : AssocRing) (B : Bimod R S) (N : LeftMod S) (M : LeftMod R),
      ∃ (toAdj : LeftModHom R (naivePullback R S B N) M → LeftModHom S N (rightAdjoint R S B M))
        (ofAdj : LeftModHom S N (rightAdjoint R S B M) → LeftModHom R (naivePullback R S B N) M),
        (∀ φ, ofAdj (toAdj φ) = φ) ∧
        (∀ ψ, toAdj (ofAdj ψ) = ψ) ∧
        (∀ φ b n, ((toAdj φ).toFun n).toFun b = φ.toFun (pureTensor b n)) := by
  intro R S B N M
  refine ⟨toAdjF B N M, ofAdjF B N M, ?_, ?_, fun _ _ _ => rfl⟩
  · intro φ
    apply lmh_ext
    intro x
    induction x using Quotient.inductionOn with
    | h e =>
      show tEval (toAdjF B N M φ) e = φ.toFun (Quotient.mk _ e)
      induction e with
      | zero => exact (lmh_zero φ).symm
      | pure b n => rfl
      | add x y ihx ihy =>
        show tEval _ x + tEval _ y = _
        rw [ihx, ihy]
        exact (φ.map_add (Quotient.mk _ x) (Quotient.mk _ y)).symm
      | neg x ih =>
        show -tEval _ x = _
        rw [ih]
        exact (lmh_neg φ (Quotient.mk _ x)).symm
  · intro ψ
    apply lmh_ext
    intro n
    apply lmh_ext
    intro b
    rfl

theorem part1b : ∀ (R S : AssocRing) (B : Bimod R S) (M1 M2 M3 : LeftMod R)
       (u : LeftModHom R M1 M2) (v : LeftModHom R M2 M3),
      (∀ x y, u.toFun x = u.toFun y → x = y) →
      (∀ x, v.toFun (u.toFun x) = M3.zero) →
      (∀ (ψ : LeftModHom R B.toLeftMod M1) (ψ' : LeftModHom R B.toLeftMod M1),
        (rightAdjointMap B u).toFun ψ = (rightAdjointMap B u).toFun ψ' → ψ = ψ') ∧
      (∀ (ψ : LeftModHom R B.toLeftMod M1),
        (rightAdjointMap B v).toFun ((rightAdjointMap B u).toFun ψ) =
          (rightAdjoint R S B M3).zero) ∧
      (∀ (sec : (y : M2.M) → v.toFun y = M3.zero → { x : M1.M // u.toFun x = y })
         (φ : LeftModHom R B.toLeftMod M2),
        (rightAdjointMap B v).toFun φ = (rightAdjoint R S B M3).zero →
        ∃ ψ : LeftModHom R B.toLeftMod M1, (rightAdjointMap B u).toFun ψ = φ) := by
  intro R S B M1 M2 M3 u v hu hvu
  refine ⟨?_, ?_, ?_⟩
  · intro ψ ψ' h
    apply lmh_ext
    intro b
    apply hu
    exact congrArg (fun f => LeftModHom.toFun f b) h
  · intro ψ
    apply lmh_ext
    intro b
    exact hvu _
  · intro sec φ hφ
    have hz : ∀ b, v.toFun (φ.toFun b) = M3.zero := fun b =>
      congrArg (fun f => LeftModHom.toFun f b) hφ
    refine ⟨⟨fun b => (sec (φ.toFun b) (hz b)).val, ?_, ?_⟩, ?_⟩
    · intro x y
      apply hu
      rw [u.map_add, (sec _ _).property, (sec _ _).property, (sec _ _).property]
      exact φ.map_add x y
    · intro r x
      apply hu
      rw [u.map_smul, (sec _ _).property, (sec _ _).property]
      exact φ.map_smul r x
    · apply lmh_ext
      intro b
      exact (sec _ _).property


/-! Part 2: bit counting -/

theorem cnt_le {d : Nat} (v : Fin d → Bool) : ∀ n, countTrueBelow v n ≤ n
  | 0 => le_refl _
  | n + 1 => by
    have := cnt_le v n
    simp only [countTrueBelow]
    split_ifs <;> omega

theorem cnt_lt_of_false {d : Nat} (v : Fin d → Bool) (j : Fin d) (hj : v j = false) :
    ∀ n, j.val < n → countTrueBelow v n < n
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    simp only [countTrueBelow]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h1 | h1
    · have := cnt_lt_of_false v j hj n h1
      split_ifs <;> omega
    · have := cnt_le v n
      have hn : n < d := h1 ▸ j.isLt
      rw [dif_pos hn]
      have : v ⟨n, hn⟩ = false := by
        have e : (⟨n, hn⟩ : Fin d) = j := Fin.ext h1.symm
        rw [e]; exact hj
      rw [this]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

theorem cnt_pos_of_true {d : Nat} (v : Fin d → Bool) (j : Fin d) (hj : v j = true) :
    ∀ n, j.val < n → 0 < countTrueBelow v n
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    simp only [countTrueBelow]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h1 | h1
    · have := cnt_pos_of_true v j hj n h1
      split_ifs <;> omega
    · have hn : n < d := h1 ▸ j.isLt
      rw [dif_pos hn]
      have : v ⟨n, hn⟩ = true := by
        have e : (⟨n, hn⟩ : Fin d) = j := Fin.ext h1.symm
        rw [e]; exact hj
      rw [this]; simp

theorem cnt_setFalse {d : Nat} (v : Fin d → Bool) (i : Fin d) :
    ∀ n, countTrueBelow (setFalse v i) n + (if v i = true ∧ i.val < n then 1 else 0) =
      countTrueBelow v n
  | 0 => by simp [countTrueBelow]
  | n + 1 => by
    have ih := cnt_setFalse v i n
    simp only [countTrueBelow]
    by_cases hn : n < d
    · rw [dif_pos hn, dif_pos hn]
      by_cases hin : i.val = n
      · have e : (⟨n, hn⟩ : Fin d) = i := Fin.ext hin.symm
        rw [e]
        simp only [setFalse, if_true, Bool.false_eq_true, ↓reduceIte]
        have h2 : ¬ (v i = true ∧ i.val < n) := fun h => by omega
        rw [if_neg h2] at ih
        by_cases hv : v i = true
        · rw [if_pos ⟨hv, by omega⟩, if_pos hv]; omega
        · rw [if_neg (fun h => hv h.1), if_neg hv]; omega
      · have hne : (⟨n, hn⟩ : Fin d) ≠ i := fun h => hin (by rw [← h])
        have hsf : setFalse v i ⟨n, hn⟩ = v ⟨n, hn⟩ := by
          simp only [setFalse, if_neg hne]
        rw [hsf]
        have hiff : (v i = true ∧ i.val < n + 1) ↔ (v i = true ∧ i.val < n) := by
          constructor
          · rintro ⟨a, b⟩; exact ⟨a, by omega⟩
          · rintro ⟨a, b⟩; exact ⟨a, by omega⟩
        rw [if_congr hiff rfl rfl]
        omega
    · rw [dif_neg hn, dif_neg hn]
      have hiff : (v i = true ∧ i.val < n + 1) ↔ (v i = true ∧ i.val < n) := by
        have := i.isLt
        constructor
        · rintro ⟨a, b⟩; exact ⟨a, by omega⟩
        · rintro ⟨a, b⟩; exact ⟨a, by omega⟩
      rw [if_congr hiff rfl rfl]
      omega

theorem bw_setFalse {d : Nat} (v : Fin d → Bool) (i : Fin d) (hv : v i = true) :
    bitWeight (setFalse v i) + 1 = bitWeight v := by
  have := cnt_setFalse v i d
  rw [if_pos ⟨hv, i.isLt⟩] at this
  exact this

theorem bw_le {d : Nat} (v : Fin d → Bool) : bitWeight v ≤ d := cnt_le v d

theorem bw_full {d : Nat} (v : Fin d → Bool) (h : bitWeight v = d) : v = fun _ => true := by
  funext j
  by_contra hj
  have := cnt_lt_of_false v j (by simpa using hj) d j.isLt
  unfold bitWeight at h
  omega

theorem bw_empty {d : Nat} (v : Fin d → Bool) (h : bitWeight v = 0) : v = fun _ => false := by
  funext j
  by_contra hj
  have := cnt_pos_of_true v j (by simpa using hj) d j.isLt
  unfold bitWeight at h
  omega

theorem cnt_full {d : Nat} : ∀ n, n ≤ d → countTrueBelow (fun _ : Fin d => true) n = n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [countTrueBelow]
    rw [dif_pos (by omega), cnt_full n (by omega)]
    show (1 : Nat) + n = n + 1
    omega

theorem cnt_empty {d : Nat} : ∀ n, countTrueBelow (fun _ : Fin d => false) n = 0
  | 0 => rfl
  | n + 1 => by
    simp only [countTrueBelow]
    rw [cnt_empty n]
    split_ifs <;> simp_all

/-! Part 2: the de Rham differential -/

section DR

variable {d : Nat} (S : RelDiffSys d) (M : LeftMod S.DX)

abbrev FF (p : Nat) : Type := (drMod S M p).M

theorem drform_ext {p : Nat} (a b : DRForm S M p) (h : ∀ v, a.coeff v = b.coeff v) : a = b := by
  cases a; cases b
  congr 1
  funext v; exact h v

theorem drMod_add_coeff {p : Nat} (a b : FF S M p) (v : Fin d → Bool) :
    (a + b).coeff v = a.coeff v + b.coeff v := rfl

theorem drMod_neg_coeff {p : Nat} (a : FF S M p) (v : Fin d → Bool) :
    (-a).coeff v = -a.coeff v := rfl

theorem drMod_zero_coeff {p : Nat} (v : Fin d → Bool) :
    (0 : FF S M p).coeff v = 0 := rfl

theorem drMod_smul_coeff {p : Nat} (r : S.DY.R) (a : FF S M p) (v : Fin d → Bool) :
    (r • a).coeff v = S.incl.toFun r • a.coeff v := rfl

theorem dsub_coeff {p : Nat} (a b : FF S M p) (v : Fin d → Bool) :
    (a - b).coeff v = a.coeff v - b.coeff v := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; rfl

theorem d_coeff {p : Nat} (ω : DRForm S M p) (v : Fin d → Bool) :
    (dDRFun S M p ω).coeff v = if bitWeight v = p + 1 then
      ∑ i, (if v i = true then ((-1 : Int) ^ (countTrueBelow v i.val)) •
        (S.deriv i • ω.coeff (setFalse v i)) else 0) else 0 := by
  simp only [dDRFun, sumMod_full, applySign_eq, lm_smul, lm_zero]

theorem d_add {p : Nat} (a b : DRForm S M p) :
    dDRFun S M p ((drMod S M p).add a b) =
      (drMod S M (p + 1)).add (dDRFun S M p a) (dDRFun S M p b) := by
  apply drform_ext
  intro v
  show _ = M.add _ _
  erw [d_coeff, d_coeff, d_coeff]
  rw [lm_add]
  split_ifs
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs
    · show _ • (_ • M.add _ _) = _
      rw [lm_add, smul_add, smul_add]
    · simp
  · simp

def dHom (p : Nat) : FF S M p →+ FF S M (p + 1) :=
  AddMonoidHom.mk' (dDRFun S M p) (fun a b => d_add S M a b)

theorem d_smul {p : Nat} (r : S.DY.R) (a : DRForm S M p) :
    dDRFun S M p ((drMod S M p).smul r a) = (drMod S M (p + 1)).smul r (dDRFun S M p a) := by
  apply drform_ext
  intro v
  show _ = M.smul _ _
  erw [d_coeff, d_coeff]
  rw [lm_smul]
  split_ifs
  · rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs
    · show _ • (_ • M.smul _ _) = _
      rw [lm_smul, smul_zsmul', ← mul_smul, ← mul_smul]
      have e := S.deriv_incl_comm i r
      simp only [ar_mul] at e
      rw [e]
    · simp
  · simp

theorem dd_zero {k : Nat} (ω : DRForm S M k) :
    dDRFun S M (k + 1) (dDRFun S M k ω) = drZero S M (k + 2) := by
  apply drform_ext
  intro v
  rw [d_coeff]
  show _ = (0 : M.M)
  split_ifs with hv
  swap
  · rfl
  -- rewrite into a double sum
  have step : ∀ i : Fin d, (if v i = true then ((-1 : Int) ^ (countTrueBelow v i.val)) •
      (S.deriv i • (dDRFun S M k ω).coeff (setFalse v i)) else 0) =
      ∑ j, (if v i = true ∧ setFalse v i j = true then
        ((-1 : Int) ^ (countTrueBelow v i.val) * (-1 : Int) ^ (countTrueBelow (setFalse v i) j.val))
          • ((S.deriv i * S.deriv j) • ω.coeff (setFalse (setFalse v i) j)) else 0) := by
    intro i
    by_cases hi : v i = true
    · rw [if_pos hi, d_coeff]
      have hw : bitWeight (setFalse v i) = k + 1 := by
        have := bw_setFalse v i hi; omega
      rw [if_pos hw, Finset.smul_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : setFalse v i j = true
      · rw [if_pos hj, if_pos ⟨hi, hj⟩, smul_zsmul']; simp only [mul_smul]
      · rw [if_neg hj, if_neg (fun h => hj h.2), smul_zero, smul_zero]
    · rw [if_neg hi]
      symm
      apply Finset.sum_eq_zero
      intro j _
      rw [if_neg (fun h => hi h.1)]
  rw [Finset.sum_congr rfl (fun i _ => step i), ← Finset.sum_product']
  refine Finset.sum_involution (fun a _ => (a.2, a.1)) ?_ ?_ (fun _ _ => by simp)
    (fun _ _ => rfl)
  · rintro ⟨i, j⟩ _
    dsimp only
    by_cases hc : v i = true ∧ setFalse v i j = true
    · have hij : j ≠ i := by
        intro h; subst h; simp [setFalse] at hc
      have hvj : v j = true := by
        have := hc.2; simp only [setFalse, if_neg hij] at this; exact this
      have hc' : v j = true ∧ setFalse v j i = true := by
        refine ⟨hvj, ?_⟩
        simp only [setFalse, if_neg (Ne.symm hij)]; exact hc.1
      rw [if_pos hc, if_pos hc']
      have hw : setFalse (setFalse v j) i = setFalse (setFalse v i) j := by
        funext x; simp only [setFalse]; split_ifs <;> simp_all
      have hd := S.deriv_comm j i
      simp only [ar_mul] at hd
      rw [hw, hd, ← add_smul]
      have hzero : ((-1 : Int) ^ (countTrueBelow v i.val) *
          (-1 : Int) ^ (countTrueBelow (setFalse v i) j.val) +
          (-1 : Int) ^ (countTrueBelow v j.val) *
          (-1 : Int) ^ (countTrueBelow (setFalse v j) i.val)) = 0 := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
        · -- j < i
          have e1 := cnt_setFalse v i j.val
          rw [if_neg (fun h => by omega)] at e1
          have e2 := cnt_setFalse v j i.val
          rw [if_pos ⟨hvj, hlt⟩] at e2
          obtain ⟨c, hc2⟩ : ∃ c, countTrueBelow v i.val = c + 1 := ⟨_, (e2.symm.trans rfl)⟩
          rw [show countTrueBelow (setFalse v i) j.val = countTrueBelow v j.val by omega,
            show countTrueBelow (setFalse v j) i.val = c by omega, hc2]
          ring
        · -- i < j
          have e1 := cnt_setFalse v i j.val
          rw [if_pos ⟨hc.1, hlt⟩] at e1
          have e2 := cnt_setFalse v j i.val
          rw [if_neg (fun h => by omega)] at e2
          obtain ⟨c, hc2⟩ : ∃ c, countTrueBelow v j.val = c + 1 := ⟨_, (e1.symm.trans rfl)⟩
          rw [show countTrueBelow (setFalse v i) j.val = c by omega,
            show countTrueBelow (setFalse v j) i.val = countTrueBelow v i.val by omega, hc2]
          ring
      rw [hzero, zero_smul]
    · have hc' : ¬ (v j = true ∧ setFalse v j i = true) := by
        rintro ⟨h1, h2⟩
        apply hc
        have hij : i ≠ j := by intro h; subst h; simp [setFalse] at h2
        refine ⟨?_, ?_⟩
        · simp only [setFalse, if_neg hij] at h2; exact h2
        · simp only [setFalse, if_neg (Ne.symm hij)]; exact h1
      rw [if_neg hc, if_neg hc', add_zero]
  · rintro ⟨i, j⟩ _ hne heq
    simp only [Prod.mk.injEq] at heq
    apply hne
    rw [heq.1]
    rw [if_neg]
    simp [setFalse]


/-! Part 2: cohomology modules -/

abbrev up {p : Nat} (x : DRForm S M p) : FF S M p := x

theorem d_eq {p : Nat} (x : DRForm S M p) : dDRFun S M p x = dHom S M p (up S M x) := rfl

theorem d_zero' (p : Nat) : dDRFun S M p (drZero S M p) = drZero S M (p + 1) :=
  (dHom S M p).map_zero

def czero (k : Nat) : DRCycle S M k := ⟨drZero S M k, d_zero' S M k⟩

def cadd {k : Nat} (a b : DRCycle S M k) : DRCycle S M k :=
  ⟨(drMod S M k).add a.val b.val, by
    rw [d_add, a.property, b.property]
    exact (drMod S M (k + 1)).zero_add _⟩

def cneg {k : Nat} (a : DRCycle S M k) : DRCycle S M k :=
  ⟨(drMod S M k).neg a.val, by
    have h := (dHom S M k).map_neg (up S M a.val)
    have ha := a.property
    show dHom S M k (-up S M a.val) = (0 : FF S M (k + 1))
    rw [h]
    show -(up S M (dDRFun S M k a.val)) = 0
    rw [ha]
    exact neg_zero⟩

def csmul {k : Nat} (r : S.DY.R) (a : DRCycle S M k) : DRCycle S M k :=
  ⟨(drMod S M k).smul r a.val, by
    rw [d_smul, a.property]
    exact smul_zero (A := FF S M (k + 1)) r⟩

theorem rel_add_right {k : Nat} (a a' b : DRCycle S M k) (h : DRBoundaryRel S M k a a') :
    DRBoundaryRel S M k (cadd S M a b) (cadd S M a' b) := by
  cases k with
  | zero =>
    have h' : a = a' := Subtype.ext h
    subst h'
    rfl
  | succ j =>
    obtain ⟨η, hη⟩ := h
    refine ⟨η, ?_⟩
    have hη' : up S M a.val + -up S M a'.val = dDRFun S M j η := hη
    show (up S M a.val + up S M b.val) + -(up S M a'.val + up S M b.val) = dDRFun S M j η
    rw [← hη']; abel

theorem rel_add_left {k : Nat} (b a a' : DRCycle S M k) (h : DRBoundaryRel S M k a a') :
    DRBoundaryRel S M k (cadd S M b a) (cadd S M b a') := by
  cases k with
  | zero =>
    have h' : a = a' := Subtype.ext h
    subst h'
    rfl
  | succ j =>
    obtain ⟨η, hη⟩ := h
    refine ⟨η, ?_⟩
    have hη' : up S M a.val + -up S M a'.val = dDRFun S M j η := hη
    show (up S M b.val + up S M a.val) + -(up S M b.val + up S M a'.val) = dDRFun S M j η
    rw [← hη']; abel

theorem rel_neg {k : Nat} (a a' : DRCycle S M k) (h : DRBoundaryRel S M k a a') :
    DRBoundaryRel S M k (cneg S M a) (cneg S M a') := by
  cases k with
  | zero =>
    have h' : a = a' := Subtype.ext h
    subst h'
    rfl
  | succ j =>
    obtain ⟨η, hη⟩ := h
    refine ⟨(drMod S M j).neg η, ?_⟩
    have hη' : up S M a.val + -up S M a'.val = dHom S M j (up S M η) := hη
    show (-up S M a.val) + -(-up S M a'.val) = dHom S M j (-up S M η)
    rw [map_neg, ← hη']; abel

theorem rel_smul {k : Nat} (r : S.DY.R) (a a' : DRCycle S M k) (h : DRBoundaryRel S M k a a') :
    DRBoundaryRel S M k (csmul S M r a) (csmul S M r a') := by
  cases k with
  | zero =>
    have h' : a = a' := Subtype.ext h
    subst h'
    rfl
  | succ j =>
    obtain ⟨η, hη⟩ := h
    refine ⟨(drMod S M j).smul r η, ?_⟩
    have hη' : up S M a.val + -up S M a'.val = dDRFun S M j η := hη
    rw [d_smul]
    show r • up S M a.val + -(r • up S M a'.val) = r • up S M (dDRFun S M j η)
    rw [← hη', smul_add, smul_neg]

def Hmod (k : Nat) : LeftMod S.DY where
  M := drCohomCarrier S M k
  zero := Quot.mk _ (czero S M k)
  add := Quot.map₂ (cadd S M) (fun b a a' h => rel_add_left S M b a a' h)
    (fun a a' b h => rel_add_right S M a a' b h)
  neg := Quot.map (cneg S M) (fun a a' h => rel_neg S M a a' h)
  smul r := Quot.map (csmul S M r) (fun a a' h => rel_smul S M r a a' h)
  add_assoc x y z := by
    induction x using Quot.ind; induction y using Quot.ind; induction z using Quot.ind
    exact congrArg (Quot.mk _) (Subtype.ext ((drMod S M k).add_assoc _ _ _))
  zero_add x := by
    induction x using Quot.ind
    exact congrArg (Quot.mk _) (Subtype.ext ((drMod S M k).zero_add _))
  add_comm x y := by
    induction x using Quot.ind; induction y using Quot.ind
    exact congrArg (Quot.mk _) (Subtype.ext ((drMod S M k).add_comm _ _))
  add_left_neg x := by
    induction x using Quot.ind
    exact congrArg (Quot.mk _) (Subtype.ext ((drMod S M k).add_left_neg _))
  smul_add r x y := by
    induction x using Quot.ind; induction y using Quot.ind
    exact congrArg (Quot.mk _) (Subtype.ext ((drMod S M k).smul_add _ _ _))
  add_smul r s x := by
    induction x using Quot.ind
    exact congrArg (Quot.mk _) (Subtype.ext ((drMod S M k).add_smul _ _ _))
  mul_smul r s x := by
    induction x using Quot.ind
    exact congrArg (Quot.mk _) (Subtype.ext ((drMod S M k).mul_smul _ _ _))
  one_smul x := by
    induction x using Quot.ind
    exact congrArg (Quot.mk _) (Subtype.ext ((drMod S M k).one_smul _))

theorem Hmod_gm (k : Nat) : IsGaussManinCohom S M k (Hmod S M k) :=
  ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩

end DR

theorem part2 : ∀ (d : Nat) (S : RelDiffSys d) (M : LeftMod S.DX) (k : Nat),
      (∀ ω : DRForm S M k, dDRFun S M (k + 1) (dDRFun S M k ω) = drZero S M (k + 2)) ∧
      (∀ ω1 ω2 : DRForm S M k,
        dDRFun S M k ((drMod S M k).add ω1 ω2) =
          (drMod S M (k + 1)).add (dDRFun S M k ω1) (dDRFun S M k ω2)) ∧
      (∀ (r : S.DY.R) (ω : DRForm S M k),
        dDRFun S M k ((drMod S M k).smul r ω) =
          (drMod S M (k + 1)).smul r (dDRFun S M k ω)) ∧
      (∃ H : LeftMod S.DY, IsGaussManinCohom S M k H) := fun d S M k =>
  ⟨dd_zero S M, d_add S M, d_smul S M, ⟨Hmod S M k, Hmod_gm S M k⟩⟩



/-! Part 3: transfer bimodule and coinvariants -/

section P3

variable {d : Nat} (S : RelDiffSys d) (M : LeftMod S.DX)

theorem ideal_iff (x : S.DX.R) :
    InRelLeftIdeal S x ↔ ∃ c : Fin d → S.DX.R, x = ∑ i, c i * S.deriv i := by
  unfold InRelLeftIdeal
  simp only [sumRing_full, ar_mul]

theorem ideal_zero : InRelLeftIdeal S 0 :=
  (ideal_iff S 0).mpr ⟨fun _ => 0, by simp⟩

theorem ideal_add {x y : S.DX.R} (hx : InRelLeftIdeal S x) (hy : InRelLeftIdeal S y) :
    InRelLeftIdeal S (x + y) := by
  rw [ideal_iff] at *
  obtain ⟨c, rfl⟩ := hx
  obtain ⟨c', rfl⟩ := hy
  exact ⟨fun i => c i + c' i, by rw [← Finset.sum_add_distrib]; simp only [add_mul]⟩

theorem ideal_neg {x : S.DX.R} (hx : InRelLeftIdeal S x) : InRelLeftIdeal S (-x) := by
  rw [ideal_iff] at *
  obtain ⟨c, rfl⟩ := hx
  exact ⟨fun i => -c i, by rw [← Finset.sum_neg_distrib]; simp only [neg_mul]⟩

theorem ideal_lmul (r : S.DX.R) {x : S.DX.R} (hx : InRelLeftIdeal S x) :
    InRelLeftIdeal S (r * x) := by
  rw [ideal_iff] at *
  obtain ⟨c, rfl⟩ := hx
  exact ⟨fun i => r * c i, by rw [Finset.mul_sum]; simp only [mul_assoc]⟩

theorem ideal_rmul (p : S.DY.R) {x : S.DX.R} (hx : InRelLeftIdeal S x) :
    InRelLeftIdeal S (x * S.incl.toFun p) := by
  rw [ideal_iff] at *
  obtain ⟨c, rfl⟩ := hx
  refine ⟨fun i => c i * S.incl.toFun p, ?_⟩
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have e := S.deriv_incl_comm i p
  simp only [ar_mul] at e
  rw [mul_assoc, e, mul_assoc]

theorem ideal_deriv (i : Fin d) : InRelLeftIdeal S (S.deriv i) := by
  rw [ideal_iff]
  refine ⟨fun j => if j = i then 1 else 0, ?_⟩
  simp

def trSetoid : Setoid S.DX.R where
  r := TransferRel S
  iseqv := by
    refine ⟨fun x => ?_, fun {x y} h => ?_, fun {x y z} h1 h2 => ?_⟩
    · show InRelLeftIdeal S (S.DX.add x (S.DX.neg x))
      simp only [ar_add, ar_neg, add_neg_cancel]; exact ideal_zero S
    · have := ideal_neg S h
      show InRelLeftIdeal S (S.DX.add y (S.DX.neg x))
      simp only [ar_add, ar_neg, neg_add_rev, neg_neg] at this ⊢
      exact this
    · have := ideal_add S h1 h2
      show InRelLeftIdeal S (S.DX.add x (S.DX.neg z))
      simp only [ar_add, ar_neg] at this ⊢
      convert this using 1; abel

theorem tr_iff (x y : S.DX.R) : (trSetoid S) x y ↔ InRelLeftIdeal S (x - y) := by
  show InRelLeftIdeal S (S.DX.add x (S.DX.neg y)) ↔ _
  simp only [ar_add, ar_neg, sub_eq_add_neg]

theorem tr_of {x y : S.DX.R} (h : InRelLeftIdeal S (x - y)) : (trSetoid S) x y :=
  (tr_iff S x y).mpr h

theorem tr_to {x y : S.DX.R} (h : (trSetoid S) x y) : InRelLeftIdeal S (x - y) :=
  (tr_iff S x y).mp h

def trB : Bimod S.DX S.DY where
  B := Quotient (trSetoid S)
  zero := Quotient.mk _ 0
  add := Quotient.map₂ (· + ·) (fun a a' ha b b' hb => tr_of S (by
    have := ideal_add S (tr_to S ha) (tr_to S hb)
    convert this using 1; abel))
  neg := Quotient.map (fun a => -a) (fun a a' ha => tr_of S (by
    have := ideal_neg S (tr_to S ha)
    convert this using 1; abel))
  lsmul r := Quotient.map (fun a => r * a) (fun a a' ha => tr_of S (by
    have := ideal_lmul S r (tr_to S ha)
    convert this using 1; rw [mul_sub]))
  rsmul x p := Quotient.map (fun a => a * S.incl.toFun p) (fun a a' ha => tr_of S (by
    have := ideal_rmul S p (tr_to S ha)
    convert this using 1; rw [sub_mul])) x
  add_assoc x y z := by
    induction x using Quotient.inductionOn; induction y using Quotient.inductionOn
    induction z using Quotient.inductionOn
    exact congrArg (Quotient.mk _) (add_assoc _ _ _)
  zero_add x := by
    induction x using Quotient.inductionOn
    exact congrArg (Quotient.mk _) (zero_add _)
  add_comm x y := by
    induction x using Quotient.inductionOn; induction y using Quotient.inductionOn
    exact congrArg (Quotient.mk _) (add_comm _ _)
  add_left_neg x := by
    induction x using Quotient.inductionOn
    exact congrArg (Quotient.mk _) (neg_add_cancel _)
  lsmul_add r x y := by
    induction x using Quotient.inductionOn; induction y using Quotient.inductionOn
    exact congrArg (Quotient.mk _) (mul_add _ _ _)
  add_lsmul r1 r2 x := by
    induction x using Quotient.inductionOn
    exact congrArg (Quotient.mk _) (add_mul _ _ _)
  mul_lsmul r1 r2 x := by
    induction x using Quotient.inductionOn
    exact congrArg (Quotient.mk _) (mul_assoc _ _ _)
  one_lsmul x := by
    induction x using Quotient.inductionOn
    exact congrArg (Quotient.mk _) (one_mul _)
  rsmul_add x y s := by
    induction x using Quotient.inductionOn; induction y using Quotient.inductionOn
    exact congrArg (Quotient.mk _) (add_mul _ _ _)
  add_rsmul x s1 s2 := by
    induction x using Quotient.inductionOn
    refine congrArg (Quotient.mk _) ?_
    show _ * S.incl.toFun (S.DY.add s1 s2) = _
    rw [S.incl.map_add]; exact mul_add _ _ _
  rsmul_mul x s1 s2 := by
    induction x using Quotient.inductionOn
    refine congrArg (Quotient.mk _) ?_
    show _ * S.incl.toFun (S.DY.mul s1 s2) = _
    rw [S.incl.map_mul]; exact (mul_assoc _ _ _).symm
  rsmul_one x := by
    induction x using Quotient.inductionOn
    refine congrArg (Quotient.mk _) ?_
    show _ * S.incl.toFun S.DY.one = _
    rw [S.incl.map_one]; exact mul_one _
  lr_comm r x s := by
    induction x using Quotient.inductionOn
    exact congrArg (Quotient.mk _) (mul_assoc _ _ _).symm

def qB (x : S.DX.R) : (trB S).B := Quotient.mk _ x

theorem qB_iff (r1 r2 : S.DX.R) : qB S r1 = qB S r2 ↔ TransferRel S r1 r2 :=
  Quotient.eq

/-! coinvariants -/

theorem dim_iff (m : M.M) :
    InDerivIm S M m ↔ ∃ c : Fin d → M.M, m = ∑ i, S.deriv i • c i := by
  unfold InDerivIm
  simp only [sumMod_full, lm_smul]

theorem dim_zero : InDerivIm S M 0 :=
  (dim_iff S M 0).mpr ⟨fun _ => 0, by simp⟩

theorem dim_add {x y : M.M} (hx : InDerivIm S M x) (hy : InDerivIm S M y) :
    InDerivIm S M (x + y) := by
  rw [dim_iff] at *
  obtain ⟨c, rfl⟩ := hx
  obtain ⟨c', rfl⟩ := hy
  exact ⟨fun i => c i + c' i, by rw [← Finset.sum_add_distrib]; simp only [smul_add]⟩

theorem dim_neg {x : M.M} (hx : InDerivIm S M x) : InDerivIm S M (-x) := by
  rw [dim_iff] at *
  obtain ⟨c, rfl⟩ := hx
  exact ⟨fun i => -c i, by rw [← Finset.sum_neg_distrib]; simp only [smul_neg]⟩

theorem dim_smul (p : S.DY.R) {x : M.M} (hx : InDerivIm S M x) :
    InDerivIm S M (S.incl.toFun p • x) := by
  rw [dim_iff] at *
  obtain ⟨c, rfl⟩ := hx
  refine ⟨fun i => S.incl.toFun p • c i, ?_⟩
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have e := S.deriv_incl_comm i p
  simp only [ar_mul] at e
  rw [← mul_smul, ← mul_smul, e]

def coSetoid : Setoid M.M where
  r := CoinvarRel S M
  iseqv := by
    refine ⟨fun x => ?_, fun {x y} h => ?_, fun {x y z} h1 h2 => ?_⟩
    · show InDerivIm S M (M.add x (M.neg x))
      simp only [lm_add, lm_neg, add_neg_cancel]; exact dim_zero S M
    · have := dim_neg S M h
      show InDerivIm S M (M.add y (M.neg x))
      simp only [lm_add, lm_neg, neg_add_rev, neg_neg] at this ⊢
      exact this
    · have := dim_add S M h1 h2
      show InDerivIm S M (M.add x (M.neg z))
      simp only [lm_add, lm_neg] at this ⊢
      convert this using 1; abel

theorem co_iff (x y : M.M) : (coSetoid S M) x y ↔ InDerivIm S M (x - y) := by
  show InDerivIm S M (M.add x (M.neg y)) ↔ _
  simp only [lm_add, lm_neg, sub_eq_add_neg]

theorem co_of {x y : M.M} (h : InDerivIm S M (x - y)) : (coSetoid S M) x y :=
  (co_iff S M x y).mpr h

theorem co_to {x y : M.M} (h : (coSetoid S M) x y) : InDerivIm S M (x - y) :=
  (co_iff S M x y).mp h

def Fsh : LeftMod S.DY where
  M := Quotient (coSetoid S M)
  zero := Quotient.mk _ 0
  add := Quotient.map₂ (· + ·) (fun a a' ha b b' hb => co_of S M (by
    have := dim_add S M (co_to S M ha) (co_to S M hb)
    convert this using 1; abel))
  neg := Quotient.map (fun a => -a) (fun a a' ha => co_of S M (by
    have := dim_neg S M (co_to S M ha)
    convert this using 1; abel))
  smul p := Quotient.map (fun a => S.incl.toFun p • a) (fun a a' ha => co_of S M (by
    have := dim_smul S M p (co_to S M ha)
    convert this using 1; rw [smul_sub]))
  add_assoc x y z := by
    induction x using Quotient.inductionOn; induction y using Quotient.inductionOn
    induction z using Quotient.inductionOn
    exact congrArg (Quotient.mk _) (add_assoc _ _ _)
  zero_add x := by
    induction x using Quotient.inductionOn
    exact congrArg (Quotient.mk _) (zero_add _)
  add_comm x y := by
    induction x using Quotient.inductionOn; induction y using Quotient.inductionOn
    exact congrArg (Quotient.mk _) (add_comm _ _)
  add_left_neg x := by
    induction x using Quotient.inductionOn
    exact congrArg (Quotient.mk _) (neg_add_cancel _)
  smul_add r x y := by
    induction x using Quotient.inductionOn; induction y using Quotient.inductionOn
    exact congrArg (Quotient.mk _) (smul_add _ _ _)
  add_smul r s x := by
    induction x using Quotient.inductionOn
    refine congrArg (Quotient.mk _) ?_
    show S.incl.toFun (S.DY.add r s) • _ = _
    rw [S.incl.map_add]; exact add_smul _ _ _
  mul_smul r s x := by
    induction x using Quotient.inductionOn
    refine congrArg (Quotient.mk _) ?_
    show S.incl.toFun (S.DY.mul r s) • _ = _
    rw [S.incl.map_mul]; exact mul_smul _ _ _
  one_smul x := by
    induction x using Quotient.inductionOn
    refine congrArg (Quotient.mk _) ?_
    show S.incl.toFun S.DY.one • _ = _
    rw [S.incl.map_one]; exact one_smul _ _

def qF (m : M.M) : (Fsh S M).M := Quotient.mk _ m

end P3


/-! Part 3: identifications -/

section P3b

variable {d : Nat} (S : RelDiffSys d) (M : LeftMod S.DX)

def allF (d : Nat) : Fin d → Bool := fun _ => false
def allT (d : Nat) : Fin d → Bool := fun _ => true
def single {d : Nat} (i : Fin d) : Fin d → Bool := fun j => decide (j = i)

theorem bw_allF (d : Nat) : bitWeight (allF d) = 0 := cnt_empty d
theorem bw_allT (d : Nat) : bitWeight (allT d) = d := cnt_full d le_rfl

theorem sf_single {d : Nat} (i : Fin d) : setFalse (single i) i = allF d := by
  funext j
  simp only [setFalse, single, allF]
  split_ifs with h
  · rfl
  · simp [h]

theorem bw_single {d : Nat} (i : Fin d) : bitWeight (single i) = 1 := by
  have := bw_setFalse (single i) i (by simp [single])
  rw [sf_single, bw_allF] at this
  omega

theorem cnt_single {d : Nat} (i : Fin d) : countTrueBelow (single i) i.val = 0 := by
  have := cnt_setFalse (single i) i i.val
  rw [sf_single, if_neg (fun h => by omega)] at this
  have h2 := cnt_empty (d := d) i.val
  unfold allF at this
  omega

theorem cycle0_deriv (ω : DRCycle S M 0) (i : Fin d) :
    S.deriv i • ω.val.coeff (allF d) = 0 := by
  have h : (dDRFun S M 0 ω.val).coeff (single i) = (drZero S M 1).coeff (single i) :=
    congrArg (fun f : DRForm S M 1 => f.coeff (single i)) ω.property
  rw [d_coeff] at h
  rw [if_pos (bw_single i), Finset.sum_eq_single i] at h
  · rw [if_pos (by simp [single]), cnt_single, sf_single, pow_zero, one_smul] at h
    exact h
  · intro j _ hj
    rw [if_neg (by simp [single, hj])]
  · intro h'; exact absurd (Finset.mem_univ i) h'

def zeroForm (m : M.M) : DRForm S M 0 where
  coeff v := if bitWeight v = 0 then m else 0
  support v hv := by simp only [hv, ↓reduceIte]; rfl

def zeroCyc (m : M.M) (hm : ∀ i, S.deriv i • m = 0) : DRCycle S M 0 :=
  ⟨zeroForm S M m, by
    apply drform_ext
    intro v
    erw [d_coeff]
    show _ = (0 : M.M)
    split_ifs
    · apply Finset.sum_eq_zero
      intro i _
      split_ifs
      · simp only [zeroForm]
        split_ifs
        · rw [hm, smul_zero]
        · rw [smul_zero, smul_zero]
      · rfl
    · rfl⟩

def phiOf (ω : DRCycle S M 0) : LeftModHom S.DX (trB S).toLeftMod M where
  toFun := Quotient.lift (fun x : S.DX.R => x • ω.val.coeff (allF d)) (fun x y h => by
    obtain ⟨c, hc⟩ := (ideal_iff S _).mp (tr_to S h)
    have : (x - y) • ω.val.coeff (allF d) = 0 := by
      rw [hc, Finset.sum_smul]
      apply Finset.sum_eq_zero
      intro i _
      rw [mul_smul, cycle0_deriv, smul_zero]
    rwa [sub_smul, sub_eq_zero] at this)
  map_add x y := by
    induction x using Quotient.inductionOn; induction y using Quotient.inductionOn
    exact add_smul _ _ _
  map_smul r x := by
    induction x using Quotient.inductionOn
    exact mul_smul _ _ _

theorem phi_deriv (φ : LeftModHom S.DX (trB S).toLeftMod M) (i : Fin d) :
    S.deriv i • φ.toFun (qB S 1) = 0 := by
  have h1 := φ.map_smul (S.deriv i) (qB S 1)
  have h2 : (trB S).toLeftMod.smul (S.deriv i) (qB S 1) = (trB S).zero := by
    apply Quotient.sound
    apply tr_of
    convert ideal_deriv S i using 1
    show S.deriv i * 1 - 0 = _
    simp
  rw [h2] at h1
  rw [← lm_smul, ← h1]
  exact lmh_zero φ

theorem phi_qB (φ : LeftModHom S.DX (trB S).toLeftMod M) (x : S.DX.R) :
    x • φ.toFun (qB S 1) = φ.toFun (qB S x) := by
  have h := φ.map_smul x (qB S 1)
  rw [lm_smul] at h
  rw [← h]
  exact congrArg φ.toFun (congrArg (Quotient.mk _) (mul_one x))

def H0iso : LeftModIso S.DY (rightAdjoint S.DX S.DY (trB S) M) (Hmod S M 0) where
  toHom :=
    { toFun := fun φ => Quot.mk _ (zeroCyc S M (φ.toFun (qB S 1)) (phi_deriv S M φ))
      map_add := fun φ1 φ2 => by
        refine congrArg (Quot.mk _) (Subtype.ext (drform_ext S M _ _ (fun v => ?_)))
        show (if bitWeight v = 0 then M.add _ _ else 0) = M.add (if _ then _ else 0) (if _ then _ else 0)
        split_ifs <;> simp
      map_smul := fun p φ => by
        refine congrArg (Quot.mk _) (Subtype.ext (drform_ext S M _ _ (fun v => ?_)))
        show (if bitWeight v = 0 then φ.toFun ((trB S).rsmul (qB S 1) p) else 0) =
          M.smul _ (if _ then _ else 0)
        have e : (trB S).rsmul (qB S 1) p = qB S (S.incl.toFun p) :=
          congrArg (Quotient.mk _) (one_mul _)
        rw [e]
        erw [← phi_qB S M φ]
        split_ifs <;> simp }
  invHom :=
    { toFun := Quot.lift (fun ω => phiOf S M ω) (fun a b h => by
        have : a = b := Subtype.ext h
        subst this; rfl)
      map_add := fun x y => by
        induction x using Quot.ind; induction y using Quot.ind
        apply lmh_ext
        intro b
        induction b using Quotient.inductionOn
        exact smul_add _ _ _
      map_smul := fun p x => by
        induction x using Quot.ind
        apply lmh_ext
        intro b
        induction b using Quotient.inductionOn
        exact (mul_smul _ _ _).symm }
  left_inv φ := by
    apply lmh_ext
    intro b
    induction b using Quotient.inductionOn with
    | h x =>
      show x • (if bitWeight (allF d) = 0 then φ.toFun (qB S 1) else 0) = φ.toFun (qB S x)
      rw [if_pos (bw_allF d)]
      exact phi_qB S M φ x
  right_inv ω := by
    induction ω using Quot.ind with
    | mk ω =>
      refine congrArg (Quot.mk _) (Subtype.ext (drform_ext S M _ _ (fun v => ?_)))
      show (if bitWeight v = 0 then (1 : S.DX.R) • ω.val.coeff (allF d) else 0) = ω.val.coeff v
      split_ifs with hv
      · rw [one_smul, bw_empty v hv]; rfl
      · exact (ω.val.support v hv).symm

/-! top forms -/

def topForm (m : M.M) : DRForm S M d where
  coeff v := if bitWeight v = d then m else 0
  support v hv := by simp only [hv, ↓reduceIte]; rfl

def topCyc (m : M.M) : DRCycle S M d :=
  ⟨topForm S M m, by
    apply drform_ext
    intro v
    erw [d_coeff]
    rw [if_neg (by have := bw_le v; omega)]
    rfl⟩

theorem sf_allT_inj {d : Nat} (i i' : Fin d) (h : setFalse (allT d) i = setFalse (allT d) i') :
    i = i' := by
  by_contra hne
  have := congrFun h i
  simp [setFalse, allT, hne] at this

def etaForm {j : Nat} (S : RelDiffSys (j + 1)) (M : LeftMod S.DX) (c : Fin (j + 1) → M.M) :
    DRForm S M j where
  coeff w := if bitWeight w = j then
    ∑ i, (if w = setFalse (allT (j + 1)) i then ((-1 : Int) ^ i.val) • c i else 0) else 0
  support v hv := by simp only [hv, ↓reduceIte]; rfl

theorem neg_one_sq (n : Nat) : ((-1 : Int) ^ n) * ((-1 : Int) ^ n) = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; simp

theorem top_rel_succ {j : Nat} (S : RelDiffSys (j + 1)) (M : LeftMod S.DX) (m1 m2 : M.M)
    (c : Fin (j + 1) → M.M) (hc : m1 - m2 = ∑ i, S.deriv i • c i) :
    DRBoundaryRel S M (j + 1) (topCyc S M m1) (topCyc S M m2) := by
  refine ⟨etaForm S M c, ?_⟩
  apply drform_ext
  intro v
  erw [d_coeff]
  show M.add (if bitWeight v = j + 1 then m1 else 0) (M.neg (if bitWeight v = j + 1 then m2 else 0)) = _
  by_cases hv : bitWeight v = j + 1
  · rw [if_pos hv, if_pos hv, if_pos hv]
    have hv' := bw_full v hv
    subst hv'
    simp only [lm_add, lm_neg, ← sub_eq_add_neg, hc]
    apply Finset.sum_congr rfl
    intro i _
    rw [if_pos trivial, cnt_full i.val (by omega)]
    simp only [etaForm]
    have hw : bitWeight (setFalse (fun _ => true) i) = j := by
      have := bw_setFalse (fun _ : Fin (j + 1) => true) i rfl
      have h2 := bw_allT (j + 1)
      unfold allT at h2
      omega
    rw [if_pos hw, Finset.sum_eq_single i]
    · split_ifs with hh
      · rw [smul_zsmul', smul_smul, neg_one_sq, one_smul]
      · exact absurd rfl hh
    · intro b _ hb
      exact if_neg (fun h => hb (sf_allT_inj _ _ h).symm)
    · intro h'; exact absurd (Finset.mem_univ i) h'
  · rw [if_neg hv, if_neg hv, if_neg hv]
    simp

theorem top_wd (m1 m2 : M.M) (h : (coSetoid S M) m1 m2) :
    (Quot.mk _ (topCyc S M m1) : (Hmod S M d).M) = Quot.mk _ (topCyc S M m2) := by
  obtain ⟨c, hc⟩ := (dim_iff S M _).mp (co_to S M h)
  apply Quot.sound
  cases d with
  | zero =>
    have : m1 = m2 := by
      rw [Finset.univ_eq_empty, Finset.sum_empty, sub_eq_zero] at hc; exact hc
    subst this; rfl
  | succ j => exact top_rel_succ S M m1 m2 c hc

theorem inv_wd (a b : DRCycle S M d) (h : DRBoundaryRel S M d a b) :
    qF S M (a.val.coeff (allT d)) = qF S M (b.val.coeff (allT d)) := by
  cases d with
  | zero =>
    have : a = b := Subtype.ext h
    subst this; rfl
  | succ j =>
    obtain ⟨η, hη⟩ := h
    apply Quotient.sound
    apply co_of
    rw [dim_iff]
    refine ⟨fun i => ((-1 : Int) ^ i.val) • η.coeff (setFalse (allT (j + 1)) i), ?_⟩
    have h : ((drMod S M (j + 1)).add a.val ((drMod S M (j + 1)).neg b.val)).coeff (allT (j + 1))
        = (dDRFun S M j η).coeff (allT (j + 1)) :=
      congrArg (fun f : DRForm S M (j + 1) => f.coeff (allT (j + 1))) hη
    rw [d_coeff] at h
    rw [if_pos (bw_allT _)] at h
    show a.val.coeff _ - b.val.coeff _ = _
    rw [sub_eq_add_neg]
    refine h.trans ?_
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with hh
    · rw [show countTrueBelow (allT (j + 1)) i.val = i.val from cnt_full i.val (by omega),
        smul_zsmul']
    · exact absurd rfl hh

def Fiso : LeftModIso S.DY (Fsh S M) (Hmod S M d) where
  toHom :=
    { toFun := Quotient.lift (fun m => (Quot.mk _ (topCyc S M m) : (Hmod S M d).M))
        (fun a b h => top_wd S M a b h)
      map_add := fun x y => by
        induction x using Quotient.inductionOn; induction y using Quotient.inductionOn
        refine congrArg (Quot.mk _) (Subtype.ext (drform_ext S M _ _ (fun v => ?_)))
        show (if bitWeight v = d then _ else 0) = M.add (if _ then _ else 0) (if _ then _ else 0)
        split_ifs <;> simp
      map_smul := fun p x => by
        induction x using Quotient.inductionOn
        refine congrArg (Quot.mk _) (Subtype.ext (drform_ext S M _ _ (fun v => ?_)))
        show (if bitWeight v = d then _ else 0) = M.smul _ (if _ then _ else 0)
        split_ifs <;> simp }
  invHom :=
    { toFun := Quot.lift (fun ω => qF S M (ω.val.coeff (allT d))) (fun a b h => inv_wd S M a b h)
      map_add := fun x y => by
        induction x using Quot.ind; induction y using Quot.ind
        rfl
      map_smul := fun p x => by
        induction x using Quot.ind
        rfl }
  left_inv x := by
    induction x using Quotient.inductionOn with
    | h m =>
      show qF S M (if bitWeight (allT d) = d then m else 0) = qF S M m
      rw [if_pos (bw_allT d)]
  right_inv ω := by
    induction ω using Quot.ind with
    | mk ω =>
      refine congrArg (Quot.mk _) (Subtype.ext (drform_ext S M _ _ (fun v => ?_)))
      show (if bitWeight v = d then ω.val.coeff (allT d) else 0) = ω.val.coeff v
      split_ifs with hv
      · rw [bw_full v hv]; rfl
      · exact (ω.val.support v hv).symm

theorem gm_eq (k : Nat) (hk : k ≤ d) :
    gmCohomCarrier S M ((k : Int) - (d : Int)) = drCohomCarrier S M k := by
  have e : gmDegree d ((k : Int) - (d : Int)) = some k := by
    unfold gmDegree
    rw [if_pos (by omega)]
    congr 1
    omega
  unfold gmCohomCarrier
  rw [e]

end P3b

theorem part3 : ∀ (d : Nat) (S : RelDiffSys d) (M : LeftMod S.DX),
      ∃ (B : Bimod S.DX S.DY)
        (qB : S.DX.R → B.B)
        (H0 Hd Fsharp : LeftMod S.DY),
        (∀ r1 r2, qB r1 = qB r2 ↔ TransferRel S r1 r2) ∧
        (∀ r x, B.lsmul r (qB x) = qB (S.DX.mul r x)) ∧
        (∀ x p, B.rsmul (qB x) p = qB (S.DX.mul x (S.incl.toFun p))) ∧
        IsGaussManinCohom S M 0 H0 ∧
        IsGaussManinCohom S M d Hd ∧
        (∃ qF : M.M → Fsharp.M,
          (∀ m1 m2, qF m1 = qF m2 ↔ CoinvarRel S M m1 m2) ∧
          (∀ m1 m2, Fsharp.add (qF m1) (qF m2) = qF (M.add m1 m2)) ∧
          (∀ p m, Fsharp.smul p (qF m) = qF (M.smul (S.incl.toFun p) m))) ∧
        Nonempty (LeftModIso S.DY (rightAdjoint S.DX S.DY B M) H0) ∧
        Nonempty (LeftModIso S.DY Fsharp Hd) ∧
        (∀ k : Nat, k ≤ d →
          ∃ (toGM : drCohomCarrier S M k → gmCohomCarrier S M ((k : Int) - (d : Int)))
            (ofGM : gmCohomCarrier S M ((k : Int) - (d : Int)) → drCohomCarrier S M k),
            (∀ x, ofGM (toGM x) = x) ∧ (∀ y, toGM (ofGM y) = y)) := by
  intro d S M
  refine ⟨trB S, qB S, Hmod S M 0, Hmod S M d, Fsh S M, qB_iff S, fun _ _ => rfl,
    fun _ _ => rfl, Hmod_gm S M 0, Hmod_gm S M d,
    ⟨qF S M, fun _ _ => Quotient.eq, fun _ _ => rfl, fun _ _ => rfl⟩,
    ⟨H0iso S M⟩, ⟨Fiso S M⟩, ?_⟩
  intro k hk
  have e := gm_eq S M k hk
  exact ⟨fun x => cast e.symm x, fun y => cast e y, fun x => by simp, fun y => by simp⟩

/-! Part 4 -/

def S1 : RelDiffSys 1 where
  DY := intRing
  DX := intRing
  incl := ⟨fun x => x, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  deriv := fun _ => (2 : Int)
  deriv_comm := fun _ _ => rfl
  deriv_incl_comm := fun _ p => Int.mul_comm 2 p

def M1 : LeftMod S1.DX where
  M := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  smul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  smul_add := Int.mul_add
  add_smul := Int.add_mul
  mul_smul := Int.mul_assoc
  one_smul := Int.one_mul

def qF1 : Int → Int := fun m : Int => m % 2

theorem co1_iff (m1 m2 : Int) : qF1 m1 = qF1 m2 ↔ CoinvarRel S1 M1 m1 m2 := by
  unfold CoinvarRel
  rw [dim_iff]
  simp only [Fin.sum_univ_one]
  change m1 % 2 = m2 % 2 ↔ ∃ c : Fin 1 → Int, m1 + -m2 = 2 * c 0
  constructor
  · intro h
    refine ⟨fun _ => (m1 - m2) / 2, ?_⟩
    show m1 + -m2 = 2 * ((m1 - m2) / 2)
    omega
  · rintro ⟨c, hc⟩
    omega

theorem part4 : (∀ f : Nat → Int, ∀ n : Nat,
        (zEndComp weylD weylT).toFun f n - (zEndComp weylT weylD).toFun f n = f n) ∧
     (∀ f : Nat → Int,
        (∀ n, weylD.toFun f n = 0) ↔ (∀ n, f (n + 1) = 0)) ∧
     (∃ (S1 : RelDiffSys 1) (M1 : LeftMod S1.DX) (qF : M1.M → Int),
        S1.DY = intRing ∧
        (∀ m : M1.M, M1.smul (S1.deriv ⟨0, Nat.zero_lt_one⟩) m = M1.zero → m = M1.zero) ∧
        (∀ m1 m2 : M1.M, qF m1 = qF m2 ↔ CoinvarRel S1 M1 m1 m2) ∧
        (∃ a b : M1.M, qF a ≠ qF b) ∧
        (∃ alpha : LeftModHom S1.DX M1 M1,
          (∀ x y, alpha.toFun x = alpha.toFun y → x = y) ∧
          (∃ x y : M1.M, ¬ CoinvarRel S1 M1 x y ∧
            CoinvarRel S1 M1 (alpha.toFun x) (alpha.toFun y)))) := by
  refine ⟨?_, ?_, ⟨S1, M1, qF1, rfl, ?_, co1_iff, ⟨(0 : Int), (1 : Int), by decide⟩, ?_⟩⟩
  · intro f n
    cases n with
    | zero => simp [zEndComp, weylD, weylT]
    | succ k =>
      simp only [zEndComp, weylD, weylT]
      push_cast; ring
  · intro f
    constructor
    · intro h n
      have := h n
      simp only [weylD] at this
      rcases Int.mul_eq_zero.mp this with h1 | h1
      · push_cast at h1; omega
      · exact h1
    · intro h n
      simp [weylD, h n]
  · show ∀ m : Int, 2 * m = 0 → m = 0
    intro m hm
    omega
  · refine ⟨⟨fun x : Int => 2 * x, fun (x y : Int) => by
        show (2 : Int) * (x + y) = 2 * x + 2 * y; ring,
      fun (r x : Int) => by show (2 : Int) * (r * x) = r * (2 * x); ring⟩, ?_, ?_⟩
    · show ∀ x y : Int, 2 * x = 2 * y → x = y
      intro x y h
      omega
    · refine ⟨(0 : Int), (1 : Int), ?_, ?_⟩
      · exact fun h => absurd ((co1_iff 0 1).mpr h) (by decide)
      · exact (co1_iff (2 * 0) (2 * 1)).mp (by decide)

end OMA.X246B

theorem OMA.solution : type_of% @OMA.S_mo_373694.main :=
  ⟨OMA.X246B.part1a, OMA.X246B.part1b, OMA.X246B.part2, OMA.X246B.part3, OMA.X246B.part4⟩


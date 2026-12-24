import OMAReductions.R_opg_the_additive_basis_conjecture_R1

/-!
Proof of OMA.R_opg_the_additive_basis_conjecture_R1.H1:
The p = 3 case of the Jaeger-Linial-Payan-Tarsi Additive Basis Conjecture with c = 3 (4 bases).

Method: Formalization of Yang Yu's squarefree-algebra induction theorem (arXiv:2510.01300)
showing that over an infinite field of characteristic 3, any n-dimensional linear form space U
with minimum support function ms_i(U) >= 4i - 2 satisfies U^(2n) != 0, combined with a direct
finite-difference / Mobius-sum bridge to subset sums over ZMod 3.
-/

namespace OMA.AdditiveBasisZ3

noncomputable section

open scoped Classical BigOperators

/-! ## Section 1: The Squarefree Algebra SF K -/

private structure SF (K : Type*) [CommRing K] where
  val : Finset ℕ →₀ K

private theorem SF.ext {K : Type*} [CommRing K] {f g : SF K}
    (h : ∀ S : Finset ℕ, f.val S = g.val S) : f = g := by
  cases f
  cases g
  congr 1
  exact Finsupp.ext h

private def SF.monom {K : Type*} [CommRing K] (S : Finset ℕ) (c : K) : SF K :=
  ⟨Finsupp.single S c⟩

private def SF.var {K : Type*} [CommRing K] (x : ℕ) : SF K :=
  SF.monom {x} 1

private instance {K : Type*} [CommRing K] : Zero (SF K) := ⟨⟨0⟩⟩
private instance {K : Type*} [CommRing K] : Add (SF K) := ⟨fun f g => ⟨f.val + g.val⟩⟩
private instance {K : Type*} [CommRing K] : Neg (SF K) := ⟨fun f => ⟨-f.val⟩⟩
private instance {K : Type*} [CommRing K] : Sub (SF K) := ⟨fun f g => ⟨f.val - g.val⟩⟩
private instance {K : Type*} [CommRing K] : SMul K (SF K) := ⟨fun c f => ⟨c • f.val⟩⟩
private instance {K : Type*} [CommRing K] : One (SF K) := ⟨SF.monom ∅ 1⟩

private def SF.mulAux {K : Type*} [CommRing K] (f g : SF K) : SF K :=
  ⟨f.val.sum fun S a => g.val.sum fun T b =>
    if Disjoint S T then Finsupp.single (S ∪ T) (a * b) else 0⟩

private instance {K : Type*} [CommRing K] : Mul (SF K) := ⟨SF.mulAux⟩

private theorem SF.zero_val {K : Type*} [CommRing K] (S : Finset ℕ) :
    (0 : SF K).val S = 0 := rfl

private theorem SF.add_val {K : Type*} [CommRing K] (f g : SF K) (S : Finset ℕ) :
    (f + g).val S = f.val S + g.val S := rfl

private theorem SF.neg_val {K : Type*} [CommRing K] (f : SF K) (S : Finset ℕ) :
    (-f).val S = -f.val S := rfl

private theorem SF.sub_val {K : Type*} [CommRing K] (f g : SF K) (S : Finset ℕ) :
    (f - g).val S = f.val S - g.val S := rfl

private theorem SF.smul_val {K : Type*} [CommRing K] (c : K) (f : SF K) (S : Finset ℕ) :
    (c • f).val S = c * f.val S := rfl

private theorem SF.monom_val {K : Type*} [CommRing K] (S : Finset ℕ) (c : K) (T : Finset ℕ) :
    (SF.monom S c).val T = if S = T then c else 0 := by
  simp [SF.monom, Finsupp.single_apply]

private theorem SF.monom_zero {K : Type*} [CommRing K] (S : Finset ℕ) :
    SF.monom S (0 : K) = 0 := by
  apply SF.ext; intro T; simp [SF.monom_val, SF.zero_val]

private theorem SF.monom_add {K : Type*} [CommRing K] (S : Finset ℕ) (a b : K) :
    SF.monom S (a + b) = SF.monom S a + SF.monom S b := by
  apply SF.ext; intro T; simp [SF.monom_val, SF.add_val]; split_ifs <;> simp

private theorem SF.smul_monom {K : Type*} [CommRing K] (c : K) (S : Finset ℕ) (a : K) :
    c • SF.monom S a = SF.monom S (c * a) := by
  apply SF.ext; intro T; simp [SF.monom_val, SF.smul_val]

private instance {K : Type*} [CommRing K] : AddCommGroup (SF K) where
  add_assoc a b c := SF.ext fun S => add_assoc (a.val S) (b.val S) (c.val S)
  zero_add a := SF.ext fun S => zero_add (a.val S)
  add_zero a := SF.ext fun S => add_zero (a.val S)
  nsmul := fun n f => ⟨n • f.val⟩
  nsmul_zero f := SF.ext fun S => by
    change ((0 : ℕ) • f.val) S = 0
    simp
  nsmul_succ n f := SF.ext fun S => by
    change ((n + 1) • f.val) S = (n • f.val) S + f.val S
    rw [add_nsmul, one_nsmul, Finsupp.add_apply]
  zsmul := fun z f => ⟨z • f.val⟩
  zsmul_zero' f := SF.ext fun S => by
    change ((0 : ℤ) • f.val) S = 0
    simp
  zsmul_succ' n f := SF.ext fun S => by
    change (((n.succ : ℤ) • f.val) S) = ((n : ℤ) • f.val) S + f.val S
    rw [Nat.cast_succ, add_zsmul, one_zsmul, Finsupp.add_apply]
  zsmul_neg' n f := SF.ext fun S => by
    change ((Int.negSucc n • f.val) S) = -((((n + 1 : ℕ) : ℤ) • f.val) S)
    rw [Int.negSucc_eq, neg_zsmul, Finsupp.neg_apply, Nat.cast_add, Nat.cast_one]
  neg_add_cancel a := SF.ext fun S => neg_add_cancel (a.val S)
  add_comm a b := SF.ext fun S => add_comm (a.val S) (b.val S)
  sub_eq_add_neg a b := SF.ext fun S => sub_eq_add_neg (a.val S) (b.val S)

private instance {K : Type*} [CommRing K] : Module K (SF K) where
  one_smul f := SF.ext fun S => one_mul (f.val S)
  mul_smul a b f := SF.ext fun S => mul_assoc a b (f.val S)
  smul_zero a := SF.ext fun S => mul_zero a
  smul_add a f g := SF.ext fun S => mul_add a (f.val S) (g.val S)
  add_smul a b f := SF.ext fun S => add_mul a b (f.val S)
  zero_smul f := SF.ext fun S => zero_mul (f.val S)

private theorem SF.induction_linear {K : Type*} [CommRing K] {P : SF K → Prop}
    (f : SF K) (h0 : P 0) (hs : ∀ S c, P (SF.monom S c))
    (hadd : ∀ f g, P f → P g → P (f + g)) : P f := by
  rcases f with ⟨v⟩
  induction v using Finsupp.induction_linear with
  | zero => exact h0
  | single S c => exact hs S c
  | add v₁ v₂ h₁ h₂ => exact hadd ⟨v₁⟩ ⟨v₂⟩ h₁ h₂

private theorem SF.zero_mul {K : Type*} [CommRing K] (f : SF K) : (0 : SF K) * f = 0 := by
  change SF.mulAux 0 f = 0
  simp [SF.mulAux]
  rfl

private theorem SF.mul_zero {K : Type*} [CommRing K] (f : SF K) : f * (0 : SF K) = 0 := by
  change SF.mulAux f 0 = 0
  apply SF.ext; intro U
  change (f.val.sum fun S a => (0 : Finset ℕ →₀ K).sum fun T b =>
    if Disjoint S T then Finsupp.single (S ∪ T) (a * b) else 0) U = 0
  simp

private theorem SF.add_mul {K : Type*} [CommRing K] (f₁ f₂ g : SF K) :
    (f₁ + f₂) * g = f₁ * g + f₂ * g := by
  change SF.mulAux (f₁ + f₂) g = SF.mulAux f₁ g + SF.mulAux f₂ g
  have h0 : ∀ S : Finset ℕ, (g.val.sum fun T b =>
      if Disjoint S T then Finsupp.single (S ∪ T) ((0 : K) * b) else 0) = 0 := by
    intro S; simp
  have hadd : ∀ (S : Finset ℕ) (a₁ a₂ : K),
      (g.val.sum fun T b => if Disjoint S T then Finsupp.single (S ∪ T) ((a₁ + a₂) * b) else 0) =
      (g.val.sum fun T b => if Disjoint S T then Finsupp.single (S ∪ T) (a₁ * b) else 0) +
      (g.val.sum fun T b => if Disjoint S T then Finsupp.single (S ∪ T) (a₂ * b) else 0) := by
    intro S a₁ a₂
    rw [← Finsupp.sum_add]
    congr 1; funext T b
    split_ifs
    · rw [_root_.add_mul, Finsupp.single_add]
    · simp
  change (⟨(f₁.val + f₂.val).sum fun S a => g.val.sum fun T b =>
    if Disjoint S T then Finsupp.single (S ∪ T) (a * b) else 0⟩ : SF K) =
    ⟨(f₁.val.sum fun S a => g.val.sum fun T b =>
        if Disjoint S T then Finsupp.single (S ∪ T) (a * b) else 0) +
      (f₂.val.sum fun S a => g.val.sum fun T b =>
        if Disjoint S T then Finsupp.single (S ∪ T) (a * b) else 0)⟩
  congr 1
  exact Finsupp.sum_add_index' h0 hadd

private theorem SF.mul_add {K : Type*} [CommRing K] (f g₁ g₂ : SF K) :
    f * (g₁ + g₂) = f * g₁ + f * g₂ := by
  change SF.mulAux f (g₁ + g₂) = SF.mulAux f g₁ + SF.mulAux f g₂
  have hstep : ∀ (S : Finset ℕ) (a : K),
      ((g₁.val + g₂.val).sum fun T b =>
        if Disjoint S T then Finsupp.single (S ∪ T) (a * b) else 0) =
      (g₁.val.sum fun T b => if Disjoint S T then Finsupp.single (S ∪ T) (a * b) else 0) +
      (g₂.val.sum fun T b => if Disjoint S T then Finsupp.single (S ∪ T) (a * b) else 0) := by
    intro S a
    refine Finsupp.sum_add_index' (by intro T; simp) (by
      intro T b₁ b₂
      split_ifs
      · rw [_root_.mul_add, Finsupp.single_add]
      · simp)
  change (⟨f.val.sum fun S a => (g₁.val + g₂.val).sum fun T b =>
    if Disjoint S T then Finsupp.single (S ∪ T) (a * b) else 0⟩ : SF K) =
    ⟨(f.val.sum fun S a => g₁.val.sum fun T b =>
        if Disjoint S T then Finsupp.single (S ∪ T) (a * b) else 0) +
      (f.val.sum fun S a => g₂.val.sum fun T b =>
        if Disjoint S T then Finsupp.single (S ∪ T) (a * b) else 0)⟩
  congr 1
  simp_rw [hstep]
  exact Finsupp.sum_add

private theorem SF.monom_mul_monom {K : Type*} [CommRing K] (S T : Finset ℕ) (a b : K) :
    SF.monom S a * SF.monom T b =
      if Disjoint S T then SF.monom (S ∪ T) (a * b) else 0 := by
  change SF.mulAux (SF.monom S a) (SF.monom T b) = _
  apply SF.ext; intro U
  simp only [SF.mulAux, SF.monom]
  rw [Finsupp.sum_single_index (by simp)]
  rw [Finsupp.sum_single_index (by simp)]
  split_ifs <;> rfl

private theorem SF.one_mul {K : Type*} [CommRing K] (f : SF K) : (1 : SF K) * f = f := by
  refine SF.induction_linear (P := fun f => (1 : SF K) * f = f) f (SF.mul_zero 1) ?_ ?_
  · intro S c
    change SF.monom ∅ 1 * SF.monom S c = SF.monom S c
    rw [SF.monom_mul_monom]
    simp
  · intro f₁ f₂ h₁ h₂
    rw [SF.mul_add, h₁, h₂]

private theorem SF.mul_comm {K : Type*} [CommRing K] (f g : SF K) : f * g = g * f := by
  refine SF.induction_linear (P := fun f => f * g = g * f) f ?_ ?_ ?_
  · rw [SF.zero_mul, SF.mul_zero]
  · intro S a
    refine SF.induction_linear (P := fun g => SF.monom S a * g = g * SF.monom S a) g ?_ ?_ ?_
    · rw [SF.mul_zero, SF.zero_mul]
    · intro T b
      rw [SF.monom_mul_monom, SF.monom_mul_monom]
      have hd : Disjoint S T ↔ Disjoint T S := disjoint_comm
      by_cases h : Disjoint S T
      · rw [if_pos h, if_pos (hd.mp h), Finset.union_comm, _root_.mul_comm]
      · rw [if_neg h, if_neg (fun h' => h (hd.mpr h'))]
    · intro g₁ g₂ h₁ h₂
      rw [SF.mul_add, SF.add_mul, h₁, h₂]
  · intro f₁ f₂ h₁ h₂
    rw [SF.add_mul, SF.mul_add, h₁, h₂]

private theorem SF.mul_one {K : Type*} [CommRing K] (f : SF K) : f * (1 : SF K) = f := by
  rw [SF.mul_comm, SF.one_mul]

private theorem SF.mul_assoc {K : Type*} [CommRing K] (f g h : SF K) :
    (f * g) * h = f * (g * h) := by
  refine SF.induction_linear (P := fun f => (f * g) * h = f * (g * h)) f ?_ ?_ ?_
  · simp [SF.zero_mul]
  · intro S a
    refine SF.induction_linear (P := fun g => (SF.monom S a * g) * h = SF.monom S a * (g * h)) g ?_ ?_ ?_
    · simp [SF.zero_mul, SF.mul_zero]
    · intro T b
      refine SF.induction_linear
        (P := fun h => (SF.monom S a * SF.monom T b) * h = SF.monom S a * (SF.monom T b * h)) h ?_ ?_ ?_
      · simp [SF.mul_zero]
      · intro W c
        rw [SF.monom_mul_monom, SF.monom_mul_monom]
        by_cases hST : Disjoint S T <;> by_cases hTW : Disjoint T W <;> by_cases hSW : Disjoint S W
        · have h1 : Disjoint (S ∪ T) W := Finset.disjoint_union_left.mpr ⟨hSW, hTW⟩
          have h2 : Disjoint S (T ∪ W) := Finset.disjoint_union_right.mpr ⟨hST, hSW⟩
          simp [hST, hTW, h1, h2, SF.monom_mul_monom, Finset.union_assoc, _root_.mul_assoc]
        · have h1 : ¬ Disjoint (S ∪ T) W := fun hx => hSW (Finset.disjoint_union_left.mp hx).1
          have h2 : ¬ Disjoint S (T ∪ W) := fun hx => hSW (Finset.disjoint_union_right.mp hx).2
          simp [hST, hTW, h1, h2, SF.monom_mul_monom]
        · have h1 : ¬ Disjoint (S ∪ T) W := fun hx => hTW (Finset.disjoint_union_left.mp hx).2
          simp [hST, hTW, h1, SF.monom_mul_monom, SF.mul_zero]
        · have h1 : ¬ Disjoint (S ∪ T) W := fun hx => hTW (Finset.disjoint_union_left.mp hx).2
          simp [hST, hTW, h1, SF.monom_mul_monom, SF.mul_zero]
        · have h2 : ¬ Disjoint S (T ∪ W) := fun hx => hST (Finset.disjoint_union_right.mp hx).1
          simp [hST, hTW, h2, SF.monom_mul_monom, SF.zero_mul]
        · have h2 : ¬ Disjoint S (T ∪ W) := fun hx => hST (Finset.disjoint_union_right.mp hx).1
          simp [hST, hTW, h2, SF.monom_mul_monom, SF.zero_mul]
        · simp [hST, hTW, SF.zero_mul, SF.mul_zero]
        · simp [hST, hTW, SF.zero_mul, SF.mul_zero]
      · intro h₁ h₂ ih₁ ih₂
        rw [SF.mul_add, SF.mul_add, SF.mul_add, ih₁, ih₂]
    · intro g₁ g₂ ih₁ ih₂
      rw [SF.mul_add, SF.add_mul, SF.add_mul, SF.mul_add, ih₁, ih₂]
  · intro f₁ f₂ ih₁ ih₂
    rw [SF.add_mul, SF.add_mul, SF.add_mul, ih₁, ih₂]

private instance {K : Type*} [CommRing K] : CommRing (SF K) where
  left_distrib := SF.mul_add
  right_distrib := SF.add_mul
  zero_mul := SF.zero_mul
  mul_zero := SF.mul_zero
  mul_assoc := SF.mul_assoc
  one_mul := SF.one_mul
  mul_one := SF.mul_one
  mul_comm := SF.mul_comm
  natCast := fun n => SF.monom ∅ (n : K)
  natCast_zero := by simp [SF.monom_zero]
  natCast_succ n := by
    change SF.monom ∅ ((n + 1 : ℕ) : K) = SF.monom ∅ (n : K) + SF.monom ∅ 1
    rw [Nat.cast_add, Nat.cast_one, SF.monom_add]
  intCast := fun z => SF.monom ∅ (z : K)
  intCast_ofNat n := by
    change SF.monom ∅ ((n : ℤ) : K) = SF.monom ∅ (n : K)
    simp
  intCast_negSucc n := by
    change SF.monom ∅ (Int.negSucc n : K) = -SF.monom ∅ ((n + 1 : ℕ) : K)
    apply SF.ext; intro S
    simp only [SF.monom_val, SF.neg_val, Int.cast_negSucc]
    split_ifs <;> simp

private theorem SF.monom_empty_mul {K : Type*} [CommRing K] (c : K) (f : SF K) :
    SF.monom ∅ c * f = c • f := by
  refine SF.induction_linear (P := fun f => SF.monom ∅ c * f = c • f) f (by rw [mul_zero, smul_zero]) ?_ ?_
  · intro S a
    rw [SF.monom_mul_monom, SF.smul_monom]
    simp
  · intro f₁ f₂ h₁ h₂
    rw [mul_add, smul_add, h₁, h₂]

private def SF.C {K : Type*} [CommRing K] : K →+* SF K where
  toFun c := SF.monom ∅ c
  map_one' := rfl
  map_mul' a b := by rw [SF.monom_mul_monom]; simp
  map_zero' := SF.monom_zero ∅
  map_add' a b := SF.monom_add ∅ a b

private instance {K : Type*} [CommRing K] : Algebra K (SF K) where
  algebraMap := SF.C
  commutes' c f := mul_comm _ _
  smul_def' c f := (SF.monom_empty_mul c f).symm

private theorem SF.algebraMap_eq {K : Type*} [CommRing K] (c : K) :
    algebraMap K (SF K) c = SF.monom ∅ c := rfl

private theorem SF.var_mul_var {K : Type*} [CommRing K] (x : ℕ) :
    (SF.var x : SF K) * SF.var x = 0 := by
  change SF.monom {x} 1 * SF.monom {x} 1 = 0
  rw [SF.monom_mul_monom]
  have hnd : ¬ Disjoint ({x} : Finset ℕ) {x} := by simp
  rw [if_neg hnd]

private theorem SF.var_sq {K : Type*} [CommRing K] (x : ℕ) :
    (SF.var x : SF K) ^ 2 = 0 := by
  rw [sq, SF.var_mul_var]

private theorem SF.map_sum_val {K : Type*} [CommRing K] {ι : Type*} (s : Finset ι)
    (f : ι → SF K) (S : Finset ℕ) :
    (∑ i ∈ s, f i).val S = ∑ i ∈ s, (f i).val S := by
  induction s using Finset.induction_on with
  | empty => simp [SF.zero_val]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, SF.add_val, ih]

private theorem SF.eq_sum_support_monom {K : Type*} [CommRing K] (f : SF K) :
    f = ∑ S ∈ f.val.support, SF.monom S (f.val S) := by
  apply SF.ext; intro T
  rw [SF.map_sum_val]
  by_cases hT : T ∈ f.val.support
  · rw [Finset.sum_eq_single T]
    · simp [SF.monom_val]
    · intro S _ hST; simp [SF.monom_val, hST]
    · intro h; exact absurd hT h
  · have hfT : f.val T = 0 := Finsupp.notMem_support_iff.mp hT
    rw [hfT]
    symm
    refine Finset.sum_eq_zero fun S hS => ?_
    have hST : S ≠ T := fun h => hT (h ▸ hS)
    simp [SF.monom_val, hST]

private def SF.mapRingHom {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L) :
    SF K →+* SF L where
  toFun f := ⟨f.val.mapRange φ (map_zero φ)⟩
  map_one' := by
    apply SF.ext; intro S
    change φ ((SF.monom ∅ (1 : K)).val S) = (SF.monom ∅ (1 : L)).val S
    simp only [SF.monom_val]
    split_ifs <;> simp
  map_mul' f g := by
    refine SF.induction_linear
      (P := fun f => (⟨(f * g).val.mapRange φ (map_zero φ)⟩ : SF L) =
        ⟨f.val.mapRange φ (map_zero φ)⟩ * ⟨g.val.mapRange φ (map_zero φ)⟩) f ?_ ?_ ?_
    · apply SF.ext; intro S
      change φ (((0 : SF K) * g).val S) = _
      rw [zero_mul]
      have hz : (⟨(0 : SF K).val.mapRange φ (map_zero φ)⟩ : SF L) = 0 := by
        apply SF.ext; intro T; simp [SF.zero_val]
      rw [hz, zero_mul]; simp [SF.zero_val]
    · intro S a
      refine SF.induction_linear
        (P := fun g => (⟨(SF.monom S a * g).val.mapRange φ (map_zero φ)⟩ : SF L) =
          ⟨(SF.monom S a).val.mapRange φ (map_zero φ)⟩ * ⟨g.val.mapRange φ (map_zero φ)⟩) g ?_ ?_ ?_
      · apply SF.ext; intro T
        change φ ((SF.monom S a * (0 : SF K)).val T) = _
        rw [mul_zero]
        have hz : (⟨(0 : SF K).val.mapRange φ (map_zero φ)⟩ : SF L) = 0 := by
          apply SF.ext; intro U; simp [SF.zero_val]
        rw [hz, mul_zero]; simp [SF.zero_val]
      · intro T b
        have hmon : ∀ (U : Finset ℕ) (c : K),
            (⟨(SF.monom U c).val.mapRange φ (map_zero φ)⟩ : SF L) = SF.monom U (φ c) := by
          intro U c
          apply SF.ext; intro W
          change φ ((SF.monom U c).val W) = (SF.monom U (φ c)).val W
          simp only [SF.monom_val]; split_ifs <;> simp
        rw [hmon, hmon, SF.monom_mul_monom, SF.monom_mul_monom]
        split_ifs
        · rw [hmon, map_mul]
        · apply SF.ext; intro W; simp [SF.zero_val]
      · intro g₁ g₂ h₁ h₂
        have hadd : ∀ x y : SF K,
            (⟨(x + y).val.mapRange φ (map_zero φ)⟩ : SF L) =
            ⟨x.val.mapRange φ (map_zero φ)⟩ + ⟨y.val.mapRange φ (map_zero φ)⟩ := by
          intro x y; apply SF.ext; intro W
          change φ (x.val W + y.val W) = φ (x.val W) + φ (y.val W)
          exact map_add φ _ _
        rw [mul_add, hadd, h₁, h₂, hadd, mul_add]
    · intro f₁ f₂ h₁ h₂
      have hadd : ∀ x y : SF K,
          (⟨(x + y).val.mapRange φ (map_zero φ)⟩ : SF L) =
          ⟨x.val.mapRange φ (map_zero φ)⟩ + ⟨y.val.mapRange φ (map_zero φ)⟩ := by
        intro x y; apply SF.ext; intro W
        change φ (x.val W + y.val W) = φ (x.val W) + φ (y.val W)
        exact map_add φ _ _
      rw [add_mul, hadd, h₁, h₂, hadd, add_mul]
  map_zero' := by
    apply SF.ext; intro S; simp [SF.zero_val]
  map_add' f g := by
    apply SF.ext; intro S
    change φ (f.val S + g.val S) = φ (f.val S) + φ (g.val S)
    exact map_add φ _ _

private theorem SF.mapRingHom_val {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L)
    (f : SF K) (S : Finset ℕ) :
    (SF.mapRingHom φ f).val S = φ (f.val S) := rfl

private theorem SF.mapRingHom_monom {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L)
    (S : Finset ℕ) (c : K) :
    SF.mapRingHom φ (SF.monom S c) = SF.monom S (φ c) := by
  apply SF.ext; intro T
  rw [SF.mapRingHom_val, SF.monom_val, SF.monom_val]
  split_ifs <;> simp

/-! ## Section 2: Operators E, deriv, remOne, Homogeneity, Support, and Characteristic 3 -/

private def SF.varSupp {K : Type*} [CommRing K] (f : SF K) : Finset ℕ :=
  f.val.support.biUnion id

private theorem SF.mem_varSupp_iff {K : Type*} [CommRing K] {f : SF K} {x : ℕ} :
    x ∈ SF.varSupp f ↔ ∃ S : Finset ℕ, f.val S ≠ 0 ∧ x ∈ S := by
  simp [SF.varSupp, Finsupp.mem_support_iff]

private theorem SF.varSupp_zero {K : Type*} [CommRing K] :
    SF.varSupp (0 : SF K) = ∅ := by
  ext x; simp [SF.mem_varSupp_iff, SF.zero_val]

private theorem SF.varSupp_add_subset {K : Type*} [CommRing K] (f g : SF K) :
    SF.varSupp (f + g) ⊆ SF.varSupp f ∪ SF.varSupp g := by
  intro x hx
  rcases SF.mem_varSupp_iff.mp hx with ⟨S, hne, hxS⟩
  rw [SF.add_val] at hne
  rw [Finset.mem_union]
  by_cases hf : f.val S = 0
  · right; exact SF.mem_varSupp_iff.mpr ⟨S, by simpa [hf] using hne, hxS⟩
  · left; exact SF.mem_varSupp_iff.mpr ⟨S, hf, hxS⟩

private theorem SF.varSupp_neg {K : Type*} [CommRing K] (f : SF K) :
    SF.varSupp (-f) = SF.varSupp f := by
  ext x; simp [SF.mem_varSupp_iff, SF.neg_val]

private theorem SF.varSupp_smul_subset {K : Type*} [CommRing K] (c : K) (f : SF K) :
    SF.varSupp (c • f) ⊆ SF.varSupp f := by
  intro x hx
  rcases SF.mem_varSupp_iff.mp hx with ⟨S, hne, hxS⟩
  rw [SF.smul_val] at hne
  exact SF.mem_varSupp_iff.mpr ⟨S, right_ne_zero_of_mul hne, hxS⟩

private theorem SF.varSupp_smul_eq {K : Type*} [Field K] {c : K} (hc : c ≠ 0) (f : SF K) :
    SF.varSupp (c • f) = SF.varSupp f := by
  ext x
  simp [SF.mem_varSupp_iff, SF.smul_val, hc]

private theorem SF.varSupp_sum_subset {K : Type*} [CommRing K] {ι : Type*}
    (s : Finset ι) (f : ι → SF K) :
    SF.varSupp (∑ i ∈ s, f i) ⊆ s.biUnion (fun i => SF.varSupp (f i)) := by
  induction s using Finset.induction_on with
  | empty => simp [SF.varSupp_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.biUnion_insert]
      exact (SF.varSupp_add_subset _ _).trans (Finset.union_subset_union_right ih)

private def SF.E {K : Type*} [CommRing K] (x : ℕ) : SF K →ₗ[K] SF K where
  toFun f := ⟨f.val.filter (fun S => x ∉ S)⟩
  map_add' f g := SF.ext fun S => by
    simp only [SF.add_val, Finsupp.filter_apply]
    split_ifs <;> simp
  map_smul' c f := SF.ext fun S => by
    simp only [SF.smul_val, Finsupp.filter_apply, RingHom.id_apply]
    split_ifs <;> simp

private theorem SF.E_val {K : Type*} [CommRing K] (x : ℕ) (f : SF K) (S : Finset ℕ) :
    (SF.E x f).val S = if x ∈ S then 0 else f.val S := by
  change (f.val.filter (fun T => x ∉ T)) S = _
  rw [Finsupp.filter_apply]
  by_cases hx : x ∈ S
  · simp [hx]
  · simp [hx]

private theorem SF.E_monom {K : Type*} [CommRing K] (x : ℕ) (S : Finset ℕ) (c : K) :
    SF.E x (SF.monom S c) = if x ∈ S then 0 else SF.monom S c := by
  apply SF.ext; intro T
  rw [SF.E_val]
  by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T
  · simp [hxS, hxT, SF.zero_val]
  · simp only [hxS, hxT, ↓reduceIte, SF.zero_val, SF.monom_val]
    rw [if_neg (fun (h : S = T) => hxT (h ▸ hxS))]
  · simp only [hxS, hxT, ↓reduceIte, SF.monom_val]
    rw [if_neg (fun (h : S = T) => hxS (h ▸ hxT))]
  · simp [hxS, hxT]

private theorem SF.E_one {K : Type*} [CommRing K] (x : ℕ) :
    SF.E x (1 : SF K) = 1 := by
  change SF.E x (SF.monom ∅ 1) = SF.monom ∅ 1
  rw [SF.E_monom]; simp

private theorem SF.E_var_self {K : Type*} [CommRing K] (x : ℕ) :
    SF.E x (SF.var x : SF K) = 0 := by
  change SF.E x (SF.monom {x} 1) = 0
  rw [SF.E_monom]; simp

private theorem SF.E_mul {K : Type*} [CommRing K] (x : ℕ) (f g : SF K) :
    SF.E x (f * g) = SF.E x f * SF.E x g := by
  refine SF.induction_linear (P := fun f => SF.E x (f * g) = SF.E x f * SF.E x g) f
    (by rw [zero_mul, map_zero, zero_mul]) ?_ ?_
  · intro S a
    refine SF.induction_linear
      (P := fun g => SF.E x (SF.monom S a * g) = SF.E x (SF.monom S a) * SF.E x g) g
      (by rw [mul_zero, map_zero, mul_zero]) ?_ ?_
    · intro T b
      rw [SF.monom_mul_monom, SF.E_monom, SF.E_monom]
      by_cases hST : Disjoint S T
      · rw [if_pos hST, SF.E_monom]
        by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T
        · simp [hxS, hxT]
        · simp [hxS, hxT]
        · simp [hxS, hxT]
        · simp [hxS, hxT, SF.monom_mul_monom, hST]
      · rw [if_neg hST, map_zero]
        by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;>
          simp [hxS, hxT, SF.monom_mul_monom, hST]
    · intro g₁ g₂ h₁ h₂
      rw [mul_add, map_add, map_add, mul_add, h₁, h₂]
  · intro f₁ f₂ h₁ h₂
    rw [add_mul, map_add, map_add, add_mul, h₁, h₂]

private def SF.EAlgHom {K : Type*} [CommRing K] (x : ℕ) : SF K →+* SF K where
  toFun := SF.E x
  map_one' := SF.E_one x
  map_mul' := SF.E_mul x
  map_zero' := map_zero (SF.E x)
  map_add' := map_add (SF.E x)

private theorem SF.E_pow {K : Type*} [CommRing K] (x : ℕ) (f : SF K) (m : ℕ) :
    SF.E x (f ^ m) = (SF.E x f) ^ m :=
  map_pow (SF.EAlgHom x) f m

private theorem SF.E_prod {K : Type*} [CommRing K] {ι : Type*} (x : ℕ) (s : Finset ι)
    (f : ι → SF K) :
    SF.E x (∏ i ∈ s, f i) = ∏ i ∈ s, SF.E x (f i) :=
  map_prod (SF.EAlgHom x) f s

private theorem SF.E_eq_self_of_notMem_varSupp {K : Type*} [CommRing K] {x : ℕ} {f : SF K}
    (hx : x ∉ SF.varSupp f) : SF.E x f = f := by
  apply SF.ext; intro S
  rw [SF.E_val]
  by_cases hS : x ∈ S
  · rw [if_pos hS]
    by_contra hne
    exact hx (SF.mem_varSupp_iff.mpr ⟨S, Ne.symm hne, hS⟩)
  · rw [if_neg hS]

private theorem SF.varSupp_E {K : Type*} [CommRing K] (x : ℕ) (f : SF K) :
    SF.varSupp (SF.E x f) ⊆ (SF.varSupp f).erase x := by
  intro y hy
  rcases SF.mem_varSupp_iff.mp hy with ⟨S, hne, hyS⟩
  rw [SF.E_val] at hne
  by_cases hxS : x ∈ S
  · rw [if_pos hxS] at hne; exact absurd rfl hne
  · rw [if_neg hxS] at hne
    refine Finset.mem_erase.mpr ⟨?_, SF.mem_varSupp_iff.mpr ⟨S, hne, hyS⟩⟩
    rintro rfl; exact hxS hyS

private def SF.deriv {K : Type*} [CommRing K] (x : ℕ) : SF K →ₗ[K] SF K where
  toFun f := ⟨f.val.sum fun S a => if x ∈ S then Finsupp.single (S.erase x) a else 0⟩
  map_add' f g := by
    change (⟨(f.val + g.val).sum fun S a =>
      if x ∈ S then Finsupp.single (S.erase x) a else 0⟩ : SF K) =
      ⟨(f.val.sum fun S a => if x ∈ S then Finsupp.single (S.erase x) a else 0) +
       (g.val.sum fun S a => if x ∈ S then Finsupp.single (S.erase x) a else 0)⟩
    congr 1
    exact Finsupp.sum_add_index' (by intro S; simp) (by
      intro S a b
      by_cases hxS : x ∈ S
      · simp [hxS, Finsupp.single_add]
      · simp [hxS])
  map_smul' c f := by
    change (⟨(c • f.val).sum fun S a =>
      if x ∈ S then Finsupp.single (S.erase x) a else 0⟩ : SF K) =
      ⟨c • (f.val.sum fun S a => if x ∈ S then Finsupp.single (S.erase x) a else 0)⟩
    congr 1
    rw [Finsupp.sum_smul_index (by intro S; simp), Finsupp.smul_sum]
    refine Finsupp.sum_congr fun S _ => ?_
    split_ifs
    · simp [Finsupp.smul_single]
    · simp

private theorem SF.deriv_monom {K : Type*} [CommRing K] (x : ℕ) (S : Finset ℕ) (c : K) :
    SF.deriv x (SF.monom S c) = if x ∈ S then SF.monom (S.erase x) c else 0 := by
  apply SF.ext; intro T
  change ((Finsupp.single S c).sum fun U a =>
    if x ∈ U then Finsupp.single (U.erase x) a else 0) T = _
  rw [Finsupp.sum_single_index (by simp)]
  split_ifs <;> rfl

private theorem SF.deriv_val {K : Type*} [CommRing K] (x : ℕ) (f : SF K) (S : Finset ℕ) :
    (SF.deriv x f).val S = if x ∈ S then 0 else f.val (insert x S) := by
  refine SF.induction_linear
    (P := fun f => (SF.deriv x f).val S = if x ∈ S then 0 else f.val (insert x S)) f
    (by simp [SF.zero_val]) ?_ ?_
  · intro T a
    rw [SF.deriv_monom]
    by_cases hxT : x ∈ T <;> by_cases hxS : x ∈ S
    · rw [if_pos hxT, if_pos hxS, SF.monom_val, if_neg]
      intro h; exact Finset.notMem_erase x T (h.symm ▸ hxS)
    · rw [if_pos hxT, if_neg hxS, SF.monom_val, SF.monom_val]
      have hiff : T.erase x = S ↔ T = insert x S := by
        constructor
        · intro h; rw [← h, Finset.insert_erase hxT]
        · intro h; rw [h, Finset.erase_insert hxS]
      simp [hiff]
    · rw [if_neg hxT, if_pos hxS, SF.zero_val]
    · rw [if_neg hxT, if_neg hxS, SF.zero_val, SF.monom_val, if_neg]
      intro h; exact hxT (h ▸ Finset.mem_insert_self x S)
  · intro f₁ f₂ h₁ h₂
    rw [map_add, SF.add_val, h₁, h₂, SF.add_val]
    split_ifs <;> simp

private theorem SF.deriv_one {K : Type*} [CommRing K] (x : ℕ) :
    SF.deriv x (1 : SF K) = 0 := by
  change SF.deriv x (SF.monom ∅ 1) = 0
  rw [SF.deriv_monom]; simp

private theorem SF.deriv_var_self {K : Type*} [CommRing K] (x : ℕ) :
    SF.deriv x (SF.var x : SF K) = 1 := by
  change SF.deriv x (SF.monom {x} 1) = SF.monom ∅ 1
  rw [SF.deriv_monom]; simp

private theorem SF.deriv_E_self {K : Type*} [CommRing K] (x : ℕ) (f : SF K) :
    SF.deriv x (SF.E x f) = 0 := by
  apply SF.ext; intro S
  rw [SF.deriv_val, SF.E_val, SF.zero_val]
  by_cases hxS : x ∈ S
  · rw [if_pos hxS]
  · rw [if_neg hxS, if_pos (Finset.mem_insert_self x S)]

private theorem SF.E_deriv_self {K : Type*} [CommRing K] (x : ℕ) (f : SF K) :
    SF.E x (SF.deriv x f) = SF.deriv x f := by
  apply SF.ext; intro S
  rw [SF.E_val, SF.deriv_val]
  split_ifs <;> simp_all

private theorem SF.deriv_deriv_self {K : Type*} [CommRing K] (x : ℕ) (f : SF K) :
    SF.deriv x (SF.deriv x f) = 0 := by
  apply SF.ext; intro S
  rw [SF.deriv_val, SF.deriv_val, SF.zero_val]
  split_ifs with h1 h2
  · rfl
  · rfl
  · exact absurd (Finset.mem_insert_self x S) h2

private theorem SF.deriv_eq_zero_iff_notMem_varSupp {K : Type*} [CommRing K]
    (x : ℕ) (f : SF K) : SF.deriv x f = 0 ↔ x ∉ SF.varSupp f := by
  constructor
  · intro h hx
    rcases SF.mem_varSupp_iff.mp hx with ⟨S, hne, hxS⟩
    have h0 := congrArg (fun g : SF K => g.val (S.erase x)) h
    rw [SF.deriv_val, if_neg (Finset.notMem_erase x S), Finset.insert_erase hxS,
      SF.zero_val] at h0
    exact hne h0
  · intro hx
    apply SF.ext; intro S
    rw [SF.deriv_val, SF.zero_val]
    split_ifs with hS
    · rfl
    · by_contra hne
      exact hx (SF.mem_varSupp_iff.mpr ⟨insert x S, hne, Finset.mem_insert_self x S⟩)

private theorem SF.E_eq_self_of_deriv_eq_zero {K : Type*} [CommRing K] {x : ℕ} {f : SF K}
    (h : SF.deriv x f = 0) : SF.E x f = f :=
  SF.E_eq_self_of_notMem_varSupp ((SF.deriv_eq_zero_iff_notMem_varSupp x f).mp h)

private theorem SF.eq_E_add_deriv_mul_var {K : Type*} [CommRing K] (x : ℕ) (f : SF K) :
    f = SF.E x f + SF.deriv x f * SF.var x := by
  refine SF.induction_linear
    (P := fun f => f = SF.E x f + SF.deriv x f * SF.var x) f
    (by simp) ?_ ?_
  · intro S c
    rw [SF.E_monom, SF.deriv_monom]
    by_cases hxS : x ∈ S
    · rw [if_pos hxS, if_pos hxS, zero_add]
      change SF.monom S c = SF.monom (S.erase x) c * SF.monom {x} 1
      rw [SF.monom_mul_monom, if_pos (by simp)]
      simp [Finset.insert_erase hxS]
    · rw [if_neg hxS, if_neg hxS, zero_mul, add_zero]
  · intro f₁ f₂ h₁ h₂
    rw [map_add, map_add, add_mul]
    conv_lhs => rw [h₁, h₂]
    abel

private theorem SF.deriv_mul {K : Type*} [CommRing K] (x : ℕ) (f g : SF K) :
    SF.deriv x (f * g) = SF.deriv x f * SF.E x g + SF.E x f * SF.deriv x g := by
  refine SF.induction_linear
    (P := fun f => SF.deriv x (f * g) = SF.deriv x f * SF.E x g + SF.E x f * SF.deriv x g) f
    (by simp) ?_ ?_
  · intro S a
    refine SF.induction_linear
      (P := fun g => SF.deriv x (SF.monom S a * g) =
        SF.deriv x (SF.monom S a) * SF.E x g + SF.E x (SF.monom S a) * SF.deriv x g) g
      (by simp) ?_ ?_
    · intro T b
      rw [SF.monom_mul_monom, SF.deriv_monom, SF.deriv_monom, SF.E_monom, SF.E_monom]
      by_cases hST : Disjoint S T
      · rw [if_pos hST, SF.deriv_monom]
        by_cases hxS : x ∈ S
        · have hxT : x ∉ T := Finset.disjoint_left.mp hST hxS
          have hdisj : Disjoint (S.erase x) T := hST.mono_left (Finset.erase_subset x S)
          have herase : (S ∪ T).erase x = S.erase x ∪ T := by
            ext y; simp only [Finset.mem_erase, Finset.mem_union]
            constructor
            · rintro ⟨hyx, hS | hT⟩
              · exact Or.inl ⟨hyx, hS⟩
              · exact Or.inr hT
            · rintro (⟨hyx, hS⟩ | hT)
              · exact ⟨hyx, Or.inl hS⟩
              · exact ⟨fun h => hxT (h ▸ hT), Or.inr hT⟩
          simp [hxS, hxT, SF.monom_mul_monom, hdisj, herase]
        · by_cases hxT : x ∈ T
          · have hdisj : Disjoint S (T.erase x) := hST.mono_right (Finset.erase_subset x T)
            have herase : (S ∪ T).erase x = S ∪ T.erase x := by
              ext y; simp only [Finset.mem_erase, Finset.mem_union]
              constructor
              · rintro ⟨hyx, hS | hT⟩
                · exact Or.inl hS
                · exact Or.inr ⟨hyx, hT⟩
              · rintro (hS | ⟨hyx, hT⟩)
                · exact ⟨fun h => hxS (h ▸ hS), Or.inl hS⟩
                · exact ⟨hyx, Or.inr hT⟩
            simp [hxS, hxT, SF.monom_mul_monom, hdisj, herase]
          · simp [hxS, hxT]
      · rw [if_neg hST, map_zero]
        by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T
        · simp [hxS, hxT]
        · have hnd : ¬ Disjoint (S.erase x) T := by
            intro hd; apply hST
            rw [Finset.disjoint_left] at hd ⊢
            intro y hyS hyT
            have hyx : y ≠ x := fun h => hxT (h ▸ hyT)
            exact hd (Finset.mem_erase.mpr ⟨hyx, hyS⟩) hyT
          simp [hxS, hxT, SF.monom_mul_monom, hnd]
        · have hnd : ¬ Disjoint S (T.erase x) := by
            intro hd; apply hST
            rw [Finset.disjoint_left] at hd ⊢
            intro y hyS hyT
            have hyx : y ≠ x := fun h => hxS (h ▸ hyS)
            exact hd hyS (Finset.mem_erase.mpr ⟨hyx, hyT⟩)
          simp [hxS, hxT, SF.monom_mul_monom, hnd]
        · simp [hxS, hxT]
    · intro g₁ g₂ h₁ h₂
      rw [mul_add, map_add, map_add, map_add, h₁, h₂]
      ring
  · intro f₁ f₂ h₁ h₂
    rw [add_mul, map_add, map_add, map_add, h₁, h₂]
    ring

private theorem SF.deriv_mul_of_deriv_eq_zero {K : Type*} [CommRing K] {x : ℕ} {f g : SF K}
    (hf : SF.deriv x f = 0) : SF.deriv x (f * g) = f * SF.deriv x g := by
  rw [SF.deriv_mul, hf, zero_mul, zero_add, SF.E_eq_self_of_deriv_eq_zero hf]

private theorem SF.deriv_sq {K : Type*} [CommRing K] (x : ℕ) (u : SF K) :
    SF.deriv x (u ^ 2) = 2 * SF.deriv x u * SF.E x u := by
  rw [sq, SF.deriv_mul]; ring

private theorem SF.deriv_finset_prod {K : Type*} [CommRing K] {ι : Type*}
    (x : ℕ) (s : Finset ι) (u : ι → SF K) :
    SF.deriv x (∏ i ∈ s, u i) =
      ∑ i ∈ s, SF.deriv x (u i) * ∏ j ∈ s.erase i, SF.E x (u j) := by
  induction s using Finset.induction_on with
  | empty => simp [SF.deriv_one]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, SF.deriv_mul, ih, SF.E_prod, Finset.sum_insert ha,
        Finset.erase_insert ha, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hia : i ≠ a := fun h => ha (h ▸ hi)
      have ha_erase : a ∉ s.erase i := fun h => ha (Finset.mem_of_mem_erase h)
      have herase : (insert a s).erase i = insert a (s.erase i) := by
        ext j; simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hji, rfl | hjs⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hji, hjs⟩
        · rintro (rfl | ⟨hji, hjs⟩)
          · exact ⟨Ne.symm hia, Or.inl rfl⟩
          · exact ⟨hji, Or.inr hjs⟩
      rw [herase, Finset.prod_insert ha_erase]
      ring

/-! ### Homogeneity and homogPart -/

private def SF.IsHomog {K : Type*} [CommRing K] (k : ℕ) (f : SF K) : Prop :=
  ∀ S ∈ f.val.support, S.card = k

private theorem SF.isHomog_zero {K : Type*} [CommRing K] (k : ℕ) :
    SF.IsHomog k (0 : SF K) := by
  intro S hS; simp [SF.zero_val] at hS

private theorem SF.isHomog_monom {K : Type*} [CommRing K] {S : Finset ℕ} {k : ℕ}
    (hS : S.card = k) (c : K) : SF.IsHomog k (SF.monom S c) := by
  intro T hT
  rw [Finsupp.mem_support_iff, SF.monom_val] at hT
  split_ifs at hT with hST
  · exact hST ▸ hS
  · exact absurd rfl hT

private theorem SF.isHomog_one {K : Type*} [CommRing K] : SF.IsHomog 0 (1 : SF K) :=
  SF.isHomog_monom (by simp) 1

private theorem SF.isHomog_var {K : Type*} [CommRing K] (x : ℕ) :
    SF.IsHomog 1 (SF.var x : SF K) :=
  SF.isHomog_monom (by simp) 1

private theorem SF.isHomog_add {K : Type*} [CommRing K] {k : ℕ} {f g : SF K}
    (hf : SF.IsHomog k f) (hg : SF.IsHomog k g) : SF.IsHomog k (f + g) := by
  intro S hS
  rw [Finsupp.mem_support_iff, SF.add_val] at hS
  by_cases h1 : f.val S = 0
  · exact hg S (Finsupp.mem_support_iff.mpr (by simpa [h1] using hS))
  · exact hf S (Finsupp.mem_support_iff.mpr h1)

private theorem SF.isHomog_neg {K : Type*} [CommRing K] {k : ℕ} {f : SF K}
    (hf : SF.IsHomog k f) : SF.IsHomog k (-f) := by
  intro S hS
  rw [Finsupp.mem_support_iff, SF.neg_val, neg_ne_zero] at hS
  exact hf S (Finsupp.mem_support_iff.mpr hS)

private theorem SF.isHomog_sub {K : Type*} [CommRing K] {k : ℕ} {f g : SF K}
    (hf : SF.IsHomog k f) (hg : SF.IsHomog k g) : SF.IsHomog k (f - g) := by
  rw [sub_eq_add_neg]; exact SF.isHomog_add hf (SF.isHomog_neg hg)

private theorem SF.isHomog_smul {K : Type*} [CommRing K] {k : ℕ} (c : K) {f : SF K}
    (hf : SF.IsHomog k f) : SF.IsHomog k (c • f) := by
  intro S hS
  rw [Finsupp.mem_support_iff, SF.smul_val] at hS
  exact hf S (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hS))

private theorem SF.isHomog_sum {K : Type*} [CommRing K] {ι : Type*} {k : ℕ}
    (s : Finset ι) (f : ι → SF K) (hf : ∀ i ∈ s, SF.IsHomog k (f i)) :
    SF.IsHomog k (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using SF.isHomog_zero k
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact SF.isHomog_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem SF.isHomog_mul {K : Type*} [CommRing K] {k l : ℕ} {f g : SF K}
    (hf : SF.IsHomog k f) (hg : SF.IsHomog l g) : SF.IsHomog (k + l) (f * g) := by
  rw [SF.eq_sum_support_monom f, SF.eq_sum_support_monom g, Finset.sum_mul]
  refine SF.isHomog_sum _ _ fun S hS => ?_
  rw [Finset.mul_sum]
  refine SF.isHomog_sum _ _ fun T hT => ?_
  rw [SF.monom_mul_monom]
  split_ifs with hST
  · exact SF.isHomog_monom (by rw [Finset.card_union_of_disjoint hST, hf S hS, hg T hT]) _
  · exact SF.isHomog_zero _

private theorem SF.isHomog_pow {K : Type*} [CommRing K] {k : ℕ} {f : SF K}
    (hf : SF.IsHomog k f) (m : ℕ) : SF.IsHomog (k * m) (f ^ m) := by
  induction m with
  | zero => simpa using SF.isHomog_one
  | succ m ih =>
      rw [pow_succ, Nat.mul_succ]
      exact SF.isHomog_mul ih hf

private theorem SF.isHomog_prod {K : Type*} [CommRing K] {ι : Type*} {k : ℕ}
    (s : Finset ι) (f : ι → SF K) (hf : ∀ i ∈ s, SF.IsHomog k (f i)) :
    SF.IsHomog (s.card * k) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using SF.isHomog_one
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm]
      exact SF.isHomog_mul (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem SF.isHomog_E {K : Type*} [CommRing K] {k : ℕ} (x : ℕ) {f : SF K}
    (hf : SF.IsHomog k f) : SF.IsHomog k (SF.E x f) := by
  intro S hS
  rw [Finsupp.mem_support_iff, SF.E_val] at hS
  by_cases hxS : x ∈ S
  · rw [if_pos hxS] at hS; exact absurd rfl hS
  · rw [if_neg hxS] at hS; exact hf S (Finsupp.mem_support_iff.mpr hS)

private theorem SF.isHomog_deriv {K : Type*} [CommRing K] {k : ℕ} (x : ℕ) {f : SF K}
    (hf : SF.IsHomog (k + 1) f) : SF.IsHomog k (SF.deriv x f) := by
  intro S hS
  rw [Finsupp.mem_support_iff, SF.deriv_val] at hS
  split_ifs at hS with hxS
  · exact absurd rfl hS
  · have hcard := hf (insert x S) (Finsupp.mem_support_iff.mpr hS)
    rw [Finset.card_insert_of_notMem hxS] at hcard
    omega

private theorem SF.deriv_eq_zero_of_isHomog_zero {K : Type*} [CommRing K] (x : ℕ) {f : SF K}
    (hf : SF.IsHomog 0 f) : SF.deriv x f = 0 := by
  apply SF.ext; intro S
  rw [SF.deriv_val, SF.zero_val]
  split_ifs with hxS
  · rfl
  · by_contra hne
    have hcard := hf (insert x S) (Finsupp.mem_support_iff.mpr hne)
    rw [Finset.card_insert_of_notMem hxS] at hcard
    omega

private theorem SF.eq_smul_one_of_isHomog_zero {K : Type*} [CommRing K] {f : SF K}
    (hf : SF.IsHomog 0 f) : f = f.val ∅ • (1 : SF K) := by
  apply SF.ext; intro S
  rw [SF.smul_val]
  change f.val S = f.val ∅ * (SF.monom ∅ 1).val S
  rw [SF.monom_val]
  by_cases hS : S = ∅
  · subst hS; simp
  · simp only [if_neg (Ne.symm hS), MulZeroClass.mul_zero]
    by_contra hne
    have hcard := hf S (Finsupp.mem_support_iff.mpr hne)
    exact hS (Finset.card_eq_zero.mp hcard)

private theorem SF.deriv_of_isHomog_one {K : Type*} [CommRing K] (x : ℕ) {u : SF K}
    (hu : SF.IsHomog 1 u) : SF.deriv x u = u.val {x} • (1 : SF K) := by
  have h0 : SF.IsHomog 0 (SF.deriv x u) := SF.isHomog_deriv x hu
  rw [SF.eq_smul_one_of_isHomog_zero h0, SF.deriv_val]
  simp

private theorem SF.mem_varSupp_iff_of_isHomog_one {K : Type*} [CommRing K] {u : SF K}
    (hu : SF.IsHomog 1 u) {x : ℕ} : x ∈ SF.varSupp u ↔ u.val {x} ≠ 0 := by
  constructor
  · intro hx
    rcases SF.mem_varSupp_iff.mp hx with ⟨S, hne, hxS⟩
    have hcard : S.card = 1 := hu S (Finsupp.mem_support_iff.mpr hne)
    rcases Finset.card_eq_one.mp hcard with ⟨y, rfl⟩
    have hxy : x = y := Finset.mem_singleton.mp hxS
    rwa [hxy]
  · intro hne
    exact SF.mem_varSupp_iff.mpr ⟨{x}, hne, Finset.mem_singleton_self x⟩

private theorem SF.varSupp_E_of_isHomog_one {K : Type*} [CommRing K] (x : ℕ) {u : SF K}
    (hu : SF.IsHomog 1 u) : SF.varSupp (SF.E x u) = (SF.varSupp u).erase x := by
  ext y
  rw [SF.mem_varSupp_iff_of_isHomog_one (SF.isHomog_E x hu), Finset.mem_erase,
    SF.mem_varSupp_iff_of_isHomog_one hu, SF.E_val]
  by_cases hyx : y = x
  · subst hyx; simp
  · have hxnot : x ∉ ({y} : Finset ℕ) := by simp [Ne.symm hyx]
    simp [hyx, hxnot]

private def SF.homogPart {K : Type*} [CommRing K] (k : ℕ) : SF K →ₗ[K] SF K where
  toFun f := ⟨f.val.filter (fun S => S.card = k)⟩
  map_add' f g := SF.ext fun S => by
    simp only [SF.add_val, Finsupp.filter_apply]; split_ifs <;> simp
  map_smul' c f := SF.ext fun S => by
    simp only [SF.smul_val, Finsupp.filter_apply, RingHom.id_apply]; split_ifs <;> simp

private theorem SF.homogPart_val {K : Type*} [CommRing K] (k : ℕ) (f : SF K) (S : Finset ℕ) :
    (SF.homogPart k f).val S = if S.card = k then f.val S else 0 :=
  Finsupp.filter_apply _ f.val S

private theorem SF.isHomog_homogPart {K : Type*} [CommRing K] (k : ℕ) (f : SF K) :
    SF.IsHomog k (SF.homogPart k f) := by
  intro S hS
  rw [Finsupp.mem_support_iff, SF.homogPart_val] at hS
  split_ifs at hS with hcard
  · exact hcard
  · exact absurd rfl hS

private theorem SF.homogPart_eq_self {K : Type*} [CommRing K] {k : ℕ} {f : SF K}
    (hf : SF.IsHomog k f) : SF.homogPart k f = f := by
  apply SF.ext; intro S
  rw [SF.homogPart_val]
  split_ifs with hcard
  · rfl
  · symm
    by_contra hne
    exact hcard (hf S (Finsupp.mem_support_iff.mpr hne))

private theorem SF.homogPart_monom {K : Type*} [CommRing K] (k : ℕ) (S : Finset ℕ) (c : K) :
    SF.homogPart k (SF.monom S c) = if S.card = k then SF.monom S c else 0 := by
  apply SF.ext; intro T
  rw [SF.homogPart_val]
  by_cases hSc : S.card = k <;> by_cases hST : S = T
  · subst hST; simp [hSc, SF.monom_val]
  · by_cases hTc : T.card = k <;> simp [hSc, hTc, hST, SF.monom_val]
  · subst hST; simp [hSc, SF.monom_val, SF.zero_val]
  · by_cases hTc : T.card = k <;> simp [hSc, hTc, hST, SF.monom_val, SF.zero_val]

private theorem SF.homogPart_mul_of_isHomog_lt {K : Type*} [CommRing K] {d r : ℕ}
    (hdr : d < r) (f : SF K) {u : SF K} (hu : SF.IsHomog r u) :
    SF.homogPart d (f * u) = 0 := by
  rw [SF.eq_sum_support_monom f, SF.eq_sum_support_monom u, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun S _ => ?_
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun T hT => ?_
  rw [SF.monom_mul_monom]
  split_ifs with hST
  · rw [SF.homogPart_monom, if_neg]
    rw [Finset.card_union_of_disjoint hST, hu T hT]; omega
  · exact map_zero _

private theorem SF.homogPart_mul_of_isHomog_le {K : Type*} [CommRing K] {d r : ℕ}
    (hrd : r ≤ d) (f : SF K) {u : SF K} (hu : SF.IsHomog r u) :
    SF.homogPart d (f * u) = SF.homogPart (d - r) f * u := by
  conv_lhs => rw [SF.eq_sum_support_monom f, SF.eq_sum_support_monom u]
  conv_rhs => rw [SF.eq_sum_support_monom f, SF.eq_sum_support_monom u]
  rw [Finset.sum_mul, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [SF.monom_mul_monom, SF.homogPart_monom]
  by_cases hST : Disjoint S T
  · rw [if_pos hST, SF.homogPart_monom]
    have hcard : (S ∪ T).card = S.card + r := by
      rw [Finset.card_union_of_disjoint hST, hu T hT]
    by_cases hEq : S.card = d - r
    · have hEq' : (S ∪ T).card = d := by omega
      rw [if_pos hEq', if_pos hEq, SF.monom_mul_monom, if_pos hST]
    · have hEq' : (S ∪ T).card ≠ d := by omega
      rw [if_neg hEq', if_neg hEq, zero_mul]
  · rw [if_neg hST, map_zero]
    split_ifs
    · rw [SF.monom_mul_monom, if_neg hST]
    · rw [zero_mul]

private def SF.remOne {K : Type*} [CommRing K] (u₁ : SF K) (x : ℕ) (f : SF K) : SF K :=
  SF.E x f - SF.deriv x f * u₁

private theorem SF.deriv_remOne {K : Type*} [CommRing K] {u₁ : SF K} {x : ℕ}
    (hu₁ : SF.deriv x u₁ = 0) (f : SF K) :
    SF.deriv x (SF.remOne u₁ x f) = 0 := by
  unfold SF.remOne
  rw [map_sub, SF.deriv_E_self, SF.deriv_mul, SF.deriv_deriv_self, hu₁,
    zero_mul, mul_zero, add_zero, sub_self]

private theorem SF.sub_remOne {K : Type*} [CommRing K] (u₁ : SF K) (x : ℕ) (f : SF K) :
    f - SF.remOne u₁ x f = SF.deriv x f * (u₁ + SF.var x) := by
  unfold SF.remOne
  conv_lhs => arg 1; rw [SF.eq_E_add_deriv_mul_var x f]
  ring

private theorem SF.isHomog_remOne {K : Type*} [CommRing K] {k : ℕ} {u₁ : SF K} (x : ℕ) {f : SF K}
    (hu₁ : SF.IsHomog 1 u₁) (hf : SF.IsHomog k f) : SF.IsHomog k (SF.remOne u₁ x f) := by
  unfold SF.remOne
  cases k with
  | zero =>
      rw [SF.deriv_eq_zero_of_isHomog_zero x hf, zero_mul, sub_zero]
      exact SF.isHomog_E x hf
  | succ k =>
      exact SF.isHomog_sub (SF.isHomog_E x hf) (SF.isHomog_mul (SF.isHomog_deriv x hf) hu₁)

private theorem SF.remOne_of_isHomog_zero {K : Type*} [CommRing K] (u₁ : SF K) (x : ℕ) {f : SF K}
    (hf : SF.IsHomog 0 f) : SF.remOne u₁ x f = f := by
  unfold SF.remOne
  have hd : SF.deriv x f = 0 := SF.deriv_eq_zero_of_isHomog_zero x hf
  rw [hd, zero_mul, sub_zero, SF.E_eq_self_of_deriv_eq_zero hd]

/-! ### Characteristic 3 identities -/

private theorem SF.three_eq_zero {K : Type*} [CommRing K] (h3 : (3 : K) = 0) :
    (3 : SF K) = 0 := by
  change SF.monom ∅ (3 : K) = 0
  rw [h3, SF.monom_zero]

private theorem SF.add_pow_three {K : Type*} [CommRing K] (h3 : (3 : K) = 0) (a b : SF K) :
    (a + b) ^ 3 = a ^ 3 + b ^ 3 := by
  have h3' : (3 : SF K) = 0 := SF.three_eq_zero h3
  calc (a + b) ^ 3 = a ^ 3 + b ^ 3 + (3 : SF K) * (a ^ 2 * b + a * b ^ 2) := by ring
    _ = a ^ 3 + b ^ 3 := by rw [h3', zero_mul, add_zero]

private theorem SF.pow_three_eq_zero_of_isHomog_one {K : Type*} [CommRing K]
    (h3 : (3 : K) = 0) {u : SF K} (hu : SF.IsHomog 1 u) : u ^ 3 = 0 := by
  rw [SF.eq_sum_support_monom u]
  have hgen : ∀ s : Finset (Finset ℕ), (∀ S ∈ s, S.card = 1) →
      (∑ S ∈ s, SF.monom S (u.val S)) ^ 3 = 0 := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert S s hS ih =>
        rw [Finset.sum_insert hS, SF.add_pow_three h3,
          ih (fun T hT => hs T (Finset.mem_insert_of_mem hT)), add_zero]
        rcases Finset.card_eq_one.mp (hs S (Finset.mem_insert_self S s)) with ⟨x, rfl⟩
        have hsq : SF.monom {x} (u.val {x}) * SF.monom {x} (u.val {x}) = 0 := by
          rw [SF.monom_mul_monom]
          simp
        calc SF.monom {x} (u.val {x}) ^ 3
            = (SF.monom {x} (u.val {x}) * SF.monom {x} (u.val {x})) * SF.monom {x} (u.val {x}) := by
                ring
          _ = 0 := by rw [hsq, zero_mul]
  exact hgen _ hu

private theorem mul_prod_sq_eq_zero {K : Type*} [CommRing K] (h3 : (3 : K) = 0)
    {ι : Type*} [Fintype ι] {u : ι → SF K} (hu : ∀ j, SF.IsHomog 1 (u j)) (i : ι) :
    u i * ∏ j : ι, (u j) ^ 2 = 0 := by
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (u j) ^ 2) (Finset.mem_univ i),
    ← mul_assoc, ← pow_succ', SF.pow_three_eq_zero_of_isHomog_one h3 (hu i), zero_mul]

/-! ## Section 3: Theorem 5 (Base Case n = 1) -/

private theorem thm5_aux {K : Type*} [Field K] (h3 : (3 : K) = 0) (h2 : (2 : K) ≠ 0) :
    ∀ k : ℕ,
      (∀ u : SF K, SF.IsHomog 1 u → 2 * k + 1 ≤ (SF.varSupp u).card →
        ∀ f : SF K, SF.IsHomog k f → f * u = 0 →
          f ∈ Ideal.span ({u ^ 2} : Set (SF K))) ∧
      (∀ u : SF K, SF.IsHomog 1 u → 2 * k + 2 ≤ (SF.varSupp u).card →
        ∀ f : SF K, SF.IsHomog k f → f * u ^ 2 = 0 →
          f ∈ Ideal.span ({u} : Set (SF K))) := by
  have h3sf : (3 : SF K) = 0 := SF.three_eq_zero h3
  have htwo_eq_neg_one : (2 : SF K) = -1 := by
    calc (2 : SF K) = (3 : SF K) - 1 := by ring
      _ = -1 := by rw [h3sf, zero_sub]
  intro k
  induction k with
  | zero =>
      constructor
      · intro u hu hsupp f hf hfu
        have hu_ne : u ≠ 0 := by
          intro h0; rw [h0, SF.varSupp_zero] at hsupp; simp at hsupp
        rw [SF.eq_smul_one_of_isHomog_zero hf] at hfu ⊢
        rw [smul_mul_assoc, one_mul] at hfu
        have hc : f.val ∅ = 0 := by
          by_contra hc
          have h1 : (f.val ∅)⁻¹ • (f.val ∅ • u) = 0 := by rw [hfu, smul_zero]
          rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h1
          exact hu_ne h1
        rw [hc, zero_smul]
        exact Ideal.zero_mem _
      · intro u hu hsupp f hf hfu2
        have h2card : 1 < (SF.varSupp u).card := by omega
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2card
        have hu2_ne : u ^ 2 ≠ 0 := by
          intro h0
          have h1 : SF.deriv y (SF.deriv x (u ^ 2)) = 0 := by rw [h0, map_zero, map_zero]
          rw [SF.deriv_sq, SF.deriv_of_isHomog_one x hu] at h1
          have h1' : (2 * u.val {x}) • SF.deriv y (SF.E x u) = 0 := by
            have hrewrite : (2 : SF K) * (u.val {x} • (1 : SF K)) * SF.E x u =
                (2 * u.val {x}) • SF.E x u := by
              rw [two_mul, add_mul, smul_mul_assoc, one_mul, _root_.two_mul, add_smul]
            rw [hrewrite, map_smul] at h1
            exact h1
          rw [SF.deriv_of_isHomog_one y (SF.isHomog_E x hu), SF.E_val] at h1'
          have hxnot : x ∉ ({y} : Finset ℕ) := by simp [hxy]
          rw [if_neg hxnot, smul_smul] at h1'
          have hval := congrArg (fun g : SF K => g.val ∅) h1'
          simp only [SF.smul_val, SF.zero_val] at hval
          have h1empty : ((1 : SF K).val ∅) = 1 := by
            change (SF.monom ∅ (1 : K)).val ∅ = 1; simp [SF.monom_val]
          rw [h1empty, mul_one] at hval
          have hux : u.val {x} ≠ 0 := (SF.mem_varSupp_iff_of_isHomog_one hu).mp hx
          have huy : u.val {y} ≠ 0 := (SF.mem_varSupp_iff_of_isHomog_one hu).mp hy
          exact mul_ne_zero (mul_ne_zero h2 hux) huy hval
        rw [SF.eq_smul_one_of_isHomog_zero hf] at hfu2 ⊢
        rw [smul_mul_assoc, one_mul] at hfu2
        have hc : f.val ∅ = 0 := by
          by_contra hc
          have h1 : (f.val ∅)⁻¹ • (f.val ∅ • u ^ 2) = 0 := by rw [hfu2, smul_zero]
          rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h1
          exact hu2_ne h1
        rw [hc, zero_smul]
        exact Ideal.zero_mem _
  | succ k ih =>
      have hpart1 : ∀ u : SF K, SF.IsHomog 1 u → 2 * (k + 1) + 1 ≤ (SF.varSupp u).card →
          ∀ f : SF K, SF.IsHomog (k + 1) f → f * u = 0 →
            f ∈ Ideal.span ({u ^ 2} : Set (SF K)) := by
        intro u hu hsupp f hf hfu
        have hne_supp : (SF.varSupp u).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨x, hx⟩ := hne_supp
        have hc_ne : u.val {x} ≠ 0 := (SF.mem_varSupp_iff_of_isHomog_one hu).mp hx
        -- Scale u to u' with coefficient 1 at x
        let c : K := u.val {x}
        let u' : SF K := c⁻¹ • u
        have hu' : SF.IsHomog 1 u' := SF.isHomog_smul c⁻¹ hu
        have hu'_coeff : u'.val {x} = 1 := by
          simp [u', SF.smul_val, c, inv_mul_cancel₀ hc_ne]
        have hu'_deriv : SF.deriv x u' = 1 := by
          rw [SF.deriv_of_isHomog_one x hu', hu'_coeff, one_smul]
        have hu'_eq : u' = SF.E x u' + SF.var x := by
          conv_lhs => rw [SF.eq_E_add_deriv_mul_var x u']
          rw [hu'_deriv, one_mul]
        have hfu' : f * u' = 0 := by
          simp [u', mul_smul_comm, hfu]
        have hEfu' : SF.E x f * SF.E x u' = 0 := by
          have := congrArg (SF.E x) hfu'
          simpa [SF.E_mul] using this
        have hdfu' : SF.deriv x f * SF.E x u' + SF.E x f = 0 := by
          have := congrArg (SF.deriv x) hfu'
          rw [SF.deriv_mul, hu'_deriv, mul_one, map_zero] at this
          exact this
        have hEu'_sq : SF.deriv x f * (SF.E x u') ^ 2 = 0 := by
          have hmul : (SF.deriv x f * SF.E x u' + SF.E x f) * SF.E x u' = 0 := by
            rw [hdfu', zero_mul]
          calc SF.deriv x f * (SF.E x u') ^ 2
              = (SF.deriv x f * SF.E x u' + SF.E x f) * SF.E x u' - SF.E x f * SF.E x u' := by
                  ring
            _ = 0 := by rw [hmul, hEfu', sub_zero]
        have hsupp_Eu' : 2 * k + 2 ≤ (SF.varSupp (SF.E x u')).card := by
          rw [SF.varSupp_E_of_isHomog_one x hu', SF.varSupp_smul_eq (inv_ne_zero hc_ne) u,
            Finset.card_erase_of_mem hx]
          omega
        have hmem_df : SF.deriv x f ∈ Ideal.span ({SF.E x u'} : Set (SF K)) :=
          ih.2 (SF.E x u') (SF.isHomog_E x hu') hsupp_Eu' (SF.deriv x f) (SF.isHomog_deriv x hf)
            hEu'_sq
        rw [Ideal.mem_span_singleton] at hmem_df ⊢
        rcases hmem_df with ⟨g, hg⟩
        -- Note hg : SF.deriv x f = SF.E x u' * g
        have hEf_eq : SF.E x f = -(SF.deriv x f * SF.E x u') := eq_neg_of_add_eq_zero_right hdfu'
        have hu'2 : u' ^ 2 = SF.E x u' * (SF.E x u' - SF.var x) := by
          have hvar2 := SF.var_sq (K := K) x
          calc u' ^ 2 = (SF.E x u' + SF.var x) ^ 2 := by conv_lhs => rw [hu'_eq]
            _ = (SF.E x u') ^ 2 + (2 : SF K) * SF.E x u' * SF.var x + (SF.var x) ^ 2 := by ring
            _ = (SF.E x u') ^ 2 + (-1 : SF K) * SF.E x u' * SF.var x + 0 := by
                rw [htwo_eq_neg_one, hvar2]
            _ = SF.E x u' * (SF.E x u' - SF.var x) := by ring
        have hf_u'2 : f = u' ^ 2 * (-g) := by
          conv_lhs => rw [SF.eq_E_add_deriv_mul_var x f]
          rw [hEf_eq, hg, hu'2]
          ring
        have hu'sq_eq : u' ^ 2 = (c⁻¹ ^ 2) • (u ^ 2) := by
          simp [u', sq, smul_mul_assoc, mul_smul_comm, smul_smul]
        refine ⟨(c⁻¹ ^ 2) • (-g), ?_⟩
        rw [hf_u'2, hu'sq_eq, smul_mul_assoc, mul_smul_comm]
      refine ⟨hpart1, ?_⟩
      intro u hu hsupp f hf hfu2
      have hne_supp : (SF.varSupp u).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hne_supp
      have hc_ne : u.val {x} ≠ 0 := (SF.mem_varSupp_iff_of_isHomog_one hu).mp hx
      let c : K := u.val {x}
      let u' : SF K := c⁻¹ • u
      have hu' : SF.IsHomog 1 u' := SF.isHomog_smul c⁻¹ hu
      have hu'_coeff : u'.val {x} = 1 := by
        simp [u', SF.smul_val, c, inv_mul_cancel₀ hc_ne]
      have hu'_deriv : SF.deriv x u' = 1 := by
        rw [SF.deriv_of_isHomog_one x hu', hu'_coeff, one_smul]
      have hu'_eq : u' = SF.E x u' + SF.var x := by
        conv_lhs => rw [SF.eq_E_add_deriv_mul_var x u']
        rw [hu'_deriv, one_mul]
      have hfu'2 : f * u' ^ 2 = 0 := by
        have : u' ^ 2 = (c⁻¹ ^ 2) • (u ^ 2) := by
          simp [u', sq, smul_mul_assoc, mul_smul_comm, smul_smul]
        rw [this, mul_smul_comm, hfu2, smul_zero]
      have hd_u'2 : SF.deriv x (u' ^ 2) = 2 * SF.E x u' := by
        rw [SF.deriv_sq, hu'_deriv, mul_one]
      have hderiv_eq : (SF.E x f - SF.deriv x f * SF.E x u') * SF.E x u' = 0 := by
        have h0 := congrArg (SF.deriv x) hfu'2
        rw [SF.deriv_mul, SF.E_pow, hd_u'2, map_zero] at h0
        calc (SF.E x f - SF.deriv x f * SF.E x u') * SF.E x u'
            = -(SF.deriv x f * (SF.E x u') ^ 2 + SF.E x f * (2 * SF.E x u')) +
                (SF.E x f * ((2 : SF K) + 1) * SF.E x u') := by ring
          _ = 0 := by rw [h0, neg_zero, zero_add, htwo_eq_neg_one]; ring
      have hsupp_Eu' : 2 * (k + 1) + 1 ≤ (SF.varSupp (SF.E x u')).card := by
        rw [SF.varSupp_E_of_isHomog_one x hu', SF.varSupp_smul_eq (inv_ne_zero hc_ne) u,
          Finset.card_erase_of_mem hx]
        omega
      have hhom : SF.IsHomog (k + 1) (SF.E x f - SF.deriv x f * SF.E x u') :=
        SF.isHomog_sub (SF.isHomog_E x hf)
          (SF.isHomog_mul (SF.isHomog_deriv x hf) (SF.isHomog_E x hu'))
      have hmem := hpart1 (SF.E x u') (SF.isHomog_E x hu') hsupp_Eu' _ hhom hderiv_eq
      rw [Ideal.mem_span_singleton] at hmem ⊢
      rcases hmem with ⟨g, hg⟩
      have hf_u' : f = u' * (SF.deriv x f + (SF.E x u' - SF.var x) * g) := by
        have hEf : SF.E x f = SF.deriv x f * SF.E x u' + (SF.E x u') ^ 2 * g :=
          eq_add_of_sub_eq' hg
        have hvar2 := SF.var_sq (K := K) x
        calc f = SF.E x f + SF.deriv x f * SF.var x := SF.eq_E_add_deriv_mul_var x f
          _ = SF.deriv x f * SF.E x u' + (SF.E x u') ^ 2 * g + SF.deriv x f * SF.var x := by rw [hEf]
          _ = (SF.E x u' + SF.var x) * (SF.deriv x f + (SF.E x u' - SF.var x) * g) +
                (SF.var x) ^ 2 * g := by ring
          _ = (SF.E x u' + SF.var x) * (SF.deriv x f + (SF.E x u' - SF.var x) * g) := by
                rw [hvar2, zero_mul, add_zero]
          _ = u' * (SF.deriv x f + (SF.E x u' - SF.var x) * g) := by
                conv_rhs => arg 1; rw [hu'_eq]
      refine ⟨c⁻¹ • (SF.deriv x f + (SF.E x u' - SF.var x) * g), ?_⟩
      conv_lhs => rw [hf_u']
      simp only [u', smul_mul_assoc, mul_smul_comm]

/-! ## Section 4: Linear Form Subspaces, Powers, Minimum Support, and Lemma 6 -/

private def HasMinSupp {K : Type*} [CommRing K] (U : Submodule K (SF K)) (a : ℕ → ℕ) : Prop :=
  ∀ (W : Submodule K (SF K)), W ≤ U → ∀ d : ℕ, 1 ≤ d → Module.finrank K W = d →
    ∀ S : Finset ℕ, (∀ w ∈ W, SF.varSupp w ⊆ S) → a d ≤ S.card

private def powSpace {K : Type*} [CommRing K] (U : Submodule K (SF K)) : ℕ → Submodule K (SF K)
  | 0 => Submodule.span K {(1 : SF K)}
  | m + 1 => Submodule.span K { x : SF K | ∃ u ∈ U, ∃ v ∈ powSpace U m, x = u * v }

private theorem powSpace_mul_mem {K : Type*} [CommRing K] {U : Submodule K (SF K)} {m : ℕ}
    {u v : SF K} (hu : u ∈ U) (hv : v ∈ powSpace U m) : u * v ∈ powSpace U (m + 1) :=
  Submodule.subset_span ⟨u, hu, v, hv, rfl⟩

private theorem prod_pow_mem_powSpace {K : Type*} [CommRing K] {U : Submodule K (SF K)}
    {ι : Type*} (s : Finset ι) (u : ι → SF K) (hu : ∀ i ∈ s, u i ∈ U) (d : ι → ℕ) :
    (∏ i ∈ s, (u i) ^ (d i)) ∈ powSpace U (∑ i ∈ s, d i) := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty, powSpace]
      exact Submodule.subset_span (Set.mem_singleton 1)
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hrest := ih (fun i hi => hu i (Finset.mem_insert_of_mem hi))
      have haU : u a ∈ U := hu a (Finset.mem_insert_self a s)
      clear ih
      induction (d a) with
      | zero => simpa using hrest
      | succ k ihk =>
          rw [pow_succ', mul_assoc, Nat.succ_add]
          exact powSpace_mul_mem haU ihk

private theorem powSpace_two_mul_eq_span {K : Type*} [Field K] (h3 : (3 : K) = 0)
    {n : ℕ} {U : Submodule K (SF K)} (hU_hom : ∀ u ∈ U, SF.IsHomog 1 u)
    (u : Fin n → SF K) (hu_span : U = Submodule.span K (Set.range u)) :
    powSpace U (2 * n) = Submodule.span K {∏ i : Fin n, (u i) ^ 2} := by
  have hu_mem : ∀ i : Fin n, u i ∈ U := fun i =>
    hu_span ▸ Submodule.subset_span ⟨i, rfl⟩
  apply le_antisymm
  · -- Prove for every m that powSpace U m is contained in span of bounded-degree monomials
    have hgen : ∀ m : ℕ, powSpace U m ≤
        Submodule.span K { p : SF K | ∃ d : Fin n → ℕ,
          (∑ i : Fin n, d i) = m ∧ (∀ i : Fin n, d i ≤ 2) ∧ p = ∏ i : Fin n, (u i) ^ (d i) } := by
      intro m
      induction m with
      | zero =>
          simp only [powSpace, Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
          refine Submodule.subset_span ⟨fun _ => 0, by simp, fun _ => Nat.zero_le 2, by simp⟩
      | succ m ih =>
          simp only [powSpace, Submodule.span_le]
          rintro x ⟨w, hwU, v, hv, rfl⟩
          have hw' : w ∈ Submodule.span K (Set.range u) := hu_span ▸ hwU
          obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hw'
          have hv' := ih hv
          let S_m : Set (SF K) := { p : SF K | ∃ d : Fin n → ℕ,
            (∑ i : Fin n, d i) = m ∧ (∀ i : Fin n, d i ≤ 2) ∧ p = ∏ i : Fin n, (u i) ^ (d i) }
          let T_m : Submodule K (SF K) := Submodule.span K { p : SF K | ∃ d : Fin n → ℕ,
            (∑ i : Fin n, d i) = m + 1 ∧ (∀ i : Fin n, d i ≤ 2) ∧
              p = ∏ i : Fin n, (u i) ^ (d i) }
          change (∑ i : Fin n, c i • u i) * v ∈ T_m
          rw [Finset.sum_mul]
          refine Submodule.sum_mem T_m fun j _ => ?_
          rw [smul_mul_assoc]
          refine Submodule.smul_mem T_m (c j) ?_
          -- Show u j * v ∈ T_m for all v ∈ span S_m
          let mulUj : SF K →ₗ[K] SF K :=
            { toFun := fun z => u j * z
              map_add' := fun a b => mul_add (u j) a b
              map_smul' := fun r a => mul_smul_comm r (u j) a }
          have hmul_le : Submodule.span K S_m ≤ T_m.comap mulUj := by
            rw [Submodule.span_le]
            rintro p ⟨d, hsum, hle, rfl⟩
            change u j * ∏ i : Fin n, (u i) ^ (d i) ∈ T_m
            by_cases hdj : d j = 2
            · have hzero : u j * ∏ i : Fin n, (u i) ^ (d i) = 0 := by
                rw [← Finset.mul_prod_erase Finset.univ (fun i => (u i) ^ (d i))
                  (Finset.mem_univ j), hdj, ← mul_assoc, ← pow_succ']
                have hu3 : (u j) ^ 3 = 0 :=
                  SF.pow_three_eq_zero_of_isHomog_one h3 (hU_hom (u j) (hu_mem j))
                rw [hu3, zero_mul]
              rw [hzero]
              exact T_m.zero_mem
            · let d' : Fin n → ℕ := fun i => if i = j then d i + 1 else d i
              have hd'_sum : (∑ i : Fin n, d' i) = m + 1 := by
                rw [← Finset.add_sum_erase Finset.univ d' (Finset.mem_univ j),
                  ← Finset.add_sum_erase Finset.univ d (Finset.mem_univ j)] at *
                have hrest : (∑ i ∈ Finset.univ.erase j, d' i) =
                    ∑ i ∈ Finset.univ.erase j, d i := by
                  refine Finset.sum_congr rfl fun i hi => ?_
                  simp [d', Finset.ne_of_mem_erase hi]
                simp only [d', if_pos rfl, hrest]
                omega
              have hd'_le : ∀ i : Fin n, d' i ≤ 2 := by
                intro i
                by_cases hij : i = j
                · subst hij; have := hle i; simp [d']; omega
                · simp [d', hij]; exact hle i
              have hprod_eq : u j * ∏ i : Fin n, (u i) ^ (d i) =
                  ∏ i : Fin n, (u i) ^ (d' i) := by
                rw [← Finset.mul_prod_erase Finset.univ (fun i => (u i) ^ (d i))
                  (Finset.mem_univ j),
                  ← Finset.mul_prod_erase Finset.univ (fun i => (u i) ^ (d' i))
                  (Finset.mem_univ j)]
                rw [← mul_assoc]
                have h1 : u j * (u j) ^ (d j) = (u j) ^ (d' j) := by
                  simp [d', pow_succ']
                have h2 : (∏ i ∈ Finset.univ.erase j, (u i) ^ (d i)) =
                    ∏ i ∈ Finset.univ.erase j, (u i) ^ (d' i) := by
                  refine Finset.prod_congr rfl fun i hi => ?_
                  simp [d', Finset.ne_of_mem_erase hi]
                rw [h1, h2]
              exact Submodule.subset_span ⟨d', hd'_sum, hd'_le, hprod_eq⟩
          exact hmul_le hv'
    refine (hgen (2 * n)).trans ?_
    rw [Submodule.span_le]
    rintro p ⟨d, hsum, hle, rfl⟩
    have hd2 : ∀ i : Fin n, d i = 2 := by
      intro i₀
      by_contra hne
      have hlt : d i₀ < 2 := by have := hle i₀; omega
      have hsum_lt : (∑ i : Fin n, d i) < ∑ _ : Fin n, (2 : ℕ) :=
        Finset.sum_lt_sum (fun i _ => hle i) ⟨i₀, Finset.mem_univ i₀, hlt⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_lt
      omega
    have heq : (∏ i : Fin n, (u i) ^ (d i)) = ∏ i : Fin n, (u i) ^ 2 :=
      Finset.prod_congr rfl fun i _ => by rw [hd2 i]
    rw [heq]
    exact Submodule.subset_span (Set.mem_singleton _)
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    have hsum2 : (∑ _ : Fin n, (2 : ℕ)) = 2 * n := by
      simp [mul_comm]
    rw [← hsum2]
    exact prod_pow_mem_powSpace Finset.univ u (fun i _ => hu_mem i) (fun _ => 2)

private theorem mem_ideal_span_range_of_isHomog_zero {K : Type*} [Field K] {n : ℕ}
    {u : Fin n → SF K} (hu : ∀ i, SF.IsHomog 1 (u i)) {f : SF K}
    (hf0 : SF.IsHomog 0 f) (hmem : f ∈ Ideal.span (Set.range u)) : f = 0 := by
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hmem
  have h0 : SF.homogPart 0 f = 0 := by
    rw [← ha, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    exact SF.homogPart_mul_of_isHomog_lt (by omega) (a i) (hu i)
  rwa [SF.homogPart_eq_self hf0] at h0

private theorem mem_ideal_span_range_of_isHomog_succ {K : Type*} [Field K] {n k : ℕ}
    {u : Fin n → SF K} (hu : ∀ i, SF.IsHomog 1 (u i)) {f : SF K}
    (hf : SF.IsHomog (k + 1) f) (hmem : f ∈ Ideal.span (Set.range u)) :
    ∃ a : Fin n → SF K, (∀ i, SF.IsHomog k (a i)) ∧ f = ∑ i : Fin n, a i * u i := by
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hmem
  refine ⟨fun i => SF.homogPart k (a i), fun i => SF.isHomog_homogPart k (a i), ?_⟩
  have h1 : SF.homogPart (k + 1) f = ∑ i : Fin n, SF.homogPart k (a i) * u i := by
    rw [← ha, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa using SF.homogPart_mul_of_isHomog_le (by omega : 1 ≤ k + 1) (a i) (hu i)
  rwa [SF.homogPart_eq_self hf] at h1

private theorem mem_ideal_span_singleton_of_isHomog_lt {K : Type*} [Field K] {d r : ℕ}
    (hdr : d < r) {p f : SF K} (hp : SF.IsHomog r p) (hf : SF.IsHomog d f)
    (hmem : f ∈ Ideal.span ({p} : Set (SF K))) : f = 0 := by
  rw [Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨q, rfl⟩
  have h0 : SF.homogPart d (p * q) = 0 := by
    rw [mul_comm]
    exact SF.homogPart_mul_of_isHomog_lt hdr q hp
  rwa [SF.homogPart_eq_self hf] at h0

private theorem mem_ideal_span_singleton_of_isHomog_le {K : Type*} [Field K] {d r : ℕ}
    (hrd : r ≤ d) {p f : SF K} (hp : SF.IsHomog r p) (hf : SF.IsHomog d f)
    (hmem : f ∈ Ideal.span ({p} : Set (SF K))) :
    ∃ q : SF K, SF.IsHomog (d - r) q ∧ f = q * p := by
  rw [Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨q, rfl⟩
  refine ⟨SF.homogPart (d - r) q, SF.isHomog_homogPart (d - r) q, ?_⟩
  have h1 : SF.homogPart d (q * p) = SF.homogPart (d - r) q * p :=
    SF.homogPart_mul_of_isHomog_le hrd q hp
  rw [mul_comm] at hf ⊢
  rwa [SF.homogPart_eq_self hf] at h1

private theorem ideal_span_submodule_eq_span_range {K : Type*} [CommRing K] {n : ℕ}
    {U : Submodule K (SF K)} {u : Fin n → SF K}
    (hu : U = Submodule.span K (Set.range u)) :
    Ideal.span (U : Set (SF K)) = Ideal.span (Set.range u) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    intro x hx
    have hx' : x ∈ Submodule.span K (Set.range u) := hu ▸ hx
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx'
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · exact Ideal.span_mono (fun x hx => hu ▸ Submodule.subset_span hx)

private theorem ideal_span_singleton_submodule {K : Type*} [CommRing K] (p : SF K) :
    Ideal.span ((Submodule.span K {p} : Submodule K (SF K)) : Set (SF K)) =
      Ideal.span ({p} : Set (SF K)) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    intro x hx
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hx
    rcases hx with ⟨c, rfl⟩
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton p))
  · exact Ideal.span_mono (fun x hx => Submodule.subset_span hx)

private theorem ker_powSpace_iff_mul_eq_zero {K : Type*} [CommRing K]
    {P : Submodule K (SF K)} {p f : SF K} (hP : P = Submodule.span K {p}) :
    (∀ q ∈ P, f * q = 0) ↔ f * p = 0 := by
  constructor
  · intro h; exact h p (hP ▸ Submodule.subset_span (Set.mem_singleton p))
  · intro h q hq
    rw [hP, Submodule.mem_span_singleton] at hq
    rcases hq with ⟨c, rfl⟩
    rw [mul_smul_comm, h, smul_zero]

/-! ### Linear algebra helpers over an infinite field -/

private theorem exists_not_mem_finset_submodules {K V : Type*} [Field K] [Infinite K]
    [AddCommGroup V] [Module K V] (U : Submodule K V)
    (F : Finset (Submodule K V)) (hF : ∀ W ∈ F, ¬ U ≤ W) :
    ∃ v ∈ U, ∀ W ∈ F, v ∉ W := by
  induction F using Finset.induction_on with
  | empty => exact ⟨0, U.zero_mem, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | insert W₀ F hW₀ ih =>
      obtain ⟨x, hxU, hxF⟩ := ih (fun W hW => hF W (Finset.mem_insert_of_mem hW))
      by_cases hx0 : x ∉ W₀
      · refine ⟨x, hxU, fun W hW => ?_⟩
        rcases Finset.mem_insert.mp hW with rfl | hWF
        · exact hx0
        · exact hxF W hWF
      · push Not at hx0
        have hnotle : ¬ U ≤ W₀ := hF W₀ (Finset.mem_insert_self W₀ F)
        obtain ⟨y, hyU, hyW₀⟩ : ∃ y ∈ U, y ∉ W₀ := by
          by_contra hall; push Not at hall; exact hnotle hall
        -- For each W ∈ F, there is at most one c : K with x + c • y ∈ W
        have huniq : ∀ W ∈ F, ∀ c₁ c₂ : K,
            x + c₁ • y ∈ W → x + c₂ • y ∈ W → c₁ = c₂ := by
          intro W hWF c₁ c₂ h1 h2
          by_contra hne
          have hsub : (c₁ - c₂) • y ∈ W := by
            have := W.sub_mem h1 h2
            simpa [sub_smul] using this
          have hyW : y ∈ W := by
            have := W.smul_mem (c₁ - c₂)⁻¹ hsub
            rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
          have hxW : x ∈ W := by
            have := W.sub_mem h1 (W.smul_mem c₁ hyW)
            simpa using this
          exact hxF W hWF hxW
        let bad : Finset K := insert 0 (F.attach.biUnion fun W =>
          if h : ∃ c : K, x + c • y ∈ W.1 then {Classical.choose h} else ∅)
        obtain ⟨c, hc⟩ : ∃ c : K, c ∉ bad := Infinite.exists_notMem_finset bad
        refine ⟨x + c • y, U.add_mem hxU (U.smul_mem c hyU), fun W hW => ?_⟩
        rcases Finset.mem_insert.mp hW with rfl | hWF
        · intro hmem
          have hc0 : c ≠ 0 := fun h0 => hc (h0 ▸ Finset.mem_insert_self 0 _)
          have hcy : c • y ∈ W := by
            have := W.sub_mem hmem hx0
            simpa using this
          have hyW : y ∈ W := by
            have := W.smul_mem c⁻¹ hcy
            rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
          exact hyW₀ hyW
        · intro hmem
          have hex : ∃ c' : K, x + c' • y ∈ W := ⟨c, hmem⟩
          have hc_eq : c = Classical.choose hex :=
            huniq W hWF c (Classical.choose hex) hmem (Classical.choose_spec hex)
          apply hc
          refine Finset.mem_insert_of_mem ?_
          rw [Finset.mem_biUnion]
          refine ⟨⟨W, hWF⟩, Finset.mem_attach _ _, ?_⟩
          rw [dif_pos hex, Finset.mem_singleton]
          exact hc_eq

private theorem exists_subspace_finrank_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {U : Submodule K V} [Module.Finite K U] {d : ℕ} (hd : d ≤ Module.finrank K U) :
    ∃ W : Submodule K V, W ≤ U ∧ Module.finrank K W = d := by
  let b := Module.finBasisOfFinrankEq K U rfl
  let f : Fin d → V := fun i => (b (Fin.castLE hd i)).1
  have hli : LinearIndependent K f := by
    have h1 : LinearIndependent K (fun i : Fin d => b (Fin.castLE hd i)) :=
      b.linearIndependent.comp (Fin.castLE hd) (Fin.castLE_injective hd)
    exact h1.map' U.subtype (Submodule.ker_subtype U)
  refine ⟨Submodule.span K (Set.range f), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (b (Fin.castLE hd i)).2
  · rw [finrank_span_eq_card hli, Fintype.card_fin]

private theorem finrank_subspace_le_of_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {W U : Submodule K V} [Module.Finite K U] (hWU : W ≤ U) :
    Module.finrank K W ≤ Module.finrank K U := by
  have h1 : Module.finrank K (W.comap U.subtype) = Module.finrank K W := by
    let e : (W.comap U.subtype) ≃ₗ[K] W :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, hWU y.2⟩, y.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  rw [← h1]
  exact Submodule.finrank_le _

private theorem finite_of_le_finite {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {W U : Submodule K V} [Module.Finite K U] (hWU : W ≤ U) : Module.Finite K W := by
  let e : (W.comap U.subtype) ≃ₗ[K] W :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, hWU y.2⟩, y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Module.Finite.equiv e

private theorem exists_basis_split_var {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    {U : Submodule K (SF K)} [Module.Finite K U] (hdim : Module.finrank K U = n)
    (hU_hom : ∀ u ∈ U, SF.IsHomog 1 u)
    {x : ℕ} {w₀ : SF K} (hw₀ : w₀ ∈ U) (hx₀ : w₀.val {x} ≠ 0) :
    ∃ (u₁ : SF K) (us : Fin (n - 1) → SF K),
      u₁ + SF.var x ∈ U ∧
      SF.IsHomog 1 u₁ ∧
      SF.deriv x u₁ = 0 ∧
      (∀ i, us i ∈ U) ∧
      (∀ i, SF.IsHomog 1 (us i)) ∧
      (∀ i, SF.deriv x (us i) = 0) ∧
      LinearIndependent K (Fin.cons (u₁ + SF.var x) us) ∧
      U = Submodule.span K (Set.range (Fin.cons (u₁ + SF.var x) us)) := by
  let ℓ : U →ₗ[K] K :=
    { toFun := fun w => w.1.val {x}
      map_add' := fun a b => rfl
      map_smul' := fun c a => rfl }
  have hrange : LinearMap.range ℓ = ⊤ := by
    rw [eq_top_iff]
    intro c _
    refine ⟨(c * (w₀.val {x})⁻¹) • ⟨w₀, hw₀⟩, ?_⟩
    change ((c * (w₀.val {x})⁻¹) • w₀).val {x} = c
    rw [SF.smul_val, mul_assoc, inv_mul_cancel₀ hx₀, mul_one]
  have hker_dim : Module.finrank K (LinearMap.ker ℓ) = n - 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker ℓ
    rw [hrange, finrank_top, Module.finrank_self, hdim] at hrk
    omega
  let bker := Module.finBasisOfFinrankEq K (LinearMap.ker ℓ) hker_dim
  let us : Fin (n - 1) → SF K := fun i => (bker i).1.1
  let w₁ : SF K := (w₀.val {x})⁻¹ • w₀
  have hw₁U : w₁ ∈ U := U.smul_mem _ hw₀
  have hw₁_hom : SF.IsHomog 1 w₁ := hU_hom w₁ hw₁U
  have hw₁_x : w₁.val {x} = 1 := by simp [w₁, SF.smul_val, inv_mul_cancel₀ hx₀]
  let u₁ : SF K := SF.E x w₁
  have hu₁_add : u₁ + SF.var x = w₁ := by
    have hd : SF.deriv x w₁ = 1 := by rw [SF.deriv_of_isHomog_one x hw₁_hom, hw₁_x, one_smul]
    conv_rhs => rw [SF.eq_E_add_deriv_mul_var x w₁]
    rw [hd, one_mul]
  have hus_U : ∀ i, us i ∈ U := fun i => (bker i).1.2
  have hus_hom : ∀ i, SF.IsHomog 1 (us i) := fun i => hU_hom _ (hus_U i)
  have hus_x : ∀ i, (us i).val {x} = 0 := fun i => (bker i).2
  have hus_deriv : ∀ i, SF.deriv x (us i) = 0 := fun i => by
    rw [SF.deriv_of_isHomog_one x (hus_hom i), hus_x i, zero_smul]
  have hli : LinearIndependent K (Fin.cons (u₁ + SF.var x) us) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_succ] at hc
    simp only [Fin.cons_zero, Fin.cons_succ] at hc
    have hc0 : c 0 = 0 := by
      have hval := congrArg (fun g : SF K => g.val {x}) hc
      rw [SF.add_val, SF.smul_val, hu₁_add, hw₁_x, mul_one, SF.map_sum_val, SF.zero_val] at hval
      have hsum0 : (∑ i : Fin (n - 1), (c i.succ • us i).val {x}) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [SF.smul_val, hus_x i, mul_zero]
      rwa [hsum0, add_zero] at hval
    rw [hc0, zero_smul, zero_add] at hc
    have hker_eq : (∑ i : Fin (n - 1), c i.succ • bker i) = 0 := by
      ext1; ext1
      simpa [us] using hc
    have hcs := Fintype.linearIndependent_iff.mp bker.linearIndependent (fun i => c i.succ) hker_eq
    intro j
    refine Fin.cases hc0 hcs j
  have hspan : U = Submodule.span K (Set.range (Fin.cons (u₁ + SF.var x) us)) := by
    apply le_antisymm
    · intro w hwU
      let r : K := w.val {x}
      let w' : U := ⟨w - r • w₁, U.sub_mem hwU (U.smul_mem r hw₁U)⟩
      have hw'_ker : w' ∈ LinearMap.ker ℓ := by
        change (w - r • w₁).val {x} = 0
        rw [SF.sub_val, SF.smul_val, hw₁_x, mul_one, sub_self]
      have hrepr : w' = ∑ i : Fin (n - 1), (bker.repr ⟨w', hw'_ker⟩ i) • (bker i).1 := by
        have h1 := congrArg Subtype.val (bker.sum_repr ⟨w', hw'_ker⟩)
        rw [AddSubmonoidClass.coe_finset_sum] at h1
        exact h1.symm
      have hw_eq : w = r • (u₁ + SF.var x) +
          ∑ i : Fin (n - 1), (bker.repr ⟨w', hw'_ker⟩ i) • us i := by
        have hw'_val := congrArg Subtype.val hrepr
        simp only [w', AddSubmonoidClass.coe_finset_sum, SetLike.val_smul] at hw'_val
        rw [hu₁_add]
        exact eq_add_of_sub_eq' (by simpa [us] using hw'_val)
      rw [hw_eq]
      refine Submodule.add_mem _ (Submodule.smul_mem _ r (Submodule.subset_span ⟨0, rfl⟩)) ?_
      refine Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.succ, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine Fin.cases ?_ hus_U j
      rw [hu₁_add]; exact hw₁U
  exact ⟨u₁, us, hu₁_add ▸ hw₁U, SF.isHomog_E x hw₁_hom, SF.deriv_E_self x w₁,
    hus_U, hus_hom, hus_deriv, hli, hspan⟩

private theorem E_image_props {K : Type*} [Field K] {n : ℕ}
    {U : Submodule K (SF K)} [Module.Finite K U] (hdim : Module.finrank K U = n)
    (hU_hom : ∀ u ∈ U, SF.IsHomog 1 u)
    {a : ℕ → ℕ} (hmin : HasMinSupp U a) (ha1 : 2 ≤ a 1) (x : ℕ) :
    Set.InjOn (SF.E x) (U : Set (SF K)) ∧
    Module.Finite K (U.map (SF.E x)) ∧
    Module.finrank K (U.map (SF.E x)) = n ∧
    (∀ u ∈ U.map (SF.E x), SF.IsHomog 1 u) ∧
    HasMinSupp (U.map (SF.E x)) (fun i => a i - 1) := by
  have hinj_sub : Function.Injective ((SF.E x).comp U.subtype) := by
    rw [LinearMap.ker_eq_bot.symm, Submodule.eq_bot_iff]
    rintro ⟨w, hwU⟩ hw0
    change SF.E x w = 0 at hw0
    by_contra hne
    have hw_ne : w ≠ 0 := fun h => hne (Subtype.ext h)
    have hsupp_w : SF.varSupp w ⊆ {x} := by
      intro y hy
      rcases (SF.mem_varSupp_iff_of_isHomog_one (hU_hom w hwU)).mp hy with hne_y
      by_contra hyx
      have hxnot : x ∉ ({y} : Finset ℕ) := by simp [Ne.symm (Finset.mem_singleton.not.mp hyx)]
      have h0 := congrArg (fun g : SF K => g.val {y}) hw0
      rw [SF.E_val, if_neg hxnot, SF.zero_val] at h0
      exact hne_y h0
    have hle : Submodule.span K {w} ≤ U := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwU)
    have hfr : Module.finrank K (Submodule.span K {w}) = 1 := finrank_span_singleton hw_ne
    have hbound := hmin (Submodule.span K {w}) hle 1 (le_refl 1) hfr {x} (by
      intro z hz
      rw [Submodule.mem_span_singleton] at hz
      rcases hz with ⟨c, rfl⟩
      exact (SF.varSupp_smul_subset c w).trans hsupp_w)
    simp at hbound
    omega
  have hinj : Set.InjOn (SF.E x) (U : Set (SF K)) := fun u hu v hv heq =>
    congrArg Subtype.val (hinj_sub (a₁ := ⟨u, hu⟩) (a₂ := ⟨v, hv⟩) heq)
  have hrange_eq : LinearMap.range ((SF.E x).comp U.subtype) = U.map (SF.E x) := by
    ext y; simp [Submodule.mem_map]
  have hfin : Module.Finite K (U.map (SF.E x)) := by
    rw [← hrange_eq]; infer_instance
  have hdim_E : Module.finrank K (U.map (SF.E x)) = n := by
    rw [← hrange_eq, LinearMap.finrank_range_of_inj hinj_sub, hdim]
  have hhom_E : ∀ u ∈ U.map (SF.E x), SF.IsHomog 1 u := by
    rintro _ ⟨w, hwU, rfl⟩; exact SF.isHomog_E x (hU_hom w hwU)
  have hmin_E : HasMinSupp (U.map (SF.E x)) (fun i => a i - 1) := by
    intro W' hW' d hd1 hW'd S hW'S
    let W : Submodule K (SF K) := U ⊓ W'.comap (SF.E x)
    have hWU : W ≤ U := inf_le_left
    haveI : Module.Finite K W := finite_of_le_finite hWU
    have hmap_W : W.map (SF.E x) = W' := by
      ext y; constructor
      · rintro ⟨w, ⟨_, hw'⟩, rfl⟩; exact hw'
      · intro hy
        rcases hW' hy with ⟨w, hwU, rfl⟩
        exact ⟨w, ⟨hwU, hy⟩, rfl⟩
    have hinj_W : Function.Injective ((SF.E x).comp W.subtype) := by
      intro a b hab
      exact Subtype.ext (hinj (hWU a.2) (hWU b.2) hab)
    have hWd : Module.finrank K W = d := by
      have hrg : LinearMap.range ((SF.E x).comp W.subtype) = W' := by
        rw [← hmap_W]; ext y; simp [Submodule.mem_map]
      have hfr := LinearMap.finrank_range_of_inj hinj_W
      rw [hrg, hW'd] at hfr
      exact hfr.symm
    have hWS : ∀ w ∈ W, SF.varSupp w ⊆ insert x S := by
      intro w hwW y hy
      by_cases hyx : y = x
      · exact hyx ▸ Finset.mem_insert_self x S
      · refine Finset.mem_insert_of_mem (hW'S (SF.E x w) hwW.2 ?_)
        rw [SF.varSupp_E_of_isHomog_one x (hU_hom w hwW.1)]
        exact Finset.mem_erase.mpr ⟨hyx, hy⟩
    have hbound := hmin W hWU d hd1 hWd (insert x S) hWS
    have hcard_le : (insert x S).card ≤ S.card + 1 := Finset.card_insert_le x S
    dsimp only
    omega
  exact ⟨hinj, hfin, hdim_E, hhom_E, hmin_E⟩

/-! ### Lemma 6 (Subspace with shifted minimum support) -/

private theorem lemma_6 {K : Type*} [Field K] [Infinite K] {n : ℕ}
    {U : Submodule K (SF K)} [Module.Finite K U] (hdim : Module.finrank K U = n)
    (hU_hom : ∀ u ∈ U, SF.IsHomog 1 u)
    {a : ℕ → ℕ} (ha_mono : ∀ i j, i ≤ j → a i ≤ a j) (hmin : HasMinSupp U a) :
    ∀ k : ℕ, k ≤ n →
      ∃ Uk : Submodule K (SF K), Uk ≤ U ∧ Module.finrank K Uk = k ∧
        HasMinSupp Uk (fun h => a (n - k + h)) := by
  -- Compute a finite superset of all variable supports in U
  let bU := Module.finBasisOfFinrankEq K U hdim
  let suppU : Finset ℕ := Finset.univ.biUnion (fun i : Fin n => SF.varSupp (bU i).1)
  have hsuppU : ∀ u ∈ U, SF.varSupp u ⊆ suppU := by
    intro u hu
    have hrepr : u = ∑ i : Fin n, (bU.repr ⟨u, hu⟩ i) • (bU i).1 := by
      have h1 := congrArg Subtype.val (bU.sum_repr ⟨u, hu⟩)
      rw [AddSubmonoidClass.coe_finset_sum] at h1
      exact h1.symm
    rw [hrepr]
    refine (SF.varSupp_sum_subset _ _).trans ?_
    refine Finset.biUnion_subset.mpr fun i _ => ?_
    exact (SF.varSupp_smul_subset _ _).trans
      (Finset.subset_biUnion_of_mem (fun j : Fin n => SF.varSupp (bU j).1) (Finset.mem_univ i))
  intro k
  induction k with
  | zero =>
      intro _
      refine ⟨⊥, bot_le, finrank_bot K (SF K), ?_⟩
      intro W hW d hd1 hWd
      have hWbot : W = ⊥ := le_bot_iff.mp hW
      rw [hWbot, finrank_bot] at hWd
      omega
  | succ k ih =>
      intro hkn
      obtain ⟨Uk, hUkU, hUk_dim, hUk_min⟩ := ih (Nat.le_of_succ_le hkn)
      haveI : Module.Finite K Uk := finite_of_le_finite hUkU
      let badSets : Finset (Finset ℕ) := suppU.powerset.filter (fun S => S.card < a (n - k))
      let VS : Finset ℕ → Submodule K (SF K) := fun S =>
        { carrier := { v : SF K | v ∈ U ∧ ∃ u ∈ Uk, SF.varSupp (v + u) ⊆ S }
          add_mem' := by
            rintro v₁ v₂ ⟨hv₁, u₁, hu₁, hS₁⟩ ⟨hv₂, u₂, hu₂, hS₂⟩
            refine ⟨U.add_mem hv₁ hv₂, u₁ + u₂, Uk.add_mem hu₁ hu₂, ?_⟩
            have heq : (v₁ + v₂) + (u₁ + u₂) = (v₁ + u₁) + (v₂ + u₂) := by abel
            rw [heq]
            exact (SF.varSupp_add_subset _ _).trans (Finset.union_subset hS₁ hS₂)
          zero_mem' := ⟨U.zero_mem, 0, Uk.zero_mem, by simp [SF.varSupp_zero]⟩
          smul_mem' := by
            rintro c v ⟨hv, u, hu, hS⟩
            refine ⟨U.smul_mem c hv, c • u, Uk.smul_mem c hu, ?_⟩
            rw [← smul_add]
            exact (SF.varSupp_smul_subset c _).trans hS }
      have hUk_proper : ¬ U ≤ Uk := by
        intro hle
        have hge := finrank_subspace_le_of_le hle
        omega
      have hVS_proper : ∀ S ∈ badSets, ¬ U ≤ VS S := by
        intro S hS hle
        have hScard : S.card < a (n - k) := (Finset.mem_filter.mp hS).2
        -- Choose a complement C of Uk inside U
        let Uk_sub : Submodule K U := Uk.comap U.subtype
        obtain ⟨C_sub, hcompl⟩ := Submodule.exists_isCompl Uk_sub
        have hUk_sub_dim : Module.finrank K Uk_sub = k := by
          let e : Uk_sub ≃ₗ[K] Uk :=
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun y => ⟨⟨y.1, hUkU y.2⟩, y.2⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [e.finrank_eq, hUk_dim]
        have hC_dim : Module.finrank K C_sub = n - k := by
          have hsum := Submodule.finrank_sup_add_finrank_inf_eq Uk_sub C_sub
          rw [hcompl.codisjoint.eq_top, hcompl.disjoint.eq_bot, finrank_top, finrank_bot,
            add_zero, hdim, hUk_sub_dim] at hsum
          omega
        let bC := Module.finBasisOfFinrankEq K C_sub hC_dim
        have hex_u : ∀ i : Fin (n - k), ∃ u ∈ Uk, SF.varSupp ((bC i).1.1 + u) ⊆ S := fun i =>
          (hle (bC i).1.2).2
        let uChoice : Fin (n - k) → SF K := fun i => Classical.choose (hex_u i)
        have huChoice_mem : ∀ i, uChoice i ∈ Uk := fun i => (Classical.choose_spec (hex_u i)).1
        have huChoice_supp : ∀ i, SF.varSupp ((bC i).1.1 + uChoice i) ⊆ S :=
          fun i => (Classical.choose_spec (hex_u i)).2
        let wVec : Fin (n - k) → SF K := fun i => (bC i).1.1 + uChoice i
        have hwVec_li : LinearIndependent K wVec := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          have hsum_eq : (∑ i : Fin (n - k), c i • (bC i).1.1) =
              -(∑ i : Fin (n - k), c i • uChoice i) := by
            have : (∑ i : Fin (n - k), c i • (bC i).1.1) +
                (∑ i : Fin (n - k), c i • uChoice i) = 0 := by
              rw [← Finset.sum_add_distrib]
              simpa [wVec, smul_add] using hc
            exact eq_neg_of_add_eq_zero_left this
          let xU : U := ∑ i : Fin (n - k), c i • (bC i).1
          have hxC : xU ∈ C_sub := Submodule.sum_mem C_sub fun i _ =>
            C_sub.smul_mem (c i) (bC i).2
          have hxUk : xU ∈ Uk_sub := by
            change xU.1 ∈ Uk
            have hxU_val : xU.1 = ∑ i : Fin (n - k), c i • (bC i).1.1 := by
              simp [xU]
            rw [hxU_val, hsum_eq]
            exact Uk.neg_mem (Submodule.sum_mem Uk fun i _ => Uk.smul_mem (c i) (huChoice_mem i))
          have hx0 : xU = 0 := by
            have hmem : xU ∈ Uk_sub ⊓ C_sub := ⟨hxUk, hxC⟩
            rwa [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hmem
          have hcomb0 : (∑ i : Fin (n - k), c i • bC i) = 0 := by
            ext1; simpa [xU] using hx0
          exact Fintype.linearIndependent_iff.mp bC.linearIndependent c hcomb0
        let W : Submodule K (SF K) := Submodule.span K (Set.range wVec)
        have hWU : W ≤ U := by
          rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          exact U.add_mem (bC i).1.2 (hUkU (huChoice_mem i))
        have hW_dim : Module.finrank K W = n - k := by
          rw [finrank_span_eq_card hwVec_li, Fintype.card_fin]
        have hW_supp : ∀ w ∈ W, SF.varSupp w ⊆ S := by
          intro w hw
          obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hw
          refine (SF.varSupp_sum_subset _ _).trans ?_
          refine Finset.biUnion_subset.mpr fun i _ =>
            (SF.varSupp_smul_subset (c i) _).trans (huChoice_supp i)
        have hbound := hmin W hWU (n - k) (by omega) hW_dim S hW_supp
        omega
      let F : Finset (Submodule K (SF K)) := insert Uk (badSets.image VS)
      have hF : ∀ W ∈ F, ¬ U ≤ W := by
        intro W hW
        rcases Finset.mem_insert.mp hW with rfl | hmem
        · exact hUk_proper
        · rcases Finset.mem_image.mp hmem with ⟨S, hS, rfl⟩
          exact hVS_proper S hS
      obtain ⟨v, hvU, hvF⟩ := exists_not_mem_finset_submodules U F hF
      have hv_not_Uk : v ∉ Uk := hvF Uk (Finset.mem_insert_self Uk _)
      let Usucc : Submodule K (SF K) := Uk ⊔ Submodule.span K {v}
      have hUsucc_le : Usucc ≤ U := sup_le hUkU (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvU))
      haveI : Module.Finite K Usucc := finite_of_le_finite hUsucc_le
      have hUsucc_dim : Module.finrank K Usucc = k + 1 := by
        -- Compute finrank inside U
        let Uk_sub : Submodule K U := Uk.comap U.subtype
        let vU : U := ⟨v, hvU⟩
        have hvU_not : vU ∉ Uk_sub := hv_not_Uk
        have hfr_sub := Submodule.finrank_sup_span_singleton hvU_not
        have hUk_sub_dim : Module.finrank K Uk_sub = k := by
          let e : Uk_sub ≃ₗ[K] Uk :=
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun y => ⟨⟨y.1, hUkU y.2⟩, y.2⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [e.finrank_eq, hUk_dim]
        have heq_sup : (Uk_sub ⊔ Submodule.span K {vU}) = Usucc.comap U.subtype := by
          ext ⟨x, hxU⟩
          simp only [Submodule.mem_sup, Submodule.mem_comap, Submodule.subtype_apply,
            Submodule.mem_span_singleton, Usucc, Uk_sub, vU]
          constructor
          · rintro ⟨⟨a, haU⟩, haUk, ⟨b, hbU⟩, ⟨c, hc⟩, hab⟩
            refine ⟨a, haUk, b, ⟨c, congrArg Subtype.val hc⟩, congrArg Subtype.val hab⟩
          · rintro ⟨a, haUk, b, ⟨c, rfl⟩, rfl⟩
            exact ⟨⟨a, hUkU haUk⟩, haUk, ⟨c • v, U.smul_mem c hvU⟩, ⟨c, rfl⟩, rfl⟩
        have hUsucc_sub_dim : Module.finrank K (Usucc.comap U.subtype) = Module.finrank K Usucc := by
          let e : Usucc.comap U.subtype ≃ₗ[K] Usucc :=
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun y => ⟨⟨y.1, hUsucc_le y.2⟩, y.2⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact e.finrank_eq
        rw [← hUsucc_sub_dim, ← heq_sup, hfr_sub, hUk_sub_dim]
      refine ⟨Usucc, hUsucc_le, hUsucc_dim, ?_⟩
      intro H hHUsucc h hh1 hHdim S hHS
      by_cases hh_one : h = 1
      · subst hh_one
        haveI : Module.Finite K H := finite_of_le_finite (hHUsucc.trans hUsucc_le)
        have hH_ne : H ≠ ⊥ := by
          intro hbot; rw [hbot, finrank_bot] at hHdim; omega
        obtain ⟨w, hwH, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hH_ne
        have hwUsucc : w ∈ Usucc := hHUsucc hwH
        by_cases hwUk : w ∈ Uk
        · have hle : Submodule.span K {w} ≤ Uk :=
            Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwUk)
          have hfr : Module.finrank K (Submodule.span K {w}) = 1 := finrank_span_singleton hw0
          have hbound := hUk_min (Submodule.span K {w}) hle 1 (le_refl 1) hfr S (by
            intro z hz
            rw [Submodule.mem_span_singleton] at hz
            rcases hz with ⟨c, rfl⟩
            exact (SF.varSupp_smul_subset c w).trans (hHS w hwH))
          exact (ha_mono (n - (k + 1) + 1) (n - k + 1) (by omega)).trans hbound
        · rw [Submodule.mem_sup] at hwUsucc
          rcases hwUsucc with ⟨u, huUk, _, hvspan, rfl⟩
          rw [Submodule.mem_span_singleton] at hvspan
          rcases hvspan with ⟨c, rfl⟩
          have hc0 : c ≠ 0 := by
            rintro rfl; simp [huUk] at hwUk
          by_contra hlt
          push Not at hlt
          have hlt' : S.card < a (n - k) := by
            have : n - (k + 1) + 1 = n - k := by omega
            rwa [this] at hlt
          let S' : Finset ℕ := S ∩ suppU
          have hS'_mem : S' ∈ badSets := by
            rw [Finset.mem_filter, Finset.mem_powerset]
            exact ⟨Finset.inter_subset_right, lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_left) hlt'⟩
          have hv_in_VS : v ∈ VS S' := by
            refine ⟨hvU, c⁻¹ • u, Uk.smul_mem c⁻¹ huUk, ?_⟩
            have heq : v + c⁻¹ • u = c⁻¹ • (u + c • v) := by
              rw [smul_add, smul_smul, inv_mul_cancel₀ hc0, one_smul, add_comm]
            rw [heq, SF.varSupp_smul_eq (inv_ne_zero hc0)]
            exact Finset.subset_inter (hHS _ hwH) (hsuppU _ (hUsucc_le (hHUsucc hwH)))
          exact hvF (VS S') (Finset.mem_insert_of_mem (Finset.mem_image_of_mem VS hS'_mem)) hv_in_VS
      · -- h >= 2: intersect H with Uk
        have hh2 : 2 ≤ h := by omega
        haveI : Module.Finite K H := finite_of_le_finite (hHUsucc.trans hUsucc_le)
        have hinf_dim : h - 1 ≤ Module.finrank K (H ⊓ Uk : Submodule K (SF K)) := by
          have hsum := Submodule.finrank_sup_add_finrank_inf_eq H Uk
          have hsup_le : H ⊔ Uk ≤ Usucc := sup_le hHUsucc le_sup_left
          have hsup_dim : Module.finrank K (H ⊔ Uk : Submodule K (SF K)) ≤ k + 1 := by
            rw [← hUsucc_dim]; exact finrank_subspace_le_of_le hsup_le
          omega
        haveI : Module.Finite K (H ⊓ Uk : Submodule K (SF K)) :=
          finite_of_le_finite (inf_le_right.trans hUkU)
        obtain ⟨H', hH'le, hH'dim⟩ := exists_subspace_finrank_eq hinf_dim
        have hH'Uk : H' ≤ Uk := hH'le.trans inf_le_right
        have hH'H : H' ≤ H := hH'le.trans inf_le_left
        have hbound := hUk_min H' hH'Uk (h - 1) (by omega) hH'dim S
          (fun w hw => hHS w (hH'H hw))
        have hidx : n - (k + 1) + h = n - k + (h - 1) := by omega
        dsimp only at hbound ⊢
        rwa [hidx]

/-! ## Section 5: Theorem 7 (Main Mutual Induction) -/

private def PropA {K : Type*} [Field K] (m k : ℕ) : Prop :=
  ∀ (U : Submodule K (SF K)), Module.Finite K U → Module.finrank K U = m + 1 →
    (∀ u ∈ U, SF.IsHomog 1 u) →
    HasMinSupp U (fun i => 4 * i - 2 + 2 * k) →
    ∀ f : SF K, SF.IsHomog k f →
      (∀ p ∈ powSpace U (2 * (m + 1)), f * p = 0) →
      f ∈ Ideal.span (U : Set (SF K))

private def PropB {K : Type*} [Field K] (m k : ℕ) : Prop :=
  ∀ (U : Submodule K (SF K)), Module.Finite K U → Module.finrank K U = m + 1 →
    (∀ u ∈ U, SF.IsHomog 1 u) →
    HasMinSupp U (fun i => 4 * i - 3 + 2 * k) →
    ∀ f : SF K, SF.IsHomog (2 * m + k) f →
      (∀ u ∈ U, f * u = 0) →
      f ∈ Ideal.span (powSpace U (2 * (m + 1)) : Set (SF K))

private theorem thm7_base {K : Type*} [Field K] (h3 : (3 : K) = 0) (h2 : (2 : K) ≠ 0) :
    ∀ k : ℕ, PropB (K := K) 0 k ∧ PropA (K := K) 0 k := by
  intro k
  obtain ⟨h5_1, h5_2⟩ := thm5_aux h3 h2 k
  constructor
  · intro U hU_fin hdim hU_hom hmin f hf hfu
    haveI := hU_fin
    let b := Module.finBasisOfFinrankEq K U hdim
    let u : SF K := (b 0).1
    have huU : u ∈ U := (b 0).2
    have hu_hom : SF.IsHomog 1 u := hU_hom u huU
    have hw_repr : ∀ w ∈ U, ∃ c : K, w = c • u := by
      intro w hw
      refine ⟨b.repr ⟨w, hw⟩ 0, ?_⟩
      have h1 := congrArg Subtype.val (b.sum_repr ⟨w, hw⟩)
      rw [Fin.sum_univ_one] at h1
      exact h1.symm
    have hU_span : U = Submodule.span K (Set.range fun _ : Fin 1 => u) := by
      apply le_antisymm
      · intro w hw
        rcases hw_repr w hw with ⟨c, rfl⟩
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨(0 : Fin 1), rfl⟩)
      · rw [Submodule.span_le]; rintro _ ⟨_, rfl⟩; exact huU
    have hpow : powSpace U (2 * 1) = Submodule.span K {u ^ 2} := by
      have h1 := powSpace_two_mul_eq_span h3 hU_hom (fun _ : Fin 1 => u) hU_span
      have hprod : (∏ _ : Fin 1, u ^ 2) = u ^ 2 := Fin.prod_univ_one (fun _ : Fin 1 => u ^ 2)
      rwa [hprod] at h1
    rw [hpow, ideal_span_singleton_submodule]
    have hsupp : 2 * k + 1 ≤ (SF.varSupp u).card := by
      have hbound := hmin U le_rfl 1 (le_refl 1) hdim (SF.varSupp u) (by
        intro w hw
        rcases hw_repr w hw with ⟨c, rfl⟩
        exact SF.varSupp_smul_subset c u)
      dsimp only at hbound
      omega
    have hf' : SF.IsHomog k f := by
      have hdeg : 2 * 0 + k = k := by omega
      rwa [hdeg] at hf
    exact h5_1 u hu_hom hsupp f hf' (hfu u huU)
  · intro U hU_fin hdim hU_hom hmin f hf hfp
    haveI := hU_fin
    let b := Module.finBasisOfFinrankEq K U hdim
    let u : SF K := (b 0).1
    have huU : u ∈ U := (b 0).2
    have hu_hom : SF.IsHomog 1 u := hU_hom u huU
    have hw_repr : ∀ w ∈ U, ∃ c : K, w = c • u := by
      intro w hw
      refine ⟨b.repr ⟨w, hw⟩ 0, ?_⟩
      have h1 := congrArg Subtype.val (b.sum_repr ⟨w, hw⟩)
      rw [Fin.sum_univ_one] at h1
      exact h1.symm
    have hU_span : U = Submodule.span K (Set.range fun _ : Fin 1 => u) := by
      apply le_antisymm
      · intro w hw
        rcases hw_repr w hw with ⟨c, rfl⟩
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨(0 : Fin 1), rfl⟩)
      · rw [Submodule.span_le]; rintro _ ⟨_, rfl⟩; exact huU
    have hpow : powSpace U (2 * 1) = Submodule.span K {u ^ 2} := by
      have h1 := powSpace_two_mul_eq_span h3 hU_hom (fun _ : Fin 1 => u) hU_span
      have hprod : (∏ _ : Fin 1, u ^ 2) = u ^ 2 := Fin.prod_univ_one (fun _ : Fin 1 => u ^ 2)
      rwa [hprod] at h1
    have hfu2 : f * u ^ 2 = 0 := (ker_powSpace_iff_mul_eq_zero hpow).mp hfp
    have hsupp : 2 * k + 2 ≤ (SF.varSupp u).card := by
      have hbound := hmin U le_rfl 1 (le_refl 1) hdim (SF.varSupp u) (by
        intro w hw
        rcases hw_repr w hw with ⟨c, rfl⟩
        exact SF.varSupp_smul_subset c u)
      dsimp only at hbound
      omega
    rw [ideal_span_submodule_eq_span_range hU_span]
    have hrange_eq : Set.range (fun _ : Fin 1 => u) = {u} := by
      ext y; simp [eq_comm]
    rw [hrange_eq]
    exact h5_2 u hu_hom hsupp f hf hfu2

private theorem thm7_propB_step {K : Type*} [Field K] [Infinite K] (h3 : (3 : K) = 0)
    (m k : ℕ) (hprev : ∀ k', PropB (K := K) m k' ∧ PropA (K := K) m k')
    (hAk : k = 0 ∨ PropA (K := K) (m + 1) (k - 1)) :
    PropB (K := K) (m + 1) k := by
  intro U hU_fin hU_dim hU_hom hU_min f hf hfu
  haveI := hU_fin
  -- Step 1: Apply Lemma 6 to obtain V <= U of dimension m + 1
  have ha_mono : ∀ i j, i ≤ j → 4 * i - 3 + 2 * k ≤ 4 * j - 3 + 2 * k := by
    intro i j hij; omega
  obtain ⟨V, hVU, hV_dim, hV_min_raw⟩ :=
    lemma_6 hU_dim hU_hom ha_mono hU_min (m + 1) (by omega)
  have hV_fin : Module.Finite K V := finite_of_le_finite hVU
  haveI := hV_fin
  have hV_hom : ∀ u ∈ V, SF.IsHomog 1 u := fun u hu => hU_hom u (hVU hu)
  have hV_min : HasMinSupp V (fun i => 4 * i + 1 + 2 * k) := by
    intro W hW d hd1 hWd S hWS
    have hb := hV_min_raw W hW d hd1 hWd S hWS
    dsimp only at hb ⊢
    omega
  -- Step 2: Pick x in supp(V) and basis {u1 + x, u2, ..., u_{m+1}} of V, plus u_n in U \ V
  have hV_ne : V ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hV_dim; omega
  obtain ⟨w₀, hw₀V, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_ne
  have hw₀_supp_ne : (SF.varSupp w₀).Nonempty := by
    have hle : Submodule.span K {w₀} ≤ V :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw₀V)
    have hbound := hV_min (Submodule.span K {w₀}) hle 1 (le_refl 1)
      (finrank_span_singleton hw₀_ne) (SF.varSupp w₀) (by
        intro z hz
        rw [Submodule.mem_span_singleton] at hz
        rcases hz with ⟨c, rfl⟩
        exact SF.varSupp_smul_subset c w₀)
    dsimp only at hbound
    exact Finset.card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hw₀_supp_ne
  have hx₀ : w₀.val {x} ≠ 0 := (SF.mem_varSupp_iff_of_isHomog_one (hV_hom w₀ hw₀V)).mp hx
  obtain ⟨u₁, us, hu₁x_V, hu₁_hom, hu₁_deriv, hus_V, hus_hom, hus_deriv, hV_li, hV_span⟩ :=
    exists_basis_split_var (Nat.succ_pos m) hV_dim hV_hom hw₀V hx₀
  have hV_ne_U : ¬ U ≤ V := by
    intro hle; have := finrank_subspace_le_of_le hle; omega
  obtain ⟨wn, hwnU, hwnV⟩ : ∃ w ∈ U, w ∉ V := by
    by_contra hall; push Not at hall; exact hV_ne_U hall
  let un : SF K := wn - (wn.val {x}) • (u₁ + SF.var x)
  have hunU : un ∈ U := U.sub_mem hwnU (U.smul_mem _ (hVU hu₁x_V))
  have hunV : un ∉ V := by
    intro hmem
    have : wn = un + (wn.val {x}) • (u₁ + SF.var x) := by simp [un]
    exact hwnV (this ▸ V.add_mem hmem (V.smul_mem _ hu₁x_V))
  have hun_hom : SF.IsHomog 1 un := hU_hom un hunU
  have hun_x : un.val {x} = 0 := by
    have hu₁_x : u₁.val {x} = 0 := by
      have h0 := congrArg (fun g : SF K => g.val ∅) hu₁_deriv
      rw [SF.deriv_val, SF.zero_val] at h0; simpa using h0
    simp only [un, SF.sub_val, SF.smul_val, SF.add_val, hu₁_x, zero_add]
    have hvx : (SF.var x : SF K).val {x} = 1 := by
      change (SF.monom {x} (1 : K)).val {x} = 1; simp [SF.monom_val]
    rw [hvx, mul_one, sub_self]
  have hun_deriv : SF.deriv x un = 0 := by
    rw [SF.deriv_of_isHomog_one x hun_hom, hun_x, zero_smul]
  -- Define basis of V (indexed by Fin (m + 1)) and basis of U (indexed by Fin (m + 2))
  let vBas : Fin (m + 1) → SF K := Fin.cons (u₁ + SF.var x) us
  let uBas : Fin (m + 2) → SF K := Fin.cons un vBas
  have hU_li : LinearIndependent K uBas := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_succ] at hc
    simp only [uBas, Fin.cons_zero, Fin.cons_succ] at hc
    have hc0 : c 0 = 0 := by
      by_contra hne
      have hun_eq : un = -((c 0)⁻¹ • ∑ i : Fin (m + 1), c i.succ • vBas i) := by
        have h1 : c 0 • un = -(∑ i : Fin (m + 1), c i.succ • vBas i) :=
          eq_neg_of_add_eq_zero_left hc
        have h2 := congrArg (fun z : SF K => (c 0)⁻¹ • z) h1
        simpa [smul_smul, inv_mul_cancel₀ hne, smul_neg] using h2
      have hmemV : un ∈ V := by
        rw [hun_eq, hV_span]
        refine Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
      exact hunV hmemV
    rw [hc0, zero_smul, zero_add] at hc
    have hrest := Fintype.linearIndependent_iff.mp hV_li (fun i => c i.succ) hc
    exact Fin.cases hc0 hrest
  have hU_span : U = Submodule.span K (Set.range uBas) := by
    have hle : Submodule.span K (Set.range uBas) ≤ U := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine Fin.cases hunU (fun j => hVU (hV_span ▸ Submodule.subset_span ⟨j, rfl⟩)) i
    have hfr : Module.finrank K (Submodule.span K (Set.range uBas)) = m + 2 := by
      rw [finrank_span_eq_card hU_li, Fintype.card_fin]
    exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hfr, hU_dim])).symm
  -- Shorthand for the squared products
  let P_us : SF K := ∏ i : Fin m, (us i) ^ 2
  have hP_us_deriv : SF.deriv x P_us = 0 := by
    rw [SF.deriv_finset_prod]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [SF.deriv_sq, hus_deriv i, mul_zero, zero_mul, zero_mul]
  let P_V : SF K := (u₁ + SF.var x) ^ 2 * P_us
  have hP_V_eq : (∏ i : Fin (m + 1), (vBas i) ^ 2) = P_V := by
    rw [Fin.prod_univ_succ]; rfl
  have hpowV : powSpace V (2 * (m + 1)) = Submodule.span K {P_V} := by
    rw [← hP_V_eq]; exact powSpace_two_mul_eq_span h3 hV_hom vBas hV_span
  let P_U : SF K := un ^ 2 * P_V
  have hP_U_eq : (∏ i : Fin (m + 2), (uBas i) ^ 2) = P_U := by
    dsimp only [uBas, P_U]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hP_V_eq]
  have hpowU : powSpace U (2 * (m + 2)) = Submodule.span K {P_U} := by
    rw [← hP_U_eq]; exact powSpace_two_mul_eq_span h3 hU_hom uBas hU_span
  have hP_V_hom : SF.IsHomog (2 * (m + 1)) P_V := by
    rw [← hP_V_eq]
    have h1 := SF.isHomog_prod (Finset.univ : Finset (Fin (m + 1))) (fun i => (vBas i) ^ 2)
      (fun i _ => SF.isHomog_pow (hV_hom _ (hV_span ▸ Submodule.subset_span ⟨i, rfl⟩)) 2)
    have hdeg : (Finset.univ : Finset (Fin (m + 1))).card * (1 * 2) = 2 * (m + 1) := by
      simp [mul_comm]
    rwa [hdeg] at h1
  -- Step 3: Apply B(m, k + 2) to V
  have hV_min_B : HasMinSupp V (fun i => 4 * i - 3 + 2 * (k + 2)) := by
    intro W hW d hd1 hWd S hWS
    have hb := hV_min W hW d hd1 hWd S hWS
    dsimp only at hb ⊢; omega
  have hf_V : f ∈ Ideal.span (powSpace V (2 * (m + 1)) : Set (SF K)) :=
    (hprev (k + 2)).1 V hV_fin hV_dim hV_hom hV_min_B f
      (by
        have hdeg : 2 * (m + 1) + k = 2 * m + (k + 2) := by omega
        rwa [← hdeg])
      (fun u hu => hfu u (hVU hu))
  rw [hpowV, ideal_span_singleton_submodule] at hf_V
  obtain ⟨g₀, hg₀_hom, hf_g₀⟩ :=
    mem_ideal_span_singleton_of_isHomog_le (by omega : 2 * (m + 1) ≤ 2 * (m + 1) + k)
      hP_V_hom hf hf_V
  have hg₀_hom' : SF.IsHomog k g₀ := by
    have : 2 * (m + 1) + k - 2 * (m + 1) = k := by omega
    rwa [this] at hg₀_hom
  -- Replace g0 by g = remOne u1 x g0 so that deriv x g = 0
  let g : SF K := SF.remOne u₁ x g₀
  have hg_hom : SF.IsHomog k g := SF.isHomog_remOne x hu₁_hom hg₀_hom'
  have hg_deriv : SF.deriv x g = 0 := SF.deriv_remOne hu₁_deriv g₀
  have hf_eq1 : f = g * P_V := by
    have hdiff : (g₀ - g) * (u₁ + SF.var x) ^ 2 = 0 := by
      rw [SF.sub_remOne, mul_assoc, ← pow_succ']
      have hu3 : (u₁ + SF.var x) ^ 3 = 0 :=
        SF.pow_three_eq_zero_of_isHomog_one h3 (hV_hom _ hu₁x_V)
      rw [hu3, mul_zero]
    calc f = g₀ * P_V := hf_g₀
      _ = g * P_V + ((g₀ - g) * (u₁ + SF.var x) ^ 2) * P_us := by simp [P_V]; ring
      _ = g * P_V := by rw [hdiff, zero_mul, add_zero]
  -- Step 4: Apply A(m, k + 1) to V on g * un
  have hgun_ker : ∀ p ∈ powSpace V (2 * (m + 1)), (g * un) * p = 0 := by
    rw [ker_powSpace_iff_mul_eq_zero hpowV]
    calc (g * un) * P_V = (g * P_V) * un := by ring
      _ = f * un := by rw [hf_eq1]
      _ = 0 := hfu un hunU
  have hV_min_A : HasMinSupp V (fun i => 4 * i - 2 + 2 * (k + 1)) := by
    intro W hW d hd1 hWd S hWS
    have hb := hV_min W hW d hd1 hWd S hWS
    dsimp only at hb ⊢; omega
  have hgun_mem : g * un ∈ Ideal.span (V : Set (SF K)) :=
    (hprev (k + 1)).2 V hV_fin hV_dim hV_hom hV_min_A (g * un)
      (SF.isHomog_mul hg_hom hun_hom) hgun_ker
  rw [ideal_span_submodule_eq_span_range hV_span] at hgun_mem
  obtain ⟨aVec, haVec_hom, hgun_eq⟩ := mem_ideal_span_range_of_isHomog_succ
    (fun i => hV_hom _ (hV_span ▸ Submodule.subset_span ⟨i, rfl⟩))
    (SF.isHomog_mul hg_hom hun_hom) hgun_mem
  -- Step 5: Split on k = 0 vs k = k' + 1
  cases k with
  | zero =>
      -- Every coefficient is a scalar in K, contradicting linear independence of uBas
      have hg_scalar : g = g.val ∅ • (1 : SF K) := SF.eq_smul_one_of_isHomog_zero hg_hom
      have ha_scalar : ∀ i, aVec i = (aVec i).val ∅ • (1 : SF K) :=
        fun i => SF.eq_smul_one_of_isHomog_zero (haVec_hom i)
      let coeffs : Fin (m + 2) → K := Fin.cons (g.val ∅) (fun i => -((aVec i).val ∅))
      have hlin0 : (∑ j : Fin (m + 2), coeffs j • uBas j) = 0 := by
        rw [Fin.sum_univ_succ]
        simp only [coeffs, uBas, Fin.cons_zero, Fin.cons_succ, neg_smul, Finset.sum_neg_distrib]
        have h1 : g.val ∅ • un = g * un := by
          conv_rhs => rw [hg_scalar]
          rw [smul_mul_assoc, one_mul]
        have h2 : (∑ i : Fin (m + 1), (aVec i).val ∅ • vBas i) = ∑ i, aVec i * vBas i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_rhs => rw [ha_scalar i]
          rw [smul_mul_assoc, one_mul]
        rw [h1, h2, hgun_eq, add_neg_cancel]
      have hg0_val : g.val ∅ = 0 :=
        Fintype.linearIndependent_iff.mp hU_li coeffs hlin0 0
      have hg0 : g = 0 := by rw [hg_scalar, hg0_val, zero_smul]
      rw [hf_eq1, hg0, zero_mul]
      exact Ideal.zero_mem _
  | succ k' =>
      have hAk' : PropA (K := K) (m + 1) k' := by
        rcases hAk with h0 | hA
        · omega
        · simpa using hA
      let a₁ : SF K := aVec 0
      let as : Fin m → SF K := fun i => aVec i.succ
      have ha₁_hom : SF.IsHomog (k' + 1) a₁ := haVec_hom 0
      have hgun_split : g * un = a₁ * (u₁ + SF.var x) + ∑ i : Fin m, as i * us i := by
        rw [hgun_eq, Fin.sum_univ_succ]; rfl
      -- Apply E_x and deriv_x to hgun_split
      have hE_eq : g * un = SF.E x a₁ * u₁ + ∑ i : Fin m, SF.E x (as i) * us i := by
        have h0 := congrArg (SF.E x) hgun_split
        simp only [SF.E_mul, map_add, map_sum, SF.E_var_self, add_zero,
          SF.E_eq_self_of_deriv_eq_zero hg_deriv,
          SF.E_eq_self_of_deriv_eq_zero hun_deriv,
          SF.E_eq_self_of_deriv_eq_zero hu₁_deriv] at h0
        have hus_E : ∀ i, SF.E x (us i) = us i := fun i =>
          SF.E_eq_self_of_deriv_eq_zero (hus_deriv i)
        simpa [hus_E] using h0
      have hd_eq : (0 : SF K) = SF.E x a₁ + SF.deriv x a₁ * u₁ +
          ∑ i : Fin m, SF.deriv x (as i) * us i := by
        have h0 := congrArg (SF.deriv x) hgun_split
        have hLHS : SF.deriv x (g * un) = 0 := by
          rw [SF.deriv_mul, hg_deriv, hun_deriv, zero_mul, mul_zero, add_zero]
        rw [hLHS, map_add, SF.deriv_mul, map_add, map_add, hu₁_deriv, SF.deriv_var_self, zero_add,
          mul_one, SF.E_eq_self_of_deriv_eq_zero hu₁_deriv, SF.E_var_self, add_zero,
          map_sum] at h0
        have hsum_d : (∑ i : Fin m, SF.deriv x (as i * us i)) =
            ∑ i : Fin m, SF.deriv x (as i) * us i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [SF.deriv_mul, hus_deriv i, mul_zero, add_zero,
            SF.E_eq_self_of_deriv_eq_zero (hus_deriv i)]
        rw [hsum_d] at h0
        linear_combination h0
      -- Eliminate E_x a1 to obtain equation (2): g * un + deriv_x(a1) * u1^2 in span(us)
      have heq2 : g * un + SF.deriv x a₁ * u₁ ^ 2 =
          ∑ i : Fin m, (SF.E x (as i) - SF.deriv x (as i) * u₁) * us i := by
        have hEa1 : SF.E x a₁ = -(SF.deriv x a₁ * u₁) - ∑ i : Fin m, SF.deriv x (as i) * us i := by
          linear_combination -hd_eq
        rw [hE_eq, hEa1]
        have hdist : (∑ i : Fin m, SF.deriv x (as i) * us i) * u₁ =
            ∑ i : Fin m, (SF.deriv x (as i) * u₁) * us i := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        have hsub : (∑ i : Fin m, (SF.E x (as i) - SF.deriv x (as i) * u₁) * us i) =
            (∑ i : Fin m, SF.E x (as i) * us i) -
            (∑ i : Fin m, (SF.deriv x (as i) * u₁) * us i) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsub, ← hdist]; ring
      -- Step 6: Apply A(m + 1, k') to E_x(U) on deriv_x(a1)
      have ha1_E_bound : 2 ≤ 4 * 1 - 3 + 2 * (k' + 1) := by omega
      obtain ⟨_, hEU_fin, hEU_dim, hEU_hom, hEU_min_raw⟩ :=
        E_image_props hU_dim hU_hom hU_min ha1_E_bound x
      have hEU_min : HasMinSupp (U.map (SF.E x)) (fun i => 4 * i - 2 + 2 * k') := by
        intro W hW d hd1 hWd S hWS
        have hb := hEU_min_raw W hW d hd1 hWd S hWS
        dsimp only at hb ⊢; omega
      let eBas : Fin (m + 2) → SF K := Fin.cons un (Fin.cons u₁ us)
      have hEU_span : U.map (SF.E x) = Submodule.span K (Set.range eBas) := by
        rw [hU_span, Submodule.map_span, ← Set.range_comp]
        congr 1
        ext y
        simp only [Set.mem_range, Function.comp_apply]
        constructor
        · rintro ⟨j, rfl⟩
          refine ⟨j, ?_⟩
          refine Fin.cases ?_ (fun r => Fin.cases ?_ ?_ r) j
          · simp [uBas, eBas, SF.E_eq_self_of_deriv_eq_zero hun_deriv]
          · simp [uBas, vBas, eBas, map_add, SF.E_var_self,
              SF.E_eq_self_of_deriv_eq_zero hu₁_deriv]
          · intro q; simp [uBas, vBas, eBas, SF.E_eq_self_of_deriv_eq_zero (hus_deriv q)]
        · rintro ⟨j, rfl⟩
          refine ⟨j, ?_⟩
          refine Fin.cases ?_ (fun r => Fin.cases ?_ ?_ r) j
          · simp [uBas, eBas, SF.E_eq_self_of_deriv_eq_zero hun_deriv]
          · simp [uBas, vBas, eBas, map_add, SF.E_var_self,
              SF.E_eq_self_of_deriv_eq_zero hu₁_deriv]
          · intro q; simp [uBas, vBas, eBas, SF.E_eq_self_of_deriv_eq_zero (hus_deriv q)]
      have hpowEU : powSpace (U.map (SF.E x)) (2 * (m + 2)) =
          Submodule.span K {un ^ 2 * (u₁ ^ 2 * P_us)} := by
        have h1 := powSpace_two_mul_eq_span h3 hEU_hom eBas hEU_span
        have hprod : (∏ i : Fin (m + 2), (eBas i) ^ 2) = un ^ 2 * (u₁ ^ 2 * P_us) := by
          rw [Fin.prod_univ_succ, Fin.prod_univ_succ]; rfl
        rwa [hprod] at h1
      have hda1_ker : ∀ p ∈ powSpace (U.map (SF.E x)) (2 * (m + 2)), SF.deriv x a₁ * p = 0 := by
        rw [ker_powSpace_iff_mul_eq_zero hpowEU]
        have hun3 : un ^ 3 = 0 := SF.pow_three_eq_zero_of_isHomog_one h3 hun_hom
        have hus_kill : ∀ i : Fin m, us i * P_us = 0 := fun i =>
          mul_prod_sq_eq_zero h3 hus_hom i
        have hmul := congrArg (fun z : SF K => z * (P_us * un ^ 2)) heq2
        have hRHS0 : (∑ i : Fin m, (SF.E x (as i) - SF.deriv x (as i) * u₁) * us i) *
            (P_us * un ^ 2) = 0 := by
          rw [Finset.sum_mul]
          refine Finset.sum_eq_zero fun i _ => ?_
          calc ((SF.E x (as i) - SF.deriv x (as i) * u₁) * us i) * (P_us * un ^ 2)
              = (SF.E x (as i) - SF.deriv x (as i) * u₁) * (us i * P_us) * un ^ 2 := by ring
            _ = 0 := by rw [hus_kill i, mul_zero, zero_mul]
        rw [hRHS0] at hmul
        calc SF.deriv x a₁ * (un ^ 2 * (u₁ ^ 2 * P_us))
            = (g * un + SF.deriv x a₁ * u₁ ^ 2) * (P_us * un ^ 2) - g * (un ^ 3) * P_us := by ring
          _ = 0 := by rw [hmul, hun3, mul_zero, zero_mul, sub_zero]
      have hda1_mem : SF.deriv x a₁ ∈ Ideal.span (U.map (SF.E x) : Set (SF K)) :=
        hAk' (U.map (SF.E x)) hEU_fin hEU_dim hEU_hom hEU_min (SF.deriv x a₁)
          (SF.isHomog_deriv x ha₁_hom) hda1_ker
      rw [ideal_span_submodule_eq_span_range hEU_span] at hda1_mem
      -- Extract homogeneous c_n (0 if k' = 0, degree k' - 1 if k' >= 1) such that
      -- (g + cn * u1^2) * P_us * un = 0
      have hex_cn : ∃ cn : SF K, SF.IsHomog (k' + 1) (g + cn * u₁ ^ 2) ∧
          (g + cn * u₁ ^ 2) * P_us * un = 0 := by
        cases k' with
        | zero =>
            have hda1_0 : SF.deriv x a₁ = 0 :=
              mem_ideal_span_range_of_isHomog_zero
                (fun i => hEU_hom _ (hEU_span ▸ Submodule.subset_span ⟨i, rfl⟩))
                (SF.isHomog_deriv x ha₁_hom) hda1_mem
            refine ⟨0, by simpa using hg_hom, ?_⟩
            rw [zero_mul, add_zero]
            have hmul := congrArg (fun z : SF K => z * P_us) heq2
            rw [hda1_0, zero_mul, add_zero] at hmul
            have hus_kill : ∀ i : Fin m, us i * P_us = 0 := fun i =>
              mul_prod_sq_eq_zero h3 hus_hom i
            calc g * P_us * un = (g * un) * P_us := by ring
              _ = (∑ i : Fin m, (SF.E x (as i) - SF.deriv x (as i) * u₁) * us i) * P_us := hmul
              _ = 0 := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_eq_zero fun i _ => ?_
                  calc ((SF.E x (as i) - SF.deriv x (as i) * u₁) * us i) * P_us
                      = (SF.E x (as i) - SF.deriv x (as i) * u₁) * (us i * P_us) := by ring
                    _ = 0 := by rw [hus_kill i, mul_zero]
        | succ k'' =>
            obtain ⟨cVec, hcVec_hom, hda1_eq⟩ := mem_ideal_span_range_of_isHomog_succ
              (fun i => hEU_hom _ (hEU_span ▸ Submodule.subset_span ⟨i, rfl⟩))
              (SF.isHomog_deriv x ha₁_hom) hda1_mem
            refine ⟨cVec 0, ?_, ?_⟩
            · refine SF.isHomog_add hg_hom ?_
              have h1 := SF.isHomog_mul (hcVec_hom 0) (SF.isHomog_pow hu₁_hom 2)
              have hdeg : k'' + 1 * 2 = k'' + 1 + 1 := by omega
              rwa [hdeg] at h1
            · have hus_kill : ∀ i : Fin m, us i * P_us = 0 := fun i =>
                mul_prod_sq_eq_zero h3 hus_hom i
              have hu1_3 : u₁ ^ 3 = 0 := SF.pow_three_eq_zero_of_isHomog_one h3 hu₁_hom
              have hda1_split : SF.deriv x a₁ =
                  cVec 0 * un + cVec 1 * u₁ + ∑ i : Fin m, cVec i.succ.succ * us i := by
                rw [hda1_eq, Fin.sum_univ_succ, Fin.sum_univ_succ]; simp [eBas, add_assoc]
              have hmul := congrArg (fun z : SF K => z * P_us) heq2
              have hRHS0 : (∑ i : Fin m, (SF.E x (as i) - SF.deriv x (as i) * u₁) * us i) * P_us = 0 := by
                rw [Finset.sum_mul]
                refine Finset.sum_eq_zero fun i _ => ?_
                calc ((SF.E x (as i) - SF.deriv x (as i) * u₁) * us i) * P_us
                    = (SF.E x (as i) - SF.deriv x (as i) * u₁) * (us i * P_us) := by ring
                  _ = 0 := by rw [hus_kill i, mul_zero]
              rw [hRHS0, hda1_split] at hmul
              have hsum_kill : (∑ i : Fin m, cVec i.succ.succ * us i) * u₁ ^ 2 * P_us = 0 := by
                rw [Finset.sum_mul, Finset.sum_mul]
                refine Finset.sum_eq_zero fun i _ => ?_
                calc cVec i.succ.succ * us i * u₁ ^ 2 * P_us
                    = cVec i.succ.succ * u₁ ^ 2 * (us i * P_us) := by ring
                  _ = 0 := by rw [hus_kill i, mul_zero]
              calc (g + cVec 0 * u₁ ^ 2) * P_us * un
                  = (g * un + (cVec 0 * un + cVec 1 * u₁ + ∑ i : Fin m, cVec i.succ.succ * us i) *
                      u₁ ^ 2) * P_us
                    - cVec 1 * u₁ ^ 3 * P_us
                    - (∑ i : Fin m, cVec i.succ.succ * us i) * u₁ ^ 2 * P_us := by ring
                _ = 0 := by rw [hmul, hu1_3, hsum_kill]; ring
      rcases hex_cn with ⟨cn, hgcn_hom, hgcn_kill⟩
      -- Step 7: Introduce a fresh dummy variable y not in supp(U) or varSupp(g + cn * u1^2)
      let bU := Module.finBasisOfFinrankEq K U hU_dim
      let usedVars : Finset ℕ :=
        SF.varSupp (g + cn * u₁ ^ 2) ∪ Finset.univ.biUnion (fun i : Fin (m + 2) => SF.varSupp (bU i).1)
      let y : ℕ := usedVars.sup id + 1
      have hy_not_used : y ∉ usedVars := by
        intro hy
        have hle : y ≤ usedVars.sup id := Finset.le_sup (f := id) hy
        omega
      have hy_not_gcn : y ∉ SF.varSupp (g + cn * u₁ ^ 2) :=
        fun h => hy_not_used (Finset.mem_union_left _ h)
      have hy_not_U : ∀ u ∈ U, y ∉ SF.varSupp u := by
        intro u hu hy
        apply hy_not_used
        refine Finset.mem_union_right _ ?_
        have hrepr : u = ∑ i : Fin (m + 2), (bU.repr ⟨u, hu⟩ i) • (bU i).1 := by
          have h1 := congrArg Subtype.val (bU.sum_repr ⟨u, hu⟩)
          rw [AddSubmonoidClass.coe_finset_sum] at h1
          exact h1.symm
        rw [hrepr] at hy
        have hsub := SF.varSupp_sum_subset Finset.univ
          (fun i : Fin (m + 2) => (bU.repr ⟨u, hu⟩ i) • (bU i).1) hy
        rw [Finset.mem_biUnion] at hsub ⊢
        rcases hsub with ⟨i, hi, hyi⟩
        exact ⟨i, hi, SF.varSupp_smul_subset _ _ hyi⟩
      have hy_deriv_un : SF.deriv y un = 0 :=
        (SF.deriv_eq_zero_iff_notMem_varSupp y un).mpr (hy_not_U un hunU)
      have hy_deriv_us : ∀ i : Fin m, SF.deriv y (us i) = 0 := fun i =>
        (SF.deriv_eq_zero_iff_notMem_varSupp y (us i)).mpr (hy_not_U (us i) (hVU (hus_V i)))
      -- Define Y = span(un + var y, us) of dimension m + 1
      let yBas : Fin (m + 1) → SF K := Fin.cons (un + SF.var y) us
      let Y : Submodule K (SF K) := Submodule.span K (Set.range yBas)
      have hyBas_hom : ∀ i, SF.IsHomog 1 (yBas i) := fun i =>
        Fin.cases (SF.isHomog_add hun_hom (SF.isHomog_var y)) hus_hom i
      have hY_hom : ∀ u ∈ Y, SF.IsHomog 1 u := by
        intro u hu
        obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hu
        exact SF.isHomog_sum _ _ fun i _ => SF.isHomog_smul _ (hyBas_hom i)
      -- E_y maps Y injectively into U
      let yEBas : Fin (m + 1) → SF K := Fin.cons un us
      have hEy_yBas : ∀ i : Fin (m + 1), SF.E y (yBas i) = yEBas i := fun i =>
        Fin.cases (by simp [yBas, yEBas, map_add, SF.E_var_self, SF.E_eq_self_of_deriv_eq_zero hy_deriv_un])
          (fun j => by simp [yBas, yEBas, SF.E_eq_self_of_deriv_eq_zero (hy_deriv_us j)]) i
      have h_un_us_li : LinearIndependent K yEBas := by
        have hcomp : yEBas = uBas ∘ Fin.cons (0 : Fin (m + 2)) (fun i : Fin m => i.succ.succ) := by
          ext j; refine Fin.cases rfl (fun r => rfl) j
        rw [hcomp]
        refine hU_li.comp _ ?_
        intro a b
        refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b <;> intro hab
        · rfl
        · simp only [Fin.cons_zero, Fin.cons_succ] at hab
          exact absurd hab (Fin.succ_ne_zero _).symm
        · simp only [Fin.cons_zero, Fin.cons_succ] at hab
          exact absurd hab (Fin.succ_ne_zero _)
        · simp only [Fin.cons_succ] at hab
          exact Fin.succ_injective _ hab
      have hyBas_li : LinearIndependent K yBas := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hE0 := congrArg (SF.E y) hc
        rw [map_sum, map_zero] at hE0
        have hE0' : (∑ i : Fin (m + 1), c i • yEBas i) = 0 := by
          simpa [map_smul, hEy_yBas] using hE0
        exact Fintype.linearIndependent_iff.mp h_un_us_li c hE0'
      have hY_dim : Module.finrank K Y = m + 1 := by
        rw [finrank_span_eq_card hyBas_li, Fintype.card_fin]
      have hY_fin : Module.Finite K Y := Module.Finite.span_of_finite K (Set.finite_range yBas)
      haveI := hY_fin
      have hEy_Y_le_U : Y.map (SF.E y) ≤ U := by
        rw [Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        rw [hEy_yBas i]
        exact Fin.cases hunU (fun j => hVU (hus_V j)) i
      have hEy_Y_inj : Function.Injective ((SF.E y).comp Y.subtype) := by
        rw [LinearMap.ker_eq_bot.symm, Submodule.eq_bot_iff]
        rintro ⟨w, hwY⟩ hw0
        change SF.E y w = 0 at hw0
        obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hwY
        rw [map_sum] at hw0
        have h0' : (∑ i : Fin (m + 1), c i • yEBas i) = 0 := by
          simpa [map_smul, hEy_yBas] using hw0
        have hc0 := Fintype.linearIndependent_iff.mp h_un_us_li c h0'
        ext1; simp [hc0]
      -- Verify HasMinSupp Y (fun i => 4 * i - 2 + 2 * (k' + 1))
      have hY_min : HasMinSupp Y (fun i => 4 * i - 2 + 2 * (k' + 1)) := by
        intro I hIY d hd1 hId S hIS
        by_cases hyS : y ∈ S
        · -- Case y ∈ S: E_y(I) <= U has finrank d and support in S.erase y
          haveI : Module.Finite K I := finite_of_le_finite hIY
          have hEy_I_inj : Function.Injective ((SF.E y).comp I.subtype) := fun a b hab => by
            have hYeq : (⟨a.1, hIY a.2⟩ : Y) = ⟨b.1, hIY b.2⟩ := hEy_Y_inj hab
            exact Subtype.ext (Subtype.mk.inj hYeq)
          have hrg_eq : LinearMap.range ((SF.E y).comp I.subtype) = I.map (SF.E y) := by
            ext z; simp [Submodule.mem_map]
          have hEI_dim : Module.finrank K (I.map (SF.E y)) = d := by
            rw [← hrg_eq, LinearMap.finrank_range_of_inj hEy_I_inj, hId]
          have hEI_U : I.map (SF.E y) ≤ U :=
            (Submodule.map_mono hIY).trans hEy_Y_le_U
          have hEI_S : ∀ w ∈ I.map (SF.E y), SF.varSupp w ⊆ S.erase y := by
            rintro _ ⟨w, hwI, rfl⟩
            exact (SF.varSupp_E y w).trans (Finset.erase_subset_erase y (hIS w hwI))
          have hbound := hU_min (I.map (SF.E y)) hEI_U d hd1 hEI_dim (S.erase y) hEI_S
          rw [Finset.card_erase_of_mem hyS] at hbound
          have hScard_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨y, hyS⟩
          dsimp only at hbound ⊢
          omega
        · -- Case y ∉ S: I <= span(us) <= V
          have hIV : I ≤ V := by
            intro w hwI
            obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hIY hwI)
            have hyw : y ∉ SF.varSupp (∑ i : Fin (m + 1), c i • yBas i) :=
              fun h => hyS (hIS _ hwI h)
            have hdw : SF.deriv y (∑ i : Fin (m + 1), c i • yBas i) = 0 :=
              (SF.deriv_eq_zero_iff_notMem_varSupp y _).mpr hyw
            rw [Fin.sum_univ_succ, map_add, map_smul, map_sum] at hdw
            have hrest0 : (∑ i : Fin m, SF.deriv y (c i.succ • yBas i.succ)) = 0 := by
              refine Finset.sum_eq_zero fun i _ => ?_
              rw [map_smul]
              dsimp only [yBas]
              rw [Fin.cons_succ, hy_deriv_us i, smul_zero]
            rw [hrest0, add_zero] at hdw
            have h0d : SF.deriv y (yBas 0) = 1 := by
              simp [yBas, map_add, hy_deriv_un, SF.deriv_var_self]
            rw [h0d] at hdw
            have hc0 : c 0 = 0 := by
              have hval := congrArg (fun z : SF K => z.val ∅) hdw
              simp only [SF.smul_val, SF.zero_val] at hval
              have h1e : (1 : SF K).val ∅ = 1 := by
                change (SF.monom ∅ (1 : K)).val ∅ = 1; simp [SF.monom_val]
              rwa [h1e, mul_one] at hval
            rw [Fin.sum_univ_succ, hc0, zero_smul, zero_add]
            exact Submodule.sum_mem V fun i _ => V.smul_mem _ (hus_V i)
          have hbound := hV_min I hIV d hd1 hId S hIS
          dsimp only at hbound ⊢
          omega
      -- Apply A(m, k' + 1) to Y on g + cn * u1^2
      have hpowY : powSpace Y (2 * (m + 1)) = Submodule.span K {(un + SF.var y) ^ 2 * P_us} := by
        have h1 := powSpace_two_mul_eq_span h3 hY_hom yBas rfl
        have hprod : (∏ i : Fin (m + 1), (yBas i) ^ 2) = (un + SF.var y) ^ 2 * P_us := by
          rw [Fin.prod_univ_succ]; rfl
        rwa [hprod] at h1
      have hgcn_ker : ∀ p ∈ powSpace Y (2 * (m + 1)), (g + cn * u₁ ^ 2) * p = 0 := by
        rw [ker_powSpace_iff_mul_eq_zero hpowY]
        have hysq : (SF.var y : SF K) ^ 2 = 0 := SF.var_sq y
        have hfac : (un + SF.var y) ^ 2 = un * (un + 2 * SF.var y) := by
          calc (un + SF.var y) ^ 2 = un ^ 2 + 2 * un * SF.var y + (SF.var y) ^ 2 := by ring
            _ = un * (un + 2 * SF.var y) := by rw [hysq]; ring
        calc (g + cn * u₁ ^ 2) * ((un + SF.var y) ^ 2 * P_us)
            = ((g + cn * u₁ ^ 2) * P_us * un) * (un + 2 * SF.var y) := by rw [hfac]; ring
          _ = 0 := by rw [hgcn_kill, zero_mul]
      have hgcn_memY : g + cn * u₁ ^ 2 ∈ Ideal.span (Y : Set (SF K)) :=
        (hprev (k' + 1)).2 Y hY_fin hY_dim hY_hom hY_min (g + cn * u₁ ^ 2) hgcn_hom hgcn_ker
      -- Apply E_y to push membership from Ideal.span Y into Ideal.span U
      have hgcn_memU : g + cn * u₁ ^ 2 ∈ Ideal.span (U : Set (SF K)) := by
        rw [ideal_span_submodule_eq_span_range rfl] at hgcn_memY
        obtain ⟨bVec, hbVec⟩ := Ideal.mem_span_range_iff_exists_fun.mp hgcn_memY
        have hE_eq := congrArg (SF.E y) hbVec
        rw [SF.E_eq_self_of_notMem_varSupp hy_not_gcn, map_sum] at hE_eq
        rw [← hE_eq]
        refine Ideal.sum_mem _ fun i _ => ?_
        rw [SF.E_mul, hEy_yBas i]
        refine Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
        exact Fin.cases hunU (fun j => hVU (hus_V j)) i
      have hu1_sq_memU : u₁ ^ 2 ∈ Ideal.span (U : Set (SF K)) := by
        have hfac : u₁ ^ 2 = (u₁ - SF.var x) * (u₁ + SF.var x) := by
          have hx2 := SF.var_sq (K := K) x
          calc u₁ ^ 2 = u₁ ^ 2 - (SF.var x) ^ 2 := by rw [hx2, sub_zero]
            _ = (u₁ - SF.var x) * (u₁ + SF.var x) := by ring
        rw [hfac]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (hVU hu₁x_V))
      have hg_memU : g ∈ Ideal.span (U : Set (SF K)) := by
        have : g = (g + cn * u₁ ^ 2) - cn * u₁ ^ 2 := by ring
        rw [this]
        exact Ideal.sub_mem _ hgcn_memU (Ideal.mul_mem_left _ _ hu1_sq_memU)
      -- Step 8: Substitute g in Im(U) into (1) to get f = h * un * P_V, then apply A(m + 1, k') to U
      rw [ideal_span_submodule_eq_span_range hU_span] at hg_memU
      obtain ⟨hVec, hhVec_hom, hg_eq⟩ := mem_ideal_span_range_of_isHomog_succ
        (fun i => hU_hom _ (hU_span ▸ Submodule.subset_span ⟨i, rfl⟩)) hg_hom hg_memU
      let h : SF K := hVec 0
      have hh_hom : SF.IsHomog k' h := hhVec_hom 0
      have hvBas_kill : ∀ i : Fin (m + 1), vBas i * P_V = 0 := fun i => by
        rw [← hP_V_eq, ← Finset.mul_prod_erase Finset.univ (fun j => (vBas j) ^ 2)
          (Finset.mem_univ i), ← mul_assoc, ← pow_succ',
          SF.pow_three_eq_zero_of_isHomog_one h3
            (hV_hom _ (hV_span ▸ Submodule.subset_span ⟨i, rfl⟩)), zero_mul]
      have hf_eq3 : f = h * un * P_V := by
        rw [hf_eq1, hg_eq, Fin.sum_univ_succ, add_mul]
        simp only [uBas, Fin.cons_zero, Fin.cons_succ]
        have hrest0 : (∑ i : Fin (m + 1), hVec i.succ * vBas i) * P_V = 0 := by
          rw [Finset.sum_mul]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [mul_assoc, hvBas_kill i, mul_zero]
        rw [hrest0, add_zero]
      have hh_ker : ∀ p ∈ powSpace U (2 * (m + 2)), h * p = 0 := by
        rw [ker_powSpace_iff_mul_eq_zero hpowU]
        calc h * P_U = (h * un * P_V) * un := by simp [P_U]; ring
          _ = f * un := by rw [hf_eq3]
          _ = 0 := hfu un hunU
      have hU_min_A : HasMinSupp U (fun i => 4 * i - 2 + 2 * k') := by
        intro W hW d hd1 hWd S hWS
        have hb := hU_min W hW d hd1 hWd S hWS
        dsimp only at hb ⊢; omega
      have hh_memU : h ∈ Ideal.span (U : Set (SF K)) :=
        hAk' U hU_fin hU_dim hU_hom hU_min_A h hh_hom hh_ker
      rw [ideal_span_submodule_eq_span_range hU_span] at hh_memU
      rw [hpowU, ideal_span_singleton_submodule, Ideal.mem_span_singleton]
      cases k' with
      | zero =>
          have hh0 : h = 0 := mem_ideal_span_range_of_isHomog_zero
            (fun i => hU_hom _ (hU_span ▸ Submodule.subset_span ⟨i, rfl⟩)) hh_hom hh_memU
          refine ⟨0, ?_⟩
          rw [hf_eq3, hh0, zero_mul, zero_mul, mul_zero]
      | succ k'' =>
          obtain ⟨dVec, _, hh_eq⟩ := mem_ideal_span_range_of_isHomog_succ
            (fun i => hU_hom _ (hU_span ▸ Submodule.subset_span ⟨i, rfl⟩)) hh_hom hh_memU
          refine ⟨dVec 0, ?_⟩
          rw [hf_eq3, hh_eq, Fin.sum_univ_succ]
          simp only [uBas, Fin.cons_zero, Fin.cons_succ]
          have hrest0 : (∑ i : Fin (m + 1), dVec i.succ * vBas i) * un * P_V = 0 := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_eq_zero fun i _ => ?_
            calc dVec i.succ * vBas i * un * P_V = dVec i.succ * un * (vBas i * P_V) := by ring
              _ = 0 := by rw [hvBas_kill i, mul_zero]
          calc (dVec 0 * un + ∑ i : Fin (m + 1), dVec i.succ * vBas i) * un * P_V
              = dVec 0 * un * un * P_V + (∑ i : Fin (m + 1), dVec i.succ * vBas i) * un * P_V := by
                  ring
            _ = P_U * dVec 0 := by rw [hrest0, add_zero]; simp [P_U]; ring

private theorem thm7_propA_of_propB {K : Type*} [Field K] (h3 : (3 : K) = 0) (h2 : (2 : K) ≠ 0)
    (m k : ℕ) (hprevA : PropA (K := K) m k) (hB : PropB (K := K) (m + 1) k) :
    PropA (K := K) (m + 1) k := by
  intro U hU_fin hU_dim hU_hom hU_min f hf hfp
  haveI := hU_fin
  -- Choose x in supp(U) and basis {u1 + x, u2, ..., u_{m+2}} of U
  have hU_ne : U ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hU_dim; omega
  obtain ⟨w₀, hw₀U, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_ne
  have hw₀_supp_ne : (SF.varSupp w₀).Nonempty := by
    have hle : Submodule.span K {w₀} ≤ U :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw₀U)
    have hbound := hU_min (Submodule.span K {w₀}) hle 1 (le_refl 1)
      (finrank_span_singleton hw₀_ne) (SF.varSupp w₀) (by
        intro z hz
        rw [Submodule.mem_span_singleton] at hz
        rcases hz with ⟨c, rfl⟩
        exact SF.varSupp_smul_subset c w₀)
    dsimp only at hbound
    exact Finset.card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hw₀_supp_ne
  have hx₀ : w₀.val {x} ≠ 0 := (SF.mem_varSupp_iff_of_isHomog_one (hU_hom w₀ hw₀U)).mp hx
  obtain ⟨u₁, us, hu₁x_U, hu₁_hom, hu₁_deriv, hus_U, hus_hom, hus_deriv, hU_li, hU_span⟩ :=
    exists_basis_split_var (Nat.succ_pos (m + 1)) hU_dim hU_hom hw₀U hx₀
  let uBas : Fin (m + 2) → SF K := Fin.cons (u₁ + SF.var x) us
  let P_us : SF K := ∏ i : Fin (m + 1), (us i) ^ 2
  have hP_us_deriv : SF.deriv x P_us = 0 := by
    rw [SF.deriv_finset_prod]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [SF.deriv_sq, hus_deriv i, mul_zero, zero_mul, zero_mul]
  have hP_us_hom : SF.IsHomog (2 * (m + 1)) P_us := by
    have h1 := SF.isHomog_prod (Finset.univ : Finset (Fin (m + 1))) (fun i => (us i) ^ 2)
      (fun i _ => SF.isHomog_pow (hus_hom i) 2)
    have hdeg : (Finset.univ : Finset (Fin (m + 1))).card * (1 * 2) = 2 * (m + 1) := by
      simp [mul_comm]
    rwa [hdeg] at h1
  have hpowU : powSpace U (2 * (m + 2)) = Submodule.span K {(u₁ + SF.var x) ^ 2 * P_us} := by
    have h1 := powSpace_two_mul_eq_span h3 hU_hom uBas hU_span
    have hprod : (∏ i : Fin (m + 2), (uBas i) ^ 2) = (u₁ + SF.var x) ^ 2 * P_us := by
      rw [Fin.prod_univ_succ]; rfl
    rwa [hprod] at h1
  -- Set g = remOne u1 x f
  let g : SF K := SF.remOne u₁ x f
  have hg_hom : SF.IsHomog k g := SF.isHomog_remOne x hu₁_hom hf
  have hg_deriv : SF.deriv x g = 0 := SF.deriv_remOne hu₁_deriv f
  have hfg_mem : f - g ∈ Ideal.span (U : Set (SF K)) := by
    rw [SF.sub_remOne]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span hu₁x_U)
  have hg_kill : g * ((u₁ + SF.var x) ^ 2 * P_us) = 0 := by
    have hf_kill : f * ((u₁ + SF.var x) ^ 2 * P_us) = 0 :=
      (ker_powSpace_iff_mul_eq_zero hpowU).mp hfp
    have hdiff : (f - g) * (u₁ + SF.var x) ^ 2 = 0 := by
      rw [SF.sub_remOne, mul_assoc, ← pow_succ']
      rw [SF.pow_three_eq_zero_of_isHomog_one h3 (hU_hom _ hu₁x_U), mul_zero]
    calc g * ((u₁ + SF.var x) ^ 2 * P_us)
        = f * ((u₁ + SF.var x) ^ 2 * P_us) - ((f - g) * (u₁ + SF.var x) ^ 2) * P_us := by ring
      _ = 0 := by rw [hf_kill, hdiff, zero_mul, sub_zero]
  -- Take deriv x of g * (u1 + x)^2 * P_us = 0 to get g * P_us * u1 = 0
  have hgu1 : g * P_us * u₁ = 0 := by
    have hdx_gP : SF.deriv x (g * P_us) = 0 := by
      rw [SF.deriv_mul, hg_deriv, hP_us_deriv, zero_mul, mul_zero, add_zero]
    have h0 := congrArg (SF.deriv x) (show (g * P_us) * (u₁ + SF.var x) ^ 2 = 0 by
      calc (g * P_us) * (u₁ + SF.var x) ^ 2 = g * ((u₁ + SF.var x) ^ 2 * P_us) := by ring
        _ = 0 := hg_kill)
    rw [SF.deriv_mul_of_deriv_eq_zero hdx_gP, SF.deriv_sq, map_add, hu₁_deriv, SF.deriv_var_self,
      zero_add, mul_one, map_add, SF.E_eq_self_of_deriv_eq_zero hu₁_deriv, SF.E_var_self,
      add_zero, map_zero] at h0
    have h2eq : (2 : K) • (g * P_us * u₁) = 0 := by
      have hre : (g * P_us) * ((2 : SF K) * u₁) = (2 : K) • (g * P_us * u₁) := by
        rw [two_smul, two_mul]; ring
      rwa [← hre]
    have hinv := congrArg (fun z : SF K => (2 : K)⁻¹ • z) h2eq
    simpa [smul_smul, inv_mul_cancel₀ h2] using hinv
  -- Apply B(m + 1, k) to E_x(U) on g * P_us
  have ha1_E_bound : 2 ≤ 4 * 1 - 2 + 2 * k := by omega
  obtain ⟨_, hEU_fin, hEU_dim, hEU_hom, hEU_min_raw⟩ :=
    E_image_props hU_dim hU_hom hU_min ha1_E_bound x
  have hEU_min : HasMinSupp (U.map (SF.E x)) (fun i => 4 * i - 3 + 2 * k) := by
    intro W hW d hd1 hWd S hWS
    have hb := hEU_min_raw W hW d hd1 hWd S hWS
    dsimp only at hb ⊢; omega
  let eBas : Fin (m + 2) → SF K := Fin.cons u₁ us
  have hEU_span : U.map (SF.E x) = Submodule.span K (Set.range eBas) := by
    rw [hU_span, Submodule.map_span, ← Set.range_comp]
    congr 1; ext y; simp only [Set.mem_range, Function.comp_apply]
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨j, Fin.cases ?_ ?_ j⟩
      · simp [uBas, eBas, map_add, SF.E_var_self, SF.E_eq_self_of_deriv_eq_zero hu₁_deriv]
      · intro i; simp [uBas, eBas, SF.E_eq_self_of_deriv_eq_zero (hus_deriv i)]
    · rintro ⟨j, rfl⟩
      refine ⟨j, Fin.cases ?_ ?_ j⟩
      · simp [uBas, eBas, map_add, SF.E_var_self, SF.E_eq_self_of_deriv_eq_zero hu₁_deriv]
      · intro i; simp [uBas, eBas, SF.E_eq_self_of_deriv_eq_zero (hus_deriv i)]
  have hpowEU : powSpace (U.map (SF.E x)) (2 * (m + 2)) = Submodule.span K {u₁ ^ 2 * P_us} := by
    have h1 := powSpace_two_mul_eq_span h3 hEU_hom eBas hEU_span
    have hprod : (∏ i : Fin (m + 2), (eBas i) ^ 2) = u₁ ^ 2 * P_us := by
      rw [Fin.prod_univ_succ]; rfl
    rwa [hprod] at h1
  have hgPus_ker : ∀ w ∈ U.map (SF.E x), (g * P_us) * w = 0 := by
    intro w hw
    rw [hEU_span] at hw
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hw
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [mul_smul_comm]
    refine Fin.cases ?_ ?_ j
    · simp only [eBas, Fin.cons_zero, hgu1, smul_zero]
    · intro i
      simp only [eBas, Fin.cons_succ]
      have hus_kill : us i * P_us = 0 := mul_prod_sq_eq_zero h3 hus_hom i
      have h0 : g * P_us * us i = 0 := by
        calc g * P_us * us i = g * (us i * P_us) := by ring
          _ = 0 := by rw [hus_kill, mul_zero]
      rw [h0, smul_zero]
  have hgPus_hom : SF.IsHomog (2 * (m + 1) + k) (g * P_us) := by
    rw [add_comm]; exact SF.isHomog_mul hg_hom hP_us_hom
  have hgPus_mem : g * P_us ∈ Ideal.span (powSpace (U.map (SF.E x)) (2 * (m + 2)) : Set (SF K)) :=
    hB (U.map (SF.E x)) hEU_fin hEU_dim hEU_hom hEU_min (g * P_us) hgPus_hom hgPus_ker
  rw [hpowEU, ideal_span_singleton_submodule] at hgPus_mem
  -- Define W = span(us) <= U of dimension m + 1
  let W : Submodule K (SF K) := Submodule.span K (Set.range us)
  have hWU : W ≤ U := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hus_U i
  have hW_fin : Module.Finite K W := finite_of_le_finite hWU
  have hus_li : LinearIndependent K us :=
    hU_li.comp Fin.succ (Fin.succ_injective _)
  have hW_dim : Module.finrank K W = m + 1 := by
    rw [finrank_span_eq_card hus_li, Fintype.card_fin]
    omega
  have hW_hom : ∀ u ∈ W, SF.IsHomog 1 u := fun u hu => hU_hom u (hWU hu)
  have hW_min : HasMinSupp W (fun i => 4 * i - 2 + 2 * k) :=
    fun W' hW' => hU_min W' (hW'.trans hWU)
  have hpowW : powSpace W (2 * (m + 1)) = Submodule.span K {P_us} :=
    powSpace_two_mul_eq_span h3 hW_hom us rfl
  have htop_hom : SF.IsHomog (2 * (m + 2)) (u₁ ^ 2 * P_us) := by
    have h1 := SF.isHomog_mul (SF.isHomog_pow hu₁_hom 2) hP_us_hom
    have hdeg : 1 * 2 + 2 * (m + 1) = 2 * (m + 2) := by omega
    rwa [hdeg] at h1
  have hu1_sq_memU : u₁ ^ 2 ∈ Ideal.span (U : Set (SF K)) := by
    have hfac : u₁ ^ 2 = (u₁ - SF.var x) * (u₁ + SF.var x) := by
      have hx2 := SF.var_sq (K := K) x
      calc u₁ ^ 2 = u₁ ^ 2 - (SF.var x) ^ 2 := by rw [hx2, sub_zero]
        _ = (u₁ - SF.var x) * (u₁ + SF.var x) := by ring
    rw [hfac]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span hu₁x_U)
  -- Split on k < 2 vs k >= 2
  by_cases hk2 : k < 2
  · have hgPus_0 : g * P_us = 0 :=
      mem_ideal_span_singleton_of_isHomog_lt (by omega) htop_hom hgPus_hom hgPus_mem
    have hg_memW : g ∈ Ideal.span (W : Set (SF K)) :=
      hprevA W hW_fin hW_dim hW_hom hW_min g hg_hom
        ((ker_powSpace_iff_mul_eq_zero hpowW).mpr hgPus_0)
    have hg_memU : g ∈ Ideal.span (U : Set (SF K)) := Ideal.span_mono hWU hg_memW
    have : f = (f - g) + g := by ring
    rw [this]
    exact Ideal.add_mem _ hfg_mem hg_memU
  · obtain ⟨h, hh_hom, hgPus_eq⟩ :=
      mem_ideal_span_singleton_of_isHomog_le (by omega : 2 * (m + 2) ≤ 2 * (m + 1) + k)
        htop_hom hgPus_hom hgPus_mem
    have hh_hom' : SF.IsHomog (k - 2) h := by
      have : 2 * (m + 1) + k - 2 * (m + 2) = k - 2 := by omega
      rwa [this] at hh_hom
    have hgh_hom : SF.IsHomog k (g - h * u₁ ^ 2) := by
      refine SF.isHomog_sub hg_hom ?_
      have := SF.isHomog_mul hh_hom' (SF.isHomog_pow hu₁_hom 2)
      have hdeg : k - 2 + 1 * 2 = k := by omega
      rwa [hdeg] at this
    have hgh_kill : (g - h * u₁ ^ 2) * P_us = 0 := by
      calc (g - h * u₁ ^ 2) * P_us = g * P_us - h * (u₁ ^ 2 * P_us) := by ring
        _ = 0 := by rw [hgPus_eq, sub_self]
    have hgh_memW : g - h * u₁ ^ 2 ∈ Ideal.span (W : Set (SF K)) :=
      hprevA W hW_fin hW_dim hW_hom hW_min (g - h * u₁ ^ 2) hgh_hom
        ((ker_powSpace_iff_mul_eq_zero hpowW).mpr hgh_kill)
    have hgh_memU : g - h * u₁ ^ 2 ∈ Ideal.span (U : Set (SF K)) := Ideal.span_mono hWU hgh_memW
    have hg_memU : g ∈ Ideal.span (U : Set (SF K)) := by
      have : g = (g - h * u₁ ^ 2) + h * u₁ ^ 2 := by ring
      rw [this]
      exact Ideal.add_mem _ hgh_memU (Ideal.mul_mem_left _ _ hu1_sq_memU)
    have : f = (f - g) + g := by ring
    rw [this]
    exact Ideal.add_mem _ hfg_mem hg_memU

private theorem theorem_7 {K : Type*} [Field K] [Infinite K]
    (h3 : (3 : K) = 0) (h2 : (2 : K) ≠ 0) :
    ∀ m k : ℕ, PropB (K := K) m k ∧ PropA (K := K) m k := by
  intro m
  induction m with
  | zero => exact thm7_base h3 h2
  | succ m ihm =>
      intro k
      induction k with
      | zero =>
          have hB0 : PropB (K := K) (m + 1) 0 := thm7_propB_step h3 m 0 ihm (Or.inl rfl)
          have hA0 : PropA (K := K) (m + 1) 0 := thm7_propA_of_propB h3 h2 m 0 (ihm 0).2 hB0
          exact ⟨hB0, hA0⟩
      | succ k ihk =>
          have hB : PropB (K := K) (m + 1) (k + 1) :=
            thm7_propB_step h3 m (k + 1) ihm (Or.inr ihk.2)
          have hA : PropA (K := K) (m + 1) (k + 1) :=
            thm7_propA_of_propB h3 h2 m (k + 1) (ihm (k + 1)).2 hB
          exact ⟨hB, hA⟩

/-! ## Section 6: Finite-Difference / Mobius-Sum Nullstellensatz Bridge -/

private def evalAff {R ι : Type*} [CommRing R] (β : ι → R) (u : ι → SF R)
    (s : Finset ι) (T : Finset ℕ) : R :=
  ∏ k ∈ s, (β k + ∑ t ∈ T, (u k).val {t})

private theorem altSum_evalAff {R ι : Type*} [CommRing R] (β : ι → R) (u : ι → SF R) :
    ∀ (I : Finset ℕ) (s : Finset ι), (∀ k ∈ s, SF.IsHomog 1 (u k)) →
      (s.card < I.card → ∑ T ∈ I.powerset, (-1 : R) ^ T.card * evalAff β u s T = 0) ∧
      (s.card = I.card →
        ∑ T ∈ I.powerset, (-1 : R) ^ T.card * evalAff β u s T =
          (-1 : R) ^ I.card * (∏ k ∈ s, u k).val I) := by
  intro I
  induction I using Finset.induction_on with
  | empty =>
      intro s _
      refine ⟨fun hlt => by simp at hlt, fun heq => ?_⟩
      have hs : s = ∅ := Finset.card_eq_zero.mp (by simpa using heq)
      subst hs
      have h1 : ((1 : SF R).val ∅) = 1 := by
        change (SF.monom ∅ (1 : R)).val ∅ = 1; simp [SF.monom_val]
      simp [evalAff, h1]
  | insert a I ha ih =>
      intro s hs_hom
      have hpow_split : ∀ f : Finset ℕ → R,
          (∑ T ∈ (insert a I).powerset, (-1 : R) ^ T.card * f T) =
            ∑ T ∈ I.powerset, (-1 : R) ^ T.card * (f T - f (insert a T)) := by
        intro f
        rw [Finset.powerset_insert, Finset.sum_union]
        · rw [Finset.sum_image]
          · rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun T hT => ?_
            have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
            rw [Finset.card_insert_of_notMem haT, pow_succ]
            ring
          · intro T₁ hT₁ T₂ hT₂ heq
            have ha₁ : a ∉ T₁ := fun h => ha (Finset.mem_powerset.mp hT₁ h)
            have ha₂ : a ∉ T₂ := fun h => ha (Finset.mem_powerset.mp hT₂ h)
            have := congrArg (fun U => U.erase a) heq
            rwa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] at this
        · rw [Finset.disjoint_left]
          intro U hU1 hU2
          rcases Finset.mem_image.mp hU2 with ⟨T, _, rfl⟩
          exact ha (Finset.mem_powerset.mp hU1 (Finset.mem_insert_self a T))
      -- Express evalAff β u s T - evalAff β u s (insert a T) via Finset.prod_add
      have hdiff_expand : ∀ T ∈ I.powerset,
          evalAff β u s T - evalAff β u s (insert a T) =
            -(∑ J ∈ s.powerset.erase ∅,
                (∏ k ∈ J, (u k).val {a}) * evalAff β u (s \ J) T) := by
        intro T hT
        have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
        have hstep : evalAff β u s (insert a T) =
            ∑ J ∈ s.powerset, (∏ k ∈ J, (u k).val {a}) * evalAff β u (s \ J) T := by
          unfold evalAff
          have hterm : (∏ k ∈ s, (β k + ∑ t ∈ insert a T, (u k).val {t})) =
              ∏ k ∈ s, ((u k).val {a} + (β k + ∑ t ∈ T, (u k).val {t})) := by
            refine Finset.prod_congr rfl fun k _ => ?_
            rw [Finset.sum_insert haT]; ring
          rw [hterm, Finset.prod_add]
        rw [hstep, ← Finset.add_sum_erase s.powerset _ (Finset.empty_mem_powerset s)]
        simp only [Finset.prod_empty, one_mul, Finset.sdiff_empty]
        ring
      have hsum_eq :
          (∑ T ∈ (insert a I).powerset, (-1 : R) ^ T.card * evalAff β u s T) =
            -(∑ J ∈ s.powerset.erase ∅,
                (∏ k ∈ J, (u k).val {a}) *
                  (∑ T ∈ I.powerset, (-1 : R) ^ T.card * evalAff β u (s \ J) T)) := by
        rw [hpow_split]
        have h1 : (∑ T ∈ I.powerset, (-1 : R) ^ T.card *
              (evalAff β u s T - evalAff β u s (insert a T))) =
            -(∑ T ∈ I.powerset, ∑ J ∈ s.powerset.erase ∅,
              (-1 : R) ^ T.card * ((∏ k ∈ J, (u k).val {a}) * evalAff β u (s \ J) T)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun T hT => ?_
          rw [hdiff_expand T hT, mul_neg, Finset.mul_sum]
        rw [h1, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ => by ring
      constructor
      · intro hlt
        rw [Finset.card_insert_of_notMem ha] at hlt
        rw [hsum_eq, neg_eq_zero]
        refine Finset.sum_eq_zero fun J hJ => ?_
        have hJne : J ≠ ∅ := Finset.ne_of_mem_erase hJ
        have hJsub : J ⊆ s := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hJ)
        have hJpos : 1 ≤ J.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hJne)
        have hcard_lt : (s \ J).card < I.card := by
          have := Finset.card_sdiff_add_card_eq_card hJsub; omega
        have hzero := (ih (s \ J) (fun k hk => hs_hom k (Finset.sdiff_subset hk))).1 hcard_lt
        rw [hzero, mul_zero]
      · intro heq
        rw [Finset.card_insert_of_notMem ha] at heq
        rw [hsum_eq]
        -- Only singleton J = {k} (k in s) survive; all |J| >= 2 vanish by IH.1
        have hfilter :
            (∑ J ∈ s.powerset.erase ∅,
              (∏ k ∈ J, (u k).val {a}) *
                (∑ T ∈ I.powerset, (-1 : R) ^ T.card * evalAff β u (s \ J) T)) =
            ∑ k ∈ s, (u k).val {a} *
              ((-1 : R) ^ I.card * (∏ j ∈ s.erase k, u j).val I) := by
          have hsing :
              (∑ J ∈ s.powerset.erase ∅,
                (∏ k ∈ J, (u k).val {a}) *
                  (∑ T ∈ I.powerset, (-1 : R) ^ T.card * evalAff β u (s \ J) T)) =
              ∑ J ∈ s.image (fun k => ({k} : Finset ι)),
                (∏ k ∈ J, (u k).val {a}) *
                  (∑ T ∈ I.powerset, (-1 : R) ^ T.card * evalAff β u (s \ J) T) := by
            symm
            refine Finset.sum_subset ?_ ?_
            · intro J hJ
              rcases Finset.mem_image.mp hJ with ⟨k, hk, rfl⟩
              exact Finset.mem_erase.mpr ⟨Finset.singleton_ne_empty k,
                Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hk)⟩
            · intro J hJ hnot_sing
              have hJne : J ≠ ∅ := Finset.ne_of_mem_erase hJ
              have hJsub : J ⊆ s := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hJ)
              have hJge2 : 2 ≤ J.card := by
                have hpos : 1 ≤ J.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hJne)
                by_contra hlt2
                have h1 : J.card = 1 := by omega
                rcases Finset.card_eq_one.mp h1 with ⟨k, rfl⟩
                exact hnot_sing (Finset.mem_image_of_mem _ (Finset.singleton_subset_iff.mp hJsub))
              have hcard_lt : (s \ J).card < I.card := by
                have := Finset.card_sdiff_add_card_eq_card hJsub; omega
              have hzero := (ih (s \ J) (fun k hk => hs_hom k (Finset.sdiff_subset hk))).1 hcard_lt
              rw [hzero, mul_zero]
          rw [hsing, Finset.sum_image (fun x _ y _ h => Finset.singleton_injective h)]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hsd : s \ {k} = s.erase k := Finset.sdiff_singleton_eq_erase k s
          have hcard_eq : (s.erase k).card = I.card := by
            rw [Finset.card_erase_of_mem hk]; omega
          rw [Finset.prod_singleton, hsd]
          rw [(ih (s.erase k) (fun j hj => hs_hom j (Finset.mem_of_mem_erase hj))).2 hcard_eq]
        rw [hfilter, Finset.card_insert_of_notMem ha, pow_succ]
        -- Compare with (∏ k ∈ s, u k).val (insert a I) via deriv_finset_prod
        have hderiv_val : (∏ k ∈ s, u k).val (insert a I) =
            ∑ k ∈ s, (u k).val {a} * (∏ j ∈ s.erase k, u j).val I := by
          have hd := SF.deriv_val a (∏ k ∈ s, u k) I
          rw [if_neg ha] at hd
          rw [← hd, SF.deriv_finset_prod, SF.map_sum_val]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [SF.deriv_of_isHomog_one a (hs_hom k hk), smul_mul_assoc, one_mul, SF.smul_val,
            ← SF.E_prod, SF.E_val, if_neg ha]
        rw [hderiv_val, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring

/-! ## Section 7: Infinite Field K3 of Characteristic 3 and 4-Basis Support Bound -/

private abbrev K3 : Type := FractionRing (Polynomial (ZMod 3))

private theorem prime_three : Nat.Prime 3 := by decide
private theorem zmod3_three_eq_zero : (3 : ZMod 3) = 0 := rfl
private theorem zmod3_two_ne_zero : (2 : ZMod 3) ≠ 0 := by decide
private theorem zmod3_neg_one_ne_zero : (-1 : ZMod 3) ≠ 0 := by decide

private theorem K3_props :
    ∃ (φ : ZMod 3 →+* K3),
      Function.Injective φ ∧ (3 : K3) = 0 ∧ (2 : K3) ≠ 0 ∧ Infinite K3 := by
  have : Fact (Nat.Prime 3) := ⟨prime_three⟩
  let φ : ZMod 3 →+* K3 := (algebraMap (Polynomial (ZMod 3)) K3).comp Polynomial.C
  have hφ_inj : Function.Injective φ := φ.injective
  have h3 : (3 : K3) = 0 := by
    rw [← map_ofNat φ 3, zmod3_three_eq_zero, map_zero]
  have h2 : (2 : K3) ≠ 0 := by
    intro h
    have h2z : (2 : ZMod 3) = 0 := hφ_inj (by rw [map_ofNat, h, map_zero])
    exact zmod3_two_ne_zero h2z
  have hinf : Infinite K3 := by
    let emb : ℕ → K3 := fun m => algebraMap (Polynomial (ZMod 3)) K3 (Polynomial.X ^ m)
    refine Infinite.of_injective emb ?_
    intro a b hab
    have hpoly : (Polynomial.X : Polynomial (ZMod 3)) ^ a = Polynomial.X ^ b :=
      IsFractionRing.injective (Polynomial (ZMod 3)) K3 hab
    have hdeg := congrArg Polynomial.natDegree hpoly
    simpa [Polynomial.natDegree_X_pow] using hdeg
  exact ⟨φ, hφ_inj, h3, h2, hinf⟩

private theorem four_bases_prod_sq_ne_zero (n : ℕ) (hn : 1 ≤ n)
    (b : Fin 4 → Module.Basis (Fin n) (ZMod 3) (Fin n → ZMod 3)) :
    let u : Fin n → SF (ZMod 3) := fun r =>
      ∑ i : Fin 4, ∑ j : Fin n, b i j r • SF.var (i.val * n + j.val)
    (∏ r : Fin n, (u r) ^ 2) ≠ 0 := by
  intro u
  haveI : Fact (Nat.Prime 3) := ⟨prime_three⟩
  obtain ⟨φ, hφ_inj, h3, h2, hinf⟩ := K3_props
  haveI := hinf
  -- Lift linear forms u to SF K3 via SF.mapRingHom φ
  let uK : Fin n → SF K3 := fun r => SF.mapRingHom φ (u r)
  have huK_eq : ∀ r : Fin n,
      uK r = ∑ i : Fin 4, ∑ j : Fin n, φ (b i j r) • SF.var (i.val * n + j.val) := by
    intro r
    simp only [uK, u, map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h1 : b i j r • (SF.var (i.val * n + j.val) : SF (ZMod 3)) =
        SF.monom {i.val * n + j.val} (b i j r) := by
      simp [SF.var, SF.smul_monom]
    have h2' : φ (b i j r) • (SF.var (i.val * n + j.val) : SF K3) =
        SF.monom {i.val * n + j.val} (φ (b i j r)) := by
      simp [SF.var, SF.smul_monom]
    rw [h1, h2', SF.mapRingHom_monom]
  have hidx_inj : ∀ i₁ i₂ : Fin 4, ∀ j₁ j₂ : Fin n,
      i₁.val * n + j₁.val = i₂.val * n + j₂.val → i₁ = i₂ ∧ j₁ = j₂ := by
    intro i₁ i₂ j₁ j₂ heq
    have hi : i₁.val = i₂.val := by
      have h1 := j₁.isLt; have h2' := j₂.isLt
      nlinarith
    have hj : j₁.val = j₂.val := by rw [hi] at heq; omega
    exact ⟨Fin.ext hi, Fin.ext hj⟩
  have huK_val : ∀ (r : Fin n) (i : Fin 4) (j : Fin n),
      (uK r).val {i.val * n + j.val} = φ (b i j r) := by
    intro r i j
    rw [huK_eq r, SF.map_sum_val]
    rw [Finset.sum_eq_single i]
    · rw [SF.map_sum_val, Finset.sum_eq_single j]
      · simp [SF.smul_val, SF.var, SF.monom_val]
      · intro j' _ hj'
        have hne : ({i.val * n + j'.val} : Finset ℕ) ≠ {i.val * n + j.val} := fun h =>
          hj' (hidx_inj i i j' j (Finset.singleton_injective h)).2
        rw [SF.smul_val, SF.var, SF.monom_val, if_neg hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro i' _ hi'
      rw [SF.map_sum_val]
      refine Finset.sum_eq_zero fun j' _ => ?_
      have hne : ({i'.val * n + j'.val} : Finset ℕ) ≠ {i.val * n + j.val} := fun h =>
        hi' (hidx_inj i' i j' j (Finset.singleton_injective h)).1
      rw [SF.smul_val, SF.var, SF.monom_val, if_neg hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have huK_hom : ∀ r : Fin n, SF.IsHomog 1 (uK r) := by
    intro r
    rw [huK_eq r]
    refine SF.isHomog_sum _ _ fun i _ => SF.isHomog_sum _ _ fun j _ =>
      SF.isHomog_smul _ (SF.isHomog_var _)
  -- For each block i : Fin 4, the coordinate evaluation map on span(uK) is injective
  let proj (i : Fin 4) : SF K3 →ₗ[K3] (Fin n → K3) :=
    { toFun := fun f j => f.val {i.val * n + j.val}
      map_add' := fun f g => funext fun j => rfl
      map_smul' := fun c f => funext fun j => rfl }
  have hproj_comb_inj : ∀ (i : Fin 4) (c : Fin n → K3),
      proj i (∑ r : Fin n, c r • uK r) = 0 → ∀ r : Fin n, c r = 0 := by
    intro i c h0 r₀
    -- Write standard basis vector e_{r0} in basis b i
    let α : Fin n → ZMod 3 := (b i).repr (Pi.single r₀ 1)
    have hrepr : (∑ j : Fin n, α j • b i j) = Pi.single r₀ 1 := (b i).sum_repr (Pi.single r₀ 1)
    have hcoord : ∀ r : Fin n, (∑ j : Fin n, α j * b i j r) = if r = r₀ then 1 else 0 := by
      intro r
      have hr := congrFun hrepr r
      rw [Finset.sum_apply] at hr
      simpa [Pi.single_apply, eq_comm] using hr
    have hsum_zero : (∑ j : Fin n, φ (α j) * proj i (∑ r : Fin n, c r • uK r) j) = 0 := by
      rw [h0]; simp
    have hcompute : (∑ j : Fin n, φ (α j) * proj i (∑ r : Fin n, c r • uK r) j) = c r₀ := by
      have hexp : ∀ j : Fin n,
          proj i (∑ r : Fin n, c r • uK r) j = ∑ r : Fin n, c r * φ (b i j r) := by
        intro j
        change (∑ r : Fin n, c r • uK r).val {i.val * n + j.val} = _
        rw [SF.map_sum_val]
        refine Finset.sum_congr rfl fun r _ => by rw [SF.smul_val, huK_val r i j]
      simp_rw [hexp, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ r : Fin n,
          (∑ j : Fin n, φ (α j) * (c r * φ (b i j r))) = if r = r₀ then c r else 0 := by
        intro r
        have hpull : (∑ j : Fin n, φ (α j) * (c r * φ (b i j r))) =
            c r * φ (∑ j : Fin n, α j * b i j r) := by
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
        rw [hpull, hcoord r]
        split_ifs <;> simp
      simp_rw [hinner]
      simp
    rw [← hcompute, hsum_zero]
  have huK_li : LinearIndependent K3 uK := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : proj 0 (∑ r : Fin n, c r • uK r) = 0 := by rw [hc, map_zero]
    exact hproj_comb_inj 0 c h0
  let U : Submodule K3 (SF K3) := Submodule.span K3 (Set.range uK)
  have hU_fin : Module.Finite K3 U := Module.Finite.span_of_finite K3 (Set.finite_range uK)
  haveI := hU_fin
  have hU_dim : Module.finrank K3 U = n := by
    rw [finrank_span_eq_card huK_li, Fintype.card_fin]
  have hU_hom : ∀ w ∈ U, SF.IsHomog 1 w := by
    intro w hw
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K3).mp hw
    exact SF.isHomog_sum _ _ fun r _ => SF.isHomog_smul _ (huK_hom r)
  -- Verify HasMinSupp U (fun d => 4 * d)
  have hU_min : HasMinSupp U (fun d => 4 * d - 2 + 2 * 0) := by
    intro W hWU d hd1 hWd S hWS
    haveI : Module.Finite K3 W := finite_of_le_finite hWU
    -- For each block i : Fin 4, let S_i = { j : Fin n | i * n + j ∈ S }
    let Si (i : Fin 4) : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => i.val * n + j.val ∈ S)
    have hblock_bound : ∀ i : Fin 4, d ≤ (Si i).card := by
      intro i
      -- proj i restricted to W is injective
      have hinj_i : Function.Injective ((proj i).comp W.subtype) := by
        rw [LinearMap.ker_eq_bot.symm, Submodule.eq_bot_iff]
        rintro ⟨w, hwW⟩ hw0
        change proj i w = 0 at hw0
        obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K3).mp (hWU hwW)
        have hc0 := hproj_comb_inj i c hw0
        ext1; simp [hc0]
      have hrg_dim : Module.finrank K3 (LinearMap.range ((proj i).comp W.subtype)) = d := by
        rw [LinearMap.finrank_range_of_inj hinj_i, hWd]
      -- Range lies in coordinate subspace supported on Si i, which has finrank (Si i).card
      let coordSub : Submodule K3 (Fin n → K3) :=
        Submodule.span K3 (Set.range (fun j : {j : Fin n // j ∈ Si i} =>
          (Pi.single j.1 (1 : K3) : Fin n → K3)))
      have hrg_le : LinearMap.range ((proj i).comp W.subtype) ≤ coordSub := by
        rintro f ⟨⟨w, hwW⟩, rfl⟩
        have hf_eq : proj i w =
            ∑ j : {j : Fin n // j ∈ Si i}, (proj i w j.1) • Pi.single j.1 (1 : K3) := by
          ext j₀
          rw [Finset.sum_apply]
          by_cases hj₀ : j₀ ∈ Si i
          · rw [Finset.sum_eq_single ⟨j₀, hj₀⟩]
            · simp [Pi.single_eq_same]
            · intro j _ hne
              have hne' : j.1 ≠ j₀ := fun h => hne (Subtype.ext h)
              simp [Pi.single_eq_of_ne (Ne.symm hne')]
            · intro h; exact absurd (Finset.mem_univ (⟨j₀, hj₀⟩ : {j : Fin n // j ∈ Si i})) h
          · have hnotS : i.val * n + j₀.val ∉ S := by
              simpa [Si] using hj₀
            have hnotSupp : i.val * n + j₀.val ∉ SF.varSupp w := fun h => hnotS (hWS w hwW h)
            have hzero : proj i w j₀ = 0 := by
              by_contra hne
              exact hnotSupp ((SF.mem_varSupp_iff_of_isHomog_one (hU_hom w (hWU hwW))).mpr hne)
            rw [hzero]
            symm
            refine Finset.sum_eq_zero fun j _ => ?_
            have hne' : j₀ ≠ j.1 := fun h => hj₀ (h ▸ j.2)
            simp [Pi.single_eq_of_ne hne']
        change proj i w ∈ coordSub
        rw [hf_eq]
        exact Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      have hcoord_li : LinearIndependent K3
          (fun j : {j : Fin n // j ∈ Si i} => (Pi.single j.1 (1 : K3) : Fin n → K3)) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        intro j
        have hval := congrFun hc j.1
        rw [Finset.sum_apply] at hval
        rw [Finset.sum_eq_single j] at hval
        · simpa [Pi.single_eq_same] using hval
        · intro j' _ hne
          have hne' : j.1 ≠ j'.1 := fun h => hne (Subtype.ext h.symm)
          simp [Pi.single_eq_of_ne hne']
        · intro h; exact absurd (Finset.mem_univ j) h
      have hcoord_dim : Module.finrank K3 coordSub = (Si i).card := by
        rw [finrank_span_eq_card hcoord_li, Fintype.card_coe]
      haveI : Module.Finite K3 coordSub := Module.Finite.span_of_finite K3 (Set.finite_range _)
      have hle := finrank_subspace_le_of_le hrg_le
      omega
    -- The 4 embedded block images are pairwise disjoint subsets of S
    let blk (i : Fin 4) : Finset ℕ := (Si i).image (fun j : Fin n => i.val * n + j.val)
    have hblk_card : ∀ i : Fin 4, (blk i).card = (Si i).card := fun i =>
      Finset.card_image_of_injective (Si i) (fun j₁ j₂ h => (hidx_inj i i j₁ j₂ h).2)
    have hblk_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 4)) blk := by
      intro i₁ _ i₂ _ hne
      change Disjoint (blk i₁) (blk i₂)
      rw [Finset.disjoint_left]
      intro m hm₁ hm₂
      rcases Finset.mem_image.mp hm₁ with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hm₂ with ⟨j₂, _, heq⟩
      exact hne (hidx_inj i₂ i₁ j₂ j₁ heq).1.symm
    have hblk_sub : (Finset.univ.biUnion blk) ⊆ S := by
      intro m hm
      rcases Finset.mem_biUnion.mp hm with ⟨i, _, hmi⟩
      rcases Finset.mem_image.mp hmi with ⟨j, hj, rfl⟩
      exact (Finset.mem_filter.mp hj).2
    have hcard_ge : 4 * d ≤ S.card := by
      calc 4 * d = ∑ _ : Fin 4, d := by simp [mul_comm]
        _ ≤ ∑ i : Fin 4, (Si i).card := Finset.sum_le_sum fun i _ => hblock_bound i
        _ = ∑ i : Fin 4, (blk i).card := Finset.sum_congr rfl fun i _ => (hblk_card i).symm
        _ = (Finset.univ.biUnion blk).card := (Finset.card_biUnion hblk_disj).symm
        _ ≤ S.card := Finset.card_le_card hblk_sub
    dsimp only
    omega
  -- Apply Theorem 7 (A) at m = n - 1, k = 0 to conclude 1 is not in Ker(U^(2n)), so ∏ uK^2 != 0
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  have hA0 := (theorem_7 (K := K3) h3 h2 m 0).2 U hU_fin hU_dim hU_hom hU_min
  intro hprod0
  have hprodK0 : (∏ r : Fin (m + 1), (uK r) ^ 2) = 0 := by
    have hmap : SF.mapRingHom φ (∏ r : Fin (m + 1), (u r) ^ 2) = ∏ r : Fin (m + 1), (uK r) ^ 2 := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun r _ => by rw [map_pow]
    rw [← hmap, hprod0, map_zero]
  have hpowU : powSpace U (2 * (m + 1)) = Submodule.span K3 {∏ r : Fin (m + 1), (uK r) ^ 2} :=
    powSpace_two_mul_eq_span h3 hU_hom uK rfl
  have h1ker : ∀ p ∈ powSpace U (2 * (m + 1)), (1 : SF K3) * p = 0 := by
    rw [ker_powSpace_iff_mul_eq_zero hpowU, one_mul]
    exact hprodK0
  have h1mem : (1 : SF K3) ∈ Ideal.span (U : Set (SF K3)) := hA0 1 SF.isHomog_one h1ker
  rw [ideal_span_submodule_eq_span_range rfl] at h1mem
  have h1eq0 : (1 : SF K3) = 0 := mem_ideal_span_range_of_isHomog_zero huK_hom SF.isHomog_one h1mem
  have hval := congrArg (fun g : SF K3 => g.val ∅) h1eq0
  have h1e : (1 : SF K3).val ∅ = 1 := by
    change (SF.monom ∅ (1 : K3)).val ∅ = 1; simp [SF.monom_val]
  rw [h1e, SF.zero_val] at hval
  exact one_ne_zero hval

/-! ## Section 8: Assembly of the Additive Basis Theorem for ZMod 3 with c = 3 (4 bases) -/

private theorem zmod3_eq_zero_of_one_sub_sq_ne_zero (a : ZMod 3) (h : 1 - a ^ 2 ≠ 0) : a = 0 := by
  fin_cases a
  · rfl
  · exfalso; exact h (by decide)
  · exfalso; exact h (by decide)

private theorem additive_basis_zmod3_four (n : ℕ) (hn : 1 ≤ n)
    (b : Fin 4 → Module.Basis (Fin n) (ZMod 3) (Fin n → ZMod 3))
    (v : Fin n → ZMod 3) :
    ∃ S : Finset (Fin 4 × Fin n), ∑ x ∈ S, b x.1 x.2 = v := by
  let u : Fin n → SF (ZMod 3) := fun r =>
    ∑ i : Fin 4, ∑ j : Fin n, b i j r • SF.var (i.val * n + j.val)
  have hu_hom : ∀ r : Fin n, SF.IsHomog 1 (u r) := fun r =>
    SF.isHomog_sum _ _ fun i _ => SF.isHomog_sum _ _ fun j _ => SF.isHomog_smul _ (SF.isHomog_var _)
  have hprod_ne : (∏ r : Fin n, (u r) ^ 2) ≠ 0 := four_bases_prod_sq_ne_zero n hn b
  -- Find a subset I : Finset ℕ with nonzero coefficient in ∏ r, (u r)^2
  have hex_I : ∃ I : Finset ℕ, (∏ r : Fin n, (u r) ^ 2).val I ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hprod_ne (SF.ext hall)
  rcases hex_I with ⟨I, hI_ne⟩
  have hprod_hom : SF.IsHomog (2 * n) (∏ r : Fin n, (u r) ^ 2) := by
    have h1 := SF.isHomog_prod (Finset.univ : Finset (Fin n)) (fun r => (u r) ^ 2)
      (fun r _ => SF.isHomog_pow (hu_hom r) 2)
    have hdeg : (Finset.univ : Finset (Fin n)).card * (1 * 2) = 2 * n := by
      simp [mul_comm]
    rwa [hdeg] at h1
  have hI_card : I.card = 2 * n := hprod_hom I (Finsupp.mem_support_iff.mpr hI_ne)
  -- Every variable t ∈ I is of the form i * n + j for some (i, j) : Fin 4 × Fin n
  have hidx_inj : ∀ i₁ i₂ : Fin 4, ∀ j₁ j₂ : Fin n,
      i₁.val * n + j₁.val = i₂.val * n + j₂.val → i₁ = i₂ ∧ j₁ = j₂ := by
    intro i₁ i₂ j₁ j₂ heq
    have hi : i₁.val = i₂.val := by have h1 := j₁.isLt; have h2 := j₂.isLt; nlinarith
    have hj : j₁.val = j₂.val := by rw [hi] at heq; omega
    exact ⟨Fin.ext hi, Fin.ext hj⟩
  let allVars : Finset ℕ := (Finset.univ : Finset (Fin 4 × Fin n)).image (fun x => x.1.val * n + x.2.val)
  have hvarSupp_u : ∀ r : Fin n, SF.varSupp (u r) ⊆ allVars := by
    intro r
    refine (SF.varSupp_sum_subset _ _).trans (Finset.biUnion_subset.mpr fun i _ => ?_)
    refine (SF.varSupp_sum_subset _ _).trans (Finset.biUnion_subset.mpr fun j _ => ?_)
    refine (SF.varSupp_smul_subset _ _).trans ?_
    intro t ht
    have hne := (SF.mem_varSupp_iff_of_isHomog_one (SF.isHomog_var _)).mp ht
    have ht_eq : t = i.val * n + j.val := by
      change (SF.monom {i.val * n + j.val} (1 : ZMod 3)).val {t} ≠ 0 at hne
      rw [SF.monom_val] at hne
      by_contra hneq
      have : ({i.val * n + j.val} : Finset ℕ) ≠ {t} := fun h =>
        hneq (Finset.singleton_injective h).symm
      rw [if_neg this] at hne
      exact hne rfl
    subst ht_eq
    exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
  have hvarSupp_mul : ∀ f g : SF (ZMod 3), SF.varSupp (f * g) ⊆ SF.varSupp f ∪ SF.varSupp g := by
    intro f g t ht
    rcases SF.mem_varSupp_iff.mp ht with ⟨U, hU_ne, htU⟩
    by_contra hnot
    rw [Finset.mem_union, not_or] at hnot
    have hdt : SF.deriv t (f * g) = 0 := by
      rw [SF.deriv_mul,
        (SF.deriv_eq_zero_iff_notMem_varSupp t f).mpr hnot.1,
        (SF.deriv_eq_zero_iff_notMem_varSupp t g).mpr hnot.2, zero_mul, mul_zero, add_zero]
    exact ((SF.deriv_eq_zero_iff_notMem_varSupp t (f * g)).mp hdt) ht
  have hvarSupp_prod_sub : SF.varSupp (∏ r : Fin n, (u r) ^ 2) ⊆ allVars := by
    have hgen : ∀ s : Finset (Fin n), SF.varSupp (∏ r ∈ s, (u r) ^ 2) ⊆ allVars := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          intro t ht
          rcases SF.mem_varSupp_iff.mp ht with ⟨U, hU, htU⟩
          have : U.card = 0 := SF.isHomog_one U (Finsupp.mem_support_iff.mpr hU)
          rw [Finset.card_eq_zero.mp this] at htU
          exact absurd htU (Finset.notMem_empty t)
      | insert a s ha ih =>
          rw [Finset.prod_insert ha, sq]
          refine (hvarSupp_mul _ _).trans (Finset.union_subset ?_ ih)
          exact (hvarSupp_mul _ _).trans (Finset.union_subset (hvarSupp_u a) (hvarSupp_u a))
    exact hgen Finset.univ
  have hI_sub : I ⊆ allVars := fun t ht =>
    hvarSupp_prod_sub (SF.mem_varSupp_iff.mpr ⟨I, hI_ne, ht⟩)
  -- Build the 2n affine linear forms indexed by Bool × Fin n:
  -- (false, r) -> (1 + v r, -u r), (true, r) -> (1 - v r, u r)
  let β : Bool × Fin n → ZMod 3 := fun p => if p.1 then 1 - v p.2 else 1 + v p.2
  let uPair : Bool × Fin n → SF (ZMod 3) := fun p => if p.1 then u p.2 else -(u p.2)
  have huPair_hom : ∀ p ∈ (Finset.univ : Finset (Bool × Fin n)), SF.IsHomog 1 (uPair p) := by
    intro p _
    cases hp : p.1
    · simpa [uPair, hp] using SF.isHomog_neg (hu_hom p.2)
    · simpa [uPair, hp] using hu_hom p.2
  have hcard_pair : (Finset.univ : Finset (Bool × Fin n)).card = I.card := by
    simp [hI_card]
  have hprod_pair : (∏ p : Bool × Fin n, uPair p) = (-1 : ZMod 3) ^ n • (∏ r : Fin n, (u r) ^ 2) := by
    rw [Fintype.prod_prod_type]
    have hbool : (∏ b : Bool, ∏ r : Fin n, uPair (b, r)) =
        (∏ r : Fin n, u r) * (∏ r : Fin n, -(u r)) := by
      simp [uPair]
    rw [hbool, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
    have hmul : (∏ r : Fin n, u r) * (∏ r : Fin n, u r) = ∏ r : Fin n, (u r) ^ 2 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ => (sq (u r)).symm
    have hneg : ((-1 : SF (ZMod 3)) ^ n) * (∏ r : Fin n, (u r) ^ 2) =
        (-1 : ZMod 3) ^ n • (∏ r : Fin n, (u r) ^ 2) := by
      rw [Algebra.smul_def]
      congr 1
      rw [map_pow, map_neg, map_one]
    calc (∏ r : Fin n, u r) * ((-1 : SF (ZMod 3)) ^ n * ∏ r : Fin n, u r)
        = (-1 : SF (ZMod 3)) ^ n * ((∏ r : Fin n, u r) * ∏ r : Fin n, u r) := by ring
      _ = (-1 : ZMod 3) ^ n • (∏ r : Fin n, (u r) ^ 2) := by rw [hmul, hneg]
  have halt := (altSum_evalAff β uPair I Finset.univ huPair_hom).2 hcard_pair
  have hsum_ne : (∑ T ∈ I.powerset, (-1 : ZMod 3) ^ T.card * evalAff β uPair Finset.univ T) ≠ 0 := by
    rw [halt, hprod_pair, SF.smul_val]
    have h1 : (-1 : ZMod 3) ^ I.card ≠ 0 := pow_ne_zero _ zmod3_neg_one_ne_zero
    have h2 : (-1 : ZMod 3) ^ n ≠ 0 := pow_ne_zero _ zmod3_neg_one_ne_zero
    exact mul_ne_zero h1 (mul_ne_zero h2 hI_ne)
  -- Therefore some subset T ⊆ I has evalAff β uPair Finset.univ T ≠ 0
  obtain ⟨T, hT_mem, hT_ne⟩ : ∃ T ∈ I.powerset, evalAff β uPair Finset.univ T ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hsum_ne
    refine Finset.sum_eq_zero fun T hT => by rw [hall T hT, mul_zero]
  have hT_sub : T ⊆ allVars := (Finset.mem_powerset.mp hT_mem).trans hI_sub
  -- Every coordinate r satisfies 1 - (∑ t ∈ T, (u r).val {t} - v r)^2 ≠ 0, hence sum = v r
  have hT_coord : ∀ r : Fin n, (∑ t ∈ T, (u r).val {t}) = v r := by
    intro r
    have hfactor : evalAff β uPair Finset.univ T =
        ∏ r' : Fin n, (1 - ((∑ t ∈ T, (u r').val {t}) - v r') ^ 2) := by
      unfold evalAff
      rw [Fintype.prod_prod_type]
      simp only [Fintype.prod_bool, uPair, β, if_true, Bool.false_eq_true, if_false]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r' _ => ?_
      have hneg_sum : (∑ t ∈ T, (-(u r')).val {t}) = -(∑ t ∈ T, (u r').val {t}) := by
        calc (∑ t ∈ T, (-(u r')).val {t})
            = ∑ t ∈ T, -((u r').val {t}) := Finset.sum_congr rfl fun t _ => SF.neg_val (u r') {t}
          _ = -(∑ t ∈ T, (u r').val {t}) := Finset.sum_neg_distrib (fun t => (u r').val {t})
      rw [hneg_sum]
      ring
    rw [hfactor] at hT_ne
    have hr_ne : 1 - ((∑ t ∈ T, (u r).val {t}) - v r) ^ 2 ≠ 0 := by
      intro h0
      exact hT_ne (Finset.prod_eq_zero (Finset.mem_univ r) h0)
    exact sub_eq_zero.mp (zmod3_eq_zero_of_one_sub_sq_ne_zero _ hr_ne)
  -- Pull back T ⊆ allVars along (i, j) ↦ i * n + j to get S : Finset (Fin 4 × Fin n)
  let S : Finset (Fin 4 × Fin n) := Finset.univ.filter (fun x => x.1.val * n + x.2.val ∈ T)
  have hS_image : S.image (fun x : Fin 4 × Fin n => x.1.val * n + x.2.val) = T := by
    ext t
    simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hxT, rfl⟩; exact hxT
    · intro htT
      rcases Finset.mem_image.mp (hT_sub htT) with ⟨x, _, rfl⟩
      exact ⟨x, htT, rfl⟩
  have hu_val : ∀ (r : Fin n) (x : Fin 4 × Fin n), (u r).val {x.1.val * n + x.2.val} = b x.1 x.2 r := by
    intro r x
    dsimp only [u]
    rw [SF.map_sum_val, Finset.sum_eq_single x.1]
    · rw [SF.map_sum_val, Finset.sum_eq_single x.2]
      · simp [SF.smul_val, SF.var, SF.monom_val]
      · intro j' _ hj'
        have hne : ({x.1.val * n + j'.val} : Finset ℕ) ≠ {x.1.val * n + x.2.val} := fun h =>
          hj' (hidx_inj x.1 x.1 j' x.2 (Finset.singleton_injective h)).2
        rw [SF.smul_val, SF.var, SF.monom_val, if_neg hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ x.2) h
    · intro i' _ hi'
      rw [SF.map_sum_val]
      refine Finset.sum_eq_zero fun j' _ => ?_
      have hne : ({i'.val * n + j'.val} : Finset ℕ) ≠ {x.1.val * n + x.2.val} := fun h =>
        hi' (hidx_inj i' x.1 j' x.2 (Finset.singleton_injective h)).1
      rw [SF.smul_val, SF.var, SF.monom_val, if_neg hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ x.1) h
  refine ⟨S, ?_⟩
  ext r
  rw [Finset.sum_apply, ← hT_coord r, ← hS_image, Finset.sum_image]
  · refine Finset.sum_congr rfl fun x _ => (hu_val r x).symm
  · intro x _ y _ h
    have ⟨h1, h2⟩ := hidx_inj x.1 y.1 x.2 y.2 h
    exact Prod.ext h1 h2

end

end OMA.AdditiveBasisZ3

theorem OMA.solution : OMA.R_opg_the_additive_basis_conjecture_R1.H1 := by
  refine ⟨3, fun n hn b _ v => ?_⟩
  exact OMA.AdditiveBasisZ3.additive_basis_zmod3_four n (by omega) b v

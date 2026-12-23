import OMAStatements.S_mo_162183

open OMA.S_mo_162183

-- ============================================================================
-- Section 1: Elementary Rat helpers
-- ============================================================================

private theorem rat_sq_nonneg (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have hna : 0 ≤ -a := by grind
    have hm : 0 ≤ (-a) * (-a) := Rat.mul_nonneg hna hna
    have heq : (-a) * (-a) = a * a := by grind
    rw [heq] at hm
    exact hm

private theorem rat_sq_eq_zero (a : Rat) (h : a * a = 0) : a = 0 := by
  by_cases ha : a = 0
  · exact ha
  · have h1 : (a * a) * a⁻¹ = 0 * a⁻¹ := by rw [h]
    have h2 : (a * a) * a⁻¹ = a * (a * a⁻¹) := Rat.mul_assoc a a a⁻¹
    rw [h2, Rat.mul_inv_cancel a ha] at h1
    grind

private theorem rat_sum2_eq_zero {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 0) :
    a = 0 ∧ b = 0 := by
  have ha0 : a ≤ 0 := by grind
  have hb0 : b ≤ 0 := by grind
  exact ⟨Rat.le_antisymm ha0 ha, Rat.le_antisymm hb0 hb⟩

-- ============================================================================
-- Section 2: Rational Octonions 𝕆_ℚ — Normed Alternative Non-Associative Division Algebra
-- ============================================================================

private theorem octNorm_eq_zero (x : OctQ) (h : octNorm x = 0) : x = octZero := by
  cases x with | mk c0 c1 c2 c3 c4 c5 c6 c7 =>
  unfold octNorm at h
  dsimp only at h
  have h0 := rat_sq_nonneg c0
  have h1 := rat_sq_nonneg c1
  have h2 := rat_sq_nonneg c2
  have h3 := rat_sq_nonneg c3
  have h4 := rat_sq_nonneg c4
  have h5 := rat_sq_nonneg c5
  have h6 := rat_sq_nonneg c6
  have h7 := rat_sq_nonneg c7
  have e0 : c0 = 0 := rat_sq_eq_zero c0 (by grind)
  have e1 : c1 = 0 := rat_sq_eq_zero c1 (by grind)
  have e2 : c2 = 0 := rat_sq_eq_zero c2 (by grind)
  have e3 : c3 = 0 := rat_sq_eq_zero c3 (by grind)
  have e4 : c4 = 0 := rat_sq_eq_zero c4 (by grind)
  have e5 : c5 = 0 := rat_sq_eq_zero c5 (by grind)
  have e6 : c6 = 0 := rat_sq_eq_zero c6 (by grind)
  have e7 : c7 = 0 := rat_sq_eq_zero c7 (by grind)
  subst e0 e1 e2 e3 e4 e5 e6 e7
  rfl

private theorem octNorm_ne_zero {x : OctQ} (hx : x ≠ octZero) : octNorm x ≠ 0 :=
  fun h => hx (octNorm_eq_zero x h)

private theorem octNorm_mul (x y : OctQ) : octNorm (octMul x y) = octNorm x * octNorm y := by
  cases x with | mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  cases y with | mk b0 b1 b2 b3 b4 b5 b6 b7 =>
  unfold octNorm octMul
  dsimp only
  grind

private theorem oct_left_alt (x y : OctQ) : octMul x (octMul x y) = octMul (octMul x x) y := by
  cases x with | mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  cases y with | mk b0 b1 b2 b3 b4 b5 b6 b7 =>
  unfold octMul
  dsimp only
  congr 1 <;> grind

private theorem oct_right_alt (x y : OctQ) : octMul (octMul x y) y = octMul x (octMul y y) := by
  cases x with | mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  cases y with | mk b0 b1 b2 b3 b4 b5 b6 b7 =>
  unfold octMul
  dsimp only
  congr 1 <;> grind

private theorem oct_conj_mul_left (x y : OctQ) :
    octMul x (octMul ⟨x.c0, -x.c1, -x.c2, -x.c3, -x.c4, -x.c5, -x.c6, -x.c7⟩ y) =
    ⟨octNorm x * y.c0, octNorm x * y.c1, octNorm x * y.c2, octNorm x * y.c3,
     octNorm x * y.c4, octNorm x * y.c5, octNorm x * y.c6, octNorm x * y.c7⟩ := by
  cases x with | mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  cases y with | mk b0 b1 b2 b3 b4 b5 b6 b7 =>
  unfold octMul octNorm
  dsimp only
  congr 1 <;> grind

private theorem oct_conj_mul_right (x y : OctQ) :
    octMul (octMul y x) ⟨x.c0, -x.c1, -x.c2, -x.c3, -x.c4, -x.c5, -x.c6, -x.c7⟩ =
    ⟨octNorm x * y.c0, octNorm x * y.c1, octNorm x * y.c2, octNorm x * y.c3,
     octNorm x * y.c4, octNorm x * y.c5, octNorm x * y.c6, octNorm x * y.c7⟩ := by
  cases x with | mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  cases y with | mk b0 b1 b2 b3 b4 b5 b6 b7 =>
  unfold octMul octNorm
  dsimp only
  congr 1 <;> grind

private theorem oct_mul_scale_right (r : Rat) (x y : OctQ) :
    octMul x ⟨y.c0 * r, y.c1 * r, y.c2 * r, y.c3 * r, y.c4 * r, y.c5 * r, y.c6 * r, y.c7 * r⟩ =
    ⟨(octMul x y).c0 * r, (octMul x y).c1 * r, (octMul x y).c2 * r, (octMul x y).c3 * r,
     (octMul x y).c4 * r, (octMul x y).c5 * r, (octMul x y).c6 * r, (octMul x y).c7 * r⟩ := by
  cases x with | mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  cases y with | mk b0 b1 b2 b3 b4 b5 b6 b7 =>
  unfold octMul
  dsimp only
  congr 1 <;> grind

private theorem oct_mul_scale_left (r : Rat) (x y : OctQ) :
    octMul ⟨x.c0 * r, x.c1 * r, x.c2 * r, x.c3 * r, x.c4 * r, x.c5 * r, x.c6 * r, x.c7 * r⟩ y =
    ⟨(octMul x y).c0 * r, (octMul x y).c1 * r, (octMul x y).c2 * r, (octMul x y).c3 * r,
     (octMul x y).c4 * r, (octMul x y).c5 * r, (octMul x y).c6 * r, (octMul x y).c7 * r⟩ := by
  cases x with | mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  cases y with | mk b0 b1 b2 b3 b4 b5 b6 b7 =>
  unfold octMul
  dsimp only
  congr 1 <;> grind

private theorem oct_mul_inv_cancel_left (x y : OctQ) (hx : x ≠ octZero) :
    octMul x (octMul (octInv x) y) = y := by
  have hn : octNorm x ≠ 0 := octNorm_ne_zero hx
  let cx : OctQ := ⟨x.c0, -x.c1, -x.c2, -x.c3, -x.c4, -x.c5, -x.c6, -x.c7⟩
  have hinv : octInv x = ⟨cx.c0 * (octNorm x)⁻¹, cx.c1 * (octNorm x)⁻¹, cx.c2 * (octNorm x)⁻¹,
    cx.c3 * (octNorm x)⁻¹, cx.c4 * (octNorm x)⁻¹, cx.c5 * (octNorm x)⁻¹,
    cx.c6 * (octNorm x)⁻¹, cx.c7 * (octNorm x)⁻¹⟩ := by
    unfold octInv; dsimp only [cx]; congr 1
  rw [hinv, oct_mul_scale_left, oct_mul_scale_right, oct_conj_mul_left]
  cases y with | mk b0 b1 b2 b3 b4 b5 b6 b7 =>
  dsimp only
  have hcancel : ∀ b : Rat, (octNorm x * b) * (octNorm x)⁻¹ = b := fun b => by
    have h1 : (octNorm x * b) * (octNorm x)⁻¹ = b * (octNorm x * (octNorm x)⁻¹) := by grind
    rw [h1, Rat.mul_inv_cancel (octNorm x) hn]
    grind
  congr 1 <;> exact hcancel _

private theorem oct_inv_mul_cancel_right (x y : OctQ) (hx : x ≠ octZero) :
    octMul (octMul y x) (octInv x) = y := by
  have hn : octNorm x ≠ 0 := octNorm_ne_zero hx
  let cx : OctQ := ⟨x.c0, -x.c1, -x.c2, -x.c3, -x.c4, -x.c5, -x.c6, -x.c7⟩
  have hinv : octInv x = ⟨cx.c0 * (octNorm x)⁻¹, cx.c1 * (octNorm x)⁻¹, cx.c2 * (octNorm x)⁻¹,
    cx.c3 * (octNorm x)⁻¹, cx.c4 * (octNorm x)⁻¹, cx.c5 * (octNorm x)⁻¹,
    cx.c6 * (octNorm x)⁻¹, cx.c7 * (octNorm x)⁻¹⟩ := by
    unfold octInv; dsimp only [cx]; congr 1
  rw [hinv, oct_mul_scale_right, oct_conj_mul_right]
  cases y with | mk b0 b1 b2 b3 b4 b5 b6 b7 =>
  dsimp only
  have hcancel : ∀ b : Rat, (octNorm x * b) * (octNorm x)⁻¹ = b := fun b => by
    have h1 : (octNorm x * b) * (octNorm x)⁻¹ = b * (octNorm x * (octNorm x)⁻¹) := by grind
    rw [h1, Rat.mul_inv_cancel (octNorm x) hn]
    grind
  congr 1 <;> exact hcancel _

private theorem oct_isAltDivAlg : IsAltDivAlg octOps := by
  refine ⟨by intro h; injection h with h0; exact absurd h0 (by decide),
    fun x y z => by cases x; cases y; cases z; unfold octOps octAdd; dsimp only; congr 1 <;> grind,
    fun x y => by cases x; cases y; unfold octOps octAdd; dsimp only; congr 1 <;> grind,
    fun x => by cases x; unfold octOps octAdd octZero; dsimp only; congr 1 <;> grind,
    fun x => by cases x; unfold octOps octAdd octNeg octZero; dsimp only; congr 1 <;> grind,
    fun x => by cases x; unfold octOps octMul octOne; dsimp only; congr 1 <;> grind,
    fun x => by cases x; unfold octOps octMul octOne; dsimp only; congr 1 <;> grind,
    fun x y z => by cases x; cases y; cases z; unfold octOps octMul octAdd; dsimp only; congr 1 <;> grind,
    fun x y z => by cases x; cases y; cases z; unfold octOps octMul octAdd; dsimp only; congr 1 <;> grind,
    oct_left_alt, oct_right_alt,
    fun x hx => by
      have h := oct_mul_inv_cancel_left x octOne hx
      have hone : octMul (octInv x) octOne = octInv x := by
        cases octInv x; unfold octMul octOne; dsimp only; congr 1 <;> grind
      rw [hone] at h
      exact h,
    fun (x : OctQ) hx => by
      have hn : octNorm x ≠ 0 := octNorm_ne_zero hx
      let cx : OctQ := ⟨x.c0, -x.c1, -x.c2, -x.c3, -x.c4, -x.c5, -x.c6, -x.c7⟩
      have hinv : octInv x = ⟨cx.c0 * (octNorm x)⁻¹, cx.c1 * (octNorm x)⁻¹, cx.c2 * (octNorm x)⁻¹,
        cx.c3 * (octNorm x)⁻¹, cx.c4 * (octNorm x)⁻¹, cx.c5 * (octNorm x)⁻¹,
        cx.c6 * (octNorm x)⁻¹, cx.c7 * (octNorm x)⁻¹⟩ := by
        unfold octInv; dsimp only [cx]; congr 1
      have hcx : octMul cx x = ⟨octNorm x, 0, 0, 0, 0, 0, 0, 0⟩ := by
        cases x; unfold octMul octNorm; dsimp only [cx]; congr 1 <;> grind
      show octMul (octInv x) x = octOne
      rw [hinv, oct_mul_scale_left, hcx]
      unfold octOne
      dsimp only
      congr 1
      · exact Rat.mul_inv_cancel (octNorm x) hn
      all_goals grind,
    oct_mul_inv_cancel_left, oct_inv_mul_cancel_right⟩

private theorem oct_not_assoc : ¬ IsAssoc octOps := by
  intro hassoc
  have h := hassoc ⟨0,1,0,0,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩
  unfold octOps octMul at h
  dsimp only at h
  injection h with _ _ _ _ _ _ _ h7
  exact absurd h7 (by grind)

-- ============================================================================
-- Section 3: Associative Division Algebras Satisfy Affine Desargues
-- ============================================================================

private theorem alg_zero_add {A : AlgOps} (hA : IsAltDivAlg A) (x : A.Carrier) :
    A.add A.zero x = x := by
  rw [hA.2.2.1, hA.2.2.2.1]

private theorem alg_neg_add {A : AlgOps} (hA : IsAltDivAlg A) (x : A.Carrier) :
    A.add (A.neg x) x = A.zero := by
  rw [hA.2.2.1, hA.2.2.2.2.1]

private theorem alg_add_left_cancel {A : AlgOps} (hA : IsAltDivAlg A) {a b c : A.Carrier}
    (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← hA.2.1, ← hA.2.1, alg_neg_add hA, alg_zero_add hA, alg_zero_add hA] at h1
  exact h1

private theorem alg_add_right_cancel {A : AlgOps} (hA : IsAltDivAlg A) {a b c : A.Carrier}
    (h : A.add a c = A.add b c) : a = b := by
  rw [hA.2.2.1 a c, hA.2.2.1 b c] at h
  exact alg_add_left_cancel hA h

private theorem alg_mul_zero {A : AlgOps} (hA : IsAltDivAlg A) (x : A.Carrier) :
    A.mul x A.zero = A.zero := by
  have h1 : A.add (A.mul x A.zero) (A.mul x A.zero) = A.add (A.mul x A.zero) A.zero := by
    rw [← hA.2.2.2.2.2.2.2.1, hA.2.2.2.1, hA.2.2.2.1]
  exact alg_add_left_cancel hA h1

private theorem alg_zero_mul {A : AlgOps} (hA : IsAltDivAlg A) (x : A.Carrier) :
    A.mul A.zero x = A.zero := by
  have h1 : A.add (A.mul A.zero x) (A.mul A.zero x) = A.add (A.mul A.zero x) A.zero := by
    rw [← hA.2.2.2.2.2.2.2.2.1, hA.2.2.2.1, hA.2.2.2.1]
  exact alg_add_left_cancel hA h1

private theorem alg_mul_neg {A : AlgOps} (hA : IsAltDivAlg A) (x y : A.Carrier) :
    A.mul x (A.neg y) = A.neg (A.mul x y) := by
  have h1 : A.add (A.mul x y) (A.mul x (A.neg y)) = A.add (A.mul x y) (A.neg (A.mul x y)) := by
    rw [← hA.2.2.2.2.2.2.2.1, hA.2.2.2.2.1, alg_mul_zero hA, hA.2.2.2.2.1]
  exact alg_add_left_cancel hA h1

private theorem alg_neg_mul {A : AlgOps} (hA : IsAltDivAlg A) (x y : A.Carrier) :
    A.mul (A.neg x) y = A.neg (A.mul x y) := by
  have h1 : A.add (A.mul x y) (A.mul (A.neg x) y) = A.add (A.mul x y) (A.neg (A.mul x y)) := by
    rw [← hA.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.1, alg_zero_mul hA, hA.2.2.2.2.1]
  exact alg_add_left_cancel hA h1

private theorem alg_sub_eq_zero {A : AlgOps} (hA : IsAltDivAlg A) {x y : A.Carrier}
    (h : A.add x (A.neg y) = A.zero) : x = y := by
  have h1 : A.add x (A.neg y) = A.add y (A.neg y) := by rw [h, hA.2.2.2.2.1]
  exact alg_add_right_cancel hA h1

private theorem alg_sub_add_cancel {A : AlgOps} (hA : IsAltDivAlg A) (x y : A.Carrier) :
    A.add (A.add x (A.neg y)) y = x := by
  rw [hA.2.1, alg_neg_add hA, hA.2.2.2.1]

private theorem alg_sub_sub {A : AlgOps} (hA : IsAltDivAlg A) (x y z : A.Carrier) :
    A.add (A.add x (A.neg z)) (A.neg (A.add y (A.neg z))) = A.add x (A.neg y) := by
  apply alg_add_right_cancel hA (c := A.add y (A.neg z))
  rw [alg_sub_add_cancel hA]
  rw [hA.2.1 x (A.neg y) (A.add y (A.neg z)), ← hA.2.1 (A.neg y) y (A.neg z),
    alg_neg_add hA, alg_zero_add hA]

private theorem alg_add_sub_add {A : AlgOps} (hA : IsAltDivAlg A) (x y z : A.Carrier) :
    A.add (A.add x z) (A.neg (A.add y z)) = A.add x (A.neg y) := by
  apply alg_add_right_cancel hA (c := A.add y z)
  rw [alg_sub_add_cancel hA]
  rw [hA.2.1 x (A.neg y) (A.add y z), ← hA.2.1 (A.neg y) y z,
    alg_neg_add hA, alg_zero_add hA]

private theorem alg_add_add_neg {A : AlgOps} (hA : IsAltDivAlg A) (x y : A.Carrier) :
    A.add (A.add x y) (A.neg x) = y := by
  rw [hA.2.2.1 x y, hA.2.1, hA.2.2.2.2.1, hA.2.2.2.1]

private theorem assoc_mul_left_cancel {A : AlgOps} (hA : IsAltDivAlg A) (hAssoc : IsAssoc A)
    {a x y : A.Carrier} (ha : a ≠ A.zero) (h : A.mul a x = A.mul a y) : x = y := by
  have h1 := congrArg (A.mul (A.inv a)) h
  rw [← hAssoc, ← hAssoc, hA.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha,
    hA.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.1] at h1
  exact h1

private theorem assoc_mul_right_cancel {A : AlgOps} (hA : IsAltDivAlg A) (hAssoc : IsAssoc A)
    {a x y : A.Carrier} (ha : a ≠ A.zero) (h : A.mul x a = A.mul y a) : x = y := by
  have h1 := congrArg (fun z => A.mul z (A.inv a)) h
  rw [hAssoc, hAssoc, hA.2.2.2.2.2.2.2.2.2.2.2.1 a ha,
    hA.2.2.2.2.2.1, hA.2.2.2.2.2.1] at h1
  exact h1

private theorem assoc_mul_ne_zero {A : AlgOps} (hA : IsAltDivAlg A) (hAssoc : IsAssoc A)
    {a b : A.Carrier} (ha : a ≠ A.zero) (hb : b ≠ A.zero) : A.mul a b ≠ A.zero := by
  intro h0
  have : A.mul a b = A.mul a A.zero := by rw [h0, alg_mul_zero hA]
  exact hb (assoc_mul_left_cancel hA hAssoc ha this)

private theorem assoc_inv_ne_zero {A : AlgOps} (hA : IsAltDivAlg A) {a : A.Carrier}
    (ha : a ≠ A.zero) : A.inv a ≠ A.zero := by
  intro h0
  have hm := hA.2.2.2.2.2.2.2.2.2.2.2.1 a ha
  rw [h0, alg_mul_zero hA] at hm
  exact hA.1 hm.symm

private theorem affPlane_line_unique {A : AlgOps} (hA : IsAltDivAlg A) (hAssoc : IsAssoc A)
    {p q : A.Carrier × A.Carrier} {l₁ l₂ : AffLine A.Carrier}
    (hpq : p ≠ q)
    (hp1 : (affPlane A).onLine p l₁) (hq1 : (affPlane A).onLine q l₁)
    (hp2 : (affPlane A).onLine p l₂) (hq2 : (affPlane A).onLine q l₂) : l₁ = l₂ := by
  cases l₁ with
  | vert c₁ =>
    dsimp only [affPlane] at hp1 hq1
    cases l₂ with
    | vert c₂ =>
      dsimp only [affPlane] at hp2
      rw [← hp1, ← hp2]
    | nonvert m₂ b₂ =>
      dsimp only [affPlane] at hp2 hq2
      have hx : p.1 = q.1 := by rw [hp1, hq1]
      have hy : p.2 = q.2 := by rw [hp2, hq2, hx]
      exact False.elim (hpq (Prod.ext hx hy))
  | nonvert m₁ b₁ =>
    dsimp only [affPlane] at hp1 hq1
    cases l₂ with
    | vert c₂ =>
      dsimp only [affPlane] at hp2 hq2
      have hx : p.1 = q.1 := by rw [hp2, hq2]
      have hy : p.2 = q.2 := by rw [hp1, hq1, hx]
      exact False.elim (hpq (Prod.ext hx hy))
    | nonvert m₂ b₂ =>
      dsimp only [affPlane] at hp2 hq2
      have hxne : A.add p.1 (A.neg q.1) ≠ A.zero := by
        intro h0
        have hx : p.1 = q.1 := alg_sub_eq_zero hA h0
        have hy : p.2 = q.2 := by rw [hp1, hq1, hx]
        exact hpq (Prod.ext hx hy)
      have hdy1 : A.add p.2 (A.neg q.2) = A.mul m₁ (A.add p.1 (A.neg q.1)) := by
        rw [hp1, hq1, alg_add_sub_add hA, hA.2.2.2.2.2.2.2.1, alg_mul_neg hA]
      have hdy2 : A.add p.2 (A.neg q.2) = A.mul m₂ (A.add p.1 (A.neg q.1)) := by
        rw [hp2, hq2, alg_add_sub_add hA, hA.2.2.2.2.2.2.2.1, alg_mul_neg hA]
      have hm : m₁ = m₂ := assoc_mul_right_cancel hA hAssoc hxne (hdy1.symm.trans hdy2)
      subst hm
      have hb : b₁ = b₂ := alg_add_left_cancel hA (hp1.symm.trans hp2)
      subst hb
      rfl

private theorem ray_right_scalar {A : AlgOps} (hA : IsAltDivAlg A) (hAssoc : IsAssoc A)
    {O P₁ P₂ : A.Carrier × A.Carrier} {R : AffLine A.Carrier}
    (hO : (affPlane A).onLine O R) (h1 : (affPlane A).onLine P₁ R) (h2 : (affPlane A).onLine P₂ R)
    (hne1 : P₁ ≠ O) (hne2 : P₂ ≠ O) :
    ∃ c : A.Carrier, c ≠ A.zero ∧
      A.add P₂.1 (A.neg O.1) = A.mul (A.add P₁.1 (A.neg O.1)) c ∧
      A.add P₂.2 (A.neg O.2) = A.mul (A.add P₁.2 (A.neg O.2)) c := by
  cases R with
  | vert x0 =>
    dsimp only [affPlane] at hO h1 h2
    have hx1 : A.add P₁.1 (A.neg O.1) = A.zero := by rw [h1, hO, hA.2.2.2.2.1]
    have hx2 : A.add P₂.1 (A.neg O.1) = A.zero := by rw [h2, hO, hA.2.2.2.2.1]
    have hy1_ne : A.add P₁.2 (A.neg O.2) ≠ A.zero := by
      intro h0
      exact hne1 (Prod.ext (h1.trans hO.symm) (alg_sub_eq_zero hA h0))
    have hy2_ne : A.add P₂.2 (A.neg O.2) ≠ A.zero := by
      intro h0
      exact hne2 (Prod.ext (h2.trans hO.symm) (alg_sub_eq_zero hA h0))
    refine ⟨A.mul (A.inv (A.add P₁.2 (A.neg O.2))) (A.add P₂.2 (A.neg O.2)),
      assoc_mul_ne_zero hA hAssoc (assoc_inv_ne_zero hA hy1_ne) hy2_ne, ?_, ?_⟩
    · rw [hx1, hx2, alg_zero_mul hA]
    · rw [← hAssoc, hA.2.2.2.2.2.2.2.2.2.2.2.1 _ hy1_ne, hA.2.2.2.2.2.2.1]
  | nonvert m b =>
    dsimp only [affPlane] at hO h1 h2
    have hdy1 : A.add P₁.2 (A.neg O.2) = A.mul m (A.add P₁.1 (A.neg O.1)) := by
      rw [h1, hO, alg_add_sub_add hA, hA.2.2.2.2.2.2.2.1, alg_mul_neg hA]
    have hdy2 : A.add P₂.2 (A.neg O.2) = A.mul m (A.add P₂.1 (A.neg O.1)) := by
      rw [h2, hO, alg_add_sub_add hA, hA.2.2.2.2.2.2.2.1, alg_mul_neg hA]
    have hx1_ne : A.add P₁.1 (A.neg O.1) ≠ A.zero := by
      intro h0
      have hx : P₁.1 = O.1 := alg_sub_eq_zero hA h0
      have hy : P₁.2 = O.2 := by rw [h1, hO, hx]
      exact hne1 (Prod.ext hx hy)
    have hx2_ne : A.add P₂.1 (A.neg O.1) ≠ A.zero := by
      intro h0
      have hx : P₂.1 = O.1 := alg_sub_eq_zero hA h0
      have hy : P₂.2 = O.2 := by rw [h2, hO, hx]
      exact hne2 (Prod.ext hx hy)
    let c := A.mul (A.inv (A.add P₁.1 (A.neg O.1))) (A.add P₂.1 (A.neg O.1))
    have hc_ne : c ≠ A.zero :=
      assoc_mul_ne_zero hA hAssoc (assoc_inv_ne_zero hA hx1_ne) hx2_ne
    have hxc : A.add P₂.1 (A.neg O.1) = A.mul (A.add P₁.1 (A.neg O.1)) c := by
      dsimp only [c]
      rw [← hAssoc, hA.2.2.2.2.2.2.2.2.2.2.2.1 _ hx1_ne, hA.2.2.2.2.2.2.1]
    refine ⟨c, hc_ne, hxc, ?_⟩
    rw [hdy1, hdy2, hxc, hAssoc]

private theorem parallel_side_eq_scalar {A : AlgOps} (hA : IsAltDivAlg A) (hAssoc : IsAssoc A)
    {O P₁ P₂ Q₁ Q₂ : A.Carrier × A.Carrier} {R_P R_Q L₁ L₂ : AffLine A.Carrier}
    {cP cQ : A.Carrier}
    (hOP : (affPlane A).onLine O R_P) (hOQ : (affPlane A).onLine O R_Q) (hRne : R_P ≠ R_Q)
    (hP1 : (affPlane A).onLine P₁ R_P) (hQ1 : (affPlane A).onLine Q₁ R_Q)
    (hneP1 : P₁ ≠ O) (hneQ1 : Q₁ ≠ O)
    (hPx : A.add P₂.1 (A.neg O.1) = A.mul (A.add P₁.1 (A.neg O.1)) cP)
    (hPy : A.add P₂.2 (A.neg O.2) = A.mul (A.add P₁.2 (A.neg O.2)) cP)
    (hQx : A.add Q₂.1 (A.neg O.1) = A.mul (A.add Q₁.1 (A.neg O.1)) cQ)
    (hQy : A.add Q₂.2 (A.neg O.2) = A.mul (A.add Q₁.2 (A.neg O.2)) cQ)
    (hL1P : (affPlane A).onLine P₁ L₁) (hL1Q : (affPlane A).onLine Q₁ L₁)
    (hL2P : (affPlane A).onLine P₂ L₂) (hL2Q : (affPlane A).onLine Q₂ L₂)
    (hpar : (affPlane A).parallel L₁ L₂) : cP = cQ := by
  cases L₁ with
  | vert x1 =>
    cases L₂ with
    | nonvert _ _ => exact False.elim hpar
    | vert x2 =>
      dsimp only [affPlane] at hL1P hL1Q hL2P hL2Q
      have hu_eq_v : A.add P₁.1 (A.neg O.1) = A.add Q₁.1 (A.neg O.1) := by rw [hL1P, hL1Q]
      have hmul : A.mul (A.add P₁.1 (A.neg O.1)) cP = A.mul (A.add P₁.1 (A.neg O.1)) cQ := by
        rw [← hPx, hu_eq_v, ← hQx, hL2P, hL2Q]
      have hu_ne : A.add P₁.1 (A.neg O.1) ≠ A.zero := by
        intro h0
        have hp1 : P₁.1 = O.1 := alg_sub_eq_zero hA h0
        have hq1 : Q₁.1 = O.1 := by rw [hL1Q, ← hL1P, hp1]
        have hRP : R_P = .vert O.1 :=
          affPlane_line_unique hA hAssoc hneP1 hP1 hOP hp1 rfl
        have hRQ : R_Q = .vert O.1 :=
          affPlane_line_unique hA hAssoc hneQ1 hQ1 hOQ hq1 rfl
        exact hRne (hRP.trans hRQ.symm)
      exact assoc_mul_left_cancel hA hAssoc hu_ne hmul
  | nonvert m b1 =>
    cases L₂ with
    | vert _ => exact False.elim hpar
    | nonvert m2 b2 =>
      dsimp only [affPlane] at hpar hL1P hL1Q hL2P hL2Q
      subst hpar
      let u1 := A.add P₁.1 (A.neg O.1)
      let u2 := A.add P₁.2 (A.neg O.2)
      let v1 := A.add Q₁.1 (A.neg O.1)
      let v2 := A.add Q₁.2 (A.neg O.2)
      let w := A.add u2 (A.neg (A.mul m u1))
      have hw_eq : A.add v2 (A.neg (A.mul m v1)) = w := by
        -- From P₁, Q₁ on y = m x + b1:
        -- P₁.2 - m*P₁.1 = b1 = Q₁.2 - m*Q₁.1
        have h1 : A.add P₁.2 (A.neg (A.mul m P₁.1)) = b1 := by
          rw [hL1P, alg_add_add_neg hA]
        have h2 : A.add Q₁.2 (A.neg (A.mul m Q₁.1)) = b1 := by
          rw [hL1Q, alg_add_add_neg hA]
        have hP : A.add u2 (A.neg (A.mul m u1)) = A.add b1 (A.neg (A.add O.2 (A.neg (A.mul m O.1)))) := by
          dsimp only [u1, u2]
          apply alg_add_right_cancel hA (c := A.add O.2 (A.neg (A.mul m O.1)))
          rw [alg_sub_add_cancel hA]
          rw [hA.2.2.2.2.2.2.2.1, alg_mul_neg hA]
          apply alg_add_right_cancel hA (c := A.mul m P₁.1)
          rw [← h1, alg_sub_add_cancel hA]
          -- rearrange (P1.2 - O.2) + (-(m*P1.1 - m*O.1)) + (O.2 - m*O.1) + m*P1.1 = P1.2
          have hneg : A.neg (A.add (A.mul m P₁.1) (A.neg (A.mul m O.1))) =
                      A.add (A.mul m O.1) (A.neg (A.mul m P₁.1)) := by
            apply alg_add_left_cancel hA (a := A.add (A.mul m P₁.1) (A.neg (A.mul m O.1)))
            rw [hA.2.2.2.2.1]
            rw [hA.2.1, ← hA.2.1 (A.neg (A.mul m O.1)), alg_neg_add hA, alg_zero_add hA,
              hA.2.2.2.2.1]
          rw [hneg]
          -- ((P1.2 - O.2) + (m*O.1 - m*P1.1)) + (O.2 - m*O.1) + m*P1.1
          have step1 : A.add (A.add (A.add P₁.2 (A.neg O.2)) (A.add (A.mul m O.1) (A.neg (A.mul m P₁.1))))
                             (A.add O.2 (A.neg (A.mul m O.1))) =
                       A.add P₁.2 (A.neg (A.mul m P₁.1)) := by
            rw [hA.2.1 (A.add P₁.2 (A.neg O.2)), hA.2.2.1 (A.add (A.mul m O.1) (A.neg (A.mul m P₁.1))),
              hA.2.1 O.2 (A.neg (A.mul m O.1)), ← hA.2.1 (A.neg (A.mul m O.1)) (A.mul m O.1),
              alg_neg_add hA, alg_zero_add hA, ← hA.2.1 (A.add P₁.2 (A.neg O.2)) O.2,
              alg_sub_add_cancel hA]
          rw [step1, alg_sub_add_cancel hA]
        have hQ : A.add v2 (A.neg (A.mul m v1)) = A.add b1 (A.neg (A.add O.2 (A.neg (A.mul m O.1)))) := by
          dsimp only [v1, v2]
          apply alg_add_right_cancel hA (c := A.add O.2 (A.neg (A.mul m O.1)))
          rw [alg_sub_add_cancel hA]
          rw [hA.2.2.2.2.2.2.2.1, alg_mul_neg hA]
          apply alg_add_right_cancel hA (c := A.mul m Q₁.1)
          rw [← h2, alg_sub_add_cancel hA]
          have hneg : A.neg (A.add (A.mul m Q₁.1) (A.neg (A.mul m O.1))) =
                      A.add (A.mul m O.1) (A.neg (A.mul m Q₁.1)) := by
            apply alg_add_left_cancel hA (a := A.add (A.mul m Q₁.1) (A.neg (A.mul m O.1)))
            rw [hA.2.2.2.2.1]
            rw [hA.2.1, ← hA.2.1 (A.neg (A.mul m O.1)), alg_neg_add hA, alg_zero_add hA,
              hA.2.2.2.2.1]
          rw [hneg]
          have step1 : A.add (A.add (A.add Q₁.2 (A.neg O.2)) (A.add (A.mul m O.1) (A.neg (A.mul m Q₁.1))))
                             (A.add O.2 (A.neg (A.mul m O.1))) =
                       A.add Q₁.2 (A.neg (A.mul m Q₁.1)) := by
            rw [hA.2.1 (A.add Q₁.2 (A.neg O.2)), hA.2.2.1 (A.add (A.mul m O.1) (A.neg (A.mul m Q₁.1))),
              hA.2.1 O.2 (A.neg (A.mul m O.1)), ← hA.2.1 (A.neg (A.mul m O.1)) (A.mul m O.1),
              alg_neg_add hA, alg_zero_add hA, ← hA.2.1 (A.add Q₁.2 (A.neg O.2)) O.2,
              alg_sub_add_cancel hA]
          rw [step1, alg_sub_add_cancel hA]
        exact hQ.trans hP.symm
      have hmul : A.mul w cP = A.mul w cQ := by
        -- Similarly from P₂, Q₂ on y = m x + b2:
        have h1 : A.add P₂.2 (A.neg (A.mul m P₂.1)) = b2 := by
          rw [hL2P, alg_add_add_neg hA]
        have h2 : A.add Q₂.2 (A.neg (A.mul m Q₂.1)) = b2 := by
          rw [hL2Q, alg_add_add_neg hA]
        have hP2 : A.add (A.add P₂.2 (A.neg O.2)) (A.neg (A.mul m (A.add P₂.1 (A.neg O.1)))) =
                   A.add b2 (A.neg (A.add O.2 (A.neg (A.mul m O.1)))) := by
          apply alg_add_right_cancel hA (c := A.add O.2 (A.neg (A.mul m O.1)))
          rw [alg_sub_add_cancel hA]
          rw [hA.2.2.2.2.2.2.2.1, alg_mul_neg hA]
          apply alg_add_right_cancel hA (c := A.mul m P₂.1)
          rw [← h1, alg_sub_add_cancel hA]
          have hneg : A.neg (A.add (A.mul m P₂.1) (A.neg (A.mul m O.1))) =
                      A.add (A.mul m O.1) (A.neg (A.mul m P₂.1)) := by
            apply alg_add_left_cancel hA (a := A.add (A.mul m P₂.1) (A.neg (A.mul m O.1)))
            rw [hA.2.2.2.2.1]
            rw [hA.2.1, ← hA.2.1 (A.neg (A.mul m O.1)), alg_neg_add hA, alg_zero_add hA,
              hA.2.2.2.2.1]
          rw [hneg]
          have step1 : A.add (A.add (A.add P₂.2 (A.neg O.2)) (A.add (A.mul m O.1) (A.neg (A.mul m P₂.1))))
                             (A.add O.2 (A.neg (A.mul m O.1))) =
                       A.add P₂.2 (A.neg (A.mul m P₂.1)) := by
            rw [hA.2.1 (A.add P₂.2 (A.neg O.2)), hA.2.2.1 (A.add (A.mul m O.1) (A.neg (A.mul m P₂.1))),
              hA.2.1 O.2 (A.neg (A.mul m O.1)), ← hA.2.1 (A.neg (A.mul m O.1)) (A.mul m O.1),
              alg_neg_add hA, alg_zero_add hA, ← hA.2.1 (A.add P₂.2 (A.neg O.2)) O.2,
              alg_sub_add_cancel hA]
          rw [step1, alg_sub_add_cancel hA]
        have hQ2 : A.add (A.add Q₂.2 (A.neg O.2)) (A.neg (A.mul m (A.add Q₂.1 (A.neg O.1)))) =
                   A.add b2 (A.neg (A.add O.2 (A.neg (A.mul m O.1)))) := by
          apply alg_add_right_cancel hA (c := A.add O.2 (A.neg (A.mul m O.1)))
          rw [alg_sub_add_cancel hA]
          rw [hA.2.2.2.2.2.2.2.1, alg_mul_neg hA]
          apply alg_add_right_cancel hA (c := A.mul m Q₂.1)
          rw [← h2, alg_sub_add_cancel hA]
          have hneg : A.neg (A.add (A.mul m Q₂.1) (A.neg (A.mul m O.1))) =
                      A.add (A.mul m O.1) (A.neg (A.mul m Q₂.1)) := by
            apply alg_add_left_cancel hA (a := A.add (A.mul m Q₂.1) (A.neg (A.mul m O.1)))
            rw [hA.2.2.2.2.1]
            rw [hA.2.1, ← hA.2.1 (A.neg (A.mul m O.1)), alg_neg_add hA, alg_zero_add hA,
              hA.2.2.2.2.1]
          rw [hneg]
          have step1 : A.add (A.add (A.add Q₂.2 (A.neg O.2)) (A.add (A.mul m O.1) (A.neg (A.mul m Q₂.1))))
                             (A.add O.2 (A.neg (A.mul m O.1))) =
                       A.add Q₂.2 (A.neg (A.mul m Q₂.1)) := by
            rw [hA.2.1 (A.add Q₂.2 (A.neg O.2)), hA.2.2.1 (A.add (A.mul m O.1) (A.neg (A.mul m Q₂.1))),
              hA.2.1 O.2 (A.neg (A.mul m O.1)), ← hA.2.1 (A.neg (A.mul m O.1)) (A.mul m O.1),
              alg_neg_add hA, alg_zero_add hA, ← hA.2.1 (A.add Q₂.2 (A.neg O.2)) O.2,
              alg_sub_add_cancel hA]
          rw [step1, alg_sub_add_cancel hA]
        have hLHS : A.mul w cP = A.add (A.add P₂.2 (A.neg O.2)) (A.neg (A.mul m (A.add P₂.1 (A.neg O.1)))) := by
          dsimp only [w, u1, u2]
          rw [hA.2.2.2.2.2.2.2.2.1, alg_neg_mul hA, hAssoc, ← hPx, ← hPy]
        have hRHS : A.mul w cQ = A.add (A.add Q₂.2 (A.neg O.2)) (A.neg (A.mul m (A.add Q₂.1 (A.neg O.1)))) := by
          rw [← hw_eq]
          dsimp only [v1, v2]
          rw [hA.2.2.2.2.2.2.2.2.1, alg_neg_mul hA, hAssoc, ← hQx, ← hQy]
        rw [hLHS, hRHS, hP2, hQ2]
      have hw_ne : w ≠ A.zero := by
        intro hw0
        let bO := A.add O.2 (A.neg (A.mul m O.1))
        have hO_on : (affPlane A).onLine O (.nonvert m bO) := by
          dsimp only [affPlane, bO]
          rw [hA.2.2.1, alg_sub_add_cancel hA]
        have hP1_on : (affPlane A).onLine P₁ (.nonvert m bO) := by
          dsimp only [affPlane, bO]
          have hu : u2 = A.mul m u1 := alg_sub_eq_zero hA hw0
          dsimp only [u1, u2] at hu
          rw [hA.2.2.2.2.2.2.2.1, alg_mul_neg hA] at hu
          apply alg_add_right_cancel hA (c := A.neg O.2)
          rw [hu, hA.2.1, hA.2.2.1 (A.add O.2 (A.neg (A.mul m O.1))),
            ← hA.2.1 (A.neg O.2) O.2, alg_neg_add hA, alg_zero_add hA]
        have hQ1_on : (affPlane A).onLine Q₁ (.nonvert m bO) := by
          dsimp only [affPlane, bO]
          have hv : v2 = A.mul m v1 := alg_sub_eq_zero hA (hw_eq.trans hw0)
          dsimp only [v1, v2] at hv
          rw [hA.2.2.2.2.2.2.2.1, alg_mul_neg hA] at hv
          apply alg_add_right_cancel hA (c := A.neg O.2)
          rw [hv, hA.2.1, hA.2.2.1 (A.add O.2 (A.neg (A.mul m O.1))),
            ← hA.2.1 (A.neg O.2) O.2, alg_neg_add hA, alg_zero_add hA]
        have hRP : R_P = .nonvert m bO :=
          affPlane_line_unique hA hAssoc hneP1 hP1 hOP hP1_on hO_on
        have hRQ : R_Q = .nonvert m bO :=
          affPlane_line_unique hA hAssoc hneQ1 hQ1 hOQ hQ1_on hO_on
        exact hRne (hRP.trans hRQ.symm)
      exact assoc_mul_left_cancel hA hAssoc hw_ne hmul

private theorem assoc_desargues (D : AlgOps) (hD : IsAltDivAlg D) (hAssoc : IsAssoc D) :
    SatisfiesAffineDesargues (affPlane D) := by
  intro O A₁ B₁ C₁ A₂ B₂ C₂ R₁ R₂ R₃ L_AB1 L_AB2 L_BC1 L_BC2 L_AC1 L_AC2
    hOR1 hOR2 hOR3 hR12 hR23 hR13
    hA1R1 hA2R1 hB1R2 hB2R2 hC1R3 hC2R3
    hA1O hA2O hB1O hB2O hC1O hC2O
    hA1AB1 hB1AB1 hA2AB2 hB2AB2 hB1BC1 hC1BC1 hB2BC2 hC2BC2 hA1AC1 hC1AC1 hA2AC2 hC2AC2
    hparAB hparBC
  rcases ray_right_scalar hD hAssoc hOR1 hA1R1 hA2R1 hA1O hA2O with ⟨cA, hcA_ne, hAx, hAy⟩
  rcases ray_right_scalar hD hAssoc hOR2 hB1R2 hB2R2 hB1O hB2O with ⟨cB, _, hBx, hBy⟩
  rcases ray_right_scalar hD hAssoc hOR3 hC1R3 hC2R3 hC1O hC2O with ⟨cC, _, hCx, hCy⟩
  have hcAB : cA = cB :=
    parallel_side_eq_scalar hD hAssoc hOR1 hOR2 hR12 hA1R1 hB1R2 hA1O hB1O
      hAx hAy hBx hBy hA1AB1 hB1AB1 hA2AB2 hB2AB2 hparAB
  have hcBC : cB = cC :=
    parallel_side_eq_scalar hD hAssoc hOR2 hOR3 hR23 hB1R2 hC1R3 hB1O hC1O
      hBx hBy hCx hCy hB1BC1 hC1BC1 hB2BC2 hC2BC2 hparBC
  have hcAC : cA = cC := hcAB.trans hcBC
  rw [← hcAC] at hCx hCy
  have hAC1_ne : A₁ ≠ C₁ := by
    intro heq
    subst heq
    exact hR13 (affPlane_line_unique hD hAssoc hA1O hA1R1 hOR1 hC1R3 hOR3)
  have hAC2_ne : A₂ ≠ C₂ := by
    intro heq
    subst heq
    exact hR13 (affPlane_line_unique hD hAssoc hA2O hA2R1 hOR1 hC2R3 hOR3)
  have hdx : D.add C₂.1 (D.neg A₂.1) = D.mul (D.add C₁.1 (D.neg A₁.1)) cA := by
    rw [← alg_sub_sub hD C₂.1 A₂.1 O.1, hCx, hAx, ← alg_sub_sub hD C₁.1 A₁.1 O.1,
      ← alg_neg_mul hD, ← hD.2.2.2.2.2.2.2.2.1]
  have hdy : D.add C₂.2 (D.neg A₂.2) = D.mul (D.add C₁.2 (D.neg A₁.2)) cA := by
    rw [← alg_sub_sub hD C₂.2 A₂.2 O.2, hCy, hAy, ← alg_sub_sub hD C₁.2 A₁.2 O.2,
      ← alg_neg_mul hD, ← hD.2.2.2.2.2.2.2.2.1]
  cases L_AC1 with
  | vert x1 =>
    dsimp only [affPlane] at hA1AC1 hC1AC1
    have hdx1 : D.add C₁.1 (D.neg A₁.1) = D.zero := by rw [hC1AC1, hA1AC1, hD.2.2.2.2.1]
    have hdx2 : D.add C₂.1 (D.neg A₂.1) = D.zero := by rw [hdx, hdx1, alg_zero_mul hD]
    have hx2 : C₂.1 = A₂.1 := alg_sub_eq_zero hD hdx2
    cases L_AC2 with
    | vert _ => exact trivial
    | nonvert m2 b2 =>
      dsimp only [affPlane] at hA2AC2 hC2AC2
      have hy2 : C₂.2 = A₂.2 := by rw [hC2AC2, hA2AC2, hx2]
      exact False.elim (hAC2_ne (Prod.ext hx2.symm hy2.symm))
  | nonvert m1 b1 =>
    dsimp only [affPlane] at hA1AC1 hC1AC1
    have hdx1_ne : D.add C₁.1 (D.neg A₁.1) ≠ D.zero := by
      intro h0
      have hx1 : C₁.1 = A₁.1 := alg_sub_eq_zero hD h0
      have hy1 : C₁.2 = A₁.2 := by rw [hC1AC1, hA1AC1, hx1]
      exact hAC1_ne (Prod.ext hx1.symm hy1.symm)
    have hdx2_ne : D.add C₂.1 (D.neg A₂.1) ≠ D.zero := by
      rw [hdx]
      exact assoc_mul_ne_zero hD hAssoc hdx1_ne hcA_ne
    cases L_AC2 with
    | vert x2 =>
      dsimp only [affPlane] at hA2AC2 hC2AC2
      exact False.elim (hdx2_ne (by rw [hC2AC2, hA2AC2, hD.2.2.2.2.1]))
    | nonvert m2 b2 =>
      dsimp only [affPlane] at hA2AC2 hC2AC2 ⊢
      have hslope1 : D.add C₁.2 (D.neg A₁.2) = D.mul m1 (D.add C₁.1 (D.neg A₁.1)) := by
        rw [hC1AC1, hA1AC1, alg_add_sub_add hD, hD.2.2.2.2.2.2.2.1, alg_mul_neg hD]
      have hslope2 : D.add C₂.2 (D.neg A₂.2) = D.mul m2 (D.add C₂.1 (D.neg A₂.1)) := by
        rw [hC2AC2, hA2AC2, alg_add_sub_add hD, hD.2.2.2.2.2.2.2.1, alg_mul_neg hD]
      have hmeq : D.mul m1 (D.add C₂.1 (D.neg A₂.1)) = D.mul m2 (D.add C₂.1 (D.neg A₂.1)) := by
        rw [hdx, ← hAssoc, ← hslope1, ← hdy, hslope2, hdx]
      exact assoc_mul_right_cancel hD hAssoc hdx2_ne hmeq

-- ============================================================================
-- Section 4: Octonionic Moufang Plane Violates Affine Desargues & Embedding Obstruction
-- ============================================================================

private theorem oct_not_desargues : ¬ SatisfiesAffineDesargues (affPlane octOps) := by
  intro hdes
  let e0 : OctQ := octOne
  let e1 : OctQ := ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
  let e2 : OctQ := ⟨0, 0, 1, 0, 0, 0, 0, 0⟩
  let e3 : OctQ := ⟨0, 0, 0, 1, 0, 0, 0, 0⟩
  let e4 : OctQ := ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
  let e5 : OctQ := ⟨0, 0, 0, 0, 0, 1, 0, 0⟩
  let e7 : OctQ := ⟨0, 0, 0, 0, 0, 0, 0, -1⟩
  let mAB : OctQ := ⟨-1, 1, 0, 0, 0, 0, 0, 0⟩
  let mAC1 : OctQ := ⟨0, 0, 1, 1, 0, 0, 0, 0⟩
  let mAC2 : OctQ := ⟨0, 0, 1, -1, 0, 0, 0, 0⟩
  have hpar := hdes
    (octZero, octZero) (octZero, e0) (e0, e1) (e3, e1)
    (octZero, e4) (e4, e5) (e7, e5)
    (.vert octZero) (.nonvert e1 octZero) (.nonvert e2 octZero)
    (.nonvert mAB e0) (.nonvert mAB e4)
    (.nonvert octZero e1) (.nonvert octZero e5)
    (.nonvert mAC1 e0) (.nonvert mAC2 e4)
    rfl (by dsimp only [affPlane, octOps, octMul, octAdd, octZero, octOne, e0, e1, e2, e3, e4, e5, e7, mAB, mAC1, mAC2]; congr 1 <;> grind) (by dsimp only [affPlane, octOps, octMul, octAdd, octZero, octOne, e0, e1, e2, e3, e4, e5, e7, mAB, mAC1, mAC2]; congr 1 <;> grind)
    (by intro h; cases h) (by intro h; injection h with h1; injection h1 with _ h2; exact absurd h2 (by grind))
    (by intro h; cases h)
    rfl rfl (by dsimp only [affPlane, octOps, octMul, octAdd, octZero, octOne, e0, e1, e2, e3, e4, e5, e7, mAB, mAC1, mAC2]; congr 1 <;> grind) (by dsimp only [affPlane, octOps, octMul, octAdd, octZero, octOne, e0, e1, e2, e3, e4, e5, e7, mAB, mAC1, mAC2]; congr 1 <;> grind) (by dsimp only [affPlane, octOps, octMul, octAdd, octZero, octOne, e0, e1, e2, e3, e4, e5, e7, mAB, mAC1, mAC2]; congr 1 <;> grind) (by dsimp only [affPlane, octOps, octMul, octAdd, octZero, octOne, e0, e1, e2, e3, e4, e5, e7, mAB, mAC1, mAC2]; congr 1 <;> grind)
    (by intro h; injection h with _ h2; injection h2 with h0; exact absurd h0 (by grind))
    (by intro h; injection h with _ h2; injection h2 with _ _ _ _ h4; exact absurd h4 (by grind))
    (by intro h; injection h with h1 _; injection h1 with h0; exact absurd h0 (by grind))
    (by intro h; injection h with h1 _; injection h1 with _ _ _ _ h4; exact absurd h4 (by grind))
    (by intro h; injection h with h1 _; injection h1 with _ _ _ h3; exact absurd h3 (by grind))
    (by intro h; injection h with h1 _; injection h1 with _ _ _ _ _ _ _ h7; exact absurd h7 (by grind))
    (by dsimp only [affPlane, octOps, octMul, octAdd, octZero, octOne, e0, e1, e2, e3, e4, e5, e7, mAB, mAC1, mAC2]; congr 1 <;> grind) (by dsimp only [affPlane, octOps, octMul, octAdd, octZero, octOne, e0, e1, e2, e3, e4, e5, e7, mAB, mAC1, mAC2]; congr 1 <;> grind) (by dsimp only [affPlane, octOps, octMul, octAdd, octZero, octOne, e0, e1, e2, e3, e4, e5, e7, mAB, mAC1, mAC2]; congr 1 <;> grind) (by dsimp only [affPlane, octOps, octMul, octAdd, octZero, octOne, e0, e1, e2, e3, e4, e5, e7, mAB, mAC1, mAC2]; congr 1 <;> grind)
    (by dsimp only [affPlane, octOps, octMul, octAdd, octZero, octOne, e0, e1, e2, e3, e4, e5, e7, mAB, mAC1, mAC2]; congr 1 <;> grind) (by dsimp only [affPlane, octOps, octMul, octAdd, octZero, octOne, e0, e1, e2, e3, e4, e5, e7, mAB, mAC1, mAC2]; congr 1 <;> grind) (by dsimp only [affPlane, octOps, octMul, octAdd, octZero, octOne, e0, e1, e2, e3, e4, e5, e7, mAB, mAC1, mAC2]; congr 1 <;> grind) (by dsimp only [affPlane, octOps, octMul, octAdd, octZero, octOne, e0, e1, e2, e3, e4, e5, e7, mAB, mAC1, mAC2]; congr 1 <;> grind)
    (by dsimp only [affPlane, octOps, octMul, octAdd, octZero, octOne, e0, e1, e2, e3, e4, e5, e7, mAB, mAC1, mAC2]; congr 1 <;> grind) (by dsimp only [affPlane, octOps, octMul, octAdd, octZero, octOne, e0, e1, e2, e3, e4, e5, e7, mAB, mAC1, mAC2]; congr 1 <;> grind) (by dsimp only [affPlane, octOps, octMul, octAdd, octZero, octOne, e0, e1, e2, e3, e4, e5, e7, mAB, mAC1, mAC2]; congr 1 <;> grind) (by dsimp only [affPlane, octOps, octMul, octAdd, octZero, octOne, e0, e1, e2, e3, e4, e5, e7, mAB, mAC1, mAC2]; congr 1 <;> grind)
    rfl rfl
  dsimp only [affPlane, mAC1, mAC2] at hpar
  injection hpar with _ _ _ h3
  exact absurd h3 (by grind)

private theorem desargues_pullback {P₁ P₂ : IncPlane} (emb : PlaneEmbed P₁ P₂)
    (h₂ : SatisfiesAffineDesargues P₂) : SatisfiesAffineDesargues P₁ := by
  intro O A₁ B₁ C₁ A₂ B₂ C₂ R₁ R₂ R₃ L_AB1 L_AB2 L_BC1 L_BC2 L_AC1 L_AC2
    hOR1 hOR2 hOR3 hR12 hR23 hR13
    hA1R1 hA2R1 hB1R2 hB2R2 hC1R3 hC2R3
    hA1O hA2O hB1O hB2O hC1O hC2O
    hA1AB1 hB1AB1 hA2AB2 hB2AB2 hB1BC1 hC1BC1 hB2BC2 hC2BC2 hA1AC1 hC1AC1 hA2AC2 hC2AC2
    hparAB hparBC
  apply emb.reflPar
  exact h₂
    (emb.mapPt O) (emb.mapPt A₁) (emb.mapPt B₁) (emb.mapPt C₁)
    (emb.mapPt A₂) (emb.mapPt B₂) (emb.mapPt C₂)
    (emb.mapLine R₁) (emb.mapLine R₂) (emb.mapLine R₃)
    (emb.mapLine L_AB1) (emb.mapLine L_AB2)
    (emb.mapLine L_BC1) (emb.mapLine L_BC2)
    (emb.mapLine L_AC1) (emb.mapLine L_AC2)
    (emb.presOn O R₁ hOR1) (emb.presOn O R₂ hOR2) (emb.presOn O R₃ hOR3)
    (fun h => hR12 (emb.injLine _ _ h))
    (fun h => hR23 (emb.injLine _ _ h))
    (fun h => hR13 (emb.injLine _ _ h))
    (emb.presOn A₁ R₁ hA1R1) (emb.presOn A₂ R₁ hA2R1)
    (emb.presOn B₁ R₂ hB1R2) (emb.presOn B₂ R₂ hB2R2)
    (emb.presOn C₁ R₃ hC1R3) (emb.presOn C₂ R₃ hC2R3)
    (fun h => hA1O (emb.injPt _ _ h)) (fun h => hA2O (emb.injPt _ _ h))
    (fun h => hB1O (emb.injPt _ _ h)) (fun h => hB2O (emb.injPt _ _ h))
    (fun h => hC1O (emb.injPt _ _ h)) (fun h => hC2O (emb.injPt _ _ h))
    (emb.presOn A₁ L_AB1 hA1AB1) (emb.presOn B₁ L_AB1 hB1AB1)
    (emb.presOn A₂ L_AB2 hA2AB2) (emb.presOn B₂ L_AB2 hB2AB2)
    (emb.presOn B₁ L_BC1 hB1BC1) (emb.presOn C₁ L_BC1 hC1BC1)
    (emb.presOn B₂ L_BC2 hB2BC2) (emb.presOn C₂ L_BC2 hC2BC2)
    (emb.presOn A₁ L_AC1 hA1AC1) (emb.presOn C₁ L_AC1 hC1AC1)
    (emb.presOn A₂ L_AC2 hA2AC2) (emb.presOn C₂ L_AC2 hC2AC2)
    (emb.presPar L_AB1 L_AB2 hparAB) (emb.presPar L_BC1 L_BC2 hparBC)

private theorem no_oct_embed_assoc (D : AlgOps) (hD : IsAltDivAlg D) (hAssoc : IsAssoc D)
    (emb : PlaneEmbed (affPlane octOps) (affPlane D)) : False :=
  oct_not_desargues (desargues_pullback emb (assoc_desargues D hD hAssoc))

-- ============================================================================
-- Section 5: Finite Sums, Gaussian Elimination, Type-D_n & Type-B_n Buildings
-- ============================================================================

private theorem finSum_zero : ∀ {m : Nat} (f : Fin m → Rat), (∀ i, f i = 0) → finSum f = 0
  | 0, _, _ => rfl
  | m + 1, f, hf => by
    simp only [finSum]
    rw [finSum_zero (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hf _), hf]
    grind

private theorem finSum_add : ∀ {m : Nat} (f g : Fin m → Rat),
    finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => by simp only [finSum]; grind
  | m + 1, f, g => by
    simp only [finSum]
    rw [finSum_add (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                   (fun i : Fin m => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    grind

private theorem finSum_mul_left : ∀ {m : Nat} (a : Rat) (f : Fin m → Rat),
    finSum (fun i => a * f i) = a * finSum f
  | 0, a, _ => by simp only [finSum]; grind
  | m + 1, a, f => by
    simp only [finSum]
    rw [finSum_mul_left a (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    grind

private theorem finSum_congr : ∀ {m : Nat} {f g : Fin m → Rat},
    (∀ i, f i = g i) → finSum f = finSum g
  | 0, _, _, _ => rfl
  | m + 1, f, g, h => by
    simp only [finSum]
    rw [finSum_congr (f := fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                     (g := fun i : Fin m => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                     (fun i => h _), h]

private theorem finSum_swap : ∀ {m n : Nat} (f : Fin m → Fin n → Rat),
    finSum (fun i : Fin m => finSum (fun j : Fin n => f i j)) =
    finSum (fun j : Fin n => finSum (fun i : Fin m => f i j))
  | 0, n, _ => by
    simp only [finSum]
    exact (finSum_zero (fun _ : Fin n => (0 : Rat)) (fun _ => rfl)).symm
  | m + 1, n, f => by
    simp only [finSum]
    rw [finSum_swap (fun i : Fin m => fun j : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j),
      ← finSum_add]

private theorem finSum_nonneg : ∀ {m : Nat} (f : Fin m → Rat),
    (∀ i, 0 ≤ f i) → 0 ≤ finSum f
  | 0, _, _ => by simp only [finSum]; decide
  | m + 1, f, hf => by
    simp only [finSum]
    exact Rat.add_nonneg
      (finSum_nonneg (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hf _))
      (hf _)

private theorem finSum_eq_zero_of_nonneg : ∀ {m : Nat} (f : Fin m → Rat),
    (∀ i, 0 ≤ f i) → finSum f = 0 → ∀ i, f i = 0
  | 0, _, _, _, i => Fin.elim0 i
  | m + 1, f, hf, hsum, i => by
    simp only [finSum] at hsum
    have hpre := finSum_nonneg (fun j : Fin m => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (fun j => hf _)
    have hlast := hf ⟨m, Nat.lt_succ_self m⟩
    have hsplit := rat_sum2_eq_zero hpre hlast hsum
    if hi : i.val < m then
      exact finSum_eq_zero_of_nonneg (fun j : Fin m => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
        (fun j => hf _) hsplit.1 ⟨i.val, hi⟩
    else
      have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; omega)
      rw [heq]
      exact hsplit.2

private theorem finSum_single : ∀ {m : Nat} (k : Fin m) (f : Fin m → Rat),
    (∀ i, i ≠ k → f i = 0) → finSum f = f k
  | 0, k, _, _ => Fin.elim0 k
  | m + 1, k, f, hf => by
    simp only [finSum]
    if hk : k.val < m then
      have hlast : f ⟨m, Nat.lt_succ_self m⟩ = 0 := hf ⟨m, Nat.lt_succ_self m⟩ (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
      rw [hlast, finSum_single ⟨k.val, hk⟩ (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i hi => hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (by intro h; apply hi; exact Fin.ext (show i.val = k.val from congrArg Fin.val h)))]
      grind
    else
      have hkeq : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; omega)
      rw [finSum_zero (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (by intro h; rw [hkeq] at h; have hv := congrArg Fin.val h; dsimp only at hv; omega)),
        hkeq]
      grind

private def finSuccAbove {m : Nat} (p : Fin (m + 1)) (i : Fin m) : Fin (m + 1) :=
  if i.val < p.val then ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

private theorem finSum_split_at : ∀ {m : Nat} (p : Fin (m + 1)) (f : Fin (m + 1) → Rat),
    finSum f = f p + finSum (fun i : Fin m => f (finSuccAbove p i))
  | 0, p, f => by
    have hp : p = ⟨0, Nat.lt_succ_self 0⟩ := Fin.ext (by dsimp only; omega)
    subst hp
    simp only [finSum]
    grind
  | m + 1, p, f => by
    if hp : p.val = m + 1 then
      have hpeq : p = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := Fin.ext hp
      subst hpeq
      change finSum (fun i : Fin (m + 1) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ =
             f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ + finSum (fun i : Fin (m + 1) => f (finSuccAbove ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ i))
      have hcong : finSum (fun i : Fin (m + 1) => f (finSuccAbove ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ i)) =
                   finSum (fun i : Fin (m + 1) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        apply finSum_congr
        intro i
        congr 1
        apply Fin.ext
        dsimp only [finSuccAbove]
        split <;> dsimp only <;> omega
      rw [hcong]
      grind
    else
      have hplt : p.val < m + 1 := by omega
      let p' : Fin (m + 1) := ⟨p.val, hplt⟩
      change finSum (fun i : Fin (m + 1) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ =
             f p + (finSum (fun i : Fin m => f (finSuccAbove p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) +
               f (finSuccAbove p ⟨m, Nat.lt_succ_self m⟩))
      have ih := finSum_split_at p' (fun i : Fin (m + 1) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      rw [ih]
      have hlast : finSuccAbove p ⟨m, Nat.lt_succ_self m⟩ = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := by
        apply Fin.ext
        dsimp only [finSuccAbove]
        split <;> dsimp only <;> omega
      have hrest : finSum (fun i : Fin m => f (finSuccAbove p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) =
                   finSum (fun i : Fin m => f ⟨(finSuccAbove p' i).val, Nat.lt_succ_of_lt (finSuccAbove p' i).isLt⟩) := by
        apply finSum_congr
        intro i
        congr 1
        apply Fin.ext
        dsimp only [finSuccAbove, p']
        split <;> rfl
      rw [hlast, hrest]
      grind

private theorem exists_nonzero_or_all_zero : ∀ {m : Nat} (f : Fin m → Rat),
    (∃ i : Fin m, f i ≠ 0) ∨ (∀ i : Fin m, f i = 0)
  | 0, _ => Or.inr (fun i => Fin.elim0 i)
  | m + 1, f =>
    if hlast : f ⟨m, Nat.lt_succ_self m⟩ = 0 then
      match exists_nonzero_or_all_zero (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with
      | Or.inl ⟨i, hi⟩ => Or.inl ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
      | Or.inr hall => Or.inr (fun i =>
          if hi : i.val < m then hall ⟨i.val, hi⟩
          else by
            have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; omega)
            rw [heq]; exact hlast)
    else
      Or.inl ⟨⟨m, Nat.lt_succ_self m⟩, hlast⟩

private theorem linDep_succ : ∀ (m : Nat) (vs : Fin (m + 1) → Fin m → Rat),
    ∃ c : Fin (m + 1) → Rat,
      (∃ i : Fin (m + 1), c i ≠ 0) ∧
      (∀ j : Fin m, finSum (fun i : Fin (m + 1) => c i * vs i j) = 0)
  | 0, _ =>
    ⟨fun _ => 1, ⟨⟨0, Nat.lt_succ_self 0⟩, by decide⟩, fun j => Fin.elim0 j⟩
  | m + 1, vs => by
    match exists_nonzero_or_all_zero (fun i : Fin (m + 2) => vs i ⟨m, Nat.lt_succ_self m⟩) with
    | Or.inr hall =>
      let ws : Fin (m + 1) → Fin m → Rat :=
        fun i j => vs ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      rcases linDep_succ m ws with ⟨d, ⟨i0, hi0⟩, hsum⟩
      let c : Fin (m + 2) → Rat := fun i =>
        if h : i.val < m + 1 then d ⟨i.val, h⟩ else 0
      refine ⟨c, ⟨⟨i0.val, Nat.lt_succ_of_lt i0.isLt⟩, by simp only [c, dif_pos i0.isLt]; exact hi0⟩, ?_⟩
      intro j
      if hj : j.val < m then
        change finSum (fun i : Fin (m + 1) => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ * vs ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j) +
               c ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ * vs ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ j = 0
        have hlast : c ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = 0 := dif_neg (by dsimp only; omega)
        rw [hlast]
        have hpre : finSum (fun i : Fin (m + 1) =>
            c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ * vs ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j) =
            finSum (fun i : Fin (m + 1) => d i * ws i ⟨j.val, hj⟩) := by
          apply finSum_congr
          intro i
          dsimp only [c, ws]
          rw [dif_pos i.isLt]
        rw [hpre, hsum ⟨j.val, hj⟩]
        grind
      else
        have hjeq : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; omega)
        rw [hjeq]
        apply finSum_zero
        intro i
        rw [hall i]
        grind
    | Or.inl ⟨p, hp⟩ =>
      let a : Rat := vs p ⟨m, Nat.lt_succ_self m⟩
      let ws : Fin (m + 1) → Fin m → Rat := fun i j =>
        vs (finSuccAbove p i) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ -
        (vs (finSuccAbove p i) ⟨m, Nat.lt_succ_self m⟩ * a⁻¹) * vs p ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      rcases linDep_succ m ws with ⟨d, ⟨i0, hi0⟩, hsum⟩
      let cp : Rat := -(finSum (fun i : Fin (m + 1) => d i * (vs (finSuccAbove p i) ⟨m, Nat.lt_succ_self m⟩ * a⁻¹)))
      let c : Fin (m + 2) → Rat := fun i =>
        if h : i.val < p.val then d ⟨i.val, by omega⟩
        else if h2 : i.val = p.val then cp
        else d ⟨i.val - 1, by omega⟩
      have hc_p : c p = cp := by
        dsimp only [c]; rw [dif_neg (Nat.lt_irrefl p.val), dif_pos rfl]
      have hc_above : ∀ i : Fin (m + 1), c (finSuccAbove p i) = d i := by
        intro i
        dsimp only [c, finSuccAbove]
        split
        · rfl
        · rename_i hge
          rw [dif_neg (by dsimp only; omega), dif_neg (by dsimp only; omega)]
          rfl
      refine ⟨c, ⟨finSuccAbove p i0, by rw [hc_above]; exact hi0⟩, ?_⟩
      intro j
      rw [finSum_split_at p, hc_p]
      have hcongr : finSum (fun i : Fin (m + 1) => c (finSuccAbove p i) * vs (finSuccAbove p i) j) =
                    finSum (fun i : Fin (m + 1) => d i * vs (finSuccAbove p i) j) :=
        finSum_congr (fun i => by rw [hc_above])
      rw [hcongr]
      if hj : j.val < m then
        have hw0 := hsum ⟨j.val, hj⟩
        have hw_expand : finSum (fun i : Fin (m + 1) => d i * ws i ⟨j.val, hj⟩) =
            finSum (fun i : Fin (m + 1) => d i * vs (finSuccAbove p i) j) +
            cp * vs p j := by
          have h1 : finSum (fun i : Fin (m + 1) => d i * ws i ⟨j.val, hj⟩) =
              finSum (fun i : Fin (m + 1) => d i * vs (finSuccAbove p i) j +
                (-(d i * (vs (finSuccAbove p i) ⟨m, Nat.lt_succ_self m⟩ * a⁻¹))) * vs p j) := by
            apply finSum_congr
            intro i
            dsimp only [ws]
            grind
          rw [h1, finSum_add]
          congr 1
          have h2 : finSum (fun i : Fin (m + 1) =>
              (-(d i * (vs (finSuccAbove p i) ⟨m, Nat.lt_succ_self m⟩ * a⁻¹))) * vs p j) =
              finSum (fun i : Fin (m + 1) =>
                (-vs p j) * (d i * (vs (finSuccAbove p i) ⟨m, Nat.lt_succ_self m⟩ * a⁻¹))) := by
            apply finSum_congr; intro i; grind
          rw [h2, finSum_mul_left]
          dsimp only [cp]
          grind
        rw [hw_expand] at hw0
        grind
      else
        have hjeq : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; omega)
        rw [hjeq]
        have h1 : cp * a = -(finSum (fun i : Fin (m + 1) => d i * vs (finSuccAbove p i) ⟨m, Nat.lt_succ_self m⟩)) := by
          dsimp only [cp]
          have hmul : a * finSum (fun i : Fin (m + 1) => d i * (vs (finSuccAbove p i) ⟨m, Nat.lt_succ_self m⟩ * a⁻¹)) =
              finSum (fun i : Fin (m + 1) => d i * vs (finSuccAbove p i) ⟨m, Nat.lt_succ_self m⟩) := by
            rw [← finSum_mul_left]
            apply finSum_congr
            intro i
            have hcanc : a * (d i * (vs (finSuccAbove p i) ⟨m, Nat.lt_succ_self m⟩ * a⁻¹)) =
                (d i * vs (finSuccAbove p i) ⟨m, Nat.lt_succ_self m⟩) * (a * a⁻¹) := by grind
            rw [hcanc, Rat.mul_inv_cancel a hp]
            grind
          grind
        change cp * a + finSum (fun i : Fin (m + 1) => d i * vs (finSuccAbove p i) ⟨m, Nat.lt_succ_self m⟩) = 0
        rw [h1]
        grind

private theorem no_linIndep_succ (m : Nat) (vs : Fin (m + 1) → Fin m → Rat) :
    ¬ IsLinIndepFin m (m + 1) vs := by
  intro hli
  rcases linDep_succ m vs with ⟨c, ⟨i0, hi0⟩, hsum⟩
  exact hi0 (hli c hsum i0)

-- ============================================================================
-- Section 6: List Rat Inner Product & Witt Index Exactness for B_n and D_n
-- ============================================================================

private theorem listDot_eq_finSum : ∀ (u v : List Rat) (B : Nat),
    u.length ≤ B → v.length ≤ B →
    listDot u v = finSum (fun t : Fin B => listGet u t.val * listGet v t.val)
  | [], [], B, _, _ => by
    dsimp only [listDot]
    exact (finSum_zero _ (fun t => by simp only [listGet, List.getD_nil]; grind)).symm
  | [], _ :: _, B, _, _ => by
    dsimp only [listDot]
    exact (finSum_zero _ (fun t => by simp only [listGet, List.getD_nil]; grind)).symm
  | _ :: _, [], B, _, _ => by
    dsimp only [listDot]
    exact (finSum_zero _ (fun t => by simp only [listGet, List.getD_nil]; grind)).symm
  | a :: as, b :: bs, 0, hu, _ => by simp only [List.length_cons] at hu; omega
  | a :: as, b :: bs, B + 1, hu, hv => by
    simp only [listDot]
    have hu' : as.length ≤ B := by simp only [List.length_cons] at hu; omega
    have hv' : bs.length ≤ B := by simp only [List.length_cons] at hv; omega
    rw [listDot_eq_finSum as bs B hu' hv']
    have hsplit := finSum_split_at (m := B) ⟨0, Nat.zero_lt_succ B⟩
      (fun t : Fin (B + 1) => listGet (a :: as) t.val * listGet (b :: bs) t.val)
    rw [hsplit]
    congr 1

private theorem listGet_zero_of_ge : ∀ (l : List Rat) (k : Nat), l.length ≤ k → listGet l k = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp only [List.length_cons] at h; omega
  | _ :: ls, k + 1, h => by
    have h' : ls.length ≤ k := by simp only [List.length_cons] at h; omega
    exact listGet_zero_of_ge ls k h'

private theorem maxLen_exists : ∀ {k : Nat} (ls : Fin k → List Rat),
    ∃ B : Nat, ∀ i : Fin k, (ls i).length ≤ B
  | 0, _ => ⟨0, fun i => Fin.elim0 i⟩
  | k + 1, ls => by
    rcases maxLen_exists (fun i : Fin k => ls ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with ⟨B, hB⟩
    refine ⟨max B (ls ⟨k, Nat.lt_succ_self k⟩).length, fun i => ?_⟩
    if hi : i.val < k then
      have hbi := hB ⟨i.val, hi⟩; dsimp only at hbi; have heq : (⟨i.val, Nat.lt_succ_of_lt hi⟩ : Fin (k + 1)) = i := Fin.ext rfl; rw [heq] at hbi; omega
    else
      have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp only; omega)
      rw [heq]; omega

private theorem no_totallyIsotropicB_succ (n : Nat) (vs : Fin (n + 1) → BnVec n) :
    ¬ IsTotallyIsotropicB n (n + 1) vs := by
  intro ⟨hli, horth⟩
  let ws : Fin (n + 1) → Fin n → Rat := fun i j =>
    (vs i).hyp ⟨2 * j.val, by omega⟩ - (vs i).hyp ⟨2 * j.val + 1, by omega⟩
  rcases linDep_succ n ws with ⟨c, ⟨i0, hi0⟩, hsumw⟩
  rcases maxLen_exists (fun i => (vs i).aniso) with ⟨B, hB⟩
  let vE : Fin n → Rat := fun j => finSum (fun i : Fin (n + 1) => c i * (vs i).hyp ⟨2 * j.val, by omega⟩)
  let vO : Fin n → Rat := fun j => finSum (fun i : Fin (n + 1) => c i * (vs i).hyp ⟨2 * j.val + 1, by omega⟩)
  let vA : Nat → Rat := fun t => finSum (fun i : Fin (n + 1) => c i * listGet (vs i).aniso t)
  have hEO_eq : ∀ j : Fin n, vE j = vO j := by
    intro j
    have hdiff : vE j + (-vO j) = 0 := by
      dsimp only [vE, vO]
      have hneg : -finSum (fun i : Fin (n + 1) => c i * (vs i).hyp ⟨2 * j.val + 1, by omega⟩) =
          finSum (fun i : Fin (n + 1) => (-1 : Rat) * (c i * (vs i).hyp ⟨2 * j.val + 1, by omega⟩)) := by
        rw [finSum_mul_left]; grind
      rw [hneg, ← finSum_add]
      have hc : finSum (fun i : Fin (n + 1) => c i * (vs i).hyp ⟨2 * j.val, by omega⟩ +
          (-1 : Rat) * (c i * (vs i).hyp ⟨2 * j.val + 1, by omega⟩)) =
          finSum (fun i : Fin (n + 1) => c i * ws i j) := by
        apply finSum_congr; intro i; dsimp only [ws]; grind
      rw [hc]
      exact hsumw j
    grind
  -- Compute ∑_{i,j} c_i c_j bFormB n (vs i) (vs j) = 0
  have hquad0 : finSum (fun i : Fin (n + 1) => finSum (fun j : Fin (n + 1) =>
      c i * (c j * bFormB n (vs i) (vs j)))) = 0 := by
    apply finSum_zero; intro i
    apply finSum_zero; intro j
    rw [horth i j]; grind
  -- Expand bFormB = bFormD + 2 * listDot
  have hquad_eq : finSum (fun i : Fin (n + 1) => finSum (fun j : Fin (n + 1) =>
      c i * (c j * bFormB n (vs i) (vs j)))) =
      2 * finSum (fun r : Fin n => vE r * vO r) +
      2 * finSum (fun t : Fin B => vA t * vA t) := by
    have hsplit_b : ∀ i j : Fin (n + 1),
        c i * (c j * bFormB n (vs i) (vs j)) =
        finSum (fun r : Fin n =>
          c i * (vs i).hyp ⟨2 * r.val, by omega⟩ * (c j * (vs j).hyp ⟨2 * r.val + 1, by omega⟩) +
          c i * (vs i).hyp ⟨2 * r.val + 1, by omega⟩ * (c j * (vs j).hyp ⟨2 * r.val, by omega⟩)) +
        finSum (fun t : Fin B =>
          2 * (c i * listGet (vs i).aniso t * (c j * listGet (vs j).aniso t))) := by
      intro i j
      unfold bFormB bFormD
      rw [listDot_eq_finSum (vs i).aniso (vs j).aniso B (hB i) (hB j)]
      rw [Rat.mul_add, Rat.mul_add, ← finSum_mul_left, ← finSum_mul_left,
        ← finSum_mul_left, ← finSum_mul_left, ← finSum_mul_left]
      congr 1
      · apply finSum_congr; intro r; grind
      · apply finSum_congr; intro t; grind
    have h1 : finSum (fun i : Fin (n + 1) => finSum (fun j : Fin (n + 1) =>
        c i * (c j * bFormB n (vs i) (vs j)))) =
        finSum (fun i : Fin (n + 1) => finSum (fun j : Fin (n + 1) =>
          finSum (fun r : Fin n =>
            c i * (vs i).hyp ⟨2 * r.val, by omega⟩ * (c j * (vs j).hyp ⟨2 * r.val + 1, by omega⟩) +
            c i * (vs i).hyp ⟨2 * r.val + 1, by omega⟩ * (c j * (vs j).hyp ⟨2 * r.val, by omega⟩)))) +
        finSum (fun i : Fin (n + 1) => finSum (fun j : Fin (n + 1) =>
          finSum (fun t : Fin B =>
            2 * (c i * listGet (vs i).aniso t * (c j * listGet (vs j).aniso t))))) := by
      rw [← finSum_add]
      apply finSum_congr; intro i
      rw [← finSum_add]
      apply finSum_congr; intro j
      exact hsplit_b i j
    rw [h1]
    congr 1
    · -- First double sum = 2 * ∑_r vE r * vO r
      have hswap1 : finSum (fun i : Fin (n + 1) => finSum (fun j : Fin (n + 1) =>
          finSum (fun r : Fin n =>
            c i * (vs i).hyp ⟨2 * r.val, by omega⟩ * (c j * (vs j).hyp ⟨2 * r.val + 1, by omega⟩) +
            c i * (vs i).hyp ⟨2 * r.val + 1, by omega⟩ * (c j * (vs j).hyp ⟨2 * r.val, by omega⟩)))) =
          finSum (fun r : Fin n => finSum (fun i : Fin (n + 1) => finSum (fun j : Fin (n + 1) =>
            c i * (vs i).hyp ⟨2 * r.val, by omega⟩ * (c j * (vs j).hyp ⟨2 * r.val + 1, by omega⟩) +
            c i * (vs i).hyp ⟨2 * r.val + 1, by omega⟩ * (c j * (vs j).hyp ⟨2 * r.val, by omega⟩)))) := by
        have hstep := finSum_congr (fun i : Fin (n + 1) => finSum_swap
          (fun (j : Fin (n + 1)) (r : Fin n) =>
            c i * (vs i).hyp ⟨2 * r.val, by omega⟩ * (c j * (vs j).hyp ⟨2 * r.val + 1, by omega⟩) +
            c i * (vs i).hyp ⟨2 * r.val + 1, by omega⟩ * (c j * (vs j).hyp ⟨2 * r.val, by omega⟩)))
        exact hstep.trans (finSum_swap _)
      rw [hswap1, ← finSum_mul_left]
      apply finSum_congr; intro r
      have hfac : ∀ i : Fin (n + 1), finSum (fun j : Fin (n + 1) =>
          c i * (vs i).hyp ⟨2 * r.val, by omega⟩ * (c j * (vs j).hyp ⟨2 * r.val + 1, by omega⟩) +
          c i * (vs i).hyp ⟨2 * r.val + 1, by omega⟩ * (c j * (vs j).hyp ⟨2 * r.val, by omega⟩)) =
          c i * (vs i).hyp ⟨2 * r.val, by omega⟩ * vO r +
          c i * (vs i).hyp ⟨2 * r.val + 1, by omega⟩ * vE r := by
        intro i
        rw [finSum_add, finSum_mul_left, finSum_mul_left]
      rw [finSum_congr hfac, finSum_add]
      have hL : finSum (fun i : Fin (n + 1) => c i * (vs i).hyp ⟨2 * r.val, by omega⟩ * vO r) =
          vE r * vO r := by
        have : finSum (fun i : Fin (n + 1) => c i * (vs i).hyp ⟨2 * r.val, by omega⟩ * vO r) =
            finSum (fun i : Fin (n + 1) => vO r * (c i * (vs i).hyp ⟨2 * r.val, by omega⟩)) :=
          finSum_congr (fun i => by grind)
        rw [this, finSum_mul_left]; grind
      have hR : finSum (fun i : Fin (n + 1) => c i * (vs i).hyp ⟨2 * r.val + 1, by omega⟩ * vE r) =
          vO r * vE r := by
        have : finSum (fun i : Fin (n + 1) => c i * (vs i).hyp ⟨2 * r.val + 1, by omega⟩ * vE r) =
            finSum (fun i : Fin (n + 1) => vE r * (c i * (vs i).hyp ⟨2 * r.val + 1, by omega⟩)) :=
          finSum_congr (fun i => by grind)
        rw [this, finSum_mul_left]; grind
      rw [hL, hR]; grind
    · -- Second double sum = 2 * ∑_t (vA t)^2
      have hswap2 : finSum (fun i : Fin (n + 1) => finSum (fun j : Fin (n + 1) =>
          finSum (fun t : Fin B =>
            2 * (c i * listGet (vs i).aniso t * (c j * listGet (vs j).aniso t))))) =
          finSum (fun t : Fin B => finSum (fun i : Fin (n + 1) => finSum (fun j : Fin (n + 1) =>
            2 * (c i * listGet (vs i).aniso t * (c j * listGet (vs j).aniso t))))) := by
        have hstep := finSum_congr (fun i : Fin (n + 1) => finSum_swap
          (fun (j : Fin (n + 1)) (t : Fin B) =>
            2 * (c i * listGet (vs i).aniso t * (c j * listGet (vs j).aniso t))))
        exact hstep.trans (finSum_swap _)
      rw [hswap2, ← finSum_mul_left]
      apply finSum_congr; intro t
      have hfac : ∀ i : Fin (n + 1), finSum (fun j : Fin (n + 1) =>
          2 * (c i * listGet (vs i).aniso t * (c j * listGet (vs j).aniso t))) =
          (2 * vA t) * (c i * listGet (vs i).aniso t) := by
        intro i
        have : finSum (fun j : Fin (n + 1) =>
            2 * (c i * listGet (vs i).aniso t * (c j * listGet (vs j).aniso t))) =
            finSum (fun j : Fin (n + 1) =>
              (2 * (c i * listGet (vs i).aniso t)) * (c j * listGet (vs j).aniso t)) :=
          finSum_congr (fun j => by grind)
        rw [this, finSum_mul_left]
        dsimp only [vA]; grind
      rw [finSum_congr hfac, finSum_mul_left]
      dsimp only [vA]; grind
  rw [hquad_eq] at hquad0
  have hsum_sq_E : finSum (fun r : Fin n => vE r * vO r) = finSum (fun r : Fin n => vE r * vE r) :=
    finSum_congr (fun r => by rw [hEO_eq r])
  rw [hsum_sq_E] at hquad0
  have hnnE : 0 ≤ finSum (fun r : Fin n => vE r * vE r) := finSum_nonneg _ (fun r => rat_sq_nonneg _)
  have hnnA : 0 ≤ finSum (fun t : Fin B => vA t * vA t) := finSum_nonneg _ (fun t => rat_sq_nonneg _)
  have hboth := rat_sum2_eq_zero (Rat.mul_nonneg (by decide) hnnE) (Rat.mul_nonneg (by decide) hnnA) hquad0
  have hE0 : finSum (fun r : Fin n => vE r * vE r) = 0 := by grind
  have hA0 : finSum (fun t : Fin B => vA t * vA t) = 0 := by grind
  have hvE0 : ∀ r : Fin n, vE r = 0 := fun r =>
    rat_sq_eq_zero (vE r) (finSum_eq_zero_of_nonneg _ (fun k => rat_sq_nonneg _) hE0 r)
  have hvO0 : ∀ r : Fin n, vO r = 0 := fun r => by rw [← hEO_eq r]; exact hvE0 r
  have hvA0_lt : ∀ t : Fin B, vA t.val = 0 := fun t =>
    rat_sq_eq_zero (vA t.val) (finSum_eq_zero_of_nonneg _ (fun k => rat_sq_nonneg _) hA0 t)
  have hhyp0 : ∀ j : Fin (2 * n), finSum (fun i : Fin (n + 1) => c i * (vs i).hyp j) = 0 := by
    intro j
    if hev : j.val % 2 = 0 then
      have heq : j = ⟨2 * (j.val / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [heq]; exact hvE0 ⟨j.val / 2, by omega⟩
    else
      have heq : j = ⟨2 * (j.val / 2) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [heq]; exact hvO0 ⟨j.val / 2, by omega⟩
  have haniso0 : ∀ t : Nat, finSum (fun i : Fin (n + 1) => c i * listGet (vs i).aniso t) = 0 := by
    intro t
    if ht : t < B then
      exact hvA0_lt ⟨t, ht⟩
    else
      apply finSum_zero; intro i
      rw [listGet_zero_of_ge (vs i).aniso t (by have := hB i; omega)]
      grind
  exact hi0 (hli c hhyp0 haniso0 i0)

private theorem standard_isotropicB (n : Nat) :
    ∃ vs : Fin n → BnVec n, IsTotallyIsotropicB n n vs := by
  let vs : Fin n → BnVec n := fun i =>
    ⟨fun j => if j.val = 2 * i.val then 1 else 0, []⟩
  refine ⟨vs, ?_, ?_⟩
  · intro c hhyp _ i
    have hj := hhyp ⟨2 * i.val, by omega⟩
    have hs := finSum_single i (fun k : Fin n => c k * (vs k).hyp ⟨2 * i.val, by omega⟩) (fun k hk => by
      dsimp only [vs]
      have hne : ¬ (2 * i.val = 2 * k.val) := by
        intro heq; apply hk; apply Fin.ext; omega
      rw [if_neg hne]; grind)
    rw [hs] at hj
    dsimp only [vs] at hj
    rw [if_pos rfl] at hj
    grind
  · intro i j
    unfold bFormB bFormD listDot
    have h0 : finSum (fun r : Fin n =>
        (vs i).hyp ⟨2 * r.val, by omega⟩ * (vs j).hyp ⟨2 * r.val + 1, by omega⟩ +
        (vs i).hyp ⟨2 * r.val + 1, by omega⟩ * (vs j).hyp ⟨2 * r.val, by omega⟩) = 0 := by
      apply finSum_zero; intro r
      dsimp only [vs]
      have hne1 : ¬ (2 * r.val + 1 = 2 * j.val) := by omega
      have hne2 : ¬ (2 * r.val + 1 = 2 * i.val) := by omega
      rw [if_neg hne1, if_neg hne2]; grind
    rw [h0]; grind

private theorem standard_isotropicD (n : Nat) :
    ∃ vs : Fin n → Fin (2 * n) → Rat, IsTotallyIsotropicD n n vs := by
  let vs : Fin n → Fin (2 * n) → Rat := fun i j => if j.val = 2 * i.val then 1 else 0
  refine ⟨vs, ?_, ?_⟩
  · intro c hhyp i
    have hj := hhyp ⟨2 * i.val, by omega⟩
    have hs := finSum_single i (fun k : Fin n => c k * vs k ⟨2 * i.val, by omega⟩) (fun k hk => by
      dsimp only [vs]
      have hne : ¬ (2 * i.val = 2 * k.val) := by
        intro heq; apply hk; apply Fin.ext; omega
      rw [if_neg hne]; grind)
    rw [hs] at hj
    dsimp only [vs] at hj
    rw [if_pos rfl] at hj
    grind
  · intro i j
    unfold bFormD
    apply finSum_zero; intro r
    dsimp only [vs]
    have hne1 : ¬ (2 * r.val + 1 = 2 * j.val) := by omega
    have hne2 : ¬ (2 * r.val + 1 = 2 * i.val) := by omega
    rw [if_neg hne1, if_neg hne2]; grind

private theorem infinite_isotropic_span (n : Nat) (hn : 1 ≤ n) (N : Nat) :
    ∃ ps : Fin (N + 2) → BnVec n,
      IsLinIndepB n (N + 2) ps ∧ ∀ i : Fin (N + 2), bFormB n (ps i) (ps i) = 0 := by
  let unitList : Nat → List Rat := fun k => List.replicate k 0 ++ [1]
  have hget_eq : ∀ k : Nat, listGet (unitList k) k = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact ih
  have hget_ne : ∀ k t : Nat, t ≠ k → listGet (unitList k) t = 0 := by
    intro k
    induction k with
    | zero =>
      intro t ht
      cases t with
      | zero => exact absurd rfl ht
      | succ t => simp only [unitList, List.replicate, List.nil_append, listGet, List.getD_cons_succ, List.getD_nil]
    | succ k ih =>
      intro t ht
      cases t with
      | zero => rfl
      | succ t => exact ih t (by omega)
  have hdot_self : ∀ k : Nat, listDot (unitList k) (unitList k) = 1 := by
    intro k
    induction k with
    | zero => simp only [unitList, List.replicate, List.nil_append, listDot]; grind
    | succ k ih =>
      simp only [unitList, List.replicate_succ, List.cons_append, listDot]
      rw [ih]; grind
  let ps : Fin (N + 2) → BnVec n := fun i =>
    ⟨fun j => if j.val = 0 then 1 else if j.val = 1 then -1 else 0, unitList i.val⟩
  refine ⟨ps, ?_, ?_⟩
  · intro c _ haniso i
    have ht := haniso i.val
    have hs := finSum_single i (fun k : Fin (N + 2) => c k * listGet (ps k).aniso i.val) (fun k hk => by
      dsimp only [ps]
      rw [hget_ne k.val i.val (by intro h; apply hk; exact Fin.ext h.symm)]
      grind)
    rw [hs] at ht
    dsimp only [ps] at ht
    rw [hget_eq] at ht
    grind
  · intro i
    unfold bFormB bFormD
    have hD : finSum (fun r : Fin n =>
        (ps i).hyp ⟨2 * r.val, by omega⟩ * (ps i).hyp ⟨2 * r.val + 1, by omega⟩ +
        (ps i).hyp ⟨2 * r.val + 1, by omega⟩ * (ps i).hyp ⟨2 * r.val, by omega⟩) = -2 := by
      have hs := finSum_single ⟨0, by omega⟩ (fun r : Fin n =>
          (ps i).hyp ⟨2 * r.val, by omega⟩ * (ps i).hyp ⟨2 * r.val + 1, by omega⟩ +
          (ps i).hyp ⟨2 * r.val + 1, by omega⟩ * (ps i).hyp ⟨2 * r.val, by omega⟩) (fun r hr => by
        dsimp only [ps]
        have hr0 : r.val ≠ 0 := fun h => hr (Fin.ext h)
        have h1 : ¬ (2 * r.val = 0) := by omega
        have h2 : ¬ (2 * r.val = 1) := by omega
        have h3 : ¬ (2 * r.val + 1 = 0) := by omega
        have h4 : ¬ (2 * r.val + 1 = 1) := by omega
        rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]; grind)
      rw [hs]
      dsimp only [ps]
      simp only [Nat.mul_zero, if_neg (by decide : ¬ (1 = 0))]
      grind
    rw [hD, hdot_self]
    grind

theorem OMA.solution : type_of% @OMA.S_mo_162183.main := by
  refine ⟨⟨oct_isAltDivAlg, octNorm_mul, oct_not_assoc, assoc_desargues, oct_not_desargues, no_oct_embed_assoc⟩,
          fun n hn => ⟨fun k vs hk hti => ⟨by omega, hti.1⟩,
                       standard_isotropicD n,
                       fun vs hti => no_totallyIsotropicB_succ n (fun i => ⟨vs i, []⟩)
                         ⟨fun c hhyp _ i => hti.1 c hhyp i,
                          fun i j => by unfold bFormB listDot; rw [hti.2 i j]; grind⟩⟩,
          fun n hn => ⟨standard_isotropicB n, no_totallyIsotropicB_succ n,
                       fun N => ⟨infinite_isotropic_span n hn N, no_linIndep_succ (N + 1)⟩⟩⟩

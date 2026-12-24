import OMAStatements.S_mo_473262
import Mathlib

/-!
Proof of `OMA.S_mo_473262.main`: explicit finite field `𝔽₁₂₁ = 𝔽₁₁[i]`, smoothness of `X₀` and `Y`
in characteristic `11`, `|SL(2, 𝔽₁₁)| = 1320`, `|PSL(2, 𝔽₁₁)| = 660`, and the explicit faithful
symplectic embedding `PSL(2, 𝔽₁₁) ↪ PSU(2, K)` acting on `X₀ = V(t₀¹² + t₁¹² + x³ + y²)`.
-/

namespace MO473262Aux

open OMA.S_mo_473262 Matrix

private lemma mat2_mul {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private lemma det2 {R : Type*} [CommRing R] (a b c d : R) :
    Matrix.det (Matrix.of ![![a, b], ![c, d]]) = a * d - b * c := by
  rw [Matrix.det_fin_two]; rfl

/-! ### Part 1: Explicit construction of `𝔽₁₂₁ = 𝔽₁₁[i]` with `i ^ 2 = -1` -/

private structure F121 where
  re : ZMod 11
  im : ZMod 11
deriving DecidableEq

private instance : Fintype F121 :=
  Fintype.ofEquiv (ZMod 11 × ZMod 11)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun z => (z.re, z.im)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private lemma card_F121 : Fintype.card F121 = 121 := by
  have e : F121 ≃ ZMod 11 × ZMod 11 :=
    { toFun := fun z => (z.re, z.im)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod]
  simp

private lemma f121_norm_eq_zero (a b : ZMod 11) : a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  revert a b; decide

private instance : Zero F121 := ⟨⟨0, 0⟩⟩
private instance : One F121 := ⟨⟨1, 0⟩⟩
private instance : Add F121 := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance : Neg F121 := ⟨fun x => ⟨-x.re, -x.im⟩⟩
private instance : Sub F121 := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
private instance : Mul F121 := ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
private instance : Inv F121 := ⟨fun x => ⟨x.re * (x.re ^ 2 + x.im ^ 2)⁻¹, -x.im * (x.re ^ 2 + x.im ^ 2)⁻¹⟩⟩
private instance : NatCast F121 := ⟨fun n => ⟨(n : ZMod 11), 0⟩⟩
private instance : IntCast F121 := ⟨fun n => ⟨(n : ZMod 11), 0⟩⟩

private lemma F121.ext {x y : F121} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

private lemma F121.zero_re : (0 : F121).re = 0 := rfl
private lemma F121.zero_im : (0 : F121).im = 0 := rfl
private lemma F121.one_re : (1 : F121).re = 1 := rfl
private lemma F121.one_im : (1 : F121).im = 0 := rfl
private lemma F121.add_re (x y : F121) : (x + y).re = x.re + y.re := rfl
private lemma F121.add_im (x y : F121) : (x + y).im = x.im + y.im := rfl
private lemma F121.mul_re (x y : F121) : (x * y).re = x.re * y.re - x.im * y.im := rfl
private lemma F121.mul_im (x y : F121) : (x * y).im = x.re * y.im + x.im * y.re := rfl

private instance : CommRing F121 where
  add_assoc x y z := F121.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := F121.ext (zero_add _) (zero_add _)
  add_zero x := F121.ext (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := F121.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm x y := F121.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg x y := F121.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  mul_assoc x y z := F121.ext
    (by simp only [F121.mul_re, F121.mul_im]; ring)
    (by simp only [F121.mul_re, F121.mul_im]; ring)
  one_mul x := F121.ext
    (by simp only [F121.mul_re, F121.one_re, F121.one_im]; ring)
    (by simp only [F121.mul_im, F121.one_re, F121.one_im]; ring)
  mul_one x := F121.ext
    (by simp only [F121.mul_re, F121.one_re, F121.one_im]; ring)
    (by simp only [F121.mul_im, F121.one_re, F121.one_im]; ring)
  left_distrib x y z := F121.ext
    (by simp only [F121.mul_re, F121.add_re, F121.add_im]; ring)
    (by simp only [F121.mul_im, F121.add_re, F121.add_im]; ring)
  right_distrib x y z := F121.ext
    (by simp only [F121.mul_re, F121.add_re, F121.add_im]; ring)
    (by simp only [F121.mul_im, F121.add_re, F121.add_im]; ring)
  zero_mul x := F121.ext
    (by simp only [F121.mul_re, F121.zero_re, F121.zero_im]; ring)
    (by simp only [F121.mul_im, F121.zero_re, F121.zero_im]; ring)
  mul_zero x := F121.ext
    (by simp only [F121.mul_re, F121.zero_re, F121.zero_im]; ring)
    (by simp only [F121.mul_im, F121.zero_re, F121.zero_im]; ring)
  mul_comm x y := F121.ext
    (by simp only [F121.mul_re]; ring)
    (by simp only [F121.mul_im]; ring)
  natCast_zero := F121.ext (by show ((0 : ℕ) : ZMod 11) = 0; simp) rfl
  natCast_succ n := F121.ext (by show ((n + 1 : ℕ) : ZMod 11) = (n : ZMod 11) + 1; exact Nat.cast_succ n)
    (by show (0 : ZMod 11) = 0 + 0; ring)
  intCast_ofNat n := F121.ext rfl rfl
  intCast_negSucc n := F121.ext (by show (Int.negSucc n : ZMod 11) = -((n + 1 : ℕ) : ZMod 11); exact Int.cast_negSucc n)
    (by show (0 : ZMod 11) = -0; ring)

private instance : Field F121 where
  exists_pair_ne := ⟨0, 1, fun h => by
    have := congrArg F121.re h
    exact (by decide : (0 : ZMod 11) ≠ 1) this⟩
  mul_inv_cancel x hx := by
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    have hn : x.re ^ 2 + x.im ^ 2 ≠ 0 := fun h0 => by
      obtain ⟨h1, h2⟩ := f121_norm_eq_zero x.re x.im h0
      exact hx (F121.ext h1 h2)
    apply F121.ext
    · change x.re * (x.re * (x.re ^ 2 + x.im ^ 2)⁻¹) -
        x.im * (-x.im * (x.re ^ 2 + x.im ^ 2)⁻¹) = 1
      field_simp [hn]; ring
    · change x.re * (-x.im * (x.re ^ 2 + x.im ^ 2)⁻¹) +
        x.im * (x.re * (x.re ^ 2 + x.im ^ 2)⁻¹) = 0
      ring
  inv_zero := F121.ext
    (by show (0 : ZMod 11) * ((0 : ZMod 11) ^ 2 + (0 : ZMod 11) ^ 2)⁻¹ = 0; simp)
    (by show -(0 : ZMod 11) * ((0 : ZMod 11) ^ 2 + (0 : ZMod 11) ^ 2)⁻¹ = 0; simp)
  nnqsmul := _
  qsmul := _

private instance : CharP F121 11 where
  cast_eq_zero_iff n := by
    constructor
    · intro h
      have := congrArg F121.re h
      exact (ZMod.natCast_eq_zero_iff n 11).mp this
    · intro h
      apply F121.ext
      · exact (ZMod.natCast_eq_zero_iff n 11).mpr h
      · rfl

private lemma exists_F121 :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K 11),
      Fintype.card K = 121 ∧ ∃ i : K, i ^ 2 = -1 := by
  refine ⟨F121, inferInstance, inferInstance, inferInstance, card_F121, ⟨0, 1⟩, ?_⟩
  apply F121.ext
  · show (0 : ZMod 11) * 0 - 1 * 1 = -1; decide
  · show (0 : ZMod 11) * 1 + 1 * 0 = -0; decide

/-! ### Part 2: Exact orders `|SL(2, 𝔽₁₁)| = 1320` and `|PSL(2, 𝔽₁₁)| = 660` -/

private lemma card_SL2F11 : Fintype.card (SpecialLinearGroup (Fin 2) (ZMod 11)) = 1320 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  let S := { v : ZMod 11 × ZMod 11 // v ≠ (0, 0) } × ZMod 11
  let e : SpecialLinearGroup (Fin 2) (ZMod 11) ≃ S :=
    { toFun := fun g =>
        (⟨(g.1 0 0, g.1 1 0), fun h => by
          have ha : g.1 0 0 = 0 := congrArg Prod.fst h
          have hc : g.1 1 0 = 0 := congrArg Prod.snd h
          have hd : g.1.det = 1 := g.2
          rw [Matrix.det_fin_two, ha, hc] at hd
          simp at hd⟩,
         if g.1 0 0 ≠ 0 then g.1 0 1 else g.1 1 1)
      invFun := fun ⟨⟨⟨a, c⟩, hne⟩, t⟩ =>
        if ha : a ≠ 0 then
          ⟨Matrix.of ![![a, t], ![c, (1 + c * t) / a]], by
            rw [det2]; field_simp [ha]; ring⟩
        else
          have hc : c ≠ 0 := fun hc0 => hne (Prod.ext (not_not.mp ha) hc0)
          ⟨Matrix.of ![![a, -1 / c], ![c, t]], by
            rw [det2, not_not.mp ha]; field_simp [hc]; ring⟩
      left_inv := fun g => by
        apply Subtype.ext; ext i j
        have hd : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
          have := g.2; rwa [Matrix.det_fin_two] at this
        by_cases ha : g.1 0 0 ≠ 0
        · simp only [ha, ne_eq, not_false_eq_true, ↓reduceDIte, ↓reduceIte]
          fin_cases i <;> fin_cases j <;> simp
          field_simp [ha]; linear_combination -hd
        · have ha0 : g.1 0 0 = 0 := not_not.mp ha
          have hc : g.1 1 0 ≠ 0 := fun hc0 => by simp [ha0, hc0] at hd
          simp only [ha, ↓reduceDIte, ↓reduceIte]
          fin_cases i <;> fin_cases j <;> simp [ha0]
          field_simp [hc]; rw [ha0, zero_mul, zero_sub] at hd; linear_combination hd
      right_inv := fun ⟨⟨⟨a, c⟩, hne⟩, t⟩ => by
        by_cases ha : a ≠ 0
        · simp [ha]
        · have ha0 : a = 0 := not_not.mp ha
          simp [ha0] }
  rw [Fintype.card_congr e, Fintype.card_prod]
  have hcardS : Fintype.card { v : ZMod 11 × ZMod 11 // v ≠ (0, 0) } = 120 := by
    rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_subtype_eq]
    simp
  rw [hcardS]; simp

private lemma mem_center_SL2F11_iff (g : SpecialLinearGroup (Fin 2) (ZMod 11)) :
    g ∈ Subgroup.center (SpecialLinearGroup (Fin 2) (ZMod 11)) ↔
      g.1 = 1 ∨ g.1 = -1 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  constructor
  · intro hg
    let E1 : SpecialLinearGroup (Fin 2) (ZMod 11) :=
      ⟨Matrix.of ![![1, 1], ![0, 1]], by rw [det2]; simp⟩
    let E2 : SpecialLinearGroup (Fin 2) (ZMod 11) :=
      ⟨Matrix.of ![![1, 0], ![1, 1]], by rw [det2]; simp⟩
    have hc1 : E1.1 * g.1 = g.1 * E1.1 :=
      congrArg Subtype.val (Subgroup.mem_center_iff.mp hg E1)
    have hc2 : E2.1 * g.1 = g.1 * E2.1 :=
      congrArg Subtype.val (Subgroup.mem_center_iff.mp hg E2)
    have e1_00 := congrFun (congrFun hc1 0) 0
    have e1_01 := congrFun (congrFun hc1 0) 1
    have e2_00 := congrFun (congrFun hc2 0) 0
    rw [mat2_mul E1.1 g.1, mat2_mul g.1 E1.1] at e1_00 e1_01
    rw [mat2_mul E2.1 g.1, mat2_mul g.1 E2.1] at e2_00
    simp only [E1, E2, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, mul_one, zero_mul, mul_zero, add_zero] at e1_00 e1_01 e2_00
    have h10 : g.1 1 0 = 0 := by linear_combination e1_00
    have h01 : g.1 0 1 = 0 := by linear_combination -e2_00
    have hdiag : g.1 0 0 = g.1 1 1 := by linear_combination -e1_01
    have hd : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
      have := g.2; rwa [Matrix.det_fin_two] at this
    rw [h01, h10, ← hdiag] at hd
    simp only [mul_zero, sub_zero] at hd
    have hsq : g.1 0 0 ^ 2 = 1 ^ 2 := by simpa [sq] using hd
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | hm1
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [h1, ← hdiag, h01, h10]
    · right; ext i j; fin_cases i <;> fin_cases j <;> simp [hm1, ← hdiag, h01, h10]
  · intro hg
    rw [Subgroup.mem_center_iff]
    intro h; apply Subtype.ext
    rcases hg with h1 | hm1
    · show h.1 * g.1 = g.1 * h.1; rw [h1, mul_one, one_mul]
    · show h.1 * g.1 = g.1 * h.1; rw [hm1, mul_neg, neg_mul, mul_one, one_mul]

private lemma card_PSL2F11 : Fintype.card PSL2F11 = 660 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  let Z := Subgroup.center (SpecialLinearGroup (Fin 2) (ZMod 11))
  let m1 : SpecialLinearGroup (Fin 2) (ZMod 11) :=
    ⟨-1, by rw [Matrix.det_fin_two]; simp⟩
  have h1m1 : (1 : ZMod 11) ≠ -1 := fun h => by
    have hv := congrArg ZMod.val h
    rw [ZMod.val_one] at hv; change 1 = 10 at hv; omega
  have hne : (1 : SpecialLinearGroup (Fin 2) (ZMod 11)) ≠ m1 := by
    intro h
    have := congrFun (congrFun (congrArg Subtype.val h) 0) 0
    simp [m1] at this
    exact h1m1 this
  have hcardZ : Nat.card Z = 2 := by
    rw [Nat.card_eq_fintype_card]
    let e : Z ≃ Bool :=
      { toFun := fun g => decide (g.1 = 1)
        invFun := fun b =>
          if b then ⟨1, (mem_center_SL2F11_iff 1).mpr (Or.inl rfl)⟩
          else ⟨m1, (mem_center_SL2F11_iff m1).mpr (Or.inr rfl)⟩
        left_inv := fun g => by
          rcases (mem_center_SL2F11_iff g.1).mp g.2 with h1 | hm1
          · apply Subtype.ext; simp [show g.1 = 1 from Subtype.ext h1]
          · apply Subtype.ext; simp [show g.1 = m1 from Subtype.ext hm1, hne.symm]
        right_inv := fun b => by cases b <;> simp [hne.symm] }
    rw [Fintype.card_congr e]; simp
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcardZ, card_SL2F11] at hmul
  change Fintype.card (SpecialLinearGroup (Fin 2) (ZMod 11) ⧸ Z) = 660
  omega

/-! ### Part 3: Explicit `SL(2, 𝔽₁₁) ↪ SU(2, K)` over any char-11 field with `i^2 = -1` -/

private lemma fro_add {K : Type*} [Field K] [CharP K 11] (x y : K) :
    (x + y) ^ 11 = x ^ 11 + y ^ 11 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact add_pow_char x y 11

private lemma fro_neg {K : Type*} [Field K] [CharP K 11] (x : K) :
    (-x) ^ 11 = -x ^ 11 := by
  have hodd : Odd 11 := by decide
  rw [hodd.neg_pow]

private lemma fro_zmod {K : Type*} [Field K] [CharP K 11] (a : ZMod 11) :
    (ZMod.castHom (dvd_refl 11) K a) ^ 11 = ZMod.castHom (dvd_refl 11) K a := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  rw [← map_pow, ZMod.pow_card]

private lemma froCT_mul {K : Type*} [Field K] [CharP K 11]
    (A B : Matrix (Fin 2) (Fin 2) K) :
    froConjTranspose (A * B) = froConjTranspose B * froConjTranspose A := by
  ext i j
  rw [mat2_mul (froConjTranspose B) (froConjTranspose A) i j]
  simp only [froConjTranspose, Matrix.of_apply]
  rw [mat2_mul A B j i, fro_add, mul_pow, mul_pow]
  ring

private lemma froCT_one {K : Type*} [Field K] [CharP K 11] :
    froConjTranspose (1 : Matrix (Fin 2) (Fin 2) K) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [froConjTranspose, Matrix.one_apply]

private lemma onX0_of_unitary {K : Type*} [Field K] [CharP K 11]
    (M : Matrix (Fin 2) (Fin 2) K)
    (hU : froConjTranspose M * M = 1) (p : K × K × K × K) :
    onX0 (actTuple M p) ↔ onX0 p := by
  have h00 : M 0 0 ^ 11 * M 0 0 + M 1 0 ^ 11 * M 1 0 = 1 := by
    have := congrFun (congrFun hU 0) 0
    rw [mat2_mul (froConjTranspose M) M 0 0] at this
    simpa [froConjTranspose] using this
  have h01 : M 0 0 ^ 11 * M 0 1 + M 1 0 ^ 11 * M 1 1 = 0 := by
    have := congrFun (congrFun hU 0) 1
    rw [mat2_mul (froConjTranspose M) M 0 1] at this
    simpa [froConjTranspose] using this
  have h10 : M 0 1 ^ 11 * M 0 0 + M 1 1 ^ 11 * M 1 0 = 0 := by
    have := congrFun (congrFun hU 1) 0
    rw [mat2_mul (froConjTranspose M) M 1 0] at this
    simpa [froConjTranspose] using this
  have h11 : M 0 1 ^ 11 * M 0 1 + M 1 1 ^ 11 * M 1 1 = 1 := by
    have := congrFun (congrFun hU 1) 1
    rw [mat2_mul (froConjTranspose M) M 1 1] at this
    simpa [froConjTranspose] using this
  have hpow12 : ∀ a b : K, (a + b) ^ 12 = (a ^ 11 + b ^ 11) * (a + b) := fun a b => by
    rw [show (12 : ℕ) = 11 + 1 by norm_num, pow_add, pow_one, fro_add]
  have hsum :
      (M 0 0 * p.1 + M 0 1 * p.2.1) ^ 12 + (M 1 0 * p.1 + M 1 1 * p.2.1) ^ 12 =
        p.1 ^ 12 + p.2.1 ^ 12 := by
    rw [hpow12, hpow12, mul_pow, mul_pow, mul_pow, mul_pow]
    linear_combination
      p.1 ^ 12 * h00 + p.1 ^ 11 * p.2.1 * h01 + p.1 * p.2.1 ^ 11 * h10 + p.2.1 ^ 12 * h11
  simp only [onX0, actTuple, hsum]

private lemma char11_part {K : Type*} [Field K] [CharP K 11] (i : K) (hi : i ^ 2 = -1) :
    (∀ t0 t1 x y : K,
      12 * t0 ^ 11 = 0 → 12 * t1 ^ 11 = 0 → 3 * x ^ 2 = 0 → 2 * y = 0 →
      t0 = 0 ∧ t1 = 0 ∧ x = 0 ∧ y = 0) ∧
    (∀ v : Fin 4 → K, (∀ j : Fin 4, 4 * v j ^ 3 = 0) → v = 0) ∧
    (∃ Φ : SpecialLinearGroup (Fin 2) (ZMod 11) →* GeneralLinearGroup (Fin 2) K,
      Function.Injective Φ ∧
      (∀ g : SpecialLinearGroup (Fin 2) (ZMod 11), froConjTranspose (Φ g).1 * (Φ g).1 = 1) ∧
      (∀ g : SpecialLinearGroup (Fin 2) (ZMod 11), (Φ g).1.det = 1) ∧
      (∀ g : SpecialLinearGroup (Fin 2) (ZMod 11), (Φ g).1 = 1 ∨ (Φ g).1 = -1 ↔
        g ∈ Subgroup.center (SpecialLinearGroup (Fin 2) (ZMod 11))) ∧
      (∀ (g : SpecialLinearGroup (Fin 2) (ZMod 11)) (p : K × K × K × K),
        onX0 (actTuple (Φ g).1 p) ↔ onX0 p) ∧
      (∀ (g : SpecialLinearGroup (Fin 2) (ZMod 11)) (p q : K × K × K × K),
        wEquiv p q → wEquiv (actTuple (Φ g).1 p) (actTuple (Φ g).1 q)) ∧
      (∀ p : K × K × K × K, wEquiv (actTuple (-1 : Matrix (Fin 2) (Fin 2) K) p) p) ∧
      (∀ (g : SpecialLinearGroup (Fin 2) (ZMod 11)) (a b c d : K),
        (actTuple (Φ g).1 (a, b, 0, 0)).1 * (actTuple (Φ g).1 (c, d, 0, 0)).2.1 -
        (actTuple (Φ g).1 (a, b, 0, 0)).2.1 * (actTuple (Φ g).1 (c, d, 0, 0)).1 =
          a * d - b * c) ∧
      (∀ g : SpecialLinearGroup (Fin 2) (ZMod 11),
        (∀ j : K × K × K × K, onX0 j → wEquiv j (actTuple (Φ g).1 j)) →
        g ∈ Subgroup.center (SpecialLinearGroup (Fin 2) (ZMod 11))) ∧
      (∃ U : GeneralLinearGroup (Fin 2) K,
        froConjTranspose U.1 * U.1 = 1 ∧
        U.1.det = 1 ∧
        U ^ 11 = 1 ∧
        U.1 ≠ 1 ∧
        U.1 ≠ -1 ∧
        (∀ p : K × K × K × K, onX0 (actTuple U.1 p) ↔ onX0 p))) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h11 : (11 : K) = 0 := CharP.cast_eq_zero K 11
  have h2ne : (2 : K) ≠ 0 := fun h =>
    one_ne_zero (α := K) (by linear_combination 6 * h - h11)
  have h3ne : (3 : K) ≠ 0 := fun h =>
    one_ne_zero (α := K) (by linear_combination 4 * h - h11)
  have h4ne : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2ne h2ne
  have h12eq : (12 : K) = 1 := by linear_combination h11
  have h10 : (10 : K) = -1 := by linear_combination h11
  have hi_fro : i ^ 11 = -i := by
    calc i ^ 11 = (i ^ 2) ^ 5 * i := by ring
      _ = (-1 : K) ^ 5 * i := by rw [hi]
      _ = -i := by ring
  let α : K := 1 + 3 * i
  have h3fro : (3 : K) ^ 11 = 3 := by
    have := fro_zmod (K := K) (3 : ZMod 11)
    rwa [show ZMod.castHom (dvd_refl 11) K (3 : ZMod 11) = (3 : K) from map_ofNat _ 3] at this
  have hα_fro : α ^ 11 = 1 - 3 * i := by
    dsimp only [α]
    rw [fro_add, one_pow, mul_pow, h3fro, hi_fro]
    ring
  have hα12 : α ^ 12 = -1 := by
    calc α ^ 12 = α ^ 11 * α := by ring
      _ = (1 - 3 * i) * (1 + 3 * i) := by rw [hα_fro]
      _ = 1 - 9 * i ^ 2 := by ring
      _ = 10 := by rw [hi]; ring
      _ = -1 := h10
  have hα_ne : α ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by norm_num)] at hα12
    exact zero_ne_one (neg_eq_zero.mp hα12.symm).symm
  let P : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![1, i], ![α, -i * α]]
  let Pinv : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![6, 6 * α⁻¹], ![-6 * i, 6 * i * α⁻¹]]
  let J : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![0, 2 * i], ![-2 * i, 0]]
  have hPPinv : P * Pinv = 1 := by
    ext r s; rw [mat2_mul P Pinv r s]; fin_cases r <;> fin_cases s <;>
      simp only [P, Pinv, Matrix.of_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
        Matrix.one_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true]
    · linear_combination h11 - 6 * hi
    · rw [show 1 * (6 * α⁻¹) + i * (6 * i * α⁻¹) = 6 * (1 + i ^ 2) * α⁻¹ by ring, hi]; ring
    · linear_combination 6 * α * hi
    · rw [show α * (6 * α⁻¹) + -i * α * (6 * i * α⁻¹) = 6 * (1 - i ^ 2) * (α * α⁻¹) by ring,
        mul_inv_cancel₀ hα_ne, mul_one]
      linear_combination h11 - 6 * hi
  have hPinvP : Pinv * P = 1 := by
    ext r s; rw [mat2_mul Pinv P r s]; fin_cases r <;> fin_cases s <;>
      simp only [P, Pinv, Matrix.of_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
        Matrix.one_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true]
    · rw [show 6 * 1 + 6 * α⁻¹ * α = 6 + 6 * (α⁻¹ * α) by ring, inv_mul_cancel₀ hα_ne]
      linear_combination h11
    · rw [show 6 * i + 6 * α⁻¹ * (-i * α) = 6 * i * (1 - α⁻¹ * α) by ring,
        inv_mul_cancel₀ hα_ne]; ring
    · rw [show -6 * i * 1 + 6 * i * α⁻¹ * α = 6 * i * (α⁻¹ * α - 1) by ring,
        inv_mul_cancel₀ hα_ne]; ring
    · rw [show -6 * i * i + 6 * i * α⁻¹ * (-i * α) = -6 * i ^ 2 * (1 + α⁻¹ * α) by ring,
        inv_mul_cancel₀ hα_ne]
      linear_combination h11 - 12 * hi
  have hP_herm : froConjTranspose P * P = J := by
    ext r s; rw [mat2_mul (froConjTranspose P) P r s]
    fin_cases r <;> fin_cases s <;>
      simp only [froConjTranspose, P, J, Matrix.of_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, hi_fro, mul_pow, fro_neg, hα_fro]
    · rw [show (1 - 3 * i) * α = α ^ 11 * α by rw [hα_fro], ← pow_succ, hα12]; ring
    · rw [show (1 - 3 * i) * (-i * α) = -i * (α ^ 11 * α) by rw [hα_fro]; ring, ← pow_succ, hα12]; ring
    · rw [show -i * 1 + - -i * (1 - 3 * i) * α = -i + i * (α ^ 11 * α) by
        rw [hα_fro]; ring, ← pow_succ, hα12]; ring
    · rw [show -i * i + - -i * (1 - 3 * i) * (-i * α) = -i ^ 2 - i ^ 2 * (α ^ 11 * α) by
        rw [hα_fro]; ring, ← pow_succ, hα12]; ring
  let castM : Matrix (Fin 2) (Fin 2) (ZMod 11) →+* Matrix (Fin 2) (Fin 2) K :=
    (ZMod.castHom (dvd_refl 11) K).mapMatrix
  have hcast_inj : Function.Injective castM := fun A B h => by
    ext r s
    exact (ZMod.castHom (dvd_refl 11) K).injective (congrFun (congrFun h r) s)
  have hcast_fro : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 11),
      froConjTranspose (castM M) = (castM M).transpose := by
    intro M; ext r s
    simp only [froConjTranspose, Matrix.of_apply, Matrix.transpose_apply, castM,
      RingHom.mapMatrix_apply, Matrix.map_apply]
    exact fro_zmod (M s r)
  have hJ_inv : ∀ g : SpecialLinearGroup (Fin 2) (ZMod 11),
      (castM g.1).transpose * J * castM g.1 = J := by
    intro g
    have hdetK : (castM g.1) 0 0 * (castM g.1) 1 1 - (castM g.1) 0 1 * (castM g.1) 1 0 = 1 := by
      have hd : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
        have := g.2; rwa [Matrix.det_fin_two] at this
      have := congrArg (ZMod.castHom (dvd_refl 11) K) hd
      simpa [castM] using this
    ext r s; rw [mat2_mul ((castM g.1).transpose * J) (castM g.1) r s,
      mat2_mul (castM g.1).transpose J r 0, mat2_mul (castM g.1).transpose J r 1]
    fin_cases r <;> fin_cases s <;>
      simp only [J, Matrix.of_apply, Matrix.transpose_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    · ring
    · linear_combination 2 * i * hdetK
    · linear_combination -2 * i * hdetK
    · ring
  let Φval : SpecialLinearGroup (Fin 2) (ZMod 11) → Matrix (Fin 2) (Fin 2) K :=
    fun g => P * castM g.1 * Pinv
  have hΦ_mul : ∀ g h, Φval (g * h) = Φval g * Φval h := by
    intro g h
    change P * castM (g * h).1 * Pinv = (P * castM g.1 * Pinv) * (P * castM h.1 * Pinv)
    rw [show (g * h).1 = g.1 * h.1 from rfl, map_mul]
    calc P * (castM g.1 * castM h.1) * Pinv
        = P * castM g.1 * 1 * castM h.1 * Pinv := by simp only [Matrix.mul_assoc, mul_one]
      _ = P * castM g.1 * (Pinv * P) * castM h.1 * Pinv := by rw [hPinvP]
      _ = P * castM g.1 * Pinv * (P * castM h.1 * Pinv) := by simp only [Matrix.mul_assoc]
  have hΦ_one : Φval 1 = 1 := by
    change P * castM (1 : SpecialLinearGroup (Fin 2) (ZMod 11)).1 * Pinv = 1
    rw [show (1 : SpecialLinearGroup (Fin 2) (ZMod 11)).1 = 1 from rfl, map_one, Matrix.mul_one, hPPinv]
  let Φ : SpecialLinearGroup (Fin 2) (ZMod 11) →* GeneralLinearGroup (Fin 2) K :=
    { toFun := fun g =>
        ⟨Φval g, Φval g⁻¹,
         by rw [← hΦ_mul, mul_inv_cancel, hΦ_one],
         by rw [← hΦ_mul, inv_mul_cancel, hΦ_one]⟩
      map_one' := Units.ext hΦ_one
      map_mul' := fun g h => Units.ext (hΦ_mul g h) }
  have hΦ_inj : Function.Injective Φ := by
    intro g h heq
    have hm : P * castM g.1 * Pinv = P * castM h.1 * Pinv := congrArg Units.val heq
    have hm' : castM g.1 = castM h.1 := by
      have hconj : Pinv * (P * castM g.1 * Pinv) * P = Pinv * (P * castM h.1 * Pinv) * P :=
        congrArg (fun X => Pinv * X * P) hm
      calc castM g.1 = (Pinv * P) * castM g.1 * (Pinv * P) := by rw [hPinvP, one_mul, mul_one]
        _ = Pinv * (P * castM g.1 * Pinv) * P := by simp only [Matrix.mul_assoc]
        _ = Pinv * (P * castM h.1 * Pinv) * P := hconj
        _ = (Pinv * P) * castM h.1 * (Pinv * P) := by simp only [Matrix.mul_assoc]
        _ = castM h.1 := by rw [hPinvP, one_mul, mul_one]
    exact Subtype.ext (hcast_inj hm')
  have hΦ_unitary : ∀ g : SpecialLinearGroup (Fin 2) (ZMod 11),
      froConjTranspose (Φ g).1 * (Φ g).1 = 1 := by
    intro g
    change froConjTranspose (P * castM g.1 * Pinv) * (P * castM g.1 * Pinv) = 1
    rw [froCT_mul, froCT_mul, hcast_fro]
    have hPinv_fro : froConjTranspose Pinv * froConjTranspose P = 1 := by
      rw [← froCT_mul, hPPinv, froCT_one]
    calc froConjTranspose Pinv * ((castM g.1).transpose * froConjTranspose P) *
            (P * castM g.1 * Pinv)
        = froConjTranspose Pinv *
            ((castM g.1).transpose * (froConjTranspose P * P) * castM g.1) * Pinv := by
              simp only [Matrix.mul_assoc]
      _ = froConjTranspose Pinv *
            ((castM g.1).transpose * J * castM g.1) * Pinv := by rw [hP_herm]
      _ = froConjTranspose Pinv * J * Pinv := by rw [hJ_inv g]
      _ = froConjTranspose Pinv * (froConjTranspose P * P) * Pinv := by rw [← hP_herm]
      _ = (froConjTranspose Pinv * froConjTranspose P) * (P * Pinv) := by
              simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hPinv_fro, hPPinv, mul_one]
  have hΦ_det : ∀ g : SpecialLinearGroup (Fin 2) (ZMod 11), (Φ g).1.det = 1 := by
    intro g
    change (P * castM g.1 * Pinv).det = 1
    rw [Matrix.det_mul, Matrix.det_mul,
      show P.det * (castM g.1).det * Pinv.det = (P.det * Pinv.det) * (castM g.1).det by ring,
      ← Matrix.det_mul, hPPinv, Matrix.det_one, one_mul]
    have hd : g.1.det = 1 := g.2
    have hdetK : (castM g.1) 0 0 * (castM g.1) 1 1 - (castM g.1) 0 1 * (castM g.1) 1 0 = 1 := by
      rw [Matrix.det_fin_two] at hd
      have := congrArg (ZMod.castHom (dvd_refl 11) K) hd
      simpa [castM] using this
    rw [Matrix.det_fin_two]; exact hdetK
  have hΦ_pm : ∀ g : SpecialLinearGroup (Fin 2) (ZMod 11),
      (Φ g).1 = 1 ∨ (Φ g).1 = -1 ↔
        g ∈ Subgroup.center (SpecialLinearGroup (Fin 2) (ZMod 11)) := by
    intro g; rw [mem_center_SL2F11_iff]
    constructor
    · rintro (h1 | hm1)
      · left
        have hm' : castM g.1 = castM 1 := by
          calc castM g.1 = (Pinv * P) * castM g.1 * (Pinv * P) := by rw [hPinvP, one_mul, mul_one]
            _ = Pinv * (P * castM g.1 * Pinv) * P := by simp only [Matrix.mul_assoc]
            _ = Pinv * (Φ g).1 * P := rfl
            _ = Pinv * 1 * P := by rw [h1]
            _ = 1 := by rw [Matrix.mul_one, hPinvP]
            _ = castM 1 := (map_one castM).symm
        exact hcast_inj hm'
      · right
        have hm' : castM g.1 = castM (-1) := by
          calc castM g.1 = (Pinv * P) * castM g.1 * (Pinv * P) := by rw [hPinvP, one_mul, mul_one]
            _ = Pinv * (P * castM g.1 * Pinv) * P := by simp only [Matrix.mul_assoc]
            _ = Pinv * (Φ g).1 * P := rfl
            _ = Pinv * (-1) * P := by rw [hm1]
            _ = -1 := by rw [mul_neg, neg_mul, Matrix.mul_one, hPinvP]
            _ = castM (-1) := by rw [map_neg, map_one]
        exact hcast_inj hm'
    · rintro (h1 | hm1)
      · left; change P * castM g.1 * Pinv = 1; rw [h1, map_one, Matrix.mul_one, hPPinv]
      · right; change P * castM g.1 * Pinv = -1
        rw [hm1, map_neg, map_one, mul_neg, neg_mul, Matrix.mul_one, hPPinv]
  have hΦ_symp : ∀ (g : SpecialLinearGroup (Fin 2) (ZMod 11)) (a b c d : K),
      (actTuple (Φ g).1 (a, b, 0, 0)).1 * (actTuple (Φ g).1 (c, d, 0, 0)).2.1 -
      (actTuple (Φ g).1 (a, b, 0, 0)).2.1 * (actTuple (Φ g).1 (c, d, 0, 0)).1 =
        a * d - b * c := by
    intro g a b c d
    have hd := hΦ_det g
    rw [Matrix.det_fin_two] at hd
    simp only [actTuple]
    linear_combination (a * d - b * c) * hd
  have hΦ_faith : ∀ g : SpecialLinearGroup (Fin 2) (ZMod 11),
      (∀ j : K × K × K × K, onX0 j → wEquiv j (actTuple (Φ g).1 j)) →
        g ∈ Subgroup.center (SpecialLinearGroup (Fin 2) (ZMod 11)) := by
    intro g hfix
    have h1 := hfix (1, 0, -1, 0) (by simp only [onX0]; ring)
    have h2 := hfix (0, 1, -1, 0) (by simp only [onX0]; ring)
    have h3 := hfix (1, 1, 2, 1) (by simp only [onX0]; linear_combination h11)
    rcases h1 with ⟨u1, hu10, hu11, _, _⟩
    rcases h2 with ⟨u2, hu20, hu21, _, _⟩
    rcases h3 with ⟨u3, hu30, hu31, _, _⟩
    simp only [actTuple, mul_one, mul_zero, add_zero, zero_add] at hu10 hu11 hu20 hu21 hu30 hu31
    have h01 : (Φ g).1 0 1 = 0 := hu20
    have h10' : (Φ g).1 1 0 = 0 := hu11
    have h00 : (Φ g).1 0 0 = (u3 : K) := by rw [h01, add_zero] at hu30; exact hu30
    have h11' : (Φ g).1 1 1 = (u3 : K) := by rw [h10', zero_add] at hu31; exact hu31
    have hd := hΦ_det g
    rw [Matrix.det_fin_two, h00, h11', h01, h10'] at hd
    simp only [mul_zero, sub_zero] at hd
    have hsq : (u3 : K) ^ 2 = 1 ^ 2 := by simpa [sq] using hd
    rw [← hΦ_pm g]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hu1 | hum1
    · left; ext r s; fin_cases r <;> fin_cases s <;> simp [h00, h11', h01, h10', hu1]
    · right; ext r s; fin_cases r <;> fin_cases s <;> simp [h00, h11', h01, h10', hum1]
  -- Explicit order-11 generator
  let g11 : SpecialLinearGroup (Fin 2) (ZMod 11) :=
    ⟨Matrix.of ![![1, 1], ![0, 1]], by rw [det2]; simp⟩
  have hg11_pow : g11 ^ 11 = 1 := by
    apply Subtype.ext
    let Mn : ℕ → Matrix (Fin 2) (Fin 2) (ZMod 11) := fun n => Matrix.of ![![1, (n : ZMod 11)], ![0, 1]]
    have hpow : ∀ n : ℕ, (g11.1) ^ n = Mn n := by
      intro n; induction n with
      | zero => ext r s; fin_cases r <;> fin_cases s <;> simp [Mn]
      | succ n ih =>
        rw [pow_succ, ih]; ext r s
        rw [mat2_mul (Mn n) g11.1 r s]
        fin_cases r <;> fin_cases s <;> simp [Mn, g11, Nat.cast_succ] <;> ring
    change g11.1 ^ 11 = 1
    rw [hpow 11]
    ext r s; fin_cases r <;> fin_cases s <;> simp [Mn] <;> exact ZMod.natCast_self 11
  have hg11_nc : g11 ∉ Subgroup.center (SpecialLinearGroup (Fin 2) (ZMod 11)) := by
    rw [mem_center_SL2F11_iff]
    rintro (h1 | hm1)
    · have := congrFun (congrFun h1 0) 1; simp [g11] at this
    · have := congrFun (congrFun hm1 0) 1; simp [g11] at this
  refine ⟨?_, ?_, Φ, hΦ_inj, hΦ_unitary, hΦ_det, hΦ_pm,
    fun g p => onX0_of_unitary (Φ g).1 (hΦ_unitary g) p, ?_, ?_, hΦ_symp, hΦ_faith,
    ⟨Φ g11, hΦ_unitary g11, hΦ_det g11,
      by rw [← map_pow, hg11_pow, map_one],
      fun h1 => hg11_nc ((hΦ_pm g11).mp (Or.inl h1)),
      fun hm1 => hg11_nc ((hΦ_pm g11).mp (Or.inr hm1)),
      fun p => onX0_of_unitary (Φ g11).1 (hΦ_unitary g11) p⟩⟩
  · -- Smoothness of X₀
    intro t0 t1 x y ht0 ht1 hx hy
    rw [h12eq, one_mul] at ht0 ht1
    exact ⟨eq_zero_of_pow_eq_zero ht0, eq_zero_of_pow_eq_zero ht1,
      eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hx).resolve_left h3ne),
      (mul_eq_zero.mp hy).resolve_left h2ne⟩
  · -- Smoothness of Y
    intro v hv; ext j
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp (hv j)).resolve_left h4ne)
  · -- Preserves weighted equivalence
    rintro g p q ⟨u, h0, h1, hx, hy⟩
    refine ⟨u, ?_, ?_, hx, hy⟩
    · simp only [actTuple, h0, h1]; ring
    · simp only [actTuple, h0, h1]; ring
  · -- `-1` acts trivially on weighted classes
    intro p
    refine ⟨-1, ?_, ?_, ?_, ?_⟩ <;> simp [actTuple, Matrix.neg_apply] <;> norm_num

end MO473262Aux

theorem OMA.solution : type_of% @OMA.S_mo_473262.main :=
  ⟨MO473262Aux.exists_F121,
   ⟨MO473262Aux.card_SL2F11, MO473262Aux.card_PSL2F11⟩,
   fun _ _ _ i hi => MO473262Aux.char11_part i hi⟩

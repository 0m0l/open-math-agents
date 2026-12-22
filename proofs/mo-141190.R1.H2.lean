import OMAReductions.R_mo_141190_R1

-- Step mo-141190.R1.H2: hypothesis H2 of reduction mo-141190.R1
-- Credit: @UlteriorAI
-- H2 := ∀ (k : ℕ), 2 ≤ k → ∀ (A B : Set (MarkedGroups k)),     IsClopen A → IsClopen B → freePoint k ∉ A → ∀ hB : freePoint k ∈ B,     ∃ (R : Set B) (V : ℕ → Set B),       IsOpen R ∧ (∀ n, IsOpen (V n)) ∧ (∀ n, Disjoint R (V n)) ∧       Pairwise (fun i j => Disjoint (V i) (V j)) ∧       (R ∪ ⋃ n, V n) = {⟨freePoint k, hB⟩}ᶜ ∧       ∀ n, Nonempty (A ≃ₜ V n)

/-!
Every clopen set avoiding the free marking has clopen copies in each neighborhood
of that marking. For a one-word cylinder, use a finite simple quotient that separates
the relator and the finitely many words defining the neighborhood. The diagonal
quotient is a direct product. Its multiplication table gives finitely many defining
relations, and omitting a nonidentity element of the simple factor selects the copy.
Compactness extends the construction to arbitrary clopen sets, and a decreasing
sequence of clopen neighborhoods makes the copies accumulate only at the free marking.

For the finite simple quotients, we use a Sanov-style representation by shears and
reduction to PSL(2, ZMod p). Wilton's alternating quotients give another source of
separating finite simple quotients. See https://ems.press/journals/lem/articles/12091.
-/

open Matrix
open scoped MatrixGroups Pointwise Function

namespace MarkedGroupSimpleQuotients

private def shear {R : Type*} [CommRing R] {i j : Fin 2} (h : i ≠ j) :
    Multiplicative R →* SL(2, R) where
  toFun a := SpecialLinearGroup.transvection h a.toAdd
  map_one' := SpecialLinearGroup.transvection_coeff_zero h
  map_mul' a b := SpecialLinearGroup.transvection_add h a.toAdd b.toAdd

private def upper {R : Type*} [CommRing R] (a : R) : SL(2, R) :=
  SpecialLinearGroup.transvection (i := 0) (j := 1) (by decide) a

private def lower {R : Type*} [CommRing R] (a : R) : SL(2, R) :=
  SpecialLinearGroup.transvection (i := 1) (j := 0) (by decide) a

private theorem upper_power {R : Type*} [CommRing R] (n : ℤ) (a : R) :
    upper a ^ n = upper ((n : R) * a) := by
  simpa [shear, upper, zsmul_eq_mul] using
    (shear (R := R) (i := 0) (j := 1) (by decide)).map_zpow (Multiplicative.ofAdd a) n |>.symm

private theorem lower_power {R : Type*} [CommRing R] (n : ℤ) (a : R) :
    lower a ^ n = lower ((n : R) * a) := by
  simpa [shear, lower, zsmul_eq_mul] using
    (shear (R := R) (i := 1) (j := 0) (by decide)).map_zpow (Multiplicative.ofAdd a) n |>.symm

private theorem upper_action {R : Type*} [CommRing R] (a : R) (v : Fin 2 → R) :
    (upper a • v) 0 = v 0 + a * v 1 ∧ (upper a • v) 1 = v 1 := by
  let M := (1 : Matrix (Fin 2) (Fin 2) R) + Matrix.single 0 1 a
  change (M *ᵥ v) 0 = _ ∧ (M *ᵥ v) 1 = _
  simp [M, Matrix.add_mulVec, Matrix.single_mulVec_eq, Pi.add_apply, one_ne_zero]

private theorem lower_action {R : Type*} [CommRing R] (a : R) (v : Fin 2 → R) :
    (lower a • v) 0 = v 0 ∧ (lower a • v) 1 = v 1 + a * v 0 := by
  let M := (1 : Matrix (Fin 2) (Fin 2) R) + Matrix.single 1 0 a
  change (M *ᵥ v) 0 = _ ∧ (M *ᵥ v) 1 = _
  simp [M, Matrix.add_mulVec, Matrix.single_mulVec_eq, Pi.add_apply, zero_ne_one]

private def around {R : Type*} [CommRing R] (c a : R) : SL(2, R) :=
  upper c * lower a * (upper c)⁻¹

private theorem around_power {R : Type*} [CommRing R] (n : ℤ) (c a : R) :
    around c a ^ n = around c ((n : R) * a) := by
  change (MulAut.conj (upper c) (lower a)) ^ n = _
  rw [← map_zpow, lower_power]
  rfl

private theorem around_action (c a : ℚ) (v : Fin 2 → ℚ) :
    (around c a • v) 0 - c * (around c a • v) 1 = v 0 - c * v 1 ∧
      (around c a • v) 1 = v 1 + a * (v 0 - c * v 1) := by
  have hi : (upper c)⁻¹ = upper (-c) := SpecialLinearGroup.transvection_inv _ _
  simp only [around, hi, mul_smul]
  rw [(upper_action c _).1, (upper_action c _).2, (lower_action a _).1,
    (lower_action a _).2, (upper_action (-c) _).1, (upper_action (-c) _).2]
  constructor <;> ring

private def scale (m : ℕ) : ℕ := 6 * (m + 3)

/-- The first generator is an upper shear. Each remaining generator is a
lower shear conjugated by an upper shear with a distinct integer parameter. -/
private def marking {R : Type*} [CommRing R] (m : ℕ) : Fin (m + 2) → SL(2, R) :=
  Fin.cases (upper (scale m : R)) (fun i => around (i.val : R) (scale m : R))

private theorem map_shear {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {i j : Fin 2} (h : i ≠ j) (a : R) :
    SpecialLinearGroup.map f (SpecialLinearGroup.transvection h a) =
      SpecialLinearGroup.transvection h (f a) := by
  apply Subtype.ext
  ext x y
  change ((1 + Matrix.single i j a : Matrix (Fin 2) (Fin 2) R).map f) x y = _
  change f ((1 : Matrix (Fin 2) (Fin 2) R) x y + Matrix.single i j a x y) =
    ((1 : Matrix (Fin 2) (Fin 2) S) + Matrix.single i j (f a)) x y
  simp [Matrix.add_apply, Matrix.single, Matrix.one_apply, apply_ite f]

private theorem map_marking {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (m : ℕ) (i : Fin (m + 2)) :
    SpecialLinearGroup.map f (marking (R := R) m i) = marking (R := S) m i := by
  cases i using Fin.cases with
  | zero => simp [marking, upper, map_shear]
  | succ i => simp [marking, around, upper, lower, map_shear]


private def outer (m : ℕ) : Set (Fin 2 → ℚ) :=
  {v | (m + 2 : ℚ) * |v 1| < |v 0|}

private def inner {m : ℕ} (i : Fin (m + 1)) : Set (Fin 2 → ℚ) :=
  {v | 3 * |v 0 - (i.val : ℚ) * v 1| < |v 1|}

private theorem inner_pos {m : ℕ} {i : Fin (m + 1)} {v : Fin 2 → ℚ}
    (hv : v ∈ inner i) : 0 < |v 1| :=
  (mul_nonneg (by norm_num) (abs_nonneg _)).trans_lt hv

private theorem inner_bound {m : ℕ} {i : Fin (m + 1)} {v : Fin 2 → ℚ}
    (hv : v ∈ inner i) : |v 0| < (m + 2 : ℚ) * |v 1| := by
  have h : |v 0| ≤ |v 0 - (i.val : ℚ) * v 1| + (i.val : ℚ) * |v 1| := by
    simpa [abs_mul, abs_of_nonneg (Nat.cast_nonneg i.val : (0 : ℚ) ≤ _)] using
      abs_add_le (v 0 - (i.val : ℚ) * v 1) ((i.val : ℚ) * v 1)
  have hi : (i.val : ℚ) ≤ (m : ℚ) := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
  change 3 * |v 0 - (i.val : ℚ) * v 1| < |v 1| at hv
  nlinarith [inner_pos (i := i) (v := v) hv, abs_nonneg (v 0 - (i.val : ℚ) * v 1)]

private theorem near_separation {m : ℕ} {i j : Fin (m + 1)} (hij : i ≠ j)
    (v : Fin 2 → ℚ) :
    |v 1| ≤ |v 0 - (i.val : ℚ) * v 1| + |v 0 - (j.val : ℚ) * v 1| := by
  have hne : (j.val : ℤ) - (i.val : ℤ) ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast (show j.val ≠ i.val from fun h => hij (Fin.ext h.symm))
  have hgap : (1 : ℚ) ≤ |(j.val : ℚ) - (i.val : ℚ)| := by
    exact_mod_cast Int.one_le_abs hne
  have h₁ := mul_le_mul_of_nonneg_right hgap (abs_nonneg (v 1))
  rw [one_mul, ← abs_mul] at h₁
  calc
    |v 1| ≤ |((j.val : ℚ) - (i.val : ℚ)) * v 1| := h₁
    _ = |(v 0 - (i.val : ℚ) * v 1) + -(v 0 - (j.val : ℚ) * v 1)| := by
      congr 1
      ring
    _ ≤ _ := by simpa only [abs_neg] using
      abs_add_le (v 0 - (i.val : ℚ) * v 1) (-(v 0 - (j.val : ℚ) * v 1))

private theorem far_separation {m : ℕ} (i : Fin (m + 1)) {v : Fin 2 → ℚ}
    (hv : v ∈ outer m) : |v 1| < |v 0 - (i.val : ℚ) * v 1| := by
  have h : |v 0| ≤ |v 0 - (i.val : ℚ) * v 1| + (i.val : ℚ) * |v 1| := by
    simpa [abs_mul, abs_of_nonneg (Nat.cast_nonneg i.val : (0 : ℚ) ≤ _)] using
      abs_add_le (v 0 - (i.val : ℚ) * v 1) ((i.val : ℚ) * v 1)
  have hi : (i.val : ℚ) ≤ (m : ℚ) := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
  change (m + 2 : ℚ) * |v 1| < |v 0| at hv
  nlinarith [abs_nonneg (v 1)]

private theorem abs_scale_le (m : ℕ) {n : ℤ} (hn : n ≠ 0) :
    (scale m : ℚ) ≤ |(n : ℚ) * (scale m : ℚ)| := by
  have hn' : (1 : ℚ) ≤ |(n : ℚ)| := by exact_mod_cast Int.one_le_abs hn
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (scale m) : (0 : ℚ) ≤ _)]
  simpa using mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg (scale m) : (0 : ℚ) ≤ _)

private theorem shift_into_outer {m : ℕ} {i : Fin (m + 1)} {v : Fin 2 → ℚ}
    {n : ℤ} (hn : n ≠ 0) (hv : v ∈ inner i) :
    upper ((n : ℚ) * (scale m : ℚ)) • v ∈ outer m := by
  have hpos := inner_pos hv
  have hv' := inner_bound hv
  have hscale := mul_le_mul_of_nonneg_right (abs_scale_le m hn) (abs_nonneg (v 1))
  rw [← abs_mul] at hscale
  have ht := abs_add_le (v 0 + ((n : ℚ) * (scale m : ℚ)) * v 1) (-v 0)
  rw [abs_neg, show v 0 + ((n : ℚ) * (scale m : ℚ)) * v 1 + -v 0 =
    ((n : ℚ) * (scale m : ℚ)) * v 1 by ring] at ht
  change (m + 2 : ℚ) * |(upper _ • v) 1| < |(upper _ • v) 0|
  rw [(upper_action _ _).1, (upper_action _ _).2]
  change ((scale m : ℚ) * |v 1| ≤ _) at hscale
  have hsc : (2 * (m + 2) : ℚ) ≤ (scale m : ℚ) := by
    simp only [scale, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    linarith [Nat.cast_nonneg (α := ℚ) m]
  linarith [mul_le_mul_of_nonneg_right hsc (abs_nonneg (v 1))]

private theorem conjugate_into_inner {m : ℕ} {i : Fin (m + 1)} {v : Fin 2 → ℚ}
    {n : ℤ} (hn : n ≠ 0)
    (hv : |v 1| < 3 * |v 0 - (i.val : ℚ) * v 1|) :
    around (i.val : ℚ) ((n : ℚ) * (scale m : ℚ)) • v ∈ inner i := by
  let x := v 0 - (i.val : ℚ) * v 1
  let a := (n : ℚ) * (scale m : ℚ)
  have hscale := mul_le_mul_of_nonneg_right (abs_scale_le m hn) (abs_nonneg x)
  change (scale m : ℚ) * |x| ≤ |a| * |x| at hscale
  rw [← abs_mul] at hscale
  have ht := abs_add_le (v 1 + a * x) (-v 1)
  rw [abs_neg, show v 1 + a * x + -v 1 = a * x by ring] at ht
  change 3 * |(around _ _ • v) 0 - (i.val : ℚ) * (around _ _ • v) 1| <
    |(around _ _ • v) 1|
  rw [(around_action _ _ _).1, (around_action _ _ _).2]
  change 3 * |x| < |v 1 + a * x|
  change |v 1| < 3 * |x| at hv
  have hsc : (6 : ℚ) ≤ (scale m : ℚ) := by
    simp only [scale, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    linarith [Nat.cast_nonneg (α := ℚ) m]
  linarith [mul_le_mul_of_nonneg_right hsc (abs_nonneg x)]

/-- Nonzero powers of a generator send every other generator's region into its own.
The ping-pong lemma then gives faithfulness. -/
private theorem rational_marking_injective (m : ℕ) :
    Function.Injective (FreeGroup.lift (marking (R := ℚ) m)) := by
  let a := marking (R := ℚ) m
  let h (i : Fin (m + 2)) := FreeGroup.lift (fun _ : Unit => a i)
  let X : Fin (m + 2) → Set (Fin 2 → ℚ) := Fin.cases (outer m) inner
  have hX : ∀ i, (X i).Nonempty := by
    intro i
    cases i using Fin.cases with
    | zero =>
      refine ⟨![1,0], ?_⟩
      change (m + 2 : ℚ) * |0| < |1|
      norm_num
    | succ i =>
      refine ⟨![(i.val : ℚ), 1], ?_⟩
      change 3 * |(i.val : ℚ) - (i.val : ℚ) * 1| < |1|
      norm_num
  have hoc {i : Fin (m + 1)} : Disjoint (outer m) (inner i) :=
    Set.disjoint_left.mpr fun _ hv hv' => (not_lt_of_gt hv) (inner_bound hv')
  have hd : Pairwise (Disjoint on X) := by
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · exact hoc
    · exact hoc.symm
    · rename_i i j
      apply Set.disjoint_left.mpr
      intro v hi hj
      change v ∈ inner i at hi
      change v ∈ inner j at hj
      have hsep := near_separation (fun he : i = j => hij (congrArg Fin.succ he)) v
      change 3 * |v 0 - (i.val : ℚ) * v 1| < |v 1| at hi
      change 3 * |v 0 - (j.val : ℚ) * v 1| < |v 1| at hj
      linarith [abs_nonneg (v 1)]
  have hcard : 3 ≤ Cardinal.mk (Fin (m + 2)) ∨
      ∃ _ : Fin (m + 2), 3 ≤ Cardinal.mk (FreeGroup Unit) := by
    right
    exact ⟨0, (Cardinal.natCast_lt_aleph0 (n := 3)).le.trans (Cardinal.aleph0_le_mk _)⟩
  have hp : Pairwise fun i j => ∀ w : FreeGroup Unit, w ≠ 1 → h i w • X j ⊆ X i := by
    intro i j hij w hw v hv
    obtain ⟨u, hu, rfl⟩ := Set.mem_smul_set.mp hv
    let n : ℤ := FreeGroup.freeGroupUnitEquivInt w
    have hword : FreeGroup.of () ^ n = w := FreeGroup.freeGroupUnitEquivInt.left_inv w
    have hn : n ≠ 0 := by
      intro he
      exact hw (by simpa [he] using hword.symm)
    have heval : h i w = a i ^ n := calc
      h i w = h i (FreeGroup.of () ^ n) := congrArg (h i) hword.symm
      _ = a i ^ n := by simp [h]
    rw [heval]
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · change upper (scale m : ℚ) ^ n • u ∈ outer m
      rw [upper_power]
      exact shift_into_outer hn hu
    · rename_i i
      change around (i.val : ℚ) (scale m : ℚ) ^ n • u ∈ inner i
      rw [around_power]
      have hf := far_separation i hu
      exact conjugate_into_inner hn (by linarith [abs_nonneg (u 0 - (i.val : ℚ) * u 1)])
    · rename_i i j
      change around (i.val : ℚ) (scale m : ℚ) ^ n • u ∈ inner i
      rw [around_power]
      change 3 * |u 0 - (j.val : ℚ) * u 1| < |u 1| at hu
      have hs := near_separation (fun he : i = j => hij (congrArg Fin.succ he)) u
      exact conjugate_into_inner hn (by linarith [abs_nonneg (u 1)])
  have hl : FreeGroup.lift a =
      (Monoid.CoprodI.lift h).comp freeGroupEquivCoprodI.toMonoidHom := by
    ext i
    simp [h]
  rw [hl]
  exact (Monoid.CoprodI.lift_injective_of_ping_pong h hcard X hX hd hp).comp
    freeGroupEquivCoprodI.injective

private theorem residual_marking_surjective (m p : ℕ) [Fact p.Prime]
    (hp : scale m < p) : Function.Surjective (FreeGroup.lift (marking (R := ZMod p) m)) := by
  let f := FreeGroup.lift (marking (R := ZMod p) m)
  have hu : upper (scale m : ZMod p) ∈ f.range :=
    ⟨FreeGroup.of 0, by simp [f, marking]⟩
  have hl : lower (scale m : ZMod p) ∈ f.range :=
    ⟨FreeGroup.of ((0 : Fin (m + 1)).succ), by
      rw [show f (FreeGroup.of ((0 : Fin (m + 1)).succ)) = marking m ((0 : Fin (m + 1)).succ)
        by simp [f]]
      change around ((0 : Fin (m + 1)).val : ZMod p) (scale m : ZMod p) = _
      simp [around, upper]⟩
  have ha : (scale m : ZMod p) ≠ 0 := by
    intro he
    have h := (ZMod.natCast_eq_zero_iff (scale m) p).mp he
    exact (not_lt_of_ge (Nat.le_of_dvd (by simp [scale]) h)) hp
  have hem (b : ZMod p) : ∃ n : ℤ, (n : ZMod p) * (scale m : ZMod p) = b := by
    let c := b / (scale m : ZMod p)
    refine ⟨(c.val : ℤ), ?_⟩
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, div_mul_cancel₀ _ ha]
  have hP (i j : Fin 2) (hij : i ≠ j) (b : ZMod p) :
      SpecialLinearGroup.transvection hij b ∈ f.range := by
    obtain ⟨n, hn⟩ := hem b
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change upper b ∈ f.range
      rw [← hn, ← upper_power]
      exact f.range.zpow_mem hu _
    · change lower b ∈ f.range
      rw [← hn, ← lower_power]
      exact f.range.zpow_mem hl _
    · exact (hij rfl).elim
  exact MonoidHom.range_eq_top.mp (top_unique fun A _ =>
    SL2.transvection_induction (fun a => a ∈ f.range) hP (fun _ _ => f.range.mul_mem) A)

private theorem integer_marking_injective (m : ℕ)
    (hinj : Function.Injective (FreeGroup.lift (marking (R := ℚ) m))) :
    Function.Injective (FreeGroup.lift (marking (R := ℤ) m)) := by
  apply Function.Injective.of_comp (f := SpecialLinearGroup.map (Int.castRingHom ℚ))
  change Function.Injective ((SpecialLinearGroup.map (Int.castRingHom ℚ)).comp
    (FreeGroup.lift (marking (R := ℤ) m)))
  have he : (SpecialLinearGroup.map (Int.castRingHom ℚ)).comp
      (FreeGroup.lift (marking (R := ℤ) m)) = FreeGroup.lift (marking (R := ℚ) m) := by
    apply FreeGroup.ext_hom
    intro i
    simpa using map_marking (Int.castRingHom ℚ) m i
  exact he ▸ hinj

private def defect {R : Type*} [CommRing R] (A : SL(2, R)) (i j : Fin 2) : R :=
  (A : Matrix (Fin 2) (Fin 2) R) i j -
    (Matrix.scalar (Fin 2) ((A : Matrix (Fin 2) (Fin 2) R) 0 0)) i j

private theorem center_iff_no_defect {R : Type*} [CommRing R] (A : SL(2, R)) :
    A ∈ Subgroup.center (SL(2, R)) ↔ ∀ i j, defect A i j = 0 := by
  constructor
  · intro h i j
    have hA := SpecialLinearGroup.scalar_eq_self_of_mem_center h 0
    simp [defect, hA]
  · intro h
    let r := (A : Matrix (Fin 2) (Fin 2) R) 0 0
    have hA : Matrix.scalar (Fin 2) r = (A : Matrix (Fin 2) (Fin 2) R) := by
      ext i j
      exact (sub_eq_zero.mp (h i j)).symm
    apply Matrix.SpecialLinearGroup.mem_center_iff.mpr
    refine ⟨r, ?_, hA⟩
    have hd := A.property
    rw [← hA] at hd
    change (Matrix.diagonal (fun _ : Fin 2 => r)).det = 1 at hd
    simpa [Matrix.det_diagonal] using hd

private theorem no_integer_center {m : ℕ}
    {f : FreeGroup (Fin (m + 2)) →* SL(2, ℤ)} (hf : Function.Injective f)
    {w : FreeGroup (Fin (m + 2))} (hw : w ≠ 1) :
    f w ∉ Subgroup.center (SL(2, ℤ)) := by
  intro h
  obtain ⟨r, hr, hA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp h
  have hp : f w ^ 2 = 1 := by
    apply Subtype.ext
    change (↑(f w) : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 = 1
    rw [← hA, ← map_pow]
    rw [Fintype.card_fin] at hr
    rw [hr, map_one]
  apply hw
  apply (pow_eq_one_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
  apply hf
  rw [map_pow, map_one, hp]

private theorem map_defect {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : SL(2, R)) (i j : Fin 2) :
    defect (SpecialLinearGroup.map f A) i j = f (defect A i j) := by
  simp [defect, SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.scalar_apply, Matrix.diagonal_apply, apply_ite f]

private theorem residue_of_nonzero (p : ℕ) (a : ℤ) (ha : a ≠ 0)
    (hp : a.natAbs < p) : (a : ZMod p) ≠ 0 := by
  intro hz
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hz
  have hn : p ∣ a.natAbs := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hd
  exact (not_lt_of_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hn)) hp

/-- A prime exceeding the integer defects preserves all required nonscalar images.
The first two generators still generate the special linear group over that prime field. -/
private theorem separate_in_PSL (m : ℕ)
    (hinj : Function.Injective (FreeGroup.lift (marking (R := ℚ) m)))
    (W : Finset (FreeGroup (Fin (m + 2)))) (hW : ∀ w ∈ W, w ≠ 1) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (_ : IsSimpleGroup Q),
      Subgroup.center Q = ⊥ ∧
      ∃ ρ : FreeGroup (Fin (m + 2)) →* Q, Function.Surjective ρ ∧ ∀ w ∈ W, ρ w ≠ 1 := by
  classical
  let f := FreeGroup.lift (marking (R := ℤ) m)
  have hf : Function.Injective f := integer_marking_injective m hinj
  let bound := W.sup (fun w => (Finset.univ : Finset (Fin 2 × Fin 2)).sup
    (fun ij => (defect (f w) ij.1 ij.2).natAbs))
  obtain ⟨p, hbig, hp⟩ := Nat.exists_infinite_primes (bound + scale m + 5)
  let : Fact p.Prime := ⟨hp⟩
  have hp4 : 4 ≤ Nat.card (ZMod p) := by rw [Nat.card_eq_fintype_card, ZMod.card]; omega
  let Q := PSL(2, ZMod p)
  let : IsSimpleGroup Q := Matrix.ProjectiveSpecialLinearGroup.rank_two_simple hp4
  let v := QuotientGroup.mk' (Subgroup.center (SL(2, ZMod p)))
  let g := FreeGroup.lift (marking (R := ZMod p) m)
  have hg : Function.Surjective g := residual_marking_surjective m p (by omega)
  have he : g = (SpecialLinearGroup.map (Int.castRingHom (ZMod p))).comp f := by
    apply FreeGroup.ext_hom
    intro i
    simpa [g, f] using (map_marking (Int.castRingHom (ZMod p)) m i).symm
  let : Group.IsPerfect (SL(2, ZMod p)) := by
    constructor
    have h2 : (2 : ZMod p) ≠ 0 := by
      simpa using residue_of_nonzero p 2 (by decide) (by norm_num; omega)
    have h3 : (3 : ZMod p) ≠ 0 := by
      simpa using residue_of_nonzero p 3 (by decide) (by norm_num; omega)
    apply SL2.commutator_eq_top h2
    intro h
    apply h3
    linear_combination h
  refine ⟨Q, inferInstance, inferInstance, inferInstance,
    Group.IsPerfect.center_quotient_center_eq_bot _, v.comp g,
    (QuotientGroup.mk'_surjective _).comp hg, ?_⟩
  intro w hw hz
  have hnc := no_integer_center hf (hW w hw)
  rw [center_iff_no_defect] at hnc
  push Not at hnc
  obtain ⟨i, j, hij⟩ := hnc
  have hbd : (defect (f w) i j).natAbs ≤ bound :=
    (Finset.le_sup (f := fun ij : Fin 2 × Fin 2 => (defect (f w) ij.1 ij.2).natAbs)
      (Finset.mem_univ (i,j))).trans (Finset.le_sup (f := fun w => (Finset.univ : Finset (Fin 2 × Fin 2)).sup
      (fun ij => (defect (f w) ij.1 ij.2).natAbs)) hw)
  have hz' := (QuotientGroup.eq_one_iff _).mp hz
  have hd := (center_iff_no_defect (g w)).mp hz' i j
  have hcast : (Int.castRingHom (ZMod p)) (defect (f w) i j) = 0 := by
    rw [he] at hd
    exact (map_defect (Int.castRingHom (ZMod p)) (f w) i j).symm.trans hd
  exact residue_of_nonzero p _ hij (by omega) hcast

end MarkedGroupSimpleQuotients

open Set Topology

namespace MarkedGroupReplication

/-- A decreasing clopen sequence at the distinguished point forces the chosen copies
to be locally finite on the punctured space. -/
private theorem partitions_of_copies {X C : Type*} [TopologicalSpace X]
    [TopologicalSpace C] (p : X) (U : ℕ → Set X)
    (hU : ∀ n, IsClopen (U n)) (hpU : ∀ n, p ∈ U n)
    (hmono : Antitone U) (hinter : ∀ x, x ≠ p → ∃ n, x ∉ U n)
    (hcopy : ∀ D : Set X, IsClopen D → p ∈ D →
      ∃ W : Set X, IsClopen W ∧ W ⊆ D ∧ p ∉ W ∧ Nonempty (C ≃ₜ W)) :
    ∃ (R : Set X) (V : ℕ → Set X),
      IsOpen R ∧ (∀ n, IsOpen (V n)) ∧ (∀ n, Disjoint R (V n)) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      (R ∪ ⋃ n, V n) = {p}ᶜ ∧ ∀ n, Nonempty (C ≃ₜ V n) := by
  classical
  let Neighborhood := {D : Set X // IsClopen D ∧ p ∈ D}
  let copies (n : ℕ) (D : Neighborhood) :=
    Classical.choose (hcopy (D.1 ∩ U n) (D.2.1.inter (hU n)) ⟨D.2.2, hpU n⟩)
  have hcopies (n : ℕ) (D : Neighborhood) :
      IsClopen (copies n D) ∧ copies n D ⊆ D.1 ∩ U n ∧ p ∉ copies n D ∧
        Nonempty (C ≃ₜ copies n D) :=
    Classical.choose_spec (hcopy (D.1 ∩ U n) (D.2.1.inter (hU n)) ⟨D.2.2, hpU n⟩)
  let D : ℕ → Neighborhood := fun n => Nat.rec ⟨univ, isClopen_univ, mem_univ p⟩
    (fun m E => ⟨E.1 \ copies m E, E.2.1.diff (hcopies m E).1,
      E.2.2, (hcopies m E).2.2.1⟩) n
  let V : ℕ → Set X := fun n => copies n (D n)
  have hVc (n : ℕ) : IsClopen (V n) := (hcopies n (D n)).1
  have hVD (n : ℕ) : V n ⊆ (D n).1 := (hcopies n (D n)).2.1.trans inter_subset_left
  have hVU (n : ℕ) : V n ⊆ U n := (hcopies n (D n)).2.1.trans inter_subset_right
  have hVp (n : ℕ) : p ∉ V n := (hcopies n (D n)).2.2.1
  have hDs (n : ℕ) : (D (n + 1)).1 = (D n).1 \ V n := rfl
  have hD : Antitone fun n => (D n).1 :=
    antitone_nat_of_succ_le fun n => hDs n ▸ sdiff_subset
  have hVlt {i j : ℕ} (hij : i < j) : Disjoint (V i) (V j) := by
    rw [Set.disjoint_left]
    intro x hi hj
    have h : x ∈ (D (i + 1)).1 := hD hij (hVD j hj)
    rw [hDs] at h
    exact h.2 hi
  have hV : Pairwise (fun i j => Disjoint (V i) (V j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hVlt h
    · exact (hVlt h).symm
  let R : Set X := ({p} ∪ ⋃ n, V n)ᶜ
  have hR : IsOpen R := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    have hxp : x ≠ p := fun h => hx (Or.inl (mem_singleton_iff.mpr h))
    obtain ⟨n, hn⟩ := hinter x hxp
    let E : Set X := (U n)ᶜ ∩ ⋂ i : Fin n, (V i)ᶜ
    have hE : IsOpen E := (hU n).compl.isOpen.inter
      (isClopen_iInter_of_finite fun i : Fin n => (hVc i).compl).isOpen
    refine ⟨E, ?_, hE, hn, mem_iInter.mpr fun i => ?_⟩
    · intro y hy hbad
      rcases hbad with hp | hv
      · obtain rfl := mem_singleton_iff.mp hp
        exact hy.1 (hpU n)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hv
        by_cases hn' : i < n
        · exact (mem_iInter.mp hy.2 ⟨i, hn'⟩) hi
        · exact hy.1 (hmono (Nat.le_of_not_gt hn') (hVU i hi))
    · exact fun hi => hx (Or.inr (mem_iUnion.mpr ⟨i, hi⟩))
  refine ⟨R, V, hR, fun n => (hVc n).isOpen, ?_, hV, ?_,
    fun n => (hcopies n (D n)).2.2.2⟩
  · intro n
    rw [Set.disjoint_left]
    exact fun x hx hVx => hx (Or.inr (mem_iUnion.mpr ⟨n, hVx⟩))
  · ext x
    simp only [R, mem_union, mem_compl_iff, mem_singleton_iff]
    have h : x ∈ ⋃ n, V n → x ≠ p := by
      rintro hv rfl
      obtain ⟨n, hn⟩ := mem_iUnion.mp hv
      exact hVp n hn
    tauto

open OMA.S_mo_141190

private def trivialMarking (k : ℕ) : MarkedGroups k := ⟨⊥, inferInstance⟩

private def cylinder {k : ℕ} (w : FreeGroup (Fin k)) : Set (MarkedGroups k) :=
  {N | w ∈ N.1}

private theorem continuous_word {k : ℕ} (w : FreeGroup (Fin k)) :
    @Continuous (MarkedGroups k) Prop inferInstance ⊥ (fun N => w ∈ N.1) :=
  continuous_iInf_dom (i := w) continuous_induced_dom

private theorem isClopen_cylinder {k : ℕ} (w : FreeGroup (Fin k)) :
    IsClopen (cylinder w) := by
  let : TopologicalSpace Prop := ⊥
  let : DiscreteTopology Prop := ⟨rfl⟩
  simpa [cylinder] using
    (isClopen_discrete ({True} : Set Prop)).preimage (continuous_word w)

private theorem nontrivial_mem_of_ne_trivial {k : ℕ} {N : MarkedGroups k}
    (hne : N ≠ trivialMarking k) : ∃ w : FreeGroup (Fin k), w ∈ N.1 ∧ w ≠ 1 := by
  by_contra! h
  apply hne
  apply Subtype.ext
  exact le_antisymm (fun w hw => Subgroup.mem_bot.mpr (h w hw)) bot_le

private theorem marked_partition_of_local_copies {k : ℕ} (A B : Set (MarkedGroups k))
    (hB : IsClopen B) (hp : trivialMarking k ∈ B)
    (hcopy : ∀ D : Set (MarkedGroups k), IsClopen D → trivialMarking k ∈ D →
      ∃ W : Set (MarkedGroups k), IsClopen W ∧ W ⊆ D ∧ trivialMarking k ∉ W ∧
        Nonempty (A ≃ₜ W)) :
    ∃ (R : Set B) (V : ℕ → Set B),
      IsOpen R ∧ (∀ n, IsOpen (V n)) ∧ (∀ n, Disjoint R (V n)) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      (R ∪ ⋃ n, V n) = {⟨trivialMarking k, hp⟩}ᶜ ∧ ∀ n, Nonempty (A ≃ₜ V n) := by
  classical
  let Wd := {w : FreeGroup (Fin k) // w ≠ 1}
  let : Encodable Wd := nonempty_encodable Wd |>.some
  let C (i : ℕ) : Set B := match Encodable.decode (α := Wd) i with
    | none => univ
    | some w => (Subtype.val ⁻¹' cylinder w.1)ᶜ
  have hC (i : ℕ) : IsClopen (C i) := by
    unfold C
    split
    · exact isClopen_univ
    · exact ((isClopen_cylinder _).preimage continuous_subtype_val).compl
  have hpC (i : ℕ) : (⟨trivialMarking k, hp⟩ : B) ∈ C i := by
    unfold C
    split
    · exact mem_univ _
    · rename_i w _
      exact fun hw => w.2 (Subgroup.mem_bot.mp (show w.1 ∈
        (⊥ : Subgroup (FreeGroup (Fin k))) from hw))
  let U (n : ℕ) : Set B := ⋂ i : Fin n, C i.val
  refine partitions_of_copies (X := B) (C := A) ⟨trivialMarking k, hp⟩ U
    (fun n => isClopen_iInter_of_finite fun i : Fin n => hC i)
    (fun n => mem_iInter.mpr fun i : Fin n => hpC i) ?_ ?_ ?_
  · intro i j hij x hx
    exact mem_iInter.mpr fun n : Fin i => mem_iInter.mp hx ⟨n, n.isLt.trans_le hij⟩
  · intro x hne
    obtain ⟨w, hw, hw'⟩ := nontrivial_mem_of_ne_trivial (fun h => hne (Subtype.ext h))
    let w' : Wd := ⟨w, hw'⟩
    let i := Encodable.encode w'
    refine ⟨i + 1, fun hx => ?_⟩
    have hh := mem_iInter.mp hx (⟨i, Nat.lt_succ_self i⟩ : Fin (i + 1))
    change x ∈ C i at hh
    have hd : Encodable.decode i = some w' := Encodable.encodek w'
    simp only [C, hd, mem_compl_iff, mem_preimage] at hh
    exact hh hw
  · intro D hD hpD
    have ho : IsOpen (Subtype.val '' D) := hB.isOpen.isOpenMap_subtype_val _ hD.isOpen
    have hc : IsClosed (Subtype.val '' D) :=
      hB.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ hD.isClosed
    obtain ⟨W, hW, hWD, hpW, ⟨e⟩⟩ := hcopy _ ⟨hc, ho⟩ ⟨⟨_, hp⟩, hpD, rfl⟩
    have hWB : W ⊆ B := hWD.trans (by rintro _ ⟨y, _, rfl⟩; exact y.2)
    refine ⟨Subtype.val ⁻¹' W, hW.preimage continuous_subtype_val, ?_, hpW,
      ⟨e.trans (Topology.IsEmbedding.homeomorphOfSubsetRange
        Topology.IsEmbedding.subtypeVal (by simpa using hWB)).symm⟩⟩
    intro x hx
    obtain ⟨y, hy, he⟩ := hWD hx
    exact Subtype.ext he ▸ hy


private noncomputable def disjoint_union_homeo {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {S T : Set X} (hS : IsClopen S) (hT : IsClopen T)
    (hdisj : Disjoint S T) : S ⊕ T ≃ₜ (S ∪ T : Set X) := by
  classical
  let f : S ⊕ T → (S ∪ T : Set X) :=
    Sum.elim (fun s => ⟨s.1, Or.inl s.2⟩) (fun t => ⟨t.1, Or.inr t.2⟩)
  have hf : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro (s | t) (s' | t') h
      · exact congrArg Sum.inl (Subtype.ext (congrArg (fun a : (S ∪ T : Set X) => a.1) h))
      · exact (Set.disjoint_left.mp hdisj s.2 ((congrArg Subtype.val h).symm ▸ t'.2)).elim
      · exact (Set.disjoint_left.mp hdisj s'.2 ((congrArg Subtype.val h).symm ▸ t.2)).elim
      · exact congrArg Sum.inr (Subtype.ext (congrArg (fun a : (S ∪ T : Set X) => a.1) h))
    · rintro ⟨x, hx | hx⟩
      · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
      · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS.isClosed.isCompact
  let : CompactSpace T := isCompact_iff_compactSpace.mp hT.isClosed.isCompact
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    ((continuous_subtype_val.subtype_mk _).sumElim (continuous_subtype_val.subtype_mk _))

/-- A finite cylinder cover of a clopen set gives a disjoint clopen partition by
successively subtracting the cylinders already used. -/
private theorem local_copy_of_cylinder_copies {k : ℕ}
    (hcopy : ∀ (w : FreeGroup (Fin k)), w ≠ 1 →
      ∀ D : Set (MarkedGroups k), IsClopen D → trivialMarking k ∈ D →
      ∃ W : Set (MarkedGroups k), IsClopen W ∧ W ⊆ D ∧ trivialMarking k ∉ W ∧
        Nonempty (cylinder w ≃ₜ W))
    (A : Set (MarkedGroups k)) (hA : IsClopen A) (hpA : trivialMarking k ∉ A)
    (D : Set (MarkedGroups k)) (hD : IsClopen D) (hpD : trivialMarking k ∈ D) :
    ∃ W : Set (MarkedGroups k), IsClopen W ∧ W ⊆ D ∧ trivialMarking k ∉ W ∧
      Nonempty (A ≃ₜ W) := by
  classical
  let : CompactSpace (MarkedGroups k) := markedGroups_compact k
  let : T2Space (MarkedGroups k) := markedGroups_t2 k
  let Words := {w : FreeGroup (Fin k) // w ≠ 1}
  have hcover : A ⊆ ⋃ w : Words, cylinder w.1 := by
    intro x hx
    obtain ⟨w, hw, hw'⟩ := nontrivial_mem_of_ne_trivial (fun h => hpA (h ▸ hx))
    exact mem_iUnion.mpr ⟨⟨w, hw'⟩, hw⟩
  obtain ⟨s, hs⟩ := hA.isClosed.isCompact.elim_finite_subcover
    (fun w : Words => cylinder w.1) (fun w => (isClopen_cylinder w.1).isOpen) hcover
  clear hcover
  induction s using Finset.induction_on generalizing A D with
  | empty =>
    have hA0 : A = ∅ := by simpa using hs
    subst A
    exact ⟨∅, isClopen_empty, empty_subset _, notMem_empty _, ⟨Homeomorph.refl _⟩⟩
  | @insert w s _ ih =>
    let C := cylinder w.1
    have hC : IsClopen C := isClopen_cylinder _
    let S := A ∩ C
    let T := A \ C
    have hS : IsClopen S := hA.inter hC
    have hT : IsClopen T := hA.diff hC
    have hpT : trivialMarking k ∉ T := fun h => hpA h.1
    have hST : Disjoint S T := Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.2 h₁.2
    have hSTA : S ∪ T = A := inter_union_sdiff A C
    obtain ⟨K, hK, hKD, hpK, ⟨e⟩⟩ := hcopy w.1 w.2 D hD hpD
    let f : C → MarkedGroups k := Subtype.val ∘ e
    have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp e.isEmbedding
    let S' : Set C := Subtype.val ⁻¹' A
    let J := f '' S'
    have hJK : J ⊆ K := by rintro _ ⟨x, _, rfl⟩; exact (e x).2
    have hJ : IsClopen J :=
      ⟨(hK.isClosed.isClosedMap_subtype_val.comp e.isClosedMap) _
          (hA.isClosed.preimage continuous_subtype_val),
        (hK.isOpen.isOpenMap_subtype_val.comp e.isOpenMap) _
          (hA.isOpen.preimage continuous_subtype_val)⟩
    have hS' : (Subtype.val : C → MarkedGroups k) ⁻¹' S = S' := by
      ext x
      exact ⟨fun h => h.1, fun h => ⟨h, x.2⟩⟩
    have eS : S ≃ₜ J :=
      ((IsEmbedding.subtypeVal.homeomorphOfSubsetRange
          (s := S) (fun x hx => ⟨⟨x, hx.2⟩, rfl⟩)).symm.trans
        (Homeomorph.setCongr hS')).trans (hf.homeomorphImage S')
    have hTs : T ⊆ ⋃ v ∈ s, cylinder v.1 := by
      intro x hx
      have h := hs hx.1
      simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left] at h
      exact h.resolve_left hx.2
    obtain ⟨L, hL, hLD, hpL, ⟨eT⟩⟩ :=
      ih T hT hpT (D \ K) (hD.diff hK) ⟨hpD, hpK⟩ hTs
    have hJL : Disjoint J L := Set.disjoint_left.mpr fun _ h₁ h₂ => (hLD h₂).2 (hJK h₁)
    exact ⟨J ∪ L, hJ.union hL, union_subset (hJK.trans hKD) (hLD.trans sdiff_subset),
      fun h => h.elim (fun h' => hpK (hJK h')) hpL,
      ⟨((Homeomorph.setCongr hSTA.symm).trans (disjoint_union_homeo hS hT hST).symm).trans
      ((eS.sumCongr eT).trans (disjoint_union_homeo hJ hL hJL))⟩⟩

private theorem neighborhood_contains_word_cylinder {k : ℕ}
    {D : Set (MarkedGroups k)} (hD : IsOpen D) (hpD : trivialMarking k ∈ D) :
    ∃ W : Finset (FreeGroup (Fin k)),
      (∀ w ∈ W, w ≠ 1) ∧ (⋂ w ∈ W, (cylinder w)ᶜ) ⊆ D := by
  classical
  have h := hD.mem_nhds hpD
  change D ∈ @nhds _ (⨅ w : FreeGroup (Fin k),
    TopologicalSpace.induced (fun N : MarkedGroups k => w ∈ N.1) ⊥) _ at h
  rw [nhds_iInf] at h
  obtain ⟨I, hI, V, hV, rfl⟩ := Filter.mem_iInf.mp h
  let W := hI.toFinset.filter (· ≠ 1)
  refine ⟨W, fun w hw => (Finset.mem_filter.mp hw).2, ?_⟩
  intro N hN
  simp only [mem_iInter] at hN ⊢
  intro i
  let : TopologicalSpace Prop := ⊥
  let : DiscreteTopology Prop := ⟨rfl⟩
  obtain ⟨E, hE, hEV⟩ := (mem_nhds_induced (fun N : MarkedGroups k => i.1 ∈ N.1)
    (trivialMarking k) _).mp (hV i)
  apply hEV
  change (i.1 ∈ N.1) ∈ E
  have hi : (i.1 ∈ (trivialMarking k).1) ∈ E := mem_of_mem_nhds hE
  convert hi using 1
  by_cases h : i.1 = 1
  · simp [h, trivialMarking]
  · have hwn : i.1 ∈ W := Finset.mem_filter.mpr ⟨hI.mem_toFinset.mpr i.2, h⟩
    have hnot : i.1 ∉ N.1 := hN i.1 hwn
    simp [hnot, h, trivialMarking]


private theorem prod_surjective_of_simple {F G Q : Type*} [Group F] [Group G]
    [Group Q] [IsSimpleGroup Q] (q : F →* G) (ρ : F →* Q)
    (hq : Function.Surjective q) (hρ : Function.Surjective ρ)
    {r : F} (hqr : q r = 1) (hρr : ρ r ≠ 1) : Function.Surjective (q.prod ρ) := by
  have hm : (q.ker.map ρ).Normal := (show q.ker.Normal from inferInstance).map ρ hρ
  have htop : q.ker.map ρ = ⊤ := hm.eq_bot_or_eq_top.resolve_left (by
    intro h
    have hr : ρ r ∈ q.ker.map ρ := ⟨r, hqr, rfl⟩
    exact hρr (Subgroup.mem_bot.mp (h ▸ hr)))
  rintro ⟨g, s⟩
  obtain ⟨x, hx⟩ := hq g
  have hy : (ρ x)⁻¹ * s ∈ q.ker.map ρ := htop ▸ Subgroup.mem_top _
  obtain ⟨y, hyq, hyρ⟩ := hy
  refine ⟨x * y, Prod.ext ?_ ?_⟩
  · change q (x * y) = g
    rw [map_mul, hx, show q y = 1 from hyq, mul_one]
  · change ρ (x * y) = s
    rw [map_mul, hyρ, mul_inv_cancel_left]

private theorem prod_normal_has_trivial_second {G Q : Type*} [Group G] [Group Q]
    [IsSimpleGroup Q] (hZ : Subgroup.center Q = ⊥)
    {J : Subgroup (G × Q)} [J.Normal] {s : Q} (hs : (1, s) ∉ J) :
    J ≤ (⊥ : Subgroup Q).comap (MonoidHom.snd G Q) := by
  have hN : (J.comap (MonoidHom.inr G Q)).Normal := inferInstance
  have hbot : J.comap (MonoidHom.inr G Q) = ⊥ := hN.eq_bot_or_eq_top.resolve_right (by
    intro htop
    exact hs (show s ∈ J.comap (MonoidHom.inr G Q) from htop ▸ Subgroup.mem_top _))
  rintro ⟨g, t⟩ ht
  change t ∈ (⊥ : Subgroup Q)
  rw [← hZ, Subgroup.mem_center_iff]
  intro u
  have hc := (show J.Normal from inferInstance).conj_mem (g,t) ht (1,u)
  have hcomm := J.mul_mem hc (J.inv_mem ht)
  have hcomm' : u * t * u⁻¹ * t⁻¹ ∈ J.comap (MonoidHom.inr G Q) := by
    change ((1 * g * (1 : G)⁻¹) * g⁻¹, (u * t * u⁻¹) * t⁻¹) ∈ J at hcomm
    simpa using hcomm
  rw [hbot, Subgroup.mem_bot] at hcomm'
  have := congrArg (fun v => v * t * u) hcomm'
  simpa [mul_assoc] using this

/-- Intersecting each normal subgroup in the cylinder with the kernel of the finite
quotient gives a clopen copy of the cylinder. Simplicity and the trivial center force
the normal subgroups in the image to have trivial projection to the finite factor. -/
private theorem cylinder_copy_of_quotient {k : ℕ} {r : FreeGroup (Fin k)}
    {Q : Type} [Group Q] [Finite Q] [IsSimpleGroup Q]
    (hZ : Subgroup.center Q = ⊥) (ρ : FreeGroup (Fin k) →* Q)
    (hρ : Function.Surjective ρ) (hr : ρ r ≠ 1)
    (W : Finset (FreeGroup (Fin k))) (hW : ∀ w ∈ W, ρ w ≠ 1)
    (F : Finset (FreeGroup (Fin k)))
    (hF : Subgroup.normalClosure (↑F : Set (FreeGroup (Fin k))) =
      (QuotientGroup.mk' (Subgroup.normalClosure {r})).ker ⊓ ρ.ker) :
    ∃ V : Set (MarkedGroups k), IsClopen V ∧ V ⊆ ⋂ w ∈ W, (cylinder w)ᶜ ∧
      trivialMarking k ∉ V ∧ Nonempty (cylinder r ≃ₜ V) := by
  classical
  let G := FreeGroup (Fin k) ⧸ Subgroup.normalClosure {r}
  let q : FreeGroup (Fin k) →* G := QuotientGroup.mk' (Subgroup.normalClosure {r})
  let f := q.prod ρ
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  have hqr : q r = 1 := (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (by simp))
  have hf : Function.Surjective f := prod_surjective_of_simple q ρ hq hρ hqr hr
  have hker : f.ker = q.ker ⊓ ρ.ker := by ext w; exact Prod.ext_iff
  have hF' : Subgroup.normalClosure (↑F : Set (FreeGroup (Fin k))) = f.ker := hF.trans hker.symm
  obtain ⟨z, hz⟩ := hf (1, ρ r)
  have hqz : q z = 1 := congrArg Prod.fst hz
  have hρz : ρ z = ρ r := congrArg Prod.snd hz
  let V := (⋂ w ∈ F, cylinder w) ∩ (cylinder z)ᶜ
  have hV : IsClopen V :=
    (isClopen_biInter_finset fun w _ => isClopen_cylinder w).inter (isClopen_cylinder z).compl
  have memV (N : MarkedGroups k) : N ∈ V ↔ f.ker ≤ N.1 ∧ z ∉ N.1 := by
    let : N.1.Normal := N.2
    change ((N ∈ ⋂ w ∈ F, cylinder w) ∧ z ∉ N.1) ↔ _
    simp only [mem_iInter, cylinder, mem_ofPred_eq]
    rw [← hF']
    exact and_congr ⟨Subgroup.normalClosure_le_normal,
      fun h _ hw => h (Subgroup.subset_normalClosure hw)⟩ Iff.rfl
  have second (N : V) : N.1.1 ≤ ρ.ker := by
    let J := N.1.1.map f
    let : J.Normal := N.1.2.map f hf
    have hN := (memV N.1).mp N.2
    have hs : (1, ρ r) ∉ J := by
      rw [← hz]
      exact fun h => hN.2 (show z ∈ N.1.1 from
        (Subgroup.comap_map_eq_self hN.1) ▸ (show z ∈ J.comap f from h))
    exact fun w hw => prod_normal_has_trivial_second hZ hs
      (show f w ∈ J from ⟨w, hw, rfl⟩)
  let img (M : cylinder r) : MarkedGroups k :=
    letI := M.1.2
    ⟨M.1.1 ⊓ ρ.ker, inferInstance⟩
  have himg (M : cylinder r) : img M ∈ V := by
    let : M.1.1.Normal := M.1.2
    have hqM : q.ker ≤ M.1.1 :=
      (QuotientGroup.ker_mk' _).trans_le (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr (show r ∈ M.1.1 from M.2)))
    exact (memV _).mpr ⟨hker.trans_le (inf_le_inf_right _ hqM), fun h => hr (hρz ▸ h.2)⟩
  let g (M : cylinder r) : V := ⟨img M, himg M⟩
  have hLift (x : FreeGroup (Fin k)) : ∃ y, q y = q x ∧ ρ y = 1 := by
    obtain ⟨y, hy⟩ := hf (q x, 1)
    exact ⟨y, congrArg Prod.fst hy, congrArg Prod.snd hy⟩
  have g_inj : Function.Injective g := by
    intro M M' h
    have hh : (img M).1 = (img M').1 :=
      congrArg (fun x : V => x.1.1) h
    apply Subtype.ext
    apply Subtype.ext
    ext x
    obtain ⟨y, hy, hyρ⟩ := hLift x
    have hxy : x * y⁻¹ ∈ q.ker := by
      change q (x * y⁻¹) = 1
      simp [hy]
    have hqM (P : cylinder r) : q.ker ≤ P.1.1 := by
      let : P.1.1.Normal := P.1.2
      exact (QuotientGroup.ker_mk' _).trans_le
        (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr (show r ∈ P.1.1 from P.2)))
    have equiv (P : cylinder r) : x ∈ P.1.1 ↔ y ∈ (img P).1 := by
      change x ∈ P.1.1 ↔ y ∈ P.1.1 ∧ ρ y = 1
      simp only [hyρ, eq_self, and_true]
      exact ⟨fun h => by simpa using P.1.1.mul_mem (P.1.1.inv_mem (hqM P hxy)) h,
        fun h => by simpa [mul_assoc] using P.1.1.mul_mem (hqM P hxy) h⟩
    exact (equiv M).trans (hh ▸ (equiv M').symm)
  have g_surj : Function.Surjective g := by
    intro N
    let P := N.1.1.map q
    let : P.Normal := N.1.2.map q hq
    let M : cylinder r := ⟨⟨P.comap q, inferInstance⟩, show q r ∈ P from hqr ▸ P.one_mem⟩
    refine ⟨M, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    ext x
    change ((q x ∈ P) ∧ ρ x = 1) ↔ x ∈ N.1.1
    constructor
    · rintro ⟨⟨y, hyN, hyq⟩, hxρ⟩
      have hxy : x * y⁻¹ ∈ f.ker := by
        rw [hker]
        exact ⟨by change q (x * y⁻¹) = 1; simp [hyq],
          by change ρ (x * y⁻¹) = 1; simp [hxρ, show ρ y = 1 from second N hyN]⟩
      simpa [mul_assoc] using N.1.1.mul_mem ((memV N.1).mp N.2 |>.1 hxy) hyN
    · intro hx
      exact ⟨⟨x, hx, rfl⟩, second N hx⟩
  have g_cont : Continuous g := by
    apply Continuous.subtype_mk
    let : TopologicalSpace Prop := ⊥
    apply continuous_iInf_rng.mpr
    intro w
    apply continuous_induced_rng.mpr
    change @Continuous (cylinder r) Prop _ ⊥ (fun M => w ∈ M.1.1 ∧ ρ w = 1)
    by_cases hw : ρ w = 1
    · simp only [hw, and_true]
      exact (continuous_word w).comp continuous_subtype_val
    · simpa [hw] using (@continuous_const (cylinder r) Prop _ ⊥ False)
  let : T2Space (MarkedGroups k) := markedGroups_t2 k
  let : CompactSpace (MarkedGroups k) := markedGroups_compact k
  let : CompactSpace (cylinder r) :=
    isCompact_iff_compactSpace.mp (isClopen_cylinder r).isClosed.isCompact
  refine ⟨V, hV, ?_, ?_, ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective g ⟨g_inj, g_surj⟩) g_cont⟩⟩
  · intro N hN
    simp only [mem_iInter]
    exact fun w hw hwN => hW w hw (second ⟨N, hN⟩ hwN)
  · intro hp
    have hpos : 0 < orderOf (ρ r) := orderOf_pos _
    have hpow : z ^ orderOf (ρ r) ∈ f.ker := by
      rw [hker]
      exact ⟨by change q (z ^ _) = 1; simp [hqz],
        by change ρ (z ^ _) = 1; simp [hρz, pow_orderOf_eq_one]⟩
    have hpow' : z ^ orderOf (ρ r) = 1 := Subgroup.mem_bot.mp ((memV _).mp hp |>.1 hpow)
    have hz1 : z = 1 := (pow_eq_one_iff_left hpos.ne').mp hpow'
    exact hr (hρz ▸ by simp [hz1])

/-- Use lifts of the finite factor and corrected free generators to present the
diagonal quotient. The relations give the multiplication table of the finite factor,
its commutation with the corrected generators, and the corrected word r. -/
private theorem finite_normal_generators_for_diagonal {k : ℕ}
    (r : FreeGroup (Fin k)) {Q : Type} [Group Q] [Finite Q]
    (ρ : FreeGroup (Fin k) →* Q)
    (hf : Function.Surjective ((QuotientGroup.mk' (Subgroup.normalClosure {r})).prod ρ)) :
    ∃ F : Finset (FreeGroup (Fin k)),
      Subgroup.normalClosure (↑F : Set (FreeGroup (Fin k))) =
        (QuotientGroup.mk' (Subgroup.normalClosure {r})).ker ⊓ ρ.ker := by
  classical
  let X := FreeGroup (Fin k)
  let K₀ : Subgroup X := Subgroup.normalClosure {r}
  let q := QuotientGroup.mk' K₀
  let f := q.prod ρ
  have hk : f.ker = q.ker ⊓ ρ.ker := by ext w; exact Prod.ext_iff
  have hqr : q r = 1 := (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (by simp))
  have hL : ∀ s : Q, ∃ x : X, f x = (1, s) := fun s => hf (1, s)
  choose l hl using hL
  have hql (s : Q) : q (l s) = 1 := congrArg Prod.fst (hl s)
  have hρl (s : Q) : ρ (l s) = s := congrArg Prod.snd (hl s)
  let a (i : Fin k) : X := FreeGroup.of i * (l (ρ (FreeGroup.of i)))⁻¹
  let c := FreeGroup.lift a
  have hρa (i : Fin k) : ρ (a i) = 1 := by simp [a, hρl]
  have hρc : ρ.comp c = 1 := by ext i; simp [c, hρa]
  have hqc : q.comp c = q := by ext i; simp [c, a, hql]
  let table (p : Q × Q) := l p.1 * l p.2 * (l (p.1 * p.2))⁻¹
  let commute (p : Fin k × Q) := a p.1 * l p.2 * (l p.2 * a p.1)⁻¹
  let rels : Set X := {c r} ∪ Set.range table ∪ Set.range commute
  have hfin : rels.Finite := ((finite_singleton _).union (finite_range table)).union
    (finite_range commute)
  let K := Subgroup.normalClosure rels
  let π := QuotientGroup.mk' K
  have hsub : K ≤ f.ker := by
    apply Subgroup.normalClosure_le_normal
    rw [hk]
    rintro x ((h | ⟨p, rfl⟩) | ⟨p, rfl⟩)
    · obtain rfl := mem_singleton_iff.mp h
      exact ⟨(DFunLike.congr_fun hqc r).trans hqr, DFunLike.congr_fun hρc r⟩
    · exact ⟨by
        change q (l p.1 * l p.2 * (l (p.1 * p.2))⁻¹) = 1
        rw [q.map_mul, q.map_mul, q.map_inv, hql, hql, hql, inv_one, mul_one, mul_one],
        by change ρ (table p) = 1; simp [table, hρl]⟩
    · exact ⟨by change q (commute p) = 1; simp [commute, hql],
        by change ρ (commute p) = 1; simp [commute, hρl, hρa]⟩
  have rel_eq (x : X) (hx : x ∈ rels) : π x = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hx)
  have hmul (s t : Q) : π (l s) * π (l t) = π (l (s*t)) := by
    apply mul_inv_eq_one.mp
    simpa only [table, π.map_mul, π.map_inv] using
      rel_eq (table (s,t)) (Or.inl (Or.inr ⟨(s,t), rfl⟩))
  let σ : Q →* X ⧸ K :=
    { toFun := fun s => π (l s)
      map_one' := by
        have h := hmul 1 1
        rw [mul_one] at h
        exact mul_left_cancel (h.trans (mul_one _).symm)
      map_mul' := fun s t => (hmul s t).symm }
  let η := π.comp c
  have hcomm (s : Q) (x : X) : Commute (η x) (σ s) := by
    have hc : Subgroup.closure (Set.range (@FreeGroup.of (Fin k))) ≤
        (Subgroup.centralizer {σ s}).comap η := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i,rfl⟩
      change η (FreeGroup.of i) ∈ Subgroup.centralizer {σ s}
      rw [Subgroup.mem_centralizer_iff]
      intro z hz
      obtain rfl := mem_singleton_iff.mp hz
      change π (l s) * π (c (FreeGroup.of i)) = π (c (FreeGroup.of i)) * π (l s)
      rw [show c (FreeGroup.of i) = a i by simp [c]]
      symm
      apply mul_inv_eq_one.mp
      simpa only [commute, π.map_mul, π.map_inv] using
        rel_eq (commute (i,s)) (Or.inr ⟨(i,s), rfl⟩)
    rw [FreeGroup.closure_range_of] at hc
    exact ((Subgroup.mem_centralizer_iff.mp (hc (Subgroup.mem_top x))) _
      (mem_singleton _)).symm
  let ψ : X →* X ⧸ K :=
    { toFun := fun x => η x * σ (ρ x)
      map_one' := by simp
      map_mul' := by
        intro x y
        simp only [map_mul]
        calc
          η x * η y * (σ (ρ x) * σ (ρ y)) =
              η x * (η y * σ (ρ x)) * σ (ρ y) := by simp only [mul_assoc]
          _ = η x * σ (ρ x) * (η y * σ (ρ y)) := by
            rw [(hcomm (ρ x) y).eq]; simp only [mul_assoc] }
  have hψ : ψ = π := by
    ext i
    change π (c (FreeGroup.of i)) * π (l (ρ (FreeGroup.of i))) = π (FreeGroup.of i)
    simp [c, a, mul_assoc]
  have hηr : η r = 1 := rel_eq (c r) (Or.inl (Or.inl rfl))
  have hle : f.ker ≤ K := by
    intro x hx
    have hxq : x ∈ K₀ := by
      have : x ∈ q.ker := (hk ▸ hx).1
      exact (QuotientGroup.eq_one_iff _).mp (show q x = 1 from this)
    have hη : K₀ ≤ η.ker :=
      Subgroup.normalClosure_le_normal (by simpa [Set.singleton_subset_iff] using hηr)
    have hxη : η x = 1 := hη hxq
    have hxρ : ρ x = 1 := (hk ▸ hx).2
    apply (QuotientGroup.eq_one_iff _).mp
    calc
      π x = ψ x := DFunLike.congr_fun hψ.symm x
      _ = 1 := by change η x * σ (ρ x) = 1; simp [hxη, hxρ]
  refine ⟨hfin.toFinset, ?_⟩
  change Subgroup.normalClosure (↑hfin.toFinset : Set X) = q.ker ⊓ ρ.ker
  rw [hfin.coe_toFinset, ← hk]
  exact le_antisymm hsub hle

private def HasSeparatingQuotient (k : ℕ) : Prop :=
  ∀ W : Finset (FreeGroup (Fin k)), (∀ w ∈ W, w ≠ 1) →
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (_ : IsSimpleGroup Q),
      Subgroup.center Q = ⊥ ∧
      ∃ ρ : FreeGroup (Fin k) →* Q, Function.Surjective ρ ∧ ∀ w ∈ W, ρ w ≠ 1

private theorem h2_of_separating_quotients
    (hquot : ∀ k : ℕ, 2 ≤ k → HasSeparatingQuotient k) : OMA.R_mo_141190_R1.H2 := by
  classical
  intro k hk A B hA hB hpA hpB
  apply marked_partition_of_local_copies A B hB hpB
  apply local_copy_of_cylinder_copies _ A hA hpA
  intro r hr D hD hpD
  obtain ⟨W, hW, hWD⟩ := neighborhood_contains_word_cylinder hD.isOpen hpD
  obtain ⟨Q, GQ, FQ, SQ, hZ, ρ, hρ, hρW⟩ := hquot k hk (insert r W) (by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | h
    · exact hr
    · exact hW w h)
  have hρr : ρ r ≠ 1 := hρW r (Finset.mem_insert_self r W)
  let q := QuotientGroup.mk' (Subgroup.normalClosure ({r} : Set (FreeGroup (Fin k))))
  have hqr : q r = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (by simp))
  have hf := prod_surjective_of_simple q ρ (QuotientGroup.mk'_surjective _) hρ hqr hρr
  obtain ⟨F, hF⟩ := finite_normal_generators_for_diagonal r ρ hf
  obtain ⟨V, hV, hVW, hpV, he⟩ :=
    cylinder_copy_of_quotient hZ ρ hρ hρr W
      (fun w h => hρW w (Finset.mem_insert_of_mem h)) F hF
  exact ⟨V, hV, hVW.trans hWD, hpV, he⟩

end MarkedGroupReplication

theorem OMA.solution : OMA.R_mo_141190_R1.H2 := by
  apply MarkedGroupReplication.h2_of_separating_quotients
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 :=
    ⟨k - 2, (Nat.sub_add_cancel hk).symm⟩
  exact MarkedGroupSimpleQuotients.separate_in_PSL m
    (MarkedGroupSimpleQuotients.rational_marking_injective m)

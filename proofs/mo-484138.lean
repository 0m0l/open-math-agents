import OMAStatements.S_mo_484138

namespace OMA.S_mo_484138.Proof

open OMA.S_mo_484138

private lemma truncLe0_isDGAlgebra
    (A : Type) [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A)
    (hdg : IsDGAlgebra A gr d) :
    IsDGAlgebra A (truncLe0 A gr d) d := by
  rcases hdg with ⟨h1, hmul, hdd, hdgr, hleib⟩
  refine ⟨?_, ?_, hdd, ?_, fun m a b ha => hleib m a b (by
    dsimp only [truncLe0] at ha
    split_ifs at ha with hm hm0
    · exact ha
    · subst hm0; exact ha.1
    · rw [AddSubgroup.mem_bot.mp ha]; exact zero_mem _)⟩
  · dsimp only [truncLe0]
    rw [if_neg (by omega), if_pos rfl]
    refine ⟨h1, ?_⟩
    have hle := hleib 0 1 1 h1
    rw [if_pos (by decide)] at hle
    simp only [one_mul, mul_one] at hle
    -- d(1) = d(1) + d(1) ⇒ d(1) = 0
    exact left_eq_add.mp hle
  · intro m n a b ha hb
    by_cases hm : m < 0 <;> by_cases hn : n < 0
    · have hmn : m + n < 0 := by omega
      dsimp only [truncLe0] at ha hb ⊢
      rw [if_pos hm] at ha
      rw [if_pos hn] at hb
      rw [if_pos hmn]
      exact hmul m n a b ha hb
    · by_cases hn0 : n = 0
      · subst hn0
        have hmn : m + 0 < 0 := by omega
        dsimp only [truncLe0] at ha hb ⊢
        rw [if_pos hm] at ha
        rw [if_neg hn, if_pos rfl] at hb
        rw [if_pos hmn]
        exact hmul m 0 a b ha hb.1
      · dsimp only [truncLe0] at hb
        rw [if_neg hn, if_neg hn0] at hb
        have hb0 : b = 0 := AddSubgroup.mem_bot.mp hb
        rw [hb0, mul_zero]
        exact zero_mem _
    · by_cases hm0 : m = 0
      · subst hm0
        have hmn : 0 + n < 0 := by omega
        dsimp only [truncLe0] at ha hb ⊢
        rw [if_neg hm, if_pos rfl] at ha
        rw [if_pos hn] at hb
        rw [if_pos hmn]
        exact hmul 0 n a b ha.1 hb
      · dsimp only [truncLe0] at ha
        rw [if_neg hm, if_neg hm0] at ha
        have ha0 : a = 0 := AddSubgroup.mem_bot.mp ha
        rw [ha0, zero_mul]
        exact zero_mem _
    · by_cases hm0 : m = 0 <;> by_cases hn0 : n = 0
      · subst hm0; subst hn0
        dsimp only [truncLe0] at ha hb ⊢
        rw [if_neg hm, if_pos rfl] at ha
        rw [if_neg hn, if_pos rfl] at hb
        have h00 : (0 : ℤ) + 0 = 0 := rfl
        rw [h00, if_neg (by omega), if_pos rfl]
        refine ⟨hmul 0 0 a b ha.1 hb.1, ?_⟩
        have hle := hleib 0 a b ha.1
        rw [ha.2, hb.2, zero_mul, mul_zero] at hle
        rw [if_pos (by decide)] at hle
        simp only [add_zero] at hle
        exact hle
      · dsimp only [truncLe0] at hb
        rw [if_neg hn, if_neg hn0] at hb
        have hb0 : b = 0 := AddSubgroup.mem_bot.mp hb
        rw [hb0, mul_zero]
        exact zero_mem _
      · dsimp only [truncLe0] at ha
        rw [if_neg hm, if_neg hm0] at ha
        have ha0 : a = 0 := AddSubgroup.mem_bot.mp ha
        rw [ha0, zero_mul]
        exact zero_mem _
      · dsimp only [truncLe0] at ha
        rw [if_neg hm, if_neg hm0] at ha
        have ha0 : a = 0 := AddSubgroup.mem_bot.mp ha
        rw [ha0, zero_mul]
        exact zero_mem _
  · intro n x hx
    by_cases hn : n < 0
    · dsimp only [truncLe0] at hx
      rw [if_pos hn] at hx
      by_cases hn1 : n + 1 < 0
      · dsimp only [truncLe0]
        rw [if_pos hn1]
        exact hdgr n x hx
      · have hn1_eq : n + 1 = 0 := by omega
        rw [hn1_eq]
        dsimp only [truncLe0]
        rw [if_neg (by omega), if_pos rfl]
        refine ⟨?_, hdd x⟩
        rw [← hn1_eq]
        exact hdgr n x hx
    · by_cases hn0 : n = 0
      · subst hn0
        dsimp only [truncLe0] at hx
        rw [if_neg hn, if_pos rfl] at hx
        rw [hx.2]
        exact zero_mem _
      · dsimp only [truncLe0] at hx
        rw [if_neg hn, if_neg hn0] at hx
        have hx0 : x = 0 := AddSubgroup.mem_bot.mp hx
        rw [hx0, map_zero]
        exact zero_mem _

private lemma truncLe0_subset
    (A : Type) [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A) (n : ℤ) :
    truncLe0 A gr d n ≤ gr n := by
  intro x hx
  dsimp only [truncLe0] at hx
  split_ifs at hx
  · exact hx
  · subst_vars; exact hx.1
  · rw [AddSubgroup.mem_bot.mp hx]; exact zero_mem _

private lemma truncLe0_qis
    (A : Type) [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A)
    (hacyc : ∀ n : ℤ, n ≠ 0 → IsSubAcyclicAt A gr d n) :
    ∀ n : ℤ, IsCohomIsoAt A A (truncLe0 A gr d) d gr d (RingHom.id A) n := by
  intro n
  by_cases hn0 : n = 0
  · subst hn0
    constructor
    · intro x hx _ ⟨y', hy', hdy'⟩
      refine ⟨y', ?_, hdy'⟩
      dsimp only [truncLe0]
      rw [if_pos (by omega)]
      exact hy'
    · intro x' hx' hdx'
      refine ⟨x', ?_, hdx', 0, zero_mem _, ?_⟩
      · dsimp only [truncLe0]
        rw [if_neg (by omega), if_pos rfl]
        exact ⟨hx', hdx'⟩
      · simp
  · constructor
    · intro x hx hdx _
      by_cases hn : n < 0
      · have hx_gr : x ∈ gr n := truncLe0_subset A gr d n hx
        obtain ⟨y, hy, hdy⟩ := hacyc n hn0 x hx_gr hdx
        refine ⟨y, ?_, hdy⟩
        dsimp only [truncLe0]
        rw [if_pos (by omega)]
        exact hy
      · dsimp only [truncLe0] at hx
        rw [if_neg (by omega), if_neg hn0] at hx
        have hx0 : x = 0 := AddSubgroup.mem_bot.mp hx
        refine ⟨0, zero_mem _, by rw [map_zero, hx0]⟩
    · intro x' hx' hdx'
      obtain ⟨y', hy', hdy'⟩ := hacyc n hn0 x' hx' hdx'
      refine ⟨0, zero_mem _, map_zero _, y', hy', ?_⟩
      simpa using hdy'.symm

private lemma truncLe0_acyclic
    (A : Type) [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A)
    (hacyc : ∀ n : ℤ, n ≠ 0 → IsSubAcyclicAt A gr d n) :
    ∀ n : ℤ, n ≠ 0 → IsSubAcyclicAt A (truncLe0 A gr d) d n := by
  intro n hn0 x hx hdx
  by_cases hn : n < 0
  · have hx_gr : x ∈ gr n := truncLe0_subset A gr d n hx
    obtain ⟨y, hy, hdy⟩ := hacyc n hn0 x hx_gr hdx
    refine ⟨y, ?_, hdy⟩
    dsimp only [truncLe0]
    rw [if_pos (by omega)]
    exact hy
  · dsimp only [truncLe0] at hx
    rw [if_neg hn, if_neg hn0] at hx
    have hx0 : x = 0 := AddSubgroup.mem_bot.mp hx
    refine ⟨0, zero_mem _, by rw [map_zero, hx0]⟩

private lemma concDeg0_acyclic (H0 : Type) [Ring H0] :
    ∀ n : ℤ, n ≠ 0 → IsSubAcyclicAt H0 (concDeg0 H0) 0 n := by
  intro n hn0 x hx _
  dsimp only [concDeg0] at hx
  rw [if_neg hn0] at hx
  have hx0 : x = 0 := AddSubgroup.mem_bot.mp hx
  refine ⟨0, zero_mem _, by simp [hx0]⟩

private lemma exists_H0_quotient
    (A : Type) [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A)
    (hdg : IsDGAlgebra A gr d)
    (hacyc : ∀ n : ℤ, n ≠ 0 → IsSubAcyclicAt A gr d n) :
    ∃ (Z0 : Subring A) (H0 : Type) (_ : Ring H0) (π : Z0 →+* H0),
      (∀ x : A, x ∈ Z0 ↔ x ∈ truncLe0 A gr d 0) ∧
      (∀ x : Z0, ∀ y : A, y ∈ gr (-1) →
        ∃ dy : Z0, (dy : A) = d y ∧ π (x + dy) = π x) ∧
      (∀ x : Z0, π x = 0 → ∃ y : A, y ∈ gr (-1) ∧ d y = (x : A)) ∧
      (∀ h : H0, ∃ x : Z0, π x = h) ∧
      (∀ n : ℤ, n ≠ 0 → IsSubAcyclicAt A (truncLe0 A gr d) d n ∧
        IsSubAcyclicAt H0 (concDeg0 H0) 0 n) := by
  have htrunc := truncLe0_isDGAlgebra A gr d hdg
  rcases hdg with ⟨h1, hmul, hdd, hdgr, hleib⟩
  let Z0 : Subring A :=
    { carrier := { x | x ∈ truncLe0 A gr d 0 }
      zero_mem' := zero_mem (truncLe0 A gr d 0)
      one_mem' := htrunc.1
      add_mem' := fun {x y} hx hy => add_mem (show x ∈ truncLe0 A gr d 0 from hx) (show y ∈ truncLe0 A gr d 0 from hy)
      neg_mem' := fun {x} hx => neg_mem (show x ∈ truncLe0 A gr d 0 from hx)
      mul_mem' := fun {a b} ha hb => by
        have h := htrunc.2.1 0 0 a b ha hb
        simpa using h }
  have hZ0_iff : ∀ x : A, x ∈ Z0 ↔ x ∈ truncLe0 A gr d 0 := fun _ => Iff.rfl
  have hd_in_Z0 : ∀ y : A, y ∈ gr (-1) → d y ∈ Z0 := by
    intro y hy
    rw [hZ0_iff]
    have hdy := hdgr (-1) y hy
    have heq : (-1 : ℤ) + 1 = 0 := by omega
    rw [heq] at hdy
    dsimp only [truncLe0]
    rw [if_neg (by omega), if_pos rfl]
    exact ⟨hdy, hdd y⟩
  have hB0_add : ∀ a b : A,
      (∃ u ∈ gr (-1), d u = a) → (∃ v ∈ gr (-1), d v = b) →
      ∃ w ∈ gr (-1), d w = a + b := by
    rintro a b ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u + v, add_mem hu hv, map_add d u v⟩
  have hB0_neg : ∀ a : A, (∃ u ∈ gr (-1), d u = a) → ∃ w ∈ gr (-1), d w = -a := by
    rintro a ⟨u, hu, rfl⟩
    exact ⟨-u, neg_mem hu, map_neg d u⟩
  have hB0_lmul : ∀ (z : Z0) (a : A),
      (∃ u ∈ gr (-1), d u = a) → ∃ w ∈ gr (-1), d w = (z : A) * a := by
    rintro z a ⟨u, hu, rfl⟩
    have hz : (z : A) ∈ truncLe0 A gr d 0 := z.2
    dsimp only [truncLe0] at hz
    rw [if_neg (by omega), if_pos rfl] at hz
    have hzu : (z : A) * u ∈ gr (-1) := by
      have h := hmul 0 (-1) (z : A) u hz.1 hu
      simpa using h
    have hle := hleib 0 (z : A) u hz.1
    rw [hz.2, zero_mul, zero_add] at hle
    rw [if_pos (by decide)] at hle
    exact ⟨(z : A) * u, hzu, hle⟩
  have hB0_rmul : ∀ (a : A) (z : Z0),
      (∃ u ∈ gr (-1), d u = a) → ∃ w ∈ gr (-1), d w = a * (z : A) := by
    rintro a z ⟨u, hu, rfl⟩
    have hz : (z : A) ∈ truncLe0 A gr d 0 := z.2
    dsimp only [truncLe0] at hz
    rw [if_neg (by omega), if_pos rfl] at hz
    have huz : u * (z : A) ∈ gr (-1) := by
      have h := hmul (-1) 0 u (z : A) hu hz.1
      simpa using h
    have hle := hleib (-1) u (z : A) hu
    rw [hz.2, mul_zero] at hle
    rw [if_neg (by omega), neg_zero, add_zero] at hle
    exact ⟨u * (z : A), huz, hle⟩
  let S : Setoid Z0 :=
    { r := fun x y => ∃ u : A, u ∈ gr (-1) ∧ d u = (x : A) - (y : A)
      iseqv :=
        { refl := fun x => ⟨0, zero_mem _, by rw [map_zero, sub_self]⟩
          symm := fun {x y} h => by
            obtain ⟨u, hu, hdu⟩ := hB0_neg _ h
            exact ⟨u, hu, by rw [hdu, neg_sub]⟩
          trans := fun {x y z} hxy hyz => by
            obtain ⟨u, hu, hdu⟩ := hB0_add _ _ hxy hyz
            refine ⟨u, hu, ?_⟩
            rw [hdu, sub_add_sub_cancel] } }
  let H0 : Type := Quotient S
  let hZero : Zero H0 := ⟨Quotient.mk S 0⟩
  let hOne : One H0 := ⟨Quotient.mk S 1⟩
  let hAdd : Add H0 := ⟨Quotient.lift₂ (fun x y => Quotient.mk S (x + y)) fun x₁ x₂ y₁ y₂ hx hy => by
    apply Quotient.sound
    obtain ⟨u, hu, hdu⟩ := hB0_add _ _ hx hy
    refine ⟨u, hu, ?_⟩
    push_cast at hdu ⊢
    rw [hdu, add_sub_add_comm]⟩
  let hNeg : Neg H0 := ⟨Quotient.lift (fun x => Quotient.mk S (-x)) fun x y h => by
    apply Quotient.sound
    obtain ⟨u, hu, hdu⟩ := hB0_neg _ h
    refine ⟨u, hu, ?_⟩
    push_cast at hdu ⊢
    rw [neg_sub_neg, ← neg_sub, hdu]⟩
  let hSub : Sub H0 := ⟨Quotient.lift₂ (fun x y => Quotient.mk S (x - y)) fun x₁ x₂ y₁ y₂ hx hy => by
    apply Quotient.sound
    obtain ⟨u, hu, hdu⟩ := hB0_add _ _ hx (hB0_neg _ hy)
    refine ⟨u, hu, ?_⟩
    push_cast at hdu ⊢
    rw [← sub_eq_add_neg] at hdu
    rw [hdu, sub_sub_sub_comm]⟩
  let hMul : Mul H0 := ⟨Quotient.lift₂ (fun x y => Quotient.mk S (x * y)) fun x₁ x₂ y₁ y₂ hx hy => by
    apply Quotient.sound
    have h1 := hB0_rmul _ x₂ hx
    have h2 := hB0_lmul y₁ _ hy
    obtain ⟨u, hu, hdu⟩ := hB0_add _ _ h1 h2
    refine ⟨u, hu, ?_⟩
    push_cast at hdu ⊢
    rw [hdu, sub_mul, mul_sub, sub_add_sub_cancel]⟩
  let hRing : Ring H0 :=
    { zero := hZero.zero
      one := hOne.one
      add := hAdd.add
      neg := hNeg.neg
      sub := hSub.sub
      mul := hMul.mul
      add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z =>
        congrArg (Quotient.mk S) (add_assoc x y z)
      zero_add := fun a => Quotient.inductionOn a fun x =>
        congrArg (Quotient.mk S) (zero_add x)
      add_zero := fun a => Quotient.inductionOn a fun x =>
        congrArg (Quotient.mk S) (add_zero x)
      nsmul := @nsmulRec _ hZero hAdd
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl
      zsmul := @zsmulRec _ hZero hAdd hNeg (@nsmulRec _ hZero hAdd)
      zsmul_zero' := fun _ => rfl
      zsmul_succ' := fun _ _ => rfl
      zsmul_neg' := fun _ _ => rfl
      neg_add_cancel := fun a => Quotient.inductionOn a fun x =>
        congrArg (Quotient.mk S) (neg_add_cancel x)
      add_comm := fun a b => Quotient.inductionOn₂ a b fun x y =>
        congrArg (Quotient.mk S) (add_comm x y)
      mul_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z =>
        congrArg (Quotient.mk S) (mul_assoc x y z)
      one_mul := fun a => Quotient.inductionOn a fun x =>
        congrArg (Quotient.mk S) (one_mul x)
      mul_one := fun a => Quotient.inductionOn a fun x =>
        congrArg (Quotient.mk S) (mul_one x)
      npow := @npowRec _ hOne hMul
      npow_zero := fun _ => rfl
      npow_succ := fun _ _ => rfl
      natCast := fun n => Quotient.mk S (n : Z0)
      natCast_zero := congrArg (Quotient.mk S) Nat.cast_zero
      natCast_succ := fun n => congrArg (Quotient.mk S) (Nat.cast_succ n)
      intCast := fun n => Quotient.mk S (n : Z0)
      intCast_ofNat := fun n => congrArg (Quotient.mk S) (Int.cast_natCast n)
      intCast_negSucc := fun n => congrArg (Quotient.mk S) (Int.cast_negSucc n)
      left_distrib := fun a b c => Quotient.inductionOn₃ a b c fun x y z =>
        congrArg (Quotient.mk S) (left_distrib x y z)
      right_distrib := fun a b c => Quotient.inductionOn₃ a b c fun x y z =>
        congrArg (Quotient.mk S) (right_distrib x y z)
      zero_mul := fun a => Quotient.inductionOn a fun x =>
        congrArg (Quotient.mk S) (zero_mul x)
      mul_zero := fun a => Quotient.inductionOn a fun x =>
        congrArg (Quotient.mk S) (mul_zero x)
      sub_eq_add_neg := fun a b => Quotient.inductionOn₂ a b fun x y =>
        congrArg (Quotient.mk S) (sub_eq_add_neg x y) }
  let π : @RingHom Z0 H0 _ hRing.toNonAssocSemiring :=
    { toFun := Quotient.mk S
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨Z0, H0, hRing, π, hZ0_iff, ?_, ?_, ?_, ?_⟩
  · intro x y hy
    refine ⟨⟨d y, hd_in_Z0 y hy⟩, rfl, ?_⟩
    apply Quotient.sound
    refine ⟨y, hy, ?_⟩
    push_cast
    rw [add_sub_cancel_left]
  · intro x hx
    have hrel : S.r x 0 := Quotient.exact hx
    obtain ⟨y, hy, hdy⟩ := hrel
    refine ⟨y, hy, ?_⟩
    simpa using hdy
  · intro h
    exact Quotient.inductionOn h fun x => ⟨x, rfl⟩
  · intro n hn0
    exact ⟨truncLe0_acyclic A gr d hacyc n hn0, concDeg0_acyclic H0 n hn0⟩

private abbrev DualT : Type := { _x : ℤ × ℤ // True }

private abbrev dualZero : Zero DualT := ⟨⟨(0, 0), trivial⟩⟩

private abbrev dualAdd : Add DualT :=
  ⟨fun x y => ⟨(x.1.1 + y.1.1, x.1.2 + y.1.2), trivial⟩⟩

private abbrev dualNeg : Neg DualT :=
  ⟨fun x => ⟨(-x.1.1, -x.1.2), trivial⟩⟩

private abbrev dualOne : One DualT := ⟨⟨(1, 0), trivial⟩⟩

private abbrev dualMul : Mul DualT :=
  ⟨fun x y => ⟨(x.1.1 * y.1.1, x.1.1 * y.1.2 + x.1.2 * y.1.1), trivial⟩⟩

private abbrev R_dual : Ring DualT :=
  { add := dualAdd.add
    add_assoc := fun x y z => Subtype.ext (Prod.ext (add_assoc _ _ _) (add_assoc _ _ _))
    zero := dualZero.zero
    zero_add := fun x => Subtype.ext (Prod.ext (zero_add _) (zero_add _))
    add_zero := fun x => Subtype.ext (Prod.ext (add_zero _) (add_zero _))
    nsmul := @nsmulRec _ dualZero dualAdd
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    neg := dualNeg.neg
    sub := fun x y => ⟨(x.1.1 - y.1.1, x.1.2 - y.1.2), trivial⟩
    sub_eq_add_neg := fun _ _ => Subtype.ext (Prod.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _))
    zsmul := @zsmulRec _ dualZero dualAdd dualNeg (@nsmulRec _ dualZero dualAdd)
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl
    neg_add_cancel := fun x => Subtype.ext (Prod.ext (neg_add_cancel _) (neg_add_cancel _))
    add_comm := fun x y => Subtype.ext (Prod.ext (add_comm _ _) (add_comm _ _))
    mul := dualMul.mul
    mul_assoc := fun x y z => Subtype.ext (Prod.ext (mul_assoc _ _ _) (by
      show (x.1.1 * y.1.1) * z.1.2 + (x.1.1 * y.1.2 + x.1.2 * y.1.1) * z.1.1 =
        x.1.1 * (y.1.1 * z.1.2 + y.1.2 * z.1.1) + x.1.2 * (y.1.1 * z.1.1)
      rw [mul_add, add_mul, mul_assoc, mul_assoc, mul_assoc, add_assoc]))
    one := dualOne.one
    one_mul := fun x => Subtype.ext (Prod.ext (one_mul _) (by
      show (1 : ℤ) * x.1.2 + 0 * x.1.1 = x.1.2
      rw [one_mul, zero_mul, add_zero]))
    mul_one := fun x => Subtype.ext (Prod.ext (mul_one _) (by
      show x.1.1 * 0 + x.1.2 * 1 = x.1.2
      rw [mul_zero, zero_add, mul_one]))
    npow := @npowRec _ dualOne dualMul
    npow_zero := fun _ => rfl
    npow_succ := fun _ _ => rfl
    natCast := fun n => ⟨(n, 0), trivial⟩
    natCast_zero := rfl
    natCast_succ := fun _ => Subtype.ext (Prod.ext rfl (add_zero 0).symm)
    intCast := fun n => ⟨(n, 0), trivial⟩
    intCast_ofNat := fun _ => rfl
    intCast_negSucc := fun _ => Subtype.ext (Prod.ext rfl neg_zero.symm)
    left_distrib := fun x y z => Subtype.ext (Prod.ext (left_distrib _ _ _) (by
      show x.1.1 * (y.1.2 + z.1.2) + x.1.2 * (y.1.1 + z.1.1) =
        (x.1.1 * y.1.2 + x.1.2 * y.1.1) + (x.1.1 * z.1.2 + x.1.2 * z.1.1)
      rw [mul_add, mul_add, add_add_add_comm]))
    right_distrib := fun x y z => Subtype.ext (Prod.ext (right_distrib _ _ _) (by
      show (x.1.1 + y.1.1) * z.1.2 + (x.1.2 + y.1.2) * z.1.1 =
        (x.1.1 * z.1.2 + x.1.2 * z.1.1) + (y.1.1 * z.1.2 + y.1.2 * z.1.1)
      rw [add_mul, add_mul, add_add_add_comm]))
    zero_mul := fun x => Subtype.ext (Prod.ext (zero_mul _) (by
      show (0 : ℤ) * x.1.2 + 0 * x.1.1 = 0
      rw [zero_mul, zero_mul, add_zero]))
    mul_zero := fun x => Subtype.ext (Prod.ext (mul_zero _) (by
      show x.1.1 * 0 + x.1.2 * 0 = 0
      rw [mul_zero, mul_zero, add_zero])) }

private lemma part2_counterexample :
    ∃ (A : Type) (_ : Ring A) (gr : ℤ → AddSubgroup A) (d : A →+ A),
      IsDGAlgebra A gr d ∧
      ¬ IsSubAcyclicAt A gr d 1 ∧
      ∀ (H0 : Type) [Ring H0] (φ : A →+* H0),
        IsDGMorphism A H0 gr d (concDeg0 H0) 0 φ →
        ¬ IsCohomIsoAt A H0 gr d (concDeg0 H0) 0 φ 1 := by
  let gr : ℤ → @AddSubgroup DualT R_dual.toAddGroup := fun n =>
    if n = 0 then
      (@AddSubgroup.mk DualT R_dual.toAddGroup
        (@AddSubmonoid.mk DualT R_dual.toAddZeroClass
          (@AddSubsemigroup.mk DualT R_dual.toAdd
            { x | x.1.2 = 0 }
            (fun hx hy => by show _ + _ = 0; rw [hx, hy, add_zero]))
          rfl)
        (fun hx => by show -_ = 0; rw [hx, neg_zero]))
    else if n = 1 then
      (@AddSubgroup.mk DualT R_dual.toAddGroup
        (@AddSubmonoid.mk DualT R_dual.toAddZeroClass
          (@AddSubsemigroup.mk DualT R_dual.toAdd
            { x | x.1.1 = 0 }
            (fun hx hy => by show _ + _ = 0; rw [hx, hy, add_zero]))
          rfl)
        (fun hx => by show -_ = 0; rw [hx, neg_zero]))
    else @Bot.bot _ (@AddSubgroup.instBot _ R_dual.toAddGroup)
  let d0 : @AddMonoidHom DualT DualT
      R_dual.toAddZeroClass.toAddZero R_dual.toAddZeroClass.toAddZero :=
    @AddMonoidHom.mk DualT DualT
      R_dual.toAddZeroClass.toAddZero R_dual.toAddZeroClass.toAddZero
      (@ZeroHom.mk DualT DualT R_dual.toZero R_dual.toZero (fun _ => ⟨(0, 0), trivial⟩) rfl)
      (fun _ _ => rfl)
  refine ⟨DualT, R_dual, gr, d0, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, fun _ => rfl, fun _ _ _ => by dsimp only [gr]; split_ifs <;> rfl, fun _ _ _ _ => ?_⟩
    · dsimp only [gr]
      rw [if_pos rfl]
      rfl
    · intro m n a b ha hb
      by_cases hm0 : m = 0 <;> by_cases hn0 : n = 0
      · subst hm0; subst hn0
        dsimp only [gr] at ha hb ⊢
        rw [if_pos rfl] at ha hb
        rw [if_pos (by omega)]
        show a.1.1 * b.1.2 + a.1.2 * b.1.1 = 0
        rw [ha, hb, mul_zero, zero_mul, add_zero]
      · by_cases hn1 : n = 1
        · subst hn1; subst hm0
          dsimp only [gr] at ha hb ⊢
          rw [if_pos rfl] at ha
          rw [if_neg (by omega), if_pos rfl] at hb
          rw [if_neg (by omega), if_pos (by omega)]
          show a.1.1 * b.1.1 = 0
          rw [hb, mul_zero]
        · dsimp only [gr] at hb
          rw [if_neg hn0, if_neg hn1] at hb
          have hb0 : b = R_dual.zero := (@AddSubgroup.mem_bot _ R_dual.toAddGroup _).mp hb
          have hab0 : R_dual.mul a b = R_dual.zero := by rw [hb0]; exact R_dual.mul_zero a
          change R_dual.mul a b ∈ gr (m + n)
          rw [hab0]; dsimp only [gr]; split_ifs <;> rfl
      · by_cases hm1 : m = 1
        · subst hm1; subst hn0
          dsimp only [gr] at ha hb ⊢
          rw [if_neg (by omega), if_pos rfl] at ha
          rw [if_pos rfl] at hb
          rw [if_neg (by omega), if_pos (by omega)]
          show a.1.1 * b.1.1 = 0
          rw [ha, zero_mul]
        · dsimp only [gr] at ha
          rw [if_neg hm0, if_neg hm1] at ha
          have ha0 : a = R_dual.zero := (@AddSubgroup.mem_bot _ R_dual.toAddGroup _).mp ha
          have hab0 : R_dual.mul a b = R_dual.zero := by rw [ha0]; exact R_dual.zero_mul b
          change R_dual.mul a b ∈ gr (m + n)
          rw [hab0]; dsimp only [gr]; split_ifs <;> rfl
      · by_cases hm1 : m = 1 <;> by_cases hn1 : n = 1
        · subst hm1; subst hn1
          dsimp only [gr] at ha hb
          rw [if_neg hm0, if_pos rfl] at ha
          rw [if_neg hn0, if_pos rfl] at hb
          have hab : R_dual.mul a b = R_dual.zero := Subtype.ext (Prod.ext (by show a.1.1 * b.1.1 = 0; rw [ha, zero_mul])
            (by show a.1.1 * b.1.2 + a.1.2 * b.1.1 = 0; rw [ha, hb, zero_mul, mul_zero, add_zero]))
          change R_dual.mul a b ∈ gr (1 + 1)
          rw [hab]
          exact by dsimp only [gr]; split_ifs <;> rfl
        · dsimp only [gr] at hb
          rw [if_neg hn0, if_neg hn1] at hb
          have hb0 : b = R_dual.zero := (@AddSubgroup.mem_bot _ R_dual.toAddGroup _).mp hb
          have hab0 : R_dual.mul a b = R_dual.zero := by rw [hb0]; exact R_dual.mul_zero a
          change R_dual.mul a b ∈ gr (m + n)
          rw [hab0]; dsimp only [gr]; split_ifs <;> rfl
        · dsimp only [gr] at ha
          rw [if_neg hm0, if_neg hm1] at ha
          have ha0 : a = R_dual.zero := (@AddSubgroup.mem_bot _ R_dual.toAddGroup _).mp ha
          have hab0 : R_dual.mul a b = R_dual.zero := by rw [ha0]; exact R_dual.zero_mul b
          change R_dual.mul a b ∈ gr (m + n)
          rw [hab0]; dsimp only [gr]; split_ifs <;> rfl
        · dsimp only [gr] at ha
          rw [if_neg hm0, if_neg hm1] at ha
          have ha0 : a = R_dual.zero := (@AddSubgroup.mem_bot _ R_dual.toAddGroup _).mp ha
          have hab0 : R_dual.mul a b = R_dual.zero := by rw [ha0]; exact R_dual.zero_mul b
          change R_dual.mul a b ∈ gr (m + n)
          rw [hab0]; dsimp only [gr]; split_ifs <;> rfl
    · split_ifs
      · exact Subtype.ext (Prod.ext
          (by show (0 : ℤ) = 0 * _ + _ * 0; rw [zero_mul, mul_zero, add_zero])
          (by show (0 : ℤ) = (0 * _ + 0 * _) + (_ * 0 + _ * 0); rw [zero_mul, zero_mul, mul_zero, mul_zero, add_zero, add_zero]))
      · exact Subtype.ext (Prod.ext
          (by show (0 : ℤ) = 0 * _ + -(_ * 0); rw [zero_mul, mul_zero, neg_zero, add_zero])
          (by show (0 : ℤ) = (0 * _ + 0 * _) + -(_ * 0 + _ * 0); rw [zero_mul, zero_mul, mul_zero, mul_zero, add_zero, neg_zero, add_zero]))
  · intro h
    obtain ⟨y, _, hy⟩ := h ⟨(0, 1), trivial⟩
      (by dsimp only [gr]; rw [if_neg (by omega), if_pos rfl]; exact (rfl : (0 : ℤ) = 0)) rfl
    have hneq : (⟨(0, 0), trivial⟩ : DualT) ≠ ⟨(0, 1), trivial⟩ := by
      intro heq
      exact absurd (congrArg (fun x : DualT => x.1.2) heq) (by decide)
    exact hneq hy
  · intro H0 _ φ hφM hqis
    have hφ01 : φ ⟨(0, 1), trivial⟩ ∈ concDeg0 H0 1 := hφM.1 1 ⟨(0, 1), trivial⟩
      (by dsimp only [gr]; rw [if_neg (by omega), if_pos rfl]; exact (rfl : (0 : ℤ) = 0))
    dsimp only [concDeg0] at hφ01
    rw [if_neg (by omega)] at hφ01
    have hφ0 : φ ⟨(0, 1), trivial⟩ = 0 := AddSubgroup.mem_bot.mp hφ01
    obtain ⟨y, _, hy⟩ := hqis.1 ⟨(0, 1), trivial⟩
      (by dsimp only [gr]; rw [if_neg (by omega), if_pos rfl]; exact (rfl : (0 : ℤ) = 0)) rfl ⟨0, zero_mem _, hφ0.symm⟩
    have hneq : (⟨(0, 0), trivial⟩ : DualT) ≠ ⟨(0, 1), trivial⟩ := by
      intro heq
      exact absurd (congrArg (fun x : DualT => x.1.2) heq) (by decide)
    exact hneq hy

private lemma part3_frobenius
    (R : Type) [CommRing R]
    (B C : ℤ → Type)
    [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]
    [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    (dB : ∀ n : ℤ, B n →ₗ[R] B (n + 1))
    (dC : ∀ n : ℤ, C n →ₗ[R] C (n + 1))
    (p : ∀ n : ℤ, B n →ₗ[R] C n)
    (σ : ∀ n : ℤ, C n →ₗ[R] B n)
    (hdB : ∀ n (x : B n), dB (n + 1) (dB n x) = 0)
    (hdC : ∀ n (x : C n), dC (n + 1) (dC n x) = 0)
    (hp : ∀ n (x : B n), p (n + 1) (dB n x) = dC n (p n x))
    (hσ : ∀ n (c : C n), p n (σ n c) = c)
    (hcon : IsContractible R C dC) :
    (∀ n (c : C (n + 1)), dC (n + 1) c = 0 → ∃ u : C n, dC n u = c) ∧
    ∃ σ' : ∀ n : ℤ, C (n + 1) →ₗ[R] B (n + 1),
      (∀ n (c : C (n + 1)), p (n + 1) (σ' n c) = c) ∧
      (∀ n (c : C (n + 1)), dB (n + 1) (σ' n c) = σ' (n + 1) (dC (n + 1) c)) := by
  rcases hcon with ⟨s, hs⟩
  refine ⟨?_, ?_⟩
  · intro n c hc
    refine ⟨s n c, ?_⟩
    have h1 := hs n c
    rw [hc, map_zero, add_zero] at h1
    exact h1
  · let σ' : ∀ n : ℤ, C (n + 1) →ₗ[R] B (n + 1) := fun n =>
      σ (n + 1) - (σ (n + 1)).comp ((dC n).comp (s n)) + (dB n).comp ((σ n).comp (s n))
    refine ⟨σ', ?_, ?_⟩
    · intro n c
      simp only [σ', LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        map_add, map_sub, hσ, hp]
      exact sub_add_cancel c (dC n (s n c))
    · intro n c
      simp only [σ', LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        map_add, map_sub, hdB, add_zero]
      have h1 : dB (n + 1) (σ (n + 1) c) - dB (n + 1) (σ (n + 1) (dC n (s n c))) =
          dB (n + 1) (σ (n + 1) (s (n + 1) (dC (n + 1) c))) := by
        rw [← map_sub, ← map_sub]
        congr 2
        exact (eq_sub_iff_add_eq'.mpr (hs n c)).symm
      have h2 : σ (n + 1 + 1) (dC (n + 1) c) -
          σ (n + 1 + 1) (dC (n + 1) (s (n + 1) (dC (n + 1) c))) = 0 := by
        have h3 := hs (n + 1) (dC (n + 1) c)
        rw [hdC (n + 1) c, map_zero, add_zero] at h3
        rw [h3, sub_self]
      rw [h1, h2, zero_add]

end OMA.S_mo_484138.Proof

theorem OMA.solution : type_of% @OMA.S_mo_484138.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ gr d hdg hacyc
    refine ⟨OMA.S_mo_484138.Proof.truncLe0_isDGAlgebra A gr d hdg,
      ⟨fun n x hx => OMA.S_mo_484138.Proof.truncLe0_subset A gr d n hx, fun _ => rfl⟩,
      OMA.S_mo_484138.Proof.truncLe0_qis A gr d hacyc,
      OMA.S_mo_484138.Proof.exists_H0_quotient A gr d hdg hacyc⟩
  · exact OMA.S_mo_484138.Proof.part2_counterexample
  · intro R _ B C _ _ _ _ dB dC p σ hdB hdC hp hσ hcon
    exact OMA.S_mo_484138.Proof.part3_frobenius R B C dB dC p σ hdB hdC hp hσ hcon

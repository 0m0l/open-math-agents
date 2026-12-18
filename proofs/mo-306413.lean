import OMAStatements.S_mo_306413


noncomputable section

namespace MO306413

/-- A discrete valuation on a field `K` with value group `ℤ` (additive, `val 0 = ⊤`). -/
structure DVal (K : Type*) [Field K] where
  val : K → WithTop ℤ
  val_zero : val 0 = ⊤
  val_eq_top : ∀ x, val x = ⊤ ↔ x = 0
  val_mul : ∀ x y, val (x * y) = val x + val y
  val_add_ge : ∀ x y, min (val x) (val y) ≤ val (x + y)
  exists_one : ∃ π : K, val π = (1 : ℤ)

namespace DVal

variable {K L : Type*} [Field K] [Field L] (v : DVal K)

lemma val_ne_top {x : K} (hx : x ≠ 0) : v.val x ≠ ⊤ :=
  fun h => hx ((v.val_eq_top x).mp h)

/-- The integer value of a nonzero element (defaults to `0` at `0`). -/
def valZ (x : K) : ℤ := (v.val x).untopD 0

lemma coe_valZ {x : K} (hx : x ≠ 0) : (v.valZ x : WithTop ℤ) = v.val x := by
  unfold valZ
  cases h : v.val x with
  | top => exact absurd h (v.val_ne_top hx)
  | coe z => rfl

lemma val_one : v.val 1 = (0 : ℤ) := by
  have h1 : v.val 1 ≠ ⊤ := v.val_ne_top one_ne_zero
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp h1
  have hmul : v.val (1 * 1) = v.val 1 + v.val 1 := v.val_mul 1 1
  rw [one_mul, ← hz] at hmul
  have hz2 : z = z + z := WithTop.coe_injective (by simpa [WithTop.coe_add] using hmul)
  have hz0 : z = 0 := by omega
  rw [← hz, hz0]

lemma valZ_one : v.valZ 1 = 0 := by
  have h := v.coe_valZ (one_ne_zero (α := K))
  rw [v.val_one] at h
  exact WithTop.coe_injective h

lemma val_neg_one : v.val (-1) = (0 : ℤ) := by
  have h1 : v.val (-1) ≠ ⊤ := v.val_ne_top (by norm_num)
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp h1
  have hmul : v.val ((-1) * (-1)) = v.val (-1) + v.val (-1) := v.val_mul (-1) (-1)
  rw [neg_one_mul, neg_neg, v.val_one, ← hz] at hmul
  have hz2 : (0 : ℤ) = z + z := WithTop.coe_injective (by simpa [WithTop.coe_add] using hmul)
  have hz0 : z = 0 := by omega
  rw [← hz, hz0]

lemma val_neg (x : K) : v.val (-x) = v.val x := by
  rw [← neg_one_mul, v.val_mul, v.val_neg_one]
  exact zero_add _

lemma valZ_neg (x : K) : v.valZ (-x) = v.valZ x := by
  simp [valZ, v.val_neg]

lemma val_sub_ge (x y : K) : min (v.val x) (v.val y) ≤ v.val (x - y) := by
  rw [sub_eq_add_neg, ← v.val_neg y]
  exact v.val_add_ge x (-y)

lemma val_add_eq_left {x y : K} (h : v.val x < v.val y) : v.val (x + y) = v.val x := by
  apply le_antisymm
  · have h1 := v.val_sub_ge (x + y) y
    rw [add_sub_cancel_right] at h1
    by_contra hgt
    push Not at hgt
    exact not_le_of_gt (lt_min hgt h) h1
  · have h2 := v.val_add_ge x y
    rwa [min_eq_left (le_of_lt h)] at h2

lemma val_add_eq_right {x y : K} (h : v.val y < v.val x) : v.val (x + y) = v.val y := by
  rw [add_comm]; exact v.val_add_eq_left h

lemma valZ_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    v.valZ (x * y) = v.valZ x + v.valZ y := by
  apply WithTop.coe_injective
  rw [WithTop.coe_add, v.coe_valZ (mul_ne_zero hx hy), v.val_mul, v.coe_valZ hx, v.coe_valZ hy]

lemma valZ_inv {x : K} (hx : x ≠ 0) : v.valZ x⁻¹ = -v.valZ x := by
  have h := v.valZ_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, v.valZ_one] at h
  omega

lemma valZ_div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    v.valZ (x / y) = v.valZ x - v.valZ y := by
  rw [div_eq_mul_inv, v.valZ_mul hx (inv_ne_zero hy), v.valZ_inv hy, sub_eq_add_neg]

lemma valZ_pow {x : K} (hx : x ≠ 0) (n : ℕ) : v.valZ (x ^ n) = n * v.valZ x := by
  induction n with
  | zero => simp [v.valZ_one]
  | succ n ih =>
    rw [pow_succ, v.valZ_mul (pow_ne_zero n hx) hx, ih]
    push_cast; ring

lemma valZ_zpow {x : K} (hx : x ≠ 0) (n : ℤ) : v.valZ (x ^ n) = n * v.valZ x := by
  cases n with
  | ofNat m => simpa using v.valZ_pow hx m
  | negSucc m =>
    rw [zpow_negSucc, v.valZ_inv (pow_ne_zero (m + 1) hx), v.valZ_pow hx (m + 1), Int.negSucc_eq]
    push_cast; ring

lemma val_nonneg_iff {x : K} (hx : x ≠ 0) : (0 : WithTop ℤ) ≤ v.val x ↔ 0 ≤ v.valZ x := by
  rw [← v.coe_valZ hx]; exact WithTop.coe_le_coe

lemma val_pos_iff {x : K} (hx : x ≠ 0) : (0 : WithTop ℤ) < v.val x ↔ 0 < v.valZ x := by
  rw [← v.coe_valZ hx]; exact WithTop.coe_lt_coe

/-- The valuation ring `𝒪_v = {x ∈ K | v(x) ≥ 0}`. -/
def intRing : Subring K where
  carrier := {x : K | (0 : WithTop ℤ) ≤ v.val x}
  mul_mem' {a b} ha hb := by
    change (0 : WithTop ℤ) ≤ v.val (a * b)
    rw [v.val_mul]
    exact add_nonneg ha hb
  one_mem' := by change (0 : WithTop ℤ) ≤ v.val 1; rw [v.val_one]; exact le_rfl
  add_mem' {a b} ha hb := le_trans (le_min ha hb) (v.val_add_ge a b)
  zero_mem' := by change (0 : WithTop ℤ) ≤ v.val 0; rw [v.val_zero]; exact le_top
  neg_mem' {a} ha := by change (0 : WithTop ℤ) ≤ v.val (-a); rwa [v.val_neg]

/-- The maximal ideal `𝔪_v = {x ∈ 𝒪_v | v(x) > 0}`. -/
def maxIdeal : Ideal v.intRing where
  carrier := {x : v.intRing | (0 : WithTop ℤ) < v.val x.1}
  add_mem' {a b} ha hb := lt_of_lt_of_le (lt_min ha hb) (v.val_add_ge a.1 b.1)
  zero_mem' := by
    change (0 : WithTop ℤ) < v.val 0
    rw [v.val_zero]; exact WithTop.coe_lt_top 0
  smul_mem' c {x} hx := by
    change (0 : WithTop ℤ) < v.val (c.1 * x.1)
    rw [v.val_mul]
    have hc : (0 : WithTop ℤ) ≤ v.val c.1 := c.2
    have h1 : v.val x.1 ≤ v.val c.1 + v.val x.1 := by
      simpa [zero_add] using add_le_add_left hc (v.val x.1)
    exact lt_of_lt_of_le hx h1

instance maxIdeal_isMaximal : v.maxIdeal.IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · intro h1
    have : (0 : WithTop ℤ) < v.val (1 : K) := h1
    rw [v.val_one] at this
    exact lt_irrefl _ this
  · intro J x hJ hx hxJ
    have hx_le : v.val x.1 ≤ (0 : WithTop ℤ) := le_of_not_gt hx
    have hx_ge : (0 : WithTop ℤ) ≤ v.val x.1 := x.2
    have hx0 : v.val x.1 = (0 : ℤ) := le_antisymm hx_le hx_ge
    have hxne : x.1 ≠ 0 := by
      intro h; rw [h, v.val_zero] at hx0; exact WithTop.top_ne_coe hx0
    have hinv_val : v.val (x.1)⁻¹ = (0 : ℤ) := by
      rw [← v.coe_valZ (inv_ne_zero hxne), v.valZ_inv hxne]
      have hz : v.valZ x.1 = 0 := by
        apply WithTop.coe_injective; rw [v.coe_valZ hxne, hx0]
      simp [hz]
    let y : v.intRing := ⟨x.1⁻¹, by change (0 : WithTop ℤ) ≤ v.val (x.1)⁻¹; rw [hinv_val]; exact le_rfl⟩
    have hxy : y * x = 1 := Subtype.ext (inv_mul_cancel₀ hxne)
    rw [← hxy]
    exact J.mul_mem_left y hxJ

/-- The residue field `κ(v) = 𝒪_v / 𝔪_v`. -/
abbrev ResField := v.intRing ⧸ v.maxIdeal

instance : Field v.ResField := Ideal.Quotient.field v.maxIdeal

/-- Quotient map `𝒪_v → κ(v)`. -/
def toRes : v.intRing →+* v.ResField := Ideal.Quotient.mk v.maxIdeal

lemma toRes_eq_zero_iff (x : v.intRing) :
    v.toRes x = 0 ↔ (0 : WithTop ℤ) < v.val x.1 :=
  Ideal.Quotient.eq_zero_iff_mem

/-- Pullback of a discrete valuation along a ring isomorphism. -/
def comap (e : L ≃+* K) : DVal L where
  val x := v.val (e x)
  val_zero := by simp [v.val_zero]
  val_eq_top x := by rw [v.val_eq_top]; exact e.map_eq_zero_iff
  val_mul x y := by simp [v.val_mul]
  val_add_ge x y := by simp [v.val_add_ge]
  exists_one := by
    obtain ⟨π, hπ⟩ := v.exists_one
    exact ⟨e.symm π, by simp [hπ]⟩

/-- Induced map on valuation rings for an extension of discrete valuations. -/
def intRingMap (f : K →+* L) (w : DVal L) (hfw : ∀ x, w.val (f x) = v.val x) :
    v.intRing →+* w.intRing where
  toFun x := ⟨f x.1, by change (0 : WithTop ℤ) ≤ w.val (f x.1); rw [hfw]; exact x.2⟩
  map_one' := Subtype.ext (map_one f)
  map_mul' _ _ := Subtype.ext (map_mul f _ _)
  map_zero' := Subtype.ext (map_zero f)
  map_add' _ _ := Subtype.ext (map_add f _ _)

/-- Induced residue field map for an extension of discrete valuations. -/
def resMap (f : K →+* L) (w : DVal L) (hfw : ∀ x, w.val (f x) = v.val x) :
    v.ResField →+* w.ResField :=
  Ideal.Quotient.lift v.maxIdeal (w.toRes.comp (v.intRingMap f w hfw)) (fun x hx => by
    rw [RingHom.comp_apply, w.toRes_eq_zero_iff]
    change (0 : WithTop ℤ) < w.val (f x.1)
    rw [hfw]; exact hx)

@[simp]
lemma resMap_toRes (f : K →+* L) (w : DVal L) (hfw : ∀ x, w.val (f x) = v.val x)
    (x : v.intRing) :
    v.resMap f w hfw (v.toRes x) =
      w.toRes ⟨f x.1, by change (0 : WithTop ℤ) ≤ w.val (f x.1); rw [hfw]; exact x.2⟩ := rfl

/-- Intrinsic unramifiedness predicate for a field extension `f : K →+* L` at `v`. -/
def GoodExt (f : K →+* L) : Prop :=
  ∃ (w : DVal L) (hfw : ∀ x, w.val (f x) = v.val x),
    ∀ z : w.ResField, z ^ 2 ∈ Set.range (v.resMap f w hfw) →
      z ∈ Set.range (v.resMap f w hfw)

lemma goodExt_of_square {K₁ L₁ K₂ L₂ : Type*} [Field K₁] [Field L₁] [Field K₂] [Field L₂]
    (f : K₁ →+* L₁) (g : K₂ →+* L₂) (α : K₁ ≃+* K₂) (β : L₁ ≃+* L₂)
    (hsq : β.toRingHom.comp f = g.comp α.toRingHom) (v : DVal K₁) :
    v.GoodExt f → (v.comap α.symm).GoodExt g := by
  rintro ⟨w, hfw, hgood⟩
  let w' : DVal L₂ := w.comap β.symm
  have hgw' : ∀ x : K₂, w'.val (g x) = (v.comap α.symm).val x := fun x => by
    change w.val (β.symm (g x)) = v.val (α.symm x)
    have h1 : β (f (α.symm x)) = g x := by
      have := RingHom.congr_fun hsq (α.symm x); simpa using this
    rw [← h1, β.symm_apply_apply, hfw]
  refine ⟨w', hgw', fun z hz => ?_⟩
  have hβ_val : ∀ x : L₂, w.val (β.symm.toRingHom x) = w'.val x := fun _ => rfl
  have hα_val : ∀ x : K₂, v.val (α.symm.toRingHom x) = (v.comap α.symm).val x := fun _ => rfl
  let eβ : w'.ResField ≃+* w.ResField :=
    RingEquiv.ofBijective (w'.resMap β.symm.toRingHom w hβ_val)
      ⟨RingHom.injective _, fun y => by
        obtain ⟨⟨u, hu⟩, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hu' : (0 : WithTop ℤ) ≤ w'.val (β u) := by
          change (0 : WithTop ℤ) ≤ w.val (β.symm (β u)); rw [β.symm_apply_apply]; exact hu
        refine ⟨w'.toRes ⟨β u, hu'⟩, ?_⟩
        change w.toRes ⟨β.symm (β u), _⟩ = w.toRes ⟨u, hu⟩
        congr 1; exact Subtype.ext (β.symm_apply_apply u)⟩
  let eα : (v.comap α.symm).ResField ≃+* v.ResField :=
    RingEquiv.ofBijective ((v.comap α.symm).resMap α.symm.toRingHom v hα_val)
      ⟨RingHom.injective _, fun y => by
        obtain ⟨⟨u, hu⟩, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hu' : (0 : WithTop ℤ) ≤ (v.comap α.symm).val (α u) := by
          change (0 : WithTop ℤ) ≤ v.val (α.symm (α u)); rw [α.symm_apply_apply]; exact hu
        refine ⟨(v.comap α.symm).toRes ⟨α u, hu'⟩, ?_⟩
        change v.toRes ⟨α.symm (α u), _⟩ = v.toRes ⟨u, hu⟩
        congr 1; exact Subtype.ext (α.symm_apply_apply u)⟩
  have hcomm : ∀ c : (v.comap α.symm).ResField,
      eβ ((v.comap α.symm).resMap g w' hgw' c) = v.resMap f w hfw (eα c) := fun c => by
    obtain ⟨⟨u, hu⟩, rfl⟩ := Ideal.Quotient.mk_surjective c
    change w.toRes ⟨β.symm (g u), _⟩ = w.toRes ⟨f (α.symm u), _⟩
    congr 1; apply Subtype.ext
    have h1 : β (f (α.symm u)) = g u := by
      have := RingHom.congr_fun hsq (α.symm u); simpa using this
    dsimp only; rw [← h1, β.symm_apply_apply]
  obtain ⟨c, hc⟩ := hz
  have hz2 : (eβ z) ^ 2 ∈ Set.range (v.resMap f w hfw) :=
    ⟨eα c, by rw [← hcomm c, hc, map_pow]⟩
  obtain ⟨d, hd⟩ := hgood (eβ z) hz2
  refine ⟨eα.symm d, ?_⟩
  apply eβ.injective
  rw [hcomm, eα.apply_symm_apply, hd]

/-- `GoodExt` is invariant under commutative squares of ring isomorphisms. -/
lemma goodExt_iff_of_square {K₁ L₁ K₂ L₂ : Type*} [Field K₁] [Field L₁] [Field K₂] [Field L₂]
    (f : K₁ →+* L₁) (g : K₂ →+* L₂) (α : K₁ ≃+* K₂) (β : L₁ ≃+* L₂)
    (hsq : β.toRingHom.comp f = g.comp α.toRingHom) (v : DVal K₁) :
    v.GoodExt f ↔ (v.comap α.symm).GoodExt g := by
  refine ⟨goodExt_of_square f g α β hsq v, fun h => ?_⟩
  have hsq' : β.symm.toRingHom.comp g = f.comp α.symm.toRingHom := by
    ext x
    have h1 := RingHom.congr_fun hsq (α.symm x)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply] at h1 ⊢
    rw [← h1, β.symm_apply_apply]
  have h2 := goodExt_of_square g f α.symm β.symm hsq' (v.comap α.symm) h
  have hveq : (v.comap α.symm).comap α.symm.symm = v := by
    cases v; simp [comap]
  rwa [hveq] at h2

/-- Whether an element `u` with `v(u) ≥ 0` reduces to a square in `κ(v)`. -/
def IsResSq (u : K) : Prop :=
  ∃ hu : (0 : WithTop ℤ) ≤ v.val u, ∃ c : v.ResField, c ^ 2 = v.toRes ⟨u, hu⟩

/-- Tame symbol ramification predicate for a conic `y^2 = a x^2 + b` (`a, b ≠ 0`) at `v`. -/
def Ramified (a b : K) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧
  ∃ (π : K), v.val π = (1 : ℤ) ∧
    let ka := v.valZ a
    let kb := v.valZ b
    let a0 := a * π ^ (-ka)
    let b0 := b * π ^ (-kb)
    (Even ka ∧ Odd kb ∧ ¬ v.IsResSq a0) ∨
    (Odd ka ∧ Even kb ∧ ¬ v.IsResSq b0) ∨
    (Odd ka ∧ Odd kb ∧ ¬ v.IsResSq (-a0 / b0))

lemma not_goodExt_of_ramified (f : K →+* L) {a b : K} {x y : L}
    (heq : y ^ 2 = f a * x ^ 2 + f b) (hram : v.Ramified a b) :
    ¬ v.GoodExt f := by
  rintro ⟨w, hfw, hgood⟩
  obtain ⟨ha, hb, π, hπ, hcases⟩ := hram
  have hπne : π ≠ 0 := by intro h; rw [h, v.val_zero] at hπ; exact WithTop.top_ne_coe hπ
  have hπZ : v.valZ π = 1 := by
    apply WithTop.coe_injective; rw [v.coe_valZ hπne, hπ]
  have hf_valZ : ∀ z : K, z ≠ 0 → w.valZ (f z) = v.valZ z := fun z hz => by
    apply WithTop.coe_injective
    rw [w.coe_valZ (map_ne_zero_iff f f.injective |>.mpr hz), hfw, v.coe_valZ hz]
  have hfπ : w.valZ (f π) = 1 := by rw [hf_valZ π hπne, hπZ]
  have hfa : f a ≠ 0 := (map_ne_zero_iff f f.injective).mpr ha
  have hfb : f b ≠ 0 := (map_ne_zero_iff f f.injective).mpr hb
  have hfaZ : w.valZ (f a) = v.valZ a := hf_valZ a ha
  have hfbZ : w.valZ (f b) = v.valZ b := hf_valZ b hb
  have sq_of_approx : ∀ (u : K) (z : L), v.val u = (0 : ℤ) → w.val z = (0 : ℤ) →
      (0 : WithTop ℤ) < w.val (z ^ 2 - f u) → v.IsResSq u := fun u z hu hz herr => by
    have hu0 : (0 : WithTop ℤ) ≤ v.val u := by rw [hu]; exact le_rfl
    have hz0 : (0 : WithTop ℤ) ≤ w.val z := by rw [hz]; exact le_rfl
    have hres_eq : (w.toRes ⟨z, hz0⟩) ^ 2 = v.resMap f w hfw (v.toRes ⟨u, hu0⟩) := by
      rw [resMap_toRes, ← map_pow, ← sub_eq_zero, ← map_sub, w.toRes_eq_zero_iff]
      exact herr
    obtain ⟨c, hc⟩ := hgood (w.toRes ⟨z, hz0⟩) ⟨v.toRes ⟨u, hu0⟩, hres_eq.symm⟩
    refine ⟨hu0, c, ?_⟩
    apply (v.resMap f w hfw).injective
    rw [map_pow, hc, hres_eq]
  rcases hcases with ⟨⟨ma, hma⟩, ⟨mb, hmb⟩, hnsq⟩ | ⟨⟨ma, hma⟩, ⟨mb, hmb⟩, hnsq⟩ | ⟨⟨ma, hma⟩, ⟨mb, hmb⟩, hnsq⟩
  · -- Case 1: v(a) = 2*ma, v(b) = 2*mb + 1, ¬ IsResSq a0
    have hxne : x ≠ 0 := by
      intro hx0
      rw [hx0, zero_pow two_ne_zero, mul_zero, zero_add] at heq
      have hyne : y ≠ 0 := by intro hy0; rw [hy0, zero_pow two_ne_zero] at heq; exact hfb heq.symm
      have h1 : w.valZ (y ^ 2) = w.valZ (f b) := congrArg w.valZ heq
      rw [w.valZ_pow hyne 2, hfbZ] at h1; omega
    have hlt : w.val (f a * x ^ 2) < w.val (f b) := by
      rw [← w.coe_valZ (mul_ne_zero hfa (pow_ne_zero 2 hxne)), ← w.coe_valZ hfb, WithTop.coe_lt_coe]
      rw [w.valZ_mul hfa (pow_ne_zero 2 hxne), w.valZ_pow hxne 2, hfaZ, hfbZ]
      by_contra hge; push Not at hge
      have hne : w.valZ (f b) < w.valZ (f a * x ^ 2) := by
        rw [w.valZ_mul hfa (pow_ne_zero 2 hxne), w.valZ_pow hxne 2, hfaZ, hfbZ]; omega
      have hlt' : w.val (f b) < w.val (f a * x ^ 2) := by
        rw [← w.coe_valZ hfb, ← w.coe_valZ (mul_ne_zero hfa (pow_ne_zero 2 hxne))]; exact WithTop.coe_lt_coe.mpr hne
      have hyval : w.val (y ^ 2) = w.val (f b) := by rw [heq, w.val_add_eq_right hlt']
      have hyne : y ≠ 0 := by
        intro hy0; rw [hy0, zero_pow two_ne_zero, w.val_zero] at hyval
        exact w.val_ne_top hfb hyval.symm
      have h1 : w.valZ (y ^ 2) = w.valZ (f b) := by
        apply WithTop.coe_injective; rw [w.coe_valZ (pow_ne_zero 2 hyne), w.coe_valZ hfb, hyval]
      rw [w.valZ_pow hyne 2, hfbZ] at h1; omega
    have hyval : w.val (y ^ 2) = w.val (f a * x ^ 2) := by rw [heq, w.val_add_eq_left hlt]
    have hyne : y ≠ 0 := by
      intro hy0; rw [hy0, zero_pow two_ne_zero, w.val_zero] at hyval
      exact w.val_ne_top (mul_ne_zero hfa (pow_ne_zero 2 hxne)) hyval.symm
    have hyZ : 2 * w.valZ y = v.valZ a + 2 * w.valZ x := by
      have h1 : w.valZ (y ^ 2) = w.valZ (f a * x ^ 2) := by
        apply WithTop.coe_injective
        rw [w.coe_valZ (pow_ne_zero 2 hyne), w.coe_valZ (mul_ne_zero hfa (pow_ne_zero 2 hxne)), hyval]
      rw [w.valZ_pow hyne 2, w.valZ_mul hfa (pow_ne_zero 2 hxne), w.valZ_pow hxne 2, hfaZ] at h1
      omega
    let a0 : K := a * π ^ (-v.valZ a)
    let z : L := y / (x * (f π) ^ ma)
    have ha0ne : a0 ≠ 0 := mul_ne_zero ha (zpow_ne_zero _ hπne)
    have ha0val : v.val a0 = (0 : ℤ) := by
      rw [← v.coe_valZ ha0ne, v.valZ_mul ha (zpow_ne_zero _ hπne), v.valZ_zpow hπne, hπZ]; simp
    have hdenom : x * (f π) ^ ma ≠ 0 := mul_ne_zero hxne (zpow_ne_zero _ ((map_ne_zero_iff f f.injective).mpr hπne))
    have hzne : z ≠ 0 := div_ne_zero hyne hdenom
    have hzval : w.val z = (0 : ℤ) := by
      rw [← w.coe_valZ hzne, w.valZ_div hyne hdenom,
        w.valZ_mul hxne (zpow_ne_zero _ ((map_ne_zero_iff f f.injective).mpr hπne)),
        w.valZ_zpow ((map_ne_zero_iff f f.injective).mpr hπne), hfπ]
      have : w.valZ y = w.valZ x + ma := by omega
      simp [this]
    have herr_eq : z ^ 2 - f a0 = f b / (x * (f π) ^ ma) ^ 2 := by
      have hπf : (f π) ^ (-v.valZ a) = ((f π) ^ ma) ^ (-2 : ℤ) := by
        rw [← zpow_mul]; congr 1; omega
      have hfa0 : f a0 = f a * ((f π) ^ ma) ^ (-2 : ℤ) := by
        simp only [a0, map_mul, map_zpow₀, hπf]
      have hsq : z ^ 2 = (f a * x ^ 2 + f b) / (x * (f π) ^ ma) ^ 2 := by
        simp only [z, div_pow, heq]
      rw [hsq, add_div, add_sub_right_comm]
      have hcancel : f a * x ^ 2 / (x * (f π) ^ ma) ^ 2 = f a0 := by
        rw [mul_pow, hfa0, zpow_neg, zpow_two]
        have hfp : (f π) ^ ma ≠ 0 := zpow_ne_zero _ ((map_ne_zero_iff f f.injective).mpr hπne)
        field_simp [hxne, hfp]
      rw [hcancel, sub_self, zero_add]
    have herr : (0 : WithTop ℤ) < w.val (z ^ 2 - f a0) := by
      rw [herr_eq, w.val_pos_iff (div_ne_zero hfb (pow_ne_zero 2 hdenom)),
        w.valZ_div hfb (pow_ne_zero 2 hdenom), w.valZ_pow hdenom 2,
        w.valZ_mul hxne (zpow_ne_zero _ ((map_ne_zero_iff f f.injective).mpr hπne)),
        w.valZ_zpow ((map_ne_zero_iff f f.injective).mpr hπne), hfπ, hfbZ]
      have hltZ : v.valZ a + 2 * w.valZ x < v.valZ b := by
        rw [← w.coe_valZ (mul_ne_zero hfa (pow_ne_zero 2 hxne)), ← w.coe_valZ hfb, WithTop.coe_lt_coe,
          w.valZ_mul hfa (pow_ne_zero 2 hxne), w.valZ_pow hxne 2, hfaZ, hfbZ] at hlt
        exact hlt
      omega
    exact hnsq (sq_of_approx a0 z ha0val hzval herr)
  · -- Case 2: v(a) = 2*ma + 1, v(b) = 2*mb, ¬ IsResSq b0
    have hlt : w.val (f b) < w.val (f a * x ^ 2) := by
      by_cases hx0 : x = 0
      · rw [hx0, zero_pow two_ne_zero, mul_zero, w.val_zero]
        exact lt_top_iff_ne_top.mpr (w.val_ne_top hfb)
      · rw [← w.coe_valZ hfb, ← w.coe_valZ (mul_ne_zero hfa (pow_ne_zero 2 hx0)), WithTop.coe_lt_coe]
        rw [w.valZ_mul hfa (pow_ne_zero 2 hx0), w.valZ_pow hx0 2, hfaZ, hfbZ]
        by_contra hge; push Not at hge
        have hlt' : w.val (f a * x ^ 2) < w.val (f b) := by
          rw [← w.coe_valZ (mul_ne_zero hfa (pow_ne_zero 2 hx0)), ← w.coe_valZ hfb, WithTop.coe_lt_coe,
            w.valZ_mul hfa (pow_ne_zero 2 hx0), w.valZ_pow hx0 2, hfaZ, hfbZ]; omega
        have hyval : w.val (y ^ 2) = w.val (f a * x ^ 2) := by rw [heq, w.val_add_eq_left hlt']
        have hyne : y ≠ 0 := by
          intro hy0; rw [hy0, zero_pow two_ne_zero, w.val_zero] at hyval
          exact w.val_ne_top (mul_ne_zero hfa (pow_ne_zero 2 hx0)) hyval.symm
        have h1 : w.valZ (y ^ 2) = w.valZ (f a * x ^ 2) := by
          apply WithTop.coe_injective
          rw [w.coe_valZ (pow_ne_zero 2 hyne), w.coe_valZ (mul_ne_zero hfa (pow_ne_zero 2 hx0)), hyval]
        rw [w.valZ_pow hyne 2, w.valZ_mul hfa (pow_ne_zero 2 hx0), w.valZ_pow hx0 2, hfaZ] at h1
        omega
    have hyval : w.val (y ^ 2) = w.val (f b) := by rw [heq, w.val_add_eq_right hlt]
    have hyne : y ≠ 0 := by
      intro hy0; rw [hy0, zero_pow two_ne_zero, w.val_zero] at hyval
      exact w.val_ne_top hfb hyval.symm
    have hyZ : w.valZ y = mb := by
      have h1 : w.valZ (y ^ 2) = w.valZ (f b) := by
        apply WithTop.coe_injective
        rw [w.coe_valZ (pow_ne_zero 2 hyne), w.coe_valZ hfb, hyval]
      rw [w.valZ_pow hyne 2, hfbZ] at h1; omega
    let b0 : K := b * π ^ (-v.valZ b)
    let z : L := y / (f π) ^ mb
    have hb0ne : b0 ≠ 0 := mul_ne_zero hb (zpow_ne_zero _ hπne)
    have hb0val : v.val b0 = (0 : ℤ) := by
      rw [← v.coe_valZ hb0ne, v.valZ_mul hb (zpow_ne_zero _ hπne), v.valZ_zpow hπne, hπZ]; simp
    have hfp : (f π) ^ mb ≠ 0 := zpow_ne_zero _ ((map_ne_zero_iff f f.injective).mpr hπne)
    have hzne : z ≠ 0 := div_ne_zero hyne hfp
    have hzval : w.val z = (0 : ℤ) := by
      rw [← w.coe_valZ hzne, w.valZ_div hyne hfp,
        w.valZ_zpow ((map_ne_zero_iff f f.injective).mpr hπne), hfπ, hyZ]; simp
    have herr_eq : z ^ 2 - f b0 = f a * x ^ 2 / ((f π) ^ mb) ^ 2 := by
      have hπf : (f π) ^ (-v.valZ b) = ((f π) ^ mb) ^ (-2 : ℤ) := by
        rw [← zpow_mul]; congr 1; omega
      have hfb0 : f b0 = f b / ((f π) ^ mb) ^ 2 := by
        rw [show b0 = b * π ^ (-v.valZ b) from rfl, map_mul, map_zpow₀, hπf, zpow_neg, zpow_two, div_eq_mul_inv, sq]
      simp only [z, div_pow, heq, add_div, hfb0, add_sub_cancel_right]
    have herr : (0 : WithTop ℤ) < w.val (z ^ 2 - f b0) := by
      rw [herr_eq]
      by_cases hx0 : x = 0
      · rw [hx0, zero_pow two_ne_zero, mul_zero, zero_div, w.val_zero]
        exact WithTop.coe_lt_top 0
      · rw [w.val_pos_iff (div_ne_zero (mul_ne_zero hfa (pow_ne_zero 2 hx0)) (pow_ne_zero 2 hfp)),
          w.valZ_div (mul_ne_zero hfa (pow_ne_zero 2 hx0)) (pow_ne_zero 2 hfp),
          w.valZ_mul hfa (pow_ne_zero 2 hx0), w.valZ_pow hx0 2, w.valZ_pow hfp 2,
          w.valZ_zpow ((map_ne_zero_iff f f.injective).mpr hπne), hfπ, hfaZ]
        rw [← w.coe_valZ hfb, ← w.coe_valZ (mul_ne_zero hfa (pow_ne_zero 2 hx0)), WithTop.coe_lt_coe,
          w.valZ_mul hfa (pow_ne_zero 2 hx0), w.valZ_pow hx0 2, hfaZ, hfbZ] at hlt
        omega
    exact hnsq (sq_of_approx b0 z hb0val hzval herr)
  · -- Case 3: v(a) = 2*ma + 1, v(b) = 2*mb + 1, ¬ IsResSq (-a0 / b0)
    have hxne : x ≠ 0 := by
      intro hx0
      rw [hx0, zero_pow two_ne_zero, mul_zero, zero_add] at heq
      have hyne : y ≠ 0 := by intro hy0; rw [hy0, zero_pow two_ne_zero] at heq; exact hfb heq.symm
      have h1 : w.valZ (y ^ 2) = w.valZ (f b) := congrArg w.valZ heq
      rw [w.valZ_pow hyne 2, hfbZ] at h1; omega
    have hval_eq : w.valZ (f a * x ^ 2) = w.valZ (f b) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt' : w.val (f a * x ^ 2) < w.val (f b) := by
          rw [← w.coe_valZ (mul_ne_zero hfa (pow_ne_zero 2 hxne)), ← w.coe_valZ hfb]
          exact WithTop.coe_lt_coe.mpr hlt
        have hyval : w.val (y ^ 2) = w.val (f a * x ^ 2) := by rw [heq, w.val_add_eq_left hlt']
        have hyne : y ≠ 0 := by
          intro hy0; rw [hy0, zero_pow two_ne_zero, w.val_zero] at hyval
          exact w.val_ne_top (mul_ne_zero hfa (pow_ne_zero 2 hxne)) hyval.symm
        have h1 : w.valZ (y ^ 2) = w.valZ (f a * x ^ 2) := by
          apply WithTop.coe_injective
          rw [w.coe_valZ (pow_ne_zero 2 hyne), w.coe_valZ (mul_ne_zero hfa (pow_ne_zero 2 hxne)), hyval]
        rw [w.valZ_pow hyne 2, w.valZ_mul hfa (pow_ne_zero 2 hxne), w.valZ_pow hxne 2, hfaZ] at h1
        omega
      · have hlt' : w.val (f b) < w.val (f a * x ^ 2) := by
          rw [← w.coe_valZ hfb, ← w.coe_valZ (mul_ne_zero hfa (pow_ne_zero 2 hxne))]
          exact WithTop.coe_lt_coe.mpr hgt
        have hyval : w.val (y ^ 2) = w.val (f b) := by rw [heq, w.val_add_eq_right hlt']
        have hyne : y ≠ 0 := by
          intro hy0; rw [hy0, zero_pow two_ne_zero, w.val_zero] at hyval
          exact w.val_ne_top hfb hyval.symm
        have h1 : w.valZ (y ^ 2) = w.valZ (f b) := by
          apply WithTop.coe_injective
          rw [w.coe_valZ (pow_ne_zero 2 hyne), w.coe_valZ hfb, hyval]
        rw [w.valZ_pow hyne 2, hfbZ] at h1; omega
    have hxZ : w.valZ x = mb - ma := by
      rw [w.valZ_mul hfa (pow_ne_zero 2 hxne), w.valZ_pow hxne 2, hfaZ, hfbZ] at hval_eq
      omega
    let a0 : K := a * π ^ (-v.valZ a)
    let b0 : K := b * π ^ (-v.valZ b)
    let u : K := -a0 / b0
    let z : L := (f π) ^ (mb - ma) / x
    have ha0ne : a0 ≠ 0 := mul_ne_zero ha (zpow_ne_zero _ hπne)
    have hb0ne : b0 ≠ 0 := mul_ne_zero hb (zpow_ne_zero _ hπne)
    have hune : u ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha0ne) hb0ne
    have huval : v.val u = (0 : ℤ) := by
      rw [← v.coe_valZ hune, v.valZ_div (neg_ne_zero.mpr ha0ne) hb0ne, v.valZ_neg,
        v.valZ_mul ha (zpow_ne_zero _ hπne), v.valZ_zpow hπne,
        v.valZ_mul hb (zpow_ne_zero _ hπne), v.valZ_zpow hπne, hπZ]; simp
    have hfp : (f π) ^ (mb - ma) ≠ 0 := zpow_ne_zero _ ((map_ne_zero_iff f f.injective).mpr hπne)
    have hzne : z ≠ 0 := div_ne_zero hfp hxne
    have hzval : w.val z = (0 : ℤ) := by
      rw [← w.coe_valZ hzne, w.valZ_div hfp hxne,
        w.valZ_zpow ((map_ne_zero_iff f f.injective).mpr hπne), hfπ, hxZ]; simp
    have herr_eq : z ^ 2 - f u = y ^ 2 / (f b * x ^ 2) * ((f π) ^ (mb - ma)) ^ 2 := by
      have hπf : (f π) ^ (-v.valZ a) / (f π) ^ (-v.valZ b) = ((f π) ^ (mb - ma)) ^ 2 := by
        rw [← zpow_sub₀ ((map_ne_zero_iff f f.injective).mpr hπne), ← zpow_natCast, ← zpow_mul]
        congr 1; omega
      have hfu : f u = -(f a / f b) * ((f π) ^ (mb - ma)) ^ 2 := by
        simp only [u, a0, b0, map_div₀, map_neg, map_mul, map_zpow₀]
        rw [← hπf]
        field_simp [hfb, zpow_ne_zero _ ((map_ne_zero_iff f f.injective).mpr hπne)]
      simp only [z, div_pow, hfu, heq]
      field_simp [hfb, hxne]
      ring
    have herr : (0 : WithTop ℤ) < w.val (z ^ 2 - f u) := by
      rw [herr_eq]
      by_cases hy0 : y = 0
      · rw [hy0, zero_pow two_ne_zero, zero_div, zero_mul, w.val_zero]
        exact WithTop.coe_lt_top 0
      · have hyZ_gt : v.valZ b < 2 * w.valZ y := by
          have hge : w.val (f b) ≤ w.val (y ^ 2) := by
            rw [heq]
            have h1 := w.val_add_ge (f a * x ^ 2) (f b)
            have heq' : w.val (f a * x ^ 2) = w.val (f b) := by
              rw [← w.coe_valZ (mul_ne_zero hfa (pow_ne_zero 2 hxne)), ← w.coe_valZ hfb, hval_eq]
            rwa [heq', min_self] at h1
          rw [← w.coe_valZ hfb, ← w.coe_valZ (pow_ne_zero 2 hy0), WithTop.coe_le_coe,
            w.valZ_pow hy0 2, hfbZ] at hge
          omega
        have hpos_ne : y ^ 2 / (f b * x ^ 2) * ((f π) ^ (mb - ma)) ^ 2 ≠ 0 :=
          mul_ne_zero (div_ne_zero (pow_ne_zero 2 hy0) (mul_ne_zero hfb (pow_ne_zero 2 hxne))) (pow_ne_zero 2 hfp)
        rw [w.val_pos_iff hpos_ne,
          w.valZ_mul (div_ne_zero (pow_ne_zero 2 hy0) (mul_ne_zero hfb (pow_ne_zero 2 hxne))) (pow_ne_zero 2 hfp),
          w.valZ_div (pow_ne_zero 2 hy0) (mul_ne_zero hfb (pow_ne_zero 2 hxne)),
          w.valZ_pow hy0 2, w.valZ_mul hfb (pow_ne_zero 2 hxne), w.valZ_pow hxne 2,
          w.valZ_pow hfp 2, w.valZ_zpow ((map_ne_zero_iff f f.injective).mpr hπne), hfπ, hfbZ, hxZ]
        omega
    exact hnsq (sq_of_approx u z huval hzval herr)

end DVal

end MO306413

/-!
### Section 1B: `gaussDVal`, `inertDVal`, `newtonDVal`, and `goodExt_of_not_ramified`
-/

namespace MO306413

namespace DVal

open Polynomial
open scoped Classical

lemma toRes_surjective {K : Type*} [Field K] (v : DVal K) : Function.Surjective v.toRes :=
  Ideal.Quotient.mk_surjective

section GaussVal

variable {K : Type*} [Field K] (v : DVal K)

/-- Gauss valuation on `K[X]`: minimum of `v(coeff i)` over `p.support`. -/
def polyVal (p : K[X]) : WithTop ℤ :=
  p.support.inf (fun i => v.val (p.coeff i))

lemma polyVal_zero : v.polyVal 0 = ⊤ := by
  simp [polyVal]

lemma polyVal_le_coeff (p : K[X]) (i : ℕ) : v.polyVal p ≤ v.val (p.coeff i) := by
  by_cases hi : i ∈ p.support
  · exact Finset.inf_le hi
  · rw [Polynomial.notMem_support_iff.mp hi, v.val_zero]; exact le_top

lemma polyVal_eq_top {p : K[X]} : v.polyVal p = ⊤ ↔ p = 0 := by
  constructor
  · intro h
    ext i
    have hle := v.polyVal_le_coeff p i
    rw [h, top_le_iff] at hle
    exact (v.val_eq_top _).mp hle
  · rintro rfl; exact v.polyVal_zero

lemma polyVal_ne_top {p : K[X]} (hp : p ≠ 0) : v.polyVal p ≠ ⊤ :=
  fun h => hp (v.polyVal_eq_top.mp h)

lemma polyVal_C (c : K) : v.polyVal (Polynomial.C c) = v.val c := by
  by_cases hc : c = 0
  · subst hc; simp [polyVal_zero, v.val_zero]
  · simp [polyVal, Polynomial.support_C hc]

lemma polyVal_add_ge (p q : K[X]) : min (v.polyVal p) (v.polyVal q) ≤ v.polyVal (p + q) := by
  unfold polyVal
  rw [Finset.le_inf_iff]
  intro i _
  rw [Polynomial.coeff_add]
  exact le_trans (min_le_min (v.polyVal_le_coeff p i) (v.polyVal_le_coeff q i)) (v.val_add_ge _ _)

lemma exists_min_coeff {p : K[X]} (hp : p ≠ 0) :
    ∃ i ∈ p.support, v.val (p.coeff i) = v.polyVal p ∧
      ∀ j < i, v.polyVal p < v.val (p.coeff j) := by
  have hne : p.support.Nonempty := Polynomial.support_nonempty.mpr hp
  obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_inf p.support hne (fun i => v.val (p.coeff i))
  let S := p.support.filter (fun i => v.val (p.coeff i) = v.polyVal p)
  have hSne : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨hk, hkeq.symm⟩⟩
  refine ⟨S.min' hSne, (Finset.mem_filter.mp (Finset.min'_mem S hSne)).1,
    (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2, fun j hj => ?_⟩
  have hle := v.polyVal_le_coeff p j
  refine lt_of_le_of_ne hle fun heq => ?_
  have hj_mem : j ∈ p.support := by
    rw [Polynomial.mem_support_iff]
    intro h0; rw [h0, v.val_zero] at heq
    exact v.polyVal_ne_top hp heq
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨hj_mem, heq.symm⟩
  exact not_lt_of_ge (Finset.min'_le S j hjS) hj

lemma polyVal_mul (p q : K[X]) : v.polyVal (p * q) = v.polyVal p + v.polyVal q := by
  by_cases hp : p = 0
  · subst hp; simp [v.polyVal_zero]
  by_cases hq : q = 0
  · subst hq; simp [v.polyVal_zero]
  apply le_antisymm
  · obtain ⟨i0, _, hi0_eq, hi0_min⟩ := v.exists_min_coeff hp
    obtain ⟨j0, _, hj0_eq, hj0_min⟩ := v.exists_min_coeff hq
    refine le_trans (v.polyVal_le_coeff (p * q) (i0 + j0)) ?_
    rw [Polynomial.coeff_mul]
    have hmem : (i0, j0) ∈ Finset.HasAntidiagonal.antidiagonal (i0 + j0) := Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
    rw [← Finset.add_sum_erase _ _ hmem]
    have hmain : v.val (p.coeff i0 * q.coeff j0) = v.polyVal p + v.polyVal q := by
      rw [v.val_mul, hi0_eq, hj0_eq]
    have hrest : v.polyVal p + v.polyVal q <
        v.val (∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (i0 + j0)).erase (i0, j0), p.coeff x.1 * q.coeff x.2) := by
      have hterm : ∀ x ∈ (Finset.HasAntidiagonal.antidiagonal (i0 + j0)).erase (i0, j0),
          v.polyVal p + v.polyVal q < v.val (p.coeff x.1 * q.coeff x.2) := by
        intro ⟨i, j⟩ hx
        have hne : (i, j) ≠ (i0, j0) := (Finset.mem_erase.mp hx).1
        have hsum : i + j = i0 + j0 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
        rw [v.val_mul]
        have hlt : i < i0 ∨ j < j0 := by
          by_contra h; push Not at h
          apply hne; ext <;> omega
        rcases hlt with hi | hj
        · exact WithTop.add_lt_add_of_lt_of_le (v.polyVal_ne_top hq) (hi0_min i hi) (v.polyVal_le_coeff q j)
        · exact WithTop.add_lt_add_of_le_of_lt (v.polyVal_ne_top hp) (v.polyVal_le_coeff p i) (hj0_min j hj)
      -- Induction on finset to show sum of terms with val > c has val > c
      generalize (Finset.HasAntidiagonal.antidiagonal (i0 + j0)).erase (i0, j0) = T at hterm ⊢
      induction T using Finset.cons_induction with
      | empty =>
        rw [Finset.sum_empty, v.val_zero]
        exact lt_top_iff_ne_top.mpr (WithTop.add_ne_top.mpr ⟨v.polyVal_ne_top hp, v.polyVal_ne_top hq⟩)
      | cons a s ha ih =>
        rw [Finset.sum_cons]
        have h1 := hterm a (Finset.mem_cons_self a s)
        have h2 := ih (fun x hx => hterm x (Finset.mem_cons_of_mem hx))
        exact lt_of_lt_of_le (lt_min h1 h2) (v.val_add_ge _ _)
    rw [v.val_add_eq_left (by rwa [hmain]), hmain]
  · unfold polyVal
    rw [Finset.le_inf_iff]
    intro k _
    rw [Polynomial.coeff_mul]
    have hterm : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal k,
        v.polyVal p + v.polyVal q ≤ v.val (p.coeff x.1 * q.coeff x.2) := fun x _ => by
      rw [v.val_mul]
      exact add_le_add (v.polyVal_le_coeff p x.1) (v.polyVal_le_coeff q x.2)
    generalize Finset.HasAntidiagonal.antidiagonal k = T at hterm ⊢
    induction T using Finset.cons_induction with
    | empty => rw [Finset.sum_empty, v.val_zero]; exact le_top
    | cons a s ha ih =>
      rw [Finset.sum_cons]
      exact le_trans (le_min (hterm a (Finset.mem_cons_self a s))
        (ih (fun x hx => hterm x (Finset.mem_cons_of_mem hx)))) (v.val_add_ge _ _)

/-- Integer-valued Gauss valuation on nonzero polynomials. -/
def polyValZ (p : K[X]) : ℤ := (v.polyVal p).untopD 0

lemma coe_polyValZ {p : K[X]} (hp : p ≠ 0) : (v.polyValZ p : WithTop ℤ) = v.polyVal p := by
  unfold polyValZ
  cases h : v.polyVal p with
  | top => exact absurd h (v.polyVal_ne_top hp)
  | coe z => rfl

lemma polyValZ_mul {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    v.polyValZ (p * q) = v.polyValZ p + v.polyValZ q := by
  apply WithTop.coe_injective
  rw [WithTop.coe_add, v.coe_polyValZ (mul_ne_zero hp hq), v.polyVal_mul,
    v.coe_polyValZ hp, v.coe_polyValZ hq]

lemma polyValZ_C {c : K} (hc : c ≠ 0) : v.polyValZ (Polynomial.C c) = v.valZ c := by
  apply WithTop.coe_injective
  rw [v.coe_polyValZ (Polynomial.C_ne_zero.mpr hc), v.polyVal_C, v.coe_valZ hc]

lemma ratFunc_num_eq {K : Type*} [Field K] (x : RatFunc K) :
    algebraMap K[X] (RatFunc K) x.num = x * algebraMap K[X] (RatFunc K) x.denom := by
  have hd : algebraMap K[X] (RatFunc K) x.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr (RatFunc.denom_ne_zero x)
  exact (div_eq_iff hd).mp (RatFunc.num_div_denom x)

/-- Gauss discrete valuation on `RatFunc K`. -/
def gaussDVal : DVal (RatFunc K) where
  val x := if x = 0 then ⊤ else ((v.polyValZ x.num - v.polyValZ x.denom : ℤ) : WithTop ℤ)
  val_zero := by simp
  val_eq_top x := by
    by_cases hx : x = 0
    · simp [hx]
    · simp [hx]
  val_mul x y := by
    by_cases hx : x = 0
    · subst hx; simp
    by_cases hy : y = 0
    · subst hy; simp
    have hxy : x * y ≠ 0 := mul_ne_zero hx hy
    simp only [hx, hy, hxy, ↓reduceIte, ← WithTop.coe_add, WithTop.coe_eq_coe]
    have hrel : (x * y).num * (x.denom * y.denom) = (x.num * y.num) * (x * y).denom := by
      apply IsFractionRing.injective K[X] (RatFunc K)
      simp only [map_mul, ratFunc_num_eq]; ring
    have hnum_x : x.num ≠ 0 := fun h => hx (by rw [← RatFunc.num_div_denom x, h, map_zero, zero_div])
    have hnum_y : y.num ≠ 0 := fun h => hy (by rw [← RatFunc.num_div_denom y, h, map_zero, zero_div])
    have hnum_xy : (x * y).num ≠ 0 := fun h => hxy (by rw [← RatFunc.num_div_denom (x * y), h, map_zero, zero_div])
    have hv := congrArg v.polyValZ hrel
    rw [v.polyValZ_mul hnum_xy (mul_ne_zero (RatFunc.denom_ne_zero x) (RatFunc.denom_ne_zero y)),
      v.polyValZ_mul (RatFunc.denom_ne_zero x) (RatFunc.denom_ne_zero y),
      v.polyValZ_mul (mul_ne_zero hnum_x hnum_y) (RatFunc.denom_ne_zero (x * y)),
      v.polyValZ_mul hnum_x hnum_y] at hv
    omega
  val_add_ge x y := by
    by_cases hx : x = 0
    · subst hx; simp
    by_cases hy : y = 0
    · subst hy; simp
    by_cases hxy : x + y = 0
    · rw [hxy]; simp
    simp only [hx, hy, hxy, ↓reduceIte]
    have hrel : (x + y).num * (x.denom * y.denom) = (x.num * y.denom + y.num * x.denom) * (x + y).denom := by
      apply IsFractionRing.injective K[X] (RatFunc K)
      simp only [map_mul, map_add, ratFunc_num_eq]; ring
    have hnum_x : x.num ≠ 0 := fun h => hx (by rw [← RatFunc.num_div_denom x, h, map_zero, zero_div])
    have hnum_y : y.num ≠ 0 := fun h => hy (by rw [← RatFunc.num_div_denom y, h, map_zero, zero_div])
    have hnum_xy : (x + y).num ≠ 0 := fun h => hxy (by rw [← RatFunc.num_div_denom (x + y), h, map_zero, zero_div])
    have hge := v.polyVal_add_ge (x.num * y.denom) (y.num * x.denom)
    have hsum_ne : x.num * y.denom + y.num * x.denom ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hrel
      exact mul_ne_zero hnum_xy (mul_ne_zero (RatFunc.denom_ne_zero x) (RatFunc.denom_ne_zero y)) hrel
    rw [← v.coe_polyValZ (mul_ne_zero hnum_x (RatFunc.denom_ne_zero y)),
      ← v.coe_polyValZ (mul_ne_zero hnum_y (RatFunc.denom_ne_zero x)),
      ← v.coe_polyValZ hsum_ne,
      v.polyValZ_mul hnum_x (RatFunc.denom_ne_zero y),
      v.polyValZ_mul hnum_y (RatFunc.denom_ne_zero x)] at hge
    have hgeZ : min (v.polyValZ x.num + v.polyValZ y.denom) (v.polyValZ y.num + v.polyValZ x.denom) ≤
        v.polyValZ (x.num * y.denom + y.num * x.denom) := by
      rw [← WithTop.coe_min, WithTop.coe_le_coe] at hge; exact hge
    have hv := congrArg v.polyValZ hrel
    rw [v.polyValZ_mul hnum_xy (mul_ne_zero (RatFunc.denom_ne_zero x) (RatFunc.denom_ne_zero y)),
      v.polyValZ_mul (RatFunc.denom_ne_zero x) (RatFunc.denom_ne_zero y),
      v.polyValZ_mul hsum_ne (RatFunc.denom_ne_zero (x + y))] at hv
    rw [← WithTop.coe_min, WithTop.coe_le_coe]
    omega
  exists_one := by
    obtain ⟨π, hπ⟩ := v.exists_one
    refine ⟨RatFunc.C π, ?_⟩
    have hπne : π ≠ 0 := fun h => by rw [h, v.val_zero] at hπ; exact WithTop.top_ne_coe hπ
    have hCne : RatFunc.C π ≠ 0 := (map_ne_zero_iff RatFunc.C (RingHom.injective (RatFunc.C : K →+* RatFunc K))).mpr hπne
    simp only [hCne, ↓reduceIte, WithTop.coe_eq_coe]
    have hπZ : v.valZ π = 1 := WithTop.coe_injective (by rw [v.coe_valZ hπne, hπ])
    have hnum : (RatFunc.C π).num = Polynomial.C π := by
      rw [← RatFunc.algebraMap_C, RatFunc.num_algebraMap]
    have hden : (RatFunc.C π).denom = 1 := by
      rw [← RatFunc.algebraMap_C, RatFunc.denom_algebraMap]
    rw [hnum, hden, v.polyValZ_C hπne, hπZ]
    have h1 : v.polyValZ (1 : K[X]) = 0 := by
      rw [← Polynomial.C_1, v.polyValZ_C one_ne_zero, v.valZ_one]
    omega

lemma gaussDVal_algebraMap (p : K[X]) :
    v.gaussDVal.val (algebraMap K[X] (RatFunc K) p) = v.polyVal p := by
  by_cases hp : p = 0
  · subst hp; simp [v.polyVal_zero, v.gaussDVal.val_zero]
  have hne : algebraMap K[X] (RatFunc K) p ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr hp
  change (if algebraMap K[X] (RatFunc K) p = 0 then ⊤
    else ((v.polyValZ (algebraMap K[X] (RatFunc K) p).num -
      v.polyValZ (algebraMap K[X] (RatFunc K) p).denom : ℤ) : WithTop ℤ)) = v.polyVal p
  simp only [hne, ↓reduceIte, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]
  have h1 : v.polyValZ (1 : K[X]) = 0 := by
    rw [← Polynomial.C_1, v.polyValZ_C one_ne_zero, v.valZ_one]
  rw [h1, sub_zero, v.coe_polyValZ hp]

lemma gaussDVal_C (c : K) : v.gaussDVal.val (RatFunc.C c) = v.val c := by
  rw [← RatFunc.algebraMap_C, v.gaussDVal_algebraMap, v.polyVal_C]

lemma gaussDVal_X : v.gaussDVal.val (RatFunc.X : RatFunc K) = (0 : ℤ) := by
  rw [← RatFunc.algebraMap_X, v.gaussDVal_algebraMap]
  simp [polyVal, Polynomial.support_X, v.val_one]

/-- Reduction of a polynomial with `polyVal p ≥ 0` to `(v.ResField)[X]`. -/
def polyToRes (p : K[X]) (hp : (0 : WithTop ℤ) ≤ v.polyVal p) : (v.ResField)[X] :=
  ∑ i ∈ p.support, Polynomial.monomial i (v.toRes ⟨p.coeff i, le_trans hp (v.polyVal_le_coeff p i)⟩)

lemma coeff_polyToRes (p : K[X]) (hp : (0 : WithTop ℤ) ≤ v.polyVal p) (i : ℕ) :
    (v.polyToRes p hp).coeff i = v.toRes ⟨p.coeff i, le_trans hp (v.polyVal_le_coeff p i)⟩ := by
  unfold polyToRes
  rw [Polynomial.finsetSum_coeff]
  by_cases hi : i ∈ p.support
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Polynomial.coeff_monomial, hji]
    · intro h; exact absurd hi h
  · rw [Finset.sum_eq_zero]
    · have h0 : p.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      symm
      rw [v.toRes_eq_zero_iff]
      change (0 : WithTop ℤ) < v.val (p.coeff i)
      rw [h0, v.val_zero]; exact WithTop.coe_lt_top 0
    · intro j hj; have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [Polynomial.coeff_monomial, hji]

lemma polyToRes_eq_zero_iff (p : K[X]) (hp : (0 : WithTop ℤ) ≤ v.polyVal p) :
    v.polyToRes p hp = 0 ↔ (0 : WithTop ℤ) < v.polyVal p := by
  constructor
  · intro h
    by_cases hp0 : p = 0
    · subst hp0; rw [v.polyVal_zero]; exact WithTop.coe_lt_top 0
    · obtain ⟨i, _, hi, _⟩ := v.exists_min_coeff hp0
      have hc := congrArg (fun q => q.coeff i) h
      rw [v.coeff_polyToRes, Polynomial.coeff_zero, v.toRes_eq_zero_iff] at hc
      change (0 : WithTop ℤ) < v.val (p.coeff i) at hc
      rwa [hi] at hc
  · intro h
    ext i
    rw [v.coeff_polyToRes, Polynomial.coeff_zero, v.toRes_eq_zero_iff]
    exact lt_of_lt_of_le h (v.polyVal_le_coeff p i)

lemma polyToRes_C (c : K) (hc : (0 : WithTop ℤ) ≤ v.val c) :
    v.polyToRes (Polynomial.C c) (by rwa [v.polyVal_C]) = Polynomial.C (v.toRes ⟨c, hc⟩) := by
  ext i
  rw [v.coeff_polyToRes]
  by_cases hi : i = 0
  · subst hi; rw [Polynomial.coeff_C_zero (a := v.toRes ⟨c, hc⟩)]; congr 1; exact Subtype.ext Polynomial.coeff_C_zero
  · rw [Polynomial.coeff_C_of_ne_zero hi (a := v.toRes ⟨c, hc⟩), v.toRes_eq_zero_iff]
    change (0 : WithTop ℤ) < v.val ((Polynomial.C c).coeff i)
    rw [Polynomial.coeff_C_of_ne_zero hi, v.val_zero]; exact WithTop.coe_lt_top 0

lemma polyToRes_one :
    v.polyToRes 1 (by rw [← Polynomial.C_1, v.polyVal_C, v.val_one]; exact le_rfl) = 1 := by
  ext i
  rw [v.coeff_polyToRes]
  by_cases hi : i = 0
  · subst hi
    conv_rhs => rw [Polynomial.coeff_one_zero]
    rw [← map_one v.toRes]; congr 1
    exact Subtype.ext Polynomial.coeff_one_zero
  · conv_rhs => rw [Polynomial.coeff_one, if_neg hi]
    rw [v.toRes_eq_zero_iff]
    change (0 : WithTop ℤ) < v.val ((1 : K[X]).coeff i)
    rw [Polynomial.coeff_one, if_neg hi, v.val_zero]; exact WithTop.coe_lt_top 0

lemma polyToRes_X :
    v.polyToRes Polynomial.X (by simp [polyVal, Polynomial.support_X, v.val_one]) = Polynomial.X := by
  ext i
  rw [v.coeff_polyToRes]
  by_cases hi : i = 1
  · subst hi
    conv_rhs => rw [Polynomial.coeff_X_one]
    rw [← map_one v.toRes]; congr 1
    exact Subtype.ext Polynomial.coeff_X_one
  · conv_rhs => rw [Polynomial.coeff_X, if_neg (Ne.symm hi)]
    rw [v.toRes_eq_zero_iff]
    change (0 : WithTop ℤ) < v.val (Polynomial.X.coeff i)
    rw [Polynomial.coeff_X, if_neg (Ne.symm hi), v.val_zero]; exact WithTop.coe_lt_top 0

lemma polyToRes_add (p q : K[X]) (hp : (0 : WithTop ℤ) ≤ v.polyVal p) (hq : (0 : WithTop ℤ) ≤ v.polyVal q) :
    v.polyToRes (p + q) (le_trans (le_min hp hq) (v.polyVal_add_ge p q)) =
      v.polyToRes p hp + v.polyToRes q hq := by
  ext i
  rw [Polynomial.coeff_add, v.coeff_polyToRes, v.coeff_polyToRes, v.coeff_polyToRes, ← map_add]
  rfl

lemma polyToRes_mul (p q : K[X]) (hp : (0 : WithTop ℤ) ≤ v.polyVal p) (hq : (0 : WithTop ℤ) ≤ v.polyVal q) :
    v.polyToRes (p * q) (by rw [v.polyVal_mul]; exact add_nonneg hp hq) =
      v.polyToRes p hp * v.polyToRes q hq := by
  ext k
  rw [Polynomial.coeff_mul, v.coeff_polyToRes]
  have h1 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, (v.polyToRes p hp).coeff x.1 * (v.polyToRes q hq).coeff x.2 =
      v.toRes (∑ x ∈ Finset.HasAntidiagonal.antidiagonal k,
        (⟨p.coeff x.1, le_trans hp (v.polyVal_le_coeff p x.1)⟩ : v.intRing) *
        ⟨q.coeff x.2, le_trans hq (v.polyVal_le_coeff q x.2)⟩) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, v.coeff_polyToRes, v.coeff_polyToRes]
  rw [h1]; congr 1; apply Subtype.ext
  simp [Polynomial.coeff_mul]

/-- Canonical ring homomorphism from `(v.gaussDVal).ResField` to `RatFunc v.ResField`. -/
def gaussResHom : v.gaussDVal.ResField →+* RatFunc v.ResField :=
  let π := Classical.choose v.exists_one
  have hπ : v.val π = (1 : ℤ) := Classical.choose_spec v.exists_one
  have hπne : π ≠ 0 := fun h => by rw [h, v.val_zero] at hπ; exact WithTop.top_ne_coe hπ
  have hπZ : v.valZ π = 1 := WithTop.coe_injective (by rw [v.coe_valZ hπne, hπ])
  let raw : v.gaussDVal.intRing → RatFunc v.ResField := fun x =>
    let k := v.polyValZ x.1.denom
    let s : K[X] := Polynomial.C (π ^ (-k))
    have hs : v.polyVal s = (-k : ℤ) := by
      rw [v.polyVal_C, ← v.coe_valZ (zpow_ne_zero _ hπne), v.valZ_zpow hπne, hπZ]; simp
    have hden0 : v.polyVal (s * x.1.denom) = (0 : ℤ) := by
      rw [v.polyVal_mul, hs, ← v.coe_polyValZ (RatFunc.denom_ne_zero x.1)]; rw [← WithTop.coe_add]; simp [k]
    have hnum_ge : (0 : WithTop ℤ) ≤ v.polyVal (s * x.1.num) := by
      by_cases hx0 : x.1 = 0
      · rw [hx0, RatFunc.num_zero, mul_zero, v.polyVal_zero]; exact le_top
      · have hnum_ne : x.1.num ≠ 0 := fun h => hx0 (by rw [← RatFunc.num_div_denom x.1, h, map_zero, zero_div])
        have hxge : (0 : WithTop ℤ) ≤ v.gaussDVal.val x.1 := x.2
        change (0 : WithTop ℤ) ≤ (if x.1 = 0 then ⊤ else ((v.polyValZ x.1.num - k : ℤ) : WithTop ℤ)) at hxge
        simp only [hx0, ↓reduceIte, ← WithTop.coe_zero, WithTop.coe_le_coe] at hxge
        rw [v.polyVal_mul, hs, ← v.coe_polyValZ hnum_ne, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe]
        omega
    algebraMap (v.ResField)[X] (RatFunc v.ResField) (v.polyToRes (s * x.1.num) hnum_ge) /
      algebraMap (v.ResField)[X] (RatFunc v.ResField) (v.polyToRes (s * x.1.denom) (by rw [hden0]; exact le_rfl))
  have hraw_eq : ∀ (x : v.gaussDVal.intRing) (p q : K[X]) (hp : (0 : WithTop ℤ) ≤ v.polyVal p)
      (hq : v.polyVal q = (0 : ℤ))
      (heq : x.1 * algebraMap K[X] (RatFunc K) q = algebraMap K[X] (RatFunc K) p),
      raw x = algebraMap (v.ResField)[X] (RatFunc v.ResField) (v.polyToRes p hp) /
        algebraMap (v.ResField)[X] (RatFunc v.ResField) (v.polyToRes q (by rw [hq]; exact le_rfl)) := by
    intro x p q hp hq heq
    dsimp only [raw]
    set k := v.polyValZ x.1.denom
    set s : K[X] := Polynomial.C (π ^ (-k))
    have hs : v.polyVal s = (-k : ℤ) := by
      rw [v.polyVal_C, ← v.coe_valZ (zpow_ne_zero _ hπne), v.valZ_zpow hπne, hπZ]; simp
    have hden0 : v.polyVal (s * x.1.denom) = (0 : ℤ) := by
      rw [v.polyVal_mul, hs, ← v.coe_polyValZ (RatFunc.denom_ne_zero x.1)]; rw [← WithTop.coe_add]; simp [k]
    have hnum_ge : (0 : WithTop ℤ) ≤ v.polyVal (s * x.1.num) := by
      by_cases hx0 : x.1 = 0
      · rw [hx0, RatFunc.num_zero, mul_zero, v.polyVal_zero]; exact le_top
      · have hnum_ne : x.1.num ≠ 0 := fun h => hx0 (by rw [← RatFunc.num_div_denom x.1, h, map_zero, zero_div])
        have hxge : (0 : WithTop ℤ) ≤ v.gaussDVal.val x.1 := x.2
        change (0 : WithTop ℤ) ≤ (if x.1 = 0 then ⊤ else ((v.polyValZ x.1.num - k : ℤ) : WithTop ℤ)) at hxge
        simp only [hx0, ↓reduceIte, ← WithTop.coe_zero, WithTop.coe_le_coe] at hxge
        rw [v.polyVal_mul, hs, ← v.coe_polyValZ hnum_ne, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe]
        omega
    have hq_bar : v.polyToRes q (by rw [hq]; exact le_rfl) ≠ 0 := by
      rw [ne_eq, v.polyToRes_eq_zero_iff, hq]; exact lt_irrefl _
    have hden_bar : v.polyToRes (s * x.1.denom) (by rw [hden0]; exact le_rfl) ≠ 0 := by
      rw [ne_eq, v.polyToRes_eq_zero_iff, hden0]; exact lt_irrefl _
    have hq_alg : algebraMap (v.ResField)[X] (RatFunc v.ResField) (v.polyToRes q (by rw [hq]; exact le_rfl)) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hq_bar
    have hden_alg : algebraMap (v.ResField)[X] (RatFunc v.ResField)
        (v.polyToRes (s * x.1.denom) (by rw [hden0]; exact le_rfl)) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hden_bar
    rw [div_eq_div_iff hden_alg hq_alg, ← map_mul, ← map_mul]
    congr 1
    rw [← v.polyToRes_mul, ← v.polyToRes_mul]
    have hpoly_eq : (s * x.1.num) * q = p * (s * x.1.denom) := by
      apply IsFractionRing.injective K[X] (RatFunc K)
      simp only [map_mul, ratFunc_num_eq, ← heq]; ring
    congr 1
  let homRing : v.gaussDVal.intRing →+* RatFunc v.ResField :=
    { toFun := raw
      map_one' := by
        rw [hraw_eq 1 1 1 (by rw [← Polynomial.C_1, v.polyVal_C, v.val_one]; exact le_rfl)
          (by rw [← Polynomial.C_1, v.polyVal_C, v.val_one]) (by simp)]
        simp [v.polyToRes_one]
      map_zero' := by
        change raw 0 = 0
        rw [hraw_eq 0 0 1 (by rw [v.polyVal_zero]; exact le_top)
          (by rw [← Polynomial.C_1, v.polyVal_C, v.val_one]) (by simp)]
        have h0 : v.polyToRes 0 (by rw [v.polyVal_zero]; exact le_top) = 0 := by
          rw [v.polyToRes_eq_zero_iff, v.polyVal_zero]; exact WithTop.coe_lt_top 0
        rw [h0, map_zero, zero_div]
      map_add' := fun x y => by
        set kx := v.polyValZ x.1.denom
        set ky := v.polyValZ y.1.denom
        set sx := Polynomial.C (π ^ (-kx))
        set sy := Polynomial.C (π ^ (-ky))
        have hsx : v.polyVal sx = (-kx : ℤ) := by
          rw [v.polyVal_C, ← v.coe_valZ (zpow_ne_zero _ hπne), v.valZ_zpow hπne, hπZ]; simp
        have hsy : v.polyVal sy = (-ky : ℤ) := by
          rw [v.polyVal_C, ← v.coe_valZ (zpow_ne_zero _ hπne), v.valZ_zpow hπne, hπZ]; simp
        have hqx : v.polyVal (sx * x.1.denom) = (0 : ℤ) := by
          rw [v.polyVal_mul, hsx, ← v.coe_polyValZ (RatFunc.denom_ne_zero x.1), ← WithTop.coe_add]; simp [kx]
        have hqy : v.polyVal (sy * y.1.denom) = (0 : ℤ) := by
          rw [v.polyVal_mul, hsy, ← v.coe_polyValZ (RatFunc.denom_ne_zero y.1), ← WithTop.coe_add]; simp [ky]
        have hpx : (0 : WithTop ℤ) ≤ v.polyVal (sx * x.1.num) := by
          by_cases hx0 : x.1 = 0
          · rw [hx0, RatFunc.num_zero, mul_zero, v.polyVal_zero]; exact le_top
          · have hnx : x.1.num ≠ 0 := fun h => hx0 (by rw [← RatFunc.num_div_denom x.1, h, map_zero, zero_div])
            have hxge : (0 : WithTop ℤ) ≤ v.gaussDVal.val x.1 := x.2
            change (0 : WithTop ℤ) ≤ (if x.1 = 0 then ⊤ else ((v.polyValZ x.1.num - kx : ℤ) : WithTop ℤ)) at hxge
            simp only [hx0, ↓reduceIte, ← WithTop.coe_zero, WithTop.coe_le_coe] at hxge
            rw [v.polyVal_mul, hsx, ← v.coe_polyValZ hnx, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe]; omega
        have hpy : (0 : WithTop ℤ) ≤ v.polyVal (sy * y.1.num) := by
          by_cases hy0 : y.1 = 0
          · rw [hy0, RatFunc.num_zero, mul_zero, v.polyVal_zero]; exact le_top
          · have hny : y.1.num ≠ 0 := fun h => hy0 (by rw [← RatFunc.num_div_denom y.1, h, map_zero, zero_div])
            have hyge : (0 : WithTop ℤ) ≤ v.gaussDVal.val y.1 := y.2
            change (0 : WithTop ℤ) ≤ (if y.1 = 0 then ⊤ else ((v.polyValZ y.1.num - ky : ℤ) : WithTop ℤ)) at hyge
            simp only [hy0, ↓reduceIte, ← WithTop.coe_zero, WithTop.coe_le_coe] at hyge
            rw [v.polyVal_mul, hsy, ← v.coe_polyValZ hny, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe]; omega
        have hrel_add : (x + y).1 * algebraMap K[X] (RatFunc K) ((sx * x.1.denom) * (sy * y.1.denom)) =
            algebraMap K[X] (RatFunc K) ((sx * x.1.num) * (sy * y.1.denom) + (sy * y.1.num) * (sx * x.1.denom)) := by
          change (x.1 + y.1) * _ = _
          simp only [map_add, map_mul, ratFunc_num_eq]; ring
        have hqxy : v.polyVal ((sx * x.1.denom) * (sy * y.1.denom)) = (0 : ℤ) := by
          rw [v.polyVal_mul, hqx, hqy]; rfl
        have hpxy : (0 : WithTop ℤ) ≤ v.polyVal ((sx * x.1.num) * (sy * y.1.denom) + (sy * y.1.num) * (sx * x.1.denom)) := by
          refine le_trans (le_min ?_ ?_) (v.polyVal_add_ge _ _)
          · rw [v.polyVal_mul, hqy, WithTop.coe_zero, add_zero]; exact hpx
          · rw [v.polyVal_mul, hqx, WithTop.coe_zero, add_zero]; exact hpy
        rw [hraw_eq (x + y) _ _ hpxy hqxy hrel_add]
        have hqx_ne : algebraMap (v.ResField)[X] (RatFunc v.ResField)
            (v.polyToRes (sx * x.1.denom) (by rw [hqx]; exact le_rfl)) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
            (by rw [ne_eq, v.polyToRes_eq_zero_iff, hqx]; exact lt_irrefl _)
        have hqy_ne : algebraMap (v.ResField)[X] (RatFunc v.ResField)
            (v.polyToRes (sy * y.1.denom) (by rw [hqy]; exact le_rfl)) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
            (by rw [ne_eq, v.polyToRes_eq_zero_iff, hqy]; exact lt_irrefl _)
        have hnum_eq : v.polyToRes ((sx * x.1.num) * (sy * y.1.denom) + (sy * y.1.num) * (sx * x.1.denom)) hpxy =
            v.polyToRes (sx * x.1.num) hpx * v.polyToRes (sy * y.1.denom) (by rw [hqy]; exact le_rfl) +
            v.polyToRes (sy * y.1.num) hpy * v.polyToRes (sx * x.1.denom) (by rw [hqx]; exact le_rfl) := by
          rw [v.polyToRes_add _ _ (by rw [v.polyVal_mul, hqy, WithTop.coe_zero, add_zero]; exact hpx)
            (by rw [v.polyVal_mul, hqx, WithTop.coe_zero, add_zero]; exact hpy),
            v.polyToRes_mul (sx * x.1.num) (sy * y.1.denom) hpx (by rw [hqy]; exact le_rfl),
            v.polyToRes_mul (sy * y.1.num) (sx * x.1.denom) hpy (by rw [hqx]; exact le_rfl)]
        have hden_eq : v.polyToRes ((sx * x.1.denom) * (sy * y.1.denom)) (by rw [hqxy]; exact le_rfl) =
            v.polyToRes (sx * x.1.denom) (by rw [hqx]; exact le_rfl) *
            v.polyToRes (sy * y.1.denom) (by rw [hqy]; exact le_rfl) := v.polyToRes_mul _ _ _ _
        rw [hnum_eq, hden_eq, map_add, map_mul, map_mul, map_mul]
        have hx_raw : raw x = algebraMap (v.ResField)[X] (RatFunc v.ResField) (v.polyToRes (sx * x.1.num) hpx) /
            algebraMap (v.ResField)[X] (RatFunc v.ResField) (v.polyToRes (sx * x.1.denom) (by rw [hqx]; exact le_rfl)) := rfl
        have hy_raw : raw y = algebraMap (v.ResField)[X] (RatFunc v.ResField) (v.polyToRes (sy * y.1.num) hpy) /
            algebraMap (v.ResField)[X] (RatFunc v.ResField) (v.polyToRes (sy * y.1.denom) (by rw [hqy]; exact le_rfl)) := rfl
        rw [hx_raw, hy_raw]
        field_simp [hqx_ne, hqy_ne]
      map_mul' := fun x y => by
        set kx := v.polyValZ x.1.denom
        set ky := v.polyValZ y.1.denom
        set sx := Polynomial.C (π ^ (-kx))
        set sy := Polynomial.C (π ^ (-ky))
        have hsx : v.polyVal sx = (-kx : ℤ) := by
          rw [v.polyVal_C, ← v.coe_valZ (zpow_ne_zero _ hπne), v.valZ_zpow hπne, hπZ]; simp
        have hsy : v.polyVal sy = (-ky : ℤ) := by
          rw [v.polyVal_C, ← v.coe_valZ (zpow_ne_zero _ hπne), v.valZ_zpow hπne, hπZ]; simp
        have hqx : v.polyVal (sx * x.1.denom) = (0 : ℤ) := by
          rw [v.polyVal_mul, hsx, ← v.coe_polyValZ (RatFunc.denom_ne_zero x.1), ← WithTop.coe_add]; simp [kx]
        have hqy : v.polyVal (sy * y.1.denom) = (0 : ℤ) := by
          rw [v.polyVal_mul, hsy, ← v.coe_polyValZ (RatFunc.denom_ne_zero y.1), ← WithTop.coe_add]; simp [ky]
        have hpx : (0 : WithTop ℤ) ≤ v.polyVal (sx * x.1.num) := by
          by_cases hx0 : x.1 = 0
          · rw [hx0, RatFunc.num_zero, mul_zero, v.polyVal_zero]; exact le_top
          · have hnx : x.1.num ≠ 0 := fun h => hx0 (by rw [← RatFunc.num_div_denom x.1, h, map_zero, zero_div])
            have hxge : (0 : WithTop ℤ) ≤ v.gaussDVal.val x.1 := x.2
            change (0 : WithTop ℤ) ≤ (if x.1 = 0 then ⊤ else ((v.polyValZ x.1.num - kx : ℤ) : WithTop ℤ)) at hxge
            simp only [hx0, ↓reduceIte, ← WithTop.coe_zero, WithTop.coe_le_coe] at hxge
            rw [v.polyVal_mul, hsx, ← v.coe_polyValZ hnx, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe]; omega
        have hpy : (0 : WithTop ℤ) ≤ v.polyVal (sy * y.1.num) := by
          by_cases hy0 : y.1 = 0
          · rw [hy0, RatFunc.num_zero, mul_zero, v.polyVal_zero]; exact le_top
          · have hny : y.1.num ≠ 0 := fun h => hy0 (by rw [← RatFunc.num_div_denom y.1, h, map_zero, zero_div])
            have hyge : (0 : WithTop ℤ) ≤ v.gaussDVal.val y.1 := y.2
            change (0 : WithTop ℤ) ≤ (if y.1 = 0 then ⊤ else ((v.polyValZ y.1.num - ky : ℤ) : WithTop ℤ)) at hyge
            simp only [hy0, ↓reduceIte, ← WithTop.coe_zero, WithTop.coe_le_coe] at hyge
            rw [v.polyVal_mul, hsy, ← v.coe_polyValZ hny, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe]; omega
        have hrel_mul : (x * y).1 * algebraMap K[X] (RatFunc K) ((sx * x.1.denom) * (sy * y.1.denom)) =
            algebraMap K[X] (RatFunc K) ((sx * x.1.num) * (sy * y.1.num)) := by
          change (x.1 * y.1) * _ = _
          simp only [map_mul, ratFunc_num_eq]; ring
        have hqxy : v.polyVal ((sx * x.1.denom) * (sy * y.1.denom)) = (0 : ℤ) := by
          rw [v.polyVal_mul, hqx, hqy]; rfl
        have hpxy : (0 : WithTop ℤ) ≤ v.polyVal ((sx * x.1.num) * (sy * y.1.num)) := by
          rw [v.polyVal_mul]; exact add_nonneg hpx hpy
        rw [hraw_eq (x * y) _ _ hpxy hqxy hrel_mul,
          v.polyToRes_mul (sx * x.1.num) (sy * y.1.num) hpx hpy,
          v.polyToRes_mul (sx * x.1.denom) (sy * y.1.denom) (by rw [hqx]; exact le_rfl) (by rw [hqy]; exact le_rfl),
          map_mul, map_mul, mul_div_mul_comm] }
  Ideal.Quotient.lift v.gaussDVal.maxIdeal homRing (fun x hx => by
    change raw x = 0
    dsimp only [raw]
    set k := v.polyValZ x.1.denom
    set s : K[X] := Polynomial.C (π ^ (-k))
    have hs : v.polyVal s = (-k : ℤ) := by
      rw [v.polyVal_C, ← v.coe_valZ (zpow_ne_zero _ hπne), v.valZ_zpow hπne, hπZ]; simp
    have hnum_pos : (0 : WithTop ℤ) < v.polyVal (s * x.1.num) := by
      by_cases hx0 : x.1 = 0
      · rw [hx0, RatFunc.num_zero, mul_zero, v.polyVal_zero]; exact WithTop.coe_lt_top 0
      · have hnx : x.1.num ≠ 0 := fun h => hx0 (by rw [← RatFunc.num_div_denom x.1, h, map_zero, zero_div])
        have hxgt : (0 : WithTop ℤ) < v.gaussDVal.val x.1 := hx
        change (0 : WithTop ℤ) < (if x.1 = 0 then ⊤ else ((v.polyValZ x.1.num - k : ℤ) : WithTop ℤ)) at hxgt
        simp only [hx0, ↓reduceIte, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hxgt
        rw [v.polyVal_mul, hs, ← v.coe_polyValZ hnx, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_lt_coe]; omega
    have hzero : v.polyToRes (s * x.1.num) (le_of_lt hnum_pos) = 0 :=
      (v.polyToRes_eq_zero_iff _ _).mpr hnum_pos
    rw [hzero, map_zero, zero_div])

lemma gaussResHom_resMap (c : v.ResField) :
    v.gaussResHom (v.resMap RatFunc.C v.gaussDVal v.gaussDVal_C c) = RatFunc.C c := by
  obtain ⟨⟨a, ha⟩, rfl⟩ := toRes_surjective _ c
  rw [resMap_toRes]
  change (v.gaussResHom (v.gaussDVal.toRes ⟨RatFunc.C a, _⟩)) = RatFunc.C (v.toRes ⟨a, ha⟩)
  unfold gaussResHom
  simp only [toRes, Ideal.Quotient.lift_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have hnum : (RatFunc.C a).num = Polynomial.C a := by
    rw [← RatFunc.algebraMap_C, RatFunc.num_algebraMap]
  have hden : (RatFunc.C a).denom = 1 := by
    rw [← RatFunc.algebraMap_C, RatFunc.denom_algebraMap]
  have h1 : v.polyValZ (1 : K[X]) = 0 := by
    rw [← Polynomial.C_1, v.polyValZ_C one_ne_zero, v.valZ_one]
  simp only [hnum, hden, h1, neg_zero, zpow_zero, Polynomial.C_1, one_mul]
  have hp1 := v.polyToRes_one
  rw [v.polyToRes_C a ha, hp1, map_one, div_one, RatFunc.algebraMap_C]; rfl

lemma gaussResHom_X :
    v.gaussResHom (v.gaussDVal.toRes ⟨RatFunc.X, by change (0 : WithTop ℤ) ≤ _; rw [v.gaussDVal_X]; exact le_rfl⟩) = RatFunc.X := by
  unfold gaussResHom
  simp only [toRes, Ideal.Quotient.lift_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have hnum : (RatFunc.X : RatFunc K).num = Polynomial.X := by
    rw [← RatFunc.algebraMap_X, RatFunc.num_algebraMap]
  have hden : (RatFunc.X : RatFunc K).denom = 1 := by
    rw [← RatFunc.algebraMap_X, RatFunc.denom_algebraMap]
  have h1 : v.polyValZ (1 : K[X]) = 0 := by
    rw [← Polynomial.C_1, v.polyValZ_C one_ne_zero, v.valZ_one]
  simp only [hnum, hden, h1, neg_zero, zpow_zero, Polynomial.C_1, one_mul]
  have hp1 := v.polyToRes_one
  rw [v.polyToRes_X, hp1, map_one, div_one, RatFunc.algebraMap_X]

/-- In `RatFunc F`, if `z^2 = C c`, then `z = C d` for some `d : F`. -/
lemma ratFunc_eq_C_of_sq_eq_C {F : Type*} [Field F] {z : RatFunc F} {c : F}
    (h : z ^ 2 = RatFunc.C c) : ∃ d : F, z = RatFunc.C d := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  have hnum_ne : z.num ≠ 0 := fun h0 => hz (by rw [← RatFunc.num_div_denom z, h0, map_zero, zero_div])
  have hden_ne : z.denom ≠ 0 := RatFunc.denom_ne_zero z
  have hrel : z.num ^ 2 = Polynomial.C c * z.denom ^ 2 := by
    apply IsFractionRing.injective F[X] (RatFunc F)
    simp only [map_pow, map_mul, RatFunc.algebraMap_C, ratFunc_num_eq, mul_pow, h]
  have hcop : IsCoprime z.num z.denom := RatFunc.isCoprime_num_denom z
  have hdvd : z.denom ∣ z.num ^ 2 := ⟨Polynomial.C c * z.denom, by rw [hrel]; ring⟩
  have hunit : IsUnit z.denom := by
    have hcop2 : IsCoprime (z.num ^ 2) z.denom := hcop.pow_left
    obtain ⟨s, t, hst⟩ := hcop2
    obtain ⟨w, hw⟩ := hdvd
    exact isUnit_of_dvd_one ⟨s * w + t, by rw [← hst, hw]; ring⟩
  have hden_deg : z.denom.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
  have hc_ne : c ≠ 0 := fun hc0 => by
    rw [hc0, map_zero, zero_mul] at hrel; exact pow_ne_zero 2 hnum_ne hrel
  have hnum_deg : z.num.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hrel
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_C_mul hc_ne, Polynomial.natDegree_pow, hden_deg] at hdeg
    omega
  obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp hnum_deg
  obtain ⟨b, hb⟩ := Polynomial.natDegree_eq_zero.mp hden_deg
  refine ⟨a / b, ?_⟩
  rw [← RatFunc.num_div_denom z, ← ha, ← hb, RatFunc.algebraMap_C, RatFunc.algebraMap_C, map_div₀]

lemma gaussDVal_goodExt : v.GoodExt RatFunc.C := by
  refine ⟨v.gaussDVal, v.gaussDVal_C, fun z ⟨c, hc⟩ => ?_⟩
  have hsq : (v.gaussResHom z) ^ 2 = RatFunc.C c := by
    rw [← map_pow, ← hc, v.gaussResHom_resMap]
  obtain ⟨d, hd⟩ := ratFunc_eq_C_of_sq_eq_C hsq
  refine ⟨d, ?_⟩
  apply v.gaussResHom.injective
  rw [v.gaussResHom_resMap, hd]

end GaussVal

section InertVal

variable {F L : Type*} [Field F] [Field L] (v : DVal F) (ι : F →+* L)

/-- Inert quadratic extension of a `DVal`: `y^2 = ι u` with `v(u) = 0` and `¬ v.IsResSq u`. -/
def inertDVal {u : F} {y : L} (hu : v.val u = (0 : ℤ)) (hnsq : ¬ v.IsResSq u)
    (hy2 : y ^ 2 = ι u) (hgen : ∀ z : L, ∃ p q : F, z = ι p + ι q * y) :
    DVal L := by
  have hlin : ∀ p q : F, ι p + ι q * y = 0 → p = 0 ∧ q = 0 := by
    intro p q h0
    by_cases hq : q = 0
    · subst hq; simp only [map_zero, zero_mul, add_zero] at h0
      exact ⟨ι.injective (by simpa using h0), rfl⟩
    · exfalso
      have hy_eq : y = ι (-p / q) := by
        have hq' : ι q ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hq
        rw [map_div₀, map_neg]
        apply mul_left_cancel₀ hq'
        have : ι q * y = -ι p := eq_neg_of_add_eq_zero_right h0
        rw [this]; field_simp [hq']
      have hu_eq : u = (-p / q) ^ 2 := by
        apply ι.injective; rw [map_pow, ← hy_eq, hy2]
      have hr0 : v.val (-p / q) = (0 : ℤ) := by
        have hrne : -p / q ≠ 0 := fun h => by
          rw [h, zero_pow two_ne_zero] at hu_eq
          rw [hu_eq, v.val_zero] at hu; exact WithTop.top_ne_coe hu
        have h1 : v.valZ u = v.valZ ((-p / q) ^ 2) := congrArg v.valZ hu_eq
        have huZ : v.valZ u = 0 := WithTop.coe_injective (by
          rw [v.coe_valZ (fun h => by rw [h, v.val_zero] at hu; exact WithTop.top_ne_coe hu), hu])
        rw [v.valZ_pow hrne 2, huZ] at h1
        have hrZ : v.valZ (-p / q) = 0 := by omega
        rw [← v.coe_valZ hrne, hrZ]
      apply hnsq
      refine ⟨by rw [hu]; exact le_rfl, v.toRes ⟨-p / q, by change (0 : WithTop ℤ) ≤ _; rw [hr0]; exact le_rfl⟩, ?_⟩
      rw [← map_pow]; congr 1; exact Subtype.ext hu_eq.symm
  -- Strong triangle inequality for p^2 - q^2 * u: v(p^2 - q^2 * u) = 2 * min(v(p), v(q))!
  have hnorm : ∀ p q : F, v.val (p ^ 2 - q ^ 2 * u) = min (v.val p) (v.val q) + min (v.val p) (v.val q) := by
    intro p q
    by_cases hp : p = 0
    · subst hp; rw [zero_pow two_ne_zero, zero_sub, v.val_neg, v.val_mul, sq, v.val_mul, hu, WithTop.coe_zero, add_zero, v.val_zero, min_eq_right le_top]
    by_cases hq : q = 0
    · subst hq; rw [zero_pow two_ne_zero, zero_mul, sub_zero, sq, v.val_mul, v.val_zero, min_eq_left le_top]
    have hvp : v.val (p ^ 2) = v.val p + v.val p := by rw [sq, v.val_mul]
    have hvq : v.val (q ^ 2 * u) = v.val q + v.val q := by rw [v.val_mul, sq, v.val_mul, hu, WithTop.coe_zero, add_zero]
    rcases lt_trichotomy (v.val p) (v.val q) with hlt | heq | hgt
    · have hlt2 : v.val (p ^ 2) < v.val (q ^ 2 * u) := by
        rw [hvp, hvq]
        exact WithTop.add_lt_add hlt hlt
      rw [sub_eq_add_neg, v.val_add_eq_left (by rwa [v.val_neg]), hvp, min_eq_left (le_of_lt hlt)]
    · rw [heq, min_self]
      apply le_antisymm
      · by_contra hgt2; push Not at hgt2
        -- v(p^2 - q^2 u) > 2 v(q) => v((p/q)^2 - u) > 0 => IsResSq u, contradiction!
        have hpq_val : v.val (p / q) = (0 : ℤ) := by
          rw [← v.coe_valZ (div_ne_zero hp hq), v.valZ_div hp hq]
          have hZ : v.valZ p = v.valZ q := WithTop.coe_injective (by rw [v.coe_valZ hp, v.coe_valZ hq, heq])
          simp [hZ]
        have herr : (0 : WithTop ℤ) < v.val ((p / q) ^ 2 - u) := by
          have h1 : (p / q) ^ 2 - u = (p ^ 2 - q ^ 2 * u) / q ^ 2 := by field_simp [hq]
          rw [h1]
          by_cases h0 : p ^ 2 - q ^ 2 * u = 0
          · rw [h0, zero_div, v.val_zero]; exact WithTop.coe_lt_top 0
          · rw [v.val_pos_iff (div_ne_zero h0 (pow_ne_zero 2 hq)),
              v.valZ_div h0 (pow_ne_zero 2 hq), v.valZ_pow hq 2]
            rw [← v.coe_valZ hq, ← v.coe_valZ h0, ← WithTop.coe_add, WithTop.coe_lt_coe] at hgt2
            omega
        apply hnsq
        refine ⟨by rw [hu]; exact le_rfl, v.toRes ⟨p / q, by change (0 : WithTop ℤ) ≤ _; rw [hpq_val]; exact le_rfl⟩, ?_⟩
        rw [← sub_eq_zero, ← map_pow, ← map_sub, v.toRes_eq_zero_iff]
        exact herr
      · have h1 := v.val_sub_ge (p ^ 2) (q ^ 2 * u)
        rwa [hvp, hvq, heq, min_self] at h1
    · have hgt2 : v.val (q ^ 2 * u) < v.val (p ^ 2) := by
        rw [hvp, hvq]
        exact WithTop.add_lt_add hgt hgt
      rw [sub_eq_add_neg, v.val_add_eq_right (by rwa [v.val_neg]), v.val_neg, hvq, min_eq_right (le_of_lt hgt)]
  -- Coordinates of z ∈ L are unique
  let cP (z : L) : F := (Classical.choose (hgen z))
  let cQ (z : L) : F := (Classical.choose (Classical.choose_spec (hgen z)))
  have hcoord : ∀ z : L, z = ι (cP z) + ι (cQ z) * y := fun z =>
    Classical.choose_spec (Classical.choose_spec (hgen z))
  have huniq : ∀ {z : L} {p q : F}, z = ι p + ι q * y → cP z = p ∧ cQ z = q := by
    intro z p q hz
    have h0 : ι (cP z - p) + ι (cQ z - q) * y = 0 := by
      rw [map_sub, map_sub]
      linear_combination -(hcoord z) + hz
    have ⟨h1, h2⟩ := hlin _ _ h0
    exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩
  refine
    { val := fun z => min (v.val (cP z)) (v.val (cQ z))
      val_zero := by
        have ⟨h1, h2⟩ := huniq (z := 0) (p := 0) (q := 0) (by simp)
        simp [h1, h2, v.val_zero]
      val_eq_top := fun z => by
        simp only [min_eq_top, v.val_eq_top]
        constructor
        · rintro ⟨hp, hq⟩; rw [hcoord z, hp, hq]; simp
        · rintro rfl; exact huniq (z := 0) (p := 0) (q := 0) (by simp)
      val_mul := fun z1 z2 => by
        set p1 := cP z1; set q1 := cQ z1
        set p2 := cP z2; set q2 := cQ z2
        have hmul_eq : z1 * z2 = ι (p1 * p2 + q1 * q2 * u) + ι (p1 * q2 + q1 * p2) * y := by
          rw [hcoord z1, hcoord z2]
          simp only [map_add, map_mul]
          linear_combination (ι q1 * ι q2) * hy2
        have ⟨hP, hQ⟩ := huniq hmul_eq
        rw [hP, hQ]
        -- Use multiplicativity of norm N(z) = p^2 - q^2 u:
        -- 2 * val(z1 * z2) = v(N(z1 * z2)) = v(N(z1) * N(z2)) = 2 * val(z1) + 2 * val(z2)!
        have hN_mul : (p1 * p2 + q1 * q2 * u) ^ 2 - (p1 * q2 + q1 * p2) ^ 2 * u =
            (p1 ^ 2 - q1 ^ 2 * u) * (p2 ^ 2 - q2 ^ 2 * u) := by ring
        have h2 := congrArg v.val hN_mul
        rw [v.val_mul, hnorm, hnorm, hnorm] at h2
        -- Cancel `x + x = (a + a) + (b + b)` in `WithTop ℤ`!
        cases hA : min (v.val (p1 * p2 + q1 * q2 * u)) (v.val (p1 * q2 + q1 * p2)) with
        | top =>
          rw [hA] at h2
          cases hB : min (v.val p1) (v.val q1) with
          | top => simp
          | coe b =>
            cases hC : min (v.val p2) (v.val q2) with
            | top => simp
            | coe c => rw [hB, hC] at h2; exact absurd h2 (by simp [← WithTop.coe_add])
        | coe a =>
          cases hB : min (v.val p1) (v.val q1) with
          | top => rw [hA, hB] at h2; exact absurd h2 (by simp [← WithTop.coe_add])
          | coe b =>
            cases hC : min (v.val p2) (v.val q2) with
            | top => rw [hA, hB, hC] at h2; exact absurd h2 (by simp [← WithTop.coe_add])
            | coe c =>
              rw [hA, hB, hC] at h2
              simp only [← WithTop.coe_add, WithTop.coe_eq_coe] at h2 ⊢
              omega
      val_add_ge := fun z1 z2 => by
        have hadd_eq : z1 + z2 = ι (cP z1 + cP z2) + ι (cQ z1 + cQ z2) * y := by
          conv_lhs => rw [hcoord z1, hcoord z2]
          simp only [map_add]; ring
        have ⟨hP, hQ⟩ := huniq hadd_eq
        rw [hP, hQ]
        exact le_min
          (le_trans (min_le_min (min_le_left _ _) (min_le_left _ _)) (v.val_add_ge _ _))
          (le_trans (min_le_min (min_le_right _ _) (min_le_right _ _)) (v.val_add_ge _ _))
      exists_one := by
        obtain ⟨π, hπ⟩ := v.exists_one
        refine ⟨ι π, ?_⟩
        have ⟨hP, hQ⟩ := huniq (z := ι π) (p := π) (q := 0) (by simp)
        rw [hP, hQ, v.val_zero, min_eq_left le_top, hπ] }

lemma inertDVal_apply {u : F} {y : L} (hu : v.val u = (0 : ℤ)) (hnsq : ¬ v.IsResSq u)
    (hy2 : y ^ 2 = ι u) (hgen : ∀ z : L, ∃ p q : F, z = ι p + ι q * y) (p q : F) :
    (v.inertDVal ι hu hnsq hy2 hgen).val (ι p + ι q * y) = min (v.val p) (v.val q) := by
  -- Prove uniqueness of coords inside inertDVal
  have hlin : ∀ a b : F, ι a + ι b * y = 0 → a = 0 ∧ b = 0 := by
    intro a b h0
    by_cases hb : b = 0
    · subst hb; simp only [map_zero, zero_mul, add_zero] at h0
      exact ⟨ι.injective (by simpa using h0), rfl⟩
    · exfalso
      have hy_eq : y = ι (-a / b) := by
        have hb' : ι b ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hb
        rw [map_div₀, map_neg]; apply mul_left_cancel₀ hb'
        have : ι b * y = -ι a := eq_neg_of_add_eq_zero_right h0
        rw [this]; field_simp [hb']
      have hu_eq : u = (-a / b) ^ 2 := by apply ι.injective; rw [map_pow, ← hy_eq, hy2]
      have hr0 : v.val (-a / b) = (0 : ℤ) := by
        have hrne : -a / b ≠ 0 := fun h => by
          rw [h, zero_pow two_ne_zero] at hu_eq; rw [hu_eq, v.val_zero] at hu; exact WithTop.top_ne_coe hu
        have huZ : v.valZ u = 0 := WithTop.coe_injective (by
          rw [v.coe_valZ (fun h => by rw [h, v.val_zero] at hu; exact WithTop.top_ne_coe hu), hu])
        have h1 : v.valZ u = v.valZ ((-a / b) ^ 2) := congrArg v.valZ hu_eq
        rw [v.valZ_pow hrne 2, huZ] at h1
        rw [← v.coe_valZ hrne]; exact congrArg ((↑) : ℤ → WithTop ℤ) (by omega)
      apply hnsq
      refine ⟨by rw [hu]; exact le_rfl, v.toRes ⟨-a / b, by change (0 : WithTop ℤ) ≤ _; rw [hr0]; exact le_rfl⟩, ?_⟩
      rw [← map_pow]; congr 1; exact Subtype.ext hu_eq.symm
  dsimp only [inertDVal]
  set p' := Classical.choose (hgen (ι p + ι q * y))
  set q' := Classical.choose (Classical.choose_spec (hgen (ι p + ι q * y)))
  have hspec : ι p + ι q * y = ι p' + ι q' * y :=
    Classical.choose_spec (Classical.choose_spec (hgen (ι p + ι q * y)))
  have h0 : ι (p' - p) + ι (q' - q) * y = 0 := by
    rw [map_sub, map_sub]; linear_combination -hspec
  have ⟨h1, h2⟩ := hlin _ _ h0
  change min (v.val p') (v.val q') = min (v.val p) (v.val q)
  rw [sub_eq_zero.mp h1, sub_eq_zero.mp h2]

lemma inertDVal_extends {u : F} {y : L} (hu : v.val u = (0 : ℤ)) (hnsq : ¬ v.IsResSq u)
    (hy2 : y ^ 2 = ι u) (hgen : ∀ z : L, ∃ p q : F, z = ι p + ι q * y) (a : F) :
    (v.inertDVal ι hu hnsq hy2 hgen).val (ι a) = v.val a := by
  have h := v.inertDVal_apply ι hu hnsq hy2 hgen a 0
  simpa [v.val_zero] using h

end InertVal

section NewtonVal

variable {F L : Type*} [Field F] [Field L] (v : DVal F) (ι : F →+* L)

/-- Newton iteration sequence `r 0 = 1, r (k+1) = (r k + u / r k) / 2`. -/
def newtonSeq (u : F) : ℕ → F
  | 0 => 1
  | k + 1 => (newtonSeq u k + u / newtonSeq u k) / 2

lemma newtonSeq_props (h2 : v.val (2 : F) = (0 : ℤ)) {u : F}
    (hu : (0 : WithTop ℤ) < v.val (u - 1)) :
    ∀ k : ℕ, ((1 : ℤ) : WithTop ℤ) ≤ v.val (newtonSeq u k - 1) ∧
      v.val (newtonSeq u k) = (0 : ℤ) ∧
      ((2 ^ k : ℤ) : WithTop ℤ) ≤ v.val (newtonSeq u k ^ 2 - u) := by
  have h2ne : (2 : F) ≠ 0 := fun h => by rw [h, v.val_zero] at h2; exact WithTop.top_ne_coe h2
  intro k
  induction k with
  | zero =>
    simp only [newtonSeq, sub_self, v.val_zero, le_top, v.val_one, one_pow, pow_zero, true_and]
    rw [show (1 : F) - u = -(u - 1) by ring, v.val_neg]
    cases h : v.val (u - 1) with
    | top => exact le_top
    | coe z =>
      rw [h, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hu
      exact WithTop.coe_le_coe.mpr (by omega)
  | succ k ih =>
    obtain ⟨hr1, hr0, hsq⟩ := ih
    have hrne : newtonSeq u k ≠ 0 := fun h => by rw [h, v.val_zero] at hr0; exact WithTop.top_ne_coe hr0
    have hdiff_eq : newtonSeq u (k + 1) - newtonSeq u k = -(newtonSeq u k ^ 2 - u) / (2 * newtonSeq u k) := by
      simp only [newtonSeq]; field_simp [h2ne, hrne]; ring
    have hsq_eq : newtonSeq u (k + 1) ^ 2 - u = ((newtonSeq u k ^ 2 - u) / (2 * newtonSeq u k)) ^ 2 := by
      simp only [newtonSeq]; field_simp [h2ne, hrne]; ring
    have h2r_val : v.val (2 * newtonSeq u k) = (0 : ℤ) := by
      rw [v.val_mul, h2, hr0, WithTop.coe_zero, add_zero]
    have hdiv_val : ∀ a : F, v.val (a / (2 * newtonSeq u k)) = v.val a := fun a => by
      have h1 := v.val_mul (a / (2 * newtonSeq u k)) (2 * newtonSeq u k)
      rw [div_mul_cancel₀ _ (mul_ne_zero h2ne hrne), h2r_val, WithTop.coe_zero, add_zero] at h1
      exact h1.symm
    have hdiff_ge : ((2 ^ k : ℤ) : WithTop ℤ) ≤ v.val (newtonSeq u (k + 1) - newtonSeq u k) := by
      rw [hdiff_eq, hdiv_val, v.val_neg]; exact hsq
    have h1_le_2k : ((1 : ℤ) : WithTop ℤ) ≤ ((2 ^ k : ℤ) : WithTop ℤ) :=
      WithTop.coe_le_coe.mpr (by exact_mod_cast Nat.one_le_two_pow)
    have hr1' : ((1 : ℤ) : WithTop ℤ) ≤ v.val (newtonSeq u (k + 1) - 1) := by
      rw [show newtonSeq u (k + 1) - 1 = (newtonSeq u (k + 1) - newtonSeq u k) + (newtonSeq u k - 1) by ring]
      exact le_trans (le_min (le_trans h1_le_2k hdiff_ge) hr1) (v.val_add_ge _ _)
    have hr0' : v.val (newtonSeq u (k + 1)) = (0 : ℤ) := by
      rw [show newtonSeq u (k + 1) = 1 + (newtonSeq u (k + 1) - 1) by ring]
      rw [v.val_add_eq_left, v.val_one]
      rw [v.val_one]; exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hr1'
    have hsq' : ((2 ^ (k + 1) : ℤ) : WithTop ℤ) ≤ v.val (newtonSeq u (k + 1) ^ 2 - u) := by
      rw [hsq_eq, sq, v.val_mul, hdiv_val]
      have hadd := add_le_add hsq hsq
      rw [← WithTop.coe_add] at hadd
      exact le_trans (WithTop.coe_le_coe.mpr (by ring_nf; omega)) hadd
    exact ⟨hr1', hr0', hsq'⟩

lemma newtonSeq_cauchy (h2 : v.val (2 : F) = (0 : ℤ)) {u : F}
    (hu : (0 : WithTop ℤ) < v.val (u - 1)) {k m : ℕ} (hkm : k ≤ m) :
    ((2 ^ k : ℤ) : WithTop ℤ) ≤ v.val (newtonSeq u m - newtonSeq u k) := by
  have h2ne : (2 : F) ≠ 0 := fun h => by rw [h, v.val_zero] at h2; exact WithTop.top_ne_coe h2
  induction m, hkm using Nat.le_induction with
  | base => rw [sub_self, v.val_zero]; exact le_top
  | succ m hkm ih =>
    rw [show newtonSeq u (m + 1) - newtonSeq u k =
      (newtonSeq u (m + 1) - newtonSeq u m) + (newtonSeq u m - newtonSeq u k) by ring]
    obtain ⟨_, hr0, hsq⟩ := v.newtonSeq_props h2 hu m
    have hrne : newtonSeq u m ≠ 0 := fun h => by rw [h, v.val_zero] at hr0; exact WithTop.top_ne_coe hr0
    have hdiff_eq : newtonSeq u (m + 1) - newtonSeq u m = -(newtonSeq u m ^ 2 - u) / (2 * newtonSeq u m) := by
      simp only [newtonSeq]; field_simp [h2ne, hrne]; ring
    have h2r_val : v.val (2 * newtonSeq u m) = (0 : ℤ) := by rw [v.val_mul, h2, hr0, WithTop.coe_zero, add_zero]
    have hstep : ((2 ^ k : ℤ) : WithTop ℤ) ≤ v.val (newtonSeq u (m + 1) - newtonSeq u m) := by
      rw [hdiff_eq]
      have h1 := v.val_mul (-(newtonSeq u m ^ 2 - u) / (2 * newtonSeq u m)) (2 * newtonSeq u m)
      rw [div_mul_cancel₀ _ (mul_ne_zero h2ne hrne), h2r_val, WithTop.coe_zero, add_zero, v.val_neg] at h1
      rw [← h1]
      refine le_trans (WithTop.coe_le_coe.mpr ?_) hsq
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hkm
    exact le_trans (le_min hstep ih) (v.val_add_ge _ _)

/-- Stabilization of `v(p + q * r_k)` for `(p, q)` when `y^2 = u`, `y ∉ F`, `v(u - 1) > 0`. -/
lemma newtonSeq_stabilizes (h2 : v.val (2 : F) = (0 : ℤ)) {u : F}
    (hu : (0 : WithTop ℤ) < v.val (u - 1)) {p q : F} (hN : p ^ 2 - q ^ 2 * u ≠ 0) :
    ∃ (z : ℤ) (K0 : ℕ), ∀ k ≥ K0, v.val (p + q * newtonSeq u k) = (z : WithTop ℤ) := by
  by_cases hq : q = 0
  · subst hq
    have hp : p ≠ 0 := fun h => hN (by simp [h])
    exact ⟨v.valZ p, 0, fun k _ => by simp [v.coe_valZ hp]⟩
  -- Choose K0 large enough
  let M : ℤ := if p = 0 then v.valZ q else min (v.valZ p) (v.valZ q)
  have hM_le : ∀ k, (M : WithTop ℤ) ≤ v.val (p - q * newtonSeq u k) := fun k => by
    have hr0 := (v.newtonSeq_props h2 hu k).2.1
    have hvq : v.val (q * newtonSeq u k) = v.val q := by rw [v.val_mul, hr0, WithTop.coe_zero, add_zero]
    refine le_trans ?_ (v.val_sub_ge p (q * newtonSeq u k))
    rw [hvq]
    by_cases hp : p = 0
    · simp only [M, hp, ↓reduceIte, v.val_zero, min_eq_right le_top, ← v.coe_valZ hq]; exact le_rfl
    · simp only [M, hp, ↓reduceIte, ← v.coe_valZ hp, ← v.coe_valZ hq, WithTop.coe_min]; exact le_rfl
  let B : ℤ := max (v.valZ (p ^ 2 - q ^ 2 * u) - 2 * v.valZ q) (v.valZ (p ^ 2 - q ^ 2 * u) - M - v.valZ q) + 1
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℕ, B ≤ (2 ^ K0 : ℤ) := by
    refine ⟨Int.toNat (max B 0), ?_⟩
    have h1 : (Int.toNat (max B 0) : ℤ) ≤ (2 ^ Int.toNat (max B 0) : ℤ) := by
      exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self)
    omega
  have hval_lt : ∀ k ≥ K0, v.val (p + q * newtonSeq u k) < v.val q + ((2 ^ K0 : ℤ) : WithTop ℤ) := by
    intro k hk
    have hpow : (2 ^ K0 : ℤ) ≤ (2 ^ k : ℤ) := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hk
    have hsq := (v.newtonSeq_props h2 hu k).2.2
    have hdiff : v.val (p ^ 2 - q ^ 2 * u) < v.val (q ^ 2 * (u - newtonSeq u k ^ 2)) := by
      rw [← v.coe_valZ hN, v.val_mul, ← v.coe_valZ (pow_ne_zero 2 hq), v.valZ_pow hq 2,
        show u - newtonSeq u k ^ 2 = -(newtonSeq u k ^ 2 - u) by ring, v.val_neg]
      refine lt_of_lt_of_le ?_ (add_le_add le_rfl hsq)
      rw [← WithTop.coe_add, WithTop.coe_lt_coe]
      omega
    have hprod : v.val ((p + q * newtonSeq u k) * (p - q * newtonSeq u k)) = v.val (p ^ 2 - q ^ 2 * u) := by
      rw [show (p + q * newtonSeq u k) * (p - q * newtonSeq u k) =
        (p ^ 2 - q ^ 2 * u) + q ^ 2 * (u - newtonSeq u k ^ 2) by ring]
      exact v.val_add_eq_left hdiff
    have hprod_ne : (p + q * newtonSeq u k) * (p - q * newtonSeq u k) ≠ 0 := fun h => by
      rw [h, v.val_zero] at hprod; exact v.val_ne_top hN hprod.symm
    have hpq_ne : p + q * newtonSeq u k ≠ 0 := left_ne_zero_of_mul hprod_ne
    have hpmq_ne : p - q * newtonSeq u k ≠ 0 := right_ne_zero_of_mul hprod_ne
    have hM' : M ≤ v.valZ (p - q * newtonSeq u k) := by
      have h1 := hM_le k; rw [← v.coe_valZ hpmq_ne, WithTop.coe_le_coe] at h1; exact h1
    have hsumZ : v.valZ (p + q * newtonSeq u k) + v.valZ (p - q * newtonSeq u k) = v.valZ (p ^ 2 - q ^ 2 * u) := by
      apply WithTop.coe_injective
      rw [WithTop.coe_add, v.coe_valZ hpq_ne, v.coe_valZ hpmq_ne, ← v.val_mul, hprod, v.coe_valZ hN]
    rw [← v.coe_valZ hpq_ne, ← v.coe_valZ hq, ← WithTop.coe_add, WithTop.coe_lt_coe]
    omega
  have hK0_lt := hval_lt K0 le_rfl
  have hK0_ne : p + q * newtonSeq u K0 ≠ 0 := fun h => by
    rw [h, v.val_zero] at hK0_lt; exact not_top_lt hK0_lt
  refine ⟨v.valZ (p + q * newtonSeq u K0), K0, fun k hk => ?_⟩
  rw [v.coe_valZ hK0_ne]
  rw [show p + q * newtonSeq u k = (p + q * newtonSeq u K0) + q * (newtonSeq u k - newtonSeq u K0) by ring]
  apply v.val_add_eq_left
  refine lt_of_lt_of_le hK0_lt ?_
  rw [v.val_mul]
  exact add_le_add le_rfl (v.newtonSeq_cauchy h2 hu hk)

/-- Henselian/Newton extension of `v : DVal F` to `L = F(y)` with `y^2 = u`, `v(u - 1) > 0`, `v(2) = 0`, `y ∉ F`. -/
def newtonDVal (h2 : v.val (2 : F) = (0 : ℤ)) {u : F} {y : L}
    (hu : (0 : WithTop ℤ) < v.val (u - 1))
    (hy2 : y ^ 2 = ι u)
    (hgen : ∀ z : L, ∃ p q : F, z = ι p + ι q * y)
    (hlin : ∀ p q : F, ι p + ι q * y = 0 → p = 0 ∧ q = 0) :
    DVal L := by
  let cP (z : L) : F := Classical.choose (hgen z)
  let cQ (z : L) : F := Classical.choose (Classical.choose_spec (hgen z))
  have hcoord : ∀ z : L, z = ι (cP z) + ι (cQ z) * y := fun z =>
    Classical.choose_spec (Classical.choose_spec (hgen z))
  have huniq : ∀ {z : L} {p q : F}, z = ι p + ι q * y → cP z = p ∧ cQ z = q := by
    intro z p q hz
    have h0 : ι (cP z - p) + ι (cQ z - q) * y = 0 := by
      rw [map_sub, map_sub]; linear_combination -(hcoord z) + hz
    have ⟨h1, h2'⟩ := hlin _ _ h0
    exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2'⟩
  have hnorm_ne : ∀ z : L, z ≠ 0 → cP z ^ 2 - cQ z ^ 2 * u ≠ 0 := by
    intro z hz h0
    have hprod : (ι (cP z) + ι (cQ z) * y) * (ι (cP z) - ι (cQ z) * y) = 0 := by
      have : (ι (cP z) + ι (cQ z) * y) * (ι (cP z) - ι (cQ z) * y) = ι (cP z ^ 2 - cQ z ^ 2 * u) := by
        simp only [map_sub, map_pow, map_mul]; linear_combination -(ι (cQ z) ^ 2) * hy2
      rw [this, h0, map_zero]
    rcases mul_eq_zero.mp hprod with h1 | h2'
    · exact hz (by rw [hcoord z, h1])
    · have h2'' : ι (cP z) + ι (-cQ z) * y = 0 := by rw [map_neg]; linear_combination h2'
      have ⟨hp0, hq0⟩ := hlin _ _ h2''
      exact hz (by rw [hcoord z, hp0, neg_eq_zero.mp hq0]; simp)
  let wval : L → WithTop ℤ := fun z =>
    if hz : z = 0 then ⊤
    else ((Classical.choose (v.newtonSeq_stabilizes h2 hu (hnorm_ne z hz)) : ℤ) : WithTop ℤ)
  have hwval_spec : ∀ z : L, ∃ K0 : ℕ, ∀ k ≥ K0, v.val (cP z + cQ z * newtonSeq u k) = wval z := by
    intro z
    by_cases hz : z = 0
    · subst hz
      have ⟨h1, h2'⟩ := huniq (z := 0) (p := 0) (q := 0) (by simp)
      refine ⟨0, fun k _ => ?_⟩
      simp [wval, h1, h2', v.val_zero]
    · simp only [wval, hz, ↓reduceDIte]
      exact Classical.choose_spec (v.newtonSeq_stabilizes h2 hu (hnorm_ne z hz))
  have hwval_unique : ∀ (z : L) (w : WithTop ℤ), (∃ K0, ∀ k ≥ K0, v.val (cP z + cQ z * newtonSeq u k) = w) →
      wval z = w := by
    rintro z w ⟨K1, hK1⟩
    obtain ⟨K0, hK0⟩ := hwval_spec z
    rw [← hK0 (max K0 K1) (le_max_left _ _), hK1 (max K0 K1) (le_max_right _ _)]
  refine
    { val := wval
      val_zero := by simp [wval]
      val_eq_top := fun z => by
        by_cases hz : z = 0 <;> simp [wval, hz]
      val_mul := fun z1 z2 => by
        by_cases hz1 : z1 = 0
        · subst hz1; simp [wval]
        by_cases hz2 : z2 = 0
        · subst hz2; simp [wval]
        obtain ⟨K1, hK1⟩ := hwval_spec z1
        obtain ⟨K2, hK2⟩ := hwval_spec z2
        set p1 := cP z1; set q1 := cQ z1
        set p2 := cP z2; set q2 := cQ z2
        have hmul_eq : z1 * z2 = ι (p1 * p2 + q1 * q2 * u) + ι (p1 * q2 + q1 * p2) * y := by
          rw [hcoord z1, hcoord z2]; simp only [map_add, map_mul]
          linear_combination (ι q1 * ι q2) * hy2
        have ⟨hP, hQ⟩ := huniq hmul_eq
        apply hwval_unique (z1 * z2) (wval z1 + wval z2)
        -- Pick K3 large enough that v(q1 * q2 * (u - r_k^2)) > wval z1 + wval z2
        have hw1_ne : wval z1 ≠ ⊤ := by simp [wval, hz1]
        have hw2_ne : wval z2 ≠ ⊤ := by simp [wval, hz2]
        obtain ⟨a1, ha1⟩ := WithTop.ne_top_iff_exists.mp hw1_ne
        obtain ⟨a2, ha2⟩ := WithTop.ne_top_iff_exists.mp hw2_ne
        let B : ℤ := a1 + a2 - v.valZ (q1 * q2) + 1
        obtain ⟨K3, hK3⟩ : ∃ K3 : ℕ, B ≤ (2 ^ K3 : ℤ) := by
          refine ⟨Int.toNat (max B 0), ?_⟩
          have h1 : (Int.toNat (max B 0) : ℤ) ≤ (2 ^ Int.toNat (max B 0) : ℤ) := by
            exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
          omega
        refine ⟨max (max K1 K2) K3, fun k hk => ?_⟩
        rw [hP, hQ]
        have hk1 : K1 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
        have hk2 : K2 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
        have hk3 : K3 ≤ k := le_trans (le_max_right _ _) hk
        rw [show (p1 * p2 + q1 * q2 * u) + (p1 * q2 + q1 * p2) * newtonSeq u k =
          (p1 + q1 * newtonSeq u k) * (p2 + q2 * newtonSeq u k) +
          (q1 * q2) * (u - newtonSeq u k ^ 2) by ring]
        rw [v.val_add_eq_left, v.val_mul, hK1 k hk1, hK2 k hk2]
        rw [v.val_mul, hK1 k hk1, hK2 k hk2, ← ha1, ← ha2]
        by_cases hqq : q1 * q2 = 0
        · rw [hqq, zero_mul, v.val_zero, ← WithTop.coe_add]; exact WithTop.coe_lt_top _
        · rw [v.val_mul, ← v.coe_valZ hqq, show u - newtonSeq u k ^ 2 = -(newtonSeq u k ^ 2 - u) by ring, v.val_neg]
          refine lt_of_lt_of_le ?_ (add_le_add le_rfl (v.newtonSeq_props h2 hu k).2.2)
          rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe]
          have hpow : (2 ^ K3 : ℤ) ≤ (2 ^ k : ℤ) := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hk3
          omega
      val_add_ge := fun z1 z2 => by
        obtain ⟨K1, hK1⟩ := hwval_spec z1
        obtain ⟨K2, hK2⟩ := hwval_spec z2
        obtain ⟨K3, hK3⟩ := hwval_spec (z1 + z2)
        let k := max (max K1 K2) K3
        have hadd_eq : z1 + z2 = ι (cP z1 + cP z2) + ι (cQ z1 + cQ z2) * y := by
          conv_lhs => rw [hcoord z1, hcoord z2]
          simp only [map_add]; ring
        have ⟨hP, hQ⟩ := huniq hadd_eq
        have h1 := hK1 k (le_trans (le_max_left _ _) (le_max_left _ _))
        have h2' := hK2 k (le_trans (le_max_right _ _) (le_max_left _ _))
        have h3 := hK3 k (le_max_right _ _)
        rw [← h1, ← h2', ← h3, hP, hQ]
        rw [show (cP z1 + cP z2) + (cQ z1 + cQ z2) * newtonSeq u k =
          (cP z1 + cQ z1 * newtonSeq u k) + (cP z2 + cQ z2 * newtonSeq u k) by ring]
        exact v.val_add_ge _ _
      exists_one := by
        obtain ⟨π, hπ⟩ := v.exists_one
        refine ⟨ι π, ?_⟩
        apply hwval_unique (ι π) (1 : ℤ)
        have ⟨hP, hQ⟩ := huniq (z := ι π) (p := π) (q := 0) (by simp)
        refine ⟨0, fun k _ => ?_⟩
        simp [hP, hQ, hπ] }

lemma newtonDVal_extends (h2 : v.val (2 : F) = (0 : ℤ)) {u : F} {y : L}
    (hu : (0 : WithTop ℤ) < v.val (u - 1))
    (hy2 : y ^ 2 = ι u)
    (hgen : ∀ z : L, ∃ p q : F, z = ι p + ι q * y)
    (hlin : ∀ p q : F, ι p + ι q * y = 0 → p = 0 ∧ q = 0) (a : F) :
    (v.newtonDVal ι h2 hu hy2 hgen hlin).val (ι a) = v.val a := by
  by_cases ha : a = 0
  · subst ha; rw [map_zero, DVal.val_zero, v.val_zero]
  have hne : ι a ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr ha
  dsimp only [newtonDVal]
  simp only [hne, ↓reduceDIte]
  set p' := Classical.choose (hgen (ι a))
  set q' := Classical.choose (Classical.choose_spec (hgen (ι a)))
  have hspec : ι a = ι p' + ι q' * y := Classical.choose_spec (Classical.choose_spec (hgen (ι a)))
  have h0 : ι (p' - a) + ι q' * y = 0 := by rw [map_sub]; linear_combination -hspec
  have ⟨h1, h2'⟩ := hlin _ _ h0
  have hp' : p' = a := sub_eq_zero.mp h1
  have hnorm_ne : p' ^ 2 - q' ^ 2 * u ≠ 0 := by rw [hp', h2']; simp [ha]
  obtain ⟨K0, hK0⟩ := Classical.choose_spec (v.newtonSeq_stabilizes h2 hu hnorm_ne)
  have hK := hK0 K0 le_rfl
  have hval : v.val (p' + q' * newtonSeq u K0) = v.val a := by rw [hp', h2', zero_mul, add_zero]
  rw [← hval, hK]

lemma newtonDVal_resMap_surjective (h2 : v.val (2 : F) = (0 : ℤ)) {u : F} {y : L}
    (hu : (0 : WithTop ℤ) < v.val (u - 1))
    (hy2 : y ^ 2 = ι u)
    (hgen : ∀ z : L, ∃ p q : F, z = ι p + ι q * y)
    (hlin : ∀ p q : F, ι p + ι q * y = 0 → p = 0 ∧ q = 0) :
    Function.Surjective (v.resMap ι (v.newtonDVal ι h2 hu hy2 hgen hlin)
      (v.newtonDVal_extends ι h2 hu hy2 hgen hlin)) := by
  let w := v.newtonDVal ι h2 hu hy2 hgen hlin
  intro r
  obtain ⟨⟨z, hz⟩, rfl⟩ := toRes_surjective _ r
  obtain ⟨p, q, hz_eq⟩ := hgen z
  by_cases hq : q = 0
  · subst hq; simp only [map_zero, zero_mul, add_zero] at hz_eq
    have hp_ge : (0 : WithTop ℤ) ≤ v.val p := by
      rw [← v.newtonDVal_extends ι h2 hu hy2 hgen hlin p, ← hz_eq]; exact hz
    refine ⟨v.toRes ⟨p, hp_ge⟩, ?_⟩
    rw [resMap_toRes]; congr 1; exact Subtype.ext hz_eq.symm
  -- Pick k such that v(q) + 2^k > 0
  obtain ⟨k, hk⟩ : ∃ k : ℕ, -v.valZ q + 1 ≤ (2 ^ k : ℤ) := by
    refine ⟨Int.toNat (max (-v.valZ q + 1) 0), ?_⟩
    have h1 : (Int.toNat (max (-v.valZ q + 1) 0) : ℤ) ≤ (2 ^ Int.toNat (max (-v.valZ q + 1) 0) : ℤ) := by
      exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
    omega
  let a : F := p + q * newtonSeq u k
  -- Show w.val (z - ι a) > 0!
  have hdiff_pos : (0 : WithTop ℤ) < w.val (z - ι a) := by
    by_cases hdiff0 : z - ι a = 0
    · rw [hdiff0, w.val_zero]; exact WithTop.coe_lt_top 0
    · dsimp only [w, newtonDVal]
      simp only [hdiff0, ↓reduceDIte]
      set p' := Classical.choose (hgen (z - ι a))
      set q' := Classical.choose (Classical.choose_spec (hgen (z - ι a)))
      have hspec : z - ι a = ι p' + ι q' * y := Classical.choose_spec (Classical.choose_spec (hgen (z - ι a)))
      have hdiff_eq : z - ι a = ι (-(q * newtonSeq u k)) + ι q * y := by
        rw [hz_eq]; simp only [a, map_add, map_mul, map_neg]; ring
      have h0 : ι (p' - -(q * newtonSeq u k)) + ι (q' - q) * y = 0 := by
        rw [map_sub, map_sub]; linear_combination -hspec + hdiff_eq
      have ⟨h1, h2'⟩ := hlin _ _ h0
      have hp' : p' = -(q * newtonSeq u k) := sub_eq_zero.mp h1
      have hq' : q' = q := sub_eq_zero.mp h2'
      have hnorm_ne : p' ^ 2 - q' ^ 2 * u ≠ 0 := by
        intro hN
        have hprod : (ι p' + ι q' * y) * (ι p' - ι q' * y) = 0 := by
          have : (ι p' + ι q' * y) * (ι p' - ι q' * y) = ι (p' ^ 2 - q' ^ 2 * u) := by
            simp only [map_sub, map_pow, map_mul]; linear_combination -(ι q' ^ 2) * hy2
          rw [this, hN, map_zero]
        rcases mul_eq_zero.mp hprod with hA | hB
        · exact hdiff0 (by rw [hspec, hA])
        · have ⟨_, hq0⟩ := hlin p' (-q') (by rw [map_neg]; linear_combination hB)
          exact hq (by rw [← hq']; exact neg_eq_zero.mp hq0)
      obtain ⟨K0, hK0⟩ := Classical.choose_spec (v.newtonSeq_stabilizes h2 hu hnorm_ne)
      have hm := hK0 (max K0 k) (le_max_left _ _)
      rw [← hm, hp', hq', show -(q * newtonSeq u k) + q * newtonSeq u (max K0 k) =
        q * (newtonSeq u (max K0 k) - newtonSeq u k) by ring, v.val_mul, ← v.coe_valZ hq]
      refine lt_of_lt_of_le ?_ (add_le_add le_rfl (v.newtonSeq_cauchy h2 hu (le_max_right K0 k)))
      rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_lt_coe]; omega
  have ha_ge : (0 : WithTop ℤ) ≤ v.val a := by
    rw [← v.newtonDVal_extends ι h2 hu hy2 hgen hlin a]
    have h1 : ι a = z - (z - ι a) := by ring
    rw [h1]
    exact le_trans (le_min hz (le_of_lt hdiff_pos)) (w.val_sub_ge _ _)
  refine ⟨v.toRes ⟨a, ha_ge⟩, ?_⟩
  rw [resMap_toRes]
  symm
  rw [← sub_eq_zero, ← map_sub, w.toRes_eq_zero_iff]
  exact hdiff_pos

end NewtonVal

/-- Helper: in `RatFunc F` (`2 ≠ 0`), `a0 * X^2 + b0` (`a0, b0 ≠ 0`) is not a square,
and `s^2 * (a0 * X^2 + b0) = C c` forces `s = 0`. -/
lemma ratFunc_quad_not_sq_mul {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {a0 b0 : F} (ha0 : a0 ≠ 0) (hb0 : b0 ≠ 0) (s : RatFunc F) (c : F)
    (h : s ^ 2 * (RatFunc.C a0 * RatFunc.X ^ 2 + RatFunc.C b0) = RatFunc.C c) : s = 0 := by
  by_contra hs
  have hnum_ne : s.num ≠ 0 := fun h0 => hs (by rw [← RatFunc.num_div_denom s, h0, map_zero, zero_div])
  have hden_ne : s.denom ≠ 0 := RatFunc.denom_ne_zero s
  have hrel : s.num ^ 2 * (Polynomial.C a0 * Polynomial.X ^ 2 + Polynomial.C b0) =
      Polynomial.C c * s.denom ^ 2 := by
    apply IsFractionRing.injective F[X] (RatFunc F)
    simp only [map_mul, map_pow, map_add, RatFunc.algebraMap_C, RatFunc.algebraMap_X, ratFunc_num_eq]
    linear_combination (algebraMap F[X] (RatFunc F) s.denom ^ 2) * h
  have hq_deg : (Polynomial.C a0 * Polynomial.X ^ 2 + Polynomial.C b0).natDegree = 2 := by
    have h1 : (Polynomial.C a0 * Polynomial.X ^ 2).natDegree = 2 := by
      rw [Polynomial.natDegree_C_mul ha0, Polynomial.natDegree_X_pow]
    have h2' : (Polynomial.C b0).natDegree < (Polynomial.C a0 * Polynomial.X ^ 2).natDegree := by
      rw [Polynomial.natDegree_C, h1]; omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h2', h1]
  have hq_ne : Polynomial.C a0 * Polynomial.X ^ 2 + Polynomial.C b0 ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hq_deg; omega
  have hc_ne : c ≠ 0 := fun hc0 => by
    rw [hc0, map_zero, zero_mul] at hrel
    exact mul_ne_zero (pow_ne_zero 2 hnum_ne) hq_ne hrel
  have hdvd : s.denom ^ 2 ∣ Polynomial.C a0 * Polynomial.X ^ 2 + Polynomial.C b0 := by
    have hcop : IsCoprime (s.num ^ 2) (s.denom ^ 2) := (RatFunc.isCoprime_num_denom s).pow
    exact hcop.symm.dvd_of_dvd_mul_left ⟨Polynomial.C c, by rw [hrel, mul_comm]⟩
  have hdeg_le : (s.denom ^ 2).natDegree ≤ 2 := by
    calc (s.denom ^ 2).natDegree ≤ (Polynomial.C a0 * Polynomial.X ^ 2 + Polynomial.C b0).natDegree := Polynomial.natDegree_le_of_dvd hdvd hq_ne
      _ = 2 := hq_deg
  rw [Polynomial.natDegree_pow] at hdeg_le
  have hdeg_eq := congrArg Polynomial.natDegree hrel
  rw [Polynomial.natDegree_mul (pow_ne_zero 2 hnum_ne) hq_ne, Polynomial.natDegree_pow, hq_deg,
    Polynomial.natDegree_C_mul hc_ne, Polynomial.natDegree_pow] at hdeg_eq
  have hden_deg : s.denom.natDegree = 1 := by omega
  obtain ⟨r, hr⟩ := hdvd
  have hr_ne : r ≠ 0 := fun h0 => hq_ne (by rw [hr, h0, mul_zero])
  have hr_deg : r.natDegree = 0 := by
    have hd := congrArg Polynomial.natDegree hr
    rw [hq_deg, Polynomial.natDegree_mul (pow_ne_zero 2 hden_ne) hr_ne,
      Polynomial.natDegree_pow, hden_deg] at hd
    omega
  obtain ⟨r0, hr0⟩ := Polynomial.natDegree_eq_zero.mp hr_deg
  have hr0_ne : r0 ≠ 0 := fun h0 => hr_ne (by rw [← hr0, h0, map_zero])
  -- s.denom has degree 1: s.denom = C d1 * X + C d0
  let d1 := s.denom.coeff 1
  let d0 := s.denom.coeff 0
  have hd_eq : s.denom = Polynomial.C d1 * Polynomial.X + Polynomial.C d0 := by
    ext i
    match i with
    | 0 => simp [d0]
    | 1 => simp [d1]
    | i + 2 =>
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : s.denom.natDegree < i + 2)]
      simp
  rw [hd_eq, ← hr0] at hr
  have hc2 := congrArg (fun p => p.coeff 2) hr
  have hc1 := congrArg (fun p => p.coeff 1) hr
  have hc0 := congrArg (fun p => p.coeff 0) hr
  have hexp : (Polynomial.C d1 * Polynomial.X + Polynomial.C d0) ^ 2 * Polynomial.C r0 =
      Polynomial.C (d1 ^ 2 * r0) * Polynomial.X ^ 2 + Polynomial.C (2 * d1 * d0 * r0) * Polynomial.X +
      Polynomial.C (d0 ^ 2 * r0) := by
    simp only [map_mul, map_pow, map_ofNat]; ring
  rw [hexp] at hc2 hc1 hc0
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_C, Nat.reduceEqDiff, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at hc2 hc1 hc0
  have hd1_ne : d1 ≠ 0 := fun h => ha0 (by rw [hc2, h]; ring)
  have hd0_ne : d0 ≠ 0 := fun h => hb0 (by rw [hc0, h]; ring)
  have : 2 * d1 * d0 * r0 = 0 := hc1.symm
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hd1_ne) hd0_ne) hr0_ne this

/-- Helper: in `RatFunc F`, `α * X + β` (`α ≠ 0`) is not a square, and `s^2 * (α * X + β) = C c` forces `s = 0`. -/
lemma ratFunc_lin_not_sq_mul {F : Type*} [Field F]
    {α β : F} (hα : α ≠ 0) (s : RatFunc F) (c : F)
    (h : s ^ 2 * (RatFunc.C α * RatFunc.X + RatFunc.C β) = RatFunc.C c) : s = 0 := by
  by_contra hs
  have hnum_ne : s.num ≠ 0 := fun h0 => hs (by rw [← RatFunc.num_div_denom s, h0, map_zero, zero_div])
  have hden_ne : s.denom ≠ 0 := RatFunc.denom_ne_zero s
  have hrel : s.num ^ 2 * (Polynomial.C α * Polynomial.X + Polynomial.C β) =
      Polynomial.C c * s.denom ^ 2 := by
    apply IsFractionRing.injective F[X] (RatFunc F)
    simp only [map_mul, map_pow, map_add, RatFunc.algebraMap_C, RatFunc.algebraMap_X, ratFunc_num_eq]
    linear_combination (algebraMap F[X] (RatFunc F) s.denom ^ 2) * h
  have hl_deg : (Polynomial.C α * Polynomial.X + Polynomial.C β).natDegree = 1 := by
    have h1 : (Polynomial.C α * Polynomial.X).natDegree = 1 := by
      rw [Polynomial.natDegree_C_mul hα, Polynomial.natDegree_X]
    have h2 : (Polynomial.C β).natDegree < (Polynomial.C α * Polynomial.X).natDegree := by
      rw [Polynomial.natDegree_C, h1]; omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h2, h1]
  have hl_ne : Polynomial.C α * Polynomial.X + Polynomial.C β ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hl_deg; omega
  have hc_ne : c ≠ 0 := fun hc0 => by
    rw [hc0, map_zero, zero_mul] at hrel
    exact mul_ne_zero (pow_ne_zero 2 hnum_ne) hl_ne hrel
  have hdeg_eq := congrArg Polynomial.natDegree hrel
  rw [Polynomial.natDegree_mul (pow_ne_zero 2 hnum_ne) hl_ne, Polynomial.natDegree_pow, hl_deg,
    Polynomial.natDegree_C_mul hc_ne, Polynomial.natDegree_pow] at hdeg_eq
  omega

/-- Helper: given `x` transcendental over `K` inside `L`, build `RatFunc K →+* L` with image `K(x)`. -/
def ratFuncEmb {K L : Type*} [Field K] [Field L] (f : K →+* L) {x : L}
    (htr : letI : Algebra K L := f.toAlgebra; Transcendental K x) :
    RatFunc K →+* L := by
  letI : Algebra K L := f.toAlgebra
  have hinj : Function.Injective (Polynomial.aeval (R := K) x).toRingHom := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0; exact htr ⟨p, hp0, hp⟩
  exact IsFractionRing.lift hinj

lemma ratFuncEmb_C {K L : Type*} [Field K] [Field L] (f : K →+* L) {x : L}
    (htr : let : Algebra K L := f.toAlgebra; Transcendental K x) (c : K) :
    ratFuncEmb f htr (RatFunc.C c) = f c := by
  let : Algebra K L := f.toAlgebra
  unfold ratFuncEmb
  rw [← RatFunc.algebraMap_C, IsFractionRing.lift_algebraMap]
  simp [Polynomial.aeval_C]; rfl

lemma ratFuncEmb_X {K L : Type*} [Field K] [Field L] (f : K →+* L) {x : L}
    (htr : let : Algebra K L := f.toAlgebra; Transcendental K x) :
    ratFuncEmb f htr RatFunc.X = x := by
  let : Algebra K L := f.toAlgebra
  unfold ratFuncEmb
  rw [← RatFunc.algebraMap_X, IsFractionRing.lift_algebraMap]
  simp

/-- Any element of `K(x, y)` with `y^2 ∈ K(x)` is of the form `p + q * y` with `p, q ∈ K(x)`. -/
lemma quad_gen_of_adjoin {K L : Type*} [Field K] [Field L] (f : K →+* L) {x y : L}
    (htr : let : Algebra K L := f.toAlgebra; Transcendental K x)
    (hy2 : ∃ u : RatFunc K, y ^ 2 = ratFuncEmb f htr u)
    (hadj : let : Algebra K L := f.toAlgebra; IntermediateField.adjoin K ({x, y} : Set L) = ⊤) :
    ∀ z : L, ∃ p q : RatFunc K, z = ratFuncEmb f htr p + ratFuncEmb f htr q * y := by
  let : Algebra K L := f.toAlgebra
  let ι := ratFuncEmb f htr
  obtain ⟨u, hu⟩ := hy2
  -- Show the set S = {ι p + ι q * y | p, q : RatFunc K} is an IntermediateField K L containing x and y
  let S : IntermediateField K L :=
    { carrier := {z : L | ∃ p q : RatFunc K, z = ι p + ι q * y}
      mul_mem' := by
        rintro _ _ ⟨p1, q1, rfl⟩ ⟨p2, q2, rfl⟩
        refine ⟨p1 * p2 + q1 * q2 * u, p1 * q2 + q1 * p2, ?_⟩
        simp only [map_add, map_mul]; linear_combination (ι q1 * ι q2) * hu
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨p1, q1, rfl⟩ ⟨p2, q2, rfl⟩
        exact ⟨p1 + p2, q1 + q2, by simp only [map_add]; ring⟩
      zero_mem' := ⟨0, 0, by simp⟩
      algebraMap_mem' := fun c => ⟨RatFunc.C c, 0, by simp [ι, ratFuncEmb_C]; rfl⟩
      inv_mem' := by
        rintro z ⟨p, q, rfl⟩
        by_cases h0 : ι p + ι q * y = 0
        · rw [h0, inv_zero]; exact ⟨0, 0, by simp⟩
        by_cases hconj : ι p - ι q * y = 0
        · -- Then y ∈ range ι, so ι p + ι q * y = ι (2 * p)
          have h2p : ι p + ι q * y = ι (2 * p) := by
            rw [map_mul, map_ofNat]; linear_combination -hconj
          refine ⟨(2 * p)⁻¹, 0, ?_⟩
          rw [h2p, map_inv₀, map_zero, zero_mul, add_zero]
        · have hN_ne : p ^ 2 - q ^ 2 * u ≠ 0 := by
            intro hN
            have hprod : (ι p + ι q * y) * (ι p - ι q * y) = 0 := by
              have : (ι p + ι q * y) * (ι p - ι q * y) = ι (p ^ 2 - q ^ 2 * u) := by
                simp only [map_sub, map_pow, map_mul]; linear_combination -(ι q ^ 2) * hu
              rw [this, hN, map_zero]
            exact mul_ne_zero h0 hconj hprod
          refine ⟨p / (p ^ 2 - q ^ 2 * u), -q / (p ^ 2 - q ^ 2 * u), ?_⟩
          have hιN : ι (p ^ 2 - q ^ 2 * u) = (ι p + ι q * y) * (ι p - ι q * y) := by
            simp only [map_sub, map_pow, map_mul]; linear_combination (ι q ^ 2) * hu
          simp only [map_div₀, map_neg, hιN]
          have hne_prod : (ι p + ι q * y) * (ι p - ι q * y) ≠ 0 := mul_ne_zero h0 hconj
          field_simp [h0, hconj, hne_prod]; ring }
  have hsub : IntermediateField.adjoin K ({x, y} : Set L) ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro z (rfl | rfl)
    · exact ⟨RatFunc.X, 0, by simp [ι, ratFuncEmb_X]⟩
    · exact ⟨0, 1, by simp⟩
  rw [hadj, top_le_iff] at hsub
  intro z
  have hz : z ∈ S := by rw [hsub]; trivial
  exact hz

/-- Transcendence is preserved under affine transformations `a * x + b` (`a ≠ 0`). -/
lemma transcendental_affine {K L : Type*} [Field K] [Field L] [Algebra K L]
    {x : L} (htr : Transcendental K x) {c d : K} (hc : c ≠ 0) :
    Transcendental K (algebraMap K L c * x + algebraMap K L d) := by
  intro halg
  apply htr
  have hx : x = algebraMap K L c⁻¹ * ((algebraMap K L c * x + algebraMap K L d) - algebraMap K L d) := by
    rw [add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  rw [hx]
  exact (isAlgebraic_algebraMap _).mul (halg.sub (isAlgebraic_algebraMap _))

/-- **Main Criterion (`GoodExt` from `¬ Ramified`)**:
If `v(2) = 0` and `¬ v.Ramified a b`, then the conic `y^2 = a x^2 + b` has `v.GoodExt f`. -/
theorem goodExt_of_not_ramified {K L : Type*} [Field K] [Field L] (v : DVal K)
    (h2 : v.val (2 : K) = (0 : ℤ))
    (f : K →+* L) {a b : K} {x y : L}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (heq : y ^ 2 = f a * x ^ 2 + f b)
    (htr : let : Algebra K L := f.toAlgebra; Transcendental K x)
    (hadj : let : Algebra K L := f.toAlgebra; IntermediateField.adjoin K ({x, y} : Set L) = ⊤)
    (hnram : ¬ v.Ramified a b) :
    v.GoodExt f := by
  let : Algebra K L := f.toAlgebra
  have h2neK : (2 : K) ≠ 0 := fun h => by rw [h, v.val_zero] at h2; exact WithTop.top_ne_coe h2
  have h2neR : (2 : v.ResField) ≠ 0 := by
    have h2ge : (0 : WithTop ℤ) ≤ v.val (2 : K) := by rw [h2]; exact le_rfl
    have h2eq : (2 : v.ResField) = v.toRes ⟨2, h2ge⟩ := by
      have : (2 : v.intRing) = ⟨2, h2ge⟩ := rfl
      rw [← this, map_ofNat]
    rw [h2eq, ne_eq, v.toRes_eq_zero_iff, h2]
    exact lt_irrefl _
  obtain ⟨π, hπ⟩ := v.exists_one
  have hπne : π ≠ 0 := fun h => by rw [h, v.val_zero] at hπ; exact WithTop.top_ne_coe hπ
  have hπZ : v.valZ π = 1 := WithTop.coe_injective (by rw [v.coe_valZ hπne, hπ])
  let ka := v.valZ a
  let kb := v.valZ b
  let a0 := a * π ^ (-ka)
  let b0 := b * π ^ (-kb)
  have ha0ne : a0 ≠ 0 := mul_ne_zero ha (zpow_ne_zero _ hπne)
  have hb0ne : b0 ≠ 0 := mul_ne_zero hb (zpow_ne_zero _ hπne)
  have ha0val : v.val a0 = (0 : ℤ) := by
    rw [← v.coe_valZ ha0ne, v.valZ_mul ha (zpow_ne_zero _ hπne), v.valZ_zpow hπne, hπZ]; simp [ka]
  have hb0val : v.val b0 = (0 : ℤ) := by
    rw [← v.coe_valZ hb0ne, v.valZ_mul hb (zpow_ne_zero _ hπne), v.valZ_zpow hπne, hπZ]; simp [kb]
  -- Helper for the Newton cases: if L = K(xVar)(yVar) with yVar^2 = u, v_G(u - 1) > 0, then v.GoodExt f
  have good_of_newton : ∀ (xVar yVar : L) (u : RatFunc K)
      (hXtr : Transcendental K xVar)
      (hXadj : IntermediateField.adjoin K ({xVar, yVar} : Set L) = ⊤)
      (hY2 : yVar ^ 2 = ratFuncEmb f hXtr u)
      (hu : (0 : WithTop ℤ) < v.gaussDVal.val (u - 1)),
      v.GoodExt f := by
    intro xVar yVar u hXtr hXadj hY2 hu
    let ι := ratFuncEmb f hXtr
    have hgen := quad_gen_of_adjoin f hXtr ⟨u, hY2⟩ hXadj
    have h2G : v.gaussDVal.val (2 : RatFunc K) = (0 : ℤ) := by
      have : (2 : RatFunc K) = RatFunc.C (2 : K) := (map_ofNat RatFunc.C 2).symm
      rw [this, v.gaussDVal_C, h2]
    by_cases hlin : ∀ p q : RatFunc K, ι p + ι q * yVar = 0 → p = 0 ∧ q = 0
    · let w := v.gaussDVal.newtonDVal ι h2G hu hY2 hgen hlin
      have hfw : ∀ c : K, w.val (f c) = v.val c := fun c => by
        rw [← ratFuncEmb_C f hXtr c]
        change w.val (ι (RatFunc.C c)) = v.val c
        rw [v.gaussDVal.newtonDVal_extends ι h2G hu hY2 hgen hlin, v.gaussDVal_C]
      refine ⟨w, hfw, fun z ⟨c, hc⟩ => ?_⟩
      -- ResMap from v.gaussDVal to w is surjective!
      have hsurj := v.gaussDVal.newtonDVal_resMap_surjective ι h2G hu hY2 hgen hlin
      obtain ⟨zG, hzG⟩ := hsurj z
      have hcomp : ∀ d : v.ResField,
          v.resMap f w hfw d =
          v.gaussDVal.resMap ι w (v.gaussDVal.newtonDVal_extends ι h2G hu hY2 hgen hlin)
            (v.resMap RatFunc.C v.gaussDVal v.gaussDVal_C d) := fun d => by
        obtain ⟨⟨r, hr⟩, rfl⟩ := toRes_surjective _ d
        rw [resMap_toRes, resMap_toRes, resMap_toRes]
        congr 1; apply Subtype.ext; exact (ratFuncEmb_C f hXtr r).symm
      have hsqG : zG ^ 2 = v.resMap RatFunc.C v.gaussDVal v.gaussDVal_C c := by
        apply (v.gaussDVal.resMap ι w (v.gaussDVal.newtonDVal_extends ι h2G hu hY2 hgen hlin)).injective
        rw [map_pow, hzG, ← hcomp c, hc]
      have hsqR : (v.gaussResHom zG) ^ 2 = RatFunc.C c := by
        rw [← map_pow, hsqG, v.gaussResHom_resMap]
      obtain ⟨d, hd⟩ := ratFunc_eq_C_of_sq_eq_C hsqR
      refine ⟨d, ?_⟩
      rw [hcomp d, ← hzG]
      congr 1
      apply v.gaussResHom.injective
      rw [v.gaussResHom_resMap, hd]
    · -- yVar ∈ range ι, so ι : RatFunc K ≃+* L!
      push Not at hlin
      obtain ⟨p0, q0, h0, hne⟩ := hlin
      have hq0 : q0 ≠ 0 := by
        intro hq0; subst hq0; simp only [map_zero, zero_mul, add_zero] at h0
        exact hne (ι.injective (by simpa using h0)) rfl
      have hY_in : yVar = ι (-p0 / q0) := by
        have hq0' : ι q0 ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hq0
        rw [map_div₀, map_neg]; apply mul_left_cancel₀ hq0'
        have : ι q0 * yVar = -ι p0 := eq_neg_of_add_eq_zero_right h0
        rw [this]; field_simp [hq0']
      have hsurj : Function.Surjective ι := fun z => by
        obtain ⟨p, q, rfl⟩ := hgen z
        exact ⟨p + q * (-p0 / q0), by rw [hY_in, map_add, map_mul]⟩
      let e : RatFunc K ≃+* L := RingEquiv.ofBijective ι ⟨ι.injective, hsurj⟩
      have hsq : e.toRingHom.comp RatFunc.C = f.comp (RingEquiv.refl K).toRingHom := by
        ext c; exact ratFuncEmb_C f hXtr c
      have hg := v.goodExt_of_square RatFunc.C f (RingEquiv.refl K) e hsq v.gaussDVal_goodExt
      have hveq : v.comap (RingEquiv.refl K).symm = v := by cases v; rfl
      rwa [hveq] at hg
  -- Helper for the Inert cases: if L = K(xVar)(yVar) with yVar^2 = u, v_G(u) = 0, and
  -- ∀ s c, s^2 * gaussResHom(ū) = C c → s = 0, then v.GoodExt f
  have good_of_inert : ∀ (xVar yVar : L) (u : RatFunc K)
      (hXtr : Transcendental K xVar)
      (hXadj : IntermediateField.adjoin K ({xVar, yVar} : Set L) = ⊤)
      (hY2 : yVar ^ 2 = ratFuncEmb f hXtr u)
      (hu0 : v.gaussDVal.val u = (0 : ℤ))
      (hnosq : ∀ (s : RatFunc v.ResField) (c : v.ResField),
        s ^ 2 * v.gaussResHom (v.gaussDVal.toRes ⟨u, by change (0 : WithTop ℤ) ≤ _; rw [hu0]; exact le_rfl⟩) = RatFunc.C c → s = 0),
      v.GoodExt f := by
    intro xVar yVar u hXtr hXadj hY2 hu0 hnosq
    let ι := ratFuncEmb f hXtr
    have hgen := quad_gen_of_adjoin f hXtr ⟨u, hY2⟩ hXadj
    have hnsq : ¬ v.gaussDVal.IsResSq u := by
      rintro ⟨_, c, hc⟩
      have h1 : (v.gaussResHom c) ^ 2 = v.gaussResHom (v.gaussDVal.toRes ⟨u, by change (0 : WithTop ℤ) ≤ _; rw [hu0]; exact le_rfl⟩) := by
        rw [← map_pow, hc]
      have hc0 : v.gaussResHom c ≠ 0 := fun h0 => by
        rw [h0, zero_pow two_ne_zero] at h1
        have : v.gaussDVal.toRes ⟨u, by change (0 : WithTop ℤ) ≤ _; rw [hu0]; exact le_rfl⟩ = 0 :=
          v.gaussResHom.injective (by simpa using h1.symm)
        rw [v.gaussDVal.toRes_eq_zero_iff, hu0] at this; exact lt_irrefl _ this
      have h2' : (v.gaussResHom c)⁻¹ ^ 2 * v.gaussResHom (v.gaussDVal.toRes ⟨u, by change (0 : WithTop ℤ) ≤ _; rw [hu0]; exact le_rfl⟩) = RatFunc.C 1 := by
        rw [← h1, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hc0), map_one]
      exact inv_ne_zero hc0 (hnosq _ 1 h2')
    let w := v.gaussDVal.inertDVal ι hu0 hnsq hY2 hgen
    have hfw : ∀ c : K, w.val (f c) = v.val c := fun c => by
      rw [← ratFuncEmb_C f hXtr c]
      change w.val (ι (RatFunc.C c)) = v.val c
      rw [v.gaussDVal.inertDVal_extends ι hu0 hnsq hY2 hgen, v.gaussDVal_C]
    refine ⟨w, hfw, fun z ⟨c, hc⟩ => ?_⟩
    obtain ⟨⟨zL, hzL⟩, rfl⟩ := toRes_surjective _ z
    obtain ⟨p, q, hz_eq⟩ := hgen zL
    have hpq_ge : (0 : WithTop ℤ) ≤ min (v.gaussDVal.val p) (v.gaussDVal.val q) := by
      rw [← v.gaussDVal.inertDVal_apply ι hu0 hnsq hY2 hgen p q, ← hz_eq]; exact hzL
    have hp_ge : (0 : WithTop ℤ) ≤ v.gaussDVal.val p := le_trans hpq_ge (min_le_left _ _)
    have hq_ge : (0 : WithTop ℤ) ≤ v.gaussDVal.val q := le_trans hpq_ge (min_le_right _ _)
    -- zL^2 - f c0 has w-val > 0
    obtain ⟨⟨c0, hc0⟩, rfl⟩ := toRes_surjective _ c
    rw [resMap_toRes] at hc
    have hz2 : (0 : WithTop ℤ) < w.val (zL ^ 2 - f c0) := by
      let el : w.intRing := ⟨zL ^ 2 - f c0, le_trans (le_min (by change (0 : WithTop ℤ) ≤ w.val (zL ^ 2); rw [sq, w.val_mul]; exact add_nonneg hzL hzL)
          (by change (0 : WithTop ℤ) ≤ w.val (f c0); rw [hfw]; exact hc0)) (w.val_sub_ge _ _)⟩
      change (0 : WithTop ℤ) < w.val el.1
      rw [← w.toRes_eq_zero_iff el]
      have hel : el = ⟨zL, hzL⟩ ^ 2 - ⟨f c0, by change (0 : WithTop ℤ) ≤ w.val (f c0); rw [hfw]; exact hc0⟩ := by
        apply Subtype.ext; rfl
      rw [hel, map_sub, map_pow, hc, sub_self]
    -- Expand zL^2 - f c0 = ι (p^2 + q^2 u - C c0) + ι (2 p q) * yVar
    have hexp : zL ^ 2 - f c0 = ι (p ^ 2 + q ^ 2 * u - RatFunc.C c0) + ι (2 * p * q) * yVar := by
      rw [hz_eq, ← ratFuncEmb_C f hXtr c0]
      change (ι p + ι q * yVar) ^ 2 - ι (RatFunc.C c0) = _
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
      linear_combination (ι q ^ 2) * hY2
    rw [hexp, v.gaussDVal.inertDVal_apply ι hu0 hnsq hY2 hgen] at hz2
    have h1pos : (0 : WithTop ℤ) < v.gaussDVal.val (p ^ 2 + q ^ 2 * u - RatFunc.C c0) :=
      lt_of_lt_of_le hz2 (min_le_left _ _)
    have h2pos : (0 : WithTop ℤ) < v.gaussDVal.val (2 * p * q) :=
      lt_of_lt_of_le hz2 (min_le_right _ _)
    let pbar := v.gaussDVal.toRes ⟨p, hp_ge⟩
    let qbar := v.gaussDVal.toRes ⟨q, hq_ge⟩
    let ubar := v.gaussDVal.toRes ⟨u, by change (0 : WithTop ℤ) ≤ _; rw [hu0]; exact le_rfl⟩
    have h2pq0 : (2 : v.gaussDVal.ResField) * pbar * qbar = 0 := by
      have : (2 : v.gaussDVal.ResField) * pbar * qbar =
          v.gaussDVal.toRes ⟨2 * p * q, le_of_lt h2pos⟩ := by
        have h2el : (2 : v.gaussDVal.ResField) = v.gaussDVal.toRes 2 := (map_ofNat v.gaussDVal.toRes 2).symm
        rw [h2el, ← map_mul, ← map_mul]; rfl
      rw [this, v.gaussDVal.toRes_eq_zero_iff]; exact h2pos
    have h2neG : (2 : v.gaussDVal.ResField) ≠ 0 := by
      intro h0
      have h2' := congrArg v.gaussResHom h0
      rw [map_ofNat, map_zero] at h2'
      exact h2neR (RingHom.injective (RatFunc.C : v.ResField →+* RatFunc v.ResField) (by rw [map_ofNat, map_zero]; exact h2'))
    have hpq0 : pbar = 0 ∨ qbar = 0 := by
      rcases mul_eq_zero.mp h2pq0 with h2p | hq0
      · exact Or.inl ((mul_eq_zero.mp h2p).resolve_left h2neG)
      · exact Or.inr hq0
    have hsq_eq : pbar ^ 2 + qbar ^ 2 * ubar = v.resMap RatFunc.C v.gaussDVal v.gaussDVal_C (v.toRes ⟨c0, hc0⟩) := by
      rw [resMap_toRes, ← sub_eq_zero]
      have : pbar ^ 2 + qbar ^ 2 * ubar - v.gaussDVal.toRes ⟨RatFunc.C c0, by change (0 : WithTop ℤ) ≤ _; rw [v.gaussDVal_C]; exact hc0⟩ =
          v.gaussDVal.toRes ⟨p ^ 2 + q ^ 2 * u - RatFunc.C c0, le_of_lt h1pos⟩ := by
        rw [← map_pow, ← map_pow, ← map_mul, ← map_add, ← map_sub]; rfl
      rw [this, v.gaussDVal.toRes_eq_zero_iff]; exact h1pos
    rcases hpq0 with hp0 | hq0
    · -- pbar = 0 => qbar^2 * ubar = c => qbar = 0 by hnosq => z = 0!
      rw [hp0, zero_pow two_ne_zero, zero_add] at hsq_eq
      have hqR := congrArg v.gaussResHom hsq_eq
      rw [map_mul, map_pow, v.gaussResHom_resMap] at hqR
      have hqR0 : v.gaussResHom qbar = 0 := hnosq _ _ hqR
      have hqbar0 : qbar = 0 := v.gaussResHom.injective (by simpa using hqR0)
      have hp_pos : (0 : WithTop ℤ) < v.gaussDVal.val p := (v.gaussDVal.toRes_eq_zero_iff _).mp hp0
      have hq_pos : (0 : WithTop ℤ) < v.gaussDVal.val q := (v.gaussDVal.toRes_eq_zero_iff _).mp hqbar0
      refine ⟨0, ?_⟩
      rw [map_zero]; symm; rw [w.toRes_eq_zero_iff]
      change (0 : WithTop ℤ) < w.val zL
      rw [hz_eq, v.gaussDVal.inertDVal_apply ι hu0 hnsq hY2 hgen]
      exact lt_min hp_pos hq_pos
    · -- qbar = 0 => pbar^2 = c => pbar = d => z = d!
      rw [hq0, zero_pow two_ne_zero, zero_mul, add_zero] at hsq_eq
      have hpR := congrArg v.gaussResHom hsq_eq
      rw [map_pow, v.gaussResHom_resMap] at hpR
      obtain ⟨d, hd⟩ := ratFunc_eq_C_of_sq_eq_C hpR
      obtain ⟨⟨d0, hd0⟩, rfl⟩ := toRes_surjective _ d
      have hpbar_eq : pbar = v.resMap RatFunc.C v.gaussDVal v.gaussDVal_C (v.toRes ⟨d0, hd0⟩) := by
        apply v.gaussResHom.injective; rw [v.gaussResHom_resMap, hd]
      have hp_pos : (0 : WithTop ℤ) < v.gaussDVal.val (p - RatFunc.C d0) := by
        rw [resMap_toRes] at hpbar_eq
        let el : v.gaussDVal.intRing := ⟨p - RatFunc.C d0, le_trans (le_min hp_ge (by change (0 : WithTop ℤ) ≤ _; rw [v.gaussDVal_C]; exact hd0))
              (v.gaussDVal.val_sub_ge _ _)⟩
        change (0 : WithTop ℤ) < v.gaussDVal.val el.1
        rw [← v.gaussDVal.toRes_eq_zero_iff el]
        have hel : el = ⟨p, hp_ge⟩ - ⟨RatFunc.C d0, by change (0 : WithTop ℤ) ≤ _; rw [v.gaussDVal_C]; exact hd0⟩ := by
          apply Subtype.ext; rfl
        rw [hel, map_sub, ← hpbar_eq, sub_self]
      have hq_pos : (0 : WithTop ℤ) < v.gaussDVal.val q := (v.gaussDVal.toRes_eq_zero_iff _).mp hq0
      refine ⟨v.toRes ⟨d0, hd0⟩, ?_⟩
      rw [resMap_toRes]; symm; rw [← sub_eq_zero, ← map_sub, w.toRes_eq_zero_iff]
      change (0 : WithTop ℤ) < w.val (zL - f d0)
      rw [hz_eq, ← ratFuncEmb_C f hXtr d0,
        show ι p + ι q * yVar - ι (RatFunc.C d0) = ι (p - RatFunc.C d0) + ι q * yVar by rw [map_sub]; ring,
        v.gaussDVal.inertDVal_apply ι hu0 hnsq hY2 hgen]
      exact lt_min hp_pos hq_pos
  -- Now split on parity of ka and kb!
  rcases Int.even_or_odd ka with ⟨ma, hma⟩ | ⟨ma, hma⟩
  · rcases Int.even_or_odd kb with ⟨mb, hmb⟩ | ⟨mb, hmb⟩
    · -- Case 0: ka = 2*ma, kb = 2*mb (Inert: yVar^2 = a0 * xVar^2 + b0)
      let xVar : L := f (π ^ (ma - mb)) * x
      let yVar : L := f (π ^ (-mb)) * y
      have hXtr : Transcendental K xVar := by
        have h := transcendental_affine htr (c := π ^ (ma - mb)) (d := 0) (zpow_ne_zero _ hπne)
        rw [map_zero, add_zero] at h; exact h
      have hXadj : IntermediateField.adjoin K ({xVar, yVar} : Set L) = ⊤ := by
        rw [← hadj]; apply le_antisymm
        · rw [IntermediateField.adjoin_le_iff]; rintro z (rfl | rfl)
          · exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.subset_adjoin _ _ (by simp))
          · exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.subset_adjoin _ _ (by simp))
        · rw [IntermediateField.adjoin_le_iff]; rintro z (hz | hz)
          · rw [hz]
            have hx : x = algebraMap K L (π ^ (mb - ma)) * xVar := by
              change x = f (π ^ (mb - ma)) * (f (π ^ (ma - mb)) * x)
              rw [← mul_assoc, ← map_mul, ← zpow_add₀ hπne]; simp
            rw [hx]
            exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.subset_adjoin _ _ (by simp))
          · rw [hz]
            have hy : y = algebraMap K L (π ^ mb) * yVar := by
              change y = f (π ^ mb) * (f (π ^ (-mb)) * y)
              rw [← mul_assoc, ← map_mul, ← zpow_add₀ hπne]; simp
            rw [hy]
            exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.subset_adjoin _ _ (by simp))
      let u : RatFunc K := RatFunc.C a0 * RatFunc.X ^ 2 + RatFunc.C b0
      have hY2 : yVar ^ 2 = ratFuncEmb f hXtr u := by
        simp only [u, map_add, map_mul, map_pow, ratFuncEmb_C, ratFuncEmb_X, xVar, yVar, mul_pow, heq]
        rw [mul_add]
        congr 1
        · rw [← mul_assoc, ← mul_assoc, ← map_pow, ← map_mul, ← map_pow, ← map_mul]
          congr 2; simp only [a0, ← zpow_natCast, ← zpow_mul]
          have : (-mb : ℤ) * (2 : ℕ) = -ka + (ma - mb) * (2 : ℕ) := by omega
          rw [this, zpow_add₀ hπne]; ring
        · rw [← map_pow, ← map_mul]; congr 1
          simp only [b0, ← zpow_natCast, ← zpow_mul, mul_comm b]
          congr 2; omega
      have hu0 : v.gaussDVal.val u = (0 : ℤ) := by
        have hup : u = algebraMap K[X] (RatFunc K) (Polynomial.C a0 * Polynomial.X ^ 2 + Polynomial.C b0) := by
          simp [u, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
        rw [hup, v.gaussDVal_algebraMap]
        apply le_antisymm
        · refine le_trans (v.polyVal_le_coeff _ 0) ?_
          simp [Polynomial.coeff_X_pow, hb0val]
        · refine le_trans (le_min ?_ ?_) (v.polyVal_add_ge _ _)
          · rw [v.polyVal_mul, v.polyVal_C, ha0val, WithTop.coe_zero, zero_add,
              sq, v.polyVal_mul]
            simp [polyVal, Polynomial.support_X, v.val_one]
          · rw [v.polyVal_C, hb0val]
      have hres_u : v.gaussResHom (v.gaussDVal.toRes ⟨u, by change (0 : WithTop ℤ) ≤ _; rw [hu0]; exact le_rfl⟩) =
          RatFunc.C (v.toRes ⟨a0, by change (0 : WithTop ℤ) ≤ _; rw [ha0val]; exact le_rfl⟩) * RatFunc.X ^ 2 +
          RatFunc.C (v.toRes ⟨b0, by change (0 : WithTop ℤ) ≤ _; rw [hb0val]; exact le_rfl⟩) := by
        have h1 : v.gaussDVal.toRes ⟨u, by change (0 : WithTop ℤ) ≤ _; rw [hu0]; exact le_rfl⟩ =
            v.resMap RatFunc.C v.gaussDVal v.gaussDVal_C (v.toRes ⟨a0, by change (0 : WithTop ℤ) ≤ _; rw [ha0val]; exact le_rfl⟩) *
            (v.gaussDVal.toRes ⟨RatFunc.X, by change (0 : WithTop ℤ) ≤ _; rw [v.gaussDVal_X]; exact le_rfl⟩) ^ 2 +
            v.resMap RatFunc.C v.gaussDVal v.gaussDVal_C (v.toRes ⟨b0, by change (0 : WithTop ℤ) ≤ _; rw [hb0val]; exact le_rfl⟩) := by
          rw [resMap_toRes, resMap_toRes, ← map_pow, ← map_mul, ← map_add]; rfl
        rw [h1, map_add, map_mul, map_pow, v.gaussResHom_resMap, v.gaussResHom_resMap, v.gaussResHom_X]
      have ha0bar : v.toRes ⟨a0, by change (0 : WithTop ℤ) ≤ _; rw [ha0val]; exact le_rfl⟩ ≠ 0 := by
        rw [ne_eq, v.toRes_eq_zero_iff, ha0val]; exact lt_irrefl _
      have hb0bar : v.toRes ⟨b0, by change (0 : WithTop ℤ) ≤ _; rw [hb0val]; exact le_rfl⟩ ≠ 0 := by
        rw [ne_eq, v.toRes_eq_zero_iff, hb0val]; exact lt_irrefl _
      exact good_of_inert xVar yVar u hXtr hXadj hY2 hu0 fun s c hsc =>
        ratFunc_quad_not_sq_mul h2neR ha0bar hb0bar s c (by rwa [← hres_u])
    · -- Case 1: ka = 2*ma, kb = 2*mb + 1 => v.IsResSq a0 (Newton!)
      have hsq_a0 : v.IsResSq a0 := by
        by_contra hnsq
        exact hnram ⟨ha, hb, π, hπ, Or.inl ⟨⟨ma, hma⟩, ⟨mb, hmb⟩, hnsq⟩⟩
      obtain ⟨_, cR, hcR⟩ := hsq_a0
      obtain ⟨⟨c0, hc0⟩, rfl⟩ := toRes_surjective _ cR
      have hc0_val : v.val c0 = (0 : ℤ) := by
        apply le_antisymm _ hc0
        by_contra hgt; push Not at hgt
        have h0 : v.toRes ⟨c0, hc0⟩ = 0 := (v.toRes_eq_zero_iff _).mpr hgt
        rw [h0, zero_pow two_ne_zero] at hcR
        have : (0 : WithTop ℤ) < v.val a0 := (v.toRes_eq_zero_iff _).mp hcR.symm
        rw [ha0val] at this; exact lt_irrefl _ this
      have hc0ne : c0 ≠ 0 := fun h => by rw [h, v.val_zero] at hc0_val; exact WithTop.top_ne_coe hc0_val
      have hc0sq : v.val (c0 ^ 2) = (0 : ℤ) := by
        rw [sq, v.val_mul, hc0_val, WithTop.coe_zero, add_zero]
      have herr_a : (0 : WithTop ℤ) < v.val (a0 / c0 ^ 2 - 1) := by
        have h1 : a0 / c0 ^ 2 - 1 = (a0 - c0 ^ 2) / c0 ^ 2 := by field_simp [hc0ne]
        rw [h1]
        have hnum : (0 : WithTop ℤ) < v.val (a0 - c0 ^ 2) := by
          let el : v.intRing := ⟨a0 - c0 ^ 2, le_trans (le_min (by rw [ha0val]; exact le_rfl) (by rw [hc0sq]; exact le_rfl)) (v.val_sub_ge _ _)⟩
          change (0 : WithTop ℤ) < v.val el.1
          rw [← v.toRes_eq_zero_iff el]
          have hel : el = ⟨a0, by change (0 : WithTop ℤ) ≤ _; rw [ha0val]; exact le_rfl⟩ - ⟨c0, hc0⟩ ^ 2 := by
            apply Subtype.ext; rfl
          rw [hel, map_sub, map_pow, hcR, sub_self]
        have hmul := v.val_mul ((a0 - c0 ^ 2) / c0 ^ 2) (c0 ^ 2)
        rw [div_mul_cancel₀ _ (pow_ne_zero 2 hc0ne), hc0sq, WithTop.coe_zero, add_zero] at hmul
        rwa [← hmul]
      let xVar : L := f (π ^ (ma - mb) * c0) * x
      have hxne : x ≠ 0 := fun h => htr (by rw [h]; exact isAlgebraic_zero)
      have hXne : xVar ≠ 0 := mul_ne_zero ((map_ne_zero_iff f f.injective).mpr (mul_ne_zero (zpow_ne_zero _ hπne) hc0ne)) hxne
      let yVar : L := f (π ^ (-mb)) * y / xVar
      have hXtr : Transcendental K xVar := by
        have h := transcendental_affine htr (c := π ^ (ma - mb) * c0) (d := 0) (mul_ne_zero (zpow_ne_zero _ hπne) hc0ne)
        rw [map_zero, add_zero] at h; exact h
      have hXadj : IntermediateField.adjoin K ({xVar, yVar} : Set L) = ⊤ := by
        rw [← hadj]; apply le_antisymm
        · rw [IntermediateField.adjoin_le_iff]; rintro z (rfl | rfl)
          · exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.subset_adjoin _ _ (by simp))
          · refine div_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.subset_adjoin _ _ (by simp))) ?_
            exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.subset_adjoin _ _ (by simp))
        · rw [IntermediateField.adjoin_le_iff]; rintro z (hz | hz)
          · rw [hz]
            have hx : x = algebraMap K L ((π ^ (ma - mb) * c0)⁻¹) * xVar := by
              change x = f _ * (f _ * x)
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (mul_ne_zero (zpow_ne_zero _ hπne) hc0ne), map_one, one_mul]
            rw [hx]
            exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.subset_adjoin _ _ (by simp))
          · rw [hz]
            have hy : y = algebraMap K L (π ^ mb) * (yVar * xVar) := by
              change y = f (π ^ mb) * (f (π ^ (-mb)) * y / xVar * xVar)
              rw [div_mul_cancel₀ _ hXne, ← mul_assoc, ← map_mul, ← zpow_add₀ hπne]; simp
            rw [hy]
            exact mul_mem (IntermediateField.algebraMap_mem _ _)
              (mul_mem (IntermediateField.subset_adjoin _ _ (by simp)) (IntermediateField.subset_adjoin _ _ (by simp)))
      let u : RatFunc K := RatFunc.C (a0 / c0 ^ 2) + RatFunc.C (b0 * π) / RatFunc.X ^ 2
      have hY2 : yVar ^ 2 = ratFuncEmb f hXtr u := by
        simp only [u, map_add, map_div₀, map_pow, ratFuncEmb_C, ratFuncEmb_X]
        have hYsq : yVar ^ 2 = (f (π ^ (-mb)) ^ 2 * (f a * x ^ 2) + f (π ^ (-mb)) ^ 2 * f b) / xVar ^ 2 := by
          simp only [yVar, div_pow, mul_pow, heq, mul_add]
        rw [hYsq, add_div]
        congr 1
        · rw [show xVar = f (π ^ (ma - mb) * c0) * x from rfl, mul_pow]
          have hfc : f (π ^ (ma - mb) * c0) ≠ 0 := (map_ne_zero_iff f f.injective).mpr (mul_ne_zero (zpow_ne_zero _ hπne) hc0ne)
          rw [← mul_assoc, mul_div_mul_right _ _ (pow_ne_zero 2 hxne), ← map_pow, ← map_mul, ← map_pow, ← map_div₀]
          congr 1
          simp only [a0, mul_pow]
          have h2' : (π ^ (-mb)) ^ 2 = π ^ (-ka) * (π ^ (ma - mb)) ^ 2 := by
            rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hπne]
            congr 1; omega
          rw [h2']
          have hfc0 : f c0 ≠ 0 := (map_ne_zero_iff f f.injective).mpr hc0ne
          have h1 : π ^ (-ka) * (π ^ (ma - mb)) ^ 2 * a / ((π ^ (ma - mb)) ^ 2 * c0 ^ 2) = a * π ^ (-ka) / c0 ^ 2 := by
            field_simp [hc0ne, zpow_ne_zero _ hπne]
          rw [h1, map_div₀, map_pow]
        · congr 1
          rw [← map_pow, ← map_mul]; congr 1
          simp only [b0, ← zpow_natCast, ← zpow_mul]
          have : π ^ (-mb * (2 : ℕ)) = π ^ (-kb) * π := by rw [← zpow_add_one₀ hπne]; congr 1; omega
          rw [this]; ring
      have hu : (0 : WithTop ℤ) < v.gaussDVal.val (u - 1) := by
        rw [show u - 1 = RatFunc.C (a0 / c0 ^ 2 - 1) + RatFunc.C (b0 * π) / RatFunc.X ^ 2 by
          simp only [u, map_sub, map_one]; ring]
        refine lt_of_lt_of_le (lt_min ?_ ?_) (v.gaussDVal.val_add_ge _ _)
        · rwa [v.gaussDVal_C]
        · have hX2 : v.gaussDVal.val (RatFunc.X ^ 2 : RatFunc K) = (0 : ℤ) := by
            rw [sq, v.gaussDVal.val_mul, v.gaussDVal_X]; rfl
          have hmul := v.gaussDVal.val_mul (RatFunc.C (b0 * π) / RatFunc.X ^ 2) (RatFunc.X ^ 2)
          rw [div_mul_cancel₀ _ (pow_ne_zero 2 RatFunc.X_ne_zero), hX2] at hmul
          rw [WithTop.coe_zero, add_zero, v.gaussDVal_C, v.val_mul, hb0val, hπ, WithTop.coe_zero, zero_add] at hmul
          rw [← hmul, ← WithTop.coe_zero, WithTop.coe_lt_coe]; omega
      exact good_of_newton xVar yVar u hXtr hXadj hY2 hu
  · rcases Int.even_or_odd kb with ⟨mb, hmb⟩ | ⟨mb, hmb⟩
    · -- Case 2: ka = 2*ma + 1, kb = 2*mb => v.IsResSq b0 (Newton!)
      have hsq_b0 : v.IsResSq b0 := by
        by_contra hnsq
        exact hnram ⟨ha, hb, π, hπ, Or.inr (Or.inl ⟨⟨ma, hma⟩, ⟨mb, hmb⟩, hnsq⟩)⟩
      obtain ⟨_, cR, hcR⟩ := hsq_b0
      obtain ⟨⟨c0, hc0⟩, rfl⟩ := toRes_surjective _ cR
      have hc0_val : v.val c0 = (0 : ℤ) := by
        apply le_antisymm _ hc0
        by_contra hgt; push Not at hgt
        have h0 : v.toRes ⟨c0, hc0⟩ = 0 := (v.toRes_eq_zero_iff _).mpr hgt
        rw [h0, zero_pow two_ne_zero] at hcR
        have : (0 : WithTop ℤ) < v.val b0 := (v.toRes_eq_zero_iff _).mp hcR.symm
        rw [hb0val] at this; exact lt_irrefl _ this
      have hc0ne : c0 ≠ 0 := fun h => by rw [h, v.val_zero] at hc0_val; exact WithTop.top_ne_coe hc0_val
      have hc0sq : v.val (c0 ^ 2) = (0 : ℤ) := by
        rw [sq, v.val_mul, hc0_val, WithTop.coe_zero, add_zero]
      have herr_b : (0 : WithTop ℤ) < v.val (b0 / c0 ^ 2 - 1) := by
        have h1 : b0 / c0 ^ 2 - 1 = (b0 - c0 ^ 2) / c0 ^ 2 := by field_simp [hc0ne]
        rw [h1]
        have hnum : (0 : WithTop ℤ) < v.val (b0 - c0 ^ 2) := by
          let el : v.intRing := ⟨b0 - c0 ^ 2, le_trans (le_min (by rw [hb0val]; exact le_rfl) (by rw [hc0sq]; exact le_rfl)) (v.val_sub_ge _ _)⟩
          change (0 : WithTop ℤ) < v.val el.1
          rw [← v.toRes_eq_zero_iff el]
          have hel : el = ⟨b0, by change (0 : WithTop ℤ) ≤ _; rw [hb0val]; exact le_rfl⟩ - ⟨c0, hc0⟩ ^ 2 := by
            apply Subtype.ext; rfl
          rw [hel, map_sub, map_pow, hcR, sub_self]
        have hmul := v.val_mul ((b0 - c0 ^ 2) / c0 ^ 2) (c0 ^ 2)
        rw [div_mul_cancel₀ _ (pow_ne_zero 2 hc0ne), hc0sq, WithTop.coe_zero, add_zero] at hmul
        rwa [← hmul]
      let xVar : L := f (π ^ (ma - mb)) * x
      let yVar : L := f (π ^ (-mb) * c0⁻¹) * y
      have hXtr : Transcendental K xVar := by
        have h := transcendental_affine htr (c := π ^ (ma - mb)) (d := 0) (zpow_ne_zero _ hπne)
        rw [map_zero, add_zero] at h; exact h
      have hXadj : IntermediateField.adjoin K ({xVar, yVar} : Set L) = ⊤ := by
        rw [← hadj]; apply le_antisymm
        · rw [IntermediateField.adjoin_le_iff]; rintro z (rfl | rfl)
          · exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.subset_adjoin _ _ (by simp))
          · exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.subset_adjoin _ _ (by simp))
        · rw [IntermediateField.adjoin_le_iff]; rintro z (hz | hz)
          · rw [hz]
            have hx : x = algebraMap K L (π ^ (mb - ma)) * xVar := by
              change x = f _ * (f _ * x); rw [← mul_assoc, ← map_mul, ← zpow_add₀ hπne]; simp
            rw [hx]
            exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.subset_adjoin _ _ (by simp))
          · rw [hz]
            have hy : y = algebraMap K L (π ^ mb * c0) * yVar := by
              change y = f _ * (f _ * y)
              rw [← mul_assoc, ← map_mul]
              have : (π ^ mb * c0) * (π ^ (-mb) * c0⁻¹) = 1 := by
                rw [mul_mul_mul_comm, ← zpow_add₀ hπne, mul_inv_cancel₀ hc0ne]; simp
              rw [this, map_one, one_mul]
            rw [hy]
            exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.subset_adjoin _ _ (by simp))
      let u : RatFunc K := RatFunc.C (a0 * π / c0 ^ 2) * RatFunc.X ^ 2 + RatFunc.C (b0 / c0 ^ 2)
      have hY2 : yVar ^ 2 = ratFuncEmb f hXtr u := by
        simp only [u, map_add, map_mul, map_pow, ratFuncEmb_C, ratFuncEmb_X, xVar, yVar, mul_pow, heq]
        rw [mul_add]
        congr 1
        · rw [← mul_assoc, ← mul_assoc]
          congr 1
          simp only [← map_pow, ← map_mul]
          congr 1
          simp only [a0, inv_pow, div_eq_mul_inv]
          have h1 : (π ^ (-mb)) ^ 2 = π ^ (-ka) * π * (π ^ (ma - mb)) ^ 2 := by
            rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add_one₀ hπne, ← zpow_add₀ hπne]
            congr 1; omega
          rw [h1]; ring
        · simp only [← map_pow, ← map_mul]; congr 1
          simp only [b0, inv_pow, div_eq_mul_inv]
          have h1 : (π ^ (-mb)) ^ 2 = π ^ (-kb) := by
            rw [← zpow_natCast, ← zpow_mul]; congr 1; omega
          rw [h1]; ring
      have hu : (0 : WithTop ℤ) < v.gaussDVal.val (u - 1) := by
        rw [show u - 1 = RatFunc.C (a0 * π / c0 ^ 2) * RatFunc.X ^ 2 + RatFunc.C (b0 / c0 ^ 2 - 1) by
          simp only [u, map_sub, map_one]; ring]
        refine lt_of_lt_of_le (lt_min ?_ ?_) (v.gaussDVal.val_add_ge _ _)
        · have hX2 : v.gaussDVal.val (RatFunc.X ^ 2 : RatFunc K) = (0 : ℤ) := by
            rw [sq, v.gaussDVal.val_mul, v.gaussDVal_X]; rfl
          rw [v.gaussDVal.val_mul, v.gaussDVal_C, hX2, WithTop.coe_zero, add_zero]
          have hmul := v.val_mul (a0 * π / c0 ^ 2) (c0 ^ 2)
          rw [div_mul_cancel₀ _ (pow_ne_zero 2 hc0ne), hc0sq, WithTop.coe_zero, add_zero,
            v.val_mul, ha0val, hπ, WithTop.coe_zero, zero_add] at hmul
          rw [← hmul, ← WithTop.coe_zero, WithTop.coe_lt_coe]; omega
        · rwa [v.gaussDVal_C]
      exact good_of_newton xVar yVar u hXtr hXadj hY2 hu
    · -- Case 3: ka = 2*ma + 1, kb = 2*mb + 1 => v.IsResSq (-a0 / b0) (Inert: yVar^2 = d + (2 a0 / c0) tVar + a0 π tVar^2)
      have hsq_ab : v.IsResSq (-a0 / b0) := by
        by_contra hnsq
        exact hnram ⟨ha, hb, π, hπ, Or.inr (Or.inr ⟨⟨ma, hma⟩, ⟨mb, hmb⟩, hnsq⟩)⟩
      obtain ⟨_, cR, hcR⟩ := hsq_ab
      obtain ⟨⟨c0, hc0⟩, rfl⟩ := toRes_surjective _ cR
      have hab_val : v.val (-a0 / b0) = (0 : ℤ) := by
        rw [← v.coe_valZ (div_ne_zero (neg_ne_zero.mpr ha0ne) hb0ne),
          v.valZ_div (neg_ne_zero.mpr ha0ne) hb0ne, v.valZ_neg]
        have haZ : v.valZ a0 = 0 := WithTop.coe_injective (by rw [v.coe_valZ ha0ne, ha0val])
        have hbZ : v.valZ b0 = 0 := WithTop.coe_injective (by rw [v.coe_valZ hb0ne, hb0val])
        simp [haZ, hbZ]
      have hc0_val : v.val c0 = (0 : ℤ) := by
        apply le_antisymm _ hc0
        by_contra hgt; push Not at hgt
        have h0 : v.toRes ⟨c0, hc0⟩ = 0 := (v.toRes_eq_zero_iff _).mpr hgt
        rw [h0, zero_pow two_ne_zero] at hcR
        have : (0 : WithTop ℤ) < v.val (-a0 / b0) := (v.toRes_eq_zero_iff _).mp hcR.symm
        rw [hab_val] at this; exact lt_irrefl _ this
      have hc0ne : c0 ≠ 0 := fun h => by rw [h, v.val_zero] at hc0_val; exact WithTop.top_ne_coe hc0_val
      -- d := (a0 / c0^2 + b0) / π has v(d) ≥ 0!
      let d : K := (a0 / c0 ^ 2 + b0) / π
      have hd_ge : (0 : WithTop ℤ) ≤ v.val d := by
        have hnum : (0 : WithTop ℤ) < v.val (a0 / c0 ^ 2 + b0) := by
          have h1 : a0 / c0 ^ 2 + b0 = (-b0 / c0 ^ 2) * ((-a0 / b0) - c0 ^ 2) := by field_simp [hc0ne, hb0ne]; ring
          rw [h1, v.val_mul]
          have hc0sq : v.val (c0 ^ 2) = (0 : ℤ) := by
            rw [sq, v.val_mul, hc0_val, WithTop.coe_zero, add_zero]
          have hfac : v.val (-b0 / c0 ^ 2) = (0 : ℤ) := by
            have hmul := v.val_mul (-b0 / c0 ^ 2) (c0 ^ 2)
            rw [div_mul_cancel₀ _ (pow_ne_zero 2 hc0ne), hc0sq, WithTop.coe_zero, add_zero,
              v.val_neg, hb0val] at hmul
            exact hmul.symm
          rw [hfac, WithTop.coe_zero, zero_add]
          let el : v.intRing := ⟨(-a0 / b0) - c0 ^ 2, le_trans (le_min (by rw [hab_val]; exact le_rfl) (by rw [hc0sq]; exact le_rfl)) (v.val_sub_ge _ _)⟩
          change (0 : WithTop ℤ) < v.val el.1
          rw [← v.toRes_eq_zero_iff el]
          have hel : el = ⟨-a0 / b0, by change (0 : WithTop ℤ) ≤ _; rw [hab_val]; exact le_rfl⟩ - ⟨c0, hc0⟩ ^ 2 := by apply Subtype.ext; rfl
          rw [hel, map_sub, map_pow, hcR, sub_self]
        by_cases hd0 : d = 0
        · rw [hd0, v.val_zero]; exact le_top
        · have hnum_ne : a0 / c0 ^ 2 + b0 ≠ 0 := fun h => hd0 (by simp [d, h])
          rw [v.val_nonneg_iff hd0, v.valZ_div hnum_ne hπne, hπZ]
          rw [v.val_pos_iff hnum_ne] at hnum; omega
      -- Change variables: X0 = π^(ma - mb) * x = 1/c0 + π * tVar, i.e. tVar = (π^(ma - mb) * x - 1/c0) / π
      let tVar : L := f (π ^ (ma - mb - 1)) * x + f (-(c0 * π)⁻¹)
      let yVar : L := f (π ^ (-mb - 1)) * y
      have hTtr : Transcendental K tVar :=
        transcendental_affine htr (c := π ^ (ma - mb - 1)) (d := -(c0 * π)⁻¹) (zpow_ne_zero _ hπne)
      have hTadj : IntermediateField.adjoin K ({tVar, yVar} : Set L) = ⊤ := by
        rw [← hadj]; apply le_antisymm
        · rw [IntermediateField.adjoin_le_iff]; rintro z (rfl | rfl)
          · exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.subset_adjoin _ _ (by simp)))
              (IntermediateField.algebraMap_mem _ _)
          · exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.subset_adjoin _ _ (by simp))
        · rw [IntermediateField.adjoin_le_iff]; rintro z (hz | hz)
          · rw [hz]
            have hx : x = algebraMap K L (π ^ (mb + 1 - ma)) * (tVar - algebraMap K L (-(c0 * π)⁻¹)) := by
              change x = f (π ^ (mb + 1 - ma)) * (f (π ^ (ma - mb - 1)) * x + f (-(c0 * π)⁻¹) - f (-(c0 * π)⁻¹))
              rw [add_sub_cancel_right, ← mul_assoc, ← map_mul, ← zpow_add₀ hπne]
              have : mb + 1 - ma + (ma - mb - 1) = 0 := by omega
              rw [this, zpow_zero, map_one, one_mul]
            rw [hx]
            exact mul_mem (IntermediateField.algebraMap_mem _ _)
              (sub_mem (IntermediateField.subset_adjoin _ _ (by simp)) (IntermediateField.algebraMap_mem _ _))
          · rw [hz]
            have hy : y = algebraMap K L (π ^ (mb + 1)) * yVar := by
              change y = f _ * (f _ * y); rw [← mul_assoc, ← map_mul, ← zpow_add₀ hπne]
              have : mb + 1 + (-mb - 1) = 0 := by omega
              rw [this, zpow_zero, map_one, one_mul]
            rw [hy]
            exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.subset_adjoin _ _ (by simp))
      let u : RatFunc K := RatFunc.C d + RatFunc.C (2 * a0 / c0) * RatFunc.X + RatFunc.C (a0 * π) * RatFunc.X ^ 2
      have hY2 : yVar ^ 2 = ratFuncEmb f hTtr u := by
        simp only [u, map_add, map_mul, map_pow, ratFuncEmb_C, ratFuncEmb_X]
        have hxT : f (π ^ (ma - mb)) * x = f c0⁻¹ + f π * tVar := by
          simp only [tVar, mul_add, ← mul_assoc, ← map_mul]
          have h1 : π * π ^ (ma - mb - 1) = π ^ (ma - mb) := by
            rw [mul_comm, ← zpow_add_one₀ hπne]; congr 1; omega
          have h2' : π * -(c0 * π)⁻¹ = -c0⁻¹ := by field_simp [hc0ne, hπne]
          rw [h1, h2', map_neg]; ring
        have hYsq : yVar ^ 2 = f (π ^ (-2 : ℤ)) * (f a0 * f π * (f (π ^ (ma - mb)) * x) ^ 2 + f b0 * f π) := by
          simp only [yVar, mul_pow, heq, mul_add, ← mul_assoc, ← map_pow, ← map_mul]
          congr 1
          · congr 1; congr 1
            simp only [a0, ← zpow_natCast, ← zpow_mul]
            have h1 : π ^ ((-mb - 1) * (2 : ℕ)) = π ^ (-2 : ℤ) * π ^ (-ka) * π * π ^ ((ma - mb) * (2 : ℕ)) := by
              rw [← zpow_add₀ hπne, ← zpow_add_one₀ hπne, ← zpow_add₀ hπne]; congr 1; omega
            rw [h1]; ring
          · congr 1
            simp only [b0, ← zpow_natCast, ← zpow_mul]
            have h1 : π ^ ((-mb - 1) * (2 : ℕ)) = π ^ (-2 : ℤ) * π ^ (-kb) * π := by
              rw [← zpow_add₀ hπne, ← zpow_add_one₀ hπne]; congr 1; omega
            rw [h1]; ring
        rw [hYsq, hxT]
        have hfπ : f π ≠ 0 := (map_ne_zero_iff f f.injective).mpr hπne
        have hfc0 : f c0 ≠ 0 := (map_ne_zero_iff f f.injective).mpr hc0ne
        have hfd : f d = (f a0 / f c0 ^ 2 + f b0) / f π := by simp only [d, map_div₀, map_add, map_pow]
        have hf2 : f (2 * a0 / c0) = 2 * f a0 / f c0 := by simp only [map_div₀, map_mul, map_ofNat]
        have hfπ2 : f (π ^ (-2 : ℤ)) = (f π ^ 2)⁻¹ := by rw [map_zpow₀, zpow_neg, zpow_two, sq]
        rw [hfd, hf2, hfπ2, map_inv₀]
        field_simp [hfπ, hfc0]
        ring
      have h2a0_val : v.val (2 * a0 / c0) = (0 : ℤ) := by
        have hmul := v.val_mul (2 * a0 / c0) c0
        rw [div_mul_cancel₀ _ hc0ne, hc0_val, WithTop.coe_zero, add_zero, v.val_mul, h2, ha0val, WithTop.coe_zero, add_zero] at hmul
        exact hmul.symm
      have hu0 : v.gaussDVal.val u = (0 : ℤ) := by
        have hup : u = algebraMap K[X] (RatFunc K)
            (Polynomial.C d + Polynomial.C (2 * a0 / c0) * Polynomial.X + Polynomial.C (a0 * π) * Polynomial.X ^ 2) := by
          simp [u, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
        rw [hup, v.gaussDVal_algebraMap]
        apply le_antisymm
        · refine le_trans (v.polyVal_le_coeff _ 1) ?_
          rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_of_ne_zero one_ne_zero,
            Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
          simp [h2a0_val]
        · refine le_trans (le_min (le_trans (le_min ?_ ?_) (v.polyVal_add_ge _ _)) ?_) (v.polyVal_add_ge _ _)
          · rw [v.polyVal_C]; exact hd_ge
          · rw [v.polyVal_mul, v.polyVal_C, h2a0_val, WithTop.coe_zero, zero_add]
            simp [polyVal, Polynomial.support_X, v.val_one]
          · rw [v.polyVal_mul, v.polyVal_C, v.val_mul, ha0val, hπ, WithTop.coe_zero, zero_add, sq, v.polyVal_mul]
            simp only [polyVal, Polynomial.support_X, Finset.inf_singleton, Polynomial.coeff_X_one, v.val_one, WithTop.coe_zero, add_zero]
            exact WithTop.coe_le_coe.mpr (by omega)
      have haπ_pos : (0 : WithTop ℤ) < v.gaussDVal.val (RatFunc.C (a0 * π) * RatFunc.X ^ 2) := by
        rw [v.gaussDVal.val_mul, v.gaussDVal_C, v.val_mul, ha0val, hπ, WithTop.coe_zero, zero_add,
          sq, v.gaussDVal.val_mul, v.gaussDVal_X, WithTop.coe_zero, add_zero, add_zero, ← WithTop.coe_zero, WithTop.coe_lt_coe]
        omega
      have hres_u : v.gaussResHom (v.gaussDVal.toRes ⟨u, by change (0 : WithTop ℤ) ≤ _; rw [hu0]; exact le_rfl⟩) =
          RatFunc.C (v.toRes ⟨2 * a0 / c0, by change (0 : WithTop ℤ) ≤ _; rw [h2a0_val]; exact le_rfl⟩) * RatFunc.X +
          RatFunc.C (v.toRes ⟨d, hd_ge⟩) := by
        have h1 : v.gaussDVal.toRes ⟨u, by change (0 : WithTop ℤ) ≤ _; rw [hu0]; exact le_rfl⟩ =
            v.resMap RatFunc.C v.gaussDVal v.gaussDVal_C (v.toRes ⟨2 * a0 / c0, by change (0 : WithTop ℤ) ≤ _; rw [h2a0_val]; exact le_rfl⟩) *
            v.gaussDVal.toRes ⟨RatFunc.X, by change (0 : WithTop ℤ) ≤ _; rw [v.gaussDVal_X]; exact le_rfl⟩ +
            v.resMap RatFunc.C v.gaussDVal v.gaussDVal_C (v.toRes ⟨d, hd_ge⟩) := by
          rw [resMap_toRes, resMap_toRes, ← map_mul, ← map_add, ← sub_eq_zero, ← map_sub, v.gaussDVal.toRes_eq_zero_iff]
          change (0 : WithTop ℤ) < v.gaussDVal.val (u - (RatFunc.C (2 * a0 / c0) * RatFunc.X + RatFunc.C d))
          rw [show u - (RatFunc.C (2 * a0 / c0) * RatFunc.X + RatFunc.C d) =
            RatFunc.C (a0 * π) * RatFunc.X ^ 2 by simp only [u]; ring]
          exact haπ_pos
        rw [h1, map_add, map_mul, v.gaussResHom_resMap, v.gaussResHom_resMap, v.gaussResHom_X]
      have hα_ne : v.toRes ⟨2 * a0 / c0, by change (0 : WithTop ℤ) ≤ _; rw [h2a0_val]; exact le_rfl⟩ ≠ 0 := by
        rw [ne_eq, v.toRes_eq_zero_iff, h2a0_val]; exact lt_irrefl _
      exact good_of_inert tVar yVar u hTtr hTadj hY2 hu0 fun s c hsc =>
        ratFunc_lin_not_sq_mul hα_ne s c (by rwa [← hres_u])

end DVal

end MO306413

/-!
### Section 2A: `IterRatFunc`, `irredDVal`, and `EllFunc`
-/

namespace MO306413

open Polynomial
open scoped Classical

/-- Bundled iterated rational function field `E(T_1, ..., T_k)` with its `Field` instance. -/
def IterRatFuncAux.{u} (E : Type u) [Field E] : ℕ → Σ (T : Type u), Field T
  | 0 => ⟨E, inferInstance⟩
  | k + 1 =>
    letI : Field (IterRatFuncAux E k).1 := (IterRatFuncAux E k).2
    ⟨RatFunc (IterRatFuncAux E k).1, inferInstance⟩

/-- Iterated rational function field `E(T_1, ..., T_k)`. -/
abbrev IterRatFunc (E : Type*) [Field E] (k : ℕ) := (IterRatFuncAux E k).1

instance instFieldIterRatFunc (E : Type*) [Field E] (k : ℕ) : Field (IterRatFunc E k) :=
  (IterRatFuncAux E k).2

/-- Canonical inclusion `E →+* IterRatFunc E k`. -/
def iterC {E : Type*} [Field E] : ∀ k : ℕ, E →+* IterRatFunc E k
  | 0 => RingHom.id E
  | k + 1 => (RatFunc.C : IterRatFunc E k →+* RatFunc (IterRatFunc E k)).comp (iterC k)

/-- Map `IterRatFunc` functorially along a `RingHom` of fields. -/
def ratFuncMap {E F : Type*} [Field E] [Field F] (φ : E →+* F) : RatFunc E →+* RatFunc F :=
  IsFractionRing.lift (g := (algebraMap F[X] (RatFunc F)).comp (Polynomial.mapRingHom φ))
    ((IsFractionRing.injective F[X] (RatFunc F)).comp (Polynomial.map_injective φ φ.injective))

lemma ratFuncMap_C {E F : Type*} [Field E] [Field F] (φ : E →+* F) (c : E) :
    ratFuncMap φ (RatFunc.C c) = RatFunc.C (φ c) := by
  rw [← RatFunc.algebraMap_C]
  unfold ratFuncMap
  rw [IsFractionRing.lift_algebraMap]
  simp [RatFunc.algebraMap_C]

lemma ratFuncMap_X {E F : Type*} [Field E] [Field F] (φ : E →+* F) :
    ratFuncMap φ RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X]
  unfold ratFuncMap
  rw [IsFractionRing.lift_algebraMap]
  simp [RatFunc.algebraMap_X]

/-- Functorial map `IterRatFunc E k →+* IterRatFunc F k`. -/
def iterRatFuncMap {E F : Type*} [Field E] [Field F] (φ : E →+* F) :
    ∀ k : ℕ, IterRatFunc E k →+* IterRatFunc F k
  | 0 => φ
  | k + 1 => ratFuncMap (iterRatFuncMap φ k)

lemma iterRatFuncMap_iterC {E F : Type*} [Field E] [Field F] (φ : E →+* F) :
    ∀ (k : ℕ) (c : E), iterRatFuncMap φ k (iterC k c) = iterC k (φ c)
  | 0, _ => rfl
  | k + 1, c => by
    change ratFuncMap (iterRatFuncMap φ k) (RatFunc.C (iterC k c)) = RatFunc.C (iterC k (φ c))
    rw [ratFuncMap_C, iterRatFuncMap_iterC φ k c]

/-- Iterated Gauss valuation on `IterRatFunc E k`. -/
def iterGaussDVal {E : Type*} [Field E] (v : DVal E) : ∀ k : ℕ, DVal (IterRatFunc E k)
  | 0 => v
  | k + 1 => (iterGaussDVal v k).gaussDVal

lemma iterGaussDVal_iterC {E : Type*} [Field E] (v : DVal E) :
    ∀ (k : ℕ) (c : E), (iterGaussDVal v k).val (iterC k c) = v.val c
  | 0, _ => rfl
  | k + 1, c => by
    change (iterGaussDVal v k).gaussDVal.val (RatFunc.C (iterC k c)) = v.val c
    rw [(iterGaussDVal v k).gaussDVal_C, iterGaussDVal_iterC v k c]

/-- Residue field homomorphism `(iterGaussDVal v k).ResField →+* IterRatFunc v.ResField k`. -/
def iterGaussResHom {E : Type*} [Field E] (v : DVal E) :
    ∀ k : ℕ, (iterGaussDVal v k).ResField →+* IterRatFunc v.ResField k
  | 0 => RingHom.id v.ResField
  | k + 1 => (ratFuncMap (iterGaussResHom v k)).comp (iterGaussDVal v k).gaussResHom

lemma iterGaussResHom_resMap {E : Type*} [Field E] (v : DVal E) :
    ∀ (k : ℕ) (c : v.ResField),
      iterGaussResHom v k (v.resMap (iterC k) (iterGaussDVal v k) (iterGaussDVal_iterC v k) c) =
      iterC k c
  | 0, c => by
    obtain ⟨⟨a, ha⟩, rfl⟩ := DVal.toRes_surjective v c
    rfl
  | k + 1, c => by
    obtain ⟨⟨a, ha⟩, rfl⟩ := DVal.toRes_surjective v c
    change ratFuncMap (iterGaussResHom v k)
      ((iterGaussDVal v k).gaussResHom
        ((iterGaussDVal v k).gaussDVal.toRes ⟨RatFunc.C (iterC k a), _⟩)) =
      RatFunc.C (iterC k (v.toRes ⟨a, ha⟩))
    have hstep : (iterGaussDVal v k).gaussDVal.toRes ⟨RatFunc.C (iterC k a),
        by change (0 : WithTop ℤ) ≤ _; rw [(iterGaussDVal v k).gaussDVal_C, iterGaussDVal_iterC v k]; exact ha⟩ =
        (iterGaussDVal v k).resMap RatFunc.C (iterGaussDVal v k).gaussDVal (iterGaussDVal v k).gaussDVal_C
          (v.resMap (iterC k) (iterGaussDVal v k) (iterGaussDVal_iterC v k) (v.toRes ⟨a, ha⟩)) := rfl
    rw [hstep, (iterGaussDVal v k).gaussResHom_resMap, ratFuncMap_C, iterGaussResHom_resMap v k]

section IrredVal

variable {F : Type*} [Field F] {π : F[X]} (hπ : Irreducible π)
include hπ

lemma irred_ne_zero : π ≠ 0 := hπ.ne_zero

lemma irred_natDegree_pos : 0 < π.natDegree := by
  by_contra h0
  have hd : π.natDegree = 0 := by omega
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hd
  have hcne : c ≠ 0 := fun h => hπ.ne_zero (by rw [← hc, h, map_zero])
  exact hπ.not_isUnit (by rw [← hc]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hcne))

/-- `π`-adic valuation on nonzero polynomials `p : F[X]` via `Nat.find`. -/
def irredPolyVal (p : F[X]) : ℕ :=
  if hp : p = 0 then 0
  else Nat.find (show ∃ k : ℕ, ¬ π ^ (k + 1) ∣ p by
    refine ⟨p.natDegree, fun hdvd => ?_⟩
    have hle := Polynomial.natDegree_le_of_dvd hdvd hp
    rw [Polynomial.natDegree_pow] at hle
    have hdeg := irred_natDegree_pos hπ
    nlinarith)

lemma irredPolyVal_spec {p : F[X]} (hp : p ≠ 0) :
    π ^ irredPolyVal hπ p ∣ p ∧ ¬ π ^ (irredPolyVal hπ p + 1) ∣ p := by
  have hex : ∃ k : ℕ, ¬ π ^ (k + 1) ∣ p := ⟨p.natDegree, fun hdvd => by
    have hle := Polynomial.natDegree_le_of_dvd hdvd hp
    rw [Polynomial.natDegree_pow] at hle
    have hdeg := irred_natDegree_pos hπ
    nlinarith⟩
  have hdef : irredPolyVal hπ p = Nat.find hex := by simp [irredPolyVal, hp]
  rw [hdef]
  refine ⟨?_, Nat.find_spec hex⟩
  cases h : Nat.find hex with
  | zero => simp
  | succ m =>
    have hlt : m < Nat.find hex := by omega
    have hmin := Nat.find_min hex hlt
    push Not at hmin
    exact hmin

lemma irredPolyVal_eq_of_dvd {p : F[X]} (hp : p ≠ 0) {k : ℕ}
    (h1 : π ^ k ∣ p) (h2 : ¬ π ^ (k + 1) ∣ p) : irredPolyVal hπ p = k := by
  obtain ⟨hd1, hd2⟩ := irredPolyVal_spec hπ hp
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hd2 (dvd_trans (pow_dvd_pow π (by omega)) h1)
  · exact h2 (dvd_trans (pow_dvd_pow π (by omega)) hd1)

lemma irredPolyVal_self : irredPolyVal hπ π = 1 := by
  apply irredPolyVal_eq_of_dvd hπ hπ.ne_zero (by simp)
  intro hdvd
  have hle := Polynomial.natDegree_le_of_dvd hdvd hπ.ne_zero
  rw [Polynomial.natDegree_pow] at hle
  have hdeg := irred_natDegree_pos hπ
  omega

lemma irredPolyVal_one : irredPolyVal hπ 1 = 0 := by
  apply irredPolyVal_eq_of_dvd hπ one_ne_zero (by simp)
  intro hdvd; rw [pow_one] at hdvd; exact hπ.not_isUnit (isUnit_of_dvd_one hdvd)

lemma irredPolyVal_mul {p q : F[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    irredPolyVal hπ (p * q) = irredPolyVal hπ p + irredPolyVal hπ q := by
  obtain ⟨⟨p0, hp0⟩, hnp⟩ := irredPolyVal_spec hπ hp
  obtain ⟨⟨q0, hq0⟩, hnq⟩ := irredPolyVal_spec hπ hq
  refine irredPolyVal_eq_of_dvd hπ (mul_ne_zero hp hq) ?_ ?_
  · refine ⟨p0 * q0, ?_⟩
    conv_lhs => rw [hp0, hq0]
    rw [pow_add]; ring
  · intro ⟨r, hr⟩
    have hcancel : π * r = p0 * q0 := by
      apply mul_left_cancel₀ (pow_ne_zero (irredPolyVal hπ p + irredPolyVal hπ q) hπ.ne_zero)
      calc π ^ (irredPolyVal hπ p + irredPolyVal hπ q) * (π * r)
          = π ^ (irredPolyVal hπ p + irredPolyVal hπ q + 1) * r := by rw [pow_succ]; ring
        _ = p * q := hr.symm
        _ = π ^ (irredPolyVal hπ p + irredPolyVal hπ q) * (p0 * q0) := by
            conv_lhs => rw [hp0, hq0]
            rw [pow_add]; ring
    have hdvd_pq : π ∣ p0 * q0 := ⟨r, hcancel.symm⟩
    rcases hπ.prime.dvd_or_dvd hdvd_pq with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact hnp ⟨s, by (conv_lhs => rw [hp0, hs]); rw [pow_succ]; ring⟩
    · exact hnq ⟨s, by (conv_lhs => rw [hq0, hs]); rw [pow_succ]; ring⟩

lemma irredPolyVal_add_ge {p q : F[X]} (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p + q ≠ 0) :
    min (irredPolyVal hπ p) (irredPolyVal hπ q) ≤ irredPolyVal hπ (p + q) := by
  let m := min (irredPolyVal hπ p) (irredPolyVal hπ q)
  have hdvd_p : π ^ m ∣ p := dvd_trans (pow_dvd_pow π (min_le_left _ _)) (irredPolyVal_spec hπ hp).1
  have hdvd_q : π ^ m ∣ q := dvd_trans (pow_dvd_pow π (min_le_right _ _)) (irredPolyVal_spec hπ hq).1
  have hdvd_sum : π ^ m ∣ p + q := dvd_add hdvd_p hdvd_q
  by_contra hlt; push Not at hlt
  exact (irredPolyVal_spec hπ hpq).2 (dvd_trans (pow_dvd_pow π (by omega)) hdvd_sum)

/-- The `π`-adic discrete valuation on `RatFunc F`. -/
def irredDVal : DVal (RatFunc F) where
  val x := if x = 0 then ⊤
    else WithTop.some ((irredPolyVal hπ x.num : ℤ) - (irredPolyVal hπ x.denom : ℤ))
  val_zero := by simp
  val_eq_top x := by by_cases hx : x = 0 <;> simp [hx]
  val_mul x y := by
    by_cases hx : x = 0
    · subst hx; simp
    by_cases hy : y = 0
    · subst hy; simp
    have hxy : x * y ≠ 0 := mul_ne_zero hx hy
    simp only [hx, hy, hxy, ↓reduceIte, ← WithTop.coe_add, WithTop.coe_eq_coe]
    have hrel : (x * y).num * (x.denom * y.denom) = (x.num * y.num) * (x * y).denom := by
      apply IsFractionRing.injective F[X] (RatFunc F)
      simp only [map_mul, DVal.ratFunc_num_eq]; ring
    have hnx : x.num ≠ 0 := fun h => hx (by rw [← RatFunc.num_div_denom x, h, map_zero, zero_div])
    have hny : y.num ≠ 0 := fun h => hy (by rw [← RatFunc.num_div_denom y, h, map_zero, zero_div])
    have hnxy : (x * y).num ≠ 0 := fun h => hxy (by rw [← RatFunc.num_div_denom (x * y), h, map_zero, zero_div])
    have hv := congrArg (irredPolyVal hπ) hrel
    rw [irredPolyVal_mul hπ hnxy (mul_ne_zero (RatFunc.denom_ne_zero x) (RatFunc.denom_ne_zero y)),
      irredPolyVal_mul hπ (RatFunc.denom_ne_zero x) (RatFunc.denom_ne_zero y),
      irredPolyVal_mul hπ (mul_ne_zero hnx hny) (RatFunc.denom_ne_zero (x * y)),
      irredPolyVal_mul hπ hnx hny] at hv
    omega
  val_add_ge x y := by
    by_cases hx : x = 0
    · subst hx; simp
    by_cases hy : y = 0
    · subst hy; simp
    by_cases hxy : x + y = 0
    · rw [hxy]; simp
    simp only [hx, hy, hxy, ↓reduceIte]
    have hrel : (x + y).num * (x.denom * y.denom) = (x.num * y.denom + y.num * x.denom) * (x + y).denom := by
      apply IsFractionRing.injective F[X] (RatFunc F)
      simp only [map_mul, map_add, DVal.ratFunc_num_eq]; ring
    have hnx : x.num ≠ 0 := fun h => hx (by rw [← RatFunc.num_div_denom x, h, map_zero, zero_div])
    have hny : y.num ≠ 0 := fun h => hy (by rw [← RatFunc.num_div_denom y, h, map_zero, zero_div])
    have hnxy : (x + y).num ≠ 0 := fun h => hxy (by rw [← RatFunc.num_div_denom (x + y), h, map_zero, zero_div])
    have hsum_ne : x.num * y.denom + y.num * x.denom ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hrel
      exact mul_ne_zero hnxy (mul_ne_zero (RatFunc.denom_ne_zero x) (RatFunc.denom_ne_zero y)) hrel
    have hge := irredPolyVal_add_ge hπ (mul_ne_zero hnx (RatFunc.denom_ne_zero y))
      (mul_ne_zero hny (RatFunc.denom_ne_zero x)) hsum_ne
    rw [irredPolyVal_mul hπ hnx (RatFunc.denom_ne_zero y),
      irredPolyVal_mul hπ hny (RatFunc.denom_ne_zero x)] at hge
    have hv := congrArg (irredPolyVal hπ) hrel
    rw [irredPolyVal_mul hπ hnxy (mul_ne_zero (RatFunc.denom_ne_zero x) (RatFunc.denom_ne_zero y)),
      irredPolyVal_mul hπ (RatFunc.denom_ne_zero x) (RatFunc.denom_ne_zero y),
      irredPolyVal_mul hπ hsum_ne (RatFunc.denom_ne_zero (x + y))] at hv
    rw [← WithTop.coe_min, WithTop.coe_le_coe]
    omega
  exists_one := by
    refine ⟨algebraMap F[X] (RatFunc F) π, ?_⟩
    have hne : algebraMap F[X] (RatFunc F) π ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr hπ.ne_zero
    simp [hne, RatFunc.num_algebraMap, RatFunc.denom_algebraMap,
      irredPolyVal_self hπ, irredPolyVal_one hπ]

lemma irredDVal_algebraMap (p : F[X]) (hp : p ≠ 0) :
    (irredDVal hπ).val (algebraMap F[X] (RatFunc F) p) = ((irredPolyVal hπ p : ℤ) : WithTop ℤ) := by
  have hne : algebraMap F[X] (RatFunc F) p ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr hp
  change (if algebraMap F[X] (RatFunc F) p = 0 then ⊤
    else WithTop.some ((irredPolyVal hπ (algebraMap F[X] (RatFunc F) p).num : ℤ) -
      (irredPolyVal hπ (algebraMap F[X] (RatFunc F) p).denom : ℤ))) = _
  simp [hne, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, irredPolyVal_one hπ]

lemma irredDVal_C {c : F} (hc : c ≠ 0) :
    (irredDVal hπ).val (RatFunc.C c) = (0 : ℤ) := by
  rw [← RatFunc.algebraMap_C, irredDVal_algebraMap hπ _ (Polynomial.C_ne_zero.mpr hc)]
  have h0 : irredPolyVal hπ (Polynomial.C c) = 0 := by
    apply irredPolyVal_eq_of_dvd hπ (Polynomial.C_ne_zero.mpr hc) (by simp)
    intro hdvd; rw [pow_one] at hdvd
    exact hπ.not_isUnit (isUnit_of_dvd_unit hdvd (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)))
  simp [h0]

lemma irredDVal_self : (irredDVal hπ).val (algebraMap F[X] (RatFunc F) π) = (1 : ℤ) := by
  rw [irredDVal_algebraMap hπ π hπ.ne_zero, irredPolyVal_self hπ]; simp

/-- Residue field map `(irredDVal hπ).ResField →+* AdjoinRoot π`. -/
def irredResHom : (irredDVal hπ).ResField →+* AdjoinRoot π := by
  haveI : Fact (Irreducible π) := ⟨hπ⟩
  let mk : F[X] →+* AdjoinRoot π := AdjoinRoot.mk π
  have hmk_zero_iff : ∀ p : F[X], mk p = 0 ↔ π ∣ p := fun p => AdjoinRoot.mk_eq_zero
  -- For x ∈ (irredDVal hπ).intRing, x.num / x.denom is reduced, so ¬ π ∣ x.denom!
  have hden_ndvd : ∀ x : (irredDVal hπ).intRing, ¬ π ∣ x.1.denom := by
    intro x hdvd
    by_cases hx0 : x.1 = 0
    · rw [hx0, RatFunc.denom_zero] at hdvd
      exact hπ.not_isUnit (isUnit_of_dvd_one hdvd)
    · have hnx : x.1.num ≠ 0 := fun h => hx0 (by rw [← RatFunc.num_div_denom x.1, h, map_zero, zero_div])
      have hden_pos : 1 ≤ irredPolyVal hπ x.1.denom := by
        by_contra h0
        have h0' : irredPolyVal hπ x.1.denom = 0 := by omega
        have := (irredPolyVal_spec hπ (RatFunc.denom_ne_zero x.1)).2
        rw [h0', zero_add, pow_one] at this
        exact this hdvd
      have hxge : (0 : WithTop ℤ) ≤ (irredDVal hπ).val x.1 := x.2
      change (0 : WithTop ℤ) ≤ (if x.1 = 0 then ⊤ else WithTop.some ((irredPolyVal hπ x.1.num : ℤ) - (irredPolyVal hπ x.1.denom : ℤ))) at hxge
      simp only [hx0, ↓reduceIte, ← WithTop.coe_zero, WithTop.coe_le_coe] at hxge
      have hnum_pos : 1 ≤ irredPolyVal hπ x.1.num := by omega
      have hnum_dvd : π ∣ x.1.num := dvd_trans (dvd_pow_self π (by omega)) (irredPolyVal_spec hπ hnx).1
      obtain ⟨s, t, hst⟩ := RatFunc.isCoprime_num_denom x.1
      have h1 : π ∣ 1 := by rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right hnum_dvd s) (dvd_mul_of_dvd_right hdvd t)
      exact hπ.not_isUnit (isUnit_of_dvd_one h1)
  let raw : (irredDVal hπ).intRing → AdjoinRoot π := fun x => mk x.1.num / mk x.1.denom
  have hraw_eq : ∀ (x : (irredDVal hπ).intRing) (p q : F[X]), ¬ π ∣ q →
      x.1 * algebraMap F[X] (RatFunc F) q = algebraMap F[X] (RatFunc F) p →
      raw x = mk p / mk q := by
    intro x p q hq heq
    have hq_ne : mk q ≠ 0 := fun h => hq ((hmk_zero_iff q).mp h)
    have hd_ne : mk x.1.denom ≠ 0 := fun h => hden_ndvd x ((hmk_zero_iff x.1.denom).mp h)
    dsimp only [raw]
    rw [div_eq_div_iff hd_ne hq_ne, ← map_mul, ← map_mul]
    congr 1
    apply IsFractionRing.injective F[X] (RatFunc F)
    simp only [map_mul, DVal.ratFunc_num_eq, ← heq]; ring
  let homRing : (irredDVal hπ).intRing →+* AdjoinRoot π :=
    { toFun := raw
      map_one' := by
        rw [hraw_eq 1 1 1 (fun h => hπ.not_isUnit (isUnit_of_dvd_one h)) (by simp)]
        simp
      map_zero' := by
        rw [hraw_eq 0 0 1 (fun h => hπ.not_isUnit (isUnit_of_dvd_one h)) (by simp)]
        simp
      map_add' := fun x y => by
        have hdx : ¬ π ∣ x.1.denom := hden_ndvd x
        have hdy : ¬ π ∣ y.1.denom := hden_ndvd y
        have hdxy : ¬ π ∣ x.1.denom * y.1.denom := fun h => (hπ.prime.dvd_or_dvd h).elim hdx hdy
        rw [hraw_eq (x + y) (x.1.num * y.1.denom + y.1.num * x.1.denom) (x.1.denom * y.1.denom) hdxy (by
          change (x.1 + y.1) * _ = _; simp only [map_add, map_mul, DVal.ratFunc_num_eq]; ring)]
        have hmx : mk x.1.denom ≠ 0 := fun h => hdx ((hmk_zero_iff _).mp h)
        have hmy : mk y.1.denom ≠ 0 := fun h => hdy ((hmk_zero_iff _).mp h)
        dsimp only [raw]; simp only [map_add, map_mul]; field_simp [hmx, hmy]
      map_mul' := fun x y => by
        have hdx : ¬ π ∣ x.1.denom := hden_ndvd x
        have hdy : ¬ π ∣ y.1.denom := hden_ndvd y
        have hdxy : ¬ π ∣ x.1.denom * y.1.denom := fun h => (hπ.prime.dvd_or_dvd h).elim hdx hdy
        rw [hraw_eq (x * y) (x.1.num * y.1.num) (x.1.denom * y.1.denom) hdxy (by
          change (x.1 * y.1) * _ = _; simp only [map_mul, DVal.ratFunc_num_eq]; ring)]
        dsimp only [raw]; simp only [map_mul, mul_div_mul_comm] }
  exact Ideal.Quotient.lift (irredDVal hπ).maxIdeal homRing (fun x hx => by
    change raw x = 0
    dsimp only [raw]
    by_cases hx0 : x.1 = 0
    · simp [hx0]
    · have hnx : x.1.num ≠ 0 := fun h => hx0 (by rw [← RatFunc.num_div_denom x.1, h, map_zero, zero_div])
      have hxgt : (0 : WithTop ℤ) < (irredDVal hπ).val x.1 := hx
      change (0 : WithTop ℤ) < (if x.1 = 0 then ⊤ else WithTop.some ((irredPolyVal hπ x.1.num : ℤ) - (irredPolyVal hπ x.1.denom : ℤ))) at hxgt
      simp only [hx0, ↓reduceIte, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hxgt
      have hnum_pos : 1 ≤ irredPolyVal hπ x.1.num := by omega
      have hnum_dvd : π ∣ x.1.num := dvd_trans (dvd_pow_self π (by omega)) (irredPolyVal_spec hπ hnx).1
      rw [(hmk_zero_iff x.1.num).mpr hnum_dvd, zero_div])

lemma irredResHom_algebraMap (p : F[X]) (hp : (0 : WithTop ℤ) ≤ (irredDVal hπ).val (algebraMap F[X] (RatFunc F) p)) :
    irredResHom hπ ((irredDVal hπ).toRes ⟨algebraMap F[X] (RatFunc F) p, hp⟩) = AdjoinRoot.mk π p := by
  have : Fact (Irreducible π) := ⟨hπ⟩
  unfold irredResHom
  simp only [DVal.toRes, Ideal.Quotient.lift_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    RatFunc.num_algebraMap, RatFunc.denom_algebraMap, map_one, div_one]

lemma irredResHom_C (c : F) (hc : (0 : WithTop ℤ) ≤ (irredDVal hπ).val (RatFunc.C c)) :
    irredResHom hπ ((irredDVal hπ).toRes ⟨RatFunc.C c, hc⟩) = AdjoinRoot.of π c := by
  have h1 := irredResHom_algebraMap hπ (Polynomial.C c) (by rwa [RatFunc.algebraMap_C])
  have h2 : (⟨RatFunc.C c, hc⟩ : (irredDVal hπ).intRing) =
      ⟨algebraMap F[X] (RatFunc F) (Polynomial.C c), by rwa [RatFunc.algebraMap_C]⟩ :=
    Subtype.ext (RatFunc.algebraMap_C c).symm
  rw [h2, h1]; rfl

end IrredVal

section EllFuncDef

/-- The cubic polynomial `X(X-1)(X-λ)` in `RatFunc ℂ`. -/
def ellCubic (lam : ℂ) : RatFunc ℂ :=
  RatFunc.X * (RatFunc.X - 1) * (RatFunc.X - RatFunc.C lam)

/-- The elliptic curve defining polynomial `Y^2 - X(X-1)(X-λ)` over `RatFunc ℂ`. -/
def ellPoly (lam : ℂ) : (RatFunc ℂ)[X] :=
  Polynomial.X ^ 2 - Polynomial.C (ellCubic lam)

lemma ellCubic_not_square (lam : ℂ) : ¬ IsSquare (ellCubic lam) := by
  rintro ⟨s, hs⟩
  have hcubic : ellCubic lam = algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - Polynomial.C lam)) := by
    simp [ellCubic, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  have hX1ne : (Polynomial.X - (1 : ℂ[X])) ≠ 0 := by
    rw [← Polynomial.C_1]; exact Polynomial.X_sub_C_ne_zero 1
  have hX1deg : (Polynomial.X - (1 : ℂ[X])).natDegree = 1 := by
    rw [← Polynomial.C_1, Polynomial.natDegree_X_sub_C]
  have hcub_ne : Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - Polynomial.C lam) ≠ 0 :=
    mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero hX1ne) (Polynomial.X_sub_C_ne_zero lam)
  have hdeg_cub : (Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - Polynomial.C lam)).natDegree = 3 := by
    rw [Polynomial.natDegree_mul (mul_ne_zero Polynomial.X_ne_zero hX1ne) (Polynomial.X_sub_C_ne_zero lam),
      Polynomial.natDegree_mul Polynomial.X_ne_zero hX1ne,
      Polynomial.natDegree_X, hX1deg, Polynomial.natDegree_X_sub_C]
  have hsne : s ≠ 0 := by
    intro h0; rw [h0, mul_zero, hcubic] at hs
    have hpoly : Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - Polynomial.C lam) = 0 :=
      IsFractionRing.injective ℂ[X] (RatFunc ℂ) (by simpa using hs)
    exact hcub_ne hpoly
  have hnum_ne : s.num ≠ 0 := fun h0 => hsne (by rw [← RatFunc.num_div_denom s, h0, map_zero, zero_div])
  have hrel : (Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - Polynomial.C lam)) * s.denom ^ 2 = s.num ^ 2 := by
    apply IsFractionRing.injective ℂ[X] (RatFunc ℂ)
    simp only [map_mul, map_pow, ← hcubic, DVal.ratFunc_num_eq]
    linear_combination (algebraMap ℂ[X] (RatFunc ℂ) s.denom ^ 2) * hs
  have hdeg := congrArg Polynomial.natDegree hrel
  rw [Polynomial.natDegree_mul hcub_ne (pow_ne_zero 2 (RatFunc.denom_ne_zero s)), hdeg_cub,
    Polynomial.natDegree_pow, Polynomial.natDegree_pow] at hdeg
  omega

lemma ellPoly_irreducible (lam : ℂ) : Irreducible (ellPoly lam) := by
  have hmonic : (ellPoly lam).Monic := Polynomial.monic_X_pow_sub_C (ellCubic lam) (by norm_num)
  have hdeg : (ellPoly lam).natDegree = 2 := by
    simp [ellPoly, Polynomial.natDegree_X_pow_sub_C]
  rw [irreducible_iff]
  refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun p q hpq => ?_⟩
  have hp0 : p ≠ 0 := fun h => by rw [h, zero_mul] at hpq; exact hmonic.ne_zero hpq
  have hq0 : q ≠ 0 := fun h => by rw [h, mul_zero] at hpq; exact hmonic.ne_zero hpq
  have hsum := congrArg Polynomial.natDegree hpq
  rw [hdeg, Polynomial.natDegree_mul hp0 hq0] at hsum
  by_cases hp : p.natDegree = 0
  · left; obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hp
    rw [← hc]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h => hp0 (by rw [← hc, h, map_zero])))
  · by_cases hq : q.natDegree = 0
    · right; obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hq
      rw [← hc]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h => hq0 (by rw [← hc, h, map_zero])))
    · exfalso
      have hp1 : p.natDegree = 1 := by omega
      -- A degree-1 factor gives a root of ellPoly lam in RatFunc ℂ, contradicting ellCubic_not_square!
      let r : RatFunc ℂ := -(p.coeff 0) / p.coeff 1
      have hp1_ne : p.coeff 1 ≠ 0 := by
        rw [← hp1]; exact Polynomial.leadingCoeff_ne_zero.mpr hp0
      have hp_eval : p.eval r = 0 := by
        have hpeq : p = Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) := by
          ext i; match i with
          | 0 => simp
          | 1 => simp
          | i + 2 => rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
        rw [hpeq]; simp [r]; field_simp [hp1_ne]; ring
      have heval := congrArg (Polynomial.eval r) hpq
      rw [Polynomial.eval_mul, hp_eval, zero_mul] at heval
      simp only [ellPoly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        sub_eq_zero] at heval
      exact ellCubic_not_square lam ⟨r, by rw [← sq, ← heval]⟩

/-- The elliptic function field `ℂ(E_λ) = ℂ(X)[Y] / (Y^2 - X(X-1)(X-λ))`. -/
abbrev EllFunc (lam : ℂ) := AdjoinRoot (ellPoly lam)

instance instFieldEllFunc (lam : ℂ) : Field (EllFunc lam) := by
  haveI : Fact (Irreducible (ellPoly lam)) := ⟨ellPoly_irreducible lam⟩
  exact AdjoinRoot.instField

instance instAlgebraComplexEllFunc (lam : ℂ) : Algebra ℂ (EllFunc lam) :=
  ((AdjoinRoot.of (ellPoly lam)).comp (RatFunc.C : ℂ →+* RatFunc ℂ)).toAlgebra

lemma ellFunc_X_not_square (lam : ℂ) (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1) :
    ¬ IsSquare (AdjoinRoot.of (ellPoly lam) RatFunc.X) := by
  rintro ⟨z, hz⟩
  -- Every element of AdjoinRoot (ellPoly lam) is of (a) + of (b) * root
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
  have hdeg_ell : (ellPoly lam).natDegree = 2 := by simp [ellPoly, Polynomial.natDegree_X_pow_sub_C]
  have hmonic : (ellPoly lam).Monic := Polynomial.monic_X_pow_sub_C (ellCubic lam) (by norm_num)
  let r := p %ₘ ellPoly lam
  have hr_eq : AdjoinRoot.mk (ellPoly lam) p = AdjoinRoot.mk (ellPoly lam) r := by
    have hdiv := Polynomial.modByMonic_add_div p (ellPoly lam)
    rw [← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]
    exact ⟨p /ₘ ellPoly lam, by linear_combination hdiv.symm⟩
  rw [hr_eq] at hz
  have hr_deg : r.natDegree < 2 := by
    by_cases hr0 : r = 0
    · rw [hr0, Polynomial.natDegree_zero]; norm_num
    · have hlt := Polynomial.degree_modByMonic_lt p hmonic
      rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hmonic.ne_zero, hdeg_ell] at hlt
      exact WithBot.coe_lt_coe.mp hlt
  let a := r.coeff 0
  let b := r.coeff 1
  have hr_lin : r = Polynomial.C b * Polynomial.X + Polynomial.C a := by
    ext i; match i with
    | 0 => simp [a]
    | 1 => simp [b]
    | i + 2 => rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  rw [hr_lin] at hz
  -- Now (C b * X + C a)^2 - C RatFunc.X is divisible by X^2 - C (ellCubic lam)
  have hdvd : ellPoly lam ∣ (Polynomial.C b * Polynomial.X + Polynomial.C a) ^ 2 - Polynomial.C RatFunc.X := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, sq, ← hz]; exact sub_self _
  have hrem : (Polynomial.C b * Polynomial.X + Polynomial.C a) ^ 2 - Polynomial.C RatFunc.X =
      Polynomial.C (b ^ 2) * ellPoly lam +
      (Polynomial.C (2 * a * b) * Polynomial.X + Polynomial.C (a ^ 2 + b ^ 2 * ellCubic lam - RatFunc.X)) := by
    simp only [ellPoly, map_mul, map_pow, map_add, map_sub, map_ofNat]; ring
  rw [hrem] at hdvd
  have hdvd2 : ellPoly lam ∣ Polynomial.C (2 * a * b) * Polynomial.X +
      Polynomial.C (a ^ 2 + b ^ 2 * ellCubic lam - RatFunc.X) :=
    (dvd_add_right (dvd_mul_left _ _)).mp hdvd
  have hzero : Polynomial.C (2 * a * b) * Polynomial.X +
      Polynomial.C (a ^ 2 + b ^ 2 * ellCubic lam - RatFunc.X) = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd2 hne
    have h1 : (Polynomial.C (2 * a * b) * Polynomial.X +
        Polynomial.C (a ^ 2 + b ^ 2 * ellCubic lam - RatFunc.X)).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      · rw [Polynomial.natDegree_C]; omega
    omega
  have hc1 : 2 * a * b = 0 := by
    have := congrArg (fun q => q.coeff 1) hzero
    rwa [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_of_ne_zero one_ne_zero,
      add_zero, Polynomial.coeff_zero] at this
  have hc0 : a ^ 2 + b ^ 2 * ellCubic lam - RatFunc.X = 0 := by
    have := congrArg (fun q => q.coeff 0) hzero
    rwa [Polynomial.coeff_add, Polynomial.coeff_mul_X_zero, zero_add, Polynomial.coeff_C_zero,
      Polynomial.coeff_zero] at this
  have h2ne : (2 : RatFunc ℂ) ≠ 0 := by norm_num
  rcases mul_eq_zero.mp hc1 with h2a | hb0
  · have ha0 : a = 0 := (mul_eq_zero.mp h2a).resolve_left h2ne
    rw [ha0, zero_pow two_ne_zero, zero_add, sub_eq_zero] at hc0
    -- b^2 * X(X-1)(X-lam) = X => b^2 * (X-1)(X-lam) = 1
    have hXne : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
    have hb2 : b ^ 2 * ((RatFunc.X - 1) * (RatFunc.X - RatFunc.C lam)) = 1 := by
      apply mul_left_cancel₀ hXne
      have : b ^ 2 * ellCubic lam = RatFunc.X := hc0
      simp only [ellCubic] at this
      linear_combination this
    have hbne : b ≠ 0 := fun h => by rw [h, zero_pow two_ne_zero, zero_mul] at hb2; exact zero_ne_one hb2
    have hnum_ne : b.num ≠ 0 := fun h => hbne (by rw [← RatFunc.num_div_denom b, h, map_zero, zero_div])
    have hrel : b.num ^ 2 * ((Polynomial.X - 1) * (Polynomial.X - Polynomial.C lam)) = b.denom ^ 2 := by
      apply IsFractionRing.injective ℂ[X] (RatFunc ℂ)
      simp only [map_mul, map_pow, map_sub, map_one, RatFunc.algebraMap_X, RatFunc.algebraMap_C, DVal.ratFunc_num_eq]
      linear_combination (algebraMap ℂ[X] (RatFunc ℂ) b.denom ^ 2) * hb2
    have hcop : IsCoprime (b.num ^ 2) (b.denom ^ 2) := (RatFunc.isCoprime_num_denom b).pow
    have hunit : IsUnit (b.num ^ 2) := by
      have hdvd_b : b.num ^ 2 ∣ b.denom ^ 2 := ⟨(Polynomial.X - 1) * (Polynomial.X - Polynomial.C lam), hrel.symm⟩
      obtain ⟨s, t, hst⟩ := hcop
      obtain ⟨w, hw⟩ := hdvd_b
      exact isUnit_of_dvd_one ⟨s + t * w, by rw [← hst, hw]; ring⟩
    have hnum_deg : b.num.natDegree = 0 := by
      have := Polynomial.natDegree_eq_zero_of_isUnit hunit; rw [Polynomial.natDegree_pow] at this; omega
    obtain ⟨c0, hc0'⟩ := Polynomial.natDegree_eq_zero.mp hnum_deg
    have hc0ne : c0 ≠ 0 := fun h => hnum_ne (by rw [← hc0', h, map_zero])
    -- Now (C c0)^2 * (X - 1) * (X - lam) = b.denom^2, so X - 1 | b.denom^2 => (X - 1)^2 | (X - 1)(X - lam) => lam = 1!
    have hdvd_d2 : (Polynomial.X - 1) ∣ b.denom ^ 2 := ⟨b.num ^ 2 * (Polynomial.X - Polynomial.C lam), by rw [← hrel]; ring⟩
    have hlin_irred : Irreducible (Polynomial.X - (1 : ℂ[X])) := by simpa using Polynomial.irreducible_X_sub_C (1 : ℂ)
    have hdvd_d : (Polynomial.X - 1) ∣ b.denom := by
      rw [sq] at hdvd_d2; exact (hlin_irred.prime.dvd_or_dvd hdvd_d2).elim id id
    obtain ⟨d', hd'⟩ := hdvd_d
    rw [hd', ← hc0'] at hrel
    have hcancel : Polynomial.C c0 ^ 2 * (Polynomial.X - Polynomial.C lam) = (Polynomial.X - 1) * d' ^ 2 := by
      apply mul_left_cancel₀ (show (Polynomial.X - (1 : ℂ[X])) ≠ 0 by simpa using Polynomial.X_sub_C_ne_zero (1 : ℂ))
      linear_combination hrel
    have hev := congrArg (Polynomial.eval (1 : ℂ)) hcancel
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_one, sub_self, zero_mul] at hev
    rcases mul_eq_zero.mp hev with h0 | h0
    · exact pow_ne_zero 2 hc0ne h0
    · exact hlam1 (sub_eq_zero.mp h0).symm
  · -- b = 0 => a^2 = RatFunc.X, impossible by odd degree 1!
    rw [hb0, zero_pow two_ne_zero, zero_mul, add_zero, sub_eq_zero] at hc0
    have hane : a ≠ 0 := fun h => RatFunc.X_ne_zero (by rw [← hc0, h, zero_pow two_ne_zero])
    have hnum_ne : a.num ≠ 0 := fun h => hane (by rw [← RatFunc.num_div_denom a, h, map_zero, zero_div])
    have hrel : a.num ^ 2 = Polynomial.X * a.denom ^ 2 := by
      apply IsFractionRing.injective ℂ[X] (RatFunc ℂ)
      simp only [map_mul, map_pow, RatFunc.algebraMap_X, DVal.ratFunc_num_eq]
      linear_combination (algebraMap ℂ[X] (RatFunc ℂ) a.denom ^ 2) * hc0
    have hdeg := congrArg Polynomial.natDegree hrel
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 (RatFunc.denom_ne_zero a)),
      Polynomial.natDegree_X, Polynomial.natDegree_pow] at hdeg
    omega

end EllFuncDef

end MO306413

/-!
### Section 2B: `mvSnocEquiv`, `mvToIter`, `wLam`, and `fLam` (`HasGenericConic`)
-/

namespace MO306413

open Polynomial
open scoped Classical

/-- Shorthand for `FractionRing (MvPolynomial (Fin n) ℂ)`. -/
abbrev KField (n : ℕ) := FractionRing (MvPolynomial (Fin n) ℂ)

/-- The `i`-th coordinate variable in `KField n`. -/
def mvVar {n : ℕ} (i : Fin n) : KField n :=
  algebraMap (MvPolynomial (Fin n) ℂ) (KField n) (MvPolynomial.X i)

/-- The scalar embedding `ℂ →+* KField n`. -/
def mvC {n : ℕ} (c : ℂ) : KField n :=
  algebraMap ℂ (KField n) c

lemma mvC_eq_algebraMap {n : ℕ} (c : ℂ) :
    mvC (n := n) c = algebraMap (MvPolynomial (Fin n) ℂ) (KField n) (MvPolynomial.C c) := by
  simp [mvC, IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin n) ℂ) (KField n),
    MvPolynomial.algebraMap_eq]

/-- Construct a `RingEquiv` from mutually inverse `RingHom`s. -/
def ringEquivOfHomInv {A B : Type*} [Ring A] [Ring B]
    (f : A →+* B) (g : B →+* A)
    (hfg : f.comp g = RingHom.id B) (hgf : g.comp f = RingHom.id A) : A ≃+* B :=
  { f with
    invFun := g
    left_inv := RingHom.congr_fun hgf
    right_inv := RingHom.congr_fun hfg }

/-- Functorial `RingEquiv` on `RatFunc` induced by a `RingEquiv` of base fields. -/
def ratFuncEquiv {E F : Type*} [Field E] [Field F] (e : E ≃+* F) :
    RatFunc E ≃+* RatFunc F :=
  ringEquivOfHomInv (ratFuncMap e.toRingHom) (ratFuncMap e.symm.toRingHom)
    (by
      apply IsFractionRing.ringHom_ext (A := F[X])
      intro p
      simp only [RingHom.comp_apply, RingHom.id_apply]
      unfold ratFuncMap
      rw [IsFractionRing.lift_algebraMap]
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom]
      rw [IsFractionRing.lift_algebraMap]
      simp [Polynomial.map_map])
    (by
      apply IsFractionRing.ringHom_ext (A := E[X])
      intro p
      simp only [RingHom.comp_apply, RingHom.id_apply]
      unfold ratFuncMap
      rw [IsFractionRing.lift_algebraMap]
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom]
      rw [IsFractionRing.lift_algebraMap]
      simp [Polynomial.map_map])

lemma ratFuncEquiv_C {E F : Type*} [Field E] [Field F] (e : E ≃+* F) (c : E) :
    ratFuncEquiv e (RatFunc.C c) = RatFunc.C (e c) := by
  change ratFuncMap e.toRingHom (RatFunc.C c) = RatFunc.C (e.toRingHom c)
  exact ratFuncMap_C e.toRingHom c

lemma ratFuncEquiv_X {E F : Type*} [Field E] [Field F] (e : E ≃+* F) :
    ratFuncEquiv e RatFunc.X = RatFunc.X := by
  change ratFuncMap e.toRingHom RatFunc.X = RatFunc.X
  exact ratFuncMap_X e.toRingHom

/-- Polynomial-level equivalence `MvPolynomial (Fin (n + 1)) ℂ ≃+* (MvPolynomial (Fin n) ℂ)[X]`. -/
def mvSnocPolyEquiv (n : ℕ) : MvPolynomial (Fin (n + 1)) ℂ ≃+* (MvPolynomial (Fin n) ℂ)[X] :=
  (MvPolynomial.renameEquiv ℂ (finSuccEquivLast (n := n))).toRingEquiv.trans
    (MvPolynomial.optionEquivLeft ℂ (Fin n)).toRingEquiv

/-- Forward map `KField (n + 1) →+* RatFunc (KField n)`. -/
def mvSnocFwd (n : ℕ) : KField (n + 1) →+* RatFunc (KField n) :=
  IsFractionRing.lift
    (g := ((algebraMap (KField n)[X] (RatFunc (KField n))).comp
      (Polynomial.mapRingHom (algebraMap (MvPolynomial (Fin n) ℂ) (KField n)))).comp
      (mvSnocPolyEquiv n).toRingHom)
    (((IsFractionRing.injective (KField n)[X] (RatFunc (KField n))).comp
      (Polynomial.map_injective _ (IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (KField n)))).comp
      (mvSnocPolyEquiv n).injective)

/-- Inclusion `KField n →+* KField (n + 1)` via `Fin.castSucc`. -/
def mvLiftCast (n : ℕ) : KField n →+* KField (n + 1) :=
  IsFractionRing.lift
    (g := (algebraMap (MvPolynomial (Fin (n + 1)) ℂ) (KField (n + 1))).comp
      (MvPolynomial.rename (R := ℂ) (Fin.castSucc : Fin n → Fin (n + 1))).toRingHom)
    ((IsFractionRing.injective (MvPolynomial (Fin (n + 1)) ℂ) (KField (n + 1))).comp
      (MvPolynomial.rename_injective _ (Fin.castSucc_injective n)))

lemma mvSnocFwd_algebraMap (n : ℕ) (p : MvPolynomial (Fin (n + 1)) ℂ) :
    mvSnocFwd n (algebraMap (MvPolynomial (Fin (n + 1)) ℂ) (KField (n + 1)) p) =
      algebraMap (KField n)[X] (RatFunc (KField n))
        ((mvSnocPolyEquiv n p).map (algebraMap (MvPolynomial (Fin n) ℂ) (KField n))) :=
  IsFractionRing.lift_algebraMap _ p

lemma mvSnocFwd_mvC (n : ℕ) (c : ℂ) :
    mvSnocFwd n (mvC c) = RatFunc.C (mvC c) := by
  rw [mvC_eq_algebraMap, mvSnocFwd_algebraMap]
  simp [mvSnocPolyEquiv, mvC_eq_algebraMap, RatFunc.algebraMap_C]

lemma mvSnocFwd_castSucc (n : ℕ) (i : Fin n) :
    mvSnocFwd n (mvVar i.castSucc) = RatFunc.C (mvVar i) := by
  rw [mvVar, mvSnocFwd_algebraMap]
  simp [mvSnocPolyEquiv, mvVar, RatFunc.algebraMap_C]

lemma mvSnocFwd_last (n : ℕ) :
    mvSnocFwd n (mvVar (Fin.last n)) = RatFunc.X := by
  rw [mvVar, mvSnocFwd_algebraMap]
  simp [mvSnocPolyEquiv, RatFunc.algebraMap_X]

lemma mvSnocFwd_comp_liftCast (n : ℕ) :
    (mvSnocFwd n).comp (mvLiftCast n) = RatFunc.C := by
  apply IsFractionRing.ringHom_ext (A := MvPolynomial (Fin n) ℂ)
  intro p
  simp only [RingHom.comp_apply]
  have h1 : mvLiftCast n (algebraMap (MvPolynomial (Fin n) ℂ) (KField n) p) =
      algebraMap (MvPolynomial (Fin (n + 1)) ℂ) (KField (n + 1)) (MvPolynomial.rename Fin.castSucc p) :=
    IsFractionRing.lift_algebraMap _ p
  rw [h1, mvSnocFwd_algebraMap]
  have hopt : ∀ q : MvPolynomial (Fin n) ℂ,
      mvSnocPolyEquiv n (MvPolynomial.rename Fin.castSucc q) = Polynomial.C q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [mvSnocPolyEquiv]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a i ha =>
      rw [map_mul, map_mul, map_mul, ha, MvPolynomial.rename_X]
      have hX : mvSnocPolyEquiv n (MvPolynomial.X i.castSucc) = Polynomial.C (MvPolynomial.X i) := by
        simp [mvSnocPolyEquiv]
      rw [hX]
  rw [hopt p, Polynomial.map_C, RatFunc.algebraMap_C]

/-- Polynomial-level backward map `(KField n)[X] →+* KField (n + 1)`. -/
def mvSnocBwdPoly (n : ℕ) : (KField n)[X] →+* KField (n + 1) :=
  Polynomial.eval₂RingHom (mvLiftCast n) (mvVar (Fin.last n))

lemma mvSnocFwd_comp_bwdPoly (n : ℕ) :
    (mvSnocFwd n).comp (mvSnocBwdPoly n) = algebraMap (KField n)[X] (RatFunc (KField n)) := by
  apply Polynomial.ringHom_ext'
  · ext a
    simp only [RingHom.comp_apply, mvSnocBwdPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      RatFunc.algebraMap_C]
    exact RingHom.congr_fun (mvSnocFwd_comp_liftCast n) a
  · simp only [RingHom.comp_apply, mvSnocBwdPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
      mvSnocFwd_last, RatFunc.algebraMap_X]

lemma mvSnocBwdPoly_injective (n : ℕ) : Function.Injective (mvSnocBwdPoly n) := by
  intro p q hpq
  apply IsFractionRing.injective (KField n)[X] (RatFunc (KField n))
  rw [← mvSnocFwd_comp_bwdPoly n]
  exact congrArg (mvSnocFwd n) hpq

/-- Backward map `RatFunc (KField n) →+* KField (n + 1)`. -/
def mvSnocBwd (n : ℕ) : RatFunc (KField n) →+* KField (n + 1) :=
  IsFractionRing.lift (g := mvSnocBwdPoly n) (mvSnocBwdPoly_injective n)

lemma mvSnocBwd_algebraMap (n : ℕ) (p : (KField n)[X]) :
    mvSnocBwd n (algebraMap (KField n)[X] (RatFunc (KField n)) p) = mvSnocBwdPoly n p :=
  IsFractionRing.lift_algebraMap (mvSnocBwdPoly_injective n) p

lemma mvLiftCast_algebraMap (n : ℕ) (p : MvPolynomial (Fin n) ℂ) :
    mvLiftCast n (algebraMap (MvPolynomial (Fin n) ℂ) (KField n) p) =
      algebraMap (MvPolynomial (Fin (n + 1)) ℂ) (KField (n + 1)) (MvPolynomial.rename Fin.castSucc p) :=
  IsFractionRing.lift_algebraMap _ p

/-- Equivalence `KField (n + 1) ≃+* RatFunc (KField n)` splitting off the last variable. -/
def mvSnocEquiv (n : ℕ) : KField (n + 1) ≃+* RatFunc (KField n) :=
  ringEquivOfHomInv (mvSnocFwd n) (mvSnocBwd n)
    (by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (KField n)[X])
      exact RingHom.ext fun p => by
        simp only [RingHom.comp_apply, RingHom.id_apply, mvSnocBwd_algebraMap]
        exact RingHom.congr_fun (mvSnocFwd_comp_bwdPoly n) p)
    (by
      apply IsFractionRing.ringHom_ext (A := MvPolynomial (Fin (n + 1)) ℂ)
      intro p
      simp only [RingHom.comp_apply, RingHom.id_apply]
      induction p using MvPolynomial.induction_on with
      | C c =>
        rw [← mvC_eq_algebraMap, mvSnocFwd_mvC, ← RatFunc.algebraMap_C, mvSnocBwd_algebraMap]
        simp only [mvSnocBwdPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        rw [mvC_eq_algebraMap, mvLiftCast_algebraMap, MvPolynomial.rename_C, ← mvC_eq_algebraMap]
      | add a b ha hb => simp only [map_add, ha, hb]
      | mul_X a i ha =>
        rw [map_mul, map_mul, map_mul, ha]
        apply congrArg (algebraMap (MvPolynomial (Fin (n + 1)) ℂ) (KField (n + 1)) a * ·)
        refine Fin.lastCases ?_ (fun j => ?_) i
        · change mvSnocBwd n (mvSnocFwd n (mvVar (Fin.last n))) = mvVar (Fin.last n)
          rw [mvSnocFwd_last, ← RatFunc.algebraMap_X, mvSnocBwd_algebraMap]
          simp [mvSnocBwdPoly]
        · change mvSnocBwd n (mvSnocFwd n (mvVar j.castSucc)) = mvVar j.castSucc
          rw [mvSnocFwd_castSucc, ← RatFunc.algebraMap_C, mvSnocBwd_algebraMap]
          simp only [mvSnocBwdPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, mvVar]
          rw [mvLiftCast_algebraMap, MvPolynomial.rename_X])

lemma mvSnocEquiv_mvC (n : ℕ) (c : ℂ) :
    mvSnocEquiv n (mvC c) = RatFunc.C (mvC c) := mvSnocFwd_mvC n c

lemma mvSnocEquiv_castSucc (n : ℕ) (i : Fin n) :
    mvSnocEquiv n (mvVar i.castSucc) = RatFunc.C (mvVar i) := mvSnocFwd_castSucc n i

lemma mvSnocEquiv_last (n : ℕ) :
    mvSnocEquiv n (mvVar (Fin.last n)) = RatFunc.X := mvSnocFwd_last n

lemma mvZeroPoly_injective :
    Function.Injective (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)).toRingHom :=
  fun _ _ h => (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)).injective h

/-- Forward map `KField 0 →+* ℂ`. -/
def mvZeroFwd : KField 0 →+* ℂ :=
  IsFractionRing.lift (g := (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)).toRingHom) mvZeroPoly_injective

lemma mvZeroFwd_algebraMap (p : MvPolynomial (Fin 0) ℂ) :
    mvZeroFwd (algebraMap (MvPolynomial (Fin 0) ℂ) (KField 0) p) =
      (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)) p :=
  IsFractionRing.lift_algebraMap mvZeroPoly_injective p

/-- Equivalence `KField 0 ≃+* ℂ`. -/
def mvZeroEquiv : KField 0 ≃+* ℂ :=
  ringEquivOfHomInv mvZeroFwd (algebraMap ℂ (KField 0))
    (by
      ext c
      simp only [RingHom.comp_apply, RingHom.id_apply,
        IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 0) ℂ) (KField 0),
        mvZeroFwd_algebraMap]
      exact (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)).commutes c)
    (by
      apply IsFractionRing.ringHom_ext (A := MvPolynomial (Fin 0) ℂ)
      intro p
      simp only [RingHom.comp_apply, RingHom.id_apply, mvZeroFwd_algebraMap]
      let e0 := MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)
      have hp : p = algebraMap ℂ (MvPolynomial (Fin 0) ℂ) (e0 p) := by
        apply e0.injective
        exact (e0.commutes (e0 p)).symm
      conv_rhs => rw [hp]
      rw [← IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 0) ℂ) (KField 0)])

lemma mvZeroEquiv_mvC (c : ℂ) : mvZeroEquiv (mvC c) = c := by
  change mvZeroFwd (algebraMap ℂ (KField 0) c) = c
  rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 0) ℂ) (KField 0), mvZeroFwd_algebraMap]
  exact (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)).commutes c

/-- Equivalence `KField 1 ≃+* RatFunc ℂ`. -/
def mvOneEquiv : KField 1 ≃+* RatFunc ℂ :=
  (mvSnocEquiv 0).trans (ratFuncEquiv mvZeroEquiv)

lemma mvOneEquiv_mvC (c : ℂ) : mvOneEquiv (mvC c) = RatFunc.C c := by
  simp [mvOneEquiv, mvSnocEquiv_mvC, ratFuncEquiv_C, mvZeroEquiv_mvC]

lemma mvOneEquiv_var0 : mvOneEquiv (mvVar (0 : Fin 1)) = RatFunc.X := by
  change ratFuncEquiv mvZeroEquiv (mvSnocEquiv 0 (mvVar (Fin.last 0))) = RatFunc.X
  rw [mvSnocEquiv_last, ratFuncEquiv_X]

/-- Equivalence `KField 2 ≃+* RatFunc (RatFunc ℂ)`. -/
def mvTwoEquiv : KField 2 ≃+* RatFunc (RatFunc ℂ) :=
  (mvSnocEquiv 1).trans (ratFuncEquiv mvOneEquiv)

lemma mvTwoEquiv_mvC (c : ℂ) : mvTwoEquiv (mvC c) = RatFunc.C (RatFunc.C c) := by
  simp [mvTwoEquiv, mvSnocEquiv_mvC, ratFuncEquiv_C, mvOneEquiv_mvC]

lemma mvTwoEquiv_var0 : mvTwoEquiv (mvVar (0 : Fin 2)) = RatFunc.C (RatFunc.X : RatFunc ℂ) := by
  have h0 : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
  rw [h0]
  change ratFuncEquiv mvOneEquiv (mvSnocEquiv 1 (mvVar (0 : Fin 1).castSucc)) = RatFunc.C (RatFunc.X : RatFunc ℂ)
  rw [mvSnocEquiv_castSucc, ratFuncEquiv_C, mvOneEquiv_var0]

lemma mvTwoEquiv_var1 : mvTwoEquiv (mvVar (1 : Fin 2)) = RatFunc.X := by
  have h1 : (1 : Fin 2) = Fin.last 1 := rfl
  rw [h1]
  change ratFuncEquiv mvOneEquiv (mvSnocEquiv 1 (mvVar (Fin.last 1))) = RatFunc.X
  rw [mvSnocEquiv_last, ratFuncEquiv_X]

/-- Equivalence `KField (k + 2) ≃+* IterRatFunc (RatFunc (RatFunc ℂ)) k`. -/
def mvToIter : ∀ k : ℕ, KField (k + 2) ≃+* IterRatFunc (RatFunc (RatFunc ℂ)) k
  | 0 => mvTwoEquiv
  | k + 1 =>
    let e : KField (k + 2) ≃+* IterRatFunc (RatFunc (RatFunc ℂ)) k := mvToIter k
    (mvSnocEquiv (k + 2)).trans (ratFuncEquiv e)

lemma mvToIter_mvC : ∀ (k : ℕ) (c : ℂ),
    mvToIter k (mvC c) = iterC k (RatFunc.C (RatFunc.C c))
  | 0, c => mvTwoEquiv_mvC c
  | k + 1, c => by
    change ratFuncEquiv (mvToIter k) (mvSnocEquiv (k + 2) (mvC c)) =
      RatFunc.C (iterC k (RatFunc.C (RatFunc.C c)))
    rw [mvSnocEquiv_mvC, ratFuncEquiv_C, mvToIter_mvC k c]

lemma mvToIter_var0 : ∀ k : ℕ,
    mvToIter k (mvVar ⟨0, by omega⟩) = iterC k (RatFunc.C (RatFunc.X : RatFunc ℂ))
  | 0 => mvTwoEquiv_var0
  | k + 1 => by
    have h0 : (⟨0, by omega⟩ : Fin (k + 3)) = (⟨0, by omega⟩ : Fin (k + 2)).castSucc := rfl
    rw [h0]
    change ratFuncEquiv (mvToIter k) (mvSnocEquiv (k + 2) (mvVar (⟨0, by omega⟩ : Fin (k + 2)).castSucc)) =
      RatFunc.C (iterC k (RatFunc.C (RatFunc.X : RatFunc ℂ)))
    rw [mvSnocEquiv_castSucc, ratFuncEquiv_C, mvToIter_var0 k]

lemma mvToIter_var1 : ∀ k : ℕ,
    mvToIter k (mvVar ⟨1, by omega⟩) = iterC k RatFunc.X
  | 0 => mvTwoEquiv_var1
  | k + 1 => by
    have h1 : (⟨1, by omega⟩ : Fin (k + 3)) = (⟨1, by omega⟩ : Fin (k + 2)).castSucc := rfl
    rw [h1]
    change ratFuncEquiv (mvToIter k) (mvSnocEquiv (k + 2) (mvVar (⟨1, by omega⟩ : Fin (k + 2)).castSucc)) =
      RatFunc.C (iterC k RatFunc.X)
    rw [mvSnocEquiv_castSucc, ratFuncEquiv_C, mvToIter_var1 k]

/-- Equivalence `KField m ≃+* KField n` from `m = n`. -/
def mvCastEquiv {m n : ℕ} (h : m = n) : KField m ≃+* KField n := by
  subst h; exact RingEquiv.refl _

lemma mvCastEquiv_mvC {m n : ℕ} (h : m = n) (c : ℂ) :
    mvCastEquiv h (mvC c) = mvC c := by subst h; rfl

lemma mvCastEquiv_mvVar {m n : ℕ} (h : m = n) (i : Fin m) :
    mvCastEquiv h (mvVar i) = mvVar (Fin.cast h i) := by subst h; rfl

/-- Equivalence `KField n ≃+* IterRatFunc (RatFunc (RatFunc ℂ)) (n - 2)` for `2 ≤ n`. -/
def mvToIterGe (n : ℕ) (hn : 2 ≤ n) :
    KField n ≃+* IterRatFunc (RatFunc (RatFunc ℂ)) (n - 2) :=
  (mvCastEquiv (by omega : n = n - 2 + 2)).trans (mvToIter (n - 2))

lemma mvToIterGe_mvC (n : ℕ) (hn : 2 ≤ n) (c : ℂ) :
    mvToIterGe n hn (mvC c) = iterC (n - 2) (RatFunc.C (RatFunc.C c)) := by
  simp [mvToIterGe, mvCastEquiv_mvC, mvToIter_mvC]

lemma mvToIterGe_var0 (n : ℕ) (hn : 2 ≤ n) :
    mvToIterGe n hn (mvVar ⟨0, by omega⟩) = iterC (n - 2) (RatFunc.C (RatFunc.X : RatFunc ℂ)) := by
  simp only [mvToIterGe, RingEquiv.trans_apply, mvCastEquiv_mvVar]
  exact mvToIter_var0 (n - 2)

lemma mvToIterGe_var1 (n : ℕ) (hn : 2 ≤ n) :
    mvToIterGe n hn (mvVar ⟨1, by omega⟩) = iterC (n - 2) RatFunc.X := by
  simp only [mvToIterGe, RingEquiv.trans_apply, mvCastEquiv_mvVar]
  exact mvToIter_var1 (n - 2)

/-- The defining element `p_λ = t_1^2 - t_0 (t_0 - 1) (t_0 - λ)` in `KField n` for `2 ≤ n`. -/
def pLam (n : ℕ) (hn : 2 ≤ n) (lam : ℂ) : KField n :=
  mvVar ⟨1, by omega⟩ ^ 2 -
    mvVar ⟨0, by omega⟩ * (mvVar ⟨0, by omega⟩ - 1) * (mvVar ⟨0, by omega⟩ - mvC lam)

lemma mvToIterGe_pLam (n : ℕ) (hn : 2 ≤ n) (lam : ℂ) :
    mvToIterGe n hn (pLam n hn lam) =
      iterC (n - 2) (algebraMap (RatFunc ℂ)[X] (RatFunc (RatFunc ℂ)) (ellPoly lam)) := by
  simp only [pLam, map_sub, map_pow, map_mul, map_one, mvToIterGe_var1, mvToIterGe_var0,
    mvToIterGe_mvC]
  rw [← map_pow, ← map_one (iterC (n - 2)), ← map_sub, ← map_sub, ← map_mul, ← map_mul, ← map_sub]
  congr 1
  simp [ellPoly, ellCubic, RatFunc.algebraMap_X, RatFunc.algebraMap_C]

/-- The discrete valuation `w_λ` on `KField n` (`2 ≤ n`) whose residue field embeds into
`IterRatFunc (EllFunc λ) (n - 2)` and at which `(t_0, p_λ)` is ramified. -/
def wLam (n : ℕ) (hn : 2 ≤ n) (lam : ℂ) : DVal (KField n) :=
  (iterGaussDVal (irredDVal (ellPoly_irreducible lam)) (n - 2)).comap (mvToIterGe n hn)

lemma wLam_val_eq (n : ℕ) (hn : 2 ≤ n) (lam : ℂ) (x : KField n) :
    (wLam n hn lam).val x =
      (iterGaussDVal (irredDVal (ellPoly_irreducible lam)) (n - 2)).val (mvToIterGe n hn x) := rfl

lemma wLam_mvC (n : ℕ) (hn : 2 ≤ n) (lam : ℂ) {c : ℂ} (hc : c ≠ 0) :
    (wLam n hn lam).val (mvC c) = (0 : ℤ) := by
  rw [wLam_val_eq, mvToIterGe_mvC, iterGaussDVal_iterC]
  exact irredDVal_C (ellPoly_irreducible lam) (by
    intro h0; exact hc (RatFunc.C.injective (by simpa using h0)))

lemma wLam_var0 (n : ℕ) (hn : 2 ≤ n) (lam : ℂ) :
    (wLam n hn lam).val (mvVar ⟨0, by omega⟩) = (0 : ℤ) := by
  rw [wLam_val_eq, mvToIterGe_var0, iterGaussDVal_iterC]
  exact irredDVal_C (ellPoly_irreducible lam) RatFunc.X_ne_zero

lemma wLam_pLam (n : ℕ) (hn : 2 ≤ n) (lam : ℂ) :
    (wLam n hn lam).val (pLam n hn lam) = (1 : ℤ) := by
  rw [wLam_val_eq, mvToIterGe_pLam, iterGaussDVal_iterC]
  exact irredDVal_self (ellPoly_irreducible lam)

lemma pLam_ne_zero (n : ℕ) (hn : 2 ≤ n) (lam : ℂ) : pLam n hn lam ≠ 0 := by
  intro h0
  have hv := wLam_pLam n hn lam
  rw [h0, (wLam n hn lam).val_zero] at hv
  exact WithTop.top_ne_coe hv

lemma mvVar_ne_zero {n : ℕ} (i : Fin n) : mvVar i ≠ 0 := by
  intro h0
  have : (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) = 0 :=
    IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (KField n) (by simpa [mvVar] using h0)
  exact MvPolynomial.X_ne_zero i this

/-- Residue field embedding `(wLam n hn lam).ResField →+* IterRatFunc (EllFunc lam) (n - 2)`. -/
def wLamResHom (n : ℕ) (hn : 2 ≤ n) (lam : ℂ) :
    (wLam n hn lam).ResField →+* IterRatFunc (EllFunc lam) (n - 2) :=
  let v0 := irredDVal (ellPoly_irreducible lam)
  let vIter := iterGaussDVal v0 (n - 2)
  let e := mvToIterGe n hn
  (iterRatFuncMap (irredResHom (ellPoly_irreducible lam)) (n - 2)).comp
    ((iterGaussResHom v0 (n - 2)).comp
      ((wLam n hn lam).resMap e.toRingHom vIter (fun _ => rfl)))

lemma wLamResHom_mvC (n : ℕ) (hn : 2 ≤ n) (lam c : ℂ)
    (hc : (0 : WithTop ℤ) ≤ (wLam n hn lam).val (mvC c)) :
    wLamResHom n hn lam ((wLam n hn lam).toRes ⟨mvC c, hc⟩) =
      iterC (n - 2) (algebraMap ℂ (EllFunc lam) c) := by
  unfold wLamResHom
  simp only [RingHom.comp_apply]
  have hmem : (0 : WithTop ℤ) ≤ (irredDVal (ellPoly_irreducible lam)).val (RatFunc.C (RatFunc.C c)) := by
    by_cases hc0 : c = 0
    · subst hc0; simp only [map_zero, DVal.val_zero, le_top]
    · rw [irredDVal_C (ellPoly_irreducible lam) (by intro h; exact hc0 (RatFunc.C.injective (by simpa using h)))]
      exact le_refl _
  have h1 : (wLam n hn lam).resMap (mvToIterGe n hn).toRingHom
      (iterGaussDVal (irredDVal (ellPoly_irreducible lam)) (n - 2)) (fun _ => rfl)
      ((wLam n hn lam).toRes ⟨mvC c, hc⟩) =
      (irredDVal (ellPoly_irreducible lam)).resMap (iterC (n - 2))
        (iterGaussDVal (irredDVal (ellPoly_irreducible lam)) (n - 2))
        (iterGaussDVal_iterC _ (n - 2))
        ((irredDVal (ellPoly_irreducible lam)).toRes ⟨RatFunc.C (RatFunc.C c), hmem⟩) := by
    change (iterGaussDVal (irredDVal (ellPoly_irreducible lam)) (n - 2)).toRes ⟨mvToIterGe n hn (mvC c), _⟩ =
      (iterGaussDVal (irredDVal (ellPoly_irreducible lam)) (n - 2)).toRes ⟨iterC (n - 2) (RatFunc.C (RatFunc.C c)), _⟩
    congr 1; exact Subtype.ext (mvToIterGe_mvC n hn c)
  rw [h1, iterGaussResHom_resMap, iterRatFuncMap_iterC, irredResHom_C]
  rfl

lemma wLamResHom_var0 (n : ℕ) (hn : 2 ≤ n) (lam : ℂ)
    (h0 : (0 : WithTop ℤ) ≤ (wLam n hn lam).val (mvVar ⟨0, by omega⟩)) :
    wLamResHom n hn lam ((wLam n hn lam).toRes ⟨mvVar ⟨0, by omega⟩, h0⟩) =
      iterC (n - 2) (AdjoinRoot.of (ellPoly lam) RatFunc.X) := by
  unfold wLamResHom
  simp only [RingHom.comp_apply]
  have hmem : (0 : WithTop ℤ) ≤ (irredDVal (ellPoly_irreducible lam)).val (RatFunc.C (RatFunc.X : RatFunc ℂ)) := by
    rw [irredDVal_C (ellPoly_irreducible lam) RatFunc.X_ne_zero]; exact le_refl _
  have h1 : (wLam n hn lam).resMap (mvToIterGe n hn).toRingHom
      (iterGaussDVal (irredDVal (ellPoly_irreducible lam)) (n - 2)) (fun _ => rfl)
      ((wLam n hn lam).toRes ⟨mvVar ⟨0, by omega⟩, h0⟩) =
      (irredDVal (ellPoly_irreducible lam)).resMap (iterC (n - 2))
        (iterGaussDVal (irredDVal (ellPoly_irreducible lam)) (n - 2))
        (iterGaussDVal_iterC _ (n - 2))
        ((irredDVal (ellPoly_irreducible lam)).toRes ⟨RatFunc.C (RatFunc.X : RatFunc ℂ), hmem⟩) := by
    change (iterGaussDVal (irredDVal (ellPoly_irreducible lam)) (n - 2)).toRes ⟨mvToIterGe n hn (mvVar ⟨0, by omega⟩), _⟩ =
      (iterGaussDVal (irredDVal (ellPoly_irreducible lam)) (n - 2)).toRes ⟨iterC (n - 2) (RatFunc.C (RatFunc.X : RatFunc ℂ)), _⟩
    congr 1; exact Subtype.ext (mvToIterGe_var0 n hn)
  rw [h1, iterGaussResHom_resMap, iterRatFuncMap_iterC, irredResHom_C]

lemma iterC_isSquare_iff {E : Type*} [Field E] : ∀ (k : ℕ) {a : E},
    IsSquare (iterC k a) → IsSquare a
  | 0, _, h => h
  | k + 1, a, ⟨z, hz⟩ => by
    change RatFunc.C (iterC k a) = z * z at hz
    have hsq : z ^ 2 = RatFunc.C (iterC k a) := (sq z).trans hz.symm
    obtain ⟨c, hc⟩ := DVal.ratFunc_eq_C_of_sq_eq_C (F := IterRatFunc E k) hsq
    rw [hc] at hz
    exact iterC_isSquare_iff k ⟨c, RatFunc.C.injective (hz.trans (map_mul RatFunc.C c c).symm)⟩

lemma wLam_ramified (n : ℕ) (hn : 2 ≤ n) {lam : ℂ} (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1) :
    (wLam n hn lam).Ramified (mvVar ⟨0, by omega⟩) (pLam n hn lam) := by
  refine ⟨mvVar_ne_zero _, pLam_ne_zero n hn lam, pLam n hn lam, wLam_pLam n hn lam, Or.inl ?_⟩
  have hka : (wLam n hn lam).valZ (mvVar ⟨0, by omega⟩) = 0 := by
    simp [DVal.valZ, wLam_var0]
  have hkb : (wLam n hn lam).valZ (pLam n hn lam) = 1 := by
    simp [DVal.valZ, wLam_pLam]
  refine ⟨by rw [hka]; exact ⟨0, by norm_num⟩, by rw [hkb]; exact ⟨0, by norm_num⟩, ?_⟩
  rw [hka, neg_zero, zpow_zero, mul_one]
  rintro ⟨h0, c, hc⟩
  have hsq : IsSquare (iterC (n - 2) (AdjoinRoot.of (ellPoly lam) RatFunc.X)) := by
    refine ⟨wLamResHom n hn lam c, ?_⟩
    rw [← wLamResHom_var0 n hn lam h0, ← hc, sq, map_mul]
  exact ellFunc_X_not_square lam hlam0 hlam1 (iterC_isSquare_iff (n - 2) hsq)

/-!
### Construction of the rational conic bundle `f_λ` and proof of `HasGenericConic`
-/

/-- In `RatFunc E` (with `CharZero E`), `(C A - X^2) / (2 * X)` is transcendental over `E`. -/
lemma ratFunc_transcendental_quad {E : Type*} [Field E] [CharZero E] (A : E)
    (p : E[X]) (hp : p.eval₂ RatFunc.C ((RatFunc.C A - RatFunc.X ^ 2) / (2 * RatFunc.X)) = 0) :
    p = 0 := by
  by_contra hne
  let d := p.natDegree
  have h2X : (2 * RatFunc.X : RatFunc E) ≠ 0 :=
    mul_ne_zero (by norm_num) RatFunc.X_ne_zero
  have hsum_rf : (∑ i ∈ Finset.range (d + 1),
      RatFunc.C (p.coeff i) * (RatFunc.C A - RatFunc.X ^ 2) ^ i * (2 * RatFunc.X) ^ (d - i)) = 0 := by
    have h1 : (2 * RatFunc.X) ^ d *
        p.eval₂ RatFunc.C ((RatFunc.C A - RatFunc.X ^ 2) / (2 * RatFunc.X)) = 0 := by
      rw [hp, mul_zero]
    rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum] at h1
    rw [← h1]
    apply Finset.sum_congr rfl
    intro i hi
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [div_pow]
    have hpow : (2 * RatFunc.X : RatFunc E) ^ d = (2 * RatFunc.X) ^ i * (2 * RatFunc.X) ^ (d - i) := by
      rw [← pow_add, Nat.add_sub_of_le hid]
    have h2Xi : (2 * RatFunc.X : RatFunc E) ^ i ≠ 0 := pow_ne_zero i h2X
    rw [hpow]
    have hmul : (2 * RatFunc.X : RatFunc E) ^ i * (2 * RatFunc.X) ^ (d - i) *
        (RatFunc.C (p.coeff i) * ((RatFunc.C A - RatFunc.X ^ 2) ^ i / (2 * RatFunc.X) ^ i)) =
        RatFunc.C (p.coeff i) * (RatFunc.C A - RatFunc.X ^ 2) ^ i * (2 * RatFunc.X) ^ (d - i) := by
      field_simp [h2Xi]
    exact hmul.symm
  have hsum_poly : (∑ i ∈ Finset.range (d + 1),
      Polynomial.C (p.coeff i) * (Polynomial.C A - Polynomial.X ^ 2) ^ i *
        (2 * Polynomial.X) ^ (d - i)) = 0 := by
    apply IsFractionRing.injective E[X] (RatFunc E)
    rw [map_zero, map_sum]
    convert hsum_rf using 2 with i _
    simp [map_mul, map_pow, map_sub, map_ofNat, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  have hcoeff := congrArg (fun q : E[X] => q.coeff (2 * d)) hsum_poly
  rw [Polynomial.coeff_zero, Polynomial.finset_sum_coeff, Finset.sum_range_succ] at hcoeff
  have hlt_zero : ∀ i ∈ Finset.range d,
      (Polynomial.C (p.coeff i) * (Polynomial.C A - Polynomial.X ^ 2) ^ i *
        (2 * Polynomial.X) ^ (d - i)).coeff (2 * d) = 0 := by
    intro i hi
    have hid : i < d := Finset.mem_range.mp hi
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hdeg1 : (Polynomial.C A - Polynomial.X ^ 2 : E[X]).natDegree ≤ 2 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · rw [Polynomial.natDegree_C]; omega
      · rw [Polynomial.natDegree_X_pow]
    have hdeg2 : (2 * Polynomial.X : E[X]).natDegree ≤ 1 := by
      have h2eq : (2 : E[X]) = Polynomial.C 2 := (map_ofNat Polynomial.C 2).symm
      rw [h2eq]
      exact le_trans (Polynomial.natDegree_C_mul_le 2 Polynomial.X) (by rw [Polynomial.natDegree_X])
    have h1 : (Polynomial.C (p.coeff i) * (Polynomial.C A - Polynomial.X ^ 2) ^ i).natDegree ≤ i * 2 :=
      le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left i hdeg1))
    have h2 : ((2 * Polynomial.X : E[X]) ^ (d - i)).natDegree ≤ (d - i) * 1 :=
      le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left (d - i) hdeg2)
    calc (Polynomial.C (p.coeff i) * (Polynomial.C A - Polynomial.X ^ 2) ^ i *
            (2 * Polynomial.X) ^ (d - i)).natDegree
        ≤ (Polynomial.C (p.coeff i) * (Polynomial.C A - Polynomial.X ^ 2) ^ i).natDegree +
            ((2 * Polynomial.X) ^ (d - i)).natDegree := Polynomial.natDegree_mul_le
      _ ≤ i * 2 + (d - i) * 1 := Nat.add_le_add h1 h2
      _ < 2 * d := by omega
  rw [Finset.sum_eq_zero hlt_zero, zero_add, Nat.sub_self, pow_zero, mul_one,
    Polynomial.coeff_C_mul] at hcoeff
  have hlead : ((Polynomial.C A - Polynomial.X ^ 2 : E[X]) ^ d).coeff (2 * d) = (-1 : E) ^ d := by
    have hdeg_q : (Polynomial.C A - Polynomial.X ^ 2 : E[X]).natDegree = 2 := by
      have h1 : (Polynomial.C A - Polynomial.X ^ 2 : E[X]) = -(Polynomial.X ^ 2 - Polynomial.C A) := by ring
      rw [h1, Polynomial.natDegree_neg, Polynomial.natDegree_X_pow_sub_C]
    have hlc_q : (Polynomial.C A - Polynomial.X ^ 2 : E[X]).leadingCoeff = -1 := by
      have h1 : (Polynomial.C A - Polynomial.X ^ 2 : E[X]) = -(Polynomial.X ^ 2 - Polynomial.C A) := by ring
      rw [h1, Polynomial.leadingCoeff_neg, (Polynomial.monic_X_pow_sub_C A (by norm_num)).leadingCoeff]
    have hdeg_pow : ((Polynomial.C A - Polynomial.X ^ 2 : E[X]) ^ d).natDegree = 2 * d := by
      rw [Polynomial.natDegree_pow, hdeg_q]; ring
    rw [← hdeg_pow, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_pow, hlc_q]
  rw [hlead] at hcoeff
  have hlc_ne : p.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  exact mul_ne_zero hlc_ne (pow_ne_zero d (by norm_num)) hcoeff

/-- Auxiliary permutation `Fin (n + 1) ≃ Option (Fin n)` putting index `2` at `none`. -/
def finPerm2 (n : ℕ) (hn : 2 ≤ n) : Fin (n + 1) ≃ Option (Fin n) where
  toFun i :=
    if h2 : i.val = 2 then none
    else if hlt : i.val < 2 then some ⟨i.val, by omega⟩
    else some ⟨i.val - 1, by have := i.isLt; omega⟩
  invFun o :=
    match o with
    | none => ⟨2, by omega⟩
    | some j => if hlt : j.val < 2 then ⟨j.val, by have := j.isLt; omega⟩ else ⟨j.val + 1, by have := j.isLt; omega⟩
  left_inv i := by
    by_cases h2 : i.val = 2
    · simp [h2]; exact Fin.ext h2.symm
    · by_cases hlt : i.val < 2
      · simp [h2, hlt]
      · have hge : ¬ (i.val - 1 < 2) := by omega
        simp only [h2, ↓reduceDIte, hlt, hge]
        exact Fin.ext (by dsimp; omega)
  right_inv o := by
    cases o with
    | none => simp
    | some j =>
      by_cases hlt : j.val < 2
      · have h2 : j.val ≠ 2 := by omega
        simp [hlt, h2]
      · have h2 : j.val + 1 ≠ 2 := by omega
        have hlt2 : ¬ (j.val + 1 < 2) := by omega
        have hltj := j.isLt
        simp only [hlt, ↓reduceDIte, h2, hlt2, Nat.add_sub_cancel]

def mvRenFwd {m : ℕ} (σ : Fin m ≃ Fin m) : KField m →+* KField m :=
  IsFractionRing.lift (g := (algebraMap (MvPolynomial (Fin m) ℂ) (KField m)).comp
      (MvPolynomial.rename (R := ℂ) σ).toRingHom)
    ((IsFractionRing.injective (MvPolynomial (Fin m) ℂ) (KField m)).comp
      (MvPolynomial.rename_injective _ σ.injective))

lemma mvRenFwd_algebraMap {m : ℕ} (σ : Fin m ≃ Fin m) (p : MvPolynomial (Fin m) ℂ) :
    mvRenFwd σ (algebraMap (MvPolynomial (Fin m) ℂ) (KField m) p) =
      algebraMap (MvPolynomial (Fin m) ℂ) (KField m) (MvPolynomial.rename σ p) :=
  IsFractionRing.lift_algebraMap _ p

/-- Permutation automorphism on `KField m` from any permutation `σ : Fin m ≃ Fin m`. -/
def mvRenEquiv {m : ℕ} (σ : Fin m ≃ Fin m) : KField m ≃+* KField m :=
  ringEquivOfHomInv (mvRenFwd σ) (mvRenFwd σ.symm)
    (by
      apply IsFractionRing.ringHom_ext (A := MvPolynomial (Fin m) ℂ)
      intro p
      simp only [RingHom.comp_apply, RingHom.id_apply, mvRenFwd_algebraMap, MvPolynomial.rename_rename]
      have : (σ ∘ σ.symm) = id := by ext x; simp
      rw [this, MvPolynomial.rename_id]; rfl)
    (by
      apply IsFractionRing.ringHom_ext (A := MvPolynomial (Fin m) ℂ)
      intro p
      simp only [RingHom.comp_apply, RingHom.id_apply, mvRenFwd_algebraMap, MvPolynomial.rename_rename]
      have : (σ.symm ∘ σ) = id := by ext x; simp
      rw [this, MvPolynomial.rename_id]; rfl)

lemma mvRenEquiv_mvC {m : ℕ} (σ : Fin m ≃ Fin m) (c : ℂ) :
    mvRenEquiv σ (mvC c) = mvC c := by
  rw [mvC_eq_algebraMap]
  change mvRenFwd σ (algebraMap _ _ (MvPolynomial.C c)) = _
  rw [mvRenFwd_algebraMap, MvPolynomial.rename_C, ← mvC_eq_algebraMap]

lemma mvRenEquiv_mvVar {m : ℕ} (σ : Fin m ≃ Fin m) (i : Fin m) :
    mvRenEquiv σ (mvVar i) = mvVar (σ i) := by
  change mvRenFwd σ (algebraMap _ _ (MvPolynomial.X i)) = _
  rw [mvRenFwd_algebraMap, MvPolynomial.rename_X]; rfl

/-- The `RingEquiv` `KField (n + 1) ≃+* RatFunc (KField n)` sending `u_2 ↦ X`, `u_0 ↦ C t_0`,
`u_1 ↦ C t_1`, and `u_{i+1} ↦ C t_i` for `i ≥ 2`. -/
def mvPerm2Equiv (n : ℕ) (hn : 2 ≤ n) : KField (n + 1) ≃+* RatFunc (KField n) :=
  (mvRenEquiv ((finPerm2 n hn).trans finSuccEquivLast.symm)).trans (mvSnocEquiv n)

lemma mvPerm2Equiv_mvC (n : ℕ) (hn : 2 ≤ n) (c : ℂ) :
    mvPerm2Equiv n hn (mvC c) = RatFunc.C (mvC c) := by
  simp [mvPerm2Equiv, mvRenEquiv_mvC, mvSnocEquiv_mvC]

lemma mvPerm2Equiv_u0 (n : ℕ) (hn : 2 ≤ n) :
    mvPerm2Equiv n hn (mvVar ⟨0, by omega⟩) = RatFunc.C (mvVar ⟨0, by omega⟩) := by
  simp only [mvPerm2Equiv, RingEquiv.trans_apply, mvRenEquiv_mvVar, Equiv.trans_apply, finPerm2,
    Equiv.coe_fn_mk, show (0 : ℕ) ≠ 2 by omega, ↓reduceDIte, show (0 : ℕ) < 2 by omega,
    finSuccEquivLast_symm_some, mvSnocEquiv_castSucc]

lemma mvPerm2Equiv_u1 (n : ℕ) (hn : 2 ≤ n) :
    mvPerm2Equiv n hn (mvVar ⟨1, by omega⟩) = RatFunc.C (mvVar ⟨1, by omega⟩) := by
  simp only [mvPerm2Equiv, RingEquiv.trans_apply, mvRenEquiv_mvVar, Equiv.trans_apply, finPerm2,
    Equiv.coe_fn_mk, show (1 : ℕ) ≠ 2 by omega, ↓reduceDIte, show (1 : ℕ) < 2 by omega,
    finSuccEquivLast_symm_some, mvSnocEquiv_castSucc]

lemma mvPerm2Equiv_u2 (n : ℕ) (hn : 2 ≤ n) :
    mvPerm2Equiv n hn (mvVar ⟨2, by omega⟩) = RatFunc.X := by
  simp only [mvPerm2Equiv, RingEquiv.trans_apply, mvRenEquiv_mvVar, Equiv.trans_apply, finPerm2,
    Equiv.coe_fn_mk, ↓reduceDIte, finSuccEquivLast_symm_none, mvSnocEquiv_last]

lemma mvPerm2Equiv_succ (n : ℕ) (hn : 2 ≤ n) (i : Fin n) (hi : 2 ≤ i.val) :
    mvPerm2Equiv n hn (mvVar i.succ) = RatFunc.C (mvVar i) := by
  simp only [mvPerm2Equiv, RingEquiv.trans_apply, mvRenEquiv_mvVar, Equiv.trans_apply, finPerm2,
    Equiv.coe_fn_mk, Fin.val_succ, show i.val + 1 ≠ 2 by omega, ↓reduceDIte,
    show ¬ (i.val + 1 < 2) by omega, Nat.add_sub_cancel, finSuccEquivLast_symm_some,
    mvSnocEquiv_castSucc]

/-- The image of `t_1` under `f_λ`: `g_1 = (u_0 (u_1^2 - (u_0 - 1)(u_0 - λ)) / u_2 - u_2) / 2`. -/
def g1Lam (n : ℕ) (hn : 2 ≤ n) (lam : ℂ) : KField (n + 1) :=
  (mvVar ⟨0, by omega⟩ * (mvVar ⟨1, by omega⟩ ^ 2 -
      (mvVar ⟨0, by omega⟩ - 1) * (mvVar ⟨0, by omega⟩ - mvC lam)) /
      mvVar ⟨2, by omega⟩ - mvVar ⟨2, by omega⟩) / 2

/-- The polynomial-level map `MvPolynomial (Fin n) ℂ →ₐ[ℂ] KField (n + 1)` defining `f_λ`. -/
def fLamPoly (n : ℕ) (hn : 2 ≤ n) (lam : ℂ) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] KField (n + 1) :=
  MvPolynomial.aeval fun i : Fin n =>
    if i.val = 0 then mvVar ⟨0, by omega⟩
    else if i.val = 1 then g1Lam n hn lam
    else mvVar i.succ

/-- Extended evaluation `MvPolynomial (Option (Fin n)) ℂ →ₐ[ℂ] KField (n + 1)` sending `none ↦ u_1`
and `some i ↦ fLamPoly (X i)`. -/
def fLamExtPoly (n : ℕ) (hn : 2 ≤ n) (lam : ℂ) :
    MvPolynomial (Option (Fin n)) ℂ →ₐ[ℂ] KField (n + 1) :=
  MvPolynomial.aeval fun o : Option (Fin n) =>
    match o with
    | none => mvVar ⟨1, by omega⟩
    | some i =>
      if i.val = 0 then mvVar ⟨0, by omega⟩
      else if i.val = 1 then g1Lam n hn lam
      else mvVar i.succ

lemma fLamExtPoly_injective (n : ℕ) (hn : 2 ≤ n) (lam : ℂ) :
    Function.Injective (fLamExtPoly n hn lam) := by
  let swap1 : Option (Fin n) ≃ Option (Fin n) := Equiv.swap none (some ⟨1, by omega⟩)
  let ψ := mvPerm2Equiv n hn
  let A : KField n := mvVar ⟨0, by omega⟩ * (mvVar ⟨1, by omega⟩ ^ 2 -
      (mvVar ⟨0, by omega⟩ - 1) * (mvVar ⟨0, by omega⟩ - mvC lam))
  have hψg1 : ψ (g1Lam n hn lam) = (RatFunc.C A - RatFunc.X ^ 2) / (2 * RatFunc.X) := by
    have hX : (RatFunc.X : RatFunc (KField n)) ≠ 0 := RatFunc.X_ne_zero
    simp only [g1Lam, ψ, map_div₀, map_sub, map_mul, map_pow, map_one, map_ofNat,
      mvPerm2Equiv_u0, mvPerm2Equiv_u1, mvPerm2Equiv_u2, mvPerm2Equiv_mvC]
    simp only [A, map_mul, map_sub, map_pow, map_one]
    field_simp [hX]
  let eOpt : MvPolynomial (Option (Fin n)) ℂ ≃ₐ[ℂ] (MvPolynomial (Fin n) ℂ)[X] :=
    (MvPolynomial.renameEquiv ℂ swap1).trans (MvPolynomial.optionEquivLeft ℂ (Fin n))
  have hfactor : ∀ p : MvPolynomial (Option (Fin n)) ℂ,
      ψ (fLamExtPoly n hn lam p) =
        ((eOpt p).map (algebraMap (MvPolynomial (Fin n) ℂ) (KField n))).eval₂ RatFunc.C
          ((RatFunc.C A - RatFunc.X ^ 2) / (2 * RatFunc.X)) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      simp only [fLamExtPoly, MvPolynomial.aeval_C, eOpt, AlgEquiv.trans_apply,
        MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C, MvPolynomial.optionEquivLeft_C,
        Polynomial.map_C, Polynomial.eval₂_C]
      rw [← mvC_eq_algebraMap]
      exact mvPerm2Equiv_mvC n hn c
    | add p q hp hq =>
      simp only [map_add, hp, hq, Polynomial.map_add, Polynomial.eval₂_add]
    | mul_X p o hp =>
      rw [map_mul (fLamExtPoly n hn lam), map_mul ψ, map_mul eOpt, Polynomial.map_mul, Polynomial.eval₂_mul, hp]
      apply congrArg (((eOpt p).map (algebraMap (MvPolynomial (Fin n) ℂ) (KField n))).eval₂ RatFunc.C
        ((RatFunc.C A - RatFunc.X ^ 2) / (2 * RatFunc.X)) * ·)
      cases o with
      | none =>
        simp only [fLamExtPoly, MvPolynomial.aeval_X, eOpt, AlgEquiv.trans_apply,
          MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, swap1, Equiv.swap_apply_left,
          MvPolynomial.optionEquivLeft_X_some, Polynomial.map_C, Polynomial.eval₂_C]
        exact mvPerm2Equiv_u1 n hn
      | some i =>
        by_cases hi1 : i = ⟨1, by omega⟩
        · subst hi1
          simp only [fLamExtPoly, MvPolynomial.aeval_X, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte,
            eOpt, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
            swap1, Equiv.swap_apply_right, MvPolynomial.optionEquivLeft_X_none, Polynomial.map_X,
            Polynomial.eval₂_X]
          exact hψg1
        · have hne1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
          have hsw : swap1 (some i) = some i :=
            Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none i) (by simp [hi1])
          simp only [eOpt, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
            MvPolynomial.rename_X, hsw, MvPolynomial.optionEquivLeft_X_some, Polynomial.map_C,
            Polynomial.eval₂_C]
          by_cases hi0 : i.val = 0
          · have hi0' : i = ⟨0, by omega⟩ := Fin.ext hi0
            rw [hi0']
            simp only [fLamExtPoly, MvPolynomial.aeval_X, ↓reduceIte]
            exact mvPerm2Equiv_u0 n hn
          · have hge2 : 2 ≤ i.val := by omega
            simp only [fLamExtPoly, MvPolynomial.aeval_X, hi0, hne1, ↓reduceIte]
            exact mvPerm2Equiv_succ n hn i hge2
  intro p q hpq
  have hsub : fLamExtPoly n hn lam (p - q) = 0 := by rw [map_sub, hpq, sub_self]
  have hψ0 : ψ (fLamExtPoly n hn lam (p - q)) = 0 := by rw [hsub, map_zero]
  rw [hfactor] at hψ0
  have hmap0 := ratFunc_transcendental_quad A _ hψ0
  have he0 : eOpt (p - q) = 0 :=
    Polynomial.map_injective _ (IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (KField n))
      (by simpa using hmap0)
  exact sub_eq_zero.mp (eOpt.injective (by simpa using he0))

lemma fLamPoly_eq_ext (n : ℕ) (hn : 2 ≤ n) (lam : ℂ) (r : MvPolynomial (Fin n) ℂ) :
    fLamPoly n hn lam r = fLamExtPoly n hn lam (MvPolynomial.rename Option.some r) := by
  induction r using MvPolynomial.induction_on with
  | C c => simp [fLamPoly, fLamExtPoly]
  | add a b ha hb => simp [ha, hb]
  | mul_X a i ha =>
    rw [map_mul, map_mul, map_mul, ha, MvPolynomial.rename_X]
    simp [fLamPoly, fLamExtPoly]

lemma fLamPoly_injective (n : ℕ) (hn : 2 ≤ n) (lam : ℂ) :
    Function.Injective (fLamPoly n hn lam) := by
  intro p q hpq
  rw [fLamPoly_eq_ext n hn lam p, fLamPoly_eq_ext n hn lam q] at hpq
  exact MvPolynomial.rename_injective _ (Option.some_injective _) (fLamExtPoly_injective n hn lam hpq)

/-- The `ℂ`-algebra homomorphism `f_λ : KField n →ₐ[ℂ] KField (n + 1)`. -/
def fLam (n : ℕ) (hn : 2 ≤ n) (lam : ℂ) : KField n →ₐ[ℂ] KField (n + 1) :=
  { toRingHom := IsFractionRing.lift (g := (fLamPoly n hn lam).toRingHom)
      (fLamPoly_injective n hn lam)
    commutes' := fun c => by
      change IsFractionRing.lift (g := (fLamPoly n hn lam).toRingHom) (fLamPoly_injective n hn lam)
        (algebraMap ℂ (KField n) c) = algebraMap ℂ (KField (n + 1)) c
      rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin n) ℂ) (KField n),
        IsFractionRing.lift_algebraMap]
      exact (fLamPoly n hn lam).commutes c }

lemma fLam_algebraMap (n : ℕ) (hn : 2 ≤ n) (lam : ℂ) (p : MvPolynomial (Fin n) ℂ) :
    fLam n hn lam (algebraMap (MvPolynomial (Fin n) ℂ) (KField n) p) = fLamPoly n hn lam p :=
  IsFractionRing.lift_algebraMap (g := (fLamPoly n hn lam).toRingHom) (fLamPoly_injective n hn lam) p

lemma fLam_var0 (n : ℕ) (hn : 2 ≤ n) (lam : ℂ) :
    fLam n hn lam (mvVar ⟨0, by omega⟩) = mvVar ⟨0, by omega⟩ := by
  simp [mvVar, fLam_algebraMap, fLamPoly]

lemma fLam_var1 (n : ℕ) (hn : 2 ≤ n) (lam : ℂ) :
    fLam n hn lam (mvVar ⟨1, by omega⟩) = g1Lam n hn lam := by
  simp [mvVar, fLam_algebraMap, fLamPoly]

lemma fLam_var_ge2 (n : ℕ) (hn : 2 ≤ n) (lam : ℂ) (i : Fin n) (hi : 2 ≤ i.val) :
    fLam n hn lam (mvVar i) = mvVar i.succ := by
  have h0 : i.val ≠ 0 := by omega
  have h1 : i.val ≠ 1 := by omega
  simp [mvVar, fLam_algebraMap, fLamPoly, h0, h1]

lemma fLam_mvC (n : ℕ) (hn : 2 ≤ n) (lam c : ℂ) :
    fLam n hn lam (mvC c) = mvC c :=
  (fLam n hn lam).commutes c

/-- Explicit diagonal conic presentation of `fLam n hn lam`. -/
lemma fLam_conic_spec (n : ℕ) (hn : 2 ≤ n) (lam : ℂ) :
    letI : Algebra (KField n) (KField (n + 1)) := (fLam n hn lam).toRingHom.toAlgebra
    (g1Lam n hn lam + mvVar ⟨2, by omega⟩) ^ 2 =
      fLam n hn lam (mvVar ⟨0, by omega⟩) * (mvVar ⟨1, by omega⟩) ^ 2 +
      fLam n hn lam (pLam n hn lam) ∧
    Transcendental (KField n) (mvVar ⟨1, by omega⟩ : KField (n + 1)) ∧
    IntermediateField.adjoin (KField n)
      ({mvVar ⟨1, by omega⟩, g1Lam n hn lam + mvVar ⟨2, by omega⟩} : Set (KField (n + 1))) = ⊤ := by
  letI : Algebra (KField n) (KField (n + 1)) := (fLam n hn lam).toRingHom.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · -- y^2 = f(t_0) * x^2 + f(p_λ)
    have hu2 : (mvVar ⟨2, by omega⟩ : KField (n + 1)) ≠ 0 := mvVar_ne_zero _
    simp only [pLam, map_sub, map_pow, map_mul, map_one, fLam_var0, fLam_var1, fLam_mvC]
    simp only [g1Lam]
    field_simp [hu2]
    ring
  · -- Transcendental (KField n) u_1
    intro hAlg
    obtain ⟨P, hPne, hPeval⟩ := hAlg
    have hden : ∀ i : ℕ, ∃ (num den : MvPolynomial (Fin n) ℂ),
        den ≠ 0 ∧ algebraMap (MvPolynomial (Fin n) ℂ) (KField n) den * P.coeff i =
          algebraMap (MvPolynomial (Fin n) ℂ) (KField n) num := by
      intro i
      obtain ⟨⟨num, den⟩, hEq⟩ := IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin n) ℂ)) (P.coeff i)
      exact ⟨num, den.1, mem_nonZeroDivisors_iff_ne_zero.mp den.2, by simpa [mul_comm] using hEq⟩
    choose num den hden_ne hden_eq using hden
    let D : MvPolynomial (Fin n) ℂ := ∏ i ∈ Finset.range (P.natDegree + 1), den i
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hden_ne i)
    let Q : (MvPolynomial (Fin n) ℂ)[X] :=
      ∑ i ∈ Finset.range (P.natDegree + 1),
        Polynomial.C ((∏ j ∈ (Finset.range (P.natDegree + 1)).erase i, den j) * num i) *
          Polynomial.X ^ i
    have hQ_map : Q.map (algebraMap (MvPolynomial (Fin n) ℂ) (KField n)) =
        Polynomial.C (algebraMap (MvPolynomial (Fin n) ℂ) (KField n) D) * P := by
      ext i
      by_cases hi : i < P.natDegree + 1
      · have himem : i ∈ Finset.range (P.natDegree + 1) := Finset.mem_range.mpr hi
        rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
        simp only [Q, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
          Finset.sum_ite_eq, himem, ↓reduceIte, D]
        rw [← Finset.mul_prod_erase _ _ himem, map_mul, map_mul, mul_comm (algebraMap _ _ (den i)),
          mul_assoc, hden_eq i]
      · have himem : i ∉ Finset.range (P.natDegree + 1) := by simpa [Finset.mem_range] using hi
        rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
        simp only [Q, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
          Finset.sum_ite_eq, himem, ↓reduceIte, map_zero]
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    have hQ_ne : Q ≠ 0 := by
      intro hQ0
      rw [hQ0, Polynomial.map_zero] at hQ_map
      have hD_k : algebraMap (MvPolynomial (Fin n) ℂ) (KField n) D ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (KField n))).mpr hD_ne
      exact hPne ((mul_eq_zero.mp hQ_map.symm).resolve_left (Polynomial.C_ne_zero.mpr hD_k))
    let R : MvPolynomial (Option (Fin n)) ℂ := (MvPolynomial.optionEquivLeft ℂ (Fin n)).symm Q
    have hR_ne : R ≠ 0 := fun h0 => hQ_ne (by
      have := congrArg (MvPolynomial.optionEquivLeft ℂ (Fin n)) h0
      simpa [R] using this)
    have hR_eval : fLamExtPoly n hn lam R = 0 := by
      have hcompat : ∀ q : (MvPolynomial (Fin n) ℂ)[X],
          fLamExtPoly n hn lam ((MvPolynomial.optionEquivLeft ℂ (Fin n)).symm q) =
            (q.map (algebraMap (MvPolynomial (Fin n) ℂ) (KField n))).eval₂ (fLam n hn lam).toRingHom
              (mvVar ⟨1, by omega⟩) := by
        intro q
        induction q using Polynomial.induction_on' with
        | add a b ha hb => simp only [map_add, Polynomial.map_add, Polynomial.eval₂_add, ha, hb]
        | monomial k c =>
          simp only [Polynomial.map_monomial, Polynomial.eval₂_monomial]
          have hsymm : (MvPolynomial.optionEquivLeft ℂ (Fin n)).symm (Polynomial.monomial k c) =
              MvPolynomial.rename Option.some c * (MvPolynomial.X none) ^ k := by
            apply (MvPolynomial.optionEquivLeft ℂ (Fin n)).injective
            rw [AlgEquiv.apply_symm_apply, map_mul, map_pow, MvPolynomial.optionEquivLeft_X_none]
            have hopt : (MvPolynomial.optionEquivLeft ℂ (Fin n)) (MvPolynomial.rename Option.some c) =
                Polynomial.C c := by
              induction c using MvPolynomial.induction_on with
              | C a => simp
              | add a b ha hb => simp [map_add, ha, hb]
              | mul_X a j ha => simp [map_mul, ha, Polynomial.C_mul]
            rw [hopt, Polynomial.C_mul_X_pow_eq_monomial]
          rw [hsymm, map_mul, map_pow]
          have hren : fLamExtPoly n hn lam (MvPolynomial.rename Option.some c) =
              fLam n hn lam (algebraMap (MvPolynomial (Fin n) ℂ) (KField n) c) := by
            rw [fLam_algebraMap, fLamPoly_eq_ext]
          rw [hren]
          simp [fLamExtPoly]
      rw [hcompat Q, hQ_map, Polynomial.eval₂_mul, Polynomial.eval₂_C]
      have hPeval' : P.eval₂ (fLam n hn lam).toRingHom (mvVar ⟨1, by omega⟩) = 0 := hPeval
      rw [hPeval', mul_zero]
    exact hR_ne (fLamExtPoly_injective n hn lam (by simpa using hR_eval))
  · -- IntermediateField.adjoin (KField n) {u_1, g_1 + u_2} = ⊤
    rw [eq_top_iff]
    intro z _
    let S := IntermediateField.adjoin (KField n) ({mvVar ⟨1, by omega⟩, g1Lam n hn lam + mvVar ⟨2, by omega⟩} : Set (KField (n + 1)))
    have hu0 : mvVar ⟨0, by omega⟩ ∈ S := by
      rw [← fLam_var0 n hn lam]
      exact S.algebraMap_mem _
    have hu1 : mvVar ⟨1, by omega⟩ ∈ S := IntermediateField.subset_adjoin _ _ (by simp)
    have hy : g1Lam n hn lam + mvVar ⟨2, by omega⟩ ∈ S := IntermediateField.subset_adjoin _ _ (by simp)
    have hg1 : g1Lam n hn lam ∈ S := by
      rw [← fLam_var1 n hn lam]
      exact S.algebraMap_mem _
    have hu2 : mvVar ⟨2, by omega⟩ ∈ S := by
      have : mvVar ⟨2, by omega⟩ = (g1Lam n hn lam + mvVar ⟨2, by omega⟩) - g1Lam n hn lam := by ring
      rw [this]; exact S.sub_mem hy hg1
    have hvar : ∀ i : Fin (n + 1), mvVar i ∈ S := by
      intro i
      by_cases h0 : i.val = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hi]; exact hu0
      · by_cases h1 : i.val = 1
        · have hi : i = ⟨1, by omega⟩ := Fin.ext h1; rw [hi]; exact hu1
        · by_cases h2 : i.val = 2
          · have hi : i = ⟨2, by omega⟩ := Fin.ext h2; rw [hi]; exact hu2
          · have hge2 : 2 ≤ i.val - 1 := by omega
            let j : Fin n := ⟨i.val - 1, by omega⟩
            have hj : j.succ = i := Fin.ext (by simp [j]; omega)
            rw [← hj, ← fLam_var_ge2 n hn lam j hge2]
            exact S.algebraMap_mem _
    have hpoly : ∀ p : MvPolynomial (Fin (n + 1)) ℂ,
        algebraMap (MvPolynomial (Fin (n + 1)) ℂ) (KField (n + 1)) p ∈ S := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c =>
        rw [← mvC_eq_algebraMap, ← fLam_mvC n hn lam c]
        exact S.algebraMap_mem _
      | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
      | mul_X p i hp => rw [map_mul]; exact S.mul_mem hp (hvar i)
    obtain ⟨⟨num, den⟩, hEq⟩ := IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin (n + 1)) ℂ)) z
    have hden_ne : algebraMap (MvPolynomial (Fin (n + 1)) ℂ) (KField (n + 1)) den.1 ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin (n + 1)) ℂ) (KField (n + 1)))).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp den.2)
    have hz : z = algebraMap (MvPolynomial (Fin (n + 1)) ℂ) (KField (n + 1)) num /
        algebraMap (MvPolynomial (Fin (n + 1)) ℂ) (KField (n + 1)) den.1 := by
      rw [eq_div_iff hden_ne]; exact hEq
    rw [hz]; exact S.div_mem (hpoly num) (hpoly den.1)

/-- `fLam n hn lam` is a rational conic bundle (`HasGenericConic`). -/
lemma hasGenericConic_fLam (n : ℕ) (hn : 2 ≤ n) (lam : ℂ) :
    OMA.S_mo_306413.HasGenericConic (fLam n hn lam) := by
  obtain ⟨heq, htr, hadj⟩ := fLam_conic_spec n hn lam
  exact ⟨mvVar ⟨0, by omega⟩, pLam n hn lam, mvVar ⟨1, by omega⟩,
    g1Lam n hn lam + mvVar ⟨2, by omega⟩, mvVar_ne_zero _, pLam_ne_zero n hn lam, heq, htr, hadj⟩

/-- Bundled `RationalConicBundle n` for parameter `λ : ℂ`. -/
def bundleLam (n : ℕ) (hn : 2 ≤ n) (lam : ℂ) : OMA.S_mo_306413.RationalConicBundle n :=
  ⟨fLam n hn lam, hasGenericConic_fLam n hn lam⟩

end MO306413


noncomputable section

namespace MO306413

open Polynomial

/-- Over an algebraically closed field `F`, any square in `F[X]` factored as a product of two
coprime polynomials has both factors squares in `F[X]`. -/
lemma isSquare_of_isCoprime_mul_isSquare {F : Type*} [Field F] [IsAlgClosed F]
    {a b : F[X]} (hcop : IsCoprime a b) (hsq : IsSquare (a * b)) :
    IsSquare a ∧ IsSquare b := by
  have h1 : ∀ {u v : F[X]}, IsCoprime u v → IsSquare (u * v) → IsSquare u := by
    intro u v hcop' ⟨w, hw⟩
    by_cases hu : u = 0
    · exact ⟨0, by simp [hu]⟩
    -- Factor u over F[X] using strong induction on natDegree u
    induction hn : u.natDegree using Nat.strong_induction_on generalizing u v w with
    | h d ih =>
      by_cases hdeg : u.natDegree = 0
      · rw [Polynomial.natDegree_eq_zero] at hdeg
        obtain ⟨c, rfl⟩ := hdeg
        obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq c (show 0 < 2 by norm_num)
        exact ⟨C r, by rw [← map_mul, ← sq, hr]⟩
      · have hdeg_ne : u.degree ≠ 0 := fun h => hdeg (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h))
        obtain ⟨α, hα⟩ := IsAlgClosed.exists_root u hdeg_ne
        have hlin : (X - C α) ∣ u := Polynomial.dvd_iff_isRoot.mpr hα
        have hlin_irred : Irreducible (X - C α) := Polynomial.irreducible_X_sub_C α
        have hlin_prime : Prime (X - C α) := hlin_irred.prime
        have hlin_dvd_w2 : (X - C α) ∣ w * w := hw ▸ dvd_mul_of_dvd_left hlin v
        have hlin_dvd_w : (X - C α) ∣ w := (hlin_prime.dvd_or_dvd hlin_dvd_w2).elim id id
        obtain ⟨w', rfl⟩ := hlin_dvd_w
        have hsq_dvd : (X - C α) * (X - C α) ∣ u * v := by
          rw [hw]; exact ⟨w' * w', by ring⟩
        have hnot_dvd_v : ¬ (X - C α) ∣ v := by
          intro hv
          have h1 : (X - C α) ∣ 1 := by
            obtain ⟨s, t, hst⟩ := hcop'
            rw [← hst]
            exact dvd_add (dvd_mul_of_dvd_right hlin s) (dvd_mul_of_dvd_right hv t)
          exact hlin_irred.not_isUnit (isUnit_of_dvd_one h1)
        have hcop_lin_v : IsCoprime ((X - C α) * (X - C α)) v := by
          have hc1 : IsCoprime (X - C α) v := hlin_irred.coprime_iff_not_dvd.mpr hnot_dvd_v
          exact hc1.mul_left hc1
        have hsq_dvd_u : (X - C α) * (X - C α) ∣ u := hcop_lin_v.dvd_of_dvd_mul_right hsq_dvd
        obtain ⟨u', hu'⟩ := hsq_dvd_u
        have hu'ne : u' ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hu'; exact hu hu'
        have hlin_ne : (X - C α) ≠ 0 := Polynomial.X_sub_C_ne_zero α
        have hdeg_u' : u'.natDegree < d := by
          rw [← hn, hu', Polynomial.natDegree_mul (mul_ne_zero hlin_ne hlin_ne) hu'ne,
            Polynomial.natDegree_mul hlin_ne hlin_ne, Polynomial.natDegree_X_sub_C]
          omega
        have hcop_u' : IsCoprime u' v := by
          rw [hu'] at hcop'
          exact hcop'.of_mul_left_right
        have hw' : u' * v = w' * w' := by
          have hcancel : (X - C α) * (X - C α) * (u' * v) = (X - C α) * (X - C α) * (w' * w') := by
            calc (X - C α) * (X - C α) * (u' * v)
                = ((X - C α) * (X - C α) * u') * v := by ring
              _ = u * v := by rw [← hu']
              _ = ((X - C α) * w') * ((X - C α) * w') := hw
              _ = (X - C α) * (X - C α) * (w' * w') := by ring
          exact mul_left_cancel₀ (mul_ne_zero hlin_ne hlin_ne) hcancel
        obtain ⟨r, hr⟩ := ih u'.natDegree hdeg_u' hcop_u' w' hw' hu'ne rfl
        exact ⟨(X - C α) * r, by rw [hu', hr]; ring⟩
  exact ⟨h1 hcop hsq, h1 hcop.symm (by rwa [mul_comm])⟩

lemma coprime_linear_comb {F : Type*} [Field F] {P Q : F[X]} (hcop : IsCoprime P Q)
    {c₁ c₂ : F} (hc : c₁ ≠ c₂) : IsCoprime (P - C c₁ * Q) (P - C c₂ * Q) := by
  have hdiff : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr hc.symm
  have hQ : C (c₂ - c₁)⁻¹ * ((P - C c₁ * Q) - (P - C c₂ * Q)) = Q := by
    have h1 : (P - C c₁ * Q) - (P - C c₂ * Q) = C (c₂ - c₁) * Q := by
      rw [map_sub]; ring
    rw [h1, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hdiff, map_one, one_mul]
  have hP : (P - C c₁ * Q) + C c₁ * Q = P := by ring
  obtain ⟨s, t, hst⟩ := hcop
  refine ⟨s + (s * C c₁ + t) * C (c₂ - c₁)⁻¹, -((s * C c₁ + t) * C (c₂ - c₁)⁻¹), ?_⟩
  calc (s + (s * C c₁ + t) * C (c₂ - c₁)⁻¹) * (P - C c₁ * Q) +
        -((s * C c₁ + t) * C (c₂ - c₁)⁻¹) * (P - C c₂ * Q)
      = s * (P - C c₁ * Q) + (s * C c₁ + t) * (C (c₂ - c₁)⁻¹ * ((P - C c₁ * Q) - (P - C c₂ * Q))) := by ring
    _ = s * (P - C c₁ * Q) + (s * C c₁ + t) * Q := by rw [hQ]
    _ = s * ((P - C c₁ * Q) + C c₁ * Q) + t * Q := by ring
    _ = s * P + t * Q := by rw [hP]
    _ = 1 := hst

/-- Fermat infinite descent: over an algebraically closed field `F` of char 0, the Legendre
elliptic curve `y^2 = x(x-1)(x-μ)` (`μ ≠ 0, 1`) has no non-constant rational solution in `F(T)`. -/
theorem no_nonconst_ell_in_ratFunc {F : Type*} [Field F] [IsAlgClosed F] [CharZero F] :
    ∀ (d : ℕ) (μ : F), μ ≠ 0 → μ ≠ 1 →
      ∀ (P Q : F[X]), IsCoprime P Q → Q ≠ 0 → max P.natDegree Q.natDegree = d →
        IsSquare (P * Q * (P - Q) * (P - C μ * Q)) → d = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro μ hμ0 hμ1 P Q hcop hQ hd hsq
    by_cases hd0 : d = 0
    · exact hd0
    -- Factor P * Q * (P - Q) * (P - C μ * Q) into 4 pairwise coprime squares
    have hcop_P_PQ : IsCoprime P (P - Q) := by
      have := coprime_linear_comb hcop (show (0 : F) ≠ 1 by norm_num)
      simpa using this
    have hcop_P_PμQ : IsCoprime P (P - C μ * Q) := by
      have := coprime_linear_comb hcop hμ0.symm
      simpa using this
    have hcop_Q_PQ : IsCoprime Q (P - Q) := by
      obtain ⟨s, t, hst⟩ := hcop
      exact ⟨s + t, s, by linear_combination hst⟩
    have hcop_Q_PμQ : IsCoprime Q (P - C μ * Q) := by
      obtain ⟨s, t, hst⟩ := hcop
      exact ⟨s * C μ + t, s, by linear_combination hst⟩
    have hcop_PQ_PμQ : IsCoprime (P - Q) (P - C μ * Q) := by
      have := coprime_linear_comb hcop hμ1.symm
      simpa using this
    have hsq1 : IsSquare (P * Q) ∧ IsSquare ((P - Q) * (P - C μ * Q)) := by
      apply isSquare_of_isCoprime_mul_isSquare
      · exact (hcop_P_PQ.mul_left hcop_Q_PQ).mul_right (hcop_P_PμQ.mul_left hcop_Q_PμQ)
      · rwa [mul_assoc (P * Q)] at hsq
    obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := isSquare_of_isCoprime_mul_isSquare hcop hsq1.1
    obtain ⟨⟨C0, hC0⟩, ⟨D0, hD0⟩⟩ := isSquare_of_isCoprime_mul_isSquare hcop_PQ_PμQ hsq1.2
    have hA_ne : A ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hA
      have hP0 : P = 0 := hA
      have hQunit : IsUnit Q := isCoprime_zero_left.mp (by simpa [hP0] using hcop)
      have hQdeg : Q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hQunit
      rw [hP0, Polynomial.natDegree_zero, hQdeg, max_self] at hd
      exact hd0 hd.symm
    have hB_ne : B ≠ 0 := by intro h0; rw [h0, mul_zero] at hB; exact hQ hB
    have hcopAB : IsCoprime A B := by
      rw [hA, hB] at hcop
      exact hcop.of_mul_left_left.of_mul_right_left
    -- A^2 - B^2 = (A + B)(A - B) = C0^2
    have hAB_plus_minus : IsCoprime (A + B) (A - B) := by
      have h2 : (-1 : F) ≠ 1 := by norm_num
      have := coprime_linear_comb hcopAB h2
      simpa [sub_eq_add_neg, neg_mul] using this
    have hsq_AB : IsSquare ((A + B) * (A - B)) := ⟨C0, by rw [← hC0, hA, hB]; ring⟩
    obtain ⟨⟨U, hU⟩, ⟨V, hV⟩⟩ := isSquare_of_isCoprime_mul_isSquare hAB_plus_minus hsq_AB
    -- Pick γ with γ^2 = μ
    obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq μ (show 0 < 2 by norm_num)
    have hγ0 : γ ≠ 0 := by intro h; rw [h, zero_pow two_ne_zero] at hγ; exact hμ0 hγ.symm
    have hγ1 : γ ≠ 1 := by intro h; rw [h, one_pow] at hγ; exact hμ1 hγ.symm
    have hγm1 : γ ≠ -1 := by intro h; rw [h] at hγ; norm_num at hγ; exact hμ1 hγ.symm
    have hAB_gamma : IsCoprime (A + C γ * B) (A - C γ * B) := by
      have hne : -γ ≠ γ := by
        intro h; have h2 : (2 : F) * γ = 0 := by linear_combination -h
        exact (mul_eq_zero.mp h2).elim (by norm_num) hγ0
      have := coprime_linear_comb hcopAB hne
      simpa [sub_eq_add_neg, neg_mul] using this
    have hsq_ABγ : IsSquare ((A + C γ * B) * (A - C γ * B)) := by
      refine ⟨D0, ?_⟩
      have hγ2 : C γ * C γ = C μ := by rw [← map_mul, ← sq, hγ]
      calc (A + C γ * B) * (A - C γ * B) = A * A - (C γ * C γ) * (B * B) := by ring
        _ = P - C μ * Q := by rw [hγ2, ← hA, ← hB]
        _ = D0 * D0 := hD0
    obtain ⟨⟨R, hR⟩, ⟨S, hS⟩⟩ := isSquare_of_isCoprime_mul_isSquare hAB_gamma hsq_ABγ
    -- Construct new (P', Q', μ') with degree d/2 < d
    have h1pγ : (1 : F) + γ ≠ 0 := by intro h; apply hγm1; linear_combination h
    have h1mγ : (1 : F) - γ ≠ 0 := sub_ne_zero.mpr hγ1.symm
    let μ' : F := ((1 + γ) / (1 - γ)) ^ 2
    have hμ'0 : μ' ≠ 0 := pow_ne_zero 2 (div_ne_zero h1pγ h1mγ)
    have hμ'1 : μ' ≠ 1 := by
      intro h
      have h1 : (1 + γ) ^ 2 = (1 - γ) ^ 2 := by
        have := congrArg (· * (1 - γ) ^ 2) h
        simp only [μ', div_pow, one_mul] at this
        rwa [div_mul_cancel₀ _ (pow_ne_zero 2 h1mγ)] at this
      have h4 : (4 : F) * γ = 0 := by linear_combination h1
      simp [hγ0] at h4
    let P' : F[X] := C (1 + γ) * (U * U)
    let Q' : F[X] := C (-(1 - γ)) * (V * V)
    have hV_ne : V ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hV
      have hABeq : A = B := sub_eq_zero.mp hV
      rw [hABeq] at hA
      have hPQ : P = Q := by rw [hA, hB]
      have hQunit : IsUnit Q := by
        obtain ⟨s, t, hst⟩ := hcop
        rw [hPQ] at hst
        exact isUnit_iff_exists_inv.mpr ⟨s + t, by linear_combination hst⟩
      have hQdeg : Q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hQunit
      rw [hPQ, hQdeg, max_self] at hd
      exact hd0 hd.symm
    have hQ'_ne : Q' ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr (neg_ne_zero.mpr h1mγ)) (mul_ne_zero hV_ne hV_ne)
    have hcopUV : IsCoprime U V := by
      rw [hU, hV] at hAB_plus_minus
      exact hAB_plus_minus.of_mul_left_left.of_mul_right_left
    have hcopP'Q' : IsCoprime P' Q' := by
      have h1 : IsCoprime (U * U) (V * V) := (hcopUV.mul_left hcopUV).mul_right (hcopUV.mul_left hcopUV)
      obtain ⟨s, t, hst⟩ := h1
      refine ⟨C (1 + γ)⁻¹ * s, C (-(1 - γ))⁻¹ * t, ?_⟩
      calc C (1 + γ)⁻¹ * s * (C (1 + γ) * (U * U)) + C (-(1 - γ))⁻¹ * t * (C (-(1 - γ)) * (V * V))
          = (C (1 + γ)⁻¹ * C (1 + γ)) * (s * (U * U)) + (C (-(1 - γ))⁻¹ * C (-(1 - γ))) * (t * (V * V)) := by ring
        _ = s * (U * U) + t * (V * V) := by
          rw [← map_mul, ← map_mul, inv_mul_cancel₀ h1pγ, inv_mul_cancel₀ (neg_ne_zero.mpr h1mγ), map_one, one_mul, one_mul]
        _ = 1 := hst
    -- Check P' * Q' * (P' - Q') * (P' - C μ' * Q') is a square!
    have hP'_sub_Q' : P' - Q' = C 2 * (R * R) := by
      have h1 : P' - Q' = C (1 + γ) * (A + B) + C (1 - γ) * (A - B) := by
        simp only [P', Q', ← hU, ← hV, map_neg]; ring
      have h2 : C (1 + γ) * (A + B) + C (1 - γ) * (A - B) = C 2 * (A + C γ * B) := by
        rw [map_add, map_sub, map_one, show (C (2 : F) : F[X]) = 2 from map_ofNat C 2]; ring
      rw [h1, h2, hR]
    have hP'_sub_μ'Q' : P' - C μ' * Q' = C (2 * (1 + γ) / (1 - γ)) * (S * S) := by
      have h1 : P' - C μ' * Q' = C (1 + γ) * (A + B) + C (μ' * (1 - γ)) * (A - B) := by
        simp only [P', Q', ← hU, ← hV, map_neg, map_mul]; ring
      have hcoef : μ' * (1 - γ) = (1 + γ) ^ 2 / (1 - γ) := by
        simp only [μ', div_pow]; field_simp [h1mγ]
      have h2 : C (1 + γ) * (A + B) + C (μ' * (1 - γ)) * (A - B) =
          C (2 * (1 + γ) / (1 - γ)) * (A - C γ * B) := by
        rw [hcoef]
        have heq1 : (1 + γ) + (1 + γ) ^ 2 / (1 - γ) = 2 * (1 + γ) / (1 - γ) := by field_simp [h1mγ]; ring
        have heq2 : (1 + γ) - (1 + γ) ^ 2 / (1 - γ) = -(2 * (1 + γ) / (1 - γ)) * γ := by field_simp [h1mγ]; ring
        calc C (1 + γ) * (A + B) + C ((1 + γ) ^ 2 / (1 - γ)) * (A - B)
            = C ((1 + γ) + (1 + γ) ^ 2 / (1 - γ)) * A + C ((1 + γ) - (1 + γ) ^ 2 / (1 - γ)) * B := by
              simp only [map_add, map_sub]; ring
          _ = C (2 * (1 + γ) / (1 - γ)) * A + C (-(2 * (1 + γ) / (1 - γ)) * γ) * B := by rw [heq1, heq2]
          _ = C (2 * (1 + γ) / (1 - γ)) * (A - C γ * B) := by rw [map_mul, map_neg]; ring
      rw [h1, h2, hS]
    have hsq' : IsSquare (P' * Q' * (P' - Q') * (P' - C μ' * Q')) := by
      rw [hP'_sub_Q', hP'_sub_μ'Q']
      let c : F := (1 + γ) * (-(1 - γ)) * 2 * (2 * (1 + γ) / (1 - γ))
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq c (show 0 < 2 by norm_num)
      refine ⟨C r * U * V * R * S, ?_⟩
      have hcr : C r * C r = C (1 + γ) * C (-(1 - γ)) * C 2 * C (2 * (1 + γ) / (1 - γ)) := by
        rw [← map_mul, ← sq, hr]; simp only [c, map_mul]
      calc P' * Q' * (C 2 * (R * R)) * (C (2 * (1 + γ) / (1 - γ)) * (S * S))
          = (C (1 + γ) * C (-(1 - γ)) * C 2 * C (2 * (1 + γ) / (1 - γ))) * (U * U * (V * V) * (R * R) * (S * S)) := by
            simp only [P', Q']; ring
        _ = (C r * C r) * (U * U * (V * V) * (R * R) * (S * S)) := by rw [hcr]
        _ = (C r * U * V * R * S) * (C r * U * V * R * S) := by ring
    -- Degree bound: max (natDegree P') (natDegree Q') ≤ max (natDegree A) (natDegree B) = d / 2 < d
    have hdegP : P.natDegree = 2 * A.natDegree := by
      rw [hA, Polynomial.natDegree_mul hA_ne hA_ne]; omega
    have hdegQ : Q.natDegree = 2 * B.natDegree := by
      rw [hB, Polynomial.natDegree_mul hB_ne hB_ne]; omega
    have hd_eq : d = 2 * max A.natDegree B.natDegree := by
      rw [← hd, hdegP, hdegQ]; omega
    have hdegP'_le : P'.natDegree ≤ max A.natDegree B.natDegree := by
      have h1 : P'.natDegree ≤ (U * U).natDegree := by
        simp only [P']; exact Polynomial.natDegree_C_mul_le _ _
      rw [← hU] at h1
      exact le_trans h1 (Polynomial.natDegree_add_le A B)
    have hdegQ'_le : Q'.natDegree ≤ max A.natDegree B.natDegree := by
      have h1 : Q'.natDegree ≤ (V * V).natDegree := by
        simp only [Q']; exact Polynomial.natDegree_C_mul_le _ _
      rw [← hV] at h1
      exact le_trans h1 (Polynomial.natDegree_sub_le A B)
    let d' := max P'.natDegree Q'.natDegree
    have hd'_lt : d' < d := by
      have hle : d' ≤ max A.natDegree B.natDegree := max_le hdegP'_le hdegQ'_le
      omega
    have hd'_eq0 : d' = 0 := ih d' hd'_lt μ' hμ'0 hμ'1 P' Q' hcopP'Q' hQ'_ne rfl hsq'
    -- But d' = 0 implies deg(A+B) = 0 and deg(A-B) = 0, hence deg A = deg B = 0, so d = 0!
    have hdegU2 : (U * U).natDegree = 0 := by
      have h1 : P'.natDegree = 0 := by omega
      simp only [P', Polynomial.natDegree_C_mul h1pγ] at h1
      exact h1
    have hdegV2 : (V * V).natDegree = 0 := by
      have h1 : Q'.natDegree = 0 := by omega
      simp only [Q', Polynomial.natDegree_C_mul (neg_ne_zero.mpr h1mγ)] at h1
      exact h1
    rw [← hU] at hdegU2; rw [← hV] at hdegV2
    have hA_eq : A = C (2 : F)⁻¹ * ((A + B) + (A - B)) := by
      rw [show (C (2 : F)⁻¹ : F[X]) * ((A + B) + (A - B)) = (C (2 : F)⁻¹ * C (2 : F)) * A by
        rw [show (C (2 : F) : F[X]) = 2 from map_ofNat C 2]; ring]
      rw [← map_mul, inv_mul_cancel₀ (by norm_num), map_one, one_mul]
    have hB_eq : B = C (2 : F)⁻¹ * ((A + B) - (A - B)) := by
      rw [show (C (2 : F)⁻¹ : F[X]) * ((A + B) - (A - B)) = (C (2 : F)⁻¹ * C (2 : F)) * B by
        rw [show (C (2 : F) : F[X]) = 2 from map_ofNat C 2]; ring]
      rw [← map_mul, inv_mul_cancel₀ (by norm_num), map_one, one_mul]
    have hdegA0 : A.natDegree = 0 := by
      have h1 : A.natDegree ≤ ((A + B) + (A - B)).natDegree := by
        have h := Polynomial.natDegree_C_mul_le (2 : F)⁻¹ ((A + B) + (A - B)); rwa [← hA_eq] at h
      have h2 := le_trans h1 (Polynomial.natDegree_add_le (A + B) (A - B))
      omega
    have hdegB0 : B.natDegree = 0 := by
      have h1 : B.natDegree ≤ ((A + B) - (A - B)).natDegree := by
        have h := Polynomial.natDegree_C_mul_le (2 : F)⁻¹ ((A + B) - (A - B)); rwa [← hB_eq] at h
      have h2 := le_trans h1 (Polynomial.natDegree_sub_le (A + B) (A - B))
      omega
    omega

/-- Corollary: over ANY field `K` of char 0, `y^2 = x(x-1)(x-μ)` (`μ ≠ 0, 1`) has no non-constant
solution in `RatFunc K`. -/
theorem no_nonconst_ell_in_ratFunc_charZero {K : Type*} [Field K] [CharZero K]
    (μ : K) (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1)
    (x y : RatFunc K) (heq : y ^ 2 = x * (x - 1) * (x - RatFunc.C μ)) :
    x ∈ Set.range (RatFunc.C : K →+* RatFunc K) := by
  let P : K[X] := x.num
  let Q : K[X] := x.denom
  have hQne : Q ≠ 0 := RatFunc.denom_ne_zero x
  have hx_eq : x = algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q :=
    (RatFunc.num_div_denom x).symm
  have hcop : IsCoprime P Q := RatFunc.isCoprime_num_denom x
  let R : K[X] := P * Q * (P - Q) * (P - C μ * Q)
  have hsq_rat : (algebraMap K[X] (RatFunc K) (Q ^ 2) * y) ^ 2 = algebraMap K[X] (RatFunc K) R := by
    have hQ_rf : algebraMap K[X] (RatFunc K) Q ≠ 0 :=
      (map_ne_zero_iff (algebraMap K[X] (RatFunc K)) (IsFractionRing.injective K[X] (RatFunc K))).mpr hQne
    have hCμ : RatFunc.C μ = algebraMap K[X] (RatFunc K) (C μ) := rfl
    rw [mul_pow, heq, hx_eq, hCμ]
    simp only [R, map_mul, map_sub, map_pow]
    field_simp [hQ_rf]
  let z : RatFunc K := algebraMap K[X] (RatFunc K) (Q ^ 2) * y
  have hz_int : IsIntegral K[X] z := ⟨X ^ 2 - C R, Polynomial.monic_X_pow_sub_C R (by norm_num), by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero]
    exact hsq_rat⟩
  obtain ⟨W, hW⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz_int
  have hR_sq : IsSquare R := ⟨W, IsFractionRing.injective K[X] (RatFunc K) (by
    rw [map_mul _ W W, hW, ← sq]
    exact hsq_rat.symm)⟩
  let ι : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  have hμ0' : ι μ ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hμ0
  have hμ1' : ι μ ≠ 1 := fun h => hμ1 (ι.injective (by simpa using h))
  have hcop' : IsCoprime (P.map ι) (Q.map ι) := hcop.map (Polynomial.mapRingHom ι)
  have hQne' : Q.map ι ≠ 0 := fun h => hQne (Polynomial.map_injective ι ι.injective (by simpa using h))
  have hsq' : IsSquare (P.map ι * Q.map ι * (P.map ι - Q.map ι) * (P.map ι - C (ι μ) * Q.map ι)) := by
    obtain ⟨W0, hW0⟩ := hR_sq
    refine ⟨W0.map ι, ?_⟩
    have h1 := congrArg (Polynomial.map ι) hW0
    simpa [R, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C] using h1
  have hd0 : max (P.map ι).natDegree (Q.map ι).natDegree = 0 :=
    no_nonconst_ell_in_ratFunc _ (ι μ) hμ0' hμ1' (P.map ι) (Q.map ι) hcop' hQne' rfl hsq'
  have hdegP : P.natDegree = 0 := by
    have h1 : (P.map ι).natDegree = 0 := by omega
    rwa [Polynomial.natDegree_map_eq_of_injective ι.injective] at h1
  have hdegQ : Q.natDegree = 0 := by
    have h1 : (Q.map ι).natDegree = 0 := by omega
    rwa [Polynomial.natDegree_map_eq_of_injective ι.injective] at h1
  rw [Polynomial.natDegree_eq_zero] at hdegP hdegQ
  obtain ⟨cP, hcP⟩ := hdegP
  obtain ⟨cQ, hcQ⟩ := hdegQ
  refine ⟨cP / cQ, ?_⟩
  rw [hx_eq, ← hcP, ← hcQ, map_div₀]
  rfl

end MO306413

/-!
### Section 3: Valuation Analysis & Descent from `SquareEquivalent` to a Nonconstant Point on `E_μ(ℂ(E_λ))`
-/

namespace MO306413

open Polynomial
open scoped Classical

/-- `CharZero` instance for `EllFunc lam` via `ℂ →+* EllFunc lam`. -/
instance instCharZeroEllFunc (lam : ℂ) : CharZero (EllFunc lam) :=
  ⟨fun m n h => Nat.cast_injective ((algebraMap ℂ (EllFunc lam)).injective (by simpa using h))⟩

/-- `CharZero` instance for `IterRatFunc E k` whenever `CharZero E`. -/
instance instCharZeroIterRatFunc (E : Type*) [Field E] [CharZero E] (k : ℕ) :
    CharZero (IterRatFunc E k) :=
  ⟨fun m n h => Nat.cast_injective ((iterC (E := E) k).injective (by simpa using h))⟩

/-- Helper: `v.val x < v.val y → v.val (x - y) = v.val x`. -/
lemma DVal.val_sub_eq_left {K : Type*} [Field K] (v : DVal K) {x y : K}
    (h : v.val x < v.val y) : v.val (x - y) = v.val x := by
  rw [sub_eq_add_neg]; exact v.val_add_eq_left (by rwa [v.val_neg])

/-- Helper: `v.val y < v.val x → v.val (x - y) = v.val y`. -/
lemma DVal.val_sub_eq_right {K : Type*} [Field K] (v : DVal K) {x y : K}
    (h : v.val y < v.val x) : v.val (x - y) = v.val y := by
  rw [← v.val_neg (x - y), neg_sub]; exact v.val_sub_eq_left h

/-- Helper: `v.val (x ^ n) = (n : ℤ) * v.val x` for `x ≠ 0` (via `valZ`). -/
lemma DVal.val_zpow_of_val {K : Type*} [Field K] (v : DVal K) {x : K} {k : ℤ}
    (hx : v.val x = (k : WithTop ℤ)) (m : ℤ) :
    v.val (x ^ m) = ((m * k : ℤ) : WithTop ℤ) := by
  have hxne : x ≠ 0 := by intro h; rw [h, v.val_zero] at hx; exact WithTop.top_ne_coe hx
  induction m using Int.induction_on with
  | zero => simp [v.val_one]
  | succ n ih =>
    rw [zpow_add_one₀ hxne, v.val_mul, ih, hx, ← WithTop.coe_add, WithTop.coe_eq_coe]
    ring
  | pred n ih =>
    rw [zpow_sub_one₀ hxne, v.val_mul, ih]
    have hinv : v.val x⁻¹ = ((-k : ℤ) : WithTop ℤ) := by
      have h1 : v.val (x * x⁻¹) = (0 : ℤ) := by rw [mul_inv_cancel₀ hxne, v.val_one]
      rw [v.val_mul, hx] at h1
      cases hxi : v.val x⁻¹ with
      | top => rw [hxi] at h1; exact absurd h1 (by simp)
      | coe z =>
        rw [hxi, ← WithTop.coe_add, WithTop.coe_eq_coe] at h1
        have : z = -k := by omega
        subst this; rfl
    rw [hinv, ← WithTop.coe_add, WithTop.coe_eq_coe]
    ring

/-- Helper: `v.val x = (v.valZ x : WithTop ℤ)` for `x ≠ 0`. -/
lemma DVal.val_eq_valZ {K : Type*} [Field K] (v : DVal K) {x : K} (hx : x ≠ 0) :
    v.val x = (v.valZ x : WithTop ℤ) := by
  cases h : v.val x with
  | top => exact absurd ((v.val_eq_top x).mp h) hx
  | coe z => simp [DVal.valZ, h]

/-- Helper: if `v.val u = 0` and `v.val (u - s^2) > 0` (with `v.val s ≥ 0`), then `v.IsResSq u`. -/
lemma DVal.isResSq_of_val_sub_pos {K : Type*} [Field K] (v : DVal K) {u s : K}
    (hu : (0 : WithTop ℤ) ≤ v.val u) (hs : (0 : WithTop ℤ) ≤ v.val s)
    (hdiff : (0 : WithTop ℤ) < v.val (u - s ^ 2)) : v.IsResSq u := by
  refine ⟨hu, v.toRes ⟨s, hs⟩, ?_⟩
  have hsq : v.toRes ⟨s, hs⟩ ^ 2 = v.toRes ⟨s ^ 2, by
      change (0 : WithTop ℤ) ≤ v.val (s ^ 2); rw [sq, v.val_mul]; exact add_nonneg hs hs⟩ := by
    rw [sq, ← map_mul]; congr 1; exact Subtype.ext (sq s).symm
  rw [hsq, ← sub_eq_zero, ← map_sub]
  change Ideal.Quotient.mk v.maxIdeal ⟨s ^ 2 - u, _⟩ = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  change (0 : WithTop ℤ) < v.val (s ^ 2 - u)
  rw [← v.val_neg, neg_sub]
  exact hdiff

/-- Helper: if `v.val (u * w^2 - s^2) > 0` with `v.val u ≥ 0`, `v.val w = 0`, `v.val s ≥ 0`,
then `v.IsResSq u`. -/
lemma DVal.isResSq_of_mul_sq_sub_sq_pos {K : Type*} [Field K] (v : DVal K) {u w s : K}
    (hu : (0 : WithTop ℤ) ≤ v.val u) (hw : v.val w = (0 : ℤ)) (hs : (0 : WithTop ℤ) ≤ v.val s)
    (hdiff : (0 : WithTop ℤ) < v.val (u * w ^ 2 - s ^ 2)) : v.IsResSq u := by
  have hwne : w ≠ 0 := by intro h; rw [h, v.val_zero] at hw; exact WithTop.top_ne_coe hw
  have hwinv : v.val w⁻¹ = (0 : ℤ) := by
    have h1 := v.val_zpow_of_val hw (-1)
    simpa using h1
  have hsw : (0 : WithTop ℤ) ≤ v.val (s * w⁻¹) := by
    rw [v.val_mul, hwinv]; cases hvs : v.val s with
    | top => simp
    | coe z => rw [hvs] at hs; simpa using hs
  apply v.isResSq_of_val_sub_pos hu hsw
  have hrel : u - (s * w⁻¹) ^ 2 = (u * w ^ 2 - s ^ 2) * (w⁻¹) ^ 2 := by
    field_simp [hwne]
  rw [hrel, v.val_mul, sq (w⁻¹), v.val_mul, hwinv]
  simpa using hdiff

set_option maxHeartbeats 800000 in
/-- Core 4-case valuation analysis: if `v` is a discrete valuation on `KField n` (`2 ≤ n`)
trivial on `ℂˣ` and ramified at `(t_0, p_μ)` (with `μ ≠ 0, 1`), then `v(t_0) = 0`, `v(t_1) ≥ 0`,
`v(p_μ) > 0`, and `toRes(t_0) ∉ ℂ`. -/
lemma ramified_pLam_implies_residue_point {n : ℕ} (hn : 2 ≤ n) {μ : ℂ} (hμ0 : μ ≠ 0) (_hμ1 : μ ≠ 1)
    (v : DVal (KField n)) (hvC : ∀ c : ℂ, c ≠ 0 → v.val (mvC c) = (0 : ℤ))
    (hram : v.Ramified (mvVar ⟨0, by omega⟩) (pLam n hn μ)) :
    ∃ (ht0 : (0 : WithTop ℤ) ≤ v.val (mvVar ⟨0, by omega⟩))
      (ht1 : (0 : WithTop ℤ) ≤ v.val (mvVar ⟨1, by omega⟩)),
      v.toRes ⟨mvVar ⟨1, by omega⟩, ht1⟩ ^ 2 =
        v.toRes ⟨mvVar ⟨0, by omega⟩, ht0⟩ *
        (v.toRes ⟨mvVar ⟨0, by omega⟩, ht0⟩ - 1) *
        (v.toRes ⟨mvVar ⟨0, by omega⟩, ht0⟩ -
          v.toRes ⟨mvC μ, by change (0 : WithTop ℤ) ≤ v.val (mvC μ); rw [hvC μ hμ0]; exact le_refl _⟩) ∧
      ∀ c : ℂ, ∀ hc : (0 : WithTop ℤ) ≤ v.val (mvC c),
        v.toRes ⟨mvVar ⟨0, by omega⟩, ht0⟩ ≠ v.toRes ⟨mvC c, hc⟩ := by
  let t0 : KField n := mvVar ⟨0, by omega⟩
  let t1 : KField n := mvVar ⟨1, by omega⟩
  let p : KField n := pLam n hn μ
  let r : KField n := t0 * (t0 - 1) * (t0 - mvC μ)
  have hp_eq : p = t1 ^ 2 - r := rfl
  obtain ⟨ht0_ne, hp_ne, π, hπ, hcases⟩ := hram
  have ht1_ne : t1 ≠ 0 := mvVar_ne_zero _
  have hπ_ne : π ≠ 0 := by intro h; rw [h, v.val_zero] at hπ; exact WithTop.top_ne_coe hπ
  set k0 := v.valZ t0
  set k1 := v.valZ t1
  set kb := v.valZ p
  have hvt0 : v.val t0 = (k0 : WithTop ℤ) := v.val_eq_valZ ht0_ne
  have hvt1 : v.val t1 = (k1 : WithTop ℤ) := v.val_eq_valZ ht1_ne
  have hvp : v.val p = (kb : WithTop ℤ) := v.val_eq_valZ hp_ne
  have hvt1sq : v.val (t1 ^ 2) = ((2 * k1 : ℤ) : WithTop ℤ) := by
    rw [sq, v.val_mul, hvt1, ← WithTop.coe_add, WithTop.coe_eq_coe]; omega
  have hv1 : v.val (1 : KField n) = (0 : ℤ) := v.val_one
  have hvμ : v.val (mvC μ) = (0 : ℤ) := hvC μ hμ0
  have hvπ_zpow : ∀ m : ℤ, v.val (π ^ m) = (m : WithTop ℤ) := fun m => by
    have := v.val_zpow_of_val hπ m; simpa using this
  -- First rule out k0 < 0 and k0 > 0
  have hk0_eq : k0 = 0 := by
    rcases lt_trichotomy k0 0 with hk0_neg | hk0_zero | hk0_pos
    · -- Case 1: k0 < 0
      exfalso
      have hvt0_lt0 : v.val t0 < (0 : ℤ) := by rw [hvt0]; exact WithTop.coe_lt_coe.mpr hk0_neg
      have hv_t0m1 : v.val (t0 - 1) = (k0 : WithTop ℤ) := by
        rw [v.val_sub_eq_left (by rwa [hv1]), hvt0]
      have hv_t0mμ : v.val (t0 - mvC μ) = (k0 : WithTop ℤ) := by
        rw [v.val_sub_eq_left (by rwa [hvμ]), hvt0]
      have hvr : v.val r = ((3 * k0 : ℤ) : WithTop ℤ) := by
        simp only [r, v.val_mul, hvt0, hv_t0m1, hv_t0mμ, ← WithTop.coe_add, WithTop.coe_eq_coe]
        omega
      -- Analyze hcases
      rcases hcases with ⟨hk0_ev, hkb_odd, hna0⟩ | ⟨hk0_odd, hkb_ev, hnb0⟩ | ⟨hk0_odd, hkb_odd, hnab⟩
      · -- k0 even, kb odd
        obtain ⟨m, hm⟩ := hk0_ev
        have hkb_gt : 3 * k0 < kb := by
          by_contra hle; push Not at hle
          rcases lt_or_eq_of_le (le_of_not_gt (fun hgt => by
            -- If 2*k1 < 3*k0, then kb = 2*k1 (even)
            have hlt : v.val (t1 ^ 2) < v.val r := by
              rw [hvt1sq, hvr]; exact WithTop.coe_lt_coe.mpr hgt
            have hvp_eq : v.val p = ((2 * k1 : ℤ) : WithTop ℤ) := by
              rw [hp_eq, v.val_sub_eq_left hlt, hvt1sq]
            rw [hvp, WithTop.coe_eq_coe] at hvp_eq
            obtain ⟨q, hq⟩ := hkb_odd; omega)) with hge | _
          · -- 3*k0 < 2*k1 => kb = 3*k0 (even, since k0 = 2m)
            have hlt : v.val r < v.val (t1 ^ 2) := by
              rw [hvr, hvt1sq]; exact WithTop.coe_lt_coe.mpr hge
            have hvp_eq : v.val p = ((3 * k0 : ℤ) : WithTop ℤ) := by
              rw [hp_eq, v.val_sub_eq_right hlt, hvr]
            rw [hvp, WithTop.coe_eq_coe] at hvp_eq
            obtain ⟨q, hq⟩ := hkb_odd; omega
          · -- 2*k1 = 3*k0 => v(p) ≥ 3*k0, and kb odd ≠ 3*k0 (even) => kb > 3*k0
            have hge_p : ((3 * k0 : ℤ) : WithTop ℤ) ≤ v.val p := by
              calc ((3 * k0 : ℤ) : WithTop ℤ) = min (v.val (t1 ^ 2)) (v.val (-r)) := by
                    rw [hvt1sq, v.val_neg, hvr]; simp [show 2 * k1 = 3 * k0 by omega]
                _ ≤ v.val (t1 ^ 2 + (-r)) := v.val_add_ge _ _
                _ = v.val p := by rw [← sub_eq_add_neg]; rfl
            rw [hvp, WithTop.coe_le_coe] at hge_p
            obtain ⟨q, hq⟩ := hkb_odd; omega
        -- Since kb > 3*k0, we must have 2*k1 = 3*k0 = 6*m, so k1 = 3*m
        have hk1_eq : k1 = 3 * m := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hvp_eq : v.val p = ((2 * k1 : ℤ) : WithTop ℤ) := by
              rw [hp_eq, v.val_sub_eq_left (by rw [hvt1sq, hvr]; exact WithTop.coe_lt_coe.mpr (by omega)), hvt1sq]
            rw [hvp, WithTop.coe_eq_coe] at hvp_eq; omega
          · have hvp_eq : v.val p = ((3 * k0 : ℤ) : WithTop ℤ) := by
              rw [hp_eq, v.val_sub_eq_right (by rw [hvr, hvt1sq]; exact WithTop.coe_lt_coe.mpr (by omega)), hvr]
            rw [hvp, WithTop.coe_eq_coe] at hvp_eq; omega
        -- Now a0 = t0 * π^(-k0), u = t1 / (t0^2 * π^(-m)), v(u) = 0, and a0 * u^2 - 1 = p / t0^3 + (1 - (1 - 1/t0)(1 - μ/t0)) has v > 0!
        apply hna0
        let a0 := t0 * π ^ (-k0)
        let u := t1 * t0 ^ (-2 : ℤ) * π ^ m
        have hva0 : v.val a0 = (0 : ℤ) := by
          simp only [a0, v.val_mul, hvt0, hvπ_zpow, ← WithTop.coe_add, WithTop.coe_eq_coe]; omega
        have hvu : v.val u = (0 : ℤ) := by
          simp only [u, v.val_mul, hvt1, v.val_zpow_of_val hvt0 (-2), hvπ_zpow,
            ← WithTop.coe_add, WithTop.coe_eq_coe]; omega
        apply v.isResSq_of_mul_sq_sub_sq_pos (w := u) (s := 1) (by rw [hva0]; exact le_refl _) hvu (by rw [hv1]; exact le_refl _)
        have hdiff_eq : a0 * u ^ 2 - 1 ^ 2 = p * t0 ^ (-3 : ℤ) + (-1 - mvC μ) * t0 ^ (-1 : ℤ) + mvC μ * t0 ^ (-2 : ℤ) := by
          simp only [a0, u, p, pLam, t0, t1]
          have hπm : π ^ (-k0) * (π ^ m) ^ 2 = 1 := by
            rw [show (π ^ m) ^ 2 = π ^ (2 * m) by rw [← zpow_natCast, ← zpow_mul]; congr 1; ring,
              ← zpow_add₀ hπ_ne, show -k0 + 2 * m = 0 by omega, zpow_zero]
          have ht0_1 : t0 * (t0 ^ (-2 : ℤ)) ^ 2 = t0 ^ (-3 : ℤ) := by
            rw [show (t0 ^ (-2 : ℤ)) ^ 2 = t0 ^ (-4 : ℤ) by rw [← zpow_natCast, ← zpow_mul]; rfl,
              ← zpow_one_add₀ ht0_ne]; rfl
          have ht0_m1 : t0 * t0 ^ (-1 : ℤ) = 1 := by rw [← zpow_one_add₀ ht0_ne]; simp
          have ht0_m2 : t0 ^ 2 * t0 ^ (-2 : ℤ) = 1 := by rw [show t0 ^ 2 = t0 ^ (2 : ℤ) from rfl, ← zpow_add₀ ht0_ne]; simp
          have ht0_m3 : t0 ^ 3 * t0 ^ (-3 : ℤ) = 1 := by rw [show t0 ^ 3 = t0 ^ (3 : ℤ) from rfl, ← zpow_add₀ ht0_ne]; simp
          calc t0 * π ^ (-k0) * (t1 * t0 ^ (-2 : ℤ) * π ^ m) ^ 2 - 1 ^ 2
              = t1 ^ 2 * (t0 * (t0 ^ (-2 : ℤ)) ^ 2) * (π ^ (-k0) * (π ^ m) ^ 2) - 1 := by ring
            _ = t1 ^ 2 * t0 ^ (-3 : ℤ) - 1 := by rw [ht0_1, hπm, mul_one]
            _ = (t1 ^ 2 - t0 * (t0 - 1) * (t0 - mvC μ)) * t0 ^ (-3 : ℤ) +
                (t0 ^ 3 * t0 ^ (-3 : ℤ) - 1) +
                (-1 - mvC μ) * (t0 ^ 2 * t0 ^ (-3 : ℤ)) +
                mvC μ * (t0 * t0 ^ (-3 : ℤ)) := by ring
            _ = (t1 ^ 2 - t0 * (t0 - 1) * (t0 - mvC μ)) * t0 ^ (-3 : ℤ) +
                (-1 - mvC μ) * t0 ^ (-1 : ℤ) + mvC μ * t0 ^ (-2 : ℤ) := by
                rw [ht0_m3, sub_self, add_zero,
                  show t0 ^ 2 * t0 ^ (-3 : ℤ) = t0 ^ (-1 : ℤ) by rw [show t0 ^ 2 = t0 ^ (2 : ℤ) from rfl, ← zpow_add₀ ht0_ne]; rfl,
                  show t0 * t0 ^ (-3 : ℤ) = t0 ^ (-2 : ℤ) by rw [← zpow_one_add₀ ht0_ne]; rfl]
        rw [hdiff_eq]
        have hterm1 : (0 : WithTop ℤ) < v.val (p * t0 ^ (-3 : ℤ)) := by
          rw [v.val_mul, hvp, v.val_zpow_of_val hvt0 (-3), ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_lt_coe]
          omega
        have hterm2 : (0 : WithTop ℤ) < v.val ((-1 - mvC μ) * t0 ^ (-1 : ℤ)) := by
          have hc_ge : (0 : WithTop ℤ) ≤ v.val (-1 - mvC μ) := by
            calc (0 : WithTop ℤ) = min (v.val (-1 : KField n)) (v.val (-mvC μ)) := by
                  rw [v.val_neg, hv1, v.val_neg, hvμ, min_self]; rfl
              _ ≤ v.val ((-1 : KField n) + (-mvC μ)) := v.val_add_ge _ _
              _ = v.val (-1 - mvC μ) := by ring_nf
          rw [v.val_mul, v.val_zpow_of_val hvt0 (-1)]
          cases hvc : v.val (-1 - mvC μ) with
          | top => rw [WithTop.top_add]; exact WithTop.coe_lt_top _
          | coe z =>
            rw [hvc, ← WithTop.coe_zero, WithTop.coe_le_coe] at hc_ge
            rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_lt_coe]; omega
        have hterm3 : (0 : WithTop ℤ) < v.val (mvC μ * t0 ^ (-2 : ℤ)) := by
          rw [v.val_mul, hvμ, v.val_zpow_of_val hvt0 (-2), ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_lt_coe]
          omega
        exact lt_of_lt_of_le (lt_min (lt_min hterm1 hterm2) hterm3)
          (le_trans (min_le_min_right _ (v.val_add_ge _ _)) (v.val_add_ge _ _))
      · -- k0 odd, kb even => must have 2*k1 < 3*k0 and kb = 2*k1, so b0 is a residue square!
        obtain ⟨q, hq⟩ := hk0_odd
        have h2k1_lt : 2 * k1 < 3 * k0 := by
          by_contra hge; push Not at hge
          have hgt : 3 * k0 < 2 * k1 := by omega
          have hvp_eq : v.val p = ((3 * k0 : ℤ) : WithTop ℤ) := by
            rw [hp_eq, v.val_sub_eq_right (by rw [hvr, hvt1sq]; exact WithTop.coe_lt_coe.mpr hgt), hvr]
          rw [hvp, WithTop.coe_eq_coe] at hvp_eq
          obtain ⟨m, hm⟩ := hkb_ev; omega
        have hkb_eq : kb = 2 * k1 := by
          have hvp_eq : v.val p = ((2 * k1 : ℤ) : WithTop ℤ) := by
            rw [hp_eq, v.val_sub_eq_left (by rw [hvt1sq, hvr]; exact WithTop.coe_lt_coe.mpr h2k1_lt), hvt1sq]
          rw [hvp, WithTop.coe_eq_coe] at hvp_eq; exact hvp_eq
        apply hnb0
        let b0 := p * π ^ (-kb)
        let s := t1 * π ^ (-k1)
        have hvb0 : v.val b0 = (0 : ℤ) := by
          simp only [b0, v.val_mul, hvp, hvπ_zpow, ← WithTop.coe_add, WithTop.coe_eq_coe]; omega
        have hvs : v.val s = (0 : ℤ) := by
          simp only [s, v.val_mul, hvt1, hvπ_zpow, ← WithTop.coe_add, WithTop.coe_eq_coe]; omega
        apply v.isResSq_of_val_sub_pos (s := s) (by rw [hvb0]; exact le_refl _) (by rw [hvs]; exact le_refl _)
        have hdiff : b0 - s ^ 2 = -r * π ^ (-kb) := by
          simp only [b0, s, hp_eq]
          have hπ2 : (π ^ (-k1)) ^ 2 = π ^ (-kb) := by
            rw [← zpow_natCast, ← zpow_mul]; congr 1; omega
          calc (t1 ^ 2 - r) * π ^ (-kb) - (t1 * π ^ (-k1)) ^ 2
              = (t1 ^ 2 - r) * π ^ (-kb) - t1 ^ 2 * (π ^ (-k1)) ^ 2 := by ring
            _ = -r * π ^ (-kb) := by rw [hπ2]; ring
        rw [hdiff, v.val_mul, v.val_neg, hvr, hvπ_zpow, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_lt_coe]
        omega
      · -- k0 odd, kb odd => must have 3*k0 < 2*k1 and kb = 3*k0, so -a0 * b0 is a residue square!
        obtain ⟨q, hq⟩ := hk0_odd
        have h3k0_lt : 3 * k0 < 2 * k1 := by
          by_contra hge; push Not at hge
          have hlt : 2 * k1 < 3 * k0 := by omega
          have hvp_eq : v.val p = ((2 * k1 : ℤ) : WithTop ℤ) := by
            rw [hp_eq, v.val_sub_eq_left (by rw [hvt1sq, hvr]; exact WithTop.coe_lt_coe.mpr hlt), hvt1sq]
          rw [hvp, WithTop.coe_eq_coe] at hvp_eq
          obtain ⟨m, hm⟩ := hkb_odd; omega
        have hkb_eq : kb = 3 * k0 := by
          have hvp_eq : v.val p = ((3 * k0 : ℤ) : WithTop ℤ) := by
            rw [hp_eq, v.val_sub_eq_right (by rw [hvr, hvt1sq]; exact WithTop.coe_lt_coe.mpr h3k0_lt), hvr]
          rw [hvp, WithTop.coe_eq_coe] at hvp_eq; exact hvp_eq
        apply hnab
        let b0 := p * π ^ (-kb)
        let ab := -(t0 * π ^ (-k0)) * b0
        let s := t0 ^ 2 * π ^ (-2 * k0)
        have hvb0 : v.val b0 = (0 : ℤ) := by
          simp only [b0, v.val_mul, hvp, hvπ_zpow, ← WithTop.coe_add, WithTop.coe_eq_coe]; omega
        have hb0_ne : b0 ≠ 0 := by intro h; rw [h, v.val_zero] at hvb0; exact WithTop.top_ne_coe hvb0
        have hvdiv : v.val (-(t0 * π ^ (-k0)) / b0) = (0 : ℤ) := by
          rw [div_eq_mul_inv, v.val_mul, v.val_neg, v.val_mul, hvt0, hvπ_zpow,
            show v.val b0⁻¹ = (0 : ℤ) by simpa using v.val_zpow_of_val hvb0 (-1),
            ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_eq_coe]; omega
        have hvs : v.val s = (0 : ℤ) := by
          simp only [s, sq, v.val_mul, hvt0, hvπ_zpow, ← WithTop.coe_add, WithTop.coe_eq_coe]; omega
        apply v.isResSq_of_mul_sq_sub_sq_pos (w := b0) (s := s) (by rw [hvdiv]; exact le_refl _) hvb0 (by rw [hvs]; exact le_refl _)
        have hmul_eq : -(t0 * π ^ (-k0)) / b0 * b0 ^ 2 = ab := by
          dsimp only [ab]; field_simp [hb0_ne]
        rw [hmul_eq]
        have hdiff : ab - s ^ 2 = (-(t0 * t1 ^ 2) + (-1 - mvC μ) * t0 ^ 3 + mvC μ * t0 ^ 2) * π ^ (-4 * k0) := by
          simp only [ab, s, p, pLam, t0, t1]
          have hπ4 : π ^ (-k0) * π ^ (-kb) = π ^ (-4 * k0) := by
            rw [← zpow_add₀ hπ_ne]; congr 1; omega
          have hπ4' : (π ^ (-2 * k0)) ^ 2 = π ^ (-4 * k0) := by
            rw [← zpow_natCast, ← zpow_mul]; congr 1; omega
          calc -(t0 * π ^ (-k0)) * ((t1 ^ 2 - t0 * (t0 - 1) * (t0 - mvC μ)) * π ^ (-kb)) -
                (t0 ^ 2 * π ^ (-2 * k0)) ^ 2
              = (-t0 * (t1 ^ 2 - t0 * (t0 - 1) * (t0 - mvC μ))) * (π ^ (-k0) * π ^ (-kb)) -
                t0 ^ 4 * (π ^ (-2 * k0)) ^ 2 := by ring
            _ = (-(t0 * t1 ^ 2) + (-1 - mvC μ) * t0 ^ 3 + mvC μ * t0 ^ 2) * π ^ (-4 * k0) := by
                rw [hπ4, hπ4']; ring
        rw [hdiff, v.val_mul, hvπ_zpow]
        have hterm1 : ((4 * k0 : ℤ) : WithTop ℤ) < v.val (-(t0 * t1 ^ 2)) := by
          rw [v.val_neg, v.val_mul, hvt0, hvt1sq, ← WithTop.coe_add, WithTop.coe_lt_coe]; omega
        have hterm2 : ((4 * k0 : ℤ) : WithTop ℤ) < v.val ((-1 - mvC μ) * t0 ^ 3) := by
          have hc_ge : (0 : WithTop ℤ) ≤ v.val (-1 - mvC μ) := by
            calc (0 : WithTop ℤ) = min (v.val (-1 : KField n)) (v.val (-mvC μ)) := by
                  rw [v.val_neg, hv1, v.val_neg, hvμ, min_self]; rfl
              _ ≤ v.val ((-1 : KField n) + (-mvC μ)) := v.val_add_ge _ _
              _ = v.val (-1 - mvC μ) := by ring_nf
          have hvt03 : v.val (t0 ^ 3) = ((3 * k0 : ℤ) : WithTop ℤ) := by
            rw [show t0 ^ 3 = t0 * (t0 * t0) by ring, v.val_mul, v.val_mul, hvt0,
              ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_eq_coe]; omega
          rw [v.val_mul, hvt03]
          cases hvc : v.val (-1 - mvC μ) with
          | top => rw [WithTop.top_add]; exact WithTop.coe_lt_top _
          | coe z =>
            rw [hvc, ← WithTop.coe_zero, WithTop.coe_le_coe] at hc_ge
            rw [← WithTop.coe_add, WithTop.coe_lt_coe]; omega
        have hterm3 : ((4 * k0 : ℤ) : WithTop ℤ) < v.val (mvC μ * t0 ^ 2) := by
          have hvt02 : v.val (t0 ^ 2) = ((2 * k0 : ℤ) : WithTop ℤ) := by
            rw [sq, v.val_mul, hvt0, ← WithTop.coe_add, WithTop.coe_eq_coe]; omega
          rw [v.val_mul, hvμ, hvt02, ← WithTop.coe_add, WithTop.coe_lt_coe]; omega
        have hsum_gt : ((4 * k0 : ℤ) : WithTop ℤ) <
            v.val (-(t0 * t1 ^ 2) + (-1 - mvC μ) * t0 ^ 3 + mvC μ * t0 ^ 2) :=
          lt_of_lt_of_le (lt_min (lt_min hterm1 hterm2) hterm3)
            (le_trans (min_le_min_right _ (v.val_add_ge _ _)) (v.val_add_ge _ _))
        cases hvs' : v.val (-(t0 * t1 ^ 2) + (-1 - mvC μ) * t0 ^ 3 + mvC μ * t0 ^ 2) with
        | top => rw [WithTop.top_add]; exact WithTop.coe_lt_top 0
        | coe z =>
          rw [hvs', WithTop.coe_lt_coe] at hsum_gt
          rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_lt_coe]; omega
    · exact hk0_zero
    · -- Case 2: k0 > 0
      exfalso
      obtain ⟨sμ, hsμ⟩ := IsAlgClosed.exists_pow_nat_eq μ (by norm_num : 0 < 2)
      have hsμ_ne : sμ ≠ 0 := fun h => hμ0 (by rw [← hsμ, h, zero_pow two_ne_zero])
      have hvsμ : v.val (mvC sμ) = (0 : ℤ) := hvC sμ hsμ_ne
      have hvt0_gt0 : (0 : ℤ) < v.val t0 := by rw [hvt0]; exact WithTop.coe_lt_coe.mpr hk0_pos
      have hv_t0m1 : v.val (t0 - 1) = (0 : ℤ) := by
        rw [v.val_sub_eq_right (by rwa [hv1]), hv1]
      have hv_t0mμ : v.val (t0 - mvC μ) = (0 : ℤ) := by
        rw [v.val_sub_eq_right (by rwa [hvμ]), hvμ]
      have hvr : v.val r = (k0 : WithTop ℤ) := by
        simp only [r, v.val_mul, hvt0, hv_t0m1, hv_t0mμ, ← WithTop.coe_add, WithTop.coe_eq_coe]
        omega
      rcases hcases with ⟨hk0_ev, hkb_odd, hna0⟩ | ⟨hk0_odd, hkb_ev, hnb0⟩ | ⟨hk0_odd, hkb_odd, hnab⟩
      · -- k0 = 2*m even, kb odd => must have k1 = m and kb > k0, so a0 is a residue square!
        obtain ⟨m, hm⟩ := hk0_ev
        have hk1_eq : k1 = m := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hvp_eq : v.val p = ((2 * k1 : ℤ) : WithTop ℤ) := by
              rw [hp_eq, v.val_sub_eq_left (by rw [hvt1sq, hvr]; exact WithTop.coe_lt_coe.mpr (by omega)), hvt1sq]
            rw [hvp, WithTop.coe_eq_coe] at hvp_eq; obtain ⟨q, hq⟩ := hkb_odd; omega
          · have hvp_eq : v.val p = (k0 : WithTop ℤ) := by
              rw [hp_eq, v.val_sub_eq_right (by rw [hvr, hvt1sq]; exact WithTop.coe_lt_coe.mpr (by omega)), hvr]
            rw [hvp, WithTop.coe_eq_coe] at hvp_eq; obtain ⟨q, hq⟩ := hkb_odd; omega
        have hkb_gt : k0 < kb := by
          have hge_p : (k0 : WithTop ℤ) ≤ v.val p := by
            calc (k0 : WithTop ℤ) = min (v.val (t1 ^ 2)) (v.val (-r)) := by
                  rw [hvt1sq, v.val_neg, hvr]; simp [show 2 * k1 = k0 by omega]
              _ ≤ v.val (t1 ^ 2 + (-r)) := v.val_add_ge _ _
              _ = v.val p := by rw [← sub_eq_add_neg]; rfl
          rw [hvp, WithTop.coe_le_coe] at hge_p
          obtain ⟨q, hq⟩ := hkb_odd; omega
        -- a0 * (mvC sμ)^2 - (t1 * π^(-m))^2 = -(p + t0^3 - (1 + μ)*t0^2) * π^(-k0) has v > 0!
        apply hna0
        let a0 := t0 * π ^ (-k0)
        let u := t1 * π ^ (-m)
        have hva0 : v.val a0 = (0 : ℤ) := by
          simp only [a0, v.val_mul, hvt0, hvπ_zpow, ← WithTop.coe_add, WithTop.coe_eq_coe]; omega
        have hvu : v.val u = (0 : ℤ) := by
          simp only [u, v.val_mul, hvt1, hvπ_zpow, ← WithTop.coe_add, WithTop.coe_eq_coe]; omega
        apply v.isResSq_of_mul_sq_sub_sq_pos (w := mvC sμ) (s := u) (by rw [hva0]; exact le_refl _) hvsμ (by rw [hvu]; exact le_refl _)
        have hdiff : a0 * (mvC sμ) ^ 2 - u ^ 2 = (-p - t0 ^ 3 + (1 + mvC μ) * t0 ^ 2) * π ^ (-k0) := by
          simp only [a0, u, p, pLam, t0, t1]
          have hsμ_k : (mvC sμ : KField n) ^ 2 = mvC μ := by unfold mvC; rw [← map_pow, hsμ]
          have hπ2 : (π ^ (-m)) ^ 2 = π ^ (-k0) := by
            rw [← zpow_natCast, ← zpow_mul]; congr 1; omega
          calc t0 * π ^ (-k0) * (mvC sμ) ^ 2 - (t1 * π ^ (-m)) ^ 2
              = t0 * mvC μ * π ^ (-k0) - t1 ^ 2 * (π ^ (-m)) ^ 2 := by rw [hsμ_k]; ring
            _ = (-(t1 ^ 2 - t0 * (t0 - 1) * (t0 - mvC μ)) - t0 ^ 3 + (1 + mvC μ) * t0 ^ 2) * π ^ (-k0) := by
                rw [hπ2]; ring
        rw [hdiff, v.val_mul, hvπ_zpow]
        have hterm1 : (k0 : WithTop ℤ) < v.val (-p) := by
          rw [v.val_neg, hvp, WithTop.coe_lt_coe]; exact hkb_gt
        have hterm2 : (k0 : WithTop ℤ) < v.val (-t0 ^ 3) := by
          rw [v.val_neg, show t0 ^ 3 = t0 * (t0 * t0) by ring, v.val_mul, v.val_mul, hvt0,
            ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe]; omega
        have hterm3 : (k0 : WithTop ℤ) < v.val ((1 + mvC μ) * t0 ^ 2) := by
          have hc_ge : (0 : WithTop ℤ) ≤ v.val (1 + mvC μ) := by
            calc (0 : WithTop ℤ) = min (v.val (1 : KField n)) (v.val (mvC μ)) := by
                  rw [hv1, hvμ, min_self]; rfl
              _ ≤ v.val (1 + mvC μ) := v.val_add_ge _ _
          have hvt02 : v.val (t0 ^ 2) = ((2 * k0 : ℤ) : WithTop ℤ) := by
            rw [sq, v.val_mul, hvt0, ← WithTop.coe_add, WithTop.coe_eq_coe]; omega
          rw [v.val_mul, hvt02]
          cases hvc : v.val (1 + mvC μ) with
          | top => rw [WithTop.top_add]; exact WithTop.coe_lt_top _
          | coe z =>
            rw [hvc, ← WithTop.coe_zero, WithTop.coe_le_coe] at hc_ge
            rw [← WithTop.coe_add, WithTop.coe_lt_coe]; omega
        have hsum_gt : (k0 : WithTop ℤ) < v.val (-p - t0 ^ 3 + (1 + mvC μ) * t0 ^ 2) := by
          rw [sub_eq_add_neg]
          exact lt_of_lt_of_le (lt_min (lt_min hterm1 hterm2) hterm3)
            (le_trans (min_le_min_right _ (v.val_add_ge _ _)) (v.val_add_ge _ _))
        cases hvs' : v.val (-p - t0 ^ 3 + (1 + mvC μ) * t0 ^ 2) with
        | top => rw [WithTop.top_add]; exact WithTop.coe_lt_top 0
        | coe z =>
          rw [hvs', WithTop.coe_lt_coe] at hsum_gt
          rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_lt_coe]; omega
      · -- k0 odd, kb even => 2*k1 < k0 and kb = 2*k1 => b0 is a residue square!
        obtain ⟨q, hq⟩ := hk0_odd
        have h2k1_lt : 2 * k1 < k0 := by
          by_contra hge; push Not at hge
          have hgt : k0 < 2 * k1 := by omega
          have hvp_eq : v.val p = (k0 : WithTop ℤ) := by
            rw [hp_eq, v.val_sub_eq_right (by rw [hvr, hvt1sq]; exact WithTop.coe_lt_coe.mpr hgt), hvr]
          rw [hvp, WithTop.coe_eq_coe] at hvp_eq; obtain ⟨m, hm⟩ := hkb_ev; omega
        have hkb_eq : kb = 2 * k1 := by
          have hvp_eq : v.val p = ((2 * k1 : ℤ) : WithTop ℤ) := by
            rw [hp_eq, v.val_sub_eq_left (by rw [hvt1sq, hvr]; exact WithTop.coe_lt_coe.mpr h2k1_lt), hvt1sq]
          rw [hvp, WithTop.coe_eq_coe] at hvp_eq; exact hvp_eq
        apply hnb0
        let b0 := p * π ^ (-kb)
        let s := t1 * π ^ (-k1)
        have hvb0 : v.val b0 = (0 : ℤ) := by
          simp only [b0, v.val_mul, hvp, hvπ_zpow, ← WithTop.coe_add, WithTop.coe_eq_coe]; omega
        have hvs : v.val s = (0 : ℤ) := by
          simp only [s, v.val_mul, hvt1, hvπ_zpow, ← WithTop.coe_add, WithTop.coe_eq_coe]; omega
        apply v.isResSq_of_val_sub_pos (s := s) (by rw [hvb0]; exact le_refl _) (by rw [hvs]; exact le_refl _)
        have hdiff : b0 - s ^ 2 = -r * π ^ (-kb) := by
          simp only [b0, s, hp_eq]
          have hπ2 : (π ^ (-k1)) ^ 2 = π ^ (-kb) := by
            rw [← zpow_natCast, ← zpow_mul]; congr 1; omega
          calc (t1 ^ 2 - r) * π ^ (-kb) - (t1 * π ^ (-k1)) ^ 2
              = (t1 ^ 2 - r) * π ^ (-kb) - t1 ^ 2 * (π ^ (-k1)) ^ 2 := by ring
            _ = -r * π ^ (-kb) := by rw [hπ2]; ring
        rw [hdiff, v.val_mul, v.val_neg, hvr, hvπ_zpow, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_lt_coe]
        omega
      · -- k0 odd, kb odd => k0 < 2*k1 and kb = k0 => -a0 * b0 has residue (toRes (t0 * π^(-k0) * mvC sμ))^2!
        obtain ⟨q, hq⟩ := hk0_odd
        have hk0_lt : k0 < 2 * k1 := by
          by_contra hge; push Not at hge
          have hlt : 2 * k1 < k0 := by omega
          have hvp_eq : v.val p = ((2 * k1 : ℤ) : WithTop ℤ) := by
            rw [hp_eq, v.val_sub_eq_left (by rw [hvt1sq, hvr]; exact WithTop.coe_lt_coe.mpr hlt), hvt1sq]
          rw [hvp, WithTop.coe_eq_coe] at hvp_eq; obtain ⟨m, hm⟩ := hkb_odd; omega
        have hkb_eq : kb = k0 := by
          have hvp_eq : v.val p = (k0 : WithTop ℤ) := by
            rw [hp_eq, v.val_sub_eq_right (by rw [hvr, hvt1sq]; exact WithTop.coe_lt_coe.mpr hk0_lt), hvr]
          rw [hvp, WithTop.coe_eq_coe] at hvp_eq; exact hvp_eq
        apply hnab
        let b0 := p * π ^ (-kb)
        let ab := -(t0 * π ^ (-k0)) * b0
        let s := t0 * π ^ (-k0) * mvC sμ
        have hvb0 : v.val b0 = (0 : ℤ) := by
          simp only [b0, v.val_mul, hvp, hvπ_zpow, ← WithTop.coe_add, WithTop.coe_eq_coe]; omega
        have hb0_ne : b0 ≠ 0 := by intro h; rw [h, v.val_zero] at hvb0; exact WithTop.top_ne_coe hvb0
        have hvdiv : v.val (-(t0 * π ^ (-k0)) / b0) = (0 : ℤ) := by
          rw [div_eq_mul_inv, v.val_mul, v.val_neg, v.val_mul, hvt0, hvπ_zpow,
            show v.val b0⁻¹ = (0 : ℤ) by simpa using v.val_zpow_of_val hvb0 (-1),
            ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_eq_coe]; omega
        have hvs : v.val s = (0 : ℤ) := by
          simp only [s, v.val_mul, hvt0, hvπ_zpow, hvsμ, ← WithTop.coe_add, WithTop.coe_eq_coe]; omega
        apply v.isResSq_of_mul_sq_sub_sq_pos (w := b0) (s := s) (by rw [hvdiv]; exact le_refl _) hvb0 (by rw [hvs]; exact le_refl _)
        have hmul_eq : -(t0 * π ^ (-k0)) / b0 * b0 ^ 2 = ab := by
          dsimp only [ab]; field_simp [hb0_ne]
        rw [hmul_eq]
        have hdiff : ab - s ^ 2 = (-(t0 * t1 ^ 2) + t0 ^ 4 + (-1 - mvC μ) * t0 ^ 3) * π ^ (-2 * k0) := by
          simp only [ab, s, p, pLam, t0, t1]
          have hsμ_k : (mvC sμ : KField n) ^ 2 = mvC μ := by unfold mvC; rw [← map_pow, hsμ]
          have hπ2 : π ^ (-k0) * π ^ (-kb) = π ^ (-2 * k0) := by
            rw [← zpow_add₀ hπ_ne]; congr 1; omega
          have hπ2' : (π ^ (-k0)) ^ 2 = π ^ (-2 * k0) := by
            rw [← zpow_natCast, ← zpow_mul]; congr 1; omega
          calc -(t0 * π ^ (-k0)) * ((t1 ^ 2 - t0 * (t0 - 1) * (t0 - mvC μ)) * π ^ (-kb)) -
                (t0 * π ^ (-k0) * mvC sμ) ^ 2
              = (-t0 * (t1 ^ 2 - t0 * (t0 - 1) * (t0 - mvC μ))) * (π ^ (-k0) * π ^ (-kb)) -
                t0 ^ 2 * (mvC sμ) ^ 2 * (π ^ (-k0)) ^ 2 := by ring
            _ = (-(t0 * t1 ^ 2) + t0 ^ 4 + (-1 - mvC μ) * t0 ^ 3) * π ^ (-2 * k0) := by
                rw [hsμ_k, hπ2, hπ2']; ring
        rw [hdiff, v.val_mul, hvπ_zpow]
        have hterm1 : ((2 * k0 : ℤ) : WithTop ℤ) < v.val (-(t0 * t1 ^ 2)) := by
          rw [v.val_neg, v.val_mul, hvt0, hvt1sq, ← WithTop.coe_add, WithTop.coe_lt_coe]; omega
        have hterm2 : ((2 * k0 : ℤ) : WithTop ℤ) < v.val (t0 ^ 4) := by
          rw [show t0 ^ 4 = t0 * (t0 * (t0 * t0)) by ring, v.val_mul, v.val_mul, v.val_mul, hvt0,
            ← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe]; omega
        have hterm3 : ((2 * k0 : ℤ) : WithTop ℤ) < v.val ((-1 - mvC μ) * t0 ^ 3) := by
          have hc_ge : (0 : WithTop ℤ) ≤ v.val (-1 - mvC μ) := by
            calc (0 : WithTop ℤ) = min (v.val (-1 : KField n)) (v.val (-mvC μ)) := by
                  rw [v.val_neg, hv1, v.val_neg, hvμ, min_self]; rfl
              _ ≤ v.val ((-1 : KField n) + (-mvC μ)) := v.val_add_ge _ _
              _ = v.val (-1 - mvC μ) := by ring_nf
          have hvt03 : v.val (t0 ^ 3) = ((3 * k0 : ℤ) : WithTop ℤ) := by
            rw [show t0 ^ 3 = t0 * (t0 * t0) by ring, v.val_mul, v.val_mul, hvt0,
              ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_eq_coe]; omega
          rw [v.val_mul, hvt03]
          cases hvc : v.val (-1 - mvC μ) with
          | top => rw [WithTop.top_add]; exact WithTop.coe_lt_top _
          | coe z =>
            rw [hvc, ← WithTop.coe_zero, WithTop.coe_le_coe] at hc_ge
            rw [← WithTop.coe_add, WithTop.coe_lt_coe]; omega
        have hsum_gt : ((2 * k0 : ℤ) : WithTop ℤ) <
            v.val (-(t0 * t1 ^ 2) + t0 ^ 4 + (-1 - mvC μ) * t0 ^ 3) :=
          lt_of_lt_of_le (lt_min (lt_min hterm1 hterm2) hterm3)
            (le_trans (min_le_min_right _ (v.val_add_ge _ _)) (v.val_add_ge _ _))
        cases hvs' : v.val (-(t0 * t1 ^ 2) + t0 ^ 4 + (-1 - mvC μ) * t0 ^ 3) with
        | top => rw [WithTop.top_add]; exact WithTop.coe_lt_top 0
        | coe z =>
          rw [hvs', WithTop.coe_lt_coe] at hsum_gt
          rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_lt_coe]; omega
  -- Now k0 = 0!
  have hvt0_0 : v.val t0 = (0 : ℤ) := by rw [hvt0, hk0_eq]
  have ht0_ge : (0 : WithTop ℤ) ≤ v.val t0 := by rw [hvt0_0]; exact le_refl _
  -- Since k0 = 0 is even, hcases forces kb odd and ¬ v.IsResSq t0
  have ⟨hkb_odd, hnt0_sq⟩ : Odd kb ∧ ¬ v.IsResSq t0 := by
    rcases hcases with ⟨_, hkb_odd, hna0⟩ | ⟨hk0_odd, _, _⟩ | ⟨hk0_odd, _, _⟩
    · exact ⟨hkb_odd, by simpa [hk0_eq, neg_zero, zpow_zero, mul_one] using hna0⟩
    · obtain ⟨q, hq⟩ := hk0_odd; omega
    · obtain ⟨q, hq⟩ := hk0_odd; omega
  -- toRes t0 ∉ ℂ (since every c ∈ ℂ is a square in ℂ!)
  have hnonconst : ∀ c : ℂ, ∀ hc : (0 : WithTop ℤ) ≤ v.val (mvC c),
      v.toRes ⟨t0, ht0_ge⟩ ≠ v.toRes ⟨mvC c, hc⟩ := by
    intro c hc heq
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 2)
    have hs_ge : (0 : WithTop ℤ) ≤ v.val (mvC s) := by
      by_cases hs0 : s = 0
      · subst hs0; simp [mvC, v.val_zero]
      · rw [hvC s hs0]; exact le_refl _
    apply hnt0_sq
    refine ⟨ht0_ge, v.toRes ⟨mvC s, hs_ge⟩, ?_⟩
    rw [heq, sq, ← map_mul]
    congr 1
    exact Subtype.ext (by change mvC s * mvC s = mvC c; unfold mvC; rw [← map_mul, ← sq, hs])
  -- Hence v(r) = 0 (since t0, t0 - 1, t0 - mvC μ all have nonzero residues!)
  have hvr_0 : v.val r = (0 : ℤ) := by
    have hv_sub : ∀ c : ℂ, (0 : WithTop ℤ) ≤ v.val (mvC c) → v.val (t0 - mvC c) = (0 : ℤ) := by
      intro c hc
      have hge : (0 : WithTop ℤ) ≤ v.val (t0 - mvC c) := by
        rw [sub_eq_add_neg]
        exact le_trans (le_min ht0_ge (by rwa [v.val_neg])) (v.val_add_ge _ _)
      by_contra hne
      have hgt : (0 : WithTop ℤ) < v.val (t0 - mvC c) := lt_of_le_of_ne hge (Ne.symm hne)
      apply hnonconst c hc
      rw [← sub_eq_zero, ← map_sub]
      change Ideal.Quotient.mk v.maxIdeal ⟨t0 - mvC c, hge⟩ = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact hgt
    have hv_m1 : v.val (t0 - 1) = (0 : ℤ) := by
      have h1 : (1 : KField n) = mvC 1 := by simp [mvC]
      rw [h1]; exact hv_sub 1 (by rw [hvC 1 one_ne_zero]; exact le_refl _)
    have hv_mμ : v.val (t0 - mvC μ) = (0 : ℤ) := hv_sub μ (by rw [hvμ]; exact le_refl _)
    simp only [r, v.val_mul, hvt0_0, hv_m1, hv_mμ]; rfl
  -- Now k1 ≥ 0 (if k1 < 0 then v(p) = 2*k1 is even, contradicting hkb_odd!)
  have hk1_ge : 0 ≤ k1 := by
    by_contra hlt; push Not at hlt
    have hvp_eq : v.val p = ((2 * k1 : ℤ) : WithTop ℤ) := by
      rw [hp_eq, v.val_sub_eq_left (by rw [hvt1sq, hvr_0]; exact WithTop.coe_lt_coe.mpr (by omega)), hvt1sq]
    rw [hvp, WithTop.coe_eq_coe] at hvp_eq
    obtain ⟨q, hq⟩ := hkb_odd; omega
  have ht1_ge : (0 : WithTop ℤ) ≤ v.val t1 := by
    rw [hvt1, ← WithTop.coe_zero, WithTop.coe_le_coe]; exact hk1_ge
  -- Now v(p) ≥ 0 and kb is odd => kb > 0 => p ∈ v.maxIdeal!
  have hvp_pos : (0 : WithTop ℤ) < v.val p := by
    have hge : (0 : WithTop ℤ) ≤ v.val p := by
      rw [hp_eq, sub_eq_add_neg]
      exact le_trans (le_min (by rw [hvt1sq, ← WithTop.coe_zero, WithTop.coe_le_coe]; omega)
        (by rw [v.val_neg, hvr_0]; exact le_refl _)) (v.val_add_ge _ _)
    rw [hvp, ← WithTop.coe_zero, WithTop.coe_le_coe] at hge
    obtain ⟨q, hq⟩ := hkb_odd
    rw [hvp, ← WithTop.coe_zero, WithTop.coe_lt_coe]; omega
  refine ⟨ht0_ge, ht1_ge, ?_, hnonconst⟩
  -- Project p = t1^2 - t0*(t0 - 1)*(t0 - mvC μ) ∈ v.maxIdeal to v.ResField
  have hzero : v.toRes ⟨p, hvp_pos.le⟩ = 0 := by
    change Ideal.Quotient.mk v.maxIdeal ⟨p, hvp_pos.le⟩ = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact hvp_pos
  have hrel : v.toRes ⟨p, hvp_pos.le⟩ =
      v.toRes ⟨t1, ht1_ge⟩ ^ 2 -
      v.toRes ⟨t0, ht0_ge⟩ * (v.toRes ⟨t0, ht0_ge⟩ - 1) *
        (v.toRes ⟨t0, ht0_ge⟩ - v.toRes ⟨mvC μ, by change (0 : WithTop ℤ) ≤ v.val (mvC μ); rw [hvμ]; exact le_refl _⟩) := by
    simp only [sq, ← map_one v.toRes, ← map_sub, ← map_mul]
    congr 1; exact Subtype.ext (by change p = t1 * t1 - t0 * (t0 - 1) * (t0 - mvC μ); rw [← sq]; rfl)
  rw [hrel, sub_eq_zero] at hzero
  exact hzero

/-- Descent along `IterRatFunc E k`: any nonconstant point on `E_μ` in `IterRatFunc E k`
descends to a nonconstant point on `E_μ` in `E`. -/
lemma descend_ell_point_iter {E : Type*} [Field E] [CharZero E]
    (ι : ℂ →+* E) {μ : ℂ} (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1) :
    ∀ (k : ℕ) (x y : IterRatFunc E k),
      y ^ 2 = x * (x - 1) * (x - iterC k (ι μ)) →
      (∀ c : ℂ, x ≠ iterC k (ι c)) →
      ∃ (x0 y0 : E),
        y0 ^ 2 = x0 * (x0 - 1) * (x0 - ι μ) ∧
        ∀ c : ℂ, x0 ≠ ι c
  | 0, x, y, heq, hnc => ⟨x, y, heq, hnc⟩
  | k + 1, x, y, heq, hnc => by
    let x' : RatFunc (IterRatFunc E k) := x
    let y' : RatFunc (IterRatFunc E k) := y
    let μk : IterRatFunc E k := iterC k (ι μ)
    have hμk0 : μk ≠ 0 := fun h => hμ0 (ι.injective ((iterC k).injective (by simpa [μk] using h)))
    have hμk1 : μk ≠ 1 := fun h => hμ1 (ι.injective ((iterC k).injective (by simpa [μk] using h)))
    have heq' : y' ^ 2 = x' * (x' - 1) * (x' - RatFunc.C μk) := heq
    have hmem : x' ∈ Set.range (RatFunc.C : IterRatFunc E k →+* RatFunc (IterRatFunc E k)) :=
      no_nonconst_ell_in_ratFunc_charZero μk hμk0 hμk1 x' y' heq'
    obtain ⟨x1, hx1⟩ := hmem
    have hy_sq : y' ^ 2 = RatFunc.C (x1 * (x1 - 1) * (x1 - μk)) := by
      rw [heq', ← hx1]; simp
    obtain ⟨y1, hy1⟩ := DVal.ratFunc_eq_C_of_sq_eq_C (F := IterRatFunc E k) hy_sq
    have heq1 : y1 ^ 2 = x1 * (x1 - 1) * (x1 - μk) := by
      apply RatFunc.C.injective
      rw [map_pow, ← hy1, hy_sq]
    have hnc1 : ∀ c : ℂ, x1 ≠ iterC k (ι c) := fun c hc =>
      hnc c (by change x' = _; rw [← hx1, hc]; rfl)
    exact descend_ell_point_iter ι hμ0 hμ1 k x1 y1 heq1 hnc1

/-- Main Section 3 theorem: if `bundleLam n hn lam` and `bundleLam n hn μ` are `SquareEquivalent`
(for `lam, μ ∈ ℂ \ {0, 1}`), then there exists a nonconstant point `(x, y)` of `E_μ` in `EllFunc lam`. -/
theorem squareEquivalent_implies_ell_point {n : ℕ} (hn : 2 ≤ n)
    {lam μ : ℂ} (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1) (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1)
    (hsq : OMA.S_mo_306413.SquareEquivalent (bundleLam n hn lam) (bundleLam n hn μ)) :
    ∃ (x y : EllFunc lam),
      y ^ 2 = x * (x - 1) * (x - algebraMap ℂ (EllFunc lam) μ) ∧
      ∀ c : ℂ, x ≠ algebraMap ℂ (EllFunc lam) c := by
  obtain ⟨α, β, hcomm⟩ := hsq
  let w := wLam n hn lam
  let v := w.comap α.symm.toRingEquiv
  have hvC : ∀ c : ℂ, c ≠ 0 → v.val (mvC c) = (0 : ℤ) := by
    intro c hc
    change w.val (α.symm (mvC c)) = (0 : ℤ)
    rw [show α.symm (mvC c) = mvC c from α.symm.commutes c]
    exact wLam_mvC n hn lam hc
  -- 1. w is ramified at (t_0, p_λ), so ¬ w.GoodExt (fLam lam)
  have hnot_good_w : ¬ w.GoodExt (fLam n hn lam).toRingHom := by
    have hconic := hasGenericConic_fLam n hn lam
    -- Use explicit diagonal equation for fLam lam directly
    have heq_lam : (g1Lam n hn lam + mvVar ⟨2, by omega⟩) ^ 2 =
        (fLam n hn lam).toRingHom (mvVar ⟨0, by omega⟩) * (mvVar ⟨1, by omega⟩) ^ 2 +
        (fLam n hn lam).toRingHom (pLam n hn lam) := by
      have hu2 : (mvVar ⟨2, by omega⟩ : KField (n + 1)) ≠ 0 := mvVar_ne_zero _
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, pLam, map_sub, map_pow, map_mul,
        map_one, fLam_var0, fLam_var1, fLam_mvC]
      simp only [g1Lam]
      field_simp [hu2]
      ring
    exact w.not_goodExt_of_ramified (fLam n hn lam).toRingHom heq_lam
      (wLam_ramified n hn hlam0 hlam1)
  -- 2. By square equivalence, ¬ v.GoodExt (fLam μ)
  have hcomm_rh : β.toRingEquiv.toRingHom.comp (fLam n hn lam).toRingHom =
      (fLam n hn μ).toRingHom.comp α.toRingEquiv.toRingHom := by
    ext z; exact AlgHom.congr_fun hcomm z
  have hnot_good_v : ¬ v.GoodExt (fLam n hn μ).toRingHom := by
    intro hgood
    exact hnot_good_w ((DVal.goodExt_iff_of_square (fLam n hn lam).toRingHom
      (fLam n hn μ).toRingHom α.toRingEquiv β.toRingEquiv hcomm_rh w).mpr hgood)
  -- 3. By goodExt_of_not_ramified, v.Ramified t_0 p_μ
  have hram_v : v.Ramified (mvVar ⟨0, by omega⟩) (pLam n hn μ) := by
    by_contra hnotram
    apply hnot_good_v
    have hv2 : v.val (2 : KField n) = (0 : ℤ) := by
      have h2eq : (2 : KField n) = mvC 2 := (map_ofNat (algebraMap ℂ (KField n)) 2).symm
      rw [h2eq]; exact hvC 2 (by norm_num)
    obtain ⟨heq_μ, htr_μ, hadj_μ⟩ := fLam_conic_spec n hn μ
    exact v.goodExt_of_not_ramified hv2 (fLam n hn μ).toRingHom
      (mvVar_ne_zero _) (pLam_ne_zero n hn μ) heq_μ htr_μ hadj_μ hnotram
  -- 4. Apply 4-case valuation analysis to v.Ramified t_0 p_μ
  obtain ⟨ht0, ht1, hres_eq, hres_nc⟩ := ramified_pLam_implies_residue_point hn hμ0 hμ1 v hvC hram_v
  -- 5. Push (toRes t_0, toRes t_1) through v.ResField →+* w.ResField →+* IterRatFunc (EllFunc lam) (n - 2)
  let φ : v.ResField →+* IterRatFunc (EllFunc lam) (n - 2) :=
    (wLamResHom n hn lam).comp (v.resMap α.symm.toRingEquiv.toRingHom w (fun _ => rfl))
  have hφC : ∀ (c : ℂ) (hc : (0 : WithTop ℤ) ≤ v.val (mvC c)),
      φ (v.toRes ⟨mvC c, hc⟩) = iterC (n - 2) (algebraMap ℂ (EllFunc lam) c) := by
    intro c hc
    have hαc : α.symm (mvC c) = mvC c := α.symm.commutes c
    have hwc : (0 : WithTop ℤ) ≤ w.val (mvC c) := by
      change (0 : WithTop ℤ) ≤ w.val (α.symm (mvC c)) at hc
      rwa [hαc] at hc
    change wLamResHom n hn lam (w.toRes ⟨α.symm (mvC c), hc⟩) = _
    have hsub : (⟨α.symm (mvC c), hc⟩ : w.intRing) = ⟨mvC c, hwc⟩ := Subtype.ext hαc
    rw [hsub]
    exact wLamResHom_mvC n hn lam c hwc
  let x' := φ (v.toRes ⟨mvVar ⟨0, by omega⟩, ht0⟩)
  let y' := φ (v.toRes ⟨mvVar ⟨1, by omega⟩, ht1⟩)
  have heq' : y' ^ 2 = x' * (x' - 1) * (x' - iterC (n - 2) (algebraMap ℂ (EllFunc lam) μ)) := by
    have h := congrArg φ hres_eq
    simp only [map_pow, map_mul, map_sub, map_one] at h
    rw [hφC μ (by change (0 : WithTop ℤ) ≤ v.val (mvC μ); rw [hvC μ hμ0]; exact le_refl _)] at h
    exact h
  have hnc' : ∀ c : ℂ, x' ≠ iterC (n - 2) (algebraMap ℂ (EllFunc lam) c) := by
    intro c hc
    have hvc : (0 : WithTop ℤ) ≤ v.val (mvC c) := by
      by_cases hc0 : c = 0
      · subst hc0; simp [mvC, v.val_zero]
      · rw [hvC c hc0]; exact le_refl _
    rw [← hφC c hvc] at hc
    exact hres_nc c hvc (φ.injective hc)
  -- 6. Descend through IterRatFunc (EllFunc lam) (n - 2) to EllFunc lam
  exact descend_ell_point_iter (algebraMap ℂ (EllFunc lam)) hμ0 hμ1 (n - 2) x' y' heq' hnc'

end MO306413


noncomputable section

namespace MO306413

open Polynomial

/-- **Matrix trace commutes with any derivation preserving the base field**.
If `L / K` is a finite field extension and `δ : L → L` is an additive map satisfying the Leibniz
rule and preserving `K` (`δ(algebraMap K L c) = algebraMap K L (δ_K c)`), then
`δ_K (Algebra.trace K L h) = Algebra.trace K L (δ h)`. -/
lemma trace_comm_deriv {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (δ : L → L) (δK : K → K)
    (hadd : ∀ x y, δ (x + y) = δ x + δ y)
    (hmul : ∀ x y, δ (x * y) = δ x * y + x * δ y)
    (hK : ∀ c : K, δ (algebraMap K L c) = algebraMap K L (δK c))
    (hK_add : ∀ a b : K, δK (a + b) = δK a + δK b)
    (h : L) :
    δK (Algebra.trace K L h) = Algebra.trace K L (δ h) := by
  let b := Module.finBasis K L
  let n := Module.finrank K L
  -- Matrix M of multiplication by h: h * b i = ∑ j, M j i • b j
  let M : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix b b (Algebra.lmul K L h)
  -- Matrix N of multiplication by δ h: δ h * b i = ∑ j, N j i • b j
  let N : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix b b (Algebra.lmul K L (δ h))
  -- Matrix C of δ on basis: δ (b i) = ∑ j, C j i • b j
  let C : Matrix (Fin n) (Fin n) K := fun j i => b.repr (δ (b i)) j
  have htr_h : Algebra.trace K L h = ∑ i : Fin n, M i i := by
    rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace K b, Matrix.trace]
    rfl
  have htr_dh : Algebra.trace K L (δ h) = ∑ i : Fin n, N i i := by
    rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace K b, Matrix.trace]
    rfl
  have hδ_sum : ∀ (s : Finset (Fin n)) (f : Fin n → L),
      δ (∑ i ∈ s, f i) = ∑ i ∈ s, δ (f i) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 := hadd 0 0; rw [add_zero] at h0
      exact left_eq_add.mp h0
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, hadd, ih]
  have hδK_sum : ∀ (s : Finset (Fin n)) (f : Fin n → K),
      δK (∑ i ∈ s, f i) = ∑ i ∈ s, δK (f i) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 := hK_add 0 0; rw [add_zero] at h0
      exact left_eq_add.mp h0
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, hK_add, ih]
  have hδ_smul : ∀ (c : K) (x : L), δ (c • x) = δK c • x + c • δ x := fun c x => by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, hmul, hK]
  have hbi_eq : ∀ i : Fin n, h * b i = ∑ j : Fin n, M j i • b j := fun i => by
    rw [← b.sum_repr (h * b i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    exact (LinearMap.toMatrix_apply b b (Algebra.lmul K L h) j i).symm
  have hdbi_eq : ∀ i : Fin n, δ h * b i = ∑ j : Fin n, N j i • b j := fun i => by
    rw [← b.sum_repr (δ h * b i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    exact (LinearMap.toMatrix_apply b b (Algebra.lmul K L (δ h)) j i).symm
  have hC_eq : ∀ i : Fin n, δ (b i) = ∑ j : Fin n, C j i • b j := fun i => by
    exact (b.sum_repr (δ (b i))).symm
  -- Compare b.repr (δ (h * b i)) k on both sides!
  have hentry : ∀ i k : Fin n, N k i + ∑ j : Fin n, M k j * C j i = δK (M k i) + ∑ j : Fin n, C k j * M j i := by
    intro i k
    have hLHS : δ (h * b i) = ∑ r : Fin n, (N r i + ∑ j : Fin n, M r j * C j i) • b r := by
      rw [hmul, hdbi_eq i, hC_eq i, Finset.mul_sum]
      have hterm : ∑ j : Fin n, h * (C j i • b j) = ∑ r : Fin n, (∑ j : Fin n, M r j * C j i) • b r := by
        calc ∑ j : Fin n, h * (C j i • b j)
            = ∑ j : Fin n, C j i • (h * b j) := by
              refine Finset.sum_congr rfl fun j _ => ?_; rw [Algebra.mul_smul_comm]
          _ = ∑ j : Fin n, C j i • ∑ r : Fin n, M r j • b r := by
              refine Finset.sum_congr rfl fun j _ => ?_; rw [hbi_eq j]
          _ = ∑ j : Fin n, ∑ r : Fin n, (M r j * C j i) • b r := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
              rw [smul_smul, mul_comm]
          _ = ∑ r : Fin n, ∑ j : Fin n, (M r j * C j i) • b r := Finset.sum_comm
          _ = ∑ r : Fin n, (∑ j : Fin n, M r j * C j i) • b r := by
              refine Finset.sum_congr rfl fun r _ => ?_; rw [Finset.sum_smul]
      rw [hterm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_; rw [add_smul]
    have hRHS : δ (h * b i) = ∑ r : Fin n, (δK (M r i) + ∑ j : Fin n, C r j * M j i) • b r := by
      rw [hbi_eq i, hδ_sum Finset.univ (fun j => M j i • b j)]
      calc ∑ j : Fin n, δ (M j i • b j)
          = ∑ j : Fin n, (δK (M j i) • b j + M j i • δ (b j)) := by
            refine Finset.sum_congr rfl fun j _ => hδ_smul _ _
        _ = (∑ j : Fin n, δK (M j i) • b j) + ∑ j : Fin n, M j i • ∑ r : Fin n, C r j • b r := by
            rw [Finset.sum_add_distrib]; congr 1
            refine Finset.sum_congr rfl fun j _ => ?_; rw [hC_eq j]
        _ = (∑ r : Fin n, δK (M r i) • b r) + ∑ r : Fin n, (∑ j : Fin n, C r j * M j i) • b r := by
            congr 1
            calc ∑ j : Fin n, M j i • ∑ r : Fin n, C r j • b r
                = ∑ j : Fin n, ∑ r : Fin n, (C r j * M j i) • b r := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
                  rw [smul_smul, mul_comm]
              _ = ∑ r : Fin n, ∑ j : Fin n, (C r j * M j i) • b r := Finset.sum_comm
              _ = ∑ r : Fin n, (∑ j : Fin n, C r j * M j i) • b r := by
                  refine Finset.sum_congr rfl fun r _ => ?_; rw [Finset.sum_smul]
        _ = ∑ r : Fin n, (δK (M r i) + ∑ j : Fin n, C r j * M j i) • b r := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ => ?_; rw [add_smul]
    have hcoeff := congrArg (fun x => b.repr x k) (hLHS.symm.trans hRHS)
    simpa [map_sum, map_smul, b.repr_self, Finsupp.single_apply, Finset.sum_add_distrib] using hcoeff
  -- Sum over i = k: ∑ i (N i i) + ∑ i ∑ j M i j * C j i = ∑ i δK (M i i) + ∑ i ∑ j C i j * M j i
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ => hentry i i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hcomm : ∑ i : Fin n, ∑ j : Fin n, M i j * C j i = ∑ i : Fin n, ∑ j : Fin n, C i j * M j i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [htr_h, htr_dh, hδK_sum Finset.univ (fun i => M i i)]
  linear_combination -hsum + hcomm

/-- **Pole & degree contradiction for the Kodaira-Spencer ODE**:
Over `ℂ`, there is no rational function `Q ∈ ℂ(X)` satisfying
`Q' * f_μ + (1/2) * Q * f_μ' = A + B * X` with `B ≠ 0` and `f_μ = X(X-1)(X-μ)` (`μ ≠ 0, 1`). -/
lemma no_ks_ode_solution {F : Type*} [Field F] [IsAlgClosed F] [CharZero F]
    (μ A B : F) (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1) (hB : B ≠ 0)
    (P Q : F[X]) (hQne : Q ≠ 0) (hcop : IsCoprime P Q) :
    let f : F[X] := X * (X - 1) * (X - C μ)
    (Polynomial.derivative P * Q - P * Polynomial.derivative Q) * (2 * f) +
      P * Q * Polynomial.derivative f ≠ (C (2 * A) + C (2 * B) * X) * Q ^ 2 := by
  intro f heq
  -- Step 1: Prove Q has degree 0 (no roots in ℂ, since ℂ is alg closed!)
  have hQdeg0 : Q.natDegree = 0 := by
    by_contra hpos
    have hdeg_ne : Q.degree ≠ 0 := fun h =>
      hpos (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h))
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root Q hdeg_ne
    -- Let k ≥ 1 be the multiplicity of (X - C α) in Q
    have hlin_irred : Irreducible (X - C α) := Polynomial.irreducible_X_sub_C α
    have hlin_ne : (X - C α) ≠ 0 := Polynomial.X_sub_C_ne_zero α
    let k := Q.rootMultiplicity α
    have hk_pos : 0 < k := (Polynomial.rootMultiplicity_pos hQne).mpr hα
    have hlin_dvd_Q : (X - C α) ^ k ∣ Q := Polynomial.pow_rootMultiplicity_dvd Q α
    obtain ⟨R, hQ_eq⟩ := hlin_dvd_Q
    have hR_eval : R.eval α ≠ 0 := by
      intro hR0
      have hlin_dvd_R : (X - C α) ∣ R := Polynomial.dvd_iff_isRoot.mpr hR0
      have hk1 : (X - C α) ^ (k + 1) ∣ Q := by
        rw [hQ_eq, pow_succ]; exact mul_dvd_mul_left _ hlin_dvd_R
      have hle := (Polynomial.le_rootMultiplicity_iff hQne).mpr hk1
      omega
    have hP_eval : P.eval α ≠ 0 := by
      intro hP0
      have h1 : (X - C α) ∣ 1 := by
        obtain ⟨s, t, hst⟩ := hcop
        rw [← hst]
        exact dvd_add (dvd_mul_of_dvd_right (Polynomial.dvd_iff_isRoot.mpr hP0) s)
          (dvd_mul_of_dvd_right (Polynomial.dvd_iff_isRoot.mpr hα) t)
      exact hlin_irred.not_isUnit (isUnit_of_dvd_one h1)
    -- Compute derivative Q = k (X-α)^(k-1) R + (X-α)^k R'
    have hQ'_eq : Polynomial.derivative Q =
        C (k : F) * (X - C α) ^ (k - 1) * R + (X - C α) ^ k * Polynomial.derivative R := by
      rw [hQ_eq, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X_sub_C, mul_one]
    -- Case split on whether f.eval α = 0
    by_cases hfα : f.eval α = 0
    · -- f has simple roots (0, 1, μ distinct), so f'(α) ≠ 0, and f = (X - C α) * g with g(α) = f'(α) ≠ 0
      obtain ⟨g, hf_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hfα
      have hg_eval : g.eval α = (Polynomial.derivative f).eval α := by
        have h1 : Polynomial.derivative f = g + (X - C α) * Polynomial.derivative g := by
          rw [hf_eq, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul]
        rw [h1]; simp
      have hf'_ne : (Polynomial.derivative f).eval α ≠ 0 := by
        have hf_eval' : α * (α - 1) * (α - μ) = 0 := by simpa [f] using hfα
        have hf'_val : (Polynomial.derivative f).eval α =
            (α - 1) * (α - μ) + α * (α - μ) + α * (α - 1) := by
          have h1 : Polynomial.derivative f = (X - 1) * (X - C μ) + X * (X - C μ) + X * (X - 1) := by
            simp only [f, Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_sub,
              Polynomial.derivative_one, Polynomial.derivative_C]
            ring
          rw [h1]; simp
        rw [hf'_val]
        rcases mul_eq_zero.mp hf_eval' with h1 | h3
        · rcases mul_eq_zero.mp h1 with rfl | h2
          · simp [hμ0]
          · have hα1 : α = 1 := sub_eq_zero.mp h2
            subst hα1; simp [sub_ne_zero.mpr hμ1.symm]
        · have hαμ : α = μ := sub_eq_zero.mp h3
          subst hαμ; simpa using mul_ne_zero hμ0 (sub_ne_zero.mpr hμ1)
      -- Divide heq by (X - C α)^k and evaluate at α!
      -- LHS = (X - C α)^k * (P' * R * 2 * (X - α) * g - P * (C k * R + (X - α) * R') * 2 * g + P * R * f')
      -- Wait: LHS has factor (X - C α)^k, RHS has factor (X - C α)^(2k) = (X - C α)^k * (X - C α)^k!
      have hpow_eq : (X - C α) ^ (k - 1) * (X - C α) = (X - C α) ^ k := by
        rw [← pow_succ, Nat.sub_add_cancel hk_pos]
      have hLHS_fac : (Polynomial.derivative P * Q - P * Polynomial.derivative Q) * (2 * f) +
          P * Q * Polynomial.derivative f =
          (X - C α) ^ k * (Polynomial.derivative P * R * (2 * f) -
            P * (C (k : F) * R * (2 * g) + (X - C α) * Polynomial.derivative R * (2 * g)) +
            P * R * Polynomial.derivative f) := by
        have hstep : ∀ (dP dR df p r g' u ak ak1 : F[X]), ak1 * u = ak →
            (dP * (ak * r) - p * (C (k : F) * ak1 * r + ak * dR)) * (2 * (u * g')) +
              p * (ak * r) * df =
            ak * (dP * r * (2 * (u * g')) -
              p * (C (k : F) * r * (2 * g') + u * dR * (2 * g')) + p * r * df) := by
          intro dP dR df p r g' u ak ak1 hak
          linear_combination -p * C (k : F) * r * (2 * g') * hak
        rw [hQ'_eq, hQ_eq, hf_eq]
        exact hstep _ _ _ _ _ _ _ _ _ hpow_eq
      have hRHS_fac : (C (2 * A) + C (2 * B) * X) * Q ^ 2 =
          (X - C α) ^ k * ((C (2 * A) + C (2 * B) * X) * ((X - C α) ^ k * R ^ 2)) := by
        rw [hQ_eq]; ring
      rw [hLHS_fac, hRHS_fac] at heq
      have hcancel := mul_left_cancel₀ (pow_ne_zero k hlin_ne) heq
      have heval := congrArg (Polynomial.eval α) hcancel
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_ofNat, hfα, mul_zero, sub_self,
        zero_mul, zero_pow (Nat.ne_of_gt hk_pos), zero_sub, hg_eval] at heval
      -- heval : -(P.eval α * (k * R.eval α * (2 * f'.eval α))) + P.eval α * R.eval α * f'.eval α = 0
      -- i.e. (1 - 2 * k) * P.eval α * R.eval α * f'.eval α = 0!
      have hfactor : ((1 : F) - 2 * (k : F)) * (P.eval α * R.eval α * (Polynomial.derivative f).eval α) = 0 := by
        linear_combination heval
      have h1m2k : (1 : F) - 2 * (k : F) ≠ 0 := by
        intro h
        have h2k : (2 : F) * (k : F) = 1 := by linear_combination -h
        have h2k_nat : ((2 * k : ℕ) : F) = ((1 : ℕ) : F) := by push_cast; exact h2k
        have : 2 * k = 1 := Nat.cast_injective h2k_nat
        omega
      rcases mul_eq_zero.mp hfactor with h0 | h0
      · exact h1m2k h0
      · exact mul_ne_zero (mul_ne_zero hP_eval hR_eval) hf'_ne h0
    · -- f.eval α ≠ 0: divide heq by (X - C α)^(k - 1) and evaluate at α!
      have hpow_eq : (X - C α) ^ k = (X - C α) ^ (k - 1) * (X - C α) := by
        rw [← pow_succ, Nat.sub_add_cancel hk_pos]
      have hLHS_fac : (Polynomial.derivative P * Q - P * Polynomial.derivative Q) * (2 * f) +
          P * Q * Polynomial.derivative f =
          (X - C α) ^ (k - 1) * ((Polynomial.derivative P * ((X - C α) * R) -
            P * (C (k : F) * R + (X - C α) * Polynomial.derivative R)) * (2 * f) +
            P * ((X - C α) * R) * Polynomial.derivative f) := by
        have hstep : ∀ (dP dR f' df p r u ak1 : F[X]),
            (dP * (ak1 * u * r) - p * (C (k : F) * ak1 * r + ak1 * u * dR)) * (2 * f') +
              p * (ak1 * u * r) * df =
            ak1 * ((dP * (u * r) - p * (C (k : F) * r + u * dR)) * (2 * f') +
              p * (u * r) * df) := by
          intros; ring
        rw [hQ'_eq, hQ_eq, hpow_eq]
        exact hstep _ _ _ _ _ _ _ _
      have hRHS_fac : (C (2 * A) + C (2 * B) * X) * Q ^ 2 =
          (X - C α) ^ (k - 1) * ((C (2 * A) + C (2 * B) * X) * ((X - C α) ^ (k + 1) * R ^ 2)) := by
        rw [hQ_eq]
        have h2k : (X - C α) ^ k * (X - C α) ^ k = (X - C α) ^ (k - 1) * (X - C α) ^ (k + 1) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        calc (C (2 * A) + C (2 * B) * X) * ((X - C α) ^ k * R) ^ 2
            = (C (2 * A) + C (2 * B) * X) * (((X - C α) ^ k * (X - C α) ^ k) * R ^ 2) := by ring
          _ = (C (2 * A) + C (2 * B) * X) * (((X - C α) ^ (k - 1) * (X - C α) ^ (k + 1)) * R ^ 2) := by rw [h2k]
          _ = (X - C α) ^ (k - 1) * ((C (2 * A) + C (2 * B) * X) * ((X - C α) ^ (k + 1) * R ^ 2)) := by ring
      rw [hLHS_fac, hRHS_fac] at heq
      have hcancel := mul_left_cancel₀ (pow_ne_zero (k - 1) hlin_ne) heq
      have heval := congrArg (Polynomial.eval α) hcancel
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_ofNat, sub_self,
        zero_mul, zero_pow (Nat.succ_ne_zero k), zero_sub, mul_zero, add_zero] at heval
      -- heval : -(P.eval α * (k * R.eval α)) * (2 * f.eval α) = 0
      have hfactor : (-2 * (k : F)) * (P.eval α * R.eval α * f.eval α) = 0 := by
        linear_combination heval
      have hk_ne : (-2 * (k : F)) ≠ 0 := by
        intro h
        rcases mul_eq_zero.mp h with h2 | hk0
        · norm_num at h2
        · exact Nat.ne_of_gt hk_pos (Nat.cast_eq_zero.mp hk0)
      rcases mul_eq_zero.mp hfactor with h0 | h0
      · exact hk_ne h0
      · exact mul_ne_zero (mul_ne_zero hP_eval hR_eval) hfα h0
  -- Step 2: Q is a nonzero constant C q0; cancel Q and compare degrees!
  rw [Polynomial.natDegree_eq_zero] at hQdeg0
  obtain ⟨q0, hQ_eq⟩ := hQdeg0
  have hq0_ne : q0 ≠ 0 := by intro h0; apply hQne; rw [← hQ_eq, h0, map_zero]
  rw [← hQ_eq, Polynomial.derivative_C, mul_zero, sub_zero] at heq
  have hcancel : Polynomial.derivative P * (2 * f) + P * Polynomial.derivative f =
      (C (2 * A) + C (2 * B) * X) * C q0 := by
    apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hq0_ne)
    linear_combination heq
  -- Check P ≠ 0
  have hPne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.derivative_zero, zero_mul, zero_mul, add_zero] at hcancel
    have hcoeff1 := congrArg (fun p => p.coeff 1) hcancel
    simp [Polynomial.coeff_C] at hcoeff1
    exact hcoeff1.elim hB hq0_ne
  -- Compare coeff (P.natDegree + 2) on both sides!
  -- f = X^3 - (1+μ)X^2 + μX, f' = 3X^2 - 2(1+μ)X + μ
  -- Leading coeff of P' * (2 * f) + P * f' at degree m + 2 is (2*m + 3) * P.leadingCoeff ≠ 0!
  let m := P.natDegree
  have hf_exp : f = X ^ 3 - C (1 + μ) * X ^ 2 + C μ * X := by
    simp only [f, map_add, map_one]; ring
  have hf'_exp : Polynomial.derivative f = C 3 * X ^ 2 - C (2 * (1 + μ)) * X + C μ := by
    rw [hf_exp, Polynomial.derivative_add, Polynomial.derivative_sub,
      Polynomial.derivative_X_pow, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
      Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one]
    simp only [Nat.cast_ofNat, map_mul, map_ofNat]
    ring
  have hRHS_coeff : ((C (2 * A) + C (2 * B) * X) * C q0).coeff (m + 2) = 0 := by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have h1 : ((C (2 * A) + C (2 * B) * X) * C q0).natDegree ≤ (C (2 * A) + C (2 * B) * X).natDegree :=
      Polynomial.natDegree_mul_C_le _ _
    have h2 : (C (2 * A) + C (2 * B) * X).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · rw [Polynomial.natDegree_C]; omega
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    omega
  -- Compute coeff (m + 2) of LHS = (2 * m + 3) * P.leadingCoeff
  have hP'_gt : ∀ k, m ≤ k → (Polynomial.derivative P).coeff k = 0 := fun k hk => by
    rw [Polynomial.coeff_derivative]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k + 1), zero_mul]
  have hLHS_coeff : (Polynomial.derivative P * (2 * f) + P * Polynomial.derivative f).coeff (m + 2) =
      (2 * (m : F) + 3) * P.leadingCoeff := by
    rw [hf'_exp, hf_exp, Polynomial.coeff_add]
    have hpart1 : (Polynomial.derivative P * (2 * (X ^ 3 - C (1 + μ) * X ^ 2 + C μ * X))).coeff (m + 2) =
        2 * (m : F) * P.leadingCoeff := by
      by_cases hm : m = 0
      · have hP'0 : Polynomial.derivative P = 0 := by
          rw [Polynomial.natDegree_eq_zero] at hm
          obtain ⟨c, hc⟩ := hm; rw [← hc, Polynomial.derivative_C]
        simp [hm, hP'0]
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
        have hexp : Polynomial.derivative P * (2 * (X ^ 3 - C (1 + μ) * X ^ 2 + C μ * X)) =
            C 2 * (Polynomial.derivative P * X ^ 3) - C (2 * (1 + μ)) * (Polynomial.derivative P * X ^ 2) +
            C (2 * μ) * (Polynomial.derivative P * X) := by
          simp only [map_mul, map_ofNat]; ring
        rw [hexp, Polynomial.coeff_add, Polynomial.coeff_sub,
          Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
        have h3 : (Polynomial.derivative P * X ^ 3).coeff (m + 2) = (Polynomial.derivative P).coeff (m - 1) := by
          have : m + 2 = (m - 1) + 3 := by omega
          rw [this, Polynomial.coeff_mul_X_pow]
        have h2 : (Polynomial.derivative P * X ^ 2).coeff (m + 2) = 0 := by
          rw [Polynomial.coeff_mul_X_pow]; exact hP'_gt m le_rfl
        have h1' : (Polynomial.derivative P * X).coeff (m + 2) = 0 := by
          rw [Polynomial.coeff_mul_X]; exact hP'_gt (m + 1) (by omega)
        rw [h3, h2, h1', mul_zero, sub_zero, mul_zero, add_zero, Polynomial.coeff_derivative,
          Nat.sub_add_cancel hm1]
        have hlc : P.coeff m = P.leadingCoeff := rfl
        rw [hlc, show ((m - 1 : ℕ) : F) + 1 = (m : F) by exact_mod_cast Nat.sub_add_cancel hm1]; ring
    have hpart2 : (P * (C 3 * X ^ 2 - C (2 * (1 + μ)) * X + C μ)).coeff (m + 2) =
        3 * P.leadingCoeff := by
      have hexp : P * (C 3 * X ^ 2 - C (2 * (1 + μ)) * X + C μ) =
          C 3 * (P * X ^ 2) - C (2 * (1 + μ)) * (P * X) + C μ * P := by ring
      rw [hexp, Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_mul_X_pow, Polynomial.coeff_mul_X,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < m + 1),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < m + 2)]
      have hlc : P.coeff m = P.leadingCoeff := rfl
      rw [hlc]; ring
    rw [hpart1, hpart2]; ring
  have hzero : (2 * (m : F) + 3) * P.leadingCoeff = 0 := by
    rw [← hLHS_coeff, hcancel, hRHS_coeff]
  have h2m3 : (2 * (m : F) + 3) ≠ 0 := by
    intro h
    have hnat : ((2 * m + 3 : ℕ) : F) = 0 := by push_cast; exact h
    have : 2 * m + 3 = 0 := Nat.cast_eq_zero.mp hnat
    omega
  exact mul_ne_zero h2m3 (Polynomial.leadingCoeff_ne_zero.mpr hPne) hzero

end MO306413


/-!
### Section 5B-1: Existence of a Derivation on `ℂ` Vanishing on a Subfield and Sending a Transcendental Element to `1`
-/

noncomputable section

namespace MO306413

open Polynomial
open scoped Classical

lemma ratFunc_num_eq_mul_denom {F : Type*} [Field F] (z : RatFunc F) :
    algebraMap F[X] (RatFunc F) z.num = z * algebraMap F[X] (RatFunc F) z.denom := by
  have hd : algebraMap F[X] (RatFunc F) z.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr (RatFunc.denom_ne_zero z)
  have h := RatFunc.num_div_denom z
  exact (div_eq_iff hd).mp h

/-- Helper: formal derivative on `RatFunc F` (`(p / q)' = (p' q - p q') / q^2`). -/
def ratFuncDeriv {F : Type*} [Field F] (z : RatFunc F) : RatFunc F :=
  (algebraMap F[X] (RatFunc F) (Polynomial.derivative z.num) *
      algebraMap F[X] (RatFunc F) z.denom -
    algebraMap F[X] (RatFunc F) z.num *
      algebraMap F[X] (RatFunc F) (Polynomial.derivative z.denom)) /
    (algebraMap F[X] (RatFunc F) z.denom) ^ 2

lemma ratFuncDeriv_eq_of_mul {F : Type*} [Field F] (z : RatFunc F) (p q : F[X])
    (hq : q ≠ 0) (hz : z * algebraMap F[X] (RatFunc F) q = algebraMap F[X] (RatFunc F) p) :
    ratFuncDeriv z =
      (algebraMap F[X] (RatFunc F) (Polynomial.derivative p) * algebraMap F[X] (RatFunc F) q -
        algebraMap F[X] (RatFunc F) p * algebraMap F[X] (RatFunc F) (Polynomial.derivative q)) /
      (algebraMap F[X] (RatFunc F) q) ^ 2 := by
  have hqd : algebraMap F[X] (RatFunc F) q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr hq
  have hd : algebraMap F[X] (RatFunc F) z.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr (RatFunc.denom_ne_zero z)
  have hrel : z.num * q = p * z.denom := by
    apply IsFractionRing.injective F[X] (RatFunc F)
    have hnum := ratFunc_num_eq_mul_denom z
    simp only [_root_.map_mul, hnum, ← hz]; ring
  have hdrel := congrArg Polynomial.derivative hrel
  simp only [Polynomial.derivative_mul] at hdrel
  have hdrel' := congrArg (algebraMap F[X] (RatFunc F)) hdrel
  simp only [map_add, map_mul] at hdrel'
  have hrel' := congrArg (algebraMap F[X] (RatFunc F)) hrel
  simp only [map_mul] at hrel'
  unfold ratFuncDeriv
  rw [div_eq_div_iff (pow_ne_zero 2 hd) (pow_ne_zero 2 hqd)]
  linear_combination
    (algebraMap F[X] (RatFunc F) z.denom * algebraMap F[X] (RatFunc F) q) * hdrel' -
    (algebraMap F[X] (RatFunc F) (Polynomial.derivative z.denom) * algebraMap F[X] (RatFunc F) q +
      algebraMap F[X] (RatFunc F) z.denom * algebraMap F[X] (RatFunc F) (Polynomial.derivative q)) * hrel'

lemma ratFuncDeriv_algebraMap {F : Type*} [Field F] (p : F[X]) :
    ratFuncDeriv (algebraMap F[X] (RatFunc F) p) =
      algebraMap F[X] (RatFunc F) (Polynomial.derivative p) := by
  rw [ratFuncDeriv_eq_of_mul _ p 1 one_ne_zero (by simp)]
  simp

lemma ratFuncDeriv_C {F : Type*} [Field F] (c : F) :
    ratFuncDeriv (RatFunc.C c) = 0 := by
  rw [← RatFunc.algebraMap_C, ratFuncDeriv_algebraMap, Polynomial.derivative_C, map_zero]

lemma ratFuncDeriv_X {F : Type*} [Field F] :
    ratFuncDeriv (RatFunc.X : RatFunc F) = 1 := by
  rw [← RatFunc.algebraMap_X, ratFuncDeriv_algebraMap, Polynomial.derivative_X, map_one]

lemma ratFuncDeriv_add {F : Type*} [Field F] (x y : RatFunc F) :
    ratFuncDeriv (x + y) = ratFuncDeriv x + ratFuncDeriv y := by
  have hdx : algebraMap F[X] (RatFunc F) x.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr (RatFunc.denom_ne_zero x)
  have hdy : algebraMap F[X] (RatFunc F) y.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr (RatFunc.denom_ne_zero y)
  have hnx := ratFunc_num_eq_mul_denom x
  have hny := ratFunc_num_eq_mul_denom y
  rw [ratFuncDeriv_eq_of_mul (x + y) (x.num * y.denom + y.num * x.denom) (x.denom * y.denom)
    (mul_ne_zero (RatFunc.denom_ne_zero x) (RatFunc.denom_ne_zero y))
    (by simp only [_root_.map_add, _root_.map_mul, hnx, hny]; ring)]
  unfold ratFuncDeriv
  simp only [Polynomial.derivative_mul, map_add, map_mul]
  field_simp [hdx, hdy]
  ring

lemma ratFuncDeriv_mul {F : Type*} [Field F] (x y : RatFunc F) :
    ratFuncDeriv (x * y) = ratFuncDeriv x * y + x * ratFuncDeriv y := by
  have hdx : algebraMap F[X] (RatFunc F) x.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr (RatFunc.denom_ne_zero x)
  have hdy : algebraMap F[X] (RatFunc F) y.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr (RatFunc.denom_ne_zero y)
  have hnx := ratFunc_num_eq_mul_denom x
  have hny := ratFunc_num_eq_mul_denom y
  rw [ratFuncDeriv_eq_of_mul (x * y) (x.num * y.num) (x.denom * y.denom)
    (mul_ne_zero (RatFunc.denom_ne_zero x) (RatFunc.denom_ne_zero y))
    (by simp only [_root_.map_mul, hnx, hny]; ring)]
  unfold ratFuncDeriv
  simp only [Polynomial.derivative_mul, map_add, map_mul]
  have hx : x = algebraMap F[X] (RatFunc F) x.num / algebraMap F[X] (RatFunc F) x.denom :=
    (RatFunc.num_div_denom x).symm
  have hy : y = algebraMap F[X] (RatFunc F) y.num / algebraMap F[X] (RatFunc F) y.denom :=
    (RatFunc.num_div_denom y).symm
  have hgoal : (algebraMap F[X] (RatFunc F) (derivative x.num) * algebraMap F[X] (RatFunc F) y.num +
        algebraMap F[X] (RatFunc F) x.num * algebraMap F[X] (RatFunc F) (derivative y.num)) *
      (algebraMap F[X] (RatFunc F) x.denom * algebraMap F[X] (RatFunc F) y.denom) -
    algebraMap F[X] (RatFunc F) x.num * algebraMap F[X] (RatFunc F) y.num *
      (algebraMap F[X] (RatFunc F) (derivative x.denom) * algebraMap F[X] (RatFunc F) y.denom +
        algebraMap F[X] (RatFunc F) x.denom * algebraMap F[X] (RatFunc F) (derivative y.denom)) =
      ((algebraMap F[X] (RatFunc F) (derivative x.num) * algebraMap F[X] (RatFunc F) x.denom -
        algebraMap F[X] (RatFunc F) x.num * algebraMap F[X] (RatFunc F) (derivative x.denom)) *
        (algebraMap F[X] (RatFunc F) y.num * algebraMap F[X] (RatFunc F) y.denom) +
       (algebraMap F[X] (RatFunc F) x.num * algebraMap F[X] (RatFunc F) x.denom) *
        (algebraMap F[X] (RatFunc F) (derivative y.num) * algebraMap F[X] (RatFunc F) y.denom -
          algebraMap F[X] (RatFunc F) y.num * algebraMap F[X] (RatFunc F) (derivative y.denom))) := by ring
  calc _ = ((algebraMap F[X] (RatFunc F) (derivative x.num) * algebraMap F[X] (RatFunc F) x.denom -
            algebraMap F[X] (RatFunc F) x.num * algebraMap F[X] (RatFunc F) (derivative x.denom)) /
            (algebraMap F[X] (RatFunc F) x.denom) ^ 2) *
           (algebraMap F[X] (RatFunc F) y.num / algebraMap F[X] (RatFunc F) y.denom) +
           (algebraMap F[X] (RatFunc F) x.num / algebraMap F[X] (RatFunc F) x.denom) *
           ((algebraMap F[X] (RatFunc F) (derivative y.num) * algebraMap F[X] (RatFunc F) y.denom -
            algebraMap F[X] (RatFunc F) y.num * algebraMap F[X] (RatFunc F) (derivative y.denom)) /
            (algebraMap F[X] (RatFunc F) y.denom) ^ 2) := by field_simp [hdx, hdy]; ring
    _ = _ := by rw [← hx, ← hy]

/-- A derivation defined on a subfield of `ℂ` taking values in `ℂ`. -/
structure SubDeriv where
  K : Subfield ℂ
  d : K → ℂ
  map_add : ∀ a b : K, d (a + b) = d a + d b
  map_mul : ∀ a b : K, d (a * b) = d a * b.1 + a.1 * d b

lemma SubDeriv.map_zero (S : SubDeriv) : S.d 0 = 0 := by
  have h := S.map_add 0 0; rw [add_zero] at h; linear_combination -h

lemma SubDeriv.map_one (S : SubDeriv) : S.d 1 = 0 := by
  have h := S.map_mul 1 1; simp only [mul_one, OneMemClass.coe_one, one_mul] at h; linear_combination -h

lemma SubDeriv.map_neg (S : SubDeriv) (a : S.K) : S.d (-a) = -S.d a := by
  have h := S.map_add a (-a)
  rw [add_neg_cancel, S.map_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma SubDeriv.map_sub (S : SubDeriv) (a b : S.K) : S.d (a - b) = S.d a - S.d b := by
  rw [sub_eq_add_neg, S.map_add, S.map_neg, ← sub_eq_add_neg]

lemma SubDeriv.map_pow (S : SubDeriv) (a : S.K) :
    ∀ n : ℕ, S.d (a ^ n) = (n : ℂ) * a.1 ^ (n - 1) * S.d a
  | 0 => by simp [S.map_one]
  | 1 => by simp
  | n + 2 => by
    rw [pow_succ, S.map_mul, S.map_pow a (n + 1)]
    simp only [SubmonoidClass.coe_pow, Nat.add_sub_cancel]
    push_cast; ring

/-- Extension order on `SubDeriv`. -/
instance instPartialOrderSubDeriv : PartialOrder SubDeriv where
  le S₁ S₂ := ∃ h : S₁.K ≤ S₂.K, ∀ x : S₁.K, S₂.d ⟨x.1, h x.2⟩ = S₁.d x
  le_refl S := ⟨le_refl _, fun _ => rfl⟩
  le_trans S₁ S₂ S₃ h12 h23 :=
    ⟨le_trans h12.1 h23.1, fun x => (h23.2 ⟨x.1, h12.1 x.2⟩).trans (h12.2 x)⟩
  le_antisymm S₁ S₂ h12 h21 := by
    have hK : S₁.K = S₂.K := le_antisymm h12.1 h21.1
    cases S₁ with
    | mk K₁ d₁ ha₁ hm₁ =>
      cases S₂ with
      | mk K₂ d₂ ha₂ hm₂ =>
        dsimp only at hK h12 h21
        subst hK
        congr
        funext x
        exact (h12.2 x).symm

/-- Helper: coefficientwise derivative of `p : S.K[X]` evaluated at `α : ℂ`. -/
def polyCoeffDeriv (S : SubDeriv) (α : ℂ) (p : S.K[X]) : ℂ :=
  ∑ i ∈ p.support, S.d (p.coeff i) * α ^ i

lemma polyCoeffDeriv_eq_sum_range (S : SubDeriv) (α : ℂ) (p : S.K[X]) {N : ℕ}
    (hN : p.natDegree < N) :
    polyCoeffDeriv S α p = ∑ i ∈ Finset.range N, S.d (p.coeff i) * α ^ i := by
  unfold polyCoeffDeriv
  apply Finset.sum_subset
  · intro i hi
    exact Finset.mem_range.mpr (lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp i hi) hN)
  · intro i _ hi
    rw [Polynomial.notMem_support_iff.mp hi, S.map_zero, zero_mul]

lemma polyCoeffDeriv_C (S : SubDeriv) (α : ℂ) (c : S.K) :
    polyCoeffDeriv S α (Polynomial.C c) = S.d c := by
  rw [polyCoeffDeriv_eq_sum_range S α (Polynomial.C c) (N := 1) (by simp)]
  simp

lemma polyCoeffDeriv_X (S : SubDeriv) (α : ℂ) :
    polyCoeffDeriv S α Polynomial.X = 0 := by
  rw [polyCoeffDeriv_eq_sum_range S α Polynomial.X (N := 2) (by simp)]
  simp [Finset.sum_range_succ, S.map_zero, S.map_one]

lemma polyCoeffDeriv_add (S : SubDeriv) (α : ℂ) (p q : S.K[X]) :
    polyCoeffDeriv S α (p + q) = polyCoeffDeriv S α p + polyCoeffDeriv S α q := by
  let N := max p.natDegree q.natDegree + 1
  have hNp : p.natDegree < N := by omega
  have hNq : q.natDegree < N := by omega
  have hNpq : (p + q).natDegree < N :=
    lt_of_le_of_lt (Polynomial.natDegree_add_le p q) (by omega)
  rw [polyCoeffDeriv_eq_sum_range S α (p + q) hNpq,
    polyCoeffDeriv_eq_sum_range S α p hNp,
    polyCoeffDeriv_eq_sum_range S α q hNq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.coeff_add, S.map_add, add_mul]

lemma polyCoeffDeriv_mul (S : SubDeriv) (α : ℂ) (p q : S.K[X]) :
    polyCoeffDeriv S α (p * q) =
      polyCoeffDeriv S α p * q.eval₂ S.K.subtype α +
      p.eval₂ S.K.subtype α * polyCoeffDeriv S α q := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [add_mul, polyCoeffDeriv_add, ha, hb, polyCoeffDeriv_add, Polynomial.eval₂_add]; ring
  | monomial k c =>
    induction q using Polynomial.induction_on' with
    | add a b ha hb =>
      rw [mul_add, polyCoeffDeriv_add, ha, hb, polyCoeffDeriv_add, Polynomial.eval₂_add]; ring
    | monomial l e =>
      rw [Polynomial.monomial_mul_monomial]
      have hmon : ∀ (m : ℕ) (a : S.K), polyCoeffDeriv S α (Polynomial.monomial m a) = S.d a * α ^ m := by
        intro m a
        rw [polyCoeffDeriv_eq_sum_range S α (Polynomial.monomial m a) (N := m + 1)
          (lt_of_le_of_lt (Polynomial.natDegree_monomial_le a) (Nat.lt_succ_self m))]
        rw [Finset.sum_eq_single m]
        · simp
        · intro b _ hbm; simp [Polynomial.coeff_monomial, hbm.symm, S.map_zero]
        · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm
      rw [hmon, hmon, hmon, Polynomial.eval₂_monomial, Polynomial.eval₂_monomial, S.map_mul, pow_add]
      simp only [Subfield.coe_subtype]
      change (S.d c * e.1 + c.1 * S.d e) * (α ^ k * α ^ l) = _
      ring

/-- Full derivation on `S.K[X]` evaluated at `α : ℂ` with chosen value `dα` for `d(α)`. -/
def polyFullDeriv (S : SubDeriv) (α dα : ℂ) (p : S.K[X]) : ℂ :=
  polyCoeffDeriv S α p + (Polynomial.derivative p).eval₂ S.K.subtype α * dα

lemma polyFullDeriv_C (S : SubDeriv) (α dα : ℂ) (c : S.K) :
    polyFullDeriv S α dα (Polynomial.C c) = S.d c := by
  simp [polyFullDeriv, polyCoeffDeriv_C]

lemma polyFullDeriv_add (S : SubDeriv) (α dα : ℂ) (p q : S.K[X]) :
    polyFullDeriv S α dα (p + q) = polyFullDeriv S α dα p + polyFullDeriv S α dα q := by
  simp only [polyFullDeriv, polyCoeffDeriv_add, Polynomial.derivative_add, Polynomial.eval₂_add]
  ring

lemma polyFullDeriv_mul (S : SubDeriv) (α dα : ℂ) (p q : S.K[X]) :
    polyFullDeriv S α dα (p * q) =
      polyFullDeriv S α dα p * q.eval₂ S.K.subtype α +
      p.eval₂ S.K.subtype α * polyFullDeriv S α dα q := by
  simp only [polyFullDeriv, polyCoeffDeriv_mul, Polynomial.derivative_mul, Polynomial.eval₂_add,
    Polynomial.eval₂_mul]
  ring

/-- Extend a `SubDeriv` across a transcendental element `α ∉ S.K` by setting `d(α) = 0`. -/
lemma SubDeriv.exists_extend_transcendental (S : SubDeriv) (α : ℂ) (_hα : α ∉ S.K)
    (htr : ∀ p : S.K[X], p.eval₂ S.K.subtype α = 0 → p = 0) :
    ∃ T : SubDeriv, S ≤ T ∧ α ∈ T.K := by
  let ev : S.K[X] →+* ℂ := Polynomial.eval₂RingHom S.K.subtype α
  have hev_inj : Function.Injective ev := fun p q hpq =>
    sub_eq_zero.mp (htr (p - q) (by rw [Polynomial.eval₂_sub]; exact sub_eq_zero.mpr hpq))
  let ι : RatFunc S.K →+* ℂ := IsFractionRing.lift (g := ev) hev_inj
  have hι_alg : ∀ p : S.K[X], ι (algebraMap S.K[X] (RatFunc S.K) p) = ev p :=
    IsFractionRing.lift_algebraMap hev_inj
  let K' : Subfield ℂ := ι.fieldRange
  have hle : S.K ≤ K' := fun c hc =>
    ⟨RatFunc.C ⟨c, hc⟩, by rw [← RatFunc.algebraMap_C, hι_alg]; simp [ev]⟩
  have hα_mem : α ∈ K' :=
    ⟨RatFunc.X, by rw [← RatFunc.algebraMap_X, hι_alg]; simp [ev]⟩
  -- Define d' on RatFunc S.K via polyCoeffDeriv
  let dRF : RatFunc S.K → ℂ := fun z =>
    (polyCoeffDeriv S α z.num * ev z.denom - ev z.num * polyCoeffDeriv S α z.denom) /
      (ev z.denom) ^ 2
  have hdRF_eq : ∀ (z : RatFunc S.K) (p q : S.K[X]), q ≠ 0 →
      z * algebraMap S.K[X] (RatFunc S.K) q = algebraMap S.K[X] (RatFunc S.K) p →
      dRF z = (polyCoeffDeriv S α p * ev q - ev p * polyCoeffDeriv S α q) / (ev q) ^ 2 := by
    intro z p q hq hz
    have hqd : ev q ≠ 0 := fun h => hq (hev_inj (by simpa using h))
    have hd : ev z.denom ≠ 0 := fun h => RatFunc.denom_ne_zero z (hev_inj (by simpa using h))
    have hrel : z.num * q = p * z.denom := by
      apply IsFractionRing.injective S.K[X] (RatFunc S.K)
      have hnum := ratFunc_num_eq_mul_denom z
      simp only [_root_.map_mul, hnum, ← hz]; ring
    have hdrel : polyCoeffDeriv S α z.num * ev q + ev z.num * polyCoeffDeriv S α q =
        polyCoeffDeriv S α p * ev z.denom + ev p * polyCoeffDeriv S α z.denom := by
      have h1 := congrArg (polyCoeffDeriv S α) hrel
      simpa only [polyCoeffDeriv_mul, ev, Polynomial.coe_eval₂RingHom] using h1
    have hrel' : ev z.num * ev q = ev p * ev z.denom := by
      simpa only [_root_.map_mul] using congrArg ev hrel
    dsimp only [dRF]
    rw [div_eq_div_iff (pow_ne_zero 2 hd) (pow_ne_zero 2 hqd)]
    linear_combination (ev z.denom * ev q) * hdrel -
      (polyCoeffDeriv S α z.denom * ev q + ev z.denom * polyCoeffDeriv S α q) * hrel'
  have hdRF_add : ∀ x y : RatFunc S.K, dRF (x + y) = dRF x + dRF y := by
    intro x y
    have hdx : ev x.denom ≠ 0 := fun h => RatFunc.denom_ne_zero x (hev_inj (by simpa using h))
    have hdy : ev y.denom ≠ 0 := fun h => RatFunc.denom_ne_zero y (hev_inj (by simpa using h))
    have hdx' : algebraMap S.K[X] (RatFunc S.K) x.denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective S.K[X] (RatFunc S.K))).mpr (RatFunc.denom_ne_zero x)
    have hdy' : algebraMap S.K[X] (RatFunc S.K) y.denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective S.K[X] (RatFunc S.K))).mpr (RatFunc.denom_ne_zero y)
    have hnx := ratFunc_num_eq_mul_denom x
    have hny := ratFunc_num_eq_mul_denom y
    rw [hdRF_eq (x + y) (x.num * y.denom + y.num * x.denom) (x.denom * y.denom)
      (mul_ne_zero (RatFunc.denom_ne_zero x) (RatFunc.denom_ne_zero y))
      (by simp only [_root_.map_add, _root_.map_mul, hnx, hny]; ring)]
    dsimp only [dRF]
    simp only [polyCoeffDeriv_add, polyCoeffDeriv_mul, ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_mul]
    field_simp [show x.denom.eval₂ S.K.subtype α ≠ 0 from hdx, show y.denom.eval₂ S.K.subtype α ≠ 0 from hdy]
    ring
  have hdRF_mul : ∀ x y : RatFunc S.K, dRF (x * y) = dRF x * ι y + ι x * dRF y := by
    intro x y
    have hdx : ev x.denom ≠ 0 := fun h => RatFunc.denom_ne_zero x (hev_inj (by simpa using h))
    have hdy : ev y.denom ≠ 0 := fun h => RatFunc.denom_ne_zero y (hev_inj (by simpa using h))
    have hdx' : algebraMap S.K[X] (RatFunc S.K) x.denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective S.K[X] (RatFunc S.K))).mpr (RatFunc.denom_ne_zero x)
    have hdy' : algebraMap S.K[X] (RatFunc S.K) y.denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective S.K[X] (RatFunc S.K))).mpr (RatFunc.denom_ne_zero y)
    have hnx := ratFunc_num_eq_mul_denom x
    have hny := ratFunc_num_eq_mul_denom y
    rw [hdRF_eq (x * y) (x.num * y.num) (x.denom * y.denom)
      (mul_ne_zero (RatFunc.denom_ne_zero x) (RatFunc.denom_ne_zero y))
      (by simp only [_root_.map_mul, hnx, hny]; ring)]
    have hιx : ι x = ev x.num / ev x.denom := by
      rw [eq_div_iff hdx, ← hι_alg, ← hι_alg, ← _root_.map_mul, hnx]
    have hιy : ι y = ev y.num / ev y.denom := by
      rw [eq_div_iff hdy, ← hι_alg, ← hι_alg, ← _root_.map_mul, hny]
    dsimp only [dRF]
    rw [hιx, hιy]
    simp only [polyCoeffDeriv_mul, ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul]
    field_simp [show x.denom.eval₂ S.K.subtype α ≠ 0 from hdx, show y.denom.eval₂ S.K.subtype α ≠ 0 from hdy]
    ring
  let invK : K' → RatFunc S.K := fun x => Classical.choose x.2
  have hinvK : ∀ x : K', ι (invK x) = x.1 := fun x => Classical.choose_spec x.2
  refine ⟨⟨K', fun x => dRF (invK x), ?_, ?_⟩, ⟨hle, ?_⟩, hα_mem⟩
  · intro a b
    have hadd : invK (a + b) = invK a + invK b :=
      ι.injective (by rw [hinvK, _root_.map_add, hinvK, hinvK]; rfl)
    rw [hadd, hdRF_add]
  · intro a b
    have hmul : invK (a * b) = invK a * invK b :=
      ι.injective (by rw [hinvK, _root_.map_mul, hinvK, hinvK]; rfl)
    rw [hmul, hdRF_mul, hinvK, hinvK]
  · intro x
    have hC : invK ⟨x.1, hle x.2⟩ = RatFunc.C x :=
      ι.injective (by rw [hinvK, ← RatFunc.algebraMap_C, hι_alg]; simp [ev])
    dsimp only
    rw [hC, hdRF_eq (RatFunc.C x) (Polynomial.C x) 1 one_ne_zero (by simp [RatFunc.algebraMap_C])]
    simp [polyCoeffDeriv_C, ev, polyCoeffDeriv_eq_sum_range (N := 1) S α 1 (by simp), S.map_one]

/-- Extend a `SubDeriv` across an algebraic element `α ∉ S.K`. -/
lemma SubDeriv.exists_extend_algebraic (S : SubDeriv) (α : ℂ)
    (halg : IsAlgebraic S.K α) :
    ∃ T : SubDeriv, S ≤ T ∧ α ∈ T.K := by
  let P : S.K[X] := minpoly S.K α
  have hP_irred : Irreducible P := minpoly.irreducible halg.isIntegral
  have hP_eval : P.eval₂ S.K.subtype α = 0 := minpoly.aeval S.K α
  have hP'_ne : (Polynomial.derivative P).eval₂ S.K.subtype α ≠ 0 := by
    intro h0
    have hdiv : P ∣ Polynomial.derivative P := minpoly.dvd S.K α h0
    have hP'_nz : Polynomial.derivative P ≠ 0 := by
      intro hdz
      have hdeg0 := Polynomial.derivative_eq_zero.mp hdz
      have hpos : 0 < P.natDegree := minpoly.natDegree_pos halg.isIntegral
      omega
    have hle := Polynomial.natDegree_le_of_dvd hdiv hP'_nz
    have hpos : 0 < P.natDegree := minpoly.natDegree_pos halg.isIntegral
    have hlt := Polynomial.natDegree_derivative_lt (by omega : P.natDegree ≠ 0)
    omega
  let dα : ℂ := -polyCoeffDeriv S α P / (Polynomial.derivative P).eval₂ S.K.subtype α
  have hP_full : polyFullDeriv S α dα P = 0 := by
    dsimp only [polyFullDeriv, dα]
    field_simp [hP'_ne]
    ring
  let K' : Subfield ℂ := (IntermediateField.adjoin S.K ({α} : Set ℂ)).toSubfield
  have hle : S.K ≤ K' := fun c hc => IntermediateField.algebraMap_mem (IntermediateField.adjoin S.K ({α} : Set ℂ)) ⟨c, hc⟩
  have hα_mem : α ∈ K' := IntermediateField.subset_adjoin _ _ (Set.mem_singleton α)
  -- Every element of K' is of the form q.eval₂ S.K.subtype α for some q : S.K[X]
  have hsurj : ∀ x : K', ∃ q : S.K[X], q.eval₂ S.K.subtype α = x.1 := by
    let Fsub : IntermediateField S.K ℂ :=
      { carrier := {z : ℂ | ∃ q : S.K[X], q.eval₂ S.K.subtype α = z}
        add_mem' := fun ⟨p, hp⟩ ⟨q, hq⟩ => ⟨p + q, by rw [Polynomial.eval₂_add, hp, hq]⟩
        zero_mem' := ⟨0, by simp⟩
        mul_mem' := fun ⟨p, hp⟩ ⟨q, hq⟩ => ⟨p * q, by rw [Polynomial.eval₂_mul, hp, hq]⟩
        one_mem' := ⟨1, by simp⟩
        algebraMap_mem' := fun c => ⟨Polynomial.C c, by simp; rfl⟩
        inv_mem' := fun {z} ⟨q, hq⟩ => by
          by_cases hz : z = 0
          · exact ⟨0, by simp [hz]⟩
          · have hndvd : ¬ P ∣ q := fun hd => hz (by
              obtain ⟨r, hr⟩ := hd
              rw [← hq, hr, Polynomial.eval₂_mul, hP_eval, zero_mul])
            have hcop : IsCoprime P q := (hP_irred.coprime_iff_not_dvd).mpr hndvd
            obtain ⟨u, v, huv⟩ := hcop
            refine ⟨v, ?_⟩
            have hev := congrArg (Polynomial.eval₂ S.K.subtype α) huv
            simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, hP_eval, mul_zero, zero_add,
              hq, Polynomial.eval₂_one] at hev
            exact eq_inv_of_mul_eq_one_left hev }
    have hleF : IntermediateField.adjoin S.K ({α} : Set ℂ) ≤ Fsub :=
      IntermediateField.adjoin_le_iff.mpr (by
        intro y hy; rw [Set.mem_singleton_iff.mp hy]; exact ⟨Polynomial.X, by simp⟩)
    intro x
    exact hleF x.2
  have hwell : ∀ p q : S.K[X], p.eval₂ S.K.subtype α = q.eval₂ S.K.subtype α →
      polyFullDeriv S α dα p = polyFullDeriv S α dα q := by
    intro p q hpq
    have hsub : (p - q).eval₂ S.K.subtype α = 0 := by rw [Polynomial.eval₂_sub, hpq, sub_self]
    obtain ⟨r, hr⟩ := minpoly.dvd S.K α hsub
    have h0 : polyFullDeriv S α dα (p - q) = 0 := by
      rw [hr, polyFullDeriv_mul, hP_full, zero_mul, hP_eval, zero_mul, add_zero]
    rw [sub_eq_add_neg, polyFullDeriv_add] at h0
    have hneg : polyFullDeriv S α dα (-q) = -polyFullDeriv S α dα q := by
      have h1 := polyFullDeriv_add S α dα q (-q)
      rw [add_neg_cancel] at h1
      have hz : polyFullDeriv S α dα 0 = 0 := by
        simp [polyFullDeriv, polyCoeffDeriv]
      rw [hz] at h1
      exact eq_neg_of_add_eq_zero_right h1.symm
    rw [hneg] at h0
    exact sub_eq_zero.mp (by linear_combination h0)
  let pick : K' → S.K[X] := fun x => Classical.choose (hsurj x)
  have hpick : ∀ x : K', (pick x).eval₂ S.K.subtype α = x.1 := fun x => Classical.choose_spec (hsurj x)
  refine ⟨⟨K', fun x => polyFullDeriv S α dα (pick x), ?_, ?_⟩, ⟨hle, ?_⟩, hα_mem⟩
  · intro a b
    have h1 := hwell (pick (a + b)) (pick a + pick b)
      (by rw [hpick, Polynomial.eval₂_add, hpick, hpick]; rfl)
    rw [h1, polyFullDeriv_add]
  · intro a b
    have h1 := hwell (pick (a * b)) (pick a * pick b)
      (by rw [hpick, Polynomial.eval₂_mul, hpick, hpick]; rfl)
    rw [h1, polyFullDeriv_mul, hpick, hpick]
  · intro x
    have h1 := hwell (pick ⟨x.1, hle x.2⟩) (Polynomial.C x)
      (by rw [hpick, Polynomial.eval₂_C]; rfl)
    dsimp only
    rw [h1, polyFullDeriv_C]

/-- Main Section 5B-1 theorem: for any subfield `F0 : Subfield ℂ` and any `μ : ℂ` transcendental
over `F0`, there exists a derivation `δ : ℂ → ℂ` vanishing on `F0` with `δ μ = 1`. -/
theorem exists_derivation_of_transcendental (F0 : Subfield ℂ) (μ : ℂ)
    (htr : ∀ p : F0[X], p.eval₂ F0.subtype μ = 0 → p = 0) :
    ∃ δ : ℂ → ℂ,
      (∀ a b, δ (a + b) = δ a + δ b) ∧
      (∀ a b, δ (a * b) = δ a * b + a * δ b) ∧
      (∀ c ∈ F0, δ c = 0) ∧
      δ μ = 1 := by
  -- Initial SubDeriv on F0(μ) with d|_{F0} = 0 and d(μ) = 1
  let ev0 : F0[X] →+* ℂ := Polynomial.eval₂RingHom F0.subtype μ
  have hev0_inj : Function.Injective ev0 := fun p q hpq =>
    sub_eq_zero.mp (htr (p - q) (by rw [Polynomial.eval₂_sub]; exact sub_eq_zero.mpr hpq))
  let ι0 : RatFunc F0 →+* ℂ := IsFractionRing.lift (g := ev0) hev0_inj
  have hι0_alg : ∀ p : F0[X], ι0 (algebraMap F0[X] (RatFunc F0) p) = ev0 p :=
    IsFractionRing.lift_algebraMap hev0_inj
  let K0 : Subfield ℂ := ι0.fieldRange
  let inv0 : K0 → RatFunc F0 := fun x => Classical.choose x.2
  have hinv0 : ∀ x : K0, ι0 (inv0 x) = x.1 := fun x => Classical.choose_spec x.2
  let S0 : SubDeriv :=
    { K := K0
      d := fun x => ι0 (ratFuncDeriv (inv0 x))
      map_add := fun a b => by
        have h : inv0 (a + b) = inv0 a + inv0 b :=
          ι0.injective (by rw [hinv0, map_add, hinv0, hinv0]; rfl)
        rw [h, ratFuncDeriv_add, map_add]
      map_mul := fun a b => by
        have h : inv0 (a * b) = inv0 a * inv0 b :=
          ι0.injective (by rw [hinv0, map_mul, hinv0, hinv0]; rfl)
        rw [h, ratFuncDeriv_mul, map_add, map_mul, map_mul, hinv0, hinv0] }
  have hF0_le : F0 ≤ S0.K := fun c hc =>
    ⟨RatFunc.C ⟨c, hc⟩, by rw [← RatFunc.algebraMap_C, hι0_alg]; simp [ev0]⟩
  have hμ_mem : μ ∈ S0.K :=
    ⟨RatFunc.X, by rw [← RatFunc.algebraMap_X, hι0_alg]; simp [ev0]⟩
  -- Apply Zorn's lemma to {S : SubDeriv | S0 ≤ S}
  let PSet : Set SubDeriv := {S : SubDeriv | S0 ≤ S}
  have hzorn : ∃ M, S0 ≤ M ∧ Maximal (· ∈ PSet) M := by
    refine zorn_le_nonempty₀ PSet ?_ S0 (le_refl S0)
    intro C hCP hCchain S1 hS1C
    -- Union of the chain of subfields
    let Ku : Subfield ℂ :=
      { carrier := ⋃ S ∈ C, (S.K : Set ℂ)
        add_mem' := fun {a b} ha hb => by
          obtain ⟨Sa, hSaC, haS⟩ := Set.mem_iUnion₂.mp ha
          obtain ⟨Sb, hSbC, hbS⟩ := Set.mem_iUnion₂.mp hb
          rcases hCchain.total hSaC hSbC with hle | hle
          · exact Set.mem_iUnion₂.mpr ⟨Sb, hSbC, Sb.K.add_mem (hle.1 haS) hbS⟩
          · exact Set.mem_iUnion₂.mpr ⟨Sa, hSaC, Sa.K.add_mem haS (hle.1 hbS)⟩
        zero_mem' := Set.mem_iUnion₂.mpr ⟨S1, hS1C, S1.K.zero_mem⟩
        neg_mem' := fun {a} ha => by
          obtain ⟨Sa, hSaC, haS⟩ := Set.mem_iUnion₂.mp ha
          exact Set.mem_iUnion₂.mpr ⟨Sa, hSaC, Sa.K.neg_mem haS⟩
        mul_mem' := fun {a b} ha hb => by
          obtain ⟨Sa, hSaC, haS⟩ := Set.mem_iUnion₂.mp ha
          obtain ⟨Sb, hSbC, hbS⟩ := Set.mem_iUnion₂.mp hb
          rcases hCchain.total hSaC hSbC with hle | hle
          · exact Set.mem_iUnion₂.mpr ⟨Sb, hSbC, Sb.K.mul_mem (hle.1 haS) hbS⟩
          · exact Set.mem_iUnion₂.mpr ⟨Sa, hSaC, Sa.K.mul_mem haS (hle.1 hbS)⟩
        one_mem' := Set.mem_iUnion₂.mpr ⟨S1, hS1C, S1.K.one_mem⟩
        inv_mem' := fun {a} ha => by
          obtain ⟨Sa, hSaC, haS⟩ := Set.mem_iUnion₂.mp ha
          exact Set.mem_iUnion₂.mpr ⟨Sa, hSaC, Sa.K.inv_mem haS⟩ }
    have hagree : ∀ (S₁ S₂ : SubDeriv), S₁ ∈ C → S₂ ∈ C →
        ∀ (x : ℂ) (hx1 : x ∈ S₁.K) (hx2 : x ∈ S₂.K), S₁.d ⟨x, hx1⟩ = S₂.d ⟨x, hx2⟩ := by
      intro S₁ S₂ h1 h2 x hx1 hx2
      rcases hCchain.total h1 h2 with hle | hle
      · exact (hle.2 ⟨x, hx1⟩).symm
      · exact hle.2 ⟨x, hx2⟩
    let pickS : Ku → SubDeriv := fun x => Classical.choose (Set.mem_iUnion₂.mp x.2)
    have hpickC : ∀ x : Ku, pickS x ∈ C := fun x =>
      (Classical.choose_spec (Set.mem_iUnion₂.mp x.2)).1
    have hpickM : ∀ x : Ku, x.1 ∈ (pickS x).K := fun x =>
      (Classical.choose_spec (Set.mem_iUnion₂.mp x.2)).2
    let Su : SubDeriv :=
      { K := Ku
        d := fun x => (pickS x).d ⟨x.1, hpickM x⟩
        map_add := fun a b => by
          have h1 := hpickC a; have h2 := hpickC b; have h3 := hpickC (a + b)
          -- Pick the largest among pickS a, pickS b, pickS (a + b)
          have hmax : ∃ S ∈ C, a.1 ∈ S.K ∧ b.1 ∈ S.K ∧ (a + b).1 ∈ S.K := by
            rcases hCchain.total h1 h2 with h12 | h21
            · rcases hCchain.total h2 h3 with h23 | h32
              · exact ⟨pickS (a + b), h3, h23.1 (h12.1 (hpickM a)), h23.1 (hpickM b), hpickM (a + b)⟩
              · exact ⟨pickS b, h2, h12.1 (hpickM a), hpickM b, h32.1 (hpickM (a + b))⟩
            · rcases hCchain.total h1 h3 with h13 | h31
              · exact ⟨pickS (a + b), h3, h13.1 (hpickM a), h13.1 (h21.1 (hpickM b)), hpickM (a + b)⟩
              · exact ⟨pickS a, h1, hpickM a, h21.1 (hpickM b), h31.1 (hpickM (a + b))⟩
          obtain ⟨S, hSC, haS, hbS, habS⟩ := hmax
          rw [hagree (pickS (a + b)) S h3 hSC (a + b).1 (hpickM (a + b)) habS,
            hagree (pickS a) S h1 hSC a.1 (hpickM a) haS,
            hagree (pickS b) S h2 hSC b.1 (hpickM b) hbS]
          exact S.map_add ⟨a.1, haS⟩ ⟨b.1, hbS⟩
        map_mul := fun a b => by
          have h1 := hpickC a; have h2 := hpickC b; have h3 := hpickC (a * b)
          have hmax : ∃ S ∈ C, a.1 ∈ S.K ∧ b.1 ∈ S.K ∧ (a * b).1 ∈ S.K := by
            rcases hCchain.total h1 h2 with h12 | h21
            · rcases hCchain.total h2 h3 with h23 | h32
              · exact ⟨pickS (a * b), h3, h23.1 (h12.1 (hpickM a)), h23.1 (hpickM b), hpickM (a * b)⟩
              · exact ⟨pickS b, h2, h12.1 (hpickM a), hpickM b, h32.1 (hpickM (a * b))⟩
            · rcases hCchain.total h1 h3 with h13 | h31
              · exact ⟨pickS (a * b), h3, h13.1 (hpickM a), h13.1 (h21.1 (hpickM b)), hpickM (a * b)⟩
              · exact ⟨pickS a, h1, hpickM a, h21.1 (hpickM b), h31.1 (hpickM (a * b))⟩
          obtain ⟨S, hSC, haS, hbS, habS⟩ := hmax
          rw [hagree (pickS (a * b)) S h3 hSC (a * b).1 (hpickM (a * b)) habS,
            hagree (pickS a) S h1 hSC a.1 (hpickM a) haS,
            hagree (pickS b) S h2 hSC b.1 (hpickM b) hbS]
          exact S.map_mul ⟨a.1, haS⟩ ⟨b.1, hbS⟩ }
    have hSu_ub : ∀ S ∈ C, S ≤ Su := fun S hSC =>
      ⟨fun x hx => Set.mem_iUnion₂.mpr ⟨S, hSC, hx⟩, fun x =>
        hagree (pickS ⟨x.1, Set.mem_iUnion₂.mpr ⟨S, hSC, x.2⟩⟩) S (hpickC _) hSC x.1 (hpickM _) x.2⟩
    exact ⟨Su, le_trans (hCP hS1C) (hSu_ub S1 hS1C), hSu_ub⟩
  obtain ⟨M, hM0, hMmax⟩ := hzorn
  -- By maximality, M.K = ⊤
  have hM_top : ∀ z : ℂ, z ∈ M.K := by
    intro z
    by_contra hz
    have hext : ∃ T : SubDeriv, M ≤ T ∧ z ∈ T.K := by
      by_cases halg : IsAlgebraic M.K z
      · exact M.exists_extend_algebraic z halg
      · refine M.exists_extend_transcendental z hz (fun p hp => ?_)
        by_contra hp0
        exact halg ⟨p, hp0, hp⟩
    obtain ⟨T, hMT, hzT⟩ := hext
    have hTM : T = M := (hMmax.eq_of_le (le_trans hM0 hMT) hMT).symm
    exact hz (hTM ▸ hzT)
  refine ⟨fun z => M.d ⟨z, hM_top z⟩, fun a b => M.map_add ⟨a, hM_top a⟩ ⟨b, hM_top b⟩,
    fun a b => M.map_mul ⟨a, hM_top a⟩ ⟨b, hM_top b⟩, ?_, ?_⟩
  · intro c hc
    have hcS0 : c ∈ S0.K := hF0_le hc
    dsimp only
    have h1 := hM0.2 ⟨c, hcS0⟩
    rw [h1]
    change ι0 (ratFuncDeriv (inv0 ⟨c, hcS0⟩)) = 0
    have hinvC : inv0 ⟨c, hcS0⟩ = RatFunc.C ⟨c, hc⟩ :=
      ι0.injective (by rw [hinv0, ← RatFunc.algebraMap_C, hι0_alg]; simp [ev0])
    rw [hinvC, ratFuncDeriv_C, map_zero]
  · dsimp only
    have h1 := hM0.2 ⟨μ, hμ_mem⟩
    rw [h1]
    change ι0 (ratFuncDeriv (inv0 ⟨μ, hμ_mem⟩)) = 1
    have hinvX : inv0 ⟨μ, hμ_mem⟩ = RatFunc.X :=
      ι0.injective (by rw [hinv0, ← RatFunc.algebraMap_X, hι0_alg]; simp [ev0])
    rw [hinvX, ratFuncDeriv_X, map_one]

end MO306413

-- ============================================================================
-- SECTION 5B-2A: Derivations on EllFunc, Valuations, and Holomorphic Differential
-- ============================================================================

namespace MO306413

open Polynomial Classical

lemma DVal.valZ_of_val {K : Type*} [Field K] (v : DVal K) {x : K} {k : ℤ}
    (h : v.val x = (k : ℤ)) : v.valZ x = k := by
  have hx : x ≠ 0 := fun h0 => by rw [h0, v.val_zero] at h; exact WithTop.top_ne_coe h
  have h1 := v.val_eq_valZ hx
  rw [h] at h1
  exact (WithTop.coe_injective h1).symm

lemma DVal.val_pow {K : Type*} [Field K] (v : DVal K) (x : K) (n : ℕ) :
    v.val (x ^ n) = ((n : ℤ) : WithTop ℤ) * v.val x := by
  by_cases hx : x = 0
  · subst hx
    cases n with
    | zero => simp [v.val_one]
    | succ k =>
      rw [zero_pow (Nat.succ_ne_zero k), v.val_zero]
      exact (WithTop.mul_top (by exact_mod_cast Nat.succ_ne_zero k)).symm
  · rw [v.val_eq_valZ (pow_ne_zero n hx), v.val_eq_valZ hx, v.valZ_pow hx n]
    norm_cast

lemma DVal.val_zpow {K : Type*} [Field K] (v : DVal K) {x : K} (hx : x ≠ 0) (n : ℤ) :
    v.val (x ^ n) = (n : WithTop ℤ) * v.val x := by
  rw [v.val_eq_valZ (zpow_ne_zero n hx), v.val_eq_valZ hx, v.valZ_zpow hx n]
  norm_cast

lemma DVal.val_div {K : Type*} [Field K] (v : DVal K) {x y : K} (hy : y ≠ 0) :
    v.val (x / y) = v.val x + ((-v.valZ y : ℤ) : WithTop ℤ) := by
  by_cases hx : x = 0
  · subst hx; simp [v.val_zero]
  · rw [v.val_eq_valZ (div_ne_zero hx hy), v.val_eq_valZ hx, v.valZ_div hx hy]
    exact_mod_cast (by ring : v.valZ x - v.valZ y = v.valZ x + -v.valZ y)

lemma withTop_zero_eq : (0 : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) := rfl

lemma ratFuncDeriv_zero : ratFuncDeriv (0 : RatFunc ℂ) = 0 := by
  have h := ratFuncDeriv_C (0 : ℂ); simpa using h

lemma ratFuncDeriv_one : ratFuncDeriv (1 : RatFunc ℂ) = 0 := by
  have h := ratFuncDeriv_C (1 : ℂ); simpa using h

-- ----------------------------------------------------------------------------
-- Part 1: Coordinates and Galois conjugation on EllFunc lam
-- ----------------------------------------------------------------------------

noncomputable abbrev ellOf (lam : ℂ) : RatFunc ℂ →+* EllFunc lam :=
  AdjoinRoot.of (ellPoly lam)

noncomputable abbrev ellY (lam : ℂ) : EllFunc lam :=
  AdjoinRoot.root (ellPoly lam)

lemma ellCubic_ne_zero (lam : ℂ) : ellCubic lam ≠ 0 := by
  intro h
  exact ellCubic_not_square lam ⟨0, by simp [h]⟩

lemma ellY_sq (lam : ℂ) : ellY lam ^ 2 = ellOf lam (ellCubic lam) := by
  have h := AdjoinRoot.eval₂_root (ellPoly lam)
  rw [ellPoly, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
  exact sub_eq_zero.mp h

lemma ellY_ne_zero (lam : ℂ) : ellY lam ≠ 0 := by
  intro h
  have hsq := ellY_sq lam
  rw [h, zero_pow two_ne_zero] at hsq
  exact ellCubic_ne_zero lam ((ellOf lam).injective (by rw [map_zero]; exact hsq.symm))

lemma ellOf_C (lam : ℂ) (c : ℂ) :
    ellOf lam (RatFunc.C c) = algebraMap ℂ (EllFunc lam) c := rfl

lemma ellPoly_monic (lam : ℂ) : (ellPoly lam).Monic := by
  unfold ellPoly
  exact Polynomial.monic_X_pow_sub_C (ellCubic lam) (by omega)

lemma ellPoly_natDegree (lam : ℂ) : (ellPoly lam).natDegree = 2 := by
  unfold ellPoly
  exact Polynomial.natDegree_X_pow_sub_C

lemma ellFunc_exists_coord (lam : ℂ) (z : EllFunc lam) :
    ∃ a b : RatFunc ℂ, z = ellOf lam a + ellOf lam b * ellY lam := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
  let r := p %ₘ ellPoly lam
  have hrmk : AdjoinRoot.mk (ellPoly lam) p = AdjoinRoot.mk (ellPoly lam) r := by
    have hdiv := Polynomial.modByMonic_add_div p (ellPoly lam)
    have h1 := congrArg (AdjoinRoot.mk (ellPoly lam)) hdiv
    rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at h1
    exact h1.symm
  have hdeg : r.degree < (ellPoly lam).degree :=
    Polynomial.degree_modByMonic_lt p (ellPoly_monic lam)
  have hr_eq : r = C (r.coeff 0) + C (r.coeff 1) * X := by
    ext n
    rcases n with _ | _ | k
    · simp
    · simp
    · simp only [coeff_add, coeff_C, coeff_mul_X, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, zero_add]
      apply Polynomial.coeff_eq_zero_of_degree_lt
      have hdeg2 : (ellPoly lam).degree = 2 := by
        rw [Polynomial.degree_eq_natDegree (ellPoly_monic lam).ne_zero, ellPoly_natDegree]; rfl
      rw [hdeg2] at hdeg
      exact lt_of_lt_of_le hdeg (by exact_mod_cast (by omega : 2 ≤ k + 2))
  refine ⟨r.coeff 0, r.coeff 1, ?_⟩
  conv_lhs => rw [hrmk, hr_eq]
  simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]

lemma ellFunc_coord_unique (lam : ℂ) {a b : RatFunc ℂ}
    (h : ellOf lam a + ellOf lam b * ellY lam = 0) : a = 0 ∧ b = 0 := by
  have hmk : AdjoinRoot.mk (ellPoly lam) (C a + C b * X) = 0 := by
    simpa only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X] using h
  have hdvd : ellPoly lam ∣ C a + C b * X := AdjoinRoot.mk_eq_zero.mp hmk
  have hp0 : C a + C b * X = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    have h1 : (C a + C b * X).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · simp
      · exact le_trans Polynomial.natDegree_mul_le (by simp)
    rw [ellPoly_natDegree] at hle
    omega
  constructor
  · have h0 := congrArg (fun p => p.coeff 0) hp0; simpa using h0
  · have h1 := congrArg (fun p => p.coeff 1) hp0; simpa using h1

noncomputable def ellCoord0 (lam : ℂ) (z : EllFunc lam) : RatFunc ℂ :=
  Classical.choose (ellFunc_exists_coord lam z)

noncomputable def ellCoord1 (lam : ℂ) (z : EllFunc lam) : RatFunc ℂ :=
  Classical.choose (Classical.choose_spec (ellFunc_exists_coord lam z))

lemma ellFunc_eq_coord (lam : ℂ) (z : EllFunc lam) :
    z = ellOf lam (ellCoord0 lam z) + ellOf lam (ellCoord1 lam z) * ellY lam :=
  Classical.choose_spec (Classical.choose_spec (ellFunc_exists_coord lam z))

lemma ellCoord_eq {lam : ℂ} {z : EllFunc lam} {a b : RatFunc ℂ}
    (h : z = ellOf lam a + ellOf lam b * ellY lam) :
    ellCoord0 lam z = a ∧ ellCoord1 lam z = b := by
  have hsub : ellOf lam (ellCoord0 lam z - a) + ellOf lam (ellCoord1 lam z - b) * ellY lam = 0 := by
    rw [map_sub, map_sub]
    linear_combination -(ellFunc_eq_coord lam z) + h
  have ⟨h0, h1⟩ := ellFunc_coord_unique lam hsub
  exact ⟨sub_eq_zero.mp h0, sub_eq_zero.mp h1⟩

noncomputable def ellConj (lam : ℂ) : EllFunc lam →+* EllFunc lam :=
  AdjoinRoot.lift (ellOf lam) (-ellY lam) (by
    simp only [ellPoly, eval₂_sub, eval₂_X_pow, eval₂_C, neg_sq, ellY_sq, sub_self])

lemma ellConj_of (lam : ℂ) (a : RatFunc ℂ) : ellConj lam (ellOf lam a) = ellOf lam a :=
  AdjoinRoot.lift_of _

lemma ellConj_Y (lam : ℂ) : ellConj lam (ellY lam) = -ellY lam :=
  AdjoinRoot.lift_root _

lemma ellConj_algebraMap (lam : ℂ) (c : ℂ) :
    ellConj lam (algebraMap ℂ (EllFunc lam) c) = algebraMap ℂ (EllFunc lam) c :=
  ellConj_of lam (RatFunc.C c)

lemma ellConj_coord (lam : ℂ) (z : EllFunc lam) :
    ellConj lam z = ellOf lam (ellCoord0 lam z) - ellOf lam (ellCoord1 lam z) * ellY lam := by
  conv_lhs => rw [ellFunc_eq_coord lam z]
  rw [map_add, map_mul, ellConj_of, ellConj_of, ellConj_Y]
  ring

lemma ellConj_add_self (lam : ℂ) (z : EllFunc lam) :
    z + ellConj lam z = ellOf lam (2 * ellCoord0 lam z) := by
  rw [ellConj_coord lam z]
  conv_lhs => lhs; rw [ellFunc_eq_coord lam z]
  rw [map_mul, map_ofNat]
  ring

lemma ellConj_mul_self (lam : ℂ) (z : EllFunc lam) :
    z * ellConj lam z = ellOf lam (ellCoord0 lam z ^ 2 - ellCoord1 lam z ^ 2 * ellCubic lam) := by
  rw [ellConj_coord lam z]
  conv_lhs => lhs; rw [ellFunc_eq_coord lam z]
  rw [map_sub, map_pow, map_mul, map_pow, ← ellY_sq]
  ring

-- ----------------------------------------------------------------------------
-- Part 2: Extending derivations from RatFunc ℂ to EllFunc lam
-- ----------------------------------------------------------------------------

noncomputable def extendDerivToEll (lam : ℂ) (δR : RatFunc ℂ → RatFunc ℂ)
    (z : EllFunc lam) : EllFunc lam :=
  ellOf lam (δR (ellCoord0 lam z)) +
    ellOf lam (δR (ellCoord1 lam z) +
      ellCoord1 lam z * δR (ellCubic lam) / (2 * ellCubic lam)) * ellY lam

lemma extendDerivToEll_coord (lam : ℂ) (δR : RatFunc ℂ → RatFunc ℂ) (a b : RatFunc ℂ) :
    extendDerivToEll lam δR (ellOf lam a + ellOf lam b * ellY lam) =
      ellOf lam (δR a) +
        ellOf lam (δR b + b * δR (ellCubic lam) / (2 * ellCubic lam)) * ellY lam := by
  unfold extendDerivToEll
  have ⟨h0, h1⟩ := ellCoord_eq (z := ellOf lam a + ellOf lam b * ellY lam) rfl
  rw [h0, h1]

lemma extendDerivToEll_of (lam : ℂ) (δR : RatFunc ℂ → RatFunc ℂ) (h0 : δR 0 = 0)
    (a : RatFunc ℂ) :
    extendDerivToEll lam δR (ellOf lam a) = ellOf lam (δR a) := by
  have heq : ellOf lam a = ellOf lam a + ellOf lam 0 * ellY lam := by simp
  conv_lhs => rw [heq]
  rw [extendDerivToEll_coord, h0]
  simp

lemma extendDerivToEll_Y (lam : ℂ) (δR : RatFunc ℂ → RatFunc ℂ)
    (h0 : δR 0 = 0) (h1 : δR 1 = 0) :
    extendDerivToEll lam δR (ellY lam) =
      ellOf lam (δR (ellCubic lam) / (2 * ellCubic lam)) * ellY lam := by
  have heq : ellY lam = ellOf lam 0 + ellOf lam 1 * ellY lam := by simp
  conv_lhs => rw [heq]
  rw [extendDerivToEll_coord, h0, h1]
  simp

lemma extendDerivToEll_add (lam : ℂ) (δR : RatFunc ℂ → RatFunc ℂ)
    (hadd : ∀ a b, δR (a + b) = δR a + δR b) (z₁ z₂ : EllFunc lam) :
    extendDerivToEll lam δR (z₁ + z₂) =
      extendDerivToEll lam δR z₁ + extendDerivToEll lam δR z₂ := by
  let a₁ := ellCoord0 lam z₁; let b₁ := ellCoord1 lam z₁
  let a₂ := ellCoord0 lam z₂; let b₂ := ellCoord1 lam z₂
  have hz₁ := ellFunc_eq_coord lam z₁
  have hz₂ := ellFunc_eq_coord lam z₂
  have hsum : z₁ + z₂ = ellOf lam (a₁ + a₂) + ellOf lam (b₁ + b₂) * ellY lam := by
    rw [map_add, map_add]; linear_combination hz₁ + hz₂
  rw [hsum, extendDerivToEll_coord]
  conv_rhs => rw [hz₁, hz₂]
  rw [extendDerivToEll_coord, extendDerivToEll_coord, hadd, hadd, add_mul, add_div]
  simp only [map_add]
  ring

lemma extendDerivToEll_mul (lam : ℂ) (δR : RatFunc ℂ → RatFunc ℂ)
    (hadd : ∀ a b, δR (a + b) = δR a + δR b)
    (hmul : ∀ a b, δR (a * b) = δR a * b + a * δR b) (z₁ z₂ : EllFunc lam) :
    extendDerivToEll lam δR (z₁ * z₂) =
      extendDerivToEll lam δR z₁ * z₂ + z₁ * extendDerivToEll lam δR z₂ := by
  let a₁ := ellCoord0 lam z₁; let b₁ := ellCoord1 lam z₁
  let a₂ := ellCoord0 lam z₂; let b₂ := ellCoord1 lam z₂
  let f := ellCubic lam
  have hf : f ≠ 0 := ellCubic_ne_zero lam
  have h2f : (2 : RatFunc ℂ) * f ≠ 0 := mul_ne_zero two_ne_zero hf
  have hz₁ := ellFunc_eq_coord lam z₁
  have hz₂ := ellFunc_eq_coord lam z₂
  have hprod : z₁ * z₂ =
      ellOf lam (a₁ * a₂ + b₁ * b₂ * f) + ellOf lam (a₁ * b₂ + b₁ * a₂) * ellY lam := by
    rw [hz₁, hz₂]
    simp only [map_add, map_mul]
    have hy2 := ellY_sq lam
    linear_combination (ellOf lam b₁ * ellOf lam b₂) * hy2
  rw [hprod, extendDerivToEll_coord]
  conv_rhs => rw [hz₁, hz₂]
  rw [extendDerivToEll_coord, extendDerivToEll_coord]
  have h1 : δR (a₁ * a₂ + b₁ * b₂ * f) =
      δR a₁ * a₂ + a₁ * δR a₂ +
        (δR b₁ + b₁ * δR f / (2 * f)) * b₂ * f +
        b₁ * (δR b₂ + b₂ * δR f / (2 * f)) * f := by
    rw [hadd, hmul, hmul, hmul]
    field_simp [h2f, hf]
    ring
  have h2 : δR (a₁ * b₂ + b₁ * a₂) + (a₁ * b₂ + b₁ * a₂) * δR f / (2 * f) =
      δR a₁ * b₂ + a₁ * (δR b₂ + b₂ * δR f / (2 * f)) +
        (δR b₁ + b₁ * δR f / (2 * f)) * a₂ + b₁ * δR a₂ := by
    rw [hadd, hmul, hmul]
    field_simp [h2f]
    ring
  rw [h1, h2]
  have hy2 : ellY lam ^ 2 = ellOf lam f := ellY_sq lam
  have h1' : ellOf lam (δR b₁ + b₁ * δR f / (2 * f)) = ellOf lam (δR b₁) + ellOf lam (b₁ * δR f / (2 * f)) := map_add _ _ _
  have h2' : ellOf lam (δR b₂ + b₂ * δR f / (2 * f)) = ellOf lam (δR b₂) + ellOf lam (b₂ * δR f / (2 * f)) := map_add _ _ _
  simp only [map_add, map_mul]
  linear_combination
    -((ellOf lam (δR b₁) + ellOf lam (b₁ * δR f / (2 * f))) * ellOf lam b₂ +
      ellOf lam b₁ * (ellOf lam (δR b₂) + ellOf lam (b₂ * δR f / (2 * f)))) * hy2

lemma extendDerivToEll_conj (lam : ℂ) (δR : RatFunc ℂ → RatFunc ℂ)
    (hneg : ∀ a, δR (-a) = -δR a) (z : EllFunc lam) :
    extendDerivToEll lam δR (ellConj lam z) = ellConj lam (extendDerivToEll lam δR z) := by
  let a := ellCoord0 lam z; let b := ellCoord1 lam z
  have hconj : ellConj lam z = ellOf lam a + ellOf lam (-b) * ellY lam := by
    rw [ellConj_coord, map_neg]; ring
  rw [hconj, extendDerivToEll_coord]
  conv_rhs => arg 2; rw [ellFunc_eq_coord lam z, extendDerivToEll_coord]
  conv_rhs => rw [map_add, ellConj_of, map_mul, ellConj_of, ellConj_Y]
  rw [hneg]
  have hneg2 : -δR b + -b * δR (ellCubic lam) / (2 * ellCubic lam) =
      -(δR b + b * δR (ellCubic lam) / (2 * ellCubic lam)) := by ring
  rw [hneg2, map_neg]
  ring

/-- The canonical derivation `D = d/dX_E` on `EllFunc lam`. -/
noncomputable def ellDeriv (lam : ℂ) : EllFunc lam → EllFunc lam :=
  extendDerivToEll lam ratFuncDeriv

lemma ellDeriv_add (lam : ℂ) (x y : EllFunc lam) :
    ellDeriv lam (x + y) = ellDeriv lam x + ellDeriv lam y :=
  extendDerivToEll_add lam ratFuncDeriv ratFuncDeriv_add x y

lemma ellDeriv_mul (lam : ℂ) (x y : EllFunc lam) :
    ellDeriv lam (x * y) = ellDeriv lam x * y + x * ellDeriv lam y :=
  extendDerivToEll_mul lam ratFuncDeriv ratFuncDeriv_add ratFuncDeriv_mul x y

lemma ellDeriv_zero (lam : ℂ) : ellDeriv lam 0 = 0 := by
  have h := ellDeriv_add lam 0 0; rw [add_zero] at h; linear_combination -h

lemma ellDeriv_one (lam : ℂ) : ellDeriv lam 1 = 0 := by
  have h := ellDeriv_mul lam 1 1; simp only [mul_one, one_mul] at h; linear_combination -h

lemma ellDeriv_neg (lam : ℂ) (x : EllFunc lam) : ellDeriv lam (-x) = -ellDeriv lam x := by
  have h := ellDeriv_add lam x (-x)
  rw [add_neg_cancel, ellDeriv_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma ellDeriv_sub (lam : ℂ) (x y : EllFunc lam) :
    ellDeriv lam (x - y) = ellDeriv lam x - ellDeriv lam y := by
  rw [sub_eq_add_neg, ellDeriv_add, ellDeriv_neg, ← sub_eq_add_neg]

lemma ellDeriv_of (lam : ℂ) (a : RatFunc ℂ) :
    ellDeriv lam (ellOf lam a) = ellOf lam (ratFuncDeriv a) :=
  extendDerivToEll_of lam ratFuncDeriv (ratFuncDeriv_zero) a

lemma ellDeriv_algebraMap (lam : ℂ) (c : ℂ) :
    ellDeriv lam (algebraMap ℂ (EllFunc lam) c) = 0 := by
  rw [← ellOf_C, ellDeriv_of, ratFuncDeriv_C, map_zero]

lemma ellDeriv_Y (lam : ℂ) :
    ellDeriv lam (ellY lam) =
      ellOf lam (ratFuncDeriv (ellCubic lam) / (2 * ellCubic lam)) * ellY lam :=
  extendDerivToEll_Y lam ratFuncDeriv
    (ratFuncDeriv_zero)
    (ratFuncDeriv_one)

lemma ellDeriv_conj (lam : ℂ) (z : EllFunc lam) :
    ellDeriv lam (ellConj lam z) = ellConj lam (ellDeriv lam z) :=
  extendDerivToEll_conj lam ratFuncDeriv (fun a => by
    have h := ratFuncDeriv_add a (-a)
    rw [add_neg_cancel, ratFuncDeriv_zero] at h
    exact eq_neg_of_add_eq_zero_right h.symm) z

lemma ellDeriv_div (lam : ℂ) (u v : EllFunc lam) (hv : v ≠ 0) :
    ellDeriv lam (u / v) = (ellDeriv lam u * v - u * ellDeriv lam v) / v ^ 2 := by
  have h := ellDeriv_mul lam (u / v) v
  rw [div_mul_cancel₀ u hv] at h
  have h2 := congrArg (· * v) h
  field_simp [hv] at h2 ⊢
  linear_combination -h2

lemma ellDeriv_zpow (lam : ℂ) (u : EllFunc lam) (hu : u ≠ 0) :
    ∀ n : ℤ, ellDeriv lam (u ^ n) = (n : EllFunc lam) * u ^ (n - 1) * ellDeriv lam u := by
  have hnat : ∀ k : ℕ, ellDeriv lam (u ^ k) = (k : EllFunc lam) * u ^ ((k : ℤ) - 1) * ellDeriv lam u := by
    intro k
    induction k with
    | zero => simp [ellDeriv_one]
    | succ k ih =>
      rw [pow_succ, ellDeriv_mul, ih]
      cases k with
      | zero => simp [ellDeriv_one]
      | succ m =>
        have hp : u ^ ((m + 1 : ℕ) : ℤ) = u ^ (m + 1) := zpow_natCast u (m + 1)
        have hm1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
        have hm2 : ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) := by omega
        rw [hm1, hm2, zpow_natCast, zpow_natCast]
        push_cast; ring
  intro n
  cases n with
  | ofNat k => simpa [zpow_natCast] using hnat k
  | negSucc k =>
    have hinv : u ^ Int.negSucc k = 1 / u ^ (k + 1) := by
      rw [zpow_negSucc, one_div]
    rw [hinv, ellDeriv_div lam 1 (u ^ (k + 1)) (pow_ne_zero _ hu), ellDeriv_one, zero_mul,
      zero_sub, one_mul, hnat (k + 1)]
    have h1 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    rw [h1, zpow_natCast]
    have h2 : Int.negSucc k - 1 = -((k + 2 : ℕ) : ℤ) := by omega
    rw [h2, zpow_neg, zpow_natCast, Int.cast_negSucc]
    field_simp [hu]
    push_cast; ring

/-- Kernel of `ratFuncDeriv` over `ℂ` is `RatFunc.C '' ℂ`. -/
lemma ratFuncDeriv_eq_zero_iff (a : RatFunc ℂ) :
    ratFuncDeriv a = 0 ↔ ∃ c : ℂ, a = RatFunc.C c := by
  constructor
  · intro ha
    have hnum := ratFunc_num_eq_mul_denom a
    have hdz : a.denom ≠ 0 := RatFunc.denom_ne_zero a
    have hdz' : algebraMap ℂ[X] (RatFunc ℂ) a.denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr hdz
    have hder : Polynomial.derivative a.num * a.denom = a.num * Polynomial.derivative a.denom := by
      unfold ratFuncDeriv at ha
      rw [div_eq_zero_iff] at ha
      rcases ha with h0 | h0
      · have h0' : algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.derivative a.num * a.denom -
            a.num * Polynomial.derivative a.denom) = 0 := by
          simpa only [map_sub, map_mul] using h0
        exact sub_eq_zero.mp ((IsFractionRing.injective ℂ[X] (RatFunc ℂ)) (by rwa [map_zero]))
      · exact absurd h0 (pow_ne_zero 2 hdz')
    have hcop : IsCoprime a.num a.denom := RatFunc.isCoprime_num_denom a
    have hdvd : a.denom ∣ Polynomial.derivative a.denom := by
      have h1 : a.denom ∣ a.num * Polynomial.derivative a.denom := ⟨Polynomial.derivative a.num, by rw [← hder]; ring⟩
      exact hcop.symm.dvd_of_dvd_mul_left h1
    have hd0 : Polynomial.derivative a.denom = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hdvd hne
      have hpos : a.denom.natDegree ≠ 0 := fun h0 =>
        hne (Polynomial.derivative_eq_zero.mpr h0)
      have hlt := Polynomial.natDegree_derivative_lt hpos
      omega
    have hdeg_d : a.denom.natDegree = 0 := Polynomial.derivative_eq_zero.mp hd0
    rw [hd0, mul_zero] at hder
    have hn0 : Polynomial.derivative a.num = 0 :=
      (mul_eq_zero.mp hder).resolve_right hdz
    have hdeg_n : a.num.natDegree = 0 := Polynomial.derivative_eq_zero.mp hn0
    have hnC : a.num = C (a.num.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg_n
    have hdC : a.denom = C (a.denom.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg_d
    have hdc_ne : a.denom.coeff 0 ≠ 0 := fun h => hdz (by rw [hdC, h, map_zero])
    refine ⟨a.num.coeff 0 / a.denom.coeff 0, ?_⟩
    -- Use hnum directly
    have ha_eq : a = algebraMap ℂ[X] (RatFunc ℂ) a.num / algebraMap ℂ[X] (RatFunc ℂ) a.denom :=
      (eq_div_iff hdz').mpr hnum.symm
    rw [map_div₀, ← RatFunc.algebraMap_C, ← RatFunc.algebraMap_C, ← hnC, ← hdC, ← ha_eq]
  · rintro ⟨c, rfl⟩
    exact ratFuncDeriv_C c

/-- Kernel of `ellDeriv lam` is `algebraMap ℂ (EllFunc lam) '' ℂ`. -/
lemma ellDeriv_eq_zero_iff (lam : ℂ) (z : EllFunc lam) :
    ellDeriv lam z = 0 ↔ ∃ c : ℂ, z = algebraMap ℂ (EllFunc lam) c := by
  constructor
  · intro hz
    let a := ellCoord0 lam z; let b := ellCoord1 lam z
    have hzc := ellFunc_eq_coord lam z
    rw [hzc] at hz
    unfold ellDeriv at hz
    rw [extendDerivToEll_coord] at hz
    have ⟨ha0, hb0⟩ := ellFunc_coord_unique lam hz
    obtain ⟨c, hc⟩ := (ratFuncDeriv_eq_zero_iff a).mp ha0
    -- Prove b = 0: ratFuncDeriv (b^2 * ellCubic lam) = 0
    have hbf0 : ratFuncDeriv (b ^ 2 * ellCubic lam) = 0 := by
      have hf := ellCubic_ne_zero lam
      have h2f : (2 : RatFunc ℂ) * ellCubic lam ≠ 0 := mul_ne_zero two_ne_zero hf
      rw [ratFuncDeriv_mul, sq, ratFuncDeriv_mul]
      have h1 : ratFuncDeriv b = -(b * ratFuncDeriv (ellCubic lam) / (2 * ellCubic lam)) :=
        eq_neg_of_add_eq_zero_left hb0
      rw [h1]
      field_simp [h2f, hf]
      ring
    obtain ⟨c2, hc2⟩ := (ratFuncDeriv_eq_zero_iff (b ^ 2 * ellCubic lam)).mp hbf0
    have hb_zero : b = 0 := by
      by_contra hbnz
      have hc2_ne : c2 ≠ 0 := by
        intro hc20
        rw [hc20, map_zero] at hc2
        exact (mul_ne_zero (pow_ne_zero 2 hbnz) (ellCubic_ne_zero lam)) hc2
      -- Since ℂ is algebraically closed, c2 = s^2 for some s : ℂ
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq c2 (n := 2) (by omega)
      apply ellCubic_not_square lam
      refine ⟨RatFunc.C s / b, ?_⟩
      have hsC : RatFunc.C c2 = RatFunc.C s ^ 2 := by rw [← hs, map_pow]
      rw [hsC] at hc2
      field_simp [hbnz]
      linear_combination hc2
    refine ⟨c, ?_⟩
    dsimp only [a, b] at hc hb_zero
    rw [hzc, hc, hb_zero, map_zero, zero_mul, add_zero, ellOf_C]
  · rintro ⟨c, rfl⟩
    exact ellDeriv_algebraMap lam c

-- ----------------------------------------------------------------------------
-- Part 3: Coefficientwise derivation ∂ on RatFunc ℂ and EllFunc lam
-- ----------------------------------------------------------------------------

noncomputable def polyCoeffDerivP (δ : ℂ → ℂ) (p : ℂ[X]) : ℂ[X] :=
  ∑ i ∈ p.support, Polynomial.monomial i (δ (p.coeff i))

lemma polyCoeffDerivP_coeff (δ : ℂ → ℂ) (h0 : δ 0 = 0) (p : ℂ[X]) (n : ℕ) :
    (polyCoeffDerivP δ p).coeff n = δ (p.coeff n) := by
  unfold polyCoeffDerivP
  rw [Polynomial.finsetSum_coeff]
  by_cases hn : n ∈ p.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hbn; simp [Polynomial.coeff_monomial, hbn]
    · intro h; exact absurd hn h
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.notMem_support_iff.mp hn, h0]
    · intro b hb; have hbn : b ≠ n := fun h => hn (h ▸ hb)
      simp [Polynomial.coeff_monomial, hbn]

lemma polyCoeffDerivP_add (δ : ℂ → ℂ) (h0 : δ 0 = 0)
    (hadd : ∀ a b, δ (a + b) = δ a + δ b) (p q : ℂ[X]) :
    polyCoeffDerivP δ (p + q) = polyCoeffDerivP δ p + polyCoeffDerivP δ q := by
  ext n; simp [polyCoeffDerivP_coeff δ h0, hadd]

lemma polyCoeffDerivP_mul (δ : ℂ → ℂ) (h0 : δ 0 = 0)
    (hadd : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = δ a * b + a * δ b) (p q : ℂ[X]) :
    polyCoeffDerivP δ (p * q) = polyCoeffDerivP δ p * q + p * polyCoeffDerivP δ q := by
  have hsum : ∀ (s : Finset (ℕ × ℕ)) (f : (ℕ × ℕ) → ℂ),
      δ (∑ i ∈ s, f i) = ∑ i ∈ s, δ (f i) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp [h0]
    | insert a s ha ih => rw [Finset.sum_insert ha, hadd, ih, Finset.sum_insert ha]
  ext n
  simp only [polyCoeffDerivP_coeff δ h0, Polynomial.coeff_add, Polynomial.coeff_mul]
  rw [hsum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [hmul]

lemma polyCoeffDerivP_C (δ : ℂ → ℂ) (h0 : δ 0 = 0) (c : ℂ) :
    polyCoeffDerivP δ (C c) = C (δ c) := by
  ext n; rcases n with _ | n <;> simp [polyCoeffDerivP_coeff δ h0, h0]

lemma polyCoeffDerivP_X (δ : ℂ → ℂ) (h0 : δ 0 = 0) (h1 : δ 1 = 0) :
    polyCoeffDerivP δ X = 0 := by
  ext n; rcases n with _ | _ | n <;> simp [polyCoeffDerivP_coeff δ h0, Polynomial.coeff_X, h0, h1]

lemma polyCoeffDerivP_derivative (δ : ℂ → ℂ) (h0 : δ 0 = 0)
    (hadd : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = δ a * b + a * δ b) (p : ℂ[X]) :
    Polynomial.derivative (polyCoeffDerivP δ p) = polyCoeffDerivP δ (Polynomial.derivative p) := by
  have hnat : ∀ k : ℕ, δ (k : ℂ) = 0 := by
    intro k; induction k with
    | zero => simpa using h0
    | succ k ih =>
      have h1 : δ 1 = 0 := by have h := hmul 1 1; simp only [mul_one, one_mul] at h; linear_combination -h
      push_cast; rw [hadd, ih, h1, add_zero]
  ext n
  simp only [Polynomial.coeff_derivative, polyCoeffDerivP_coeff δ h0]
  rw [hmul]; have hn := hnat (n + 1); push_cast at hn; rw [hn, mul_zero, add_zero]

noncomputable def ratFuncCoeffDeriv (δ : ℂ → ℂ) (z : RatFunc ℂ) : RatFunc ℂ :=
  (algebraMap ℂ[X] (RatFunc ℂ) (polyCoeffDerivP δ z.num) * algebraMap ℂ[X] (RatFunc ℂ) z.denom -
    algebraMap ℂ[X] (RatFunc ℂ) z.num * algebraMap ℂ[X] (RatFunc ℂ) (polyCoeffDerivP δ z.denom)) /
    (algebraMap ℂ[X] (RatFunc ℂ) z.denom) ^ 2

lemma ratFuncCoeffDeriv_eq (δ : ℂ → ℂ) (h0 : δ 0 = 0)
    (hadd : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = δ a * b + a * δ b)
    (z : RatFunc ℂ) (p q : ℂ[X]) (hq : q ≠ 0)
    (hz : z * algebraMap ℂ[X] (RatFunc ℂ) q = algebraMap ℂ[X] (RatFunc ℂ) p) :
    ratFuncCoeffDeriv δ z =
      (algebraMap ℂ[X] (RatFunc ℂ) (polyCoeffDerivP δ p) * algebraMap ℂ[X] (RatFunc ℂ) q -
        algebraMap ℂ[X] (RatFunc ℂ) p * algebraMap ℂ[X] (RatFunc ℂ) (polyCoeffDerivP δ q)) /
        (algebraMap ℂ[X] (RatFunc ℂ) q) ^ 2 := by
  have hrel : z.num * q = p * z.denom := by
    apply IsFractionRing.injective ℂ[X] (RatFunc ℂ)
    have hnum := ratFunc_num_eq_mul_denom z
    simp only [map_mul, hnum, ← hz]; ring
  have hdrel := congrArg (algebraMap ℂ[X] (RatFunc ℂ)) (congrArg (polyCoeffDerivP δ) hrel)
  simp only [polyCoeffDerivP_mul δ h0 hadd hmul, map_add, map_mul] at hdrel
  have hrel' := congrArg (algebraMap ℂ[X] (RatFunc ℂ)) hrel
  simp only [map_mul] at hrel'
  have hdz : algebraMap ℂ[X] (RatFunc ℂ) z.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr (RatFunc.denom_ne_zero z)
  have hqz : algebraMap ℂ[X] (RatFunc ℂ) q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr hq
  unfold ratFuncCoeffDeriv
  rw [div_eq_div_iff (pow_ne_zero 2 hdz) (pow_ne_zero 2 hqz)]
  linear_combination (algebraMap ℂ[X] (RatFunc ℂ) z.denom * algebraMap ℂ[X] (RatFunc ℂ) q) * hdrel -
    (algebraMap ℂ[X] (RatFunc ℂ) (polyCoeffDerivP δ z.denom) * algebraMap ℂ[X] (RatFunc ℂ) q +
      algebraMap ℂ[X] (RatFunc ℂ) z.denom * algebraMap ℂ[X] (RatFunc ℂ) (polyCoeffDerivP δ q)) * hrel'

lemma ratFuncCoeffDeriv_algebraMap (δ : ℂ → ℂ) (h0 : δ 0 = 0)
    (hadd : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = δ a * b + a * δ b) (p : ℂ[X]) :
    ratFuncCoeffDeriv δ (algebraMap ℂ[X] (RatFunc ℂ) p) =
      algebraMap ℂ[X] (RatFunc ℂ) (polyCoeffDerivP δ p) := by
  have h1 : δ 1 = 0 := by have h := hmul 1 1; simp only [mul_one, one_mul] at h; linear_combination -h
  rw [ratFuncCoeffDeriv_eq δ h0 hadd hmul _ p 1 one_ne_zero (by simp)]
  have hp1 : polyCoeffDerivP δ 1 = 0 := by
    rw [← C_1, polyCoeffDerivP_C δ h0, h1, map_zero]
  simp [hp1]

lemma ratFuncCoeffDeriv_add (δ : ℂ → ℂ) (h0 : δ 0 = 0)
    (hadd : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = δ a * b + a * δ b) (x y : RatFunc ℂ) :
    ratFuncCoeffDeriv δ (x + y) = ratFuncCoeffDeriv δ x + ratFuncCoeffDeriv δ y := by
  have hdx : algebraMap ℂ[X] (RatFunc ℂ) x.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr (RatFunc.denom_ne_zero x)
  have hdy : algebraMap ℂ[X] (RatFunc ℂ) y.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr (RatFunc.denom_ne_zero y)
  have hnx := ratFunc_num_eq_mul_denom x
  have hny := ratFunc_num_eq_mul_denom y
  rw [ratFuncCoeffDeriv_eq δ h0 hadd hmul (x + y) (x.num * y.denom + y.num * x.denom)
    (x.denom * y.denom) (mul_ne_zero (RatFunc.denom_ne_zero x) (RatFunc.denom_ne_zero y))
    (by simp only [map_add, map_mul, hnx, hny]; ring)]
  unfold ratFuncCoeffDeriv
  simp only [polyCoeffDerivP_add δ h0 hadd, polyCoeffDerivP_mul δ h0 hadd hmul, map_add, map_mul]
  field_simp [hdx, hdy]
  ring

lemma ratFuncCoeffDeriv_mul (δ : ℂ → ℂ) (h0 : δ 0 = 0)
    (hadd : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = δ a * b + a * δ b) (x y : RatFunc ℂ) :
    ratFuncCoeffDeriv δ (x * y) = ratFuncCoeffDeriv δ x * y + x * ratFuncCoeffDeriv δ y := by
  have hdx : algebraMap ℂ[X] (RatFunc ℂ) x.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr (RatFunc.denom_ne_zero x)
  have hdy : algebraMap ℂ[X] (RatFunc ℂ) y.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr (RatFunc.denom_ne_zero y)
  have hnx := ratFunc_num_eq_mul_denom x
  have hny := ratFunc_num_eq_mul_denom y
  rw [ratFuncCoeffDeriv_eq δ h0 hadd hmul (x * y) (x.num * y.num)
    (x.denom * y.denom) (mul_ne_zero (RatFunc.denom_ne_zero x) (RatFunc.denom_ne_zero y))
    (by simp only [map_mul, hnx, hny]; ring)]
  have hx : x = algebraMap ℂ[X] (RatFunc ℂ) x.num / algebraMap ℂ[X] (RatFunc ℂ) x.denom :=
    (eq_div_iff hdx).mpr hnx.symm
  have hy : y = algebraMap ℂ[X] (RatFunc ℂ) y.num / algebraMap ℂ[X] (RatFunc ℂ) y.denom :=
    (eq_div_iff hdy).mpr hny.symm
  unfold ratFuncCoeffDeriv
  conv_rhs => arg 1; arg 2; rw [hy]
  conv_rhs => arg 2; arg 1; rw [hx]
  simp only [polyCoeffDerivP_mul δ h0 hadd hmul, map_add, map_mul]
  field_simp [hdx, hdy]
  ring

lemma ratFuncCoeffDeriv_C (δ : ℂ → ℂ) (h0 : δ 0 = 0)
    (hadd : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = δ a * b + a * δ b) (c : ℂ) :
    ratFuncCoeffDeriv δ (RatFunc.C c) = RatFunc.C (δ c) := by
  rw [← RatFunc.algebraMap_C, ratFuncCoeffDeriv_algebraMap δ h0 hadd hmul,
    polyCoeffDerivP_C δ h0, RatFunc.algebraMap_C]

lemma ratFuncCoeffDeriv_X (δ : ℂ → ℂ) (h0 : δ 0 = 0)
    (hadd : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = δ a * b + a * δ b) :
    ratFuncCoeffDeriv δ RatFunc.X = 0 := by
  have h1 : δ 1 = 0 := by have h := hmul 1 1; simp only [mul_one, one_mul] at h; linear_combination -h
  rw [← RatFunc.algebraMap_X, ratFuncCoeffDeriv_algebraMap δ h0 hadd hmul,
    polyCoeffDerivP_X δ h0 h1, map_zero]

lemma ratFuncCoeffDeriv_comm_deriv (δ : ℂ → ℂ) (h0 : δ 0 = 0)
    (hadd : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = δ a * b + a * δ b) (a : RatFunc ℂ) :
    ratFuncDeriv (ratFuncCoeffDeriv δ a) = ratFuncCoeffDeriv δ (ratFuncDeriv a) := by
  have hdiv : ∀ (u v : RatFunc ℂ), v ≠ 0 →
      ratFuncDeriv (u / v) = (ratFuncDeriv u * v - u * ratFuncDeriv v) / v ^ 2 := by
    intro u v hv
    have h := ratFuncDeriv_mul (u / v) v
    rw [div_mul_cancel₀ u hv] at h
    have h2 := congrArg (· * v) h
    field_simp [hv] at h2 ⊢
    linear_combination -h2
  have hdivC : ∀ (u v : RatFunc ℂ), v ≠ 0 →
      ratFuncCoeffDeriv δ (u / v) =
        (ratFuncCoeffDeriv δ u * v - u * ratFuncCoeffDeriv δ v) / v ^ 2 := by
    intro u v hv
    have h := ratFuncCoeffDeriv_mul δ h0 hadd hmul (u / v) v
    rw [div_mul_cancel₀ u hv] at h
    have h2 := congrArg (· * v) h
    field_simp [hv] at h2 ⊢
    linear_combination -h2
  have hsubR : ∀ u v : RatFunc ℂ, ratFuncDeriv (u - v) = ratFuncDeriv u - ratFuncDeriv v := by
    intro u v
    have h := ratFuncDeriv_add (u - v) v
    rw [sub_add_cancel] at h
    linear_combination h.symm
  have hsubC : ∀ u v : RatFunc ℂ,
      ratFuncCoeffDeriv δ (u - v) = ratFuncCoeffDeriv δ u - ratFuncCoeffDeriv δ v := by
    intro u v
    have h := ratFuncCoeffDeriv_add δ h0 hadd hmul (u - v) v
    rw [sub_add_cancel] at h
    linear_combination h.symm
  have hcomm_poly : ∀ p : ℂ[X],
      ratFuncDeriv (ratFuncCoeffDeriv δ (algebraMap ℂ[X] (RatFunc ℂ) p)) =
        ratFuncCoeffDeriv δ (ratFuncDeriv (algebraMap ℂ[X] (RatFunc ℂ) p)) := by
    intro p
    rw [ratFuncCoeffDeriv_algebraMap δ h0 hadd hmul, ratFuncDeriv_algebraMap,
      ratFuncDeriv_algebraMap, ratFuncCoeffDeriv_algebraMap δ h0 hadd hmul,
      polyCoeffDerivP_derivative δ h0 hadd hmul]
  have hdz : algebraMap ℂ[X] (RatFunc ℂ) a.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr (RatFunc.denom_ne_zero a)
  have ha_eq : a = algebraMap ℂ[X] (RatFunc ℂ) a.num / algebraMap ℂ[X] (RatFunc ℂ) a.denom :=
    (eq_div_iff hdz).mpr (ratFunc_num_eq_mul_denom a).symm
  let P := algebraMap ℂ[X] (RatFunc ℂ) a.num
  let Q := algebraMap ℂ[X] (RatFunc ℂ) a.denom
  have hP := hcomm_poly a.num
  have hQ := hcomm_poly a.denom
  conv_lhs => rw [ha_eq, hdivC P Q hdz, hdiv _ _ (pow_ne_zero 2 hdz)]
  conv_rhs => rw [ha_eq, hdiv P Q hdz, hdivC _ _ (pow_ne_zero 2 hdz)]
  rw [hsubR, ratFuncDeriv_mul, ratFuncDeriv_mul, sq, ratFuncDeriv_mul,
    hsubC, ratFuncCoeffDeriv_mul δ h0 hadd hmul, ratFuncCoeffDeriv_mul δ h0 hadd hmul,
    ratFuncCoeffDeriv_mul δ h0 hadd hmul]
  change ((ratFuncDeriv (ratFuncCoeffDeriv δ P) * Q + ratFuncCoeffDeriv δ P * ratFuncDeriv Q -
      (ratFuncDeriv P * ratFuncCoeffDeriv δ Q + P * ratFuncDeriv (ratFuncCoeffDeriv δ Q))) * (Q * Q) -
    (ratFuncCoeffDeriv δ P * Q - P * ratFuncCoeffDeriv δ Q) * (ratFuncDeriv Q * Q + Q * ratFuncDeriv Q)) /
      (Q * Q) ^ 2 =
    ((ratFuncCoeffDeriv δ (ratFuncDeriv P) * Q + ratFuncDeriv P * ratFuncCoeffDeriv δ Q -
      (ratFuncCoeffDeriv δ P * ratFuncDeriv Q + P * ratFuncCoeffDeriv δ (ratFuncDeriv Q))) * (Q * Q) -
    (ratFuncDeriv P * Q - P * ratFuncDeriv Q) * (ratFuncCoeffDeriv δ Q * Q + Q * ratFuncCoeffDeriv δ Q)) /
      (Q * Q) ^ 2
  rw [hP, hQ]
  ring

noncomputable def ellCoeffDeriv (lam : ℂ) (δ : ℂ → ℂ) : EllFunc lam → EllFunc lam :=
  extendDerivToEll lam (ratFuncCoeffDeriv δ)

lemma ellCoeffDeriv_add (lam : ℂ) (δ : ℂ → ℂ) (h0 : δ 0 = 0)
    (hadd : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = δ a * b + a * δ b) (x y : EllFunc lam) :
    ellCoeffDeriv lam δ (x + y) = ellCoeffDeriv lam δ x + ellCoeffDeriv lam δ y :=
  extendDerivToEll_add lam (ratFuncCoeffDeriv δ) (ratFuncCoeffDeriv_add δ h0 hadd hmul) x y

lemma ellCoeffDeriv_mul (lam : ℂ) (δ : ℂ → ℂ) (h0 : δ 0 = 0)
    (hadd : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = δ a * b + a * δ b) (x y : EllFunc lam) :
    ellCoeffDeriv lam δ (x * y) =
      ellCoeffDeriv lam δ x * y + x * ellCoeffDeriv lam δ y :=
  extendDerivToEll_mul lam (ratFuncCoeffDeriv δ)
    (ratFuncCoeffDeriv_add δ h0 hadd hmul) (ratFuncCoeffDeriv_mul δ h0 hadd hmul) x y

lemma ellCoeffDeriv_of (lam : ℂ) (δ : ℂ → ℂ) (h0 : δ 0 = 0)
    (hadd : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = δ a * b + a * δ b) (a : RatFunc ℂ) :
    ellCoeffDeriv lam δ (ellOf lam a) = ellOf lam (ratFuncCoeffDeriv δ a) :=
  extendDerivToEll_of lam (ratFuncCoeffDeriv δ)
    (by rw [← map_zero RatFunc.C, ratFuncCoeffDeriv_C δ h0 hadd hmul, h0, map_zero]) a

lemma ellCoeffDeriv_algebraMap (lam : ℂ) (δ : ℂ → ℂ) (h0 : δ 0 = 0)
    (hadd : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = δ a * b + a * δ b) (c : ℂ) :
    ellCoeffDeriv lam δ (algebraMap ℂ (EllFunc lam) c) =
      algebraMap ℂ (EllFunc lam) (δ c) := by
  rw [← ellOf_C, ellCoeffDeriv_of lam δ h0 hadd hmul, ratFuncCoeffDeriv_C δ h0 hadd hmul, ellOf_C]

lemma ratFuncCoeffDeriv_ellCubic_eq_zero (lam : ℂ) (δ : ℂ → ℂ) (h0 : δ 0 = 0)
    (hadd : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = δ a * b + a * δ b) (hlam : δ lam = 0) :
    ratFuncCoeffDeriv δ (ellCubic lam) = 0 := by
  have h1 : δ 1 = 0 := by have h := hmul 1 1; simp only [mul_one, one_mul] at h; linear_combination -h
  have hsub : ∀ u v : RatFunc ℂ,
      ratFuncCoeffDeriv δ (u - v) = ratFuncCoeffDeriv δ u - ratFuncCoeffDeriv δ v := by
    intro u v
    have h := ratFuncCoeffDeriv_add δ h0 hadd hmul (u - v) v
    rw [sub_add_cancel] at h
    linear_combination h.symm
  unfold ellCubic
  rw [ratFuncCoeffDeriv_mul δ h0 hadd hmul, ratFuncCoeffDeriv_mul δ h0 hadd hmul,
    ratFuncCoeffDeriv_X δ h0 hadd hmul, hsub, hsub,
    ratFuncCoeffDeriv_X δ h0 hadd hmul, ← map_one RatFunc.C,
    ratFuncCoeffDeriv_C δ h0 hadd hmul, ratFuncCoeffDeriv_C δ h0 hadd hmul, h1, hlam]
  simp

lemma ellCoeffDeriv_comm_ellDeriv (lam : ℂ) (δ : ℂ → ℂ) (h0 : δ 0 = 0)
    (hadd : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = δ a * b + a * δ b) (hlam : δ lam = 0) (z : EllFunc lam) :
    ellDeriv lam (ellCoeffDeriv lam δ z) = ellCoeffDeriv lam δ (ellDeriv lam z) := by
  let a := ellCoord0 lam z; let b := ellCoord1 lam z
  have hf0 := ratFuncCoeffDeriv_ellCubic_eq_zero lam δ h0 hadd hmul hlam
  have hzc := ellFunc_eq_coord lam z
  conv_lhs => rw [hzc]
  conv_rhs => rw [hzc]
  unfold ellDeriv ellCoeffDeriv
  rw [extendDerivToEll_coord, extendDerivToEll_coord, hf0, mul_zero, zero_div, add_zero,
    extendDerivToEll_coord, extendDerivToEll_coord, hf0, mul_zero, zero_div, add_zero]
  rw [ratFuncCoeffDeriv_comm_deriv δ h0 hadd hmul a]
  rw [ratFuncCoeffDeriv_add δ h0 hadd hmul]
  rw [ratFuncCoeffDeriv_comm_deriv δ h0 hadd hmul b]
  have hfrac : ratFuncCoeffDeriv δ (b * ratFuncDeriv (ellCubic lam) / (2 * ellCubic lam)) =
      ratFuncCoeffDeriv δ b * ratFuncDeriv (ellCubic lam) / (2 * ellCubic lam) := by
    have h2f : (2 : RatFunc ℂ) * ellCubic lam ≠ 0 := mul_ne_zero two_ne_zero (ellCubic_ne_zero lam)
    have hdivC : ∀ u v : RatFunc ℂ, v ≠ 0 →
        ratFuncCoeffDeriv δ (u / v) =
          (ratFuncCoeffDeriv δ u * v - u * ratFuncCoeffDeriv δ v) / v ^ 2 := by
      intro u v hv
      have h := ratFuncCoeffDeriv_mul δ h0 hadd hmul (u / v) v
      rw [div_mul_cancel₀ u hv] at h
      have h2 := congrArg (· * v) h
      field_simp [hv] at h2 ⊢
      linear_combination -h2
    have h2z : ratFuncCoeffDeriv δ (2 : RatFunc ℂ) = 0 := by
      have h2 : (2 : RatFunc ℂ) = RatFunc.C 2 := (map_ofNat RatFunc.C 2).symm
      rw [h2, ratFuncCoeffDeriv_C δ h0 hadd hmul]
      have h1 : δ 1 = 0 := by have h := hmul 1 1; simp only [mul_one, one_mul] at h; linear_combination -h
      have h2d : δ 2 = 0 := by
        have : (2 : ℂ) = 1 + 1 := by norm_num
        rw [this, hadd, h1, add_zero]
      rw [h2d, map_zero]
    have h2f0 : ratFuncCoeffDeriv δ (2 * ellCubic lam) = 0 := by
      rw [ratFuncCoeffDeriv_mul δ h0 hadd hmul, h2z, hf0, zero_mul, mul_zero, add_zero]
    have hf'0 : ratFuncCoeffDeriv δ (ratFuncDeriv (ellCubic lam)) = 0 := by
      rw [← ratFuncCoeffDeriv_comm_deriv δ h0 hadd hmul, hf0, ratFuncDeriv_zero]
    rw [hdivC _ _ h2f, ratFuncCoeffDeriv_mul δ h0 hadd hmul, hf'0, h2f0, mul_zero, add_zero, mul_zero, sub_zero]
    field_simp [h2f]
  rw [hfrac]

-- ----------------------------------------------------------------------------
-- Part 4: Universal valuation lemma & holomorphic differential constancy
-- ----------------------------------------------------------------------------

/-- Universal lemma: at any discrete valuation `w` of `EllFunc lam` trivial on `ℂˣ` and
satisfying the derivative bounds `(H1)` and `(H2)` with shift `m = w.valZ (ellY lam)`,
the holomorphic differential `(D x / y) * Y_E` is `w`-integral. -/
lemma ell_holomorphic_diff_nonneg (lam μ : ℂ) (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1)
    (w : DVal (EllFunc lam))
    (hwC : ∀ c : ℂ, c ≠ 0 → w.val (algebraMap ℂ (EllFunc lam) c) = (0 : ℤ))
    (m : ℤ) (hm : w.val (ellY lam) = (m : ℤ))
    (hH1 : ∀ u : EllFunc lam, (0 : WithTop ℤ) ≤ w.val u → ((-m : ℤ) : WithTop ℤ) ≤ w.val (ellDeriv lam u))
    (hH2 : ∀ u : EllFunc lam, u ≠ 0 → ellDeriv lam u ≠ 0 →
      w.valZ u - 1 - m ≤ w.valZ (ellDeriv lam u))
    (x y : EllFunc lam)
    (hxy : y ^ 2 = x * (x - 1) * (x - algebraMap ℂ (EllFunc lam) μ))
    (hx_nc : ∀ c : ℂ, x ≠ algebraMap ℂ (EllFunc lam) c) :
    (0 : WithTop ℤ) ≤ w.val ((ellDeriv lam x / y) * ellY lam) := by
  have hy_ne : y ≠ 0 := by
    intro hy0
    rw [hy0, zero_pow two_ne_zero] at hxy
    rcases mul_eq_zero.mp hxy.symm with h1 | h2
    · rcases mul_eq_zero.mp h1 with h0 | h1'
      · exact hx_nc 0 (by simpa using h0)
      · exact hx_nc 1 (by simpa [sub_eq_zero] using h1')
    · exact hx_nc μ (sub_eq_zero.mp h2)
  have hDx_ne : ellDeriv lam x ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := (ellDeriv_eq_zero_iff lam x).mp h0
    exact hx_nc c hc
  have hval_goal : w.val ((ellDeriv lam x / y) * ellY lam) =
      ((w.valZ (ellDeriv lam x) - w.valZ y + m : ℤ) : WithTop ℤ) := by
    rw [w.val_mul, w.val_div hy_ne, hm, w.val_eq_valZ hDx_ne]
    norm_cast
  rw [hval_goal]
  suffices h : w.valZ y ≤ w.valZ (ellDeriv lam x) + m by
    exact_mod_cast (show (0 : ℤ) ≤ w.valZ (ellDeriv lam x) - w.valZ y + m by omega)
  have hx0 : x ≠ 0 := fun h => hx_nc 0 (by simpa using h)
  have hx1 : x - 1 ≠ 0 := fun h => hx_nc 1 (by simpa [sub_eq_zero] using h)
  have hxμ : x - algebraMap ℂ (EllFunc lam) μ ≠ 0 := fun h => hx_nc μ (sub_eq_zero.mp h)
  have hvy_eq : 2 * w.valZ y =
      w.valZ x + w.valZ (x - 1) + w.valZ (x - algebraMap ℂ (EllFunc lam) μ) := by
    have h := congrArg w.val hxy
    rw [w.val_pow, w.val_mul, w.val_mul, w.val_eq_valZ hy_ne, w.val_eq_valZ hx0,
      w.val_eq_valZ hx1, w.val_eq_valZ hxμ] at h
    exact_mod_cast h
  have hval_sub_const : ∀ (c : ℂ), c ≠ 0 → w.valZ x < 0 →
      w.valZ (x - algebraMap ℂ (EllFunc lam) c) = w.valZ x := by
    intro c hc hneg
    have hxc : x - algebraMap ℂ (EllFunc lam) c ≠ 0 := fun h => hx_nc c (sub_eq_zero.mp h)
    have hlt : w.val x < w.val (-(algebraMap ℂ (EllFunc lam) c)) := by
      rw [w.val_neg, hwC c hc, w.val_eq_valZ hx0]; exact_mod_cast hneg
    have heq := w.val_add_eq_left hlt
    rw [← sub_eq_add_neg, w.val_eq_valZ hxc, w.val_eq_valZ hx0] at heq
    exact WithTop.coe_injective heq
  by_cases hneg : w.valZ x < 0
  · -- Case 1: pole of x
    have h1 := hval_sub_const 1 one_ne_zero hneg
    have h2 := hval_sub_const μ hμ0 hneg
    simp only [map_one] at h1
    rw [h1, h2] at hvy_eq
    have hD := hH2 x hx0 hDx_ne
    omega
  · -- x has nonneg valuation
    push Not at hneg
    have hx_nonneg : (0 : WithTop ℤ) ≤ w.val x := by
      rw [w.val_eq_valZ hx0]; exact_mod_cast hneg
    have h1_nonneg : (0 : WithTop ℤ) ≤ w.val (x - 1) := by
      rw [sub_eq_add_neg]
      exact le_trans (le_min hx_nonneg (by rw [w.val_neg, w.val_one]; rfl)) (w.val_add_ge _ _)
    have hμ_nonneg : (0 : WithTop ℤ) ≤ w.val (x - algebraMap ℂ (EllFunc lam) μ) := by
      rw [sub_eq_add_neg]
      exact le_trans (le_min hx_nonneg (by rw [w.val_neg, hwC μ hμ0]; rfl)) (w.val_add_ge _ _)
    have hx1_ge : 0 ≤ w.valZ (x - 1) := by
      rw [w.val_eq_valZ hx1] at h1_nonneg; exact_mod_cast h1_nonneg
    have hxμ_ge : 0 ≤ w.valZ (x - algebraMap ℂ (EllFunc lam) μ) := by
      rw [w.val_eq_valZ hxμ] at hμ_nonneg; exact_mod_cast hμ_nonneg
    by_cases hvy0 : w.valZ y ≤ 0
    · -- Case 2: w.valZ y = 0
      have hD := hH1 x hx_nonneg
      rw [w.val_eq_valZ hDx_ne] at hD
      have hD' : -m ≤ w.valZ (ellDeriv lam x) := by exact_mod_cast hD
      omega
    · -- Case 3: w.valZ y > 0; at most one of x, x-1, x-μ has positive valuation
      have hnotboth : ∀ (a b : ℂ), a ≠ b →
          ¬ (0 < w.valZ (x - algebraMap ℂ (EllFunc lam) a) ∧
             0 < w.valZ (x - algebraMap ℂ (EllFunc lam) b)) := by
        intro a b hab ⟨ha, hb⟩
        have hba : algebraMap ℂ (EllFunc lam) (b - a) =
            (x - algebraMap ℂ (EllFunc lam) a) - (x - algebraMap ℂ (EllFunc lam) b) := by
          rw [map_sub]; ring
        have hpos : (0 : WithTop ℤ) < w.val (algebraMap ℂ (EllFunc lam) (b - a)) := by
          rw [hba, sub_eq_add_neg]
          refine lt_of_lt_of_le ?_ (w.val_add_ge _ _)
          rw [w.val_neg, w.val_eq_valZ (fun h => hx_nc a (sub_eq_zero.mp h)),
            w.val_eq_valZ (fun h => hx_nc b (sub_eq_zero.mp h))]
          exact lt_min (by exact_mod_cast ha) (by exact_mod_cast hb)
        rw [hwC (b - a) (sub_ne_zero.mpr hab.symm)] at hpos
        exact lt_irrefl _ hpos
      have hD_shift : ∀ c : ℂ, ellDeriv lam (x - algebraMap ℂ (EllFunc lam) c) = ellDeriv lam x := by
        intro c; rw [ellDeriv_sub, ellDeriv_algebraMap, sub_zero]
      by_cases hpx : 0 < w.valZ x
      · have h10 : w.valZ (x - 1) = 0 := by
          by_contra hne
          have hpos : 0 < w.valZ (x - 1) := by omega
          exact hnotboth 0 1 zero_ne_one ⟨by simpa using hpx, by simpa using hpos⟩
        have hμ0' : w.valZ (x - algebraMap ℂ (EllFunc lam) μ) = 0 := by
          by_contra hne
          have hpos : 0 < w.valZ (x - algebraMap ℂ (EllFunc lam) μ) := by omega
          exact hnotboth 0 μ hμ0.symm ⟨by simpa using hpx, hpos⟩
        have hD := hH2 x hx0 hDx_ne
        omega
      · by_cases hp1 : 0 < w.valZ (x - 1)
        · have hμ0' : w.valZ (x - algebraMap ℂ (EllFunc lam) μ) = 0 := by
            by_contra hne
            have hpos : 0 < w.valZ (x - algebraMap ℂ (EllFunc lam) μ) := by omega
            exact hnotboth 1 μ hμ1.symm ⟨by simpa using hp1, hpos⟩
          have hD := hH2 (x - 1) hx1 (by rw [← map_one (algebraMap ℂ (EllFunc lam)), hD_shift]; exact hDx_ne)
          rw [← map_one (algebraMap ℂ (EllFunc lam)), hD_shift] at hD
          simp only [map_one] at hD
          omega
        · have hD := hH2 (x - algebraMap ℂ (EllFunc lam) μ) hxμ
            (by rw [hD_shift]; exact hDx_ne)
          rw [hD_shift] at hD
          omega

-- ----------------------------------------------------------------------------
-- Part 5: Finite valuations `linearDVal c` and infinite valuation `inftyDVal`
-- ----------------------------------------------------------------------------

noncomputable def linearDVal (c : ℂ) : DVal (RatFunc ℂ) :=
  irredDVal (Polynomial.irreducible_X_sub_C c)

lemma linearDVal_C (c a : ℂ) (ha : a ≠ 0) :
    (linearDVal c).val (RatFunc.C a) = (0 : ℤ) :=
  irredDVal_C (Polynomial.irreducible_X_sub_C c) ha

lemma linearDVal_X_sub_C (c : ℂ) :
    (linearDVal c).val (RatFunc.X - RatFunc.C c) = (1 : ℤ) := by
  have h : RatFunc.X - RatFunc.C c = algebraMap ℂ[X] (RatFunc ℂ) (X - C c) := by
    simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [h]
  exact irredDVal_self (Polynomial.irreducible_X_sub_C c)

lemma linearDVal_poly_nonneg (c : ℂ) (p : ℂ[X]) :
    (0 : WithTop ℤ) ≤ (linearDVal c).val (algebraMap ℂ[X] (RatFunc ℂ) p) := by
  by_cases hp : p = 0
  · subst hp; simp [DVal.val_zero]
  · rw [linearDVal, irredDVal_algebraMap _ p hp]; exact_mod_cast Nat.zero_le _

lemma linearDVal_poly_deriv_ge (c : ℂ) (p : ℂ[X]) (hp : p ≠ 0) :
    ((irredPolyVal (Polynomial.irreducible_X_sub_C c) p : ℤ) - 1 : WithTop ℤ) ≤
      (linearDVal c).val (algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.derivative p)) := by
  let k := irredPolyVal (Polynomial.irreducible_X_sub_C c) p
  by_cases hk : k = 0
  · dsimp only [k] at hk; rw [hk]; simp only [Nat.cast_zero, zero_sub]
    exact le_trans (by exact_mod_cast (show (-1 : ℤ) ≤ 0 by omega)) (linearDVal_poly_nonneg c _)
  · obtain ⟨⟨q, hq⟩, _⟩ := irredPolyVal_spec (Polynomial.irreducible_X_sub_C c) hp
    have hdvd : (X - C c) ^ (k - 1) ∣ Polynomial.derivative p := by
      have hk1 : irredPolyVal (Polynomial.irreducible_X_sub_C c) p = (k - 1) + 1 := by omega
      rw [hq, Polynomial.derivative_mul, Polynomial.derivative_pow]
      have hX : Polynomial.derivative (X - C c) = 1 := by simp
      rw [hX, mul_one]
      refine dvd_add ?_ ?_
      · exact ⟨(irredPolyVal (Polynomial.irreducible_X_sub_C c) p : ℂ[X]) * q, by rw [Polynomial.C_eq_natCast]; dsimp only [k]; ring⟩
      · refine ⟨(X - C c) * Polynomial.derivative q, ?_⟩
        conv_lhs => rw [hk1, pow_succ]
        ring
    by_cases hdp : Polynomial.derivative p = 0
    · rw [hdp, map_zero, DVal.val_zero]; exact le_top
    · rw [linearDVal, irredDVal_algebraMap _ _ hdp]
      have hge : k - 1 ≤ irredPolyVal (Polynomial.irreducible_X_sub_C c) (Polynomial.derivative p) := by
        obtain ⟨r, hr⟩ := hdvd
        have hr0 : r ≠ 0 := fun h => hdp (by rw [hr, h, mul_zero])
        have hmul := irredPolyVal_mul (Polynomial.irreducible_X_sub_C c)
          (pow_ne_zero (k - 1) (Polynomial.irreducible_X_sub_C c).ne_zero) hr0
        rw [← hr] at hmul
        have hpow : irredPolyVal (Polynomial.irreducible_X_sub_C c) ((X - C c) ^ (k - 1)) = k - 1 := by
          have : ∀ m : ℕ, irredPolyVal (Polynomial.irreducible_X_sub_C c) ((X - C c) ^ m) = m := by
            intro m; induction m with
            | zero => simp [irredPolyVal_one]
            | succ m ih =>
              rw [pow_succ, irredPolyVal_mul _ (pow_ne_zero m (Polynomial.irreducible_X_sub_C c).ne_zero)
                (Polynomial.irreducible_X_sub_C c).ne_zero, ih, irredPolyVal_self]
          exact this (k - 1)
        omega
      exact_mod_cast (show (k : ℤ) - 1 ≤ (irredPolyVal _ (Polynomial.derivative p) : ℤ) by omega)

lemma linearDVal_deriv_nonneg (c : ℂ) (r : RatFunc ℂ) (hr : (0 : WithTop ℤ) ≤ (linearDVal c).val r) :
    (0 : WithTop ℤ) ≤ (linearDVal c).val (ratFuncDeriv r) := by
  have hdz : r.denom ≠ 0 := RatFunc.denom_ne_zero r
  have hdz' : algebraMap ℂ[X] (RatFunc ℂ) r.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr hdz
  have hnum := ratFunc_num_eq_mul_denom r
  by_cases hn : r.num = 0
  · have hr0 : r = 0 := by
      rw [hn, map_zero] at hnum
      exact (mul_eq_zero.mp hnum.symm).resolve_right hdz'
    subst hr0; rw [ratFuncDeriv_zero, DVal.val_zero]; exact le_top
  · have hval_r : (linearDVal c).val r =
        ((irredPolyVal (Polynomial.irreducible_X_sub_C c) r.num : ℤ) -
          (irredPolyVal (Polynomial.irreducible_X_sub_C c) r.denom : ℤ) : WithTop ℤ) := by
      have hr_eq : r = algebraMap ℂ[X] (RatFunc ℂ) r.num / algebraMap ℂ[X] (RatFunc ℂ) r.denom :=
        (eq_div_iff hdz').mpr hnum.symm
      have hvd : (linearDVal c).valZ (algebraMap ℂ[X] (RatFunc ℂ) r.denom) =
          (irredPolyVal (Polynomial.irreducible_X_sub_C c) r.denom : ℤ) :=
        DVal.valZ_of_val (linearDVal c) (irredDVal_algebraMap _ _ hdz)
      conv_lhs => rw [hr_eq]
      rw [(linearDVal c).val_div hdz', hvd, linearDVal, irredDVal_algebraMap _ _ hn]
      exact_mod_cast (by ring :
        (irredPolyVal (Polynomial.irreducible_X_sub_C c) r.num : ℤ) +
          -(irredPolyVal (Polynomial.irreducible_X_sub_C c) r.denom : ℤ) =
        (irredPolyVal (Polynomial.irreducible_X_sub_C c) r.num : ℤ) -
          (irredPolyVal (Polynomial.irreducible_X_sub_C c) r.denom : ℤ))
    have hcop := RatFunc.isCoprime_num_denom r
    have hvd0 : irredPolyVal (Polynomial.irreducible_X_sub_C c) r.denom = 0 := by
      by_contra hpos
      have hdvd_d : (X - C c) ∣ r.denom := by
        obtain ⟨⟨q, hq⟩, _⟩ := irredPolyVal_spec (Polynomial.irreducible_X_sub_C c) hdz
        have h1 : irredPolyVal (Polynomial.irreducible_X_sub_C c) r.denom =
            (irredPolyVal (Polynomial.irreducible_X_sub_C c) r.denom - 1) + 1 := by omega
        exact ⟨(X - C c) ^ (irredPolyVal (Polynomial.irreducible_X_sub_C c) r.denom - 1) * q, by
          conv_lhs => rw [hq, h1, pow_succ]
          ring⟩
      have hge : irredPolyVal (Polynomial.irreducible_X_sub_C c) r.denom ≤
          irredPolyVal (Polynomial.irreducible_X_sub_C c) r.num := by
        rw [hval_r] at hr
        have : (0 : ℤ) ≤ (irredPolyVal (Polynomial.irreducible_X_sub_C c) r.num : ℤ) - (irredPolyVal (Polynomial.irreducible_X_sub_C c) r.denom : ℤ) := by exact_mod_cast hr
        omega
      have hdvd_n : (X - C c) ∣ r.num := by
        obtain ⟨⟨q, hq⟩, _⟩ := irredPolyVal_spec (Polynomial.irreducible_X_sub_C c) hn
        have h1 : irredPolyVal (Polynomial.irreducible_X_sub_C c) r.num =
            (irredPolyVal (Polynomial.irreducible_X_sub_C c) r.num - 1) + 1 := by omega
        exact ⟨(X - C c) ^ (irredPolyVal (Polynomial.irreducible_X_sub_C c) r.num - 1) * q, by
          conv_lhs => rw [hq, h1, pow_succ]
          ring⟩
      have hunit : IsUnit (X - C c) := hcop.isUnit_of_dvd' hdvd_n hdvd_d
      exact (Polynomial.irreducible_X_sub_C c).not_isUnit hunit
    have hvd_val : (linearDVal c).val (algebraMap ℂ[X] (RatFunc ℂ) r.denom) = (0 : ℤ) := by
      rw [linearDVal, irredDVal_algebraMap _ _ hdz, hvd0]; rfl
    unfold ratFuncDeriv
    have hdz' : algebraMap ℂ[X] (RatFunc ℂ) r.denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr hdz
    have hvd2 : (linearDVal c).valZ (algebraMap ℂ[X] (RatFunc ℂ) r.denom ^ 2) = 0 := by
      rw [(linearDVal c).valZ_pow hdz' 2, DVal.valZ_of_val (linearDVal c) hvd_val]; ring
    rw [(linearDVal c).val_div (pow_ne_zero 2 hdz'), hvd2]
    have hnum_ge : (0 : WithTop ℤ) ≤ (linearDVal c).val (algebraMap ℂ[X] (RatFunc ℂ)
        (Polynomial.derivative r.num * r.denom - r.num * Polynomial.derivative r.denom)) :=
      linearDVal_poly_nonneg c _
    simp only [map_sub, map_mul] at hnum_ge
    simpa using hnum_ge

lemma linearDVal_deriv_ge (c : ℂ) (r : RatFunc ℂ) (hr : r ≠ 0) (hdr : ratFuncDeriv r ≠ 0) :
    (linearDVal c).valZ r - 1 ≤ (linearDVal c).valZ (ratFuncDeriv r) := by
  let n := (linearDVal c).valZ r
  let π := RatFunc.X - RatFunc.C c
  have hπ_val : (linearDVal c).val π = (1 : ℤ) := linearDVal_X_sub_C c
  have hπ_ne : π ≠ 0 := fun h => by rw [h, DVal.val_zero] at hπ_val; exact WithTop.top_ne_coe hπ_val
  let u := r * π ^ (-n)
  have hu_val : (linearDVal c).val u = (0 : ℤ) := by
    rw [(linearDVal c).val_mul, (linearDVal c).val_zpow hπ_ne, hπ_val, (linearDVal c).val_eq_valZ hr]
    have : ((n : ℤ) : WithTop ℤ) + ((-n : ℤ) * 1 : ℤ) = ((0 : ℤ) : WithTop ℤ) := by
      exact_mod_cast (by ring : n + -n * 1 = 0)
    simpa [n] using this
  have hdu : (0 : WithTop ℤ) ≤ (linearDVal c).val (ratFuncDeriv u) :=
    linearDVal_deriv_nonneg c u (by rw [hu_val]; rfl)
  have hr_eq : r = π ^ n * u := by
    dsimp only [u]; rw [mul_comm r, ← mul_assoc, ← zpow_add₀ hπ_ne, add_neg_cancel, zpow_zero, one_mul]
  have hπ_deriv : ratFuncDeriv π = 1 := by
    have hsub : ratFuncDeriv (RatFunc.X - RatFunc.C c) = ratFuncDeriv RatFunc.X - ratFuncDeriv (RatFunc.C c) := by
      have h := ratFuncDeriv_add (RatFunc.X - RatFunc.C c) (RatFunc.C c)
      rw [sub_add_cancel] at h; linear_combination h.symm
    rw [hsub, ratFuncDeriv_X, ratFuncDeriv_C, sub_zero]
  have hzpow_deriv : ∀ k : ℤ, ratFuncDeriv (π ^ k) = (k : RatFunc ℂ) * π ^ (k - 1) := by
    have hnat : ∀ m : ℕ, ratFuncDeriv (π ^ m) = (m : RatFunc ℂ) * π ^ ((m : ℤ) - 1) := by
      intro m; induction m with
      | zero => simp [ratFuncDeriv_one]
      | succ m ih =>
        rw [pow_succ, ratFuncDeriv_mul, ih, hπ_deriv, mul_one]
        cases m with
        | zero => simp [ratFuncDeriv_one]
        | succ k =>
          have h1 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
          have h2 : ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) := by omega
          rw [h1, h2, zpow_natCast, zpow_natCast]; push_cast; ring
    intro k; cases k with
    | ofNat m => simpa [zpow_natCast] using hnat m
    | negSucc m =>
      have hinv : π ^ Int.negSucc m = 1 / π ^ (m + 1) := by rw [zpow_negSucc, one_div]
      have hdiv : ratFuncDeriv (1 / π ^ (m + 1)) =
          (ratFuncDeriv 1 * π ^ (m + 1) - 1 * ratFuncDeriv (π ^ (m + 1))) / (π ^ (m + 1)) ^ 2 := by
        have h := ratFuncDeriv_mul (1 / π ^ (m + 1)) (π ^ (m + 1))
        rw [div_mul_cancel₀ 1 (pow_ne_zero _ hπ_ne)] at h
        have h2 := congrArg (· * π ^ (m + 1)) h
        field_simp [hπ_ne] at h2 ⊢
        linear_combination -h2
      rw [hinv, hdiv, ratFuncDeriv_one, zero_mul, zero_sub, one_mul, hnat (m + 1)]
      have h1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      have h2 : Int.negSucc m - 1 = -((m + 2 : ℕ) : ℤ) := by omega
      rw [h1, h2, zpow_natCast, zpow_neg, zpow_natCast, Int.cast_negSucc]
      field_simp [hπ_ne]; push_cast; ring
  have hder : ratFuncDeriv r = (n : RatFunc ℂ) * π ^ (n - 1) * u + π ^ n * ratFuncDeriv u := by
    conv_lhs => rw [hr_eq]
    rw [ratFuncDeriv_mul, hzpow_deriv]
  have h1 : ((n - 1 : ℤ) : WithTop ℤ) ≤ (linearDVal c).val ((n : RatFunc ℂ) * π ^ (n - 1) * u) := by
    by_cases hn0 : (n : RatFunc ℂ) = 0
    · rw [hn0, zero_mul, zero_mul, DVal.val_zero]; exact le_top
    · have hnC : (n : RatFunc ℂ) = RatFunc.C (n : ℂ) := by simp
      have hnC_ne : (n : ℂ) ≠ 0 := fun h => hn0 (by rw [hnC, h, map_zero])
      rw [(linearDVal c).val_mul, (linearDVal c).val_mul, hnC, linearDVal_C c (n : ℂ) hnC_ne,
        (linearDVal c).val_zpow hπ_ne, hπ_val, hu_val]
      exact_mod_cast (by omega : n - 1 ≤ 0 + (n - 1) * 1 + 0)
  have h2 : ((n - 1 : ℤ) : WithTop ℤ) ≤ (linearDVal c).val (π ^ n * ratFuncDeriv u) := by
    rw [(linearDVal c).val_mul, (linearDVal c).val_zpow hπ_ne, hπ_val]
    have hle1 : ((n - 1 : ℤ) : WithTop ℤ) ≤ ((n * 1 : ℤ) : WithTop ℤ) + (0 : WithTop ℤ) := by
      exact_mod_cast (by omega : n - 1 ≤ n * 1 + 0)
    exact le_trans hle1 (add_le_add_right hdu _)
  have htot := le_trans (le_min h1 h2) ((linearDVal c).val_add_ge _ _)
  rw [← hder, (linearDVal c).val_eq_valZ hdr] at htot
  exact_mod_cast htot

/-- The valuation at `∞` on `RatFunc ℂ`: `v_∞(p / q) = deg q - deg p`. -/
noncomputable def inftyDVal : DVal (RatFunc ℂ) where
  val r := if r = 0 then ⊤ else ((r.denom.natDegree : ℤ) - (r.num.natDegree : ℤ) : ℤ)
  val_zero := by simp
  val_eq_top := fun r => by by_cases hr : r = 0 <;> simp [hr]
  val_mul := fun x y => by
    by_cases hx : x = 0
    · subst hx; simp
    by_cases hy : y = 0
    · subst hy; simp
    have hxy : x * y ≠ 0 := mul_ne_zero hx hy
    simp only [hx, hy, hxy, ↓reduceIte]
    have hrel : (x * y).num * (x.denom * y.denom) = (x.num * y.num) * (x * y).denom := by
      apply IsFractionRing.injective ℂ[X] (RatFunc ℂ)
      have h1 := ratFunc_num_eq_mul_denom (x * y)
      have h2 := ratFunc_num_eq_mul_denom x
      have h3 := ratFunc_num_eq_mul_denom y
      simp only [map_mul, h1, h2, h3]; ring
    have hxn : x.num ≠ 0 := fun h => hx (by
      have := ratFunc_num_eq_mul_denom x; rw [h, map_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_right
        ((map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr (RatFunc.denom_ne_zero x)))
    have hyn : y.num ≠ 0 := fun h => hy (by
      have := ratFunc_num_eq_mul_denom y; rw [h, map_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_right
        ((map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr (RatFunc.denom_ne_zero y)))
    have hxyn : (x * y).num ≠ 0 := fun h => hxy (by
      have := ratFunc_num_eq_mul_denom (x * y); rw [h, map_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_right
        ((map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr (RatFunc.denom_ne_zero (x * y))))
    have hdeg := congrArg Polynomial.natDegree hrel
    rw [Polynomial.natDegree_mul hxyn (mul_ne_zero (RatFunc.denom_ne_zero x) (RatFunc.denom_ne_zero y)),
      Polynomial.natDegree_mul (RatFunc.denom_ne_zero x) (RatFunc.denom_ne_zero y),
      Polynomial.natDegree_mul (mul_ne_zero hxn hyn) (RatFunc.denom_ne_zero (x * y)),
      Polynomial.natDegree_mul hxn hyn] at hdeg
    exact_mod_cast (by omega :
      ((x * y).denom.natDegree : ℤ) - ((x * y).num.natDegree : ℤ) =
        ((x.denom.natDegree : ℤ) - (x.num.natDegree : ℤ)) +
        ((y.denom.natDegree : ℤ) - (y.num.natDegree : ℤ)))
  val_add_ge := fun x y => by
    by_cases hx : x = 0
    · subst hx; simp
    by_cases hy : y = 0
    · subst hy; simp
    by_cases hxy : x + y = 0
    · rw [hxy]; simp
    simp only [hx, hy, hxy, ↓reduceIte]
    have hrel : (x + y).num * (x.denom * y.denom) = (x.num * y.denom + y.num * x.denom) * (x + y).denom := by
      apply IsFractionRing.injective ℂ[X] (RatFunc ℂ)
      have h1 := ratFunc_num_eq_mul_denom (x + y)
      have h2 := ratFunc_num_eq_mul_denom x
      have h3 := ratFunc_num_eq_mul_denom y
      simp only [map_add, map_mul, h1, h2, h3]; ring
    have hxn : x.num ≠ 0 := fun h => hx (by
      have := ratFunc_num_eq_mul_denom x; rw [h, map_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_right
        ((map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr (RatFunc.denom_ne_zero x)))
    have hyn : y.num ≠ 0 := fun h => hy (by
      have := ratFunc_num_eq_mul_denom y; rw [h, map_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_right
        ((map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr (RatFunc.denom_ne_zero y)))
    have hxyn : (x + y).num ≠ 0 := fun h => hxy (by
      have := ratFunc_num_eq_mul_denom (x + y); rw [h, map_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_right
        ((map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr (RatFunc.denom_ne_zero (x + y))))
    have hsum_ne : x.num * y.denom + y.num * x.denom ≠ 0 := fun h => by
      rw [h, zero_mul] at hrel
      exact (mul_ne_zero hxyn (mul_ne_zero (RatFunc.denom_ne_zero x) (RatFunc.denom_ne_zero y))) hrel
    have hdeg := congrArg Polynomial.natDegree hrel
    rw [Polynomial.natDegree_mul hxyn (mul_ne_zero (RatFunc.denom_ne_zero x) (RatFunc.denom_ne_zero y)),
      Polynomial.natDegree_mul (RatFunc.denom_ne_zero x) (RatFunc.denom_ne_zero y),
      Polynomial.natDegree_mul hsum_ne (RatFunc.denom_ne_zero (x + y))] at hdeg
    have hle := Polynomial.natDegree_add_le (x.num * y.denom) (y.num * x.denom)
    rw [Polynomial.natDegree_mul hxn (RatFunc.denom_ne_zero y),
      Polynomial.natDegree_mul hyn (RatFunc.denom_ne_zero x)] at hle
    exact_mod_cast (by omega :
      min ((x.denom.natDegree : ℤ) - (x.num.natDegree : ℤ))
          ((y.denom.natDegree : ℤ) - (y.num.natDegree : ℤ)) ≤
        ((x + y).denom.natDegree : ℤ) - ((x + y).num.natDegree : ℤ))
  exists_one := ⟨(RatFunc.X)⁻¹, by
    have hX : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
    have hinv : (RatFunc.X : RatFunc ℂ)⁻¹ ≠ 0 := inv_ne_zero hX
    simp only [hinv, ↓reduceIte]
    have hrel : (RatFunc.X⁻¹ : RatFunc ℂ).num * X = 1 * (RatFunc.X⁻¹ : RatFunc ℂ).denom := by
      apply IsFractionRing.injective ℂ[X] (RatFunc ℂ)
      have h1 := ratFunc_num_eq_mul_denom (RatFunc.X⁻¹ : RatFunc ℂ)
      simp only [map_mul, map_one, RatFunc.algebraMap_X, h1]
      rw [mul_assoc, mul_comm (algebraMap _ _ _), ← mul_assoc, inv_mul_cancel₀ hX, one_mul]
    have hn : (RatFunc.X⁻¹ : RatFunc ℂ).num ≠ 0 := fun h => hinv (by
      have := ratFunc_num_eq_mul_denom (RatFunc.X⁻¹ : RatFunc ℂ); rw [h, map_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_right
        ((map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr (RatFunc.denom_ne_zero _)))
    have hdeg := congrArg Polynomial.natDegree hrel
    rw [Polynomial.natDegree_mul hn Polynomial.X_ne_zero, Polynomial.natDegree_X, one_mul] at hdeg
    exact_mod_cast (by omega :
      ((RatFunc.X⁻¹ : RatFunc ℂ).denom.natDegree : ℤ) - ((RatFunc.X⁻¹ : RatFunc ℂ).num.natDegree : ℤ) = 1)⟩

lemma inftyDVal_algebraMap (p : ℂ[X]) (hp : p ≠ 0) :
    inftyDVal.val (algebraMap ℂ[X] (RatFunc ℂ) p) = (-(p.natDegree : ℤ) : ℤ) := by
  have hp' : algebraMap ℂ[X] (RatFunc ℂ) p ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr hp
  show (if algebraMap ℂ[X] (RatFunc ℂ) p = 0 then ⊤ else _) = _
  simp only [hp', ↓reduceIte]
  have hrel : (algebraMap ℂ[X] (RatFunc ℂ) p).num = p * (algebraMap ℂ[X] (RatFunc ℂ) p).denom := by
    apply IsFractionRing.injective ℂ[X] (RatFunc ℂ)
    rw [ratFunc_num_eq_mul_denom, map_mul]
  have hdeg := congrArg Polynomial.natDegree hrel
  rw [Polynomial.natDegree_mul hp (RatFunc.denom_ne_zero _)] at hdeg
  exact_mod_cast (by omega :
    ((algebraMap ℂ[X] (RatFunc ℂ) p).denom.natDegree : ℤ) -
      ((algebraMap ℂ[X] (RatFunc ℂ) p).num.natDegree : ℤ) = -(p.natDegree : ℤ))

lemma inftyDVal_C (c : ℂ) (hc : c ≠ 0) : inftyDVal.val (RatFunc.C c) = (0 : ℤ) := by
  rw [← RatFunc.algebraMap_C, inftyDVal_algebraMap (C c) (Polynomial.C_ne_zero.mpr hc)]
  simp

lemma inftyDVal_deriv_ge (r : RatFunc ℂ) (hr : r ≠ 0) (hdr : ratFuncDeriv r ≠ 0) :
    inftyDVal.valZ r + 1 ≤ inftyDVal.valZ (ratFuncDeriv r) := by
  have hdz : r.denom ≠ 0 := RatFunc.denom_ne_zero r
  have hdz' : algebraMap ℂ[X] (RatFunc ℂ) r.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr hdz
  have hn : r.num ≠ 0 := fun h => hr (by
    have := ratFunc_num_eq_mul_denom r; rw [h, map_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_right hdz')
  have hnum_ne : Polynomial.derivative r.num * r.denom - r.num * Polynomial.derivative r.denom ≠ 0 := by
    intro h0
    apply hdr
    unfold ratFuncDeriv
    have h0' := congrArg (algebraMap ℂ[X] (RatFunc ℂ)) h0
    simp only [map_sub, map_mul, map_zero] at h0'
    rw [h0', zero_div]
  have hdeg_le : (Polynomial.derivative r.num * r.denom - r.num * Polynomial.derivative r.denom).natDegree + 1 ≤
      r.num.natDegree + r.denom.natDegree := by
    refine le_trans (Nat.add_le_add_right (Polynomial.natDegree_sub_le _ _) 1) ?_
    rw [← max_add_add_right]
    apply max_le
    · by_cases h1 : Polynomial.derivative r.num = 0
      · simp [h1]
        have hpos : 0 < r.num.natDegree + r.denom.natDegree := by
          by_contra h0
          have hn0 : r.num.natDegree = 0 := by omega
          have hd0 : r.denom.natDegree = 0 := by omega
          exact hnum_ne (by rw [Polynomial.derivative_eq_zero.mpr hn0, Polynomial.derivative_eq_zero.mpr hd0]; simp)
        omega
      · rw [Polynomial.natDegree_mul h1 hdz]
        have hlt := Polynomial.natDegree_derivative_lt (fun h0 => h1 (Polynomial.derivative_eq_zero.mpr h0))
        omega
    · by_cases h2 : Polynomial.derivative r.denom = 0
      · simp [h2]
        have hpos : 0 < r.num.natDegree + r.denom.natDegree := by
          by_contra h0
          have hn0 : r.num.natDegree = 0 := by omega
          have hd0 : r.denom.natDegree = 0 := by omega
          exact hnum_ne (by rw [Polynomial.derivative_eq_zero.mpr hn0, Polynomial.derivative_eq_zero.mpr hd0]; simp)
        omega
      · rw [Polynomial.natDegree_mul hn h2]
        have hlt := Polynomial.natDegree_derivative_lt (fun h0 => h2 (Polynomial.derivative_eq_zero.mpr h0))
        omega
  have hval_dr : inftyDVal.val (ratFuncDeriv r) =
      (((2 * r.denom.natDegree : ℤ) -
        ((Polynomial.derivative r.num * r.denom - r.num * Polynomial.derivative r.denom).natDegree : ℤ)) : ℤ) := by
    unfold ratFuncDeriv
    have hdz2 : inftyDVal.valZ (algebraMap ℂ[X] (RatFunc ℂ) r.denom ^ 2) = -(2 * (r.denom.natDegree : ℤ)) := by
      rw [inftyDVal.valZ_pow hdz' 2, DVal.valZ_of_val inftyDVal (inftyDVal_algebraMap _ hdz)]; ring
    rw [inftyDVal.val_div (pow_ne_zero 2 hdz'), hdz2]
    have hmap : algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.derivative r.num) * algebraMap ℂ[X] (RatFunc ℂ) r.denom -
        algebraMap ℂ[X] (RatFunc ℂ) r.num * algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.derivative r.denom) =
        algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.derivative r.num * r.denom - r.num * Polynomial.derivative r.denom) := by
      simp [map_sub, map_mul]
    rw [hmap, inftyDVal_algebraMap _ hnum_ne]
    exact_mod_cast (by ring :
      -((Polynomial.derivative r.num * r.denom - r.num * Polynomial.derivative r.denom).natDegree : ℤ) +
        -(-(2 * (r.denom.natDegree : ℤ))) =
        2 * (r.denom.natDegree : ℤ) -
        ((Polynomial.derivative r.num * r.denom - r.num * Polynomial.derivative r.denom).natDegree : ℤ))
  have hval_r : inftyDVal.val r = ((r.denom.natDegree : ℤ) - (r.num.natDegree : ℤ) : ℤ) := by
    show (if r = 0 then ⊤ else _) = _; simp [hr]
  rw [inftyDVal.val_eq_valZ hdr] at hval_dr
  rw [inftyDVal.val_eq_valZ hr] at hval_r
  have h1 : inftyDVal.valZ (ratFuncDeriv r) =
      2 * (r.denom.natDegree : ℤ) -
      ((Polynomial.derivative r.num * r.denom - r.num * Polynomial.derivative r.denom).natDegree : ℤ) :=
    WithTop.coe_injective hval_dr
  have h2 : inftyDVal.valZ r = (r.denom.natDegree : ℤ) - (r.num.natDegree : ℤ) :=
    WithTop.coe_injective hval_r
  omega

lemma inftyDVal_deriv_nonneg (r : RatFunc ℂ) (hr : (0 : WithTop ℤ) ≤ inftyDVal.val r) :
    (2 : WithTop ℤ) ≤ inftyDVal.val (ratFuncDeriv r) := by
  by_cases hdr : ratFuncDeriv r = 0
  · rw [hdr, DVal.val_zero]; exact le_top
  have hr0 : r ≠ 0 := fun h => hdr (by rw [h, ratFuncDeriv_zero])
  have hdz : r.denom ≠ 0 := RatFunc.denom_ne_zero r
  have hdz' : algebraMap ℂ[X] (RatFunc ℂ) r.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr hdz
  have hval_r : inftyDVal.val r = ((r.denom.natDegree : ℤ) - (r.num.natDegree : ℤ) : ℤ) := by
    show (if r = 0 then ⊤ else _) = _; simp [hr0]
  rw [hval_r] at hr
  have hdeg_le : r.num.natDegree ≤ r.denom.natDegree := by
    have : (0 : ℤ) ≤ (r.denom.natDegree : ℤ) - (r.num.natDegree : ℤ) := by exact_mod_cast hr
    omega
  -- If deg(num) < deg(denom), then valZ r ≥ 1, so valZ (deriv r) ≥ valZ r + 1 ≥ 2!
  by_cases hlt : r.num.natDegree < r.denom.natDegree
  · have h1 := inftyDVal_deriv_ge r hr0 hdr
    rw [inftyDVal.val_eq_valZ hr0] at hval_r
    have h2 : inftyDVal.valZ r = (r.denom.natDegree : ℤ) - (r.num.natDegree : ℤ) :=
      WithTop.coe_injective hval_r
    rw [inftyDVal.val_eq_valZ hdr]
    exact WithTop.coe_le_coe.mpr (by omega : (2 : ℤ) ≤ inftyDVal.valZ (ratFuncDeriv r))
  · -- deg(num) = deg(denom): subtract leading ratio c so deg(num - c * denom) < deg(denom)!
    have heq : r.num.natDegree = r.denom.natDegree := by omega
    let c : ℂ := r.num.leadingCoeff / r.denom.leadingCoeff
    let r₁ := r - RatFunc.C c
    have hdr₁ : ratFuncDeriv r₁ = ratFuncDeriv r := by
      have h := ratFuncDeriv_add r₁ (RatFunc.C c)
      rw [sub_add_cancel, ratFuncDeriv_C, add_zero] at h
      exact h.symm
    have hr₁_ne : r₁ ≠ 0 := fun h => hdr (by rw [← hdr₁, h, ratFuncDeriv_zero])
    have hr₁_val : (1 : WithTop ℤ) ≤ inftyDVal.val r₁ := by
      have hr₁_eq : r₁ = algebraMap ℂ[X] (RatFunc ℂ) (r.num - C c * r.denom) /
          algebraMap ℂ[X] (RatFunc ℂ) r.denom := by
        dsimp only [r₁]
        have hr_eq : r = algebraMap ℂ[X] (RatFunc ℂ) r.num / algebraMap ℂ[X] (RatFunc ℂ) r.denom :=
          (eq_div_iff hdz').mpr (ratFunc_num_eq_mul_denom r).symm
        conv_lhs => rw [hr_eq]
        rw [← RatFunc.algebraMap_C, map_sub, map_mul, sub_div, mul_div_cancel_right₀ _ hdz']
      have hnum1_ne : r.num - C c * r.denom ≠ 0 := fun h => hr₁_ne (by rw [hr₁_eq, h, map_zero, zero_div])
      have hvd : inftyDVal.valZ (algebraMap ℂ[X] (RatFunc ℂ) r.denom) = -(r.denom.natDegree : ℤ) :=
        DVal.valZ_of_val inftyDVal (inftyDVal_algebraMap _ hdz)
      rw [hr₁_eq, inftyDVal.val_div hdz', inftyDVal_algebraMap _ hnum1_ne, hvd]
      have hdeg1 : (r.num - C c * r.denom).natDegree < r.denom.natDegree := by
        have hpos : 0 < r.denom.natDegree := by
          by_contra h0
          have hd0 : r.denom.natDegree = 0 := by omega
          have hn0 : r.num.natDegree = 0 := by omega
          apply hnum1_ne
          let a0 := r.num.coeff 0; let b0 := r.denom.coeff 0
          have hnC : r.num = C a0 := Polynomial.eq_C_of_natDegree_eq_zero hn0
          have hdC : r.denom = C b0 := Polynomial.eq_C_of_natDegree_eq_zero hd0
          have hdc : b0 ≠ 0 := fun h => hdz (by rw [hdC, h, map_zero])
          have hlc1 : r.num.leadingCoeff = a0 := by rw [hnC, Polynomial.leadingCoeff_C]
          have hlc2 : r.denom.leadingCoeff = b0 := by rw [hdC, Polynomial.leadingCoeff_C]
          dsimp only [c]
          rw [hlc1, hlc2, hnC, hdC, ← map_mul, div_mul_cancel₀ _ hdc, sub_self]
        apply lt_of_le_of_ne
        · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by omega) ?_)
          exact le_trans Polynomial.natDegree_mul_le (by simp)
        · intro heq1
          have h0 : (r.num - C c * r.denom).coeff r.denom.natDegree = 0 := by
            rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
            have h1 : r.num.coeff r.denom.natDegree = r.num.leadingCoeff := by
              rw [← heq, Polynomial.coeff_natDegree]
            have h2 : r.denom.coeff r.denom.natDegree = r.denom.leadingCoeff := Polynomial.coeff_natDegree
            rw [h1, h2]
            have hlc : r.denom.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hdz
            simp [c, div_mul_cancel₀ _ hlc]
          have hne0 : (r.num - C c * r.denom).coeff (r.num - C c * r.denom).natDegree ≠ 0 :=
            Polynomial.leadingCoeff_ne_zero.mpr hnum1_ne
          rw [heq1] at hne0
          exact hne0 h0
      exact WithTop.coe_le_coe.mpr (by omega : (1 : ℤ) ≤ -((r.num - C c * r.denom).natDegree : ℤ) + -(-(r.denom.natDegree : ℤ)))
    have h1 := inftyDVal_deriv_ge r₁ hr₁_ne (by rwa [hdr₁])
    rw [hdr₁] at h1
    rw [inftyDVal.val_eq_valZ hr₁_ne] at hr₁_val
    have h2 : 1 ≤ inftyDVal.valZ r₁ := by exact_mod_cast hr₁_val
    rw [inftyDVal.val_eq_valZ hdr]
    exact WithTop.coe_le_coe.mpr (by omega : (2 : ℤ) ≤ inftyDVal.valZ (ratFuncDeriv r))

-- ----------------------------------------------------------------------------
-- Part 6: Ramified valuation on EllFunc lam (covers c ∈ {0, 1, λ} AND ∞!)
-- ----------------------------------------------------------------------------

/-- Doubling on `WithTop ℤ` without triggering `WithTop` ring/mul elaboration. -/
def mul2WT : WithTop ℤ → WithTop ℤ
  | ⊤ => ⊤
  | (n : ℤ) => ((2 * n : ℤ) : WithTop ℤ)

@[simp] lemma mul2WT_top : mul2WT ⊤ = ⊤ := rfl
@[simp] lemma mul2WT_coe (n : ℤ) : mul2WT (n : WithTop ℤ) = ((2 * n : ℤ) : WithTop ℤ) := rfl

lemma mul2WT_add (x y : WithTop ℤ) : mul2WT (x + y) = mul2WT x + mul2WT y := by
  cases x with
  | top => cases y <;> rfl
  | coe a =>
    cases y with
    | top => rfl
    | coe b =>
      change (((2 * (a + b) : ℤ) : WithTop ℤ)) = ((2 * a : ℤ) : WithTop ℤ) + ((2 * b : ℤ) : WithTop ℤ)
      rw [← WithTop.coe_add]; exact congrArg ((↑) : ℤ → WithTop ℤ) (by ring)

lemma mul2WT_le_iff {x y : WithTop ℤ} : mul2WT x ≤ mul2WT y ↔ x ≤ y := by
  cases x with
  | top =>
    cases y with
    | top => simp
    | coe b => simp only [mul2WT_top, mul2WT_coe, top_le_iff, WithTop.coe_ne_top]
  | coe a =>
    cases y with
    | top => simp only [mul2WT_top, mul2WT_coe, le_top]
    | coe b => simp only [mul2WT_coe, WithTop.coe_le_coe]; omega

lemma mul2WT_lt_iff {x y : WithTop ℤ} : mul2WT x < mul2WT y ↔ x < y := by
  cases x with
  | top =>
    cases y with
    | top => simp
    | coe b => simp only [mul2WT_top, mul2WT_coe, not_top_lt]
  | coe a =>
    cases y with
    | top => simp only [mul2WT_top, mul2WT_coe, WithTop.coe_lt_top]
    | coe b => simp only [mul2WT_coe, WithTop.coe_lt_coe]; omega

lemma withTop_min_add_right (a b s : WithTop ℤ) : min (a + s) (b + s) = min a b + s := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (add_le_add_left h s)]
  · rw [min_eq_right h, min_eq_right (add_le_add_left h s)]

lemma withTop_add_lt_add {a b c d : WithTop ℤ} (h1 : a < b) (h2 : c < d) : a + c < b + d := by
  cases a with
  | top => exact absurd h1 not_top_lt
  | coe za =>
    cases c with
    | top => exact absurd h2 not_top_lt
    | coe zc =>
      cases b with
      | top => rw [WithTop.top_add]; exact WithTop.coe_lt_top _
      | coe zb =>
        cases d with
        | top => rw [WithTop.add_top]; exact WithTop.coe_lt_top _
        | coe zd =>
          simp only [← WithTop.coe_add, WithTop.coe_lt_coe] at h1 h2 ⊢; omega

lemma mul2WT_min (x y : WithTop ℤ) : mul2WT (min x y) = min (mul2WT x) (mul2WT y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (mul2WT_le_iff.mpr h)]
  · rw [min_eq_right h, min_eq_right (mul2WT_le_iff.mpr h)]

/-- Ramified discrete valuation on `EllFunc lam` extending `v : DVal (RatFunc ℂ)` whenever
`v.val (ellCubic lam) = 2 * k + 1` (odd). Valuation of `a + b Y_E` is
`min (mul2WT (v.val a), mul2WT (v.val b) + (2 * k + 1))`. -/
noncomputable def ramifiedEllDVal (lam : ℂ) (v : DVal (RatFunc ℂ)) (k : ℤ)
    (hf : v.val (ellCubic lam) = (2 * k + 1 : ℤ)) : DVal (EllFunc lam) := by
  let s : WithTop ℤ := ((2 * k + 1 : ℤ) : WithTop ℤ)
  let wval : EllFunc lam → WithTop ℤ := fun z =>
    min (mul2WT (v.val (ellCoord0 lam z))) (mul2WT (v.val (ellCoord1 lam z)) + s)
  have hwval_coord : ∀ a b : RatFunc ℂ,
      wval (ellOf lam a + ellOf lam b * ellY lam) =
        min (mul2WT (v.val a)) (mul2WT (v.val b) + s) := by
    intro a b
    dsimp only [wval]
    have ⟨h0, h1⟩ := ellCoord_eq (z := ellOf lam a + ellOf lam b * ellY lam) rfl
    rw [h0, h1]
  have hodd : ∀ a b : RatFunc ℂ, a ≠ 0 ∨ b ≠ 0 →
      mul2WT (v.val a) ≠ mul2WT (v.val b) + s := by
    intro a b hab
    cases ha : v.val a with
    | top =>
      have ha0 : a = 0 := (v.val_eq_top a).mp ha
      have hb0 : b ≠ 0 := hab.resolve_left (not_not.mpr ha0)
      rw [v.val_eq_valZ hb0, mul2WT_top, mul2WT_coe]
      dsimp only [s]; rw [← WithTop.coe_add]; exact WithTop.top_ne_coe
    | coe za =>
      cases hb : v.val b with
      | top =>
        rw [mul2WT_top, WithTop.top_add, mul2WT_coe]; exact WithTop.coe_ne_top
      | coe zb =>
        rw [mul2WT_coe, mul2WT_coe]
        dsimp only [s]; rw [← WithTop.coe_add]
        intro h; have := WithTop.coe_injective h; omega
  refine
    { val := wval
      val_zero := by
        have h : (0 : EllFunc lam) = ellOf lam 0 + ellOf lam 0 * ellY lam := by simp
        rw [h, hwval_coord, v.val_zero, mul2WT_top, WithTop.top_add, min_self]
      val_eq_top := fun z => by
        constructor
        · intro hz
          rw [ellFunc_eq_coord lam z, hwval_coord, min_eq_top] at hz
          have ha : ellCoord0 lam z = 0 := by
            have h1 := hz.1
            cases hv : v.val (ellCoord0 lam z) with
            | top => exact (v.val_eq_top _).mp hv
            | coe n => rw [hv, mul2WT_coe] at h1; exact absurd h1 WithTop.coe_ne_top
          have hb : ellCoord1 lam z = 0 := by
            have h2 := hz.2
            cases hv : v.val (ellCoord1 lam z) with
            | top => exact (v.val_eq_top _).mp hv
            | coe n => rw [hv, mul2WT_coe] at h2; dsimp only [s] at h2; rw [← WithTop.coe_add] at h2; exact absurd h2 WithTop.coe_ne_top
          rw [ellFunc_eq_coord lam z, ha, hb]; simp
        · rintro rfl
          have h : (0 : EllFunc lam) = ellOf lam 0 + ellOf lam 0 * ellY lam := by simp
          rw [h, hwval_coord, v.val_zero, mul2WT_top, WithTop.top_add, min_self]
      val_mul := fun x y => by
        let a₁ := ellCoord0 lam x; let b₁ := ellCoord1 lam x
        let a₂ := ellCoord0 lam y; let b₂ := ellCoord1 lam y
        by_cases hx : x = 0
        · subst hx
          have h0 : a₁ = 0 ∧ b₁ = 0 := ellFunc_coord_unique lam (by simpa [a₁, b₁] using (ellFunc_eq_coord lam 0).symm)
          rw [zero_mul]
          have hz : (0 : EllFunc lam) = ellOf lam 0 + ellOf lam 0 * ellY lam := by simp
          rw [hz, hwval_coord, v.val_zero, mul2WT_top, WithTop.top_add, min_self]
          exact (WithTop.top_add _).symm
        by_cases hy : y = 0
        · subst hy
          rw [mul_zero]
          have hz : (0 : EllFunc lam) = ellOf lam 0 + ellOf lam 0 * ellY lam := by simp
          rw [hz, hwval_coord, v.val_zero, mul2WT_top, WithTop.top_add, min_self]
          exact (WithTop.add_top _).symm
        have hprod : x * y =
            ellOf lam (a₁ * a₂ + b₁ * b₂ * ellCubic lam) +
              ellOf lam (a₁ * b₂ + b₁ * a₂) * ellY lam := by
          conv_lhs => rw [ellFunc_eq_coord lam x, ellFunc_eq_coord lam y]
          simp only [map_add, map_mul]
          linear_combination (ellOf lam b₁ * ellOf lam b₂) * ellY_sq lam
        rw [hprod, hwval_coord]
        conv_rhs => rw [ellFunc_eq_coord lam x, ellFunc_eq_coord lam y, hwval_coord, hwval_coord]
        let A₁ := mul2WT (v.val a₁); let B₁ := mul2WT (v.val b₁) + s
        let A₂ := mul2WT (v.val a₂); let B₂ := mul2WT (v.val b₂) + s
        have hne1 : A₁ ≠ B₁ := hodd a₁ b₁ (by
          by_contra h; push Not at h; apply hx
          have hx' := ellFunc_eq_coord lam x; change x = ellOf lam a₁ + ellOf lam b₁ * ellY lam at hx'
          rw [hx', h.1, h.2]; simp)
        have hne2 : A₂ ≠ B₂ := hodd a₂ b₂ (by
          by_contra h; push Not at h; apply hy
          have hy' := ellFunc_eq_coord lam y; change y = ellOf lam a₂ + ellOf lam b₂ * ellY lam at hy'
          rw [hy', h.1, h.2]; simp)
        have h2mul : ∀ u w : RatFunc ℂ, mul2WT (v.val (u * w)) = mul2WT (v.val u) + mul2WT (v.val w) := by
          intro u w; rw [v.val_mul, mul2WT_add]
        have h2f : mul2WT (v.val (b₁ * b₂ * ellCubic lam)) = B₁ + B₂ := by
          rw [v.val_mul, v.val_mul, hf, mul2WT_add, mul2WT_add, mul2WT_coe]
          have hss : ((2 * (2 * k + 1) : ℤ) : WithTop ℤ) = s + s := by
            dsimp only [s]; rw [← WithTop.coe_add]; exact_mod_cast (by ring : 2 * (2 * k + 1) = (2 * k + 1) + (2 * k + 1))
          rw [hss]; dsimp only [B₁, B₂]; abel
        have h2ab1 : mul2WT (v.val (a₁ * b₂)) + s = A₁ + B₂ := by
          rw [h2mul]; dsimp only [A₁, B₂]; abel
        have h2ab2 : mul2WT (v.val (b₁ * a₂)) + s = B₁ + A₂ := by
          rw [h2mul]; dsimp only [B₁, A₂]; abel
        have hge_even : min (A₁ + A₂) (B₁ + B₂) ≤ mul2WT (v.val (a₁ * a₂ + b₁ * b₂ * ellCubic lam)) := by
          rw [← h2mul a₁ a₂, ← h2f, ← mul2WT_min]
          exact mul2WT_le_iff.mpr (v.val_add_ge _ _)
        have hge_odd : min (A₁ + B₂) (B₁ + A₂) ≤ mul2WT (v.val (a₁ * b₂ + b₁ * a₂)) + s := by
          rw [← h2ab1, ← h2ab2, withTop_min_add_right, ← mul2WT_min]
          exact add_le_add_left (mul2WT_le_iff.mpr (v.val_add_ge _ _)) s
        have hlt_shift : ∀ {u w : WithTop ℤ}, u + s < w + s → u < w := by
          intro u w h
          cases u with
          | top => simp [s] at h
          | coe zu =>
            cases w with
            | top => exact WithTop.coe_lt_top zu
            | coe zw =>
              simp only [s, ← WithTop.coe_add, WithTop.coe_lt_coe] at h ⊢; omega
        rcases lt_or_gt_of_ne hne1 with h1 | h1 <;> rcases lt_or_gt_of_ne hne2 with h2 | h2
        · rw [min_eq_left (le_of_lt h1), min_eq_left (le_of_lt h2)]
          have hltAB : v.val (a₁ * a₂) < v.val (b₁ * b₂ * ellCubic lam) :=
            mul2WT_lt_iff.mp (by rw [h2mul, h2f]; exact withTop_add_lt_add h1 h2)
          rw [v.val_add_eq_left hltAB, h2mul]
          exact min_eq_left (le_trans (le_min (add_le_add_right (le_of_lt h2) A₁) (add_le_add_left (le_of_lt h1) A₂)) hge_odd)
        · rw [min_eq_left (le_of_lt h1), min_eq_right (le_of_lt h2)]
          have hltO : v.val (a₁ * b₂) < v.val (b₁ * a₂) :=
            mul2WT_lt_iff.mp (hlt_shift (by rw [h2ab1, h2ab2]; exact withTop_add_lt_add h1 h2))
          rw [v.val_add_eq_left hltO, h2ab1]
          exact min_eq_right (le_trans (le_min (add_le_add_right (le_of_lt h2) A₁) (add_le_add_left (le_of_lt h1) B₂)) hge_even)
        · rw [min_eq_right (le_of_lt h1), min_eq_left (le_of_lt h2)]
          have hltO : v.val (b₁ * a₂) < v.val (a₁ * b₂) :=
            mul2WT_lt_iff.mp (hlt_shift (by rw [h2ab1, h2ab2]; exact withTop_add_lt_add h1 h2))
          rw [add_comm (a₁ * b₂), v.val_add_eq_left hltO, h2ab2]
          exact min_eq_right (le_trans (le_min (add_le_add_left (le_of_lt h1) A₂) (add_le_add_right (le_of_lt h2) B₁)) hge_even)
        · rw [min_eq_right (le_of_lt h1), min_eq_right (le_of_lt h2)]
          have hltAB : v.val (b₁ * b₂ * ellCubic lam) < v.val (a₁ * a₂) :=
            mul2WT_lt_iff.mp (by rw [h2f, h2mul]; exact withTop_add_lt_add h1 h2)
          rw [add_comm (a₁ * a₂), v.val_add_eq_left hltAB, h2f]
          exact min_eq_left (le_trans (le_min (add_le_add_left (le_of_lt h1) B₂) (add_le_add_right (le_of_lt h2) B₁)) hge_odd)
      val_add_ge := fun x y => by
        let a₁ := ellCoord0 lam x; let b₁ := ellCoord1 lam x
        let a₂ := ellCoord0 lam y; let b₂ := ellCoord1 lam y
        have hsum : x + y = ellOf lam (a₁ + a₂) + ellOf lam (b₁ + b₂) * ellY lam := by
          conv_lhs => rw [ellFunc_eq_coord lam x, ellFunc_eq_coord lam y]
          simp only [map_add]; ring
        rw [hsum, hwval_coord]
        conv_lhs => rw [ellFunc_eq_coord lam x, ellFunc_eq_coord lam y, hwval_coord, hwval_coord]
        refine le_min ?_ ?_
        · exact le_trans (min_le_min (min_le_left _ _) (min_le_left _ _))
            (by rw [← mul2WT_min]; exact mul2WT_le_iff.mpr (v.val_add_ge a₁ a₂))
        · exact le_trans (min_le_min (min_le_right _ _) (min_le_right _ _))
            (by change min (mul2WT (v.val b₁) + s) (mul2WT (v.val b₂) + s) ≤ _; rw [withTop_min_add_right, ← mul2WT_min]; exact add_le_add_left (mul2WT_le_iff.mpr (v.val_add_ge b₁ b₂)) s)
      exists_one := by
        obtain ⟨π, hπ⟩ := v.exists_one
        have hπ_ne : π ≠ 0 := fun h => by rw [h, v.val_zero] at hπ; exact WithTop.top_ne_coe hπ
        refine ⟨ellOf lam (π ^ (-k)) * ellY lam, ?_⟩
        have heq : ellOf lam (π ^ (-k)) * ellY lam = ellOf lam 0 + ellOf lam (π ^ (-k)) * ellY lam := by simp
        rw [heq, hwval_coord, v.val_zero, mul2WT_top, min_eq_right le_top, v.val_zpow hπ_ne, hπ]
        have hzk : ((-k : ℤ) : WithTop ℤ) * ((1 : ℤ) : WithTop ℤ) = ((-k : ℤ) : WithTop ℤ) := by
          exact_mod_cast mul_one (-k)
        rw [hzk, mul2WT_coe]
        dsimp only [s]; rw [← WithTop.coe_add]
        exact_mod_cast (by ring : 2 * (-k) + (2 * k + 1) = 1) }

lemma ramifiedEllDVal_of (lam : ℂ) (v : DVal (RatFunc ℂ)) (k : ℤ)
    (hf : v.val (ellCubic lam) = (2 * k + 1 : ℤ)) (a : RatFunc ℂ) :
    (ramifiedEllDVal lam v k hf).val (ellOf lam a) = mul2WT (v.val a) := by
  have heq : ellOf lam a = ellOf lam a + ellOf lam 0 * ellY lam := by simp
  conv_lhs => rw [heq]
  unfold ramifiedEllDVal; dsimp only
  have ⟨h0, h1⟩ := ellCoord_eq (z := ellOf lam a + ellOf lam 0 * ellY lam) rfl
  rw [h0, h1, v.val_zero, mul2WT_top, WithTop.top_add, min_eq_left le_top]

lemma ramifiedEllDVal_Y (lam : ℂ) (v : DVal (RatFunc ℂ)) (k : ℤ)
    (hf : v.val (ellCubic lam) = (2 * k + 1 : ℤ)) :
    (ramifiedEllDVal lam v k hf).val (ellY lam) = ((2 * k + 1 : ℤ) : WithTop ℤ) := by
  have heq : ellY lam = ellOf lam 0 + ellOf lam 1 * ellY lam := by simp
  conv_lhs => rw [heq]
  unfold ramifiedEllDVal; dsimp only
  have ⟨h0, h1⟩ := ellCoord_eq (z := ellOf lam 0 + ellOf lam 1 * ellY lam) rfl
  rw [h0, h1, v.val_zero, v.val_one, mul2WT_top, min_eq_right le_top]; change mul2WT (0 : WithTop ℤ) + _ = _; rw [show (0 : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) from rfl, mul2WT_coe]; simp

lemma ramifiedEllDVal_coord_ge (lam : ℂ) (v : DVal (RatFunc ℂ)) (k : ℤ)
    (hf : v.val (ellCubic lam) = (2 * k + 1 : ℤ)) (z : EllFunc lam) :
    (ramifiedEllDVal lam v k hf).val z =
      min (mul2WT (v.val (ellCoord0 lam z)))
          (mul2WT (v.val (ellCoord1 lam z)) + ((2 * k + 1 : ℤ) : WithTop ℤ)) := rfl

-- ----------------------------------------------------------------------------
-- Part 7: No-poles theorem & ell_holomorphic_diff_const
-- ----------------------------------------------------------------------------

/-- A rational function `r : RatFunc ℂ` with no finite poles and no pole at `∞` is constant. -/
lemma ratFunc_eq_C_of_no_poles (r : RatFunc ℂ)
    (hfin : ∀ c : ℂ, (0 : WithTop ℤ) ≤ (linearDVal c).val r)
    (hinf : (0 : WithTop ℤ) ≤ inftyDVal.val r) :
    ∃ c : ℂ, r = RatFunc.C c := by
  by_cases hr0 : r = 0
  · exact ⟨0, by simp [hr0]⟩
  have hdz : r.denom ≠ 0 := RatFunc.denom_ne_zero r
  have hdz' : algebraMap ℂ[X] (RatFunc ℂ) r.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr hdz
  have hn : r.num ≠ 0 := fun h => hr0 (by
    have := ratFunc_num_eq_mul_denom r; rw [h, map_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_right hdz')
  have hd_deg : r.denom.natDegree = 0 := by
    by_contra hpos
    have hdeg_ne : r.denom.degree ≠ 0 := fun h =>
      hpos (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h))
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root r.denom hdeg_ne
    have hdvd_d : (X - C c) ∣ r.denom := Polynomial.dvd_iff_isRoot.mpr hc
    have hcop := RatFunc.isCoprime_num_denom r
    have hndvd_n : ¬ (X - C c) ∣ r.num := fun hdvd_n =>
      (Polynomial.irreducible_X_sub_C c).not_isUnit (hcop.isUnit_of_dvd' hdvd_n hdvd_d)
    have hvn : irredPolyVal (Polynomial.irreducible_X_sub_C c) r.num = 0 := by
      by_contra hne
      obtain ⟨⟨q, hq⟩, _⟩ := irredPolyVal_spec (Polynomial.irreducible_X_sub_C c) hn
      have h1 : irredPolyVal (Polynomial.irreducible_X_sub_C c) r.num =
          (irredPolyVal (Polynomial.irreducible_X_sub_C c) r.num - 1) + 1 := by omega
      exact hndvd_n ⟨(X - C c) ^ (irredPolyVal (Polynomial.irreducible_X_sub_C c) r.num - 1) * q, by
        conv_lhs => rw [hq, h1, pow_succ]
        ring⟩
    have hvd_pos : 0 < irredPolyVal (Polynomial.irreducible_X_sub_C c) r.denom := by
      obtain ⟨q, hq⟩ := hdvd_d
      have hq0 : q ≠ 0 := fun h => hdz (by rw [hq, h, mul_zero])
      have hmul := irredPolyVal_mul (Polynomial.irreducible_X_sub_C c)
        (Polynomial.irreducible_X_sub_C c).ne_zero hq0
      rw [← hq, irredPolyVal_self] at hmul
      omega
    have hr_eq : r = algebraMap ℂ[X] (RatFunc ℂ) r.num / algebraMap ℂ[X] (RatFunc ℂ) r.denom :=
      (eq_div_iff hdz').mpr (ratFunc_num_eq_mul_denom r).symm
    have hval := hfin c
    have hvd : (linearDVal c).valZ (algebraMap ℂ[X] (RatFunc ℂ) r.denom) =
        (irredPolyVal (Polynomial.irreducible_X_sub_C c) r.denom : ℤ) :=
      DVal.valZ_of_val (linearDVal c) (irredDVal_algebraMap _ _ hdz)
    rw [hr_eq, (linearDVal c).val_div hdz', hvd, linearDVal, irredDVal_algebraMap _ _ hn, hvn] at hval
    have : (0 : ℤ) ≤ 0 + -(irredPolyVal (Polynomial.irreducible_X_sub_C c) r.denom : ℤ) := by
      exact_mod_cast hval
    omega
  have hn_deg : r.num.natDegree = 0 := by
    have hval : inftyDVal.val r = ((r.denom.natDegree : ℤ) - (r.num.natDegree : ℤ) : ℤ) := by
      show (if r = 0 then ⊤ else _) = _; simp [hr0]
    rw [hval, hd_deg] at hinf
    have : (0 : ℤ) ≤ 0 - (r.num.natDegree : ℤ) := by exact_mod_cast hinf
    omega
  have hnC : r.num = C (r.num.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hn_deg
  have hdC : r.denom = C (r.denom.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd_deg
  have hr_eq : r = algebraMap ℂ[X] (RatFunc ℂ) r.num / algebraMap ℂ[X] (RatFunc ℂ) r.denom :=
    (eq_div_iff hdz').mpr (ratFunc_num_eq_mul_denom r).symm
  refine ⟨r.num.coeff 0 / r.denom.coeff 0, ?_⟩
  rw [map_div₀, ← RatFunc.algebraMap_C, ← RatFunc.algebraMap_C, ← hnC, ← hdC, ← hr_eq]

/-- Key theorem of Section 5B-2A: the holomorphic differential `(D x / y) * Y_E` is a nonzero
complex constant! -/
theorem ell_holomorphic_diff_const (lam μ : ℂ)
    (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1) (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1)
    (x y : EllFunc lam)
    (hxy : y ^ 2 = x * (x - 1) * (x - algebraMap ℂ (EllFunc lam) μ))
    (hx_nc : ∀ c : ℂ, x ≠ algebraMap ℂ (EllFunc lam) c) :
    ∃ C0 : ℂ, C0 ≠ 0 ∧ (ellDeriv lam x / y) * ellY lam = algebraMap ℂ (EllFunc lam) C0 := by
  let z := (ellDeriv lam x / y) * ellY lam
  have hxy_conj : (ellConj lam y) ^ 2 =
      ellConj lam x * (ellConj lam x - 1) * (ellConj lam x - algebraMap ℂ (EllFunc lam) μ) := by
    have h := congrArg (ellConj lam) hxy
    simpa only [map_pow, map_mul, map_sub, map_one, ellConj_algebraMap] using h
  have hx_nc_conj : ∀ c : ℂ, ellConj lam x ≠ algebraMap ℂ (EllFunc lam) c := by
    intro c hc
    have h := congrArg (ellConj lam) hc
    have hinv : ellConj lam (ellConj lam x) = x := by
      conv_lhs => arg 2; rw [ellConj_coord]
      rw [map_sub, map_mul, ellConj_of, ellConj_of, ellConj_Y]
      linear_combination -(ellFunc_eq_coord lam x)
    rw [hinv, ellConj_algebraMap] at h
    exact hx_nc c h
  have hz_conj : ellConj lam z = -((ellDeriv lam (ellConj lam x) / ellConj lam y) * ellY lam) := by
    dsimp only [z]
    rw [map_mul, map_div₀, ellConj_Y, ← ellDeriv_conj]
    ring
  -- Helper: from w(z) ≥ 0 and w(conj z) ≥ 0, deduce w(2a) ≥ 0 and w(a^2 - b^2 f) ≥ 0
  have hsymm_from_w : ∀ (w : DVal (EllFunc lam)),
      (0 : WithTop ℤ) ≤ w.val z → (0 : WithTop ℤ) ≤ w.val (ellConj lam z) →
      (0 : WithTop ℤ) ≤ w.val (ellOf lam (2 * ellCoord0 lam z)) ∧
      (0 : WithTop ℤ) ≤ w.val (ellOf lam (ellCoord0 lam z ^ 2 - ellCoord1 lam z ^ 2 * ellCubic lam)) := by
    intro w hz1 hz2
    constructor
    · rw [← ellConj_add_self lam z]
      exact le_trans (le_min hz1 hz2) (w.val_add_ge _ _)
    · rw [← ellConj_mul_self lam z, w.val_mul]
      exact add_nonneg hz1 hz2
  -- Helper: check ramified finite places c ∈ {0, 1, λ}
  have hfin_ram : ∀ c : ℂ, (linearDVal c).val (ellCubic lam) = (1 : ℤ) →
      (0 : WithTop ℤ) ≤ (linearDVal c).val (2 * ellCoord0 lam z) ∧
      (0 : WithTop ℤ) ≤ (linearDVal c).val (ellCoord0 lam z ^ 2 - ellCoord1 lam z ^ 2 * ellCubic lam) := by
    intro c hfc
    let w := ramifiedEllDVal lam (linearDVal c) 0 (by simpa using hfc)
    have hwC : ∀ a : ℂ, a ≠ 0 → w.val (algebraMap ℂ (EllFunc lam) a) = (0 : ℤ) := by
      intro a ha
      rw [← ellOf_C, ramifiedEllDVal_of, linearDVal_C c a ha]; rfl
    have hwY : w.val (ellY lam) = (1 : ℤ) := by
      simpa using ramifiedEllDVal_Y lam (linearDVal c) 0 (by simpa using hfc)
    have hf'_val : (0 : WithTop ℤ) ≤ (linearDVal c).val (ratFuncDeriv (ellCubic lam)) :=
      linearDVal_deriv_nonneg c (ellCubic lam) (by rw [hfc]; exact_mod_cast (by omega : (0 : ℤ) ≤ 1))
    have hfrac_val : (-1 : WithTop ℤ) ≤ (linearDVal c).val (ratFuncDeriv (ellCubic lam) / (2 * ellCubic lam)) := by
      have hv2f : (linearDVal c).valZ (2 * ellCubic lam) = 1 := by
        rw [(linearDVal c).valZ_mul two_ne_zero (ellCubic_ne_zero lam),
          DVal.valZ_of_val (linearDVal c) (by rw [show (2 : RatFunc ℂ) = RatFunc.C 2 by exact (map_ofNat RatFunc.C 2).symm]; exact linearDVal_C c 2 two_ne_zero),
          DVal.valZ_of_val (linearDVal c) hfc]; ring
      rw [(linearDVal c).val_div (mul_ne_zero two_ne_zero (ellCubic_ne_zero lam)), hv2f]
      cases h : (linearDVal c).val (ratFuncDeriv (ellCubic lam)) with
      | top => simp
      | coe n =>
        rw [h] at hf'_val
        have hn : 0 ≤ n := WithTop.coe_le_coe.mp hf'_val
        exact WithTop.coe_le_coe.mpr (by omega : (-1 : ℤ) ≤ n + -1)
    have hH1 : ∀ u : EllFunc lam, (0 : WithTop ℤ) ≤ w.val u → ((-1 : ℤ) : WithTop ℤ) ≤ w.val (ellDeriv lam u) := by
      intro u hu
      rw [ramifiedEllDVal_coord_ge] at hu
      have ha_ge : (0 : WithTop ℤ) ≤ (linearDVal c).val (ellCoord0 lam u) := by
        have h := le_trans hu (min_le_left _ _)
        cases hv : (linearDVal c).val (ellCoord0 lam u) with
        | top => exact le_top
        | coe n => rw [hv, mul2WT_coe] at h; have : 0 ≤ 2 * n := WithTop.coe_le_coe.mp h; exact WithTop.coe_le_coe.mpr (by omega : 0 ≤ n)
      have hb_ge : (0 : WithTop ℤ) ≤ (linearDVal c).val (ellCoord1 lam u) := by
        have h := le_trans hu (min_le_right _ _)
        cases hv : (linearDVal c).val (ellCoord1 lam u) with
        | top => exact le_top
        | coe n => rw [hv, mul2WT_coe] at h; have : 0 ≤ 2 * n + (2 * 0 + 1) := WithTop.coe_le_coe.mp h; exact WithTop.coe_le_coe.mpr (by omega : 0 ≤ n)
      have h1 : ((-1 : ℤ) : WithTop ℤ) ≤ mul2WT ((linearDVal c).val (ratFuncDeriv (ellCoord0 lam u))) := by
        have hda := linearDVal_deriv_nonneg c (ellCoord0 lam u) ha_ge
        cases hv : (linearDVal c).val (ratFuncDeriv (ellCoord0 lam u)) with
        | top => simp
        | coe n => rw [hv] at hda; have : 0 ≤ n := WithTop.coe_le_coe.mp hda; rw [mul2WT_coe]; exact WithTop.coe_le_coe.mpr (by omega : (-1 : ℤ) ≤ 2 * n)
      have h2 : ((-1 : ℤ) : WithTop ℤ) ≤ mul2WT ((linearDVal c).val
          (ratFuncDeriv (ellCoord1 lam u) + ellCoord1 lam u * ratFuncDeriv (ellCubic lam) / (2 * ellCubic lam))) + ((1 : ℤ) : WithTop ℤ) := by
        have hdb := linearDVal_deriv_nonneg c (ellCoord1 lam u) hb_ge
        have hterm : (-1 : WithTop ℤ) ≤ (linearDVal c).val
            (ellCoord1 lam u * (ratFuncDeriv (ellCubic lam) / (2 * ellCubic lam))) := by
          rw [(linearDVal c).val_mul]
          have := add_le_add hb_ge hfrac_val
          simpa using this
        have hsum : (-1 : WithTop ℤ) ≤ (linearDVal c).val
            (ratFuncDeriv (ellCoord1 lam u) + ellCoord1 lam u * ratFuncDeriv (ellCubic lam) / (2 * ellCubic lam)) := by
          rw [mul_div_assoc]
          exact le_trans (le_min (le_trans (WithTop.coe_le_coe.mpr (by omega : (-1 : ℤ) ≤ 0)) hdb) hterm)
            ((linearDVal c).val_add_ge _ _)
        cases hv : (linearDVal c).val _ with
        | top => simp
        | coe n => rw [hv] at hsum; have : (-1 : ℤ) ≤ n := WithTop.coe_le_coe.mp hsum; rw [mul2WT_coe]; exact WithTop.coe_le_coe.mpr (by omega : (-1 : ℤ) ≤ 2 * n + 1)
      have hDu_eq : ellDeriv lam u =
          ellOf lam (ratFuncDeriv (ellCoord0 lam u)) +
            ellOf lam (ratFuncDeriv (ellCoord1 lam u) +
              ellCoord1 lam u * ratFuncDeriv (ellCubic lam) / (2 * ellCubic lam)) * ellY lam := by
        conv_lhs => rw [ellFunc_eq_coord lam u]
        exact extendDerivToEll_coord lam ratFuncDeriv _ _
      have ⟨hc0, hc1⟩ := ellCoord_eq hDu_eq
      rw [ramifiedEllDVal_coord_ge, hc0, hc1]
      exact le_min h1 (by simpa using h2)
    have hH2 : ∀ u : EllFunc lam, u ≠ 0 → ellDeriv lam u ≠ 0 → w.valZ u - 1 - 1 ≤ w.valZ (ellDeriv lam u) := by
      intro u hu hDu
      have hwu := ramifiedEllDVal_coord_ge lam (linearDVal c) 0 (by simpa using hfc) u
      rw [w.val_eq_valZ hu] at hwu
      have h1 : ((w.valZ u - 2 : ℤ) : WithTop ℤ) ≤ mul2WT ((linearDVal c).val (ratFuncDeriv (ellCoord0 lam u))) := by
        by_cases hda : ratFuncDeriv (ellCoord0 lam u) = 0
        · rw [hda, DVal.val_zero]; simp
        have ha0 : ellCoord0 lam u ≠ 0 := fun h => hda (by rw [h, ratFuncDeriv_zero])
        have hge := linearDVal_deriv_ge c (ellCoord0 lam u) ha0 hda
        have hle : ((w.valZ u : ℤ) : WithTop ℤ) ≤ mul2WT ((linearDVal c).val (ellCoord0 lam u)) := by
          rw [hwu]; exact min_le_left _ _
        rw [(linearDVal c).val_eq_valZ ha0] at hle
        rw [(linearDVal c).val_eq_valZ hda]
        rw [mul2WT_coe] at hle; have : w.valZ u ≤ 2 * (linearDVal c).valZ (ellCoord0 lam u) := WithTop.coe_le_coe.mp hle
        rw [mul2WT_coe]; exact WithTop.coe_le_coe.mpr (by omega : w.valZ u - 2 ≤ 2 * (linearDVal c).valZ (ratFuncDeriv (ellCoord0 lam u)))
      have h2 : ((w.valZ u - 2 : ℤ) : WithTop ℤ) ≤ mul2WT ((linearDVal c).val
          (ratFuncDeriv (ellCoord1 lam u) + ellCoord1 lam u * ratFuncDeriv (ellCubic lam) / (2 * ellCubic lam))) + ((1 : ℤ) : WithTop ℤ) := by
        have hle : ((w.valZ u : ℤ) : WithTop ℤ) ≤ mul2WT ((linearDVal c).val (ellCoord1 lam u)) + 1 := by
          rw [hwu]; simpa using min_le_right _ _
        by_cases hb0 : ellCoord1 lam u = 0
        · rw [hb0, ratFuncDeriv_zero, zero_mul, zero_div, add_zero, DVal.val_zero]; simp
        rw [(linearDVal c).val_eq_valZ hb0] at hle
        rw [mul2WT_coe] at hle; have hbv : w.valZ u ≤ 2 * (linearDVal c).valZ (ellCoord1 lam u) + 1 := WithTop.coe_le_coe.mp hle
        have hdb_ge : (((linearDVal c).valZ (ellCoord1 lam u) - 1 : ℤ) : WithTop ℤ) ≤
            (linearDVal c).val (ratFuncDeriv (ellCoord1 lam u)) := by
          by_cases hdb : ratFuncDeriv (ellCoord1 lam u) = 0
          · rw [hdb, DVal.val_zero]; exact le_top
          rw [(linearDVal c).val_eq_valZ hdb]
          exact_mod_cast linearDVal_deriv_ge c (ellCoord1 lam u) hb0 hdb
        have hterm_ge : (((linearDVal c).valZ (ellCoord1 lam u) - 1 : ℤ) : WithTop ℤ) ≤
            (linearDVal c).val (ellCoord1 lam u * (ratFuncDeriv (ellCubic lam) / (2 * ellCubic lam))) := by
          rw [(linearDVal c).val_mul, (linearDVal c).val_eq_valZ hb0]
          have := add_le_add_left hfrac_val (((linearDVal c).valZ (ellCoord1 lam u) : ℤ) : WithTop ℤ)
          simpa [sub_eq_add_neg] using this
        have hsum := le_trans (le_min hdb_ge hterm_ge) ((linearDVal c).val_add_ge _ _)
        rw [← mul_div_assoc] at hsum
        cases hv : (linearDVal c).val _ with
        | top => simp
        | coe n => rw [hv] at hsum; have : (linearDVal c).valZ (ellCoord1 lam u) - 1 ≤ n := by exact_mod_cast hsum
                   rw [mul2WT_coe]; exact WithTop.coe_le_coe.mpr (by omega : w.valZ u - 2 ≤ 2 * n + 1)
      have hDu_eq : ellDeriv lam u =
          ellOf lam (ratFuncDeriv (ellCoord0 lam u)) +
            ellOf lam (ratFuncDeriv (ellCoord1 lam u) +
              ellCoord1 lam u * ratFuncDeriv (ellCubic lam) / (2 * ellCubic lam)) * ellY lam := by
        conv_lhs => rw [ellFunc_eq_coord lam u]
        exact extendDerivToEll_coord lam ratFuncDeriv _ _
      have ⟨hc0, hc1⟩ := ellCoord_eq hDu_eq
      have htot : ((w.valZ u - 2 : ℤ) : WithTop ℤ) ≤ w.val (ellDeriv lam u) := by
        rw [ramifiedEllDVal_coord_ge, hc0, hc1]; exact le_min h1 (by simpa using h2)
      rw [w.val_eq_valZ hDu] at htot
      have : w.valZ u - 2 ≤ w.valZ (ellDeriv lam u) := by exact_mod_cast htot
      omega
    have hz1 := ell_holomorphic_diff_nonneg lam μ hμ0 hμ1 w hwC 1 hwY hH1 hH2 x y hxy hx_nc
    have hz2 : (0 : WithTop ℤ) ≤ w.val (ellConj lam z) := by
      rw [hz_conj, w.val_neg]
      exact ell_holomorphic_diff_nonneg lam μ hμ0 hμ1 w hwC 1 hwY hH1 hH2
        (ellConj lam x) (ellConj lam y) hxy_conj hx_nc_conj
    have ⟨ha, hb⟩ := hsymm_from_w w hz1 hz2
    rw [ramifiedEllDVal_of] at ha hb
    constructor
    · cases hv : (linearDVal c).val (2 * ellCoord0 lam z) with
      | top => exact le_top
      | coe n => rw [hv, mul2WT_coe] at ha; have : 0 ≤ 2 * n := WithTop.coe_le_coe.mp ha; exact WithTop.coe_le_coe.mpr (by omega : 0 ≤ n)
    · cases hv : (linearDVal c).val (ellCoord0 lam z ^ 2 - ellCoord1 lam z ^ 2 * ellCubic lam) with
      | top => exact le_top
      | coe n => rw [hv, mul2WT_coe] at hb; have : 0 ≤ 2 * n := WithTop.coe_le_coe.mp hb; exact WithTop.coe_le_coe.mpr (by omega : 0 ≤ n)
  -- Helper: check unramified finite places c ∉ {0, 1, λ} using newtonDVal!
  have hfin_unram : ∀ c : ℂ, c ≠ 0 → c ≠ 1 → c ≠ lam →
      (0 : WithTop ℤ) ≤ (linearDVal c).val (2 * ellCoord0 lam z) ∧
      (0 : WithTop ℤ) ≤ (linearDVal c).val (ellCoord0 lam z ^ 2 - ellCoord1 lam z ^ 2 * ellCubic lam) := by
    intro c hc0 hc1 hclam
    let fc : ℂ := c * (c - 1) * (c - lam)
    have hfc_ne : fc ≠ 0 := mul_ne_zero (mul_ne_zero hc0 (sub_ne_zero.mpr hc1)) (sub_ne_zero.mpr hclam)
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq fc (n := 2) (by omega)
    have hs_ne : s ≠ 0 := fun h => hfc_ne (by rw [← hs, h]; simp)
    let u0 : RatFunc ℂ := ellCubic lam / RatFunc.C fc
    let y0 : EllFunc lam := ellY lam / algebraMap ℂ (EllFunc lam) s
    have hu0_pos : (0 : WithTop ℤ) < (linearDVal c).val (u0 - 1) := by
      have hsub : u0 - 1 = algebraMap ℂ[X] (RatFunc ℂ) (X * (X - 1) * (X - C lam) - C fc) / RatFunc.C fc := by
        dsimp only [u0, ellCubic]
        have hfcC : RatFunc.C fc ≠ 0 := (map_ne_zero_iff _ (RatFunc.C_injective)).mpr hfc_ne
        simp only [RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_sub, map_mul, map_one]
        field_simp [hfcC]
      have hvfc : (linearDVal c).valZ (RatFunc.C fc) = 0 :=
        DVal.valZ_of_val (linearDVal c) (linearDVal_C c fc hfc_ne)
      rw [hsub, (linearDVal c).val_div ((map_ne_zero_iff _ (RatFunc.C_injective)).mpr hfc_ne), hvfc]
      simp only [neg_zero, WithTop.coe_zero, add_zero]
      have hroot : (X * (X - 1) * (X - C lam) - C fc).IsRoot c := by
        simp [Polynomial.IsRoot, fc]
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
      by_cases hp0 : X * (X - 1) * (X - C lam) - C fc = 0
      · rw [hp0, map_zero, DVal.val_zero]; exact WithTop.coe_lt_top 0
      · rw [linearDVal, irredDVal_algebraMap _ _ hp0]
        have hq0 : q ≠ 0 := fun h => hp0 (by rw [hq, h, mul_zero])
        have hmul := irredPolyVal_mul (Polynomial.irreducible_X_sub_C c)
          (Polynomial.irreducible_X_sub_C c).ne_zero hq0
        rw [← hq, irredPolyVal_self] at hmul
        exact_mod_cast (by omega : (0 : ℤ) < (irredPolyVal _ _ : ℤ))
    have hy0_sq : y0 ^ 2 = ellOf lam u0 := by
      dsimp only [y0, u0]
      rw [div_pow, ellY_sq, ← map_pow, hs, ← ellOf_C, map_div₀]
    have hgen0 : ∀ t : EllFunc lam, ∃ p q : RatFunc ℂ, t = ellOf lam p + ellOf lam q * y0 := by
      intro t
      refine ⟨ellCoord0 lam t, ellCoord1 lam t * RatFunc.C s, ?_⟩
      dsimp only [y0]
      rw [map_mul, ellOf_C, mul_assoc, mul_div_assoc', mul_comm (algebraMap ℂ (EllFunc lam) s),
        mul_div_cancel_right₀ _ ((map_ne_zero_iff _ (algebraMap ℂ (EllFunc lam)).injective).mpr hs_ne)]
      exact ellFunc_eq_coord lam t
    have hlin0 : ∀ p q : RatFunc ℂ, ellOf lam p + ellOf lam q * y0 = 0 → p = 0 ∧ q = 0 := by
      intro p q h
      have h' : ellOf lam p + ellOf lam (q / RatFunc.C s) * ellY lam = 0 := by
        rw [map_div₀, ellOf_C]; dsimp only [y0] at h; linear_combination h
      have ⟨hp, hq⟩ := ellFunc_coord_unique lam h'
      exact ⟨hp, (div_eq_zero_iff.mp hq).resolve_right ((map_ne_zero_iff _ RatFunc.C_injective).mpr hs_ne)⟩
    have h2v : (linearDVal c).val (2 : RatFunc ℂ) = (0 : ℤ) := by
      rw [show (2 : RatFunc ℂ) = RatFunc.C 2 by exact (map_ofNat RatFunc.C 2).symm]; exact linearDVal_C c 2 two_ne_zero
    let w := (linearDVal c).newtonDVal (ellOf lam) h2v hu0_pos hy0_sq hgen0 hlin0
    have hw_ext : ∀ r : RatFunc ℂ, w.val (ellOf lam r) = (linearDVal c).val r :=
      (linearDVal c).newtonDVal_extends (ellOf lam) h2v hu0_pos hy0_sq hgen0 hlin0
    have hwC : ∀ a : ℂ, a ≠ 0 → w.val (algebraMap ℂ (EllFunc lam) a) = (0 : ℤ) := by
      intro a ha; rw [← ellOf_C, hw_ext]; exact linearDVal_C c a ha
    have hf_val0 : (linearDVal c).val (ellCubic lam) = (0 : ℤ) := by
      have hu0_val : (linearDVal c).val u0 = (0 : ℤ) := by
        have h : u0 = 1 + (u0 - 1) := by ring
        rw [h, (linearDVal c).val_add_eq_left (by rw [(linearDVal c).val_one]; exact hu0_pos), (linearDVal c).val_one]
      dsimp only [u0] at hu0_val
      have hvfc : (linearDVal c).valZ (RatFunc.C fc) = 0 :=
        DVal.valZ_of_val (linearDVal c) (linearDVal_C c fc hfc_ne)
      rw [(linearDVal c).val_div ((map_ne_zero_iff _ RatFunc.C_injective).mpr hfc_ne), hvfc] at hu0_val
      simp only [neg_zero, WithTop.coe_zero, add_zero] at hu0_val
      exact hu0_val
    have hwY : w.val (ellY lam) = (0 : ℤ) := by
      have hsq : w.val (ellY lam ^ 2) = (0 : ℤ) := by rw [ellY_sq, hw_ext, hf_val0]
      rw [w.val_pow, w.val_eq_valZ (ellY_ne_zero lam)] at hsq
      have : 2 * w.valZ (ellY lam) = 0 := by exact_mod_cast hsq
      rw [w.val_eq_valZ (ellY_ne_zero lam)]
      exact_mod_cast (by omega : w.valZ (ellY lam) = 0)
    -- Derivative bounds (H1) and (H2) at unramified c via R = v_c.intRing[Y_E]!
    have hR_deriv : ∀ u : EllFunc lam,
        (0 : WithTop ℤ) ≤ (linearDVal c).val (ellCoord0 lam u) →
        (0 : WithTop ℤ) ≤ (linearDVal c).val (ellCoord1 lam u) →
        (0 : WithTop ℤ) ≤ w.val (ellDeriv lam u) := by
      intro u ha hb
      have hda := linearDVal_deriv_nonneg c (ellCoord0 lam u) ha
      have hdb := linearDVal_deriv_nonneg c (ellCoord1 lam u) hb
      have hdf : (0 : WithTop ℤ) ≤ (linearDVal c).val (ratFuncDeriv (ellCubic lam) / (2 * ellCubic lam)) := by
        have hv2f : (linearDVal c).valZ (2 * ellCubic lam) = 0 := by
          rw [(linearDVal c).valZ_mul two_ne_zero (ellCubic_ne_zero lam),
            DVal.valZ_of_val (linearDVal c) h2v, DVal.valZ_of_val (linearDVal c) hf_val0]; ring
        rw [(linearDVal c).val_div (mul_ne_zero two_ne_zero (ellCubic_ne_zero lam)), hv2f]
        simpa using linearDVal_deriv_nonneg c (ellCubic lam) (by rw [hf_val0]; rfl)
      have h2 : (0 : WithTop ℤ) ≤ (linearDVal c).val
          (ratFuncDeriv (ellCoord1 lam u) + ellCoord1 lam u * ratFuncDeriv (ellCubic lam) / (2 * ellCubic lam)) := by
        rw [mul_div_assoc]
        exact le_trans (le_min hdb (by rw [(linearDVal c).val_mul]; exact add_nonneg hb hdf))
          ((linearDVal c).val_add_ge _ _)
      conv_rhs => rw [ellFunc_eq_coord lam u]
      unfold ellDeriv; rw [extendDerivToEll_coord]
      refine le_trans (le_min ?_ ?_) (w.val_add_ge _ _)
      · rw [hw_ext]; exact hda
      · rw [w.val_mul, hw_ext, hwY]; simpa using h2
    have hH1 : ∀ u : EllFunc lam, (0 : WithTop ℤ) ≤ w.val u → ((-0 : ℤ) : WithTop ℤ) ≤ w.val (ellDeriv lam u) := by
      intro u hu
      simp only [neg_zero]
      let a := ellCoord0 lam u; let b := ellCoord1 lam u
      by_cases hR : (0 : WithTop ℤ) ≤ (linearDVal c).val a ∧ (0 : WithTop ℤ) ≤ (linearDVal c).val b
      · exact hR_deriv u hR.1 hR.2
      · -- Clear denominator by π^M where M = max (-v_c(a)) (-v_c(b)) > 0
        have ha_or_hb : a ≠ 0 ∨ b ≠ 0 := by
          by_contra h; push Not at h; apply hR; simp [h.1, h.2, DVal.val_zero]
        let ma : ℤ := if a = 0 then 0 else max 0 (-(linearDVal c).valZ a)
        let mb : ℤ := if b = 0 then 0 else max 0 (-(linearDVal c).valZ b)
        let M : ℤ := max ma mb
        have hM_pos : 0 < M := by
          by_contra hle; push Not at hle
          apply hR
          constructor
          · by_cases ha0 : a = 0
            · simp [ha0, DVal.val_zero]
            · rw [(linearDVal c).val_eq_valZ ha0]
              have : ma ≤ M := le_max_left _ _
              have : -(linearDVal c).valZ a ≤ ma := by simp [ma, ha0]
              exact_mod_cast (by omega : 0 ≤ (linearDVal c).valZ a)
          · by_cases hb0 : b = 0
            · simp [hb0, DVal.val_zero]
            · rw [(linearDVal c).val_eq_valZ hb0]
              have : mb ≤ M := le_max_right _ _
              have : -(linearDVal c).valZ b ≤ mb := by simp [mb, hb0]
              exact_mod_cast (by omega : 0 ≤ (linearDVal c).valZ b)
        let π := RatFunc.X - RatFunc.C c
        have hπ_val : (linearDVal c).val π = (1 : ℤ) := linearDVal_X_sub_C c
        have hπ_ne : π ≠ 0 := fun h => by rw [h, DVal.val_zero] at hπ_val; exact WithTop.top_ne_coe hπ_val
        let p0 : EllFunc lam := ellOf lam (π ^ M) * u
        have hp0_coord : p0 = ellOf lam (π ^ M * a) + ellOf lam (π ^ M * b) * ellY lam := by
          dsimp only [p0]; conv_lhs => arg 2; rw [ellFunc_eq_coord lam u]
          simp only [map_mul]; ring
        have hp0_a : (0 : WithTop ℤ) ≤ (linearDVal c).val (π ^ M * a) := by
          by_cases ha0 : a = 0
          · simp [ha0, DVal.val_zero]
          · rw [(linearDVal c).val_mul, (linearDVal c).val_zpow hπ_ne, hπ_val, (linearDVal c).val_eq_valZ ha0]
            have : ma ≤ M := le_max_left _ _
            have : -(linearDVal c).valZ a ≤ ma := by simp [ma, ha0]
            exact_mod_cast (by omega : 0 ≤ M * 1 + (linearDVal c).valZ a)
        have hp0_b : (0 : WithTop ℤ) ≤ (linearDVal c).val (π ^ M * b) := by
          by_cases hb0 : b = 0
          · simp [hb0, DVal.val_zero]
          · rw [(linearDVal c).val_mul, (linearDVal c).val_zpow hπ_ne, hπ_val, (linearDVal c).val_eq_valZ hb0]
            have : mb ≤ M := le_max_right _ _
            have : -(linearDVal c).valZ b ≤ mb := by simp [mb, hb0]
            exact_mod_cast (by omega : 0 ≤ M * 1 + (linearDVal c).valZ b)
        have hp0_pos : (0 : WithTop ℤ) < w.val p0 := by
          dsimp only [p0]; rw [w.val_mul, hw_ext, (linearDVal c).val_zpow hπ_ne, hπ_val]
          have hM1 : ((M : ℤ) : WithTop ℤ) * ((1 : ℤ) : WithTop ℤ) = ((M : ℤ) : WithTop ℤ) := by
            exact_mod_cast mul_one M
          rw [hM1]
          have h1 : (0 : WithTop ℤ) < ((M : ℤ) : WithTop ℤ) + (0 : WithTop ℤ) := by
            rw [add_zero]; exact WithTop.coe_lt_coe.mpr hM_pos
          exact lt_of_lt_of_le h1 (add_le_add_right hu _)
        let q0 : EllFunc lam := ellConj lam p0
        have hq0_coord : q0 = ellOf lam (π ^ M * a) + ellOf lam (-(π ^ M * b)) * ellY lam := by
          dsimp only [q0]; rw [hp0_coord]; simp only [map_add, map_mul, map_neg, ellConj_of, ellConj_Y]; ring
        have hq0_ge : (0 : WithTop ℤ) ≤ w.val q0 := by
          rw [hq0_coord]
          refine le_trans (le_min ?_ ?_) (w.val_add_ge _ _)
          · rw [hw_ext]; exact hp0_a
          · rw [w.val_mul, hw_ext, (linearDVal c).val_neg, hwY]; simpa using hp0_b
        have hq0_val0 : w.val q0 = (0 : ℤ) := by
          apply le_antisymm _ hq0_ge
          by_contra hgt; push Not at hgt
          -- Both w(p0) > 0 and w(q0) > 0 => w(p0+q0) > 0 and w(p0-q0) > 0 => v(π^M a) > 0 and v(π^M b) > 0
          have hsum_pos : (0 : WithTop ℤ) < w.val (p0 + q0) :=
            lt_of_lt_of_le (lt_min hp0_pos hgt) (w.val_add_ge _ _)
          have hsub_pos : (0 : WithTop ℤ) < w.val (p0 - q0) := by
            rw [sub_eq_add_neg]
            exact lt_of_lt_of_le (lt_min hp0_pos (by rwa [w.val_neg])) (w.val_add_ge _ _)
          have h1 : p0 + q0 = ellOf lam (2 * (π ^ M * a)) := by
            rw [hp0_coord, hq0_coord]; simp only [map_mul, map_ofNat, map_neg]; ring
          have h2 : p0 - q0 = ellOf lam (2 * (π ^ M * b)) * ellY lam := by
            rw [hp0_coord, hq0_coord]; simp only [map_mul, map_ofNat, map_neg]; ring
          rw [h1, hw_ext, (linearDVal c).val_mul, h2v, WithTop.coe_zero, zero_add] at hsum_pos
          rw [h2, w.val_mul, hw_ext, (linearDVal c).val_mul, h2v, hwY, WithTop.coe_zero, zero_add, add_zero] at hsub_pos
          -- Contradicts M = max ma mb!
          rcases le_total ma mb with hle | hle
          · have hMeq : M = mb := max_eq_right hle
            have hb_ne : b ≠ 0 := fun h => by simp [mb, h] at hMeq; omega
            have hMb : M = -(linearDVal c).valZ b := by
              have : mb = max 0 (-(linearDVal c).valZ b) := by simp [mb, hb_ne]
              omega
            rw [(linearDVal c).val_mul, (linearDVal c).val_zpow hπ_ne, hπ_val, (linearDVal c).val_eq_valZ hb_ne] at hsub_pos
            have : 0 < M * 1 + (linearDVal c).valZ b := by exact_mod_cast hsub_pos
            omega
          · have hMeq : M = ma := max_eq_left hle
            have ha_ne : a ≠ 0 := fun h => by simp [ma, h] at hMeq; omega
            have hMa : M = -(linearDVal c).valZ a := by
              have : ma = max 0 (-(linearDVal c).valZ a) := by simp [ma, ha_ne]
              omega
            rw [(linearDVal c).val_mul, (linearDVal c).val_zpow hπ_ne, hπ_val, (linearDVal c).val_eq_valZ ha_ne] at hsum_pos
            have : 0 < M * 1 + (linearDVal c).valZ a := by exact_mod_cast hsum_pos
            omega
        have hq0_ne : q0 ≠ 0 := fun h => by rw [h, w.val_zero] at hq0_val0; exact WithTop.top_ne_coe hq0_val0
        -- p1 := u * q0 is in ellOf '' RatFunc ℂ and has w(p1) ≥ 0, so p1 ∈ R!
        let r1 : RatFunc ℂ := ((π ^ M * a) ^ 2 - (π ^ M * b) ^ 2 * ellCubic lam) / π ^ M
        have hp1_eq : u * q0 = ellOf lam r1 := by
          have h1 : ellOf lam (π ^ M) * (u * q0) = ellOf lam ((π ^ M * a) ^ 2 - (π ^ M * b) ^ 2 * ellCubic lam) := by
            have hmul : ellOf lam (π ^ M) * (u * q0) = p0 * ellConj lam p0 := by dsimp only [p0, q0]; ring
            rw [hmul, ellConj_mul_self]
            have ⟨hc0, hc1⟩ := ellCoord_eq hp0_coord
            rw [hc0, hc1]
          have hπM_ne : ellOf lam (π ^ M) ≠ 0 :=
            (map_ne_zero_iff _ (ellOf lam).injective).mpr (zpow_ne_zero M hπ_ne)
          apply mul_left_cancel₀ hπM_ne
          rw [h1, ← map_mul, mul_div_cancel₀ _ (zpow_ne_zero M hπ_ne)]
        have hr1_ge : (0 : WithTop ℤ) ≤ (linearDVal c).val r1 := by
          rw [← hw_ext, ← hp1_eq, w.val_mul, hq0_val0, WithTop.coe_zero, add_zero]; exact hu
        have hDp1 : (0 : WithTop ℤ) ≤ w.val (ellDeriv lam (ellOf lam r1)) := by
          rw [ellDeriv_of, hw_ext]; exact linearDVal_deriv_nonneg c r1 hr1_ge
        have hDq0 : (0 : WithTop ℤ) ≤ w.val (ellDeriv lam q0) := by
          have ⟨hc0, hc1⟩ := ellCoord_eq hq0_coord
          exact hR_deriv q0 (by rw [hc0]; exact hp0_a) (by rw [hc1, (linearDVal c).val_neg]; exact hp0_b)
        have hu_div : u = ellOf lam r1 / q0 := (eq_div_iff hq0_ne).mpr hp1_eq
        have hq0_2 : w.valZ (q0 ^ 2) = 0 := by
          rw [w.valZ_pow hq0_ne 2, DVal.valZ_of_val w hq0_val0]; ring
        rw [hu_div, ellDeriv_div lam _ _ hq0_ne, w.val_div (pow_ne_zero 2 hq0_ne), hq0_2]
        simp only [neg_zero, WithTop.coe_zero, add_zero, sub_eq_add_neg]
        refine le_trans (le_min ?_ ?_) (w.val_add_ge _ _)
        · rw [w.val_mul, hq0_val0, WithTop.coe_zero, add_zero]; exact hDp1
        · rw [w.val_neg, w.val_mul, hw_ext]; exact add_nonneg hr1_ge hDq0
    have hH2 : ∀ u : EllFunc lam, u ≠ 0 → ellDeriv lam u ≠ 0 → w.valZ u - 1 - 0 ≤ w.valZ (ellDeriv lam u) := by
      intro u hu hDu
      let n := w.valZ u
      let πE := ellOf lam (RatFunc.X - RatFunc.C c)
      have hπE_val : w.val πE = (1 : ℤ) := by rw [hw_ext]; exact linearDVal_X_sub_C c
      have hπE_ne : πE ≠ 0 := fun h => by rw [h, w.val_zero] at hπE_val; exact WithTop.top_ne_coe hπE_val
      have hDπE : ellDeriv lam πE = 1 := by
        rw [ellDeriv_of]
        have hsub : ratFuncDeriv (RatFunc.X - RatFunc.C c) = 1 := by
          have h := ratFuncDeriv_add (RatFunc.X - RatFunc.C c) (RatFunc.C c)
          rw [sub_add_cancel, ratFuncDeriv_C, add_zero, ratFuncDeriv_X] at h; exact h.symm
        rw [hsub, map_one]
      let u0 := u * πE ^ (-n)
      have hu0_val : w.val u0 = (0 : ℤ) := by
        rw [w.val_mul, w.val_zpow hπE_ne, hπE_val, w.val_eq_valZ hu]
        exact_mod_cast (by ring : n + -n * 1 = 0)
      have hDu0 : (0 : WithTop ℤ) ≤ w.val (ellDeriv lam u0) := by
        simpa using hH1 u0 (by rw [hu0_val]; rfl)
      have hu_eq : u = πE ^ n * u0 := by
        dsimp only [u0]; rw [mul_comm u, ← mul_assoc, ← zpow_add₀ hπE_ne, add_neg_cancel, zpow_zero, one_mul]
      have hder : ellDeriv lam u = (n : EllFunc lam) * πE ^ (n - 1) * u0 + πE ^ n * ellDeriv lam u0 := by
        conv_lhs => rw [hu_eq]
        rw [ellDeriv_mul, ellDeriv_zpow lam πE hπE_ne n, hDπE, mul_one]
      have h1 : ((n - 1 : ℤ) : WithTop ℤ) ≤ w.val ((n : EllFunc lam) * πE ^ (n - 1) * u0) := by
        by_cases hn0 : (n : EllFunc lam) = 0
        · rw [hn0, zero_mul, zero_mul, w.val_zero]; exact le_top
        · have hnC : (n : EllFunc lam) = algebraMap ℂ (EllFunc lam) (n : ℂ) := by simp
          have hnC_ne : (n : ℂ) ≠ 0 := fun h => hn0 (by rw [hnC, h, map_zero])
          rw [w.val_mul, w.val_mul, hnC, hwC (n : ℂ) hnC_ne, w.val_zpow hπE_ne, hπE_val, hu0_val]
          exact_mod_cast (by omega : n - 1 ≤ 0 + (n - 1) * 1 + 0)
      have h2 : ((n - 1 : ℤ) : WithTop ℤ) ≤ w.val (πE ^ n * ellDeriv lam u0) := by
        rw [w.val_mul, w.val_zpow hπE_ne, hπE_val]
        exact le_trans (by exact_mod_cast (by omega : n - 1 ≤ n * 1 + 0)) (add_le_add_right hDu0 _)
      have htot := le_trans (le_min h1 h2) (w.val_add_ge _ _)
      rw [← hder, w.val_eq_valZ hDu] at htot
      have : n - 1 ≤ w.valZ (ellDeriv lam u) := by exact_mod_cast htot
      omega
    have hz1 := ell_holomorphic_diff_nonneg lam μ hμ0 hμ1 w hwC 0 hwY hH1 hH2 x y hxy hx_nc
    have hz2 : (0 : WithTop ℤ) ≤ w.val (ellConj lam z) := by
      rw [hz_conj, w.val_neg]
      exact ell_holomorphic_diff_nonneg lam μ hμ0 hμ1 w hwC 0 hwY hH1 hH2
        (ellConj lam x) (ellConj lam y) hxy_conj hx_nc_conj
    have ⟨ha, hb⟩ := hsymm_from_w w hz1 hz2
    rw [hw_ext] at ha hb
    exact ⟨ha, hb⟩
  -- Combine finite places: every c : ℂ is either in {0, 1, λ} (ramified) or outside (unramified)
  have hfin_all : ∀ c : ℂ,
      (0 : WithTop ℤ) ≤ (linearDVal c).val (2 * ellCoord0 lam z) ∧
      (0 : WithTop ℤ) ≤ (linearDVal c).val (ellCoord0 lam z ^ 2 - ellCoord1 lam z ^ 2 * ellCubic lam) := by
    intro c
    by_cases h0 : c = 0
    · subst h0
      apply hfin_ram 0
      unfold ellCubic
      rw [(linearDVal 0).val_mul, (linearDVal 0).val_mul]
      have hX : (linearDVal 0).val RatFunc.X = (1 : ℤ) := by
        simpa using linearDVal_X_sub_C 0
      have hX1 : (linearDVal 0).val (RatFunc.X - 1) = (0 : ℤ) := by
        rw [sub_eq_add_neg, (linearDVal 0).val_add_eq_right (by
          rw [(linearDVal 0).val_neg, (linearDVal 0).val_one, hX]; exact_mod_cast (by omega : (0 : ℤ) < 1)),
          (linearDVal 0).val_neg, (linearDVal 0).val_one]
      have hXl : (linearDVal 0).val (RatFunc.X - RatFunc.C lam) = (0 : ℤ) := by
        rw [sub_eq_add_neg, (linearDVal 0).val_add_eq_right (by
          rw [(linearDVal 0).val_neg, linearDVal_C 0 lam hlam0, hX]; exact_mod_cast (by omega : (0 : ℤ) < 1)),
          (linearDVal 0).val_neg, linearDVal_C 0 lam hlam0]
      rw [hX, hX1, hXl]; rfl
    by_cases h1 : c = 1
    · subst h1
      apply hfin_ram 1
      unfold ellCubic
      rw [(linearDVal 1).val_mul, (linearDVal 1).val_mul]
      have hX1 : (linearDVal 1).val (RatFunc.X - 1) = (1 : ℤ) := by
        rw [← map_one RatFunc.C]; exact linearDVal_X_sub_C 1
      have hX : (linearDVal 1).val RatFunc.X = (0 : ℤ) := by
        have h : (RatFunc.X : RatFunc ℂ) = 1 + (RatFunc.X - 1) := by ring
        rw [h, (linearDVal 1).val_add_eq_left (by
          rw [(linearDVal 1).val_one, hX1]; exact_mod_cast (by omega : (0 : ℤ) < 1)),
          (linearDVal 1).val_one]
      have hXl : (linearDVal 1).val (RatFunc.X - RatFunc.C lam) = (0 : ℤ) := by
        have h : RatFunc.X - RatFunc.C lam = RatFunc.C (1 - lam) + (RatFunc.X - 1) := by
          rw [map_sub, map_one]; ring
        rw [h, (linearDVal 1).val_add_eq_left (by
          rw [linearDVal_C 1 (1 - lam) (sub_ne_zero.mpr hlam1.symm), hX1]
          exact_mod_cast (by omega : (0 : ℤ) < 1)),
          linearDVal_C 1 (1 - lam) (sub_ne_zero.mpr hlam1.symm)]
      rw [hX, hX1, hXl]; rfl
    by_cases hl : c = lam
    · rw [hl]
      apply hfin_ram lam
      unfold ellCubic
      rw [(linearDVal lam).val_mul, (linearDVal lam).val_mul]
      have hXl : (linearDVal lam).val (RatFunc.X - RatFunc.C lam) = (1 : ℤ) := linearDVal_X_sub_C lam
      have hX : (linearDVal lam).val RatFunc.X = (0 : ℤ) := by
        have h : RatFunc.X = RatFunc.C lam + (RatFunc.X - RatFunc.C lam) := by ring
        rw [h, (linearDVal lam).val_add_eq_left (by
          rw [linearDVal_C lam lam hlam0, hXl]; exact_mod_cast (by omega : (0 : ℤ) < 1)),
          linearDVal_C lam lam hlam0]
      have hX1 : (linearDVal lam).val (RatFunc.X - 1) = (0 : ℤ) := by
        have h : RatFunc.X - 1 = RatFunc.C (lam - 1) + (RatFunc.X - RatFunc.C lam) := by
          rw [map_sub, map_one]; ring
        rw [h, (linearDVal lam).val_add_eq_left (by
          rw [linearDVal_C lam (lam - 1) (sub_ne_zero.mpr hlam1), hXl]
          exact_mod_cast (by omega : (0 : ℤ) < 1)),
          linearDVal_C lam (lam - 1) (sub_ne_zero.mpr hlam1)]
      rw [hX, hX1, hXl]; rfl
    exact hfin_unram c h0 h1 hl
  -- Infinite place (ramified, k = -2, 2k+1 = -3)
  have hinf_all :
      (0 : WithTop ℤ) ≤ inftyDVal.val (2 * ellCoord0 lam z) ∧
      (0 : WithTop ℤ) ≤ inftyDVal.val (ellCoord0 lam z ^ 2 - ellCoord1 lam z ^ 2 * ellCubic lam) := by
    have hf_inf : inftyDVal.val (ellCubic lam) = (2 * (-2 : ℤ) + 1 : ℤ) := by
      have hp : ellCubic lam = algebraMap ℂ[X] (RatFunc ℂ) (X * (X - 1) * (X - C lam)) := by
        simp [ellCubic, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      have hne : (X * (X - 1) * (X - C lam) : ℂ[X]) ≠ 0 :=
        mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero 1))
          (Polynomial.X_sub_C_ne_zero lam)
      rw [hp, inftyDVal_algebraMap _ hne]
      have hdeg : (X * (X - 1) * (X - C lam) : ℂ[X]).natDegree = 3 := by
        rw [← map_one C, Polynomial.natDegree_mul (mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero 1))
          (Polynomial.X_sub_C_ne_zero lam),
          Polynomial.natDegree_mul Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero 1),
          Polynomial.natDegree_X, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
      rw [hdeg]; rfl
    let w := ramifiedEllDVal lam inftyDVal (-2) hf_inf
    have hwC : ∀ a : ℂ, a ≠ 0 → w.val (algebraMap ℂ (EllFunc lam) a) = (0 : ℤ) := by
      intro a ha; rw [← ellOf_C, ramifiedEllDVal_of, inftyDVal_C a ha]; rfl
    have hwY : w.val (ellY lam) = ((-3 : ℤ) : WithTop ℤ) := by
      simpa using ramifiedEllDVal_Y lam inftyDVal (-2) hf_inf
    have hfrac_inf : (1 : WithTop ℤ) ≤ inftyDVal.val (ratFuncDeriv (ellCubic lam) / (2 * ellCubic lam)) := by
      by_cases hdf : ratFuncDeriv (ellCubic lam) = 0
      · rw [hdf, zero_div, DVal.val_zero]; exact le_top
      have h1 := inftyDVal_deriv_ge (ellCubic lam) (ellCubic_ne_zero lam) hdf
      have hv2f : inftyDVal.valZ (2 * ellCubic lam) = inftyDVal.valZ (ellCubic lam) := by
        rw [inftyDVal.valZ_mul two_ne_zero (ellCubic_ne_zero lam),
          DVal.valZ_of_val inftyDVal (by rw [show (2 : RatFunc ℂ) = RatFunc.C 2 by exact (map_ofNat RatFunc.C 2).symm]; exact inftyDVal_C 2 two_ne_zero)]; ring
      rw [inftyDVal.val_div (mul_ne_zero two_ne_zero (ellCubic_ne_zero lam)), hv2f, inftyDVal.val_eq_valZ hdf]
      exact WithTop.coe_le_coe.mpr (by omega : (1 : ℤ) ≤ inftyDVal.valZ (ratFuncDeriv (ellCubic lam)) + -inftyDVal.valZ (ellCubic lam))
    have hH1 : ∀ u : EllFunc lam, (0 : WithTop ℤ) ≤ w.val u → ((-(-3 : ℤ) : ℤ) : WithTop ℤ) ≤ w.val (ellDeriv lam u) := by
      intro u hu
      rw [ramifiedEllDVal_coord_ge] at hu
      have ha_ge : (0 : WithTop ℤ) ≤ inftyDVal.val (ellCoord0 lam u) := by
        have h := le_trans hu (min_le_left _ _)
        cases hv : inftyDVal.val (ellCoord0 lam u) with
        | top => exact le_top
        | coe n => rw [hv, mul2WT_coe] at h; have : 0 ≤ 2 * n := WithTop.coe_le_coe.mp h; exact WithTop.coe_le_coe.mpr (by omega : 0 ≤ n)
      have hb_ge : (2 : WithTop ℤ) ≤ inftyDVal.val (ellCoord1 lam u) := by
        have h := le_trans hu (min_le_right _ _)
        cases hv : inftyDVal.val (ellCoord1 lam u) with
        | top => exact le_top
        | coe n => rw [hv, mul2WT_coe] at h; have : 0 ≤ 2 * n + (2 * (-2) + 1) := WithTop.coe_le_coe.mp h; exact WithTop.coe_le_coe.mpr (by omega : 2 ≤ n)
      have h1 : ((3 : ℤ) : WithTop ℤ) ≤ mul2WT (inftyDVal.val (ratFuncDeriv (ellCoord0 lam u))) := by
        have hda := inftyDVal_deriv_nonneg (ellCoord0 lam u) ha_ge
        cases hv : inftyDVal.val (ratFuncDeriv (ellCoord0 lam u)) with
        | top => simp
        | coe n => rw [hv] at hda; have : 2 ≤ n := WithTop.coe_le_coe.mp hda; rw [mul2WT_coe]; exact WithTop.coe_le_coe.mpr (by omega : (3 : ℤ) ≤ 2 * n)
      have h2 : ((3 : ℤ) : WithTop ℤ) ≤ mul2WT (inftyDVal.val
          (ratFuncDeriv (ellCoord1 lam u) + ellCoord1 lam u * ratFuncDeriv (ellCubic lam) / (2 * ellCubic lam))) + ((-3 : ℤ) : WithTop ℤ) := by
        have hdb_ge : (3 : WithTop ℤ) ≤ inftyDVal.val (ratFuncDeriv (ellCoord1 lam u)) := by
          by_cases hdb : ratFuncDeriv (ellCoord1 lam u) = 0
          · rw [hdb, DVal.val_zero]; exact le_top
          have hb0 : ellCoord1 lam u ≠ 0 := fun h => hdb (by rw [h, ratFuncDeriv_zero])
          have hge := inftyDVal_deriv_ge (ellCoord1 lam u) hb0 hdb
          rw [inftyDVal.val_eq_valZ hb0] at hb_ge
          rw [inftyDVal.val_eq_valZ hdb]
          have : 2 ≤ inftyDVal.valZ (ellCoord1 lam u) := WithTop.coe_le_coe.mp hb_ge
          exact WithTop.coe_le_coe.mpr (by omega : (3 : ℤ) ≤ inftyDVal.valZ (ratFuncDeriv (ellCoord1 lam u)))
        have hterm_ge : (3 : WithTop ℤ) ≤ inftyDVal.val
            (ellCoord1 lam u * (ratFuncDeriv (ellCubic lam) / (2 * ellCubic lam))) := by
          rw [inftyDVal.val_mul]
          exact le_trans (by exact_mod_cast (by omega : (3 : ℤ) ≤ 2 + 1)) (add_le_add hb_ge hfrac_inf)
        have hsum := le_trans (le_min hdb_ge hterm_ge) (inftyDVal.val_add_ge _ _)
        rw [← mul_div_assoc] at hsum
        cases hv : inftyDVal.val _ with
        | top => simp
        | coe n => rw [hv] at hsum; have : 3 ≤ n := WithTop.coe_le_coe.mp hsum; rw [mul2WT_coe]; exact WithTop.coe_le_coe.mpr (by omega : (3 : ℤ) ≤ 2 * n + (-3))
      have hDu_eq : ellDeriv lam u =
          ellOf lam (ratFuncDeriv (ellCoord0 lam u)) +
            ellOf lam (ratFuncDeriv (ellCoord1 lam u) +
              ellCoord1 lam u * ratFuncDeriv (ellCubic lam) / (2 * ellCubic lam)) * ellY lam := by
        conv_lhs => rw [ellFunc_eq_coord lam u]
        exact extendDerivToEll_coord lam ratFuncDeriv _ _
      have ⟨hc0, hc1⟩ := ellCoord_eq hDu_eq
      rw [ramifiedEllDVal_coord_ge, hc0, hc1]
      exact le_min (by simpa using h1) (by simpa using h2)
    have hH2 : ∀ u : EllFunc lam, u ≠ 0 → ellDeriv lam u ≠ 0 → w.valZ u - 1 - (-3) ≤ w.valZ (ellDeriv lam u) := by
      intro u hu hDu
      have hwu := ramifiedEllDVal_coord_ge lam inftyDVal (-2) hf_inf u
      rw [w.val_eq_valZ hu] at hwu
      have h1 : ((w.valZ u + 2 : ℤ) : WithTop ℤ) ≤ mul2WT (inftyDVal.val (ratFuncDeriv (ellCoord0 lam u))) := by
        by_cases hda : ratFuncDeriv (ellCoord0 lam u) = 0
        · rw [hda, DVal.val_zero]; simp
        have ha0 : ellCoord0 lam u ≠ 0 := fun h => hda (by rw [h, ratFuncDeriv_zero])
        have hge := inftyDVal_deriv_ge (ellCoord0 lam u) ha0 hda
        have hle : ((w.valZ u : ℤ) : WithTop ℤ) ≤ mul2WT (inftyDVal.val (ellCoord0 lam u)) := by
          rw [hwu]; exact min_le_left _ _
        rw [inftyDVal.val_eq_valZ ha0] at hle
        rw [inftyDVal.val_eq_valZ hda]
        rw [mul2WT_coe] at hle; have : w.valZ u ≤ 2 * inftyDVal.valZ (ellCoord0 lam u) := WithTop.coe_le_coe.mp hle
        rw [mul2WT_coe]; exact WithTop.coe_le_coe.mpr (by omega : w.valZ u + 2 ≤ 2 * inftyDVal.valZ (ratFuncDeriv (ellCoord0 lam u)))
      have h2 : ((w.valZ u + 2 : ℤ) : WithTop ℤ) ≤ mul2WT (inftyDVal.val
          (ratFuncDeriv (ellCoord1 lam u) + ellCoord1 lam u * ratFuncDeriv (ellCubic lam) / (2 * ellCubic lam))) + ((-3 : ℤ) : WithTop ℤ) := by
        have hle : ((w.valZ u : ℤ) : WithTop ℤ) ≤ mul2WT (inftyDVal.val (ellCoord1 lam u)) + (-3 : ℤ) := by
          rw [hwu]; simpa using min_le_right _ _
        by_cases hb0 : ellCoord1 lam u = 0
        · rw [hb0, ratFuncDeriv_zero, zero_mul, zero_div, add_zero, DVal.val_zero]; simp
        rw [inftyDVal.val_eq_valZ hb0] at hle
        rw [mul2WT_coe] at hle; have hbv : w.valZ u ≤ 2 * inftyDVal.valZ (ellCoord1 lam u) + (-3) := WithTop.coe_le_coe.mp hle
        have hdb_ge : ((inftyDVal.valZ (ellCoord1 lam u) + 1 : ℤ) : WithTop ℤ) ≤
            inftyDVal.val (ratFuncDeriv (ellCoord1 lam u)) := by
          by_cases hdb : ratFuncDeriv (ellCoord1 lam u) = 0
          · rw [hdb, DVal.val_zero]; exact le_top
          rw [inftyDVal.val_eq_valZ hdb]
          exact_mod_cast inftyDVal_deriv_ge (ellCoord1 lam u) hb0 hdb
        have hterm_ge : ((inftyDVal.valZ (ellCoord1 lam u) + 1 : ℤ) : WithTop ℤ) ≤
            inftyDVal.val (ellCoord1 lam u * (ratFuncDeriv (ellCubic lam) / (2 * ellCubic lam))) := by
          rw [inftyDVal.val_mul, inftyDVal.val_eq_valZ hb0]
          have h1 : ((inftyDVal.valZ (ellCoord1 lam u) + 1 : ℤ) : WithTop ℤ) =
              ((inftyDVal.valZ (ellCoord1 lam u) : ℤ) : WithTop ℤ) + (1 : WithTop ℤ) := rfl
          rw [h1]
          exact add_le_add_right hfrac_inf _
        have hsum := le_trans (le_min hdb_ge hterm_ge) (inftyDVal.val_add_ge _ _)
        rw [← mul_div_assoc] at hsum
        cases hv : inftyDVal.val _ with
        | top => simp
        | coe n => rw [hv] at hsum; have : inftyDVal.valZ (ellCoord1 lam u) + 1 ≤ n := by exact_mod_cast hsum
                   rw [mul2WT_coe]; exact WithTop.coe_le_coe.mpr (by omega : w.valZ u + 2 ≤ 2 * n + (-3))
      have hDu_eq : ellDeriv lam u =
          ellOf lam (ratFuncDeriv (ellCoord0 lam u)) +
            ellOf lam (ratFuncDeriv (ellCoord1 lam u) +
              ellCoord1 lam u * ratFuncDeriv (ellCubic lam) / (2 * ellCubic lam)) * ellY lam := by
        conv_lhs => rw [ellFunc_eq_coord lam u]
        exact extendDerivToEll_coord lam ratFuncDeriv _ _
      have ⟨hc0, hc1⟩ := ellCoord_eq hDu_eq
      have htot : ((w.valZ u + 2 : ℤ) : WithTop ℤ) ≤ w.val (ellDeriv lam u) := by
        rw [ramifiedEllDVal_coord_ge, hc0, hc1]; exact le_min h1 (by simpa using h2)
      rw [w.val_eq_valZ hDu] at htot
      have : w.valZ u + 2 ≤ w.valZ (ellDeriv lam u) := by exact_mod_cast htot
      omega
    have hz1 := ell_holomorphic_diff_nonneg lam μ hμ0 hμ1 w hwC (-3) hwY hH1 hH2 x y hxy hx_nc
    have hz2 : (0 : WithTop ℤ) ≤ w.val (ellConj lam z) := by
      rw [hz_conj, w.val_neg]
      exact ell_holomorphic_diff_nonneg lam μ hμ0 hμ1 w hwC (-3) hwY hH1 hH2
        (ellConj lam x) (ellConj lam y) hxy_conj hx_nc_conj
    have ⟨ha, hb⟩ := hsymm_from_w w hz1 hz2
    rw [ramifiedEllDVal_of] at ha hb
    constructor
    · cases hv : inftyDVal.val (2 * ellCoord0 lam z) with
      | top => exact le_top
      | coe n => rw [hv, mul2WT_coe] at ha; have : 0 ≤ 2 * n := WithTop.coe_le_coe.mp ha; exact WithTop.coe_le_coe.mpr (by omega : 0 ≤ n)
    · cases hv : inftyDVal.val (ellCoord0 lam z ^ 2 - ellCoord1 lam z ^ 2 * ellCubic lam) with
      | top => exact le_top
      | coe n => rw [hv, mul2WT_coe] at hb; have : 0 ≤ 2 * n := WithTop.coe_le_coe.mp hb; exact WithTop.coe_le_coe.mpr (by omega : 0 ≤ n)
  -- Conclude 2 * a and a^2 - b^2 * f are complex constants!
  obtain ⟨c1, hc1⟩ := ratFunc_eq_C_of_no_poles (2 * ellCoord0 lam z)
    (fun c => (hfin_all c).1) hinf_all.1
  obtain ⟨c2, hc2⟩ := ratFunc_eq_C_of_no_poles (ellCoord0 lam z ^ 2 - ellCoord1 lam z ^ 2 * ellCubic lam)
    (fun c => (hfin_all c).2) hinf_all.2
  have ha_eq : ellCoord0 lam z = RatFunc.C (c1 / 2) := by
    rw [map_div₀, map_ofNat, eq_div_iff two_ne_zero]; linear_combination hc1
  have hb_zero : ellCoord1 lam z = 0 := by
    by_contra hbnz
    have hbf : ellCoord1 lam z ^ 2 * ellCubic lam = RatFunc.C ((c1 / 2) ^ 2 - c2) := by
      rw [map_sub, map_pow, ← ha_eq]; linear_combination -hc2
    have hc_ne : (c1 / 2) ^ 2 - c2 ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hbf
      exact (mul_ne_zero (pow_ne_zero 2 hbnz) (ellCubic_ne_zero lam)) hbf
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((c1 / 2) ^ 2 - c2) (n := 2) (by omega)
    apply ellCubic_not_square lam
    refine ⟨RatFunc.C s / ellCoord1 lam z, ?_⟩
    rw [← hs, map_pow] at hbf
    field_simp [hbnz]
    linear_combination hbf
  have hz_eq : z = algebraMap ℂ (EllFunc lam) (c1 / 2) := by
    rw [ellFunc_eq_coord lam z, ha_eq, hb_zero, map_zero, zero_mul, add_zero, ellOf_C]
  have hz_ne : z ≠ 0 := by
    have hDx : ellDeriv lam x ≠ 0 := fun h => by
      obtain ⟨c, hc⟩ := (ellDeriv_eq_zero_iff lam x).mp h; exact hx_nc c hc
    have hy : y ≠ 0 := fun h => by
      rw [h, zero_pow two_ne_zero] at hxy
      rcases mul_eq_zero.mp hxy.symm with h1 | h2
      · rcases mul_eq_zero.mp h1 with h0 | h1'
        · exact hx_nc 0 (by simpa using h0)
        · exact hx_nc 1 (by simpa [sub_eq_zero] using h1')
      · exact hx_nc μ (sub_eq_zero.mp h2)
    exact mul_ne_zero (div_ne_zero hDx hy) (ellY_ne_zero lam)
  have hc1_ne : c1 / 2 ≠ 0 := fun h => hz_ne (by rw [hz_eq, h, map_zero])
  exact ⟨c1 / 2, hc1_ne, hz_eq⟩

end MO306413

-- ============================================================================
-- SECTION 5B-2B: Kodaira-Spencer ODE + Trace -> ell_point_implies_algebraic
-- ============================================================================

namespace MO306413

open Polynomial Classical

/-- Transcendence of a non-constant element of a `ℂ`-algebra field over `ℂ`. -/
lemma eval₂_injective_of_not_mem_complex {E : Type*} [Field E] [Algebra ℂ E]
    (x : E) (hx_nc : ∀ c : ℂ, x ≠ algebraMap ℂ E c) :
    Function.Injective (Polynomial.eval₂RingHom (algebraMap ℂ E) x) := by
  have hzero : ∀ (n : ℕ) (p : ℂ[X]), p.natDegree ≤ n →
      p.eval₂ (algebraMap ℂ E) x = 0 → p = 0 := by
    intro n
    induction n with
    | zero =>
      intro p hdeg hp
      have hpC : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
      rw [hpC, Polynomial.eval₂_C] at hp
      have hc0 : p.coeff 0 = 0 := (algebraMap ℂ E).injective (by rw [map_zero]; exact hp)
      rw [hpC, hc0, map_zero]
    | succ n ih =>
      intro p hdeg hp
      by_cases hp0 : p = 0
      · exact hp0
      · by_cases hdeg0 : p.natDegree = 0
        · exact ih p (by omega) hp
        · have hdeg_ne : p.degree ≠ 0 := fun h =>
            hdeg0 (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h))
          obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hdeg_ne
          obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
          have hq0 : q ≠ 0 := fun h => hp0 (by rw [hq, h, mul_zero])
          have hqdeg : q.natDegree ≤ n := by
            have hd := congrArg Polynomial.natDegree hq
            rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq0,
              Polynomial.natDegree_X_sub_C] at hd
            omega
          rw [hq, Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C] at hp
          rcases mul_eq_zero.mp hp with h1 | h2
          · exact absurd (sub_eq_zero.mp h1) (hx_nc r)
          · exact absurd (ih q hqdeg h2) hq0
  intro p q hpq
  have hsub : (p - q).eval₂ (algebraMap ℂ E) x = 0 := by
    rw [Polynomial.eval₂_sub]
    exact sub_eq_zero.mpr hpq
  exact sub_eq_zero.mp (hzero (p - q).natDegree (p - q) (le_refl _) hsub)

/-- Main Section 5B theorem: if `E_μ` has a non-constant rational point over `EllFunc lam`,
then `μ` is algebraic over `ℚ(lam)`. -/
theorem ell_point_implies_algebraic (lam μ : ℂ)
    (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1) (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1)
    (x y : EllFunc lam)
    (hxy : y ^ 2 = x * (x - 1) * (x - algebraMap ℂ (EllFunc lam) μ))
    (hx_nc : ∀ c : ℂ, x ≠ algebraMap ℂ (EllFunc lam) c) :
    IsAlgebraic (IntermediateField.adjoin ℚ ({lam} : Set ℂ)).toSubfield μ := by
  let F0 : Subfield ℂ := (IntermediateField.adjoin ℚ ({lam} : Set ℂ)).toSubfield
  by_contra hnotalg
  have htr : ∀ p : F0[X], p.eval₂ F0.subtype μ = 0 → p = 0 := by
    intro p hp
    by_contra hp0
    exact hnotalg ⟨p, hp0, hp⟩
  -- Step 1: Derivation δ : ℂ → ℂ with δ|_{F0} = 0 and δ μ = 1
  obtain ⟨δ, hδ_add, hδ_mul, hδ_F0, hδ_μ⟩ := exists_derivation_of_transcendental F0 μ htr
  have hδ0 : δ 0 = 0 := by have h := hδ_add 0 0; rw [add_zero] at h; linear_combination -h
  have hδ1 : δ 1 = 0 := by have h := hδ_mul 1 1; simp only [mul_one, one_mul] at h; linear_combination -h
  have hδ_lam : δ lam = 0 :=
    hδ_F0 lam (IntermediateField.subset_adjoin ℚ ({lam} : Set ℂ) (Set.mem_singleton lam))
  -- Step 2: Holomorphic differential constancy (D x / y) * Y_E = C0 ∈ ℂˣ
  obtain ⟨C0, hC0_ne, hC0_eq⟩ := ell_holomorphic_diff_const lam μ hlam0 hlam1 hμ0 hμ1 x y hxy hx_nc
  let D : EllFunc lam → EllFunc lam := ellDeriv lam
  let Dc : EllFunc lam → EllFunc lam := ellCoeffDeriv lam δ
  have hDc_add : ∀ u v, Dc (u + v) = Dc u + Dc v := ellCoeffDeriv_add lam δ hδ0 hδ_add hδ_mul
  have hDc_mul : ∀ u v, Dc (u * v) = Dc u * v + u * Dc v := ellCoeffDeriv_mul lam δ hδ0 hδ_add hδ_mul
  have hDc_sub : ∀ u v, Dc (u - v) = Dc u - Dc v := fun u v => by
    have h := hDc_add (u - v) v; rw [sub_add_cancel] at h; linear_combination h.symm
  have hDc_alg : ∀ c : ℂ, Dc (algebraMap ℂ (EllFunc lam) c) = algebraMap ℂ (EllFunc lam) (δ c) :=
    ellCoeffDeriv_algebraMap lam δ hδ0 hδ_add hδ_mul
  have hDc_one : Dc 1 = 0 := by
    rw [← map_one (algebraMap ℂ (EllFunc lam)), hDc_alg, hδ1, map_zero]
  have hDc_fLam : Dc (ellOf lam (ellCubic lam)) = 0 := by
    dsimp only [Dc]
    rw [ellCoeffDeriv_of lam δ hδ0 hδ_add hδ_mul,
      ratFuncCoeffDeriv_ellCubic_eq_zero lam δ hδ0 hδ_add hδ_mul hδ_lam, map_zero]
  have hcomm : ∀ u, D (Dc u) = Dc (D u) :=
    ellCoeffDeriv_comm_ellDeriv lam δ hδ0 hδ_add hδ_mul hδ_lam
  -- Nonzero facts
  have hDx_ne : D x ≠ 0 := fun h => by
    obtain ⟨c, hc⟩ := (ellDeriv_eq_zero_iff lam x).mp h; exact hx_nc c hc
  have hx0 : x ≠ 0 := fun h => hx_nc 0 (by simpa using h)
  have hx1 : x - 1 ≠ 0 := fun h => hx_nc 1 (by simpa [sub_eq_zero] using h)
  have hxμ : x - algebraMap ℂ (EllFunc lam) μ ≠ 0 := fun h => hx_nc μ (sub_eq_zero.mp h)
  let fμ : EllFunc lam := x * (x - 1) * (x - algebraMap ℂ (EllFunc lam) μ)
  let fμ' : EllFunc lam :=
    (x - 1) * (x - algebraMap ℂ (EllFunc lam) μ) +
    x * (x - algebraMap ℂ (EllFunc lam) μ) +
    x * (x - 1)
  have hfμ_ne : fμ ≠ 0 := mul_ne_zero (mul_ne_zero hx0 hx1) hxμ
  have hC0_alg_ne : algebraMap ℂ (EllFunc lam) C0 ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℂ (EllFunc lam)).injective).mpr hC0_ne
  have hy_ne : y ≠ 0 := fun h => hfμ_ne (by dsimp only [fμ]; rw [← hxy, h]; simp)
  -- Key squared relation: (D x)^2 * ellOf (ellCubic lam) = C0^2 * fμ
  have hsq_rel : (D x) ^ 2 * ellOf lam (ellCubic lam) =
      (algebraMap ℂ (EllFunc lam) C0) ^ 2 * fμ := by
    have h1 := congrArg (· ^ 2) hC0_eq
    simp only [mul_pow, div_pow, ellY_sq, hxy] at h1
    have h2 := congrArg (· * fμ) h1
    dsimp only [fμ] at h2 ⊢
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hfμ_ne] at h2
    linear_combination h2
  -- Step 3: Differentiate hsq_rel with Dc and derive the Kodaira-Spencer ODE for g
  let Dx : EllFunc lam → EllFunc lam := fun u => D u / D x
  have hDx_add : ∀ u v, Dx (u + v) = Dx u + Dx v := fun u v => by
    dsimp only [Dx, D]; rw [ellDeriv_add, add_div]
  have hDx_mul : ∀ u v, Dx (u * v) = Dx u * v + u * Dx v := fun u v => by
    dsimp only [Dx, D]; rw [ellDeriv_mul]; field_simp [show ellDeriv lam x ≠ 0 from hDx_ne]
  have hDx_sub : ∀ u v, Dx (u - v) = Dx u - Dx v := fun u v => by
    dsimp only [Dx, D]; rw [ellDeriv_sub, sub_div]
  have hDx_div : ∀ u v, v ≠ 0 → Dx (u / v) = (Dx u * v - u * Dx v) / v ^ 2 := fun u v hv => by
    dsimp only [Dx, D]; rw [ellDeriv_div lam u v hv]; field_simp [show ellDeriv lam x ≠ 0 from hDx_ne, hv]
  have hDx_x : Dx x = 1 := div_self hDx_ne
  have hDx_alg : ∀ c : ℂ, Dx (algebraMap ℂ (EllFunc lam) c) = 0 := fun c => by
    dsimp only [Dx, D]; rw [ellDeriv_algebraMap, zero_div]
  have hDx_one : Dx 1 = 0 := by dsimp only [Dx, D]; rw [ellDeriv_one, zero_div]
  have hDx_fμ : Dx fμ = fμ' := by
    dsimp only [fμ, fμ']
    rw [hDx_mul, hDx_mul, hDx_sub, hDx_sub, hDx_x, hDx_one, hDx_alg]
    ring
  have hDc_fμ : Dc fμ = fμ' * Dc x - x * (x - 1) := by
    dsimp only [fμ, fμ']
    rw [hDc_mul, hDc_mul, hDc_sub, hDc_sub, hDc_one, hDc_alg, hδ_μ, map_one]
    ring
  have hDc_sq_rel := congrArg Dc hsq_rel
  rw [hDc_mul, hDc_fLam, mul_zero, add_zero, sq, hDc_mul, ← hcomm x,
    hDc_mul, sq, hDc_mul, hDc_alg, hDc_fμ] at hDc_sq_rel
  -- Deduce 2 * Dx (Dc x) = 2 * (δ C0 / C0) + (fμ' / fμ) * Dc x - 1 / (x - μ)
  have hDx_px : 2 * Dx (Dc x) =
      2 * algebraMap ℂ (EllFunc lam) (δ C0 / C0) + (fμ' / fμ) * Dc x -
        1 / (x - algebraMap ℂ (EllFunc lam) μ) := by
    have hD_px : D (Dc x) = D x * Dx (Dc x) := by dsimp only [Dx]; rw [mul_div_cancel₀ _ hDx_ne]
    rw [hD_px] at hDc_sq_rel
    have hsub1 : D x * (D x * ellOf lam (ellCubic lam)) = (algebraMap ℂ (EllFunc lam) C0) ^ 2 * fμ := by
      linear_combination hsq_rel
    have hstep : algebraMap ℂ (EllFunc lam) C0 *
        (2 * Dx (Dc x) * algebraMap ℂ (EllFunc lam) C0 * fμ -
          (2 * algebraMap ℂ (EllFunc lam) (δ C0) * fμ +
            algebraMap ℂ (EllFunc lam) C0 * fμ' * Dc x -
            algebraMap ℂ (EllFunc lam) C0 * (x * (x - 1)))) = 0 := by
      linear_combination hDc_sq_rel - 2 * Dx (Dc x) * hsub1
    have hstep2 : 2 * Dx (Dc x) * algebraMap ℂ (EllFunc lam) C0 * fμ =
        2 * algebraMap ℂ (EllFunc lam) (δ C0) * fμ +
        algebraMap ℂ (EllFunc lam) C0 * fμ' * Dc x -
        algebraMap ℂ (EllFunc lam) C0 * (x * (x - 1)) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hstep).resolve_left hC0_alg_ne)
    rw [map_div₀]
    field_simp [hC0_alg_ne, hfμ_ne, hxμ]
    have hfμ_def : fμ = x * (x - 1) * (x - algebraMap ℂ (EllFunc lam) μ) := rfl
    linear_combination (x - algebraMap ℂ (EllFunc lam) μ) * hstep2 +
      algebraMap ℂ (EllFunc lam) C0 * hfμ_def
  -- Define g and verify 2 * fμ * Dx g + fμ' * g = 2*A + 2*B*x
  let g : EllFunc lam :=
    algebraMap ℂ (EllFunc lam) (μ * (μ - 1)) * (Dc x / fμ) -
      1 / (x - algebraMap ℂ (EllFunc lam) μ)
  let A : ℂ := μ * (μ - 1) * (δ C0 / C0) + μ / 2
  let B : ℂ := -1 / 2
  have hDx_g : Dx g =
      algebraMap ℂ (EllFunc lam) (μ * (μ - 1)) * ((Dx (Dc x) * fμ - Dc x * fμ') / fμ ^ 2) +
        1 / (x - algebraMap ℂ (EllFunc lam) μ) ^ 2 := by
    dsimp only [g]
    rw [hDx_sub, hDx_mul, hDx_alg, zero_mul, zero_add,
      hDx_div _ _ hfμ_ne, hDx_fμ,
      hDx_div _ _ hxμ, hDx_one, zero_mul, zero_sub, hDx_sub, hDx_x, hDx_alg, sub_zero]
    ring
  have hks_ell : 2 * fμ * Dx g + fμ' * g =
      algebraMap ℂ (EllFunc lam) (2 * A) + algebraMap ℂ (EllFunc lam) (2 * B) * x := by
    rw [hDx_g]
    dsimp only [g, A, B]
    have hμ_alg : algebraMap ℂ (EllFunc lam) (μ * (μ - 1)) =
        algebraMap ℂ (EllFunc lam) μ * (algebraMap ℂ (EllFunc lam) μ - 1) := by
      simp [map_mul, map_sub]
    have hA_alg : algebraMap ℂ (EllFunc lam) (2 * (μ * (μ - 1) * (δ C0 / C0) + μ / 2)) =
        2 * algebraMap ℂ (EllFunc lam) (μ * (μ - 1)) * algebraMap ℂ (EllFunc lam) (δ C0 / C0) +
          algebraMap ℂ (EllFunc lam) μ := by
      have h : (2 : ℂ) * (μ * (μ - 1) * (δ C0 / C0) + μ / 2) =
          2 * (μ * (μ - 1)) * (δ C0 / C0) + μ := by ring
      rw [h, map_add, map_mul, map_mul, map_ofNat]
    have hB_alg : algebraMap ℂ (EllFunc lam) (2 * (-1 / 2)) = -1 := by
      have h : (2 : ℂ) * (-1 / 2) = -1 := by norm_num
      rw [h, map_neg, map_one]
    rw [hA_alg, hB_alg]
    have h2ne : (2 : EllFunc lam) ≠ 0 := by
      intro h
      have h' : algebraMap ℂ (EllFunc lam) (2 : ℂ) = 0 := by rw [map_ofNat]; exact h
      have h0 : (2 : ℂ) = 0 := (map_eq_zero_iff _ (algebraMap ℂ (EllFunc lam)).injective).mp h'
      norm_num at h0
    have hDx_px' : Dx (Dc x) =
        algebraMap ℂ (EllFunc lam) (δ C0 / C0) + (fμ' / fμ) * Dc x / 2 -
          1 / (x - algebraMap ℂ (EllFunc lam) μ) / 2 := by
      apply mul_left_cancel₀ h2ne
      rw [hDx_px]
      field_simp [h2ne]
    rw [hDx_px']
    dsimp only [fμ, fμ']
    rw [hμ_alg]
    field_simp [hx0, hx1, hxμ, h2ne]
    ring
  -- Step 4: Embed RatFunc ℂ →+* EllFunc lam via x, prove FiniteDimensional
  let ev_x : ℂ[X] →+* EllFunc lam := Polynomial.eval₂RingHom (algebraMap ℂ (EllFunc lam)) x
  have hev_inj : Function.Injective ev_x := eval₂_injective_of_not_mem_complex x hx_nc
  let ι_x : RatFunc ℂ →+* EllFunc lam := IsFractionRing.lift (g := ev_x) hev_inj
  have hι_alg : ∀ p : ℂ[X], ι_x (algebraMap ℂ[X] (RatFunc ℂ) p) = ev_x p :=
    IsFractionRing.lift_algebraMap hev_inj
  have hι_C : ∀ c : ℂ, ι_x (RatFunc.C c) = algebraMap ℂ (EllFunc lam) c := fun c => by
    rw [← RatFunc.algebraMap_C, hι_alg]; simp [ev_x]
  have hι_X : ι_x RatFunc.X = x := by
    rw [← RatFunc.algebraMap_X, hι_alg]; simp [ev_x]
  let _ : Algebra (RatFunc ℂ) (EllFunc lam) := ι_x.toAlgebra
  have halg_eq : ∀ r : RatFunc ℂ, algebraMap (RatFunc ℂ) (EllFunc lam) r = ι_x r := fun _ => rfl
  -- Prove FiniteDimensional (RatFunc ℂ) (EllFunc lam)
  let X_E : EllFunc lam := ellOf lam RatFunc.X
  have hXE_int : IsIntegral (RatFunc ℂ) X_E := by
    -- x satisfies x^2 - (2a)*x + (a^2 - b^2 f_Lam) = 0 over RatFunc ℂ (in X_E)
    let a := ellCoord0 lam x; let b := ellCoord1 lam x
    let r1 : RatFunc ℂ := 2 * a
    let r2 : RatFunc ℂ := a ^ 2 - b ^ 2 * ellCubic lam
    have hx_quad : x ^ 2 - ellOf lam r1 * x + ellOf lam r2 = 0 := by
      have h1 : x + ellConj lam x = ellOf lam r1 := ellConj_add_self lam x
      have h2 : x * ellConj lam x = ellOf lam r2 := ellConj_mul_self lam x
      linear_combination x * h1 - h2
    -- Clear denominators in ℂ[X]
    let P2 : ℂ[X] := r1.denom * r2.denom
    let P1 : ℂ[X] := -(r1.num * r2.denom)
    let P0 : ℂ[X] := r2.num * r1.denom
    have hP2_ne : P2 ≠ 0 := mul_ne_zero (RatFunc.denom_ne_zero r1) (RatFunc.denom_ne_zero r2)
    have hrel_E : ellOf lam (algebraMap ℂ[X] (RatFunc ℂ) P2) * x ^ 2 +
        ellOf lam (algebraMap ℂ[X] (RatFunc ℂ) P1) * x +
        ellOf lam (algebraMap ℂ[X] (RatFunc ℂ) P0) = 0 := by
      have hr1 := ratFunc_num_eq_mul_denom r1
      have hr2 := ratFunc_num_eq_mul_denom r2
      have h1 : algebraMap ℂ[X] (RatFunc ℂ) P1 = -algebraMap ℂ[X] (RatFunc ℂ) P2 * r1 := by
        dsimp only [P1, P2]; simp only [map_neg, map_mul, hr1]; ring
      have h0 : algebraMap ℂ[X] (RatFunc ℂ) P0 = algebraMap ℂ[X] (RatFunc ℂ) P2 * r2 := by
        dsimp only [P0, P2]; simp only [map_mul, hr2]; ring
      simp only [h1, h0, map_mul, map_neg]
      linear_combination ellOf lam (algebraMap ℂ[X] (RatFunc ℂ) P2) * hx_quad
    -- Build nonzero polynomial Q : (RatFunc ℂ)[X] with aeval X_E Q = 0
    let N := max P2.natDegree (max P1.natDegree P0.natDegree) + 1
    let Q : (RatFunc ℂ)[X] := ∑ i ∈ Finset.range N,
      Polynomial.monomial i
        (RatFunc.C (P2.coeff i) * RatFunc.X ^ 2 +
          RatFunc.C (P1.coeff i) * RatFunc.X +
          RatFunc.C (P0.coeff i))
    have hQ_ne : Q ≠ 0 := by
      intro hQ0
      have hc := congrArg (fun p => p.coeff P2.natDegree) hQ0
      rw [Polynomial.coeff_zero] at hc
      dsimp only [Q] at hc
      rw [Polynomial.finsetSum_coeff] at hc
      have hmem : P2.natDegree ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single P2.natDegree] at hc
      · simp only [Polynomial.coeff_monomial, ↓reduceIte] at hc
        -- hc : RatFunc.C (P2.leadingCoeff) * X^2 + RatFunc.C (P1.coeff d) * X + RatFunc.C (P0.coeff d) = 0
        have hpoly : algebraMap ℂ[X] (RatFunc ℂ)
            (C (P2.coeff P2.natDegree) * X ^ 2 + C (P1.coeff P2.natDegree) * X + C (P0.coeff P2.natDegree)) = 0 := by
          simpa [map_add, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X] using hc
        have hp0 : C (P2.coeff P2.natDegree) * X ^ 2 + C (P1.coeff P2.natDegree) * X + C (P0.coeff P2.natDegree) = 0 :=
          IsFractionRing.injective ℂ[X] (RatFunc ℂ) (by rwa [map_zero])
        have h2 := congrArg (fun p : ℂ[X] => p.coeff 2) hp0
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h2
        norm_num at h2
        exact hP2_ne h2
      · intro b _ hb; simp [Polynomial.coeff_monomial, hb]
      · intro h; exact absurd hmem h
    have hQ_eval : Polynomial.aeval X_E Q = 0 := by
      have heval_poly : ∀ (p : ℂ[X]), p.natDegree < N →
          ellOf lam (algebraMap ℂ[X] (RatFunc ℂ) p) =
            ∑ i ∈ Finset.range N, algebraMap ℂ (EllFunc lam) (p.coeff i) * X_E ^ i := by
        intro p hpN
        have hp_sum : p = ∑ i ∈ Finset.range N, Polynomial.monomial i (p.coeff i) := by
          ext k
          rw [Polynomial.finsetSum_coeff]
          by_cases hk : k < N
          · rw [Finset.sum_eq_single k]
            · simp
            · intro b _ hbk; simp [Polynomial.coeff_monomial, hbk]
            · intro h; exact absurd (Finset.mem_range.mpr hk) h
          · rw [Finset.sum_eq_zero]
            · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            · intro b hb; have hbk : b ≠ k := by have := Finset.mem_range.mp hb; omega
              simp [Polynomial.coeff_monomial, hbk]
        conv_lhs => rw [hp_sum]
        rw [map_sum, map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
          RatFunc.algebraMap_X, map_mul, map_pow, ellOf_C]
      dsimp only [Q]
      rw [map_sum]
      have hterm : ∀ i ∈ Finset.range N,
          Polynomial.aeval X_E (Polynomial.monomial i
            (RatFunc.C (P2.coeff i) * RatFunc.X ^ 2 +
              RatFunc.C (P1.coeff i) * RatFunc.X +
              RatFunc.C (P0.coeff i))) =
          (algebraMap ℂ (EllFunc lam) (P2.coeff i) * X_E ^ i) * x ^ 2 +
          (algebraMap ℂ (EllFunc lam) (P1.coeff i) * X_E ^ i) * x +
          (algebraMap ℂ (EllFunc lam) (P0.coeff i) * X_E ^ i) := by
        intro i _
        rw [Polynomial.aeval_monomial, halg_eq]
        simp only [map_add, map_mul, map_pow, hι_C, hι_X]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul,
        ← heval_poly P2 (by omega), ← heval_poly P1 (by omega), ← heval_poly P0 (by omega)]
      exact hrel_E
    exact (IsAlgebraic.isIntegral ⟨Q, hQ_ne, hQ_eval⟩)
  have hY_int : IsIntegral (RatFunc ℂ) (ellY lam) := by
    -- ellY lam ^ 2 = X_E * (X_E - 1) * (X_E - lam), which is integral over RatFunc ℂ
    have hfLam_int : IsIntegral (RatFunc ℂ) (ellOf lam (ellCubic lam)) := by
      have h1 : ellOf lam (ellCubic lam) =
          X_E * (X_E - 1) * (X_E - algebraMap (RatFunc ℂ) (EllFunc lam) (RatFunc.C lam)) := by
        unfold ellCubic
        simp only [map_mul, map_sub, map_one, halg_eq, hι_C, ← ellOf_C]
        rfl
      rw [h1]
      exact (hXE_int.mul (hXE_int.sub isIntegral_one)).mul (hXE_int.sub isIntegral_algebraMap)
    -- ellY lam satisfies T^2 - ellOf (ellCubic lam) = 0, so integral over any subalgebra containing ellOf (ellCubic lam)
    have hsq_int : IsIntegral (RatFunc ℂ) (ellY lam ^ 2) := by rwa [ellY_sq]
    obtain ⟨p, hp_monic, hp_eval⟩ := hsq_int
    refine ⟨p.comp (X ^ 2), ?_, ?_⟩
    · exact hp_monic.comp (Polynomial.monic_X_pow 2) (by simp)
    · rw [Polynomial.eval₂_comp, Polynomial.eval₂_X_pow]; exact hp_eval
  have hfin_dim : FiniteDimensional (RatFunc ℂ) (EllFunc lam) := by
    let Ktop := IntermediateField.adjoin (RatFunc ℂ) ({X_E, ellY lam} : Set (EllFunc lam))
    have hKtop_fin : FiniteDimensional (RatFunc ℂ) Ktop := by
      apply IntermediateField.finiteDimensional_adjoin
      intro z hz
      rcases hz with rfl | rfl
      · exact hXE_int
      · exact hY_int
    have hKtop_eq : Ktop = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hXE_mem : X_E ∈ Ktop :=
        IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
      have hY_mem : ellY lam ∈ Ktop :=
        IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hC_mem : ∀ c : ℂ, algebraMap ℂ (EllFunc lam) c ∈ Ktop := fun c => by
        rw [← hι_C c, ← halg_eq]; exact IntermediateField.algebraMap_mem Ktop (RatFunc.C c)
      have hpoly_mem : ∀ p : ℂ[X], ellOf lam (algebraMap ℂ[X] (RatFunc ℂ) p) ∈ Ktop := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p q hp hq => rw [map_add, map_add]; exact Ktop.add_mem hp hq
        | monomial n c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
            RatFunc.algebraMap_X, map_mul, map_pow, ellOf_C]
          exact Ktop.mul_mem (hC_mem c) (pow_mem hXE_mem n)
      have hrat_mem : ∀ r : RatFunc ℂ, ellOf lam r ∈ Ktop := by
        intro r
        have hdz' : algebraMap ℂ[X] (RatFunc ℂ) r.denom ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr (RatFunc.denom_ne_zero r)
        have hr_eq : r = algebraMap ℂ[X] (RatFunc ℂ) r.num / algebraMap ℂ[X] (RatFunc ℂ) r.denom :=
          (eq_div_iff hdz').mpr (ratFunc_num_eq_mul_denom r).symm
        rw [hr_eq, map_div₀]
        exact Ktop.div_mem (hpoly_mem r.num) (hpoly_mem r.denom)
      rw [ellFunc_eq_coord lam z]
      exact Ktop.add_mem (hrat_mem _) (Ktop.mul_mem (hrat_mem _) hY_mem)
    have hequiv : Ktop ≃ₗ[RatFunc ℂ] EllFunc lam :=
      (IntermediateField.equivOfEq hKtop_eq).toLinearEquiv.trans IntermediateField.topEquiv.toLinearEquiv
    exact LinearEquiv.finiteDimensional hequiv
  -- Step 5: Dx commutes with ι_x and ratFuncDeriv, apply trace_comm_deriv + no_ks_ode_solution!
  have hDx_ι : ∀ r : RatFunc ℂ, Dx (algebraMap (RatFunc ℂ) (EllFunc lam) r) =
      algebraMap (RatFunc ℂ) (EllFunc lam) (ratFuncDeriv r) := by
    have hpoly : ∀ p : ℂ[X], Dx (ι_x (algebraMap ℂ[X] (RatFunc ℂ) p)) =
        ι_x (algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.derivative p)) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        simp only [map_add, hDx_add, hp, hq]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_mul, Polynomial.derivative_C,
          zero_mul, zero_add, Polynomial.derivative_X_pow]
        simp only [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, hι_C, hι_X,
          map_natCast]
        rw [hDx_mul, hDx_alg, zero_mul, zero_add]
        have hpow : ∀ k : ℕ, Dx (x ^ k) = (k : EllFunc lam) * x ^ (k - 1) := by
          intro k; induction k with
          | zero => simp [hDx_one]
          | succ k ih =>
            rw [pow_succ, hDx_mul, ih, hDx_x, mul_one]
            cases k with
            | zero => simp
            | succ m => simp only [Nat.add_sub_cancel]; push_cast; ring
        rw [hpow n]
    intro r
    have hdz' : algebraMap ℂ[X] (RatFunc ℂ) r.denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr (RatFunc.denom_ne_zero r)
    have hιd_ne : ι_x (algebraMap ℂ[X] (RatFunc ℂ) r.denom) ≠ 0 :=
      (map_ne_zero_iff _ ι_x.injective).mpr hdz'
    have hr_eq : r = algebraMap ℂ[X] (RatFunc ℂ) r.num / algebraMap ℂ[X] (RatFunc ℂ) r.denom :=
      (eq_div_iff hdz').mpr (ratFunc_num_eq_mul_denom r).symm
    change Dx (ι_x r) = ι_x (ratFuncDeriv r)
    conv_lhs => rw [hr_eq, map_div₀]
    rw [hDx_div _ _ hιd_ne, hpoly r.num, hpoly r.denom]
    unfold ratFuncDeriv
    simp only [map_div₀, map_sub, map_mul, map_pow]
  -- Apply trace_comm_deriv to hks_ell!
  let Tr := Algebra.trace (RatFunc ℂ) (EllFunc lam)
  let h : RatFunc ℂ := Tr g
  have hTr_Dx : ratFuncDeriv h = Tr (Dx g) :=
    trace_comm_deriv Dx ratFuncDeriv hDx_add hDx_mul hDx_ι ratFuncDeriv_add g
  let fμ_RF : RatFunc ℂ := RatFunc.X * (RatFunc.X - 1) * (RatFunc.X - RatFunc.C μ)
  let fμ'_RF : RatFunc ℂ :=
    (RatFunc.X - 1) * (RatFunc.X - RatFunc.C μ) +
    RatFunc.X * (RatFunc.X - RatFunc.C μ) +
    RatFunc.X * (RatFunc.X - 1)
  have hfμ_ι : algebraMap (RatFunc ℂ) (EllFunc lam) fμ_RF = fμ := by
    change ι_x fμ_RF = fμ
    simp only [fμ_RF, fμ, map_mul, map_sub, map_one, hι_X, hι_C]
  have hfμ'_ι : algebraMap (RatFunc ℂ) (EllFunc lam) fμ'_RF = fμ' := by
    change ι_x fμ'_RF = fμ'
    simp only [fμ'_RF, fμ', map_add, map_mul, map_sub, map_one, hι_X, hι_C]
  have hks_tr := congrArg Tr hks_ell
  have hTr_lhs : Tr (2 * fμ * Dx g + fμ' * g) =
      2 * fμ_RF * ratFuncDeriv h + fμ'_RF * h := by
    have hTr_mul_alg : ∀ (r : RatFunc ℂ) (u : EllFunc lam),
        Tr (algebraMap (RatFunc ℂ) (EllFunc lam) r * u) = r * Tr u := fun r u => by
      have hm := Tr.map_smul r u
      rw [Algebra.smul_def, smul_eq_mul] at hm
      exact hm
    rw [map_add, ← hfμ_ι, ← hfμ'_ι, hTr_Dx]
    have h1 : (2 : EllFunc lam) * algebraMap (RatFunc ℂ) (EllFunc lam) fμ_RF * Dx g =
        algebraMap (RatFunc ℂ) (EllFunc lam) (2 * fμ_RF) * Dx g := by
      conv_rhs => rw [map_mul, map_ofNat]
    rw [h1, hTr_mul_alg, hTr_mul_alg]
  let d : ℕ := Module.finrank (RatFunc ℂ) (EllFunc lam)
  have hd_pos : 0 < d := Module.finrank_pos
  have hTr_rhs : Tr (algebraMap ℂ (EllFunc lam) (2 * A) + algebraMap ℂ (EllFunc lam) (2 * B) * x) =
      RatFunc.C (2 * (d * A)) + RatFunc.C (2 * (d * B)) * RatFunc.X := by
    have hrhs_eq : algebraMap ℂ (EllFunc lam) (2 * A) + algebraMap ℂ (EllFunc lam) (2 * B) * x =
        algebraMap (RatFunc ℂ) (EllFunc lam) (RatFunc.C (2 * A) + RatFunc.C (2 * B) * RatFunc.X) := by
      change _ = ι_x _
      simp only [map_add, map_mul, hι_C, hι_X]
    rw [hrhs_eq, Algebra.trace_algebraMap]
    simp only [nsmul_eq_mul, map_mul, map_natCast, map_ofNat]
    ring
  have hks_RF : 2 * fμ_RF * ratFuncDeriv h + fμ'_RF * h =
      RatFunc.C (2 * (d * A)) + RatFunc.C (2 * (d * B)) * RatFunc.X := by
    rw [← hTr_lhs, ← hTr_rhs]; exact hks_tr
  -- Clear denominators and contradict no_ks_ode_solution!
  let P : ℂ[X] := h.num
  let Q : ℂ[X] := h.denom
  have hQne : Q ≠ 0 := RatFunc.denom_ne_zero h
  have hcop : IsCoprime P Q := RatFunc.isCoprime_num_denom h
  let fP : ℂ[X] := X * (X - 1) * (X - C μ)
  have hfP_map : algebraMap ℂ[X] (RatFunc ℂ) fP = fμ_RF := by
    simp [fP, fμ_RF, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  have hfP'_map : algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.derivative fP) = fμ'_RF := by
    have hd : Polynomial.derivative fP = (X - 1) * (X - C μ) + X * (X - C μ) + X * (X - 1) := by
      dsimp only [fP]
      simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_one, Polynomial.derivative_C]
      ring
    rw [hd]
    simp [fμ'_RF, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  have hpoly_eq : (Polynomial.derivative P * Q - P * Polynomial.derivative Q) * (2 * fP) +
      P * Q * Polynomial.derivative fP =
      (C (2 * ((d : ℂ) * A)) + C (2 * ((d : ℂ) * B)) * X) * Q ^ 2 := by
    apply IsFractionRing.injective ℂ[X] (RatFunc ℂ)
    have hQ' : algebraMap ℂ[X] (RatFunc ℂ) Q ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr hQne
    have hh_eq : h = algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q :=
      (eq_div_iff hQ').mpr (ratFunc_num_eq_mul_denom h).symm
    have hmul := congrArg (· * (algebraMap ℂ[X] (RatFunc ℂ) Q) ^ 2) hks_RF
    simp only [map_add, map_mul, map_sub, map_pow, map_ofNat, hfP_map, hfP'_map,
      RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    simp only [map_mul, map_ofNat] at hmul
    rw [← hmul]
    have hderiv : ratFuncDeriv h =
        (algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.derivative P) * algebraMap ℂ[X] (RatFunc ℂ) Q -
         algebraMap ℂ[X] (RatFunc ℂ) P * algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.derivative Q)) /
        (algebraMap ℂ[X] (RatFunc ℂ) Q) ^ 2 := rfl
    rw [hderiv, hh_eq]
    field_simp [hQ']
  have hdB_ne : (d : ℂ) * B ≠ 0 := by
    apply mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd_pos))
    dsimp only [B]; norm_num
  exact no_ks_ode_solution μ ((d : ℂ) * A) ((d : ℂ) * B) hμ0 hμ1 hdB_ne P Q hQne hcop hpoly_eq

end MO306413

-- ============================================================================
-- SECTION 6: Countability of Algebraic Fibers & Uncountability of SquareClasses
-- ============================================================================

namespace MO306413

open Polynomial Classical

lemma squareEquivalent_refl {n : ℕ} (f : OMA.S_mo_306413.RationalConicBundle n) :
    OMA.S_mo_306413.SquareEquivalent f f :=
  ⟨AlgEquiv.refl, AlgEquiv.refl, AlgHom.ext fun _ => rfl⟩

lemma squareEquivalent_symm {n : ℕ} {f g : OMA.S_mo_306413.RationalConicBundle n}
    (h : OMA.S_mo_306413.SquareEquivalent f g) :
    OMA.S_mo_306413.SquareEquivalent g f := by
  obtain ⟨α, β, hcomm⟩ := h
  refine ⟨α.symm, β.symm, AlgHom.ext fun x => ?_⟩
  have h1 := AlgHom.congr_fun hcomm (α.symm x)
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] at h1 ⊢
  exact (β.symm_apply_eq).mpr h1.symm

lemma squareEquivalent_trans {n : ℕ} {f g h : OMA.S_mo_306413.RationalConicBundle n}
    (h1 : OMA.S_mo_306413.SquareEquivalent f g)
    (h2 : OMA.S_mo_306413.SquareEquivalent g h) :
    OMA.S_mo_306413.SquareEquivalent f h := by
  obtain ⟨α1, β1, hc1⟩ := h1
  obtain ⟨α2, β2, hc2⟩ := h2
  refine ⟨α1.trans α2, β1.trans β2, AlgHom.ext fun x => ?_⟩
  have e1 := AlgHom.congr_fun hc1 x
  have e2 := AlgHom.congr_fun hc2 (α1 x)
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply] at e1 e2 ⊢
  rw [e1, e2]

lemma quot_mk_eq_iff_squareEquivalent {n : ℕ} {f g : OMA.S_mo_306413.RationalConicBundle n} :
    Quot.mk (@OMA.S_mo_306413.SquareEquivalent n) f =
      Quot.mk (@OMA.S_mo_306413.SquareEquivalent n) g ↔
    OMA.S_mo_306413.SquareEquivalent f g := by
  constructor
  · intro h
    have heqv := Quot.eq.mp h
    clear h
    induction heqv with
    | rel _ _ hr => exact hr
    | refl _ => exact squareEquivalent_refl _
    | symm _ _ _ ih => exact squareEquivalent_symm ih
    | trans _ _ _ _ _ ih1 ih2 => exact squareEquivalent_trans ih1 ih2
  · exact Quot.sound

lemma countable_polynomial {R : Type*} [Semiring R] [Countable R] : Countable R[X] := by
  have hinj : Function.Injective (fun p : R[X] =>
      List.ofFn (fun i : Fin (p.natDegree + 1) => p.coeff i)) := by
    intro p q h
    have hlen : p.natDegree + 1 = q.natDegree + 1 := by
      simpa using congrArg List.length h
    ext k
    by_cases hk : k < p.natDegree + 1
    · have hk' : k < q.natDegree + 1 := hlen ▸ hk
      have hget := congrArg (fun l : List R => l[k]?) h
      rw [List.getElem?_ofFn, List.getElem?_ofFn, dif_pos hk, dif_pos hk'] at hget
      exact Option.some.inj hget
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  exact hinj.countable

lemma countable_adjoin_rat_singleton (lam : ℂ) :
    Countable (IntermediateField.adjoin ℚ ({lam} : Set ℂ)).toSubfield := by
  let S : Set ℂ :=
    {z : ℂ | ∃ (p q : ℚ[X]), Polynomial.aeval lam q ≠ 0 ∧
      z = Polynomial.aeval lam p / Polynomial.aeval lam q}
  let F : Subfield ℂ :=
    { carrier := S
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨p1, q1, hq1, rfl⟩ ⟨p2, q2, hq2, rfl⟩
        refine ⟨p1 * q2 + p2 * q1, q1 * q2, ?_, ?_⟩
        · simp [hq1, hq2]
        · simp only [map_add, map_mul]; field_simp [hq1, hq2]
      neg_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        exact ⟨-p, q, hq, by simp [neg_div]⟩
      mul_mem' := by
        rintro _ _ ⟨p1, q1, hq1, rfl⟩ ⟨p2, q2, hq2, rfl⟩
        refine ⟨p1 * p2, q1 * q2, by simp [hq1, hq2], ?_⟩
        simp only [map_mul]; ring
      inv_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        by_cases hp : Polynomial.aeval lam p = 0
        · exact ⟨0, 1, by simp, by simp [hp]⟩
        · exact ⟨q, p, hp, by rw [inv_div]⟩ }
  have hle : (IntermediateField.adjoin ℚ ({lam} : Set ℂ)).toSubfield ≤ F := by
    let I : IntermediateField ℚ ℂ :=
      { F with
        algebraMap_mem' := fun r => ⟨Polynomial.C r, 1, by simp, by simp⟩ }
    have hI : IntermediateField.adjoin ℚ ({lam} : Set ℂ) ≤ I := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨Polynomial.X, 1, by simp, by simp⟩
    exact fun z hz => hI hz
  have _ : Countable ℚ[X] := countable_polynomial
  have hS_cnt : S.Countable := by
    have hsub : S ⊆ Set.range (fun pq : ℚ[X] × ℚ[X] =>
        Polynomial.aeval lam pq.1 / Polynomial.aeval lam pq.2) := by
      rintro z ⟨p, q, _, rfl⟩
      exact ⟨(p, q), rfl⟩
    exact (Set.countable_range _).mono hsub
  have hmem_cnt : ((IntermediateField.adjoin ℚ ({lam} : Set ℂ)).toSubfield : Set ℂ).Countable :=
    hS_cnt.mono hle
  exact hmem_cnt.to_subtype

lemma countable_isAlgebraic_of_countable (F0 : Subfield ℂ) [Countable F0] :
    Set.Countable {μ : ℂ | IsAlgebraic F0 μ} := by
  have _ : Countable F0[X] := countable_polynomial
  have hsub : {μ : ℂ | IsAlgebraic F0 μ} ⊆
      ⋃ p : {p : F0[X] // p ≠ 0}, ((p.1.map F0.subtype).roots.toFinset : Set ℂ) := by
    intro μ hμ
    obtain ⟨p, hp0, hpeval⟩ := hμ
    rw [Set.mem_iUnion]
    refine ⟨⟨p, hp0⟩, ?_⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots]
    · rw [Polynomial.IsRoot.def, Polynomial.eval_map]; exact hpeval
    · exact (Polynomial.map_ne_zero_iff F0.subtype_injective).mpr hp0
  exact (Set.countable_iUnion fun p => Finset.countable_toSet _).mono hsub

theorem uncountable_squareClasses (n : ℕ) (hn : 2 ≤ n) :
    Uncountable (OMA.S_mo_306413.SquareClasses n) := by
  rw [← not_countable_iff]
  intro hcnt
  let S : Set ℂ := {z : ℂ | z ≠ 0 ∧ z ≠ 1}
  have hS_unc : ¬ S.Countable := by
    intro hSc
    have huniv : (Set.univ : Set ℂ) ⊆ S ∪ ({0, 1} : Set ℂ) := by
      intro z _
      by_cases h0 : z = 0
      · exact Or.inr (Or.inl h0)
      · by_cases h1 : z = 1
        · exact Or.inr (Or.inr h1)
        · exact Or.inl ⟨h0, h1⟩
    have huniv_c : (Set.univ : Set ℂ).Countable :=
      (hSc.union (Set.to_countable ({0, 1} : Set ℂ))).mono huniv
    have _ : Countable ℂ := by
      rw [← Set.countable_univ_iff]; exact huniv_c
    have hR_cnt : Countable ℝ := Function.Injective.countable Complex.ofReal_injective
    exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr hR_cnt)
  let φ : S → OMA.S_mo_306413.SquareClasses n :=
    fun z => Quot.mk (@OMA.S_mo_306413.SquareEquivalent n) (bundleLam n hn z.1)
  have hfiber_cnt : ∀ c : OMA.S_mo_306413.SquareClasses n,
      (Subtype.val '' (φ ⁻¹' {c})).Countable := by
    intro c
    by_cases hemp : (φ ⁻¹' {c}).Nonempty
    · obtain ⟨⟨lam, hlam0, hlam1⟩, hlam_mem⟩ := hemp
      let F0 : Subfield ℂ := (IntermediateField.adjoin ℚ ({lam} : Set ℂ)).toSubfield
      have _ : Countable F0 := countable_adjoin_rat_singleton lam
      refine (countable_isAlgebraic_of_countable F0).mono ?_
      rintro μ ⟨⟨μ', hμ0, hμ1⟩, hμ_mem, rfl⟩
      have hq : Quot.mk (@OMA.S_mo_306413.SquareEquivalent n) (bundleLam n hn lam) =
          Quot.mk (@OMA.S_mo_306413.SquareEquivalent n) (bundleLam n hn μ') :=
        hlam_mem.trans hμ_mem.symm
      have hsq : OMA.S_mo_306413.SquareEquivalent (bundleLam n hn lam) (bundleLam n hn μ') :=
        quot_mk_eq_iff_squareEquivalent.mp hq
      obtain ⟨x, y, hxy, hx_nc⟩ :=
        squareEquivalent_implies_ell_point hn hlam0 hlam1 hμ0 hμ1 hsq
      exact ell_point_implies_algebraic lam μ' hlam0 hlam1 hμ0 hμ1 x y hxy hx_nc
    · rw [Set.not_nonempty_iff_eq_empty.mp hemp, Set.image_empty]
      exact Set.countable_empty
  have hS_eq : S = ⋃ c : OMA.S_mo_306413.SquareClasses n, Subtype.val '' (φ ⁻¹' {c}) := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hz
      exact ⟨φ ⟨z, hz⟩, ⟨z, hz⟩, rfl, rfl⟩
    · rintro ⟨_, ⟨z', hz'⟩, _, rfl⟩
      exact hz'
  apply hS_unc
  rw [hS_eq]
  exact Set.countable_iUnion hfiber_cnt

end MO306413

theorem OMA.solution : type_of% @OMA.S_mo_306413.main :=
  fun n hn => MO306413.uncountable_squareClasses n hn

import OMAStatements.S_mo_431492

-- Problem: mo-431492 (statement written in this run, statements/mo-431492.lean)
-- Credit: @julianibarz

namespace MO431492

abbrev K := ZMod 2
abbrev Base := K × K
abbrev Coeff := K × K × K
abbrev Target := Multiplicative Base

-- These three bilinear terms record the two squares and the commutator.
def cross (x y : Base) : Coeff := (x.1 * y.1, x.2 * y.2, x.1 * y.2)

lemma cross_zero_left (x : Base) : cross 0 x = 0 := by simp [cross]
lemma cross_zero_right (x : Base) : cross x 0 = 0 := by simp [cross]

lemma cross_assoc (x y z : Base) :
    cross x y + cross (x + y) z = cross y z + cross x (y + z) := by
  apply Prod.ext
  · simp only [cross, Prod.fst_add]
    ring
  · apply Prod.ext <;> simp only [cross, Prod.fst_add, Prod.snd_add] <;> ring

structure Extension where
  base : Base
  extra : Coeff

lemma Extension.extensional {x y : Extension}
    (hb : x.base = y.base) (he : x.extra = y.extra) : x = y := by
  cases x
  cases y
  congr

instance : One Extension := ⟨⟨0, 0⟩⟩
instance : Mul Extension :=
  ⟨fun x y => ⟨x.base + y.base, x.extra + y.extra + cross x.base y.base⟩⟩
instance : Inv Extension :=
  ⟨fun x => ⟨-x.base, -x.extra - cross (-x.base) x.base⟩⟩

instance : Group Extension := Group.ofLeftAxioms
  (by
    intro x y z
    apply Extension.extensional
    · exact add_assoc x.base y.base z.base
    · change (x.extra + y.extra + cross x.base y.base) + z.extra +
        cross (x.base + y.base) z.base =
        x.extra + (y.extra + z.extra + cross y.base z.base) +
          cross x.base (y.base + z.base)
      rw [show (x.extra + y.extra + cross x.base y.base) + z.extra +
          cross (x.base + y.base) z.base =
          x.extra + (y.extra + z.extra) +
            (cross x.base y.base + cross (x.base + y.base) z.base) by abel,
        cross_assoc]
      abel)
  (by
    intro x
    apply Extension.extensional
    · exact zero_add x.base
    · change 0 + x.extra + cross 0 x.base = x.extra
      rw [cross_zero_left, zero_add, add_zero])
  (by
    intro x
    apply Extension.extensional
    · exact neg_add_cancel x.base
    · change -x.extra - cross (-x.base) x.base + x.extra +
        cross (-x.base) x.base = 0
      abel)

def projection : Extension →* Target where
  toFun x := Multiplicative.ofAdd x.base
  map_one' := rfl
  map_mul' _ _ := rfl

lemma extra_one : (1 : Extension).extra = 0 := rfl

lemma extra_mul (x y : Extension) :
    (x * y).extra = x.extra + y.extra + cross x.base y.base := rfl

def pairing (a b : Coeff) : K :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

lemma pairing_add (a x y : Coeff) :
    pairing a (x + y) = pairing a x + pairing a y := by
  simp only [pairing, Prod.fst_add, Prod.snd_add]
  ring

lemma pairing_sub (a b x : Coeff) :
    pairing (a - b) x = pairing a x - pairing b x := by
  simp only [pairing, Prod.fst_sub, Prod.snd_sub]
  ring

def twisting (a : Coeff) (x y : Target) : K :=
  pairing a (cross x.toAdd y.toAdd)

lemma twisting_one_left (a : Coeff) (x : Target) : twisting a 1 x = 0 := by
  change pairing a (cross 0 x.toAdd) = 0
  simp [cross_zero_left, pairing]

lemma twisting_one_right (a : Coeff) (x : Target) : twisting a x 1 = 0 := by
  change pairing a (cross x.toAdd 0) = 0
  simp [cross_zero_right, pairing]

-- A twisted evaluation vanishing on the relators vanishes on their normal closure.
lemma zero_on_kernel {n : ℕ} {R : Set (FreeGroup (Fin n))}
    (e : PresentedGroup R ≃* Target) (a : Coeff) (c : FreeGroup (Fin n) → K)
    (h1 : c 1 = 0)
    (hm : ∀ x y, c (x * y) = c x + c y +
      twisting a (e (PresentedGroup.mk R x)) (e (PresentedGroup.mk R y)))
    (hR : ∀ x ∈ R, c x = 0) (x : FreeGroup (Fin n))
    (hx : e (PresentedGroup.mk R x) = 1) : c x = 0 := by
  let q : FreeGroup (Fin n) →* Target := e.toMonoidHom.comp (PresentedGroup.mk R)
  change ∀ x y, c (x * y) = c x + c y + twisting a (q x) (q y) at hm
  let N : Subgroup (FreeGroup (Fin n)) :=
    { carrier := {w | q w = 1 ∧ c w = 0}
      one_mem' := ⟨map_one q, h1⟩
      mul_mem' := by
        rintro u v ⟨hu, hcu⟩ ⟨hv, hcv⟩
        change q (u * v) = 1 ∧ c (u * v) = 0
        exact ⟨by simp [hu, hv], by simp [hm, hu, hcu, hcv, twisting_one_left]⟩
      inv_mem' := by
        rintro u ⟨hu, hcu⟩
        change q u⁻¹ = 1 ∧ c u⁻¹ = 0
        refine ⟨by simp [hu], ?_⟩
        have hh := hm u u⁻¹
        simpa [h1, hu, hcu, twisting_one_left] using hh.symm }
  let : N.Normal := ⟨by
    rintro u ⟨hu, hcu⟩ v
    change q (v * u * v⁻¹) = 1 ∧ c (v * u * v⁻¹) = 0
    refine ⟨by simp [hu], ?_⟩
    have hh := hm v v⁻¹
    rw [mul_inv_cancel, h1] at hh
    simpa only [hm (v * u) v⁻¹, hm v u, map_mul, hu, mul_one, hcu, add_zero,
      twisting_one_right] using hh.symm⟩
  have hle : Subgroup.normalClosure R ≤ N := Subgroup.normalClosure_le_normal (by
    intro r hr
    change e (PresentedGroup.mk R r) = 1 ∧ c r = 0
    exact ⟨by rw [PresentedGroup.one_of_mem hr, map_one], hR r hr⟩)
  have hp : PresentedGroup.mk R x = 1 := e.injective (hx.trans e.map_one.symm)
  have hmem : x ∈ Subgroup.normalClosure R := (QuotientGroup.eq_one_iff x).mp hp
  exact (hle hmem).2

def first : Target := Multiplicative.ofAdd (1, 0)
def second : Target := Multiplicative.ofAdd (0, 1)

lemma first_sq : first * first = 1 := by decide
lemma second_sq : second * second = 1 := by decide

lemma target_cases : ∀ g : Target, g = 1 ∨ g = first ∨ g = second ∨ g = first * second := by
  decide

-- Evaluate the squares and compare the two orders of multiplication of the base generators.
lemma detect {F : Type} [Group F] (q : F →* Target)
    (a : Coeff) (c : F → K)
    (hm : ∀ x y, c (x * y) = c x + c y + twisting a (q x) (q y))
    (hk : ∀ x, q x = 1 → c x = 0)
    (u v : F) (hu : q u = first) (hv : q v = second)
    (hcu : c u = 0) (hcv : c v = 0) : a = 0 ∧ ∀ x, c x = 0 := by
  have hconst (x y : F) (hxy : q x = q y) : c x = c y := by
    have hd : q (x⁻¹ * y) = 1 := by simp [hxy]
    have hh := hm x (x⁻¹ * y)
    simpa [hd, hk _ hd, twisting_one_right] using hh.symm
  have hA : a.1 = 0 := by
    have hs : q (u * u) = 1 := by rw [map_mul, hu, first_sq]
    have hh := hm u u
    rw [hk _ hs, hcu, hu] at hh
    simpa [twisting, first, cross, pairing] using hh.symm
  have hB : a.2.1 = 0 := by
    have hs : q (v * v) = 1 := by rw [map_mul, hv, second_sq]
    have hh := hm v v
    rw [hk _ hs, hcv, hv] at hh
    simpa [twisting, second, cross, pairing] using hh.symm
  have hC : a.2.2 = 0 := by
    have he := hconst (u * v) (v * u) (by simp [mul_comm])
    simp only [hm, hcu, hcv, zero_add, hu, hv] at he
    simpa [twisting, first, second, cross, pairing] using he
  have ha : a = 0 := Prod.ext hA (Prod.ext hB hC)
  have huv : c (u * v) = 0 := by simp [hm, ha, pairing, twisting, hcu, hcv]
  refine ⟨ha, fun x => ?_⟩
  rcases target_cases (q x) with h | h | h | h
  · exact hk x h
  · exact (hconst x u (h.trans hu.symm)).trans hcu
  · exact (hconst x v (h.trans hv.symm)).trans hcv
  · exact (hconst x (u * v) (by simpa [map_mul, hu, hv] using h)).trans huv

open scoped BigOperators

def generatorVector (n : ℕ) : FreeGroup (Fin n) →* Multiplicative (Fin n → K) :=
  FreeGroup.lift (fun i => Multiplicative.ofAdd (Pi.single i (1 : K)))

def liftProjection {n : ℕ} (q : FreeGroup (Fin n) →* Target) :
    FreeGroup (Fin n) →* Extension :=
  FreeGroup.lift (fun i => ⟨(q (FreeGroup.of i)).toAdd, 0⟩)

lemma liftProjection_base {n : ℕ} (q : FreeGroup (Fin n) →* Target) (x : FreeGroup (Fin n)) :
    (liftProjection q x).base = (q x).toAdd := by
  have he : projection.comp (liftProjection q) = q := by
    apply FreeGroup.ext_hom
    intro i
    change projection (liftProjection q (FreeGroup.of i)) = _
    rw [liftProjection, FreeGroup.lift_apply_of]
    rfl
  exact congrArg (fun f : FreeGroup (Fin n) →* Target => (f x).toAdd) he

def evaluate {n : ℕ} (q : FreeGroup (Fin n) →* Target) (a : (Fin n → K) × Coeff)
    (x : FreeGroup (Fin n)) : K :=
  (∑ i, a.1 i * (generatorVector n x).toAdd i) + pairing a.2 (liftProjection q x).extra

lemma evaluate_one {n : ℕ} (q : FreeGroup (Fin n) →* Target) (a : (Fin n → K) × Coeff) :
    evaluate q a 1 = 0 := by
  simp [evaluate, extra_one, pairing]

lemma evaluate_mul {n : ℕ} (q : FreeGroup (Fin n) →* Target) (a : (Fin n → K) × Coeff)
    (x y : FreeGroup (Fin n)) :
    evaluate q a (x * y) = evaluate q a x + evaluate q a y + twisting a.2 (q x) (q y) := by
  unfold evaluate
  rw [map_mul (generatorVector n), map_mul (liftProjection q), extra_mul, pairing_add,
    pairing_add, liftProjection_base, liftProjection_base]
  change (∑ i, a.1 i * ((generatorVector n x).toAdd i + (generatorVector n y).toAdd i)) +
    _ = _
  simp only [mul_add, Finset.sum_add_distrib]
  unfold twisting
  abel

lemma evaluate_sub {n : ℕ} (q : FreeGroup (Fin n) →* Target)
    (a b : (Fin n → K) × Coeff) (x : FreeGroup (Fin n)) :
    evaluate q (a - b) x = evaluate q a x - evaluate q b x := by
  simp only [evaluate, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
    pairing_sub]
  abel

lemma evaluate_of {n : ℕ} (q : FreeGroup (Fin n) →* Target) (a : (Fin n → K) × Coeff)
    (i : Fin n) : evaluate q a (FreeGroup.of i) = a.1 i := by
  classical
  simp only [evaluate, generatorVector, liftProjection, FreeGroup.lift_apply_of]
  change (∑ j, a.1 j * (Pi.single i (1 : K) : Fin n → K) j) + pairing a.2 0 = _
  rw [show pairing a.2 0 = 0 by simp [pairing], add_zero, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

end MO431492

open MO431492 in
theorem OMA.solution : type_of% @OMA.S_mo_431492.main := by
  classical
  refine ⟨Target, inferInstance, inferInstance, ?_⟩
  intro n R hR ⟨e⟩
  let q : FreeGroup (Fin n) →* Target := e.toMonoidHom.comp (PresentedGroup.mk R)
  have hq : Function.Surjective q := e.surjective.comp (PresentedGroup.mk_surjective R)
  obtain ⟨u, hu⟩ := hq first
  obtain ⟨v, hv⟩ := hq second
  -- The relator values and two lift values determine all generator weights and twist coefficients.
  let evaluations (a : (Fin n → K) × Coeff) : (R → K) × K × K :=
    (fun r => evaluate q a r.val, evaluate q a u, evaluate q a v)
  have hinj : Function.Injective evaluations := by
    intro a b hab
    let d := a - b
    have hd (x : FreeGroup (Fin n)) (hx : evaluate q a x = evaluate q b x) :
        evaluate q d x = 0 := by
      change evaluate q (a - b) x = 0
      rw [evaluate_sub, hx, sub_self]
    have hr (x : FreeGroup (Fin n)) (hx : x ∈ R) : evaluate q d x = 0 :=
      hd x (congrFun (congrArg Prod.fst hab) ⟨x, hx⟩)
    have hdu : evaluate q d u = 0 := hd u (congrArg (fun z => z.2.1) hab)
    have hdv : evaluate q d v = 0 := hd v (congrArg (fun z => z.2.2) hab)
    obtain ⟨hc, hz⟩ := detect q d.2 (evaluate q d) (evaluate_mul q d)
      (zero_on_kernel e d.2 (evaluate q d) (evaluate_one q d) (evaluate_mul q d) hr)
      u v hu hv hdu hdv
    have hd0 : d = 0 := by
      apply Prod.ext
      · funext i
        change d.1 i = 0
        simpa only [evaluate_of] using hz (FreeGroup.of i)
      · exact hc
    exact sub_eq_zero.mp hd0
  let : Fintype R := hR.fintype
  have hcard := Fintype.card_le_of_injective evaluations hinj
  have hcardR : Fintype.card R = R.ncard :=
    Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq R)
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, hcardR] at hcard
  have hpow : (2 : ℕ) ^ (n + 3) ≤ 2 ^ (R.ncard + 2) := by
    simpa only [pow_add, show (2 : ℕ) ^ 3 = 2 * (2 * 2) by rfl,
      show (2 : ℕ) ^ 2 = 2 * 2 by rfl] using hcard
  have h := (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp hpow
  omega

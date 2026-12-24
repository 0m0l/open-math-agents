import OMAStatements.S_mo_177645
import Mathlib

open OMA.S_mo_177645 Polynomial

namespace OMA.P_mo_177645

/-! ## The field `K` as a commutative ring -/

instance instCR (K : CharZeroFieldData) : CommRing K.Carrier :=
  letI : Add K.Carrier := ⟨K.add⟩
  letI : Mul K.Carrier := ⟨K.mul⟩
  letI : Neg K.Carrier := ⟨K.neg⟩
  letI : Zero K.Carrier := ⟨K.zero⟩
  letI : One K.Carrier := ⟨K.one⟩
  CommRing.ofMinimalAxioms K.add_assoc K.zero_add K.neg_add_cancel K.mul_assoc K.mul_comm
    K.one_mul K.left_distrib

section basics
variable {K : CharZeroFieldData}

@[simp] theorem kadd (a b : K.Carrier) : K.add a b = a + b := rfl
@[simp] theorem kmul (a b : K.Carrier) : K.mul a b = a * b := rfl
@[simp] theorem kneg (a : K.Carrier) : K.neg a = -a := rfl
@[simp] theorem kzero : K.zero = (0 : K.Carrier) := rfl
@[simp] theorem kone : K.one = (1 : K.Carrier) := rfl

theorem ofNatAux_eq (n : ℕ) : ofNatAux K.zero K.one K.add n = (n : K.Carrier) := by
  induction n with
  | zero => simp [ofNatAux]
  | succ n ih => rw [ofNatAux, ih, Nat.cast_succ]; rfl

end basics

instance instCZ (K : CharZeroFieldData) : CharZero K.Carrier :=
  charZero_of_inj_zero fun n h => by
    cases n with
    | zero => rfl
    | succ n => exact absurd (by rw [ofNatAux_eq]; exact h) (K.nat_ne_zero n)

instance instNT (K : CharZeroFieldData) : Nontrivial K.Carrier := ⟨⟨0, 1, K.zero_ne_one⟩⟩

instance instND (K : CharZeroFieldData) : NoZeroDivisors K.Carrier where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      have h1 : a * K.inv a = 1 := K.mul_inv_cancel a ha
      calc b = (a * K.inv a) * b := by rw [h1, one_mul]
        _ = K.inv a * (a * b) := by ring
        _ = 0 := by rw [h, mul_zero]

section basics2
variable {K : CharZeroFieldData}

theorem cancel_two {a : K.Carrier} (h : (1 + 1) * a = 0) : a = 0 :=
  (mul_eq_zero.mp h).resolve_left (by norm_num)

theorem cancel_ntwo {a : K.Carrier} (h : (-(1 + 1)) * a = 0) : a = 0 :=
  (mul_eq_zero.mp h).resolve_left (by norm_num)

/-! ## Commutative algebras -/

variable {R : CommAlgOps K}

theorem ca1 (h : IsCommAlg R) : ∀ a b c, R.add (R.add a b) c = R.add a (R.add b c) := h.1
theorem ca2 (h : IsCommAlg R) : ∀ a, R.add R.zero a = a := h.2.1
theorem ca5 (h : IsCommAlg R) : ∀ a, R.add (R.neg a) a = R.zero := h.2.2.2.2.1
theorem ca6 (h : IsCommAlg R) : ∀ a b c, R.mul (R.mul a b) c = R.mul a (R.mul b c) :=
  h.2.2.2.2.2.1
theorem ca7 (h : IsCommAlg R) : ∀ a, R.mul R.one a = a := h.2.2.2.2.2.2.1
theorem ca9 (h : IsCommAlg R) : ∀ a b, R.mul a b = R.mul b a := h.2.2.2.2.2.2.2.2.1
theorem ca10 (h : IsCommAlg R) : ∀ a b c, R.mul a (R.add b c) = R.add (R.mul a b) (R.mul a c) :=
  h.2.2.2.2.2.2.2.2.2.1
theorem ca12 (h : IsCommAlg R) :
    ∀ c d a, R.smul (K.add c d) a = R.add (R.smul c a) (R.smul d a) := h.2.2.2.2.2.2.2.2.2.2.2.1
theorem ca13 (h : IsCommAlg R) : ∀ c d a, R.smul (K.mul c d) a = R.smul c (R.smul d a) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ca14 (h : IsCommAlg R) : ∀ a, R.smul K.one a = a := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ca15 (h : IsCommAlg R) : ∀ c a b, R.mul (R.smul c a) b = R.smul c (R.mul a b) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem smul_eq (h : IsCommAlg R) (c : K.Carrier) (a : R.Carrier) :
    R.smul c a = R.mul (R.smul c R.one) a := by rw [ca15 h, ca7 h]

end basics2

def crR {K : CharZeroFieldData} (R : CommAlgOps K) (h : IsCommAlg R) : CommRing R.Carrier :=
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : One R.Carrier := ⟨R.one⟩
  CommRing.ofMinimalAxioms (ca1 h) (ca2 h) (ca5 h) (ca6 h) (ca9 h) (ca7 h) (ca10 h)

def iotaHom {K : CharZeroFieldData} (R : CommAlgOps K) (h : IsCommAlg R) :
    letI := crR R h; K.Carrier →+* R.Carrier :=
  letI := crR R h
  { toFun := fun c => R.smul c R.one
    map_one' := ca14 h R.one
    map_mul' := fun x y => by
      show R.smul (K.mul x y) R.one = R.mul (R.smul x R.one) (R.smul y R.one)
      rw [ca15 h, ca7 h, ca13 h]
    map_zero' := by
      show R.smul K.zero R.one = R.zero
      have e : R.smul K.zero R.one = R.smul K.zero R.one + R.smul K.zero R.one := by
        have := ca12 h K.zero K.zero R.one
        rwa [K.add_zero] at this
      show R.smul K.zero R.one = (0 : R.Carrier)
      linear_combination -e
    map_add' := fun x y => ca12 h x y R.one }

/-- Compatibility of the operations of `R` with a ring structure and a ring map `ι`. -/
def Compat {K : CharZeroFieldData} (R : CommAlgOps K) [CommRing R.Carrier]
    (ι : K.Carrier →+* R.Carrier) : Prop :=
  (∀ a b, R.add a b = a + b) ∧ (∀ a b, R.mul a b = a * b) ∧ (∀ a, R.neg a = -a) ∧
    R.zero = 0 ∧ R.one = 1 ∧ (∀ c a, R.smul c a = ι c * a)

theorem compat_of {K : CharZeroFieldData} (R : CommAlgOps K) (h : IsCommAlg R) :
    @Compat K R (crR R h) (iotaHom R h) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, rfl, rfl, fun c a => smul_eq h c a⟩

theorem base_comm (K : CharZeroFieldData) : IsCommAlg (baseAlgOps K) :=
  ⟨K.add_assoc, K.zero_add, K.add_zero, K.add_comm, K.neg_add_cancel, K.mul_assoc, K.one_mul,
    K.mul_one, K.mul_comm, K.left_distrib, fun c a b => K.left_distrib c a b,
    fun c d a => K.right_distrib c d a, fun c d a => K.mul_assoc c d a, K.one_mul,
    fun c a b => K.mul_assoc c a b⟩

/-! ## Generic facts about `sl₂(R)` -/

section generic
variable {K : CharZeroFieldData} (R : CommAlgOps K) [CommRing R.Carrier]
  (ι : K.Carrier →+* R.Carrier)

theorem sl2_lie (hc : Compat R ι) : IsLieAlg (sl2Ops R) := by
  obtain ⟨hadd, hmul, hneg, hzero, -, hsmul⟩ := hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    simp only [sl2Ops, hadd, hmul, hneg, hzero, hsmul, kadd, kmul, kone, map_add, map_mul,
      map_one, Prod.ext_iff] <;>
    refine ⟨?_, ?_, ?_⟩ <;> ring

theorem b2_lie (hc : Compat R ι) : IsLieAlg (b2Ops R) := by
  obtain ⟨hadd, hmul, hneg, hzero, -, hsmul⟩ := hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    simp only [b2Ops, hadd, hmul, hneg, hzero, hsmul, kadd, kmul, kone, map_add, map_mul,
      map_one, Prod.ext_iff] <;>
    (try refine ⟨?_, ?_⟩) <;> (first | ring | trivial)

theorem sl2_H1 (hc : Compat R ι) (β : (sl2Ops R).Carrier → K.Carrier)
    (hβ : IsCE1Cocycle (sl2Ops R) β) (x : (sl2Ops R).Carrier) : β x = K.zero := by
  obtain ⟨hadd, hmul, hneg, hzero, -, hsmul⟩ := hc
  obtain ⟨⟨hba, hbs⟩, hbr⟩ := hβ
  obtain ⟨a, b, c⟩ := x
  have e1 : (sl2Ops R).bracket ((0 : R.Carrier), (1 : R.Carrier), (0 : R.Carrier))
      (a, (0 : R.Carrier), (0 : R.Carrier)) = (sl2Ops R).smul (1 + 1) (a, 0, 0) := by
    simp only [sl2Ops, hadd, hmul, hneg, hsmul, map_add, map_one, Prod.ext_iff]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  have e2 : (sl2Ops R).bracket ((1 : R.Carrier), (0 : R.Carrier), (0 : R.Carrier))
      ((0 : R.Carrier), (0 : R.Carrier), b) = ((0 : R.Carrier), b, (0 : R.Carrier)) := by
    simp only [sl2Ops, hadd, hmul, hneg, Prod.ext_iff]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  have e3 : (sl2Ops R).bracket ((0 : R.Carrier), (1 : R.Carrier), (0 : R.Carrier))
      ((0 : R.Carrier), (0 : R.Carrier), c) = (sl2Ops R).smul (-(1 + 1)) (0, 0, c) := by
    simp only [sl2Ops, hadd, hmul, hneg, hsmul, map_add, map_one, map_neg, Prod.ext_iff]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  have z1 : β (a, 0, 0) = 0 := by
    have t := hbr (0, 1, 0) (a, 0, 0)
    rw [e1, hbs] at t
    exact cancel_two t
  have z2 : β (0, b, 0) = 0 := by
    have t := hbr (1, 0, 0) (0, 0, b)
    rwa [e2] at t
  have z3 : β (0, 0, c) = 0 := by
    have t := hbr (0, 1, 0) (0, 0, c)
    rw [e3, hbs] at t
    exact cancel_ntwo t
  have dec : ((a, b, c) : (sl2Ops R).Carrier) =
      (sl2Ops R).add (a, 0, 0) ((sl2Ops R).add (0, b, 0) (0, 0, c)) := by
    simp only [sl2Ops, hadd, Prod.ext_iff]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  rw [dec, hba, hba, z1, z2, z3]
  simp

theorem brk_hh (hc : Compat R ι) (f g : R.Carrier) :
    (sl2Ops R).bracket (R.zero, f, R.zero) (R.zero, g, R.zero) = (sl2Ops R).zero := by
  obtain ⟨hadd, hmul, hneg, hzero, -, -⟩ := hc
  simp only [sl2Ops, hadd, hmul, hneg, hzero, Prod.ext_iff]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem lin_zero {L : LieAlgOps K} (hL : IsLieAlg L) (β : L.Carrier → K.Carrier)
    (hβ : IsLinearForm L β) : β L.zero = 0 := by
  have e := hβ.1 L.zero L.zero
  rw [hL.2.1 L.zero] at e
  simp only [kadd] at e
  linear_combination -e

theorem kassel_cocycle (hc : Compat R ι) (α : R.Carrier → R.Carrier → K.Carrier)
    (hα : IsCyclic1Cocycle R α) : IsCE2Cocycle (sl2Ops R) (kassel2Form R α) := by
  obtain ⟨hadd, hmul, hneg, hzero, -, hsmul⟩ := hc
  obtain ⟨ha1, hs1, ha2, hs2, halt, hcyc⟩ := hα
  have hz1 : ∀ g, α R.zero g = 0 := fun g => by
    have := ha1 R.zero R.zero g
    rw [show R.add R.zero R.zero = R.zero by rw [hadd, hzero, add_zero]] at this
    simp only [kadd] at this
    linear_combination -this
  have hn1 : ∀ f g, α (R.neg f) g = - α f g := fun f g => by
    have := ha1 (R.neg f) f g
    rw [show R.add (R.neg f) f = R.zero by rw [hadd, hneg, neg_add_cancel, hzero], hz1] at this
    simp only [kadd] at this
    linear_combination -this
  have hanti : ∀ f g, α f g + α g f = 0 := fun f g => by
    have := halt (R.add f g)
    rw [ha1, ha2, ha2, halt, halt] at this
    simp only [kadd, kzero] at this
    linear_combination this
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x y z
    simp only [kassel2Form, sl2Ops, ha1, kadd]
    ring
  · intro c x y
    simp only [kassel2Form, sl2Ops, hs1, kadd, kmul]
    ring
  · intro x y z
    simp only [kassel2Form, sl2Ops, ha2, kadd]
    ring
  · intro c x y
    simp only [kassel2Form, sl2Ops, hs2, kadd, kmul]
    ring
  · intro x
    simp only [kassel2Form, halt, kadd, kzero]
    linear_combination hanti x.1 x.2.2
  · rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ ⟨a3, b3, c3⟩
    have I1 := hcyc a1 c2 b3
    have I2 := hcyc a2 c3 b1
    have I3 := hcyc a3 c1 b2
    have J1 := hcyc c1 a2 b3
    have J2 := hcyc c2 a3 b1
    have J3 := hcyc c3 a1 b2
    simp only [kadd, kzero] at I1 I2 I3 J1 J2 J3
    simp only [kassel2Form, sl2Ops, ha1, hn1, kadd, kzero]
    linear_combination 2 * I1 + 2 * I2 + 2 * I3 - 2 * J1 - 2 * J2 - 2 * J3

theorem kassel_iff (hc : Compat R ι) (α : R.Carrier → R.Carrier → K.Carrier)
    (hα : IsCyclic1Cocycle R α) :
    IsCE2Coboundary (sl2Ops R) (kassel2Form R α) ↔ ∀ f g, α f g = K.zero := by
  have hL := sl2_lie R ι hc
  have hbr := brk_hh R ι hc
  obtain ⟨hadd, hmul, hneg, hzero, -, hsmul⟩ := hc
  obtain ⟨ha1, hs1, ha2, hs2, halt, hcyc⟩ := hα
  have hz1 : ∀ g, α R.zero g = 0 := fun g => by
    have := ha1 R.zero R.zero g
    rw [show R.add R.zero R.zero = R.zero by rw [hadd, hzero, add_zero]] at this
    simp only [kadd] at this
    linear_combination -this
  constructor
  · rintro ⟨β, hβ, hb⟩ f g
    have t := hb (R.zero, f, R.zero) (R.zero, g, R.zero)
    rw [hbr, lin_zero hL β hβ] at t
    simp only [kassel2Form, hz1, kadd] at t
    apply cancel_two
    linear_combination t
  · intro h0
    refine ⟨fun _ => K.zero, ⟨fun _ _ => by simp, fun _ _ => by simp⟩, fun x y => ?_⟩
    simp only [kassel2Form, h0, kadd, kzero]
    ring

end generic

/-! ## `sl₂(K)` -/

section slK
variable {K : CharZeroFieldData}

theorem alt_expand (ω : (sl2Ops (baseAlgOps K)).Carrier → (sl2Ops (baseAlgOps K)).Carrier → K.Carrier)
    (hω : IsAltBilinear (sl2Ops (baseAlgOps K)) ω) (x y : (sl2Ops (baseAlgOps K)).Carrier) :
    ω x y = (x.1 * y.2.1 - x.2.1 * y.1) * ω (1, 0, 0) (0, 1, 0) +
      (x.1 * y.2.2 - x.2.2 * y.1) * ω (1, 0, 0) (0, 0, 1) +
      (x.2.1 * y.2.2 - x.2.2 * y.2.1) * ω (0, 1, 0) (0, 0, 1) := by
  obtain ⟨ha1, hs1, ha2, hs2, halt⟩ := hω
  have anti : ∀ u v, ω u v = - ω v u := fun u v => by
    have := halt ((sl2Ops (baseAlgOps K)).add u v)
    rw [ha1, ha2, ha2, halt, halt] at this
    simp only [kadd, kzero] at this
    linear_combination this
  have dec : ∀ z : (sl2Ops (baseAlgOps K)).Carrier, z =
      (sl2Ops (baseAlgOps K)).add ((sl2Ops (baseAlgOps K)).smul z.1 (1, 0, 0))
        ((sl2Ops (baseAlgOps K)).add ((sl2Ops (baseAlgOps K)).smul z.2.1 (0, 1, 0))
          ((sl2Ops (baseAlgOps K)).smul z.2.2 (0, 0, 1))) := fun z => by
    simp only [sl2Ops, baseAlgOps, kadd, kmul, Prod.ext_iff]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  conv_lhs => rw [dec x, dec y]
  repeat rw [ha1]
  repeat rw [ha2]
  repeat rw [hs1]
  repeat rw [hs2]
  repeat rw [halt]
  rw [anti (0, 1, 0) (1, 0, 0), anti (0, 0, 1) (1, 0, 0), anti (0, 0, 1) (0, 1, 0)]
  simp only [kadd, kmul, kzero]
  ring

theorem whitehead2 (ω : (sl2Ops (baseAlgOps K)).Carrier → (sl2Ops (baseAlgOps K)).Carrier → K.Carrier)
    (hω : IsCE2Cocycle (sl2Ops (baseAlgOps K)) ω) : IsCE2Coboundary (sl2Ops (baseAlgOps K)) ω := by
  have hinv : (1 + 1 : K.Carrier) * K.inv (1 + 1) = 1 :=
    K.mul_inv_cancel _ (by show (1 + 1 : K.Carrier) ≠ 0; norm_num)
  set E := ω (1, 0, 0) (0, 1, 0)
  set F := ω (1, 0, 0) (0, 0, 1)
  set H := ω (0, 1, 0) (0, 0, 1)
  refine ⟨fun u => u.1 * (-(K.inv (1 + 1) * E)) + u.2.1 * F + u.2.2 * (-(K.inv (1 + 1) * H)),
    ⟨fun u v => ?_, fun c u => ?_⟩, fun x y => ?_⟩
  · simp only [sl2Ops, baseAlgOps, kadd]
    ring
  · simp only [sl2Ops, baseAlgOps, kmul]
    ring
  · rw [alt_expand ω hω.1 x y]
    simp only [sl2Ops, baseAlgOps, kadd, kmul, kneg]
    linear_combination (-((x.1 * y.2.1 - x.2.1 * y.1) * E + (x.2.1 * y.2.2 - x.2.2 * y.2.1) * H)) * hinv

theorem cartan_cocycle : IsCE3Cocycle (sl2Ops (baseAlgOps K)) (cartan3Form K) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> intros <;>
    simp only [cartan3Form, OMA.S_mo_177645.killingForm, sl2Ops, baseAlgOps, kadd, kmul, kneg, kzero] <;> ring

theorem cartan_not_cob : ¬ IsCE3Coboundary (sl2Ops (baseAlgOps K)) (cartan3Form K) := by
  rintro ⟨α, ⟨ha1, hs1, ha2, hs2, halt⟩, hη⟩
  have anti : ∀ u v, α u v = - α v u := fun u v => by
    have := halt ((sl2Ops (baseAlgOps K)).add u v)
    rw [ha1, ha2, ha2, halt, halt] at this
    simp only [kadd, kzero] at this
    linear_combination this
  have k1 : (sl2Ops (baseAlgOps K)).bracket (1, 0, 0) (0, 1, 0) =
      (sl2Ops (baseAlgOps K)).smul (-(1 + 1)) (1, 0, 0) := by
    simp only [sl2Ops, baseAlgOps, kadd, kmul, kneg, kzero, kone, Prod.ext_iff]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  have k2 : (sl2Ops (baseAlgOps K)).bracket (0, 1, 0) (0, 0, 1) =
      (sl2Ops (baseAlgOps K)).smul (-(1 + 1)) (0, 0, 1) := by
    simp only [sl2Ops, baseAlgOps, kadd, kmul, kneg, kzero, kone, Prod.ext_iff]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  have k3 : (sl2Ops (baseAlgOps K)).bracket (0, 0, 1) (1, 0, 0) =
      (sl2Ops (baseAlgOps K)).smul (-1) (0, 1, 0) := by
    simp only [sl2Ops, baseAlgOps, kadd, kmul, kneg, kzero, kone, Prod.ext_iff]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  have t := hη (1, 0, 0) (0, 1, 0) (0, 0, 1)
  rw [k1, k2, k3, hs1, hs1, hs1, halt, anti (0, 0, 1) (1, 0, 0)] at t
  simp only [cartan3Form, OMA.S_mo_177645.killingForm, sl2Ops, baseAlgOps, kadd, kmul, kneg, kzero, kone] at t
  have h2 : (1 + 1 : K.Carrier) = 0 := by linear_combination -t
  exact absurd h2 (by norm_num)

end slK

/-! ## Univariate polynomials -/

section poly1
variable (K : CharZeroFieldData)

theorem finSum_eq (f : ℕ → K.Carrier) (n : ℕ) : finSum K f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => simp [finSum, ih, Finset.sum_range_succ]

def ψ1 (P : K.Carrier[X]) : Poly1 K :=
  ⟨fun n => P.coeff n, ⟨P.natDegree + 1, fun n hn => coeff_eq_zero_of_natDegree_lt (by omega)⟩⟩

variable {K}

theorem ψ1_ext {P Q : K.Carrier[X]} (h : ψ1 K P = ψ1 K Q) : P = Q :=
  Polynomial.ext fun n => congrFun (congrArg Subtype.val h) n

theorem ψ1_surj (p : Poly1 K) : ∃ P, ψ1 K P = p := by
  obtain ⟨f, N, hN⟩ := p
  refine ⟨∑ i ∈ Finset.range N, monomial i (f i), ?_⟩
  apply Subtype.ext
  funext n
  simp only [ψ1, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_range]
  split_ifs with h
  · rfl
  · exact (hN n (by omega)).symm

theorem ψ1_add (P Q : K.Carrier[X]) : poly1Add K (ψ1 K P) (ψ1 K Q) = ψ1 K (P + Q) :=
  Subtype.ext (funext fun n => by simp [poly1Add, ψ1])

theorem ψ1_neg (P : K.Carrier[X]) : poly1Neg K (ψ1 K P) = ψ1 K (-P) :=
  Subtype.ext (funext fun n => by simp [poly1Neg, ψ1])

theorem ψ1_smul (c : K.Carrier) (P : K.Carrier[X]) : poly1Smul K c (ψ1 K P) = ψ1 K (C c * P) :=
  Subtype.ext (funext fun n => by simp [poly1Smul, ψ1])

theorem ψ1_const (c : K.Carrier) : poly1Const K c = ψ1 K (C c) :=
  Subtype.ext (funext fun n => by simp [poly1Const, ψ1, coeff_C])

theorem ψ1_mul (P Q : K.Carrier[X]) : poly1Mul K (ψ1 K P) (ψ1 K Q) = ψ1 K (P * Q) :=
  Subtype.ext (funext fun n => by
    simp only [poly1Mul, ψ1, finSum_eq, kmul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk])

theorem p1add (P Q : K.Carrier[X]) : (poly1AlgOps K).add (ψ1 K P) (ψ1 K Q) = ψ1 K (P + Q) :=
  ψ1_add P Q
theorem p1mul (P Q : K.Carrier[X]) : (poly1AlgOps K).mul (ψ1 K P) (ψ1 K Q) = ψ1 K (P * Q) :=
  ψ1_mul P Q
theorem p1neg (P : K.Carrier[X]) : (poly1AlgOps K).neg (ψ1 K P) = ψ1 K (-P) := ψ1_neg P
theorem p1smul (c : K.Carrier) (P : K.Carrier[X]) :
    (poly1AlgOps K).smul c (ψ1 K P) = ψ1 K (C c * P) := ψ1_smul c P
theorem p1zero : (poly1AlgOps K).zero = ψ1 K 0 := by
  rw [show (0 : K.Carrier[X]) = C 0 by simp]; exact ψ1_const _
theorem p1one : (poly1AlgOps K).one = ψ1 K 1 := by
  rw [show (1 : K.Carrier[X]) = C 1 by simp]; exact ψ1_const _

theorem poly1_comm : IsCommAlg (poly1AlgOps K) := by
  have S := @ψ1_surj K
  refine ⟨fun a b c => ?_, fun a => ?_, fun a => ?_, fun a b => ?_, fun a => ?_,
    fun a b c => ?_, fun a => ?_, fun a => ?_, fun a b => ?_, fun a b c => ?_,
    fun k a b => ?_, fun k l a => ?_, fun k l a => ?_, fun a => ?_, fun k a b => ?_⟩ <;>
  (first
  | (obtain ⟨A, rfl⟩ := S a; obtain ⟨B, rfl⟩ := S b; obtain ⟨C', rfl⟩ := S c)
  | (obtain ⟨A, rfl⟩ := S a; obtain ⟨B, rfl⟩ := S b)
  | (obtain ⟨A, rfl⟩ := S a)) <;>
  simp only [p1add, p1mul, p1neg, p1smul, p1zero, p1one,  ψ1_const, ψ1_add, ψ1_neg, ψ1_smul, ψ1_mul, kadd, kmul, kone, kzero,
    map_add, map_mul, map_one, map_zero] <;>
  congr 1 <;> ring

end poly1

/-! ## Bivariate polynomials -/

section poly2
variable (K : CharZeroFieldData)

noncomputable def ψ2 (P : K.Carrier[X][X]) : Poly2 K :=
  ⟨fun i j => (P.coeff i).coeff j,
   ⟨P.natDegree + 1 + ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).natDegree, by
    intro i j hij
    by_cases hi : P.natDegree < i
    · simp [coeff_eq_zero_of_natDegree_lt hi]
    · have hle : (P.coeff i).natDegree ≤
          ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).natDegree :=
        Finset.single_le_sum (f := fun i => (P.coeff i).natDegree) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (by omega))
      exact coeff_eq_zero_of_natDegree_lt (by omega)⟩⟩

variable {K}

theorem ψ2_ext {P Q : K.Carrier[X][X]} (h : ψ2 K P = ψ2 K Q) : P = Q :=
  Polynomial.ext fun i => Polynomial.ext fun j =>
    congrFun (congrFun (congrArg Subtype.val h) i) j

theorem ψ2_surj (p : Poly2 K) : ∃ P, ψ2 K P = p := by
  obtain ⟨f, N, hN⟩ := p
  refine ⟨∑ i ∈ Finset.range N, monomial i (∑ j ∈ Finset.range N, monomial j (f i j)), ?_⟩
  apply Subtype.ext
  funext a b
  have e1 : (∑ i ∈ Finset.range N, monomial i (∑ j ∈ Finset.range N, monomial j (f i j))).coeff a
      = if a < N then ∑ j ∈ Finset.range N, monomial j (f a j) else 0 := by
    simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_range]
  simp only [ψ2, e1]
  split_ifs with ha
  · simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_range]
    split_ifs with hb
    · rfl
    · exact (hN a b (Or.inr (by omega))).symm
  · simp only [coeff_zero]
    exact (hN a b (Or.inl (by omega))).symm

theorem ψ2_add (P Q : K.Carrier[X][X]) : poly2Add K (ψ2 K P) (ψ2 K Q) = ψ2 K (P + Q) :=
  Subtype.ext (funext fun i => funext fun j => by simp [poly2Add, ψ2])

theorem ψ2_neg (P : K.Carrier[X][X]) : poly2Neg K (ψ2 K P) = ψ2 K (-P) :=
  Subtype.ext (funext fun i => funext fun j => by simp [poly2Neg, ψ2])

theorem ψ2_smul (c : K.Carrier) (P : K.Carrier[X][X]) :
    poly2Smul K c (ψ2 K P) = ψ2 K (C (C c) * P) :=
  Subtype.ext (funext fun i => funext fun j => by simp [poly2Smul, ψ2])

theorem ψ2_const (c : K.Carrier) : poly2Const K c = ψ2 K (C (C c)) :=
  Subtype.ext (funext fun i => funext fun j => by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [poly2Const, ψ2, coeff_C, hi, hj])

theorem ψ2_mul (P Q : K.Carrier[X][X]) : poly2Mul K (ψ2 K P) (ψ2 K Q) = ψ2 K (P * Q) :=
  Subtype.ext (funext fun i => funext fun j => by
    simp only [poly2Mul, ψ2, finSum_eq, kmul, coeff_mul, finsetSum_coeff,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk])

theorem p2add (P Q : K.Carrier[X][X]) : (poly2AlgOps K).add (ψ2 K P) (ψ2 K Q) = ψ2 K (P + Q) :=
  ψ2_add P Q
theorem p2mul (P Q : K.Carrier[X][X]) : (poly2AlgOps K).mul (ψ2 K P) (ψ2 K Q) = ψ2 K (P * Q) :=
  ψ2_mul P Q
theorem p2neg (P : K.Carrier[X][X]) : (poly2AlgOps K).neg (ψ2 K P) = ψ2 K (-P) := ψ2_neg P
theorem p2smul (c : K.Carrier) (P : K.Carrier[X][X]) :
    (poly2AlgOps K).smul c (ψ2 K P) = ψ2 K (C (C c) * P) := ψ2_smul c P
theorem p2zero : (poly2AlgOps K).zero = ψ2 K 0 := by
  rw [show (0 : K.Carrier[X][X]) = C (C 0) by simp]; exact ψ2_const _
theorem p2one : (poly2AlgOps K).one = ψ2 K 1 := by
  rw [show (1 : K.Carrier[X][X]) = C (C 1) by simp]; exact ψ2_const _

theorem poly2_comm : IsCommAlg (poly2AlgOps K) := by
  have S := @ψ2_surj K
  refine ⟨fun a b c => ?_, fun a => ?_, fun a => ?_, fun a b => ?_, fun a => ?_,
    fun a b c => ?_, fun a => ?_, fun a => ?_, fun a b => ?_, fun a b c => ?_,
    fun k a b => ?_, fun k l a => ?_, fun k l a => ?_, fun a => ?_, fun k a b => ?_⟩ <;>
  (first
  | (obtain ⟨A, rfl⟩ := S a; obtain ⟨B, rfl⟩ := S b; obtain ⟨C', rfl⟩ := S c)
  | (obtain ⟨A, rfl⟩ := S a; obtain ⟨B, rfl⟩ := S b)
  | (obtain ⟨A, rfl⟩ := S a)) <;>
  simp only [p2add, p2mul, p2neg, p2smul, p2zero, p2one,  ψ2_const, ψ2_add, ψ2_neg, ψ2_smul, ψ2_mul, kadd, kmul, kone, kzero,
    map_add, map_mul, map_one, map_zero] <;>
  congr 1 <;> ring

/-- Partial derivative in the inner variable. -/
noncomputable def D2 (P : K.Carrier[X][X]) : K.Carrier[X][X] :=
  ∑ i ∈ P.support, monomial i (derivative (P.coeff i))

theorem D2_coeff (P : K.Carrier[X][X]) (i : ℕ) : (D2 P).coeff i = derivative (P.coeff i) := by
  simp only [D2, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

theorem D2_add (P Q : K.Carrier[X][X]) : D2 (P + Q) = D2 P + D2 Q :=
  Polynomial.ext fun i => by simp [D2_coeff]

theorem D2_mul (P Q : K.Carrier[X][X]) : D2 (P * Q) = D2 P * Q + P * D2 Q := by
  ext1 i
  simp only [D2_coeff, coeff_add, coeff_mul, derivative_sum, derivative_mul,
    Finset.sum_add_distrib]

theorem D2_C (Q : K.Carrier[X]) : D2 (C Q) = C (derivative Q) :=
  Polynomial.ext fun i => by
    rw [D2_coeff, coeff_C, coeff_C]
    split_ifs <;> simp

theorem D2_X_pow (n : ℕ) : D2 (X ^ n : K.Carrier[X][X]) = 0 :=
  Polynomial.ext fun i => by
    rw [D2_coeff, coeff_X_pow, coeff_zero]
    split_ifs <;> simp

theorem D2_Cmul (c : K.Carrier) (P : K.Carrier[X][X]) : D2 (C (C c) * P) = C (C c) * D2 P := by
  rw [D2_mul, D2_C, derivative_C]
  simp

theorem D1_eq (P : K.Carrier[X][X]) : poly2D1 K (ψ2 K P) = ψ2 K (derivative P) :=
  Subtype.ext (funext fun i => funext fun j => by
    simp only [poly2D1, ψ2, coeff_derivative, ofNatAux_eq, kmul]
    rw [show ((i : K.Carrier[X]) + 1) = C ((i : K.Carrier) + 1) by simp, coeff_mul_C]
    push_cast
    ring)

theorem D2_eq (P : K.Carrier[X][X]) : poly2D2 K (ψ2 K P) = ψ2 K (D2 P) :=
  Subtype.ext (funext fun i => funext fun j => by
    simp only [poly2D2, ψ2, D2_coeff, coeff_derivative, ofNatAux_eq, kmul]
    push_cast
    ring)

/-- The Jacobian of two bivariate polynomials. -/
noncomputable def Jac (F G : K.Carrier[X][X]) : K.Carrier[X][X] :=
  derivative F * D2 G - D2 F * derivative G

theorem jac_eq (m n : ℕ) (F G : K.Carrier[X][X]) :
    jacobianForm K m n (ψ2 K F) (ψ2 K G) = ((Jac F G).coeff m).coeff n := by
  simp only [jacobianForm, D1_eq, D2_eq, ψ2_mul, ψ2_neg, ψ2_add, Jac, sub_eq_add_neg]
  rfl

theorem jac_add_l (A B G : K.Carrier[X][X]) : Jac (A + B) G = Jac A G + Jac B G := by
  simp only [Jac, derivative_add, D2_add]; ring

theorem jac_add_r (F A B : K.Carrier[X][X]) : Jac F (A + B) = Jac F A + Jac F B := by
  simp only [Jac, derivative_add, D2_add]; ring

theorem jac_smul_l (c : K.Carrier) (F G : K.Carrier[X][X]) :
    Jac (C (C c) * F) G = C (C c) * Jac F G := by
  simp only [Jac, derivative_C_mul, D2_Cmul]; ring

theorem jac_smul_r (c : K.Carrier) (F G : K.Carrier[X][X]) :
    Jac F (C (C c) * G) = C (C c) * Jac F G := by
  simp only [Jac, derivative_C_mul, D2_Cmul]; ring

theorem jac_self (F : K.Carrier[X][X]) : Jac F F = 0 := by
  simp only [Jac]; ring

theorem jac_cyc (A B G : K.Carrier[X][X]) :
    Jac (A * B) G + Jac (B * G) A + Jac (G * A) B = 0 := by
  simp only [Jac, derivative_mul, D2_mul]; ring

theorem jacobian_cyclic (m n : ℕ) : IsCyclic1Cocycle (poly2AlgOps K) (jacobianForm K m n) := by
  have S := @ψ2_surj K
  refine ⟨fun a b c => ?_, fun k a b => ?_, fun a b c => ?_, fun k a b => ?_, fun a => ?_,
    fun a b c => ?_⟩
  · obtain ⟨A, rfl⟩ := S a; obtain ⟨B, rfl⟩ := S b; obtain ⟨G, rfl⟩ := S c
    dsimp only [poly2AlgOps]
    rw [ψ2_add, jac_eq, jac_eq, jac_eq, jac_add_l]; simp
  · obtain ⟨A, rfl⟩ := S a; obtain ⟨B, rfl⟩ := S b
    dsimp only [poly2AlgOps]
    rw [ψ2_smul, jac_eq, jac_eq, jac_smul_l]; simp
  · obtain ⟨A, rfl⟩ := S a; obtain ⟨B, rfl⟩ := S b; obtain ⟨G, rfl⟩ := S c
    dsimp only [poly2AlgOps]
    rw [ψ2_add, jac_eq, jac_eq, jac_eq, jac_add_r]; simp
  · obtain ⟨A, rfl⟩ := S a; obtain ⟨B, rfl⟩ := S b
    dsimp only [poly2AlgOps]
    rw [ψ2_smul, jac_eq, jac_eq, jac_smul_r]; simp
  · obtain ⟨A, rfl⟩ := S a
    rw [jac_eq, jac_self]; simp
  · obtain ⟨A, rfl⟩ := S a; obtain ⟨B, rfl⟩ := S b; obtain ⟨G, rfl⟩ := S c
    dsimp only [poly2AlgOps]
    rw [ψ2_mul, ψ2_mul, ψ2_mul, jac_eq, jac_eq, jac_eq]
    have hz := congrArg (fun P => (P.coeff m).coeff n) (jac_cyc A B G)
    simp only [coeff_add, coeff_zero] at hz
    simpa using hz

theorem jac_mono (m n m' n' : ℕ) :
    ((Jac (X ^ (m + 1) : K.Carrier[X][X]) (C (X ^ (n + 1)))).coeff m').coeff n' =
      if m' = m ∧ n' = n then ((m : K.Carrier) + 1) * ((n : K.Carrier) + 1) else 0 := by
  have hJ : Jac (X ^ (m + 1) : K.Carrier[X][X]) (C (X ^ (n + 1))) =
      C (C (((m : K.Carrier) + 1) * ((n : K.Carrier) + 1)) * X ^ n) * X ^ m := by
    simp only [Jac, D2_C, D2_X_pow, derivative_C, zero_mul, sub_zero, derivative_X_pow,
      Nat.add_sub_cancel]
    rw [show ((↑(m + 1) : K.Carrier[X])) = C ((m : K.Carrier) + 1) by simp]
    simp only [map_mul]
    push_cast
    ring
  rw [hJ, coeff_C_mul_X_pow]
  by_cases h1 : m' = m
  · rw [if_pos h1, coeff_C_mul_X_pow]
    by_cases h2 : n' = n
    · rw [if_pos h2, if_pos ⟨h1, h2⟩]
    · rw [if_neg h2, if_neg (fun h => h2 h.2)]
  · rw [if_neg h1, if_neg (fun h => h1 h.1), coeff_zero]

end poly2

/-! ## `sl₂ ⊗ T K[T]` -/

section plus
variable {K : CharZeroFieldData}

def plusEmb (x : (sl2PlusOps K).Carrier) : (sl2Ops (poly1AlgOps K)).Carrier :=
  (x.1.1, x.2.1.1, x.2.2.1)

theorem plusEmb_inj {x y : (sl2PlusOps K).Carrier} (h : plusEmb x = plusEmb y) : x = y := by
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨y1, y2, y3⟩ := y
  simp only [plusEmb, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [Subtype.ext h1, Subtype.ext h2, Subtype.ext h3]

theorem plus_lie : IsLieAlg (sl2PlusOps K) := by
  letI := crR (poly1AlgOps K) poly1_comm
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15⟩ :=
    sl2_lie (poly1AlgOps K) _ (compat_of _ poly1_comm)
  refine ⟨fun x y z => plusEmb_inj (H1 (plusEmb x) (plusEmb y) (plusEmb z)),
    fun x => plusEmb_inj (H2 (plusEmb x)), fun x => plusEmb_inj (H3 (plusEmb x)),
    fun x y => plusEmb_inj (H4 (plusEmb x) (plusEmb y)), fun x => plusEmb_inj (H5 (plusEmb x)),
    fun c x y => plusEmb_inj (H6 c (plusEmb x) (plusEmb y)),
    fun c d x => plusEmb_inj (H7 c d (plusEmb x)), fun c d x => plusEmb_inj (H8 c d (plusEmb x)),
    fun x => plusEmb_inj (H9 (plusEmb x)),
    fun x y z => plusEmb_inj (H10 (plusEmb x) (plusEmb y) (plusEmb z)),
    fun c x y => plusEmb_inj (H11 c (plusEmb x) (plusEmb y)),
    fun x y z => plusEmb_inj (H12 (plusEmb x) (plusEmb y) (plusEmb z)),
    fun c x y => plusEmb_inj (H13 c (plusEmb x) (plusEmb y)),
    fun x => plusEmb_inj (H14 (plusEmb x)),
    fun x y z => plusEmb_inj (H15 (plusEmb x) (plusEmb y) (plusEmb z))⟩

theorem plus_mul1 (p q : Poly1Plus K) : (poly1PlusMul K p q).1.1 1 = 0 := by
  have hp := p.2
  have hq := q.2
  simp only [poly1PlusMul, poly1Mul, finSum_eq, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [kmul, kzero] at hp hq ⊢
  simp [hp, hq]

theorem plus_cocycles : ∃ (β₁ β₂ β₃ : (sl2PlusOps K).Carrier → K.Carrier),
    IsCE1Cocycle (sl2PlusOps K) β₁ ∧ IsCE1Cocycle (sl2PlusOps K) β₂ ∧
    IsCE1Cocycle (sl2PlusOps K) β₃ ∧
    ∀ c₁ c₂ c₃ : K.Carrier,
      (∀ x, K.add (K.add (K.mul c₁ (β₁ x)) (K.mul c₂ (β₂ x))) (K.mul c₃ (β₃ x)) = K.zero) →
      c₁ = K.zero ∧ c₂ = K.zero ∧ c₃ = K.zero := by
  refine ⟨fun x => x.1.1.1 1, fun x => x.2.1.1.1 1, fun x => x.2.2.1.1 1,
    ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun x y => ?_⟩,
    ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun x y => ?_⟩,
    ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun x y => ?_⟩, ?_⟩
  · simp only [sl2PlusOps, poly1PlusAdd, poly1PlusNeg, poly1Add, poly1Neg, plus_mul1]; simp
  · simp only [sl2PlusOps, poly1PlusAdd, poly1PlusNeg, poly1Add, poly1Neg, plus_mul1]; simp
  · simp only [sl2PlusOps, poly1PlusAdd, poly1PlusNeg, poly1Add, poly1Neg, plus_mul1]; simp
  · intro c₁ c₂ c₃ h
    let Tp : Poly1Plus K := ⟨ψ1 K X, by simp [ψ1]⟩
    let Zp : Poly1Plus K := ⟨poly1Const K K.zero, rfl⟩
    have t1 := h (Tp, Zp, Zp)
    have t2 := h (Zp, Tp, Zp)
    have t3 := h (Zp, Zp, Tp)
    simp [Tp, Zp, ψ1, poly1Const] at t1 t2 t3
    exact ⟨t1, t2, t3⟩

end plus

/-! ## The amalgam -/

section amalgam
variable {K : CharZeroFieldData}

abbrev trivL (K : CharZeroFieldData) : LieAlgOps K where
  Carrier := K.Carrier
  zero := K.zero
  add := K.add
  neg := K.neg
  smul := K.mul
  bracket := fun _ _ => K.zero

theorem trivL_lie : IsLieAlg (trivL K) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    dsimp only [trivL] <;> (try simp only [kadd, kmul, kneg, kzero, kone]) <;> ring

def f1 : (sl2Ops (baseAlgOps K)).Carrier → (trivL K).Carrier := fun _ => K.zero

def f2 : (b2Ops (poly1AlgOps K)).Carrier → (trivL K).Carrier := fun x => x.2.1 1

theorem f1_hom : IsLieHom (L₁ := sl2Ops (baseAlgOps K)) (L₂ := trivL K) f1 :=
  ⟨fun _ _ => by simp [f1, trivL], fun _ _ => by simp [f1, trivL], fun _ _ => rfl⟩

theorem f2_hom : IsLieHom (L₁ := b2Ops (poly1AlgOps K)) (L₂ := trivL K) f2 :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => by simp [f2, b2Ops, trivL, poly1Const]⟩

theorem f12 : ∀ a, f1 (b2InclSl2 K a) = f2 (b2ConstIncl K a) := fun a => by
  simp [f1, f2, b2ConstIncl, poly1Const] <;> rfl

noncomputable def y0 : (b2Ops (poly1AlgOps K)).Carrier := (poly1Const K K.zero, ψ1 K X)

theorem key_brk : b2PolyInclSl2Poly K y0 = (sl2Ops (poly1AlgOps K)).bracket
    (sl2ConstIncl K (K.one, K.zero, K.zero)) (poly1Const K K.zero, poly1Const K K.zero, ψ1 K X) := by
  simp only [b2PolyInclSl2Poly, y0, sl2ConstIncl, sl2Ops, poly1AlgOps, ψ1_const, ψ1_add, ψ1_neg,
    ψ1_mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> simp

theorem f2_y0 : f2 (y0 (K := K)) = K.one := by
  simp [f2, y0, ψ1] <;> rfl

theorem not_pushout :
    ¬ IsLiePushout (b2InclSl2 K) (b2ConstIncl K) (sl2ConstIncl K) (b2PolyInclSl2Poly K) := by
  rintro ⟨-, -, -, -, U⟩
  obtain ⟨h, ⟨-, -, hbr⟩, -, h2, -⟩ := U (trivL K) f1 f2 trivL_lie f1_hom f2_hom f12
  have t := h2 y0
  rw [key_brk, hbr, f2_y0] at t
  exact K.zero_ne_one t

theorem not_iso (P : LieAlgOps K)
    (ι₁ : (sl2Ops (baseAlgOps K)).Carrier → P.Carrier)
    (ι₂ : (b2Ops (poly1AlgOps K)).Carrier → P.Carrier)
    (Ψ : P.Carrier → (sl2Ops (poly1AlgOps K)).Carrier)
    (hP : IsLiePushout (b2InclSl2 K) (b2ConstIncl K) ι₁ ι₂)
    (h2 : ∀ y, Ψ (ι₂ y) = b2PolyInclSl2Poly K y) : ¬ IsLieIso Ψ := by
  rintro ⟨-, g, ⟨-, -, gbr⟩, gf, -⟩
  obtain ⟨-, -, -, -, U⟩ := hP
  obtain ⟨h, ⟨-, -, hbr⟩, -, hh2, -⟩ := U (trivL K) f1 f2 trivL_lie f1_hom f2_hom f12
  have t := hh2 y0
  rw [← gf (ι₂ y0), h2 y0, key_brk, gbr, hbr, f2_y0] at t
  exact K.zero_ne_one t

end amalgam

/-! ## Cyclic cocycles on `K[T]` -/

section hc1
variable {K : CharZeroFieldData}

def pull (α : Poly1 K → Poly1 K → K.Carrier) (P Q : K.Carrier[X]) : K.Carrier :=
  α (ψ1 K P) (ψ1 K Q)

theorem hc1_zero (α : (poly1AlgOps K).Carrier → (poly1AlgOps K).Carrier → K.Carrier)
    (hα : IsCyclic1Cocycle (poly1AlgOps K) α) (f g : (poly1AlgOps K).Carrier) :
    α f g = K.zero := by
  obtain ⟨ha1, hs1, ha2, hs2, halt, hcyc⟩ := hα
  have A1 : ∀ P1 P2 Q, pull α (P1 + P2) Q = pull α P1 Q + pull α P2 Q := fun P1 P2 Q => by
    simp only [pull, ← ψ1_add]; exact ha1 _ _ _
  have A2 : ∀ P Q1 Q2, pull α P (Q1 + Q2) = pull α P Q1 + pull α P Q2 := fun P Q1 Q2 => by
    simp only [pull, ← ψ1_add]; exact ha2 _ _ _
  have S1 : ∀ c P Q, pull α (C c * P) Q = c * pull α P Q := fun c P Q => by
    simp only [pull, ← ψ1_smul]; exact hs1 _ _ _
  have S2 : ∀ c P Q, pull α P (C c * Q) = c * pull α P Q := fun c P Q => by
    simp only [pull, ← ψ1_smul]; exact hs2 _ _ _
  have Al : ∀ P, pull α P P = 0 := fun P => halt _
  have Cy : ∀ P Q R, pull α (P * Q) R + pull α (Q * R) P + pull α (R * P) Q = 0 :=
    fun P Q R => by simp only [pull, ← ψ1_mul]; exact hcyc _ _ _
  have anti : ∀ P Q, pull α P Q + pull α Q P = 0 := fun P Q => by
    have := Al (P + Q)
    rw [A1, A2, A2, Al, Al] at this
    linear_combination this
  have z1 : ∀ P, pull α P 1 = 0 := fun P => by
    have := Cy P 1 1
    simp only [mul_one, one_mul] at this
    linear_combination this - anti P 1
  have step : ∀ P Q R, pull α P (Q * R) = pull α (P * Q) R + pull α (R * P) Q := fun P Q R => by
    linear_combination anti (Q * R) P - Cy P Q R
  have claim : ∀ (n : ℕ) (P : K.Carrier[X]), pull α P (X ^ (n + 1)) = ((n : K.Carrier) + 1) * pull α (P * X ^ n) X := by
    intro n
    induction n with
    | zero => intro P; simp
    | succ n ih =>
      intro P
      rw [pow_succ' X (n + 1), step, ih (P * X)]
      rw [show P * X * X ^ n = P * X ^ (n + 1) by ring, show X ^ (n + 1) * P = P * X ^ (n + 1) by ring]
      push_cast
      ring
  have zX : ∀ k : ℕ, pull α (X ^ k) X = 0 := fun k => by
    have h := claim k 1
    rw [one_mul] at h
    have h' : ((k : K.Carrier) + 1) * pull α (X ^ k) X = 0 := by
      linear_combination -h + anti 1 (X ^ (k + 1)) - z1 (X ^ (k + 1))
    exact (mul_eq_zero.mp h').resolve_left (Nat.cast_add_one_ne_zero k)
  have zQX : ∀ Q, pull α Q X = 0 := fun Q => by
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => rw [A1, hp, hq, add_zero]
    | monomial k c => rw [← C_mul_X_pow_eq_monomial, S1, zX, mul_zero]
  have zP : ∀ P n, pull α P (X ^ n) = 0 := fun P n => by
    cases n with
    | zero => rw [pow_zero, z1]
    | succ n => rw [claim, zQX, mul_zero]
  have zall : ∀ P Q, pull α P Q = 0 := fun P Q => by
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => rw [A2, hp, hq, add_zero]
    | monomial k c => rw [← C_mul_X_pow_eq_monomial, S2, zP, mul_zero]
  obtain ⟨P, rfl⟩ := ψ1_surj f
  obtain ⟨Q, rfl⟩ := ψ1_surj g
  exact zall P Q

end hc1

/-! ## Independence of the Jacobian classes -/

section indep
variable {K : CharZeroFieldData}

theorem kassel_val (m n m' n' : ℕ) :
    kassel2Form (poly2AlgOps K) (jacobianForm K m' n')
      (poly2Const K K.zero, ψ2 K (X ^ (m + 1)), poly2Const K K.zero)
      (poly2Const K K.zero, ψ2 K (C (X ^ (n + 1))), poly2Const K K.zero) =
      2 * (if m' = m ∧ n' = n then ((m : K.Carrier) + 1) * ((n : K.Carrier) + 1) else 0) := by
  have z : jacobianForm K m' n' (poly2Const K K.zero) (poly2Const K K.zero) = 0 := by
    rw [ψ2_const, jac_eq, kzero, map_zero, map_zero, jac_self]; simp
  simp only [kassel2Form, z, jac_eq, jac_mono, kadd]
  ring

theorem combo_zero (m n : ℕ) (L : List (K.Carrier × ℕ × ℕ)) (hL : ∀ u ∈ L, u.2 ≠ (m, n)) :
    jacobianKasselCombo K L
      (poly2Const K K.zero, ψ2 K (X ^ (m + 1)), poly2Const K K.zero)
      (poly2Const K K.zero, ψ2 K (C (X ^ (n + 1))), poly2Const K K.zero) = 0 := by
  induction L with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨c, m', n'⟩ := s
    simp only [jacobianKasselCombo]
    rw [kassel_val, ih (fun u hu => hL u (List.mem_cons_of_mem _ hu))]
    have hs := hL (c, m', n') List.mem_cons_self
    have hne : ¬ (m' = m ∧ n' = n) := fun h => hs (by simp [h.1, h.2])
    rw [if_neg hne]
    simp only [kadd, kmul]
    ring

theorem combo_val (m n : ℕ) (d : K.Carrier) (L : List (K.Carrier × ℕ × ℕ))
    (hpd : PairwiseDistinctPairs L) (ht : (d, m, n) ∈ L) :
    jacobianKasselCombo K L
      (poly2Const K K.zero, ψ2 K (X ^ (m + 1)), poly2Const K K.zero)
      (poly2Const K K.zero, ψ2 K (C (X ^ (n + 1))), poly2Const K K.zero) =
      d * (2 * (((m : K.Carrier) + 1) * ((n : K.Carrier) + 1))) := by
  induction L with
  | nil => simp at ht
  | cons s rest ih =>
    obtain ⟨c, m', n'⟩ := s
    obtain ⟨hd, hrest⟩ := hpd
    simp only [jacobianKasselCombo]
    rw [kassel_val]
    rcases List.mem_cons.mp ht with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [combo_zero m n rest (fun u hu => hd u hu), if_pos (show m = m ∧ n = n from ⟨rfl, rfl⟩)]
      simp only [kadd, kmul]
      ring
    · rw [ih hrest h]
      have hs := hd (d, m, n) h
      have hne : ¬ (m' = m ∧ n' = n) := fun h' => hs (by simp [h'.1, h'.2])
      rw [if_neg hne]
      simp only [kadd, kmul]
      ring

theorem indep_main (terms : List (K.Carrier × ℕ × ℕ)) (hpd : PairwiseDistinctPairs terms)
    (hcob : IsCE2Coboundary (sl2Ops (poly2AlgOps K)) (jacobianKasselCombo K terms)) :
    ∀ t, t ∈ terms → t.1 = K.zero := by
  letI := crR (poly2AlgOps K) poly2_comm
  have hc := compat_of (poly2AlgOps K) poly2_comm
  have hL := sl2_lie (poly2AlgOps K) _ hc
  obtain ⟨β, hβ, hb⟩ := hcob
  rintro ⟨d, m, n⟩ ht
  have t := hb (poly2Const K K.zero, ψ2 K (X ^ (m + 1)), poly2Const K K.zero)
      (poly2Const K K.zero, ψ2 K (C (X ^ (n + 1))), poly2Const K K.zero)
  rw [show (sl2Ops (poly2AlgOps K)).bracket
      (poly2Const K K.zero, ψ2 K (X ^ (m + 1)), poly2Const K K.zero)
      (poly2Const K K.zero, ψ2 K (C (X ^ (n + 1))), poly2Const K K.zero) =
      (sl2Ops (poly2AlgOps K)).zero from brk_hh _ _ hc _ _, lin_zero hL β hβ,
    combo_val m n d terms hpd ht] at t
  have hne : (2 * (((m : K.Carrier) + 1) * ((n : K.Carrier) + 1))) ≠ 0 :=
    mul_ne_zero (by norm_num) (mul_ne_zero (Nat.cast_add_one_ne_zero m) (Nat.cast_add_one_ne_zero n))
  exact (mul_eq_zero.mp t).resolve_right hne

end indep

end OMA.P_mo_177645

open OMA.P_mo_177645
theorem OMA.solution : type_of% @OMA.S_mo_177645.main := by
  intro K
  have c1 := poly1_comm (K := K)
  have c2 := poly2_comm (K := K)
  have cb := base_comm K
  refine ⟨c1, c2, fun R hR => ?_, plus_lie, not_pushout, ?_, ?_, fun ω hω => whitehead2 ω hω,
    ⟨cartan_cocycle, cartan_not_cob⟩, ?_, ?_, fun α hα => hc1_zero α hα, plus_cocycles,
    jacobian_cyclic, fun terms hpd hcob => indep_main terms hpd hcob⟩
  · letI := crR R hR
    exact ⟨sl2_lie R _ (compat_of R hR), b2_lie R _ (compat_of R hR)⟩
  · intro P ι₁ ι₂ Ψ hP _ _ h2
    exact not_iso P ι₁ ι₂ Ψ hP h2
  · letI := crR _ cb
    exact sl2_H1 _ _ (compat_of _ cb)
  · intro R α hR hα
    letI := crR R hR
    exact ⟨kassel_cocycle R _ (compat_of R hR) α hα, kassel_iff R _ (compat_of R hR) α hα⟩
  · letI := crR _ c1
    exact sl2_H1 _ _ (compat_of _ c1)

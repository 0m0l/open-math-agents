import OMAStatements.S_mo_245325
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Totient
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Group
import Mathlib.Tactic.NoncommRing
/- Generic group counting and congruence reduction lemmas are from @bufoproover,
   Left to Solve PR #188786, fixed head 4a69e6ed4a721af9daa8a11f5909e299b88f82ac.
   The older statement uses different models and conventions for this counting problem. -/
namespace OMA.S_mo_245325

open scoped Pointwise

abbrev GLMod (n r : ℕ) :=
  Matrix.GeneralLinearGroup (Fin n) (ZMod r)

abbrev CyclicSubgroupsOfOrder (G : Type*) [Group G] (d : ℕ) :=
  { H : Subgroup G // IsCyclic ↥H ∧ Nat.card ↥H = d }

noncomputable def cyclicConjCount (G : Type*) [Group G] (d : ℕ) : ℕ :=
  Nat.card (Quotient (Setoid.comap
    (fun H : CyclicSubgroupsOfOrder G d => H.val)
    (MulAction.orbitRel (ConjAct G) (Subgroup G))))

noncomputable def powerConjCountFormula (G : Type*) [Group G] (d : ℕ) : ℕ := by
  classical
  exact
    ((Finset.range d).filter (fun a => Nat.Coprime a d)).sum
        (fun a => Nat.card { z : G × G //
          orderOf z.2 = d ∧ z.1 * z.2 ^ a * z.1⁻¹ = z.2 }) /
      (Nat.card G * Nat.totient d)


end OMA.S_mo_245325

open OMA.S_mo_245325
open scoped Pointwise BigOperators
open Subgroup Matrix
namespace OMA.Work245325

noncomputable def quotMapEquiv {A B : Type*} (s : Setoid A) (t : Setoid B) (f : A → B)
    (hf : ∀ a b, s a b ↔ t (f a) (f b)) (hs : ∀ b, ∃ a, t (f a) b) : Quotient s ≃ Quotient t := by
  let F : Quotient s → Quotient t := Quotient.map f (fun a b h => (hf a b).mp h)
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · intro a b
    induction a using Quotient.inductionOn with | h a =>
      induction b using Quotient.inductionOn with | h b =>
        intro h
        exact Quotient.sound ((hf a b).mpr (Quotient.exact h))
  · intro q
    induction q using Quotient.inductionOn with | h q =>
      obtain ⟨a, ha⟩ := hs q
      exact ⟨Quotient.mk _ a, Quotient.sound ha⟩

section
variable {G : Type*} [Group G] {d : ℕ}

abbrev El (G : Type*) [Group G] (d : ℕ) := {x : G // orderOf x = d}
abbrev Cs (G : Type*) [Group G] (d : ℕ) := Setoid.comap
  (fun H : CyclicSubgroupsOfOrder G d => H.val) (MulAction.orbitRel (ConjAct G) (Subgroup G))
abbrev Cq (G : Type*) [Group G] (d : ℕ) := Quotient (Cs G d)
def cyc (x : El G d) : CyclicSubgroupsOfOrder G d :=
  ⟨zpowers x.val, inferInstance, (Nat.card_zpowers _).trans x.property⟩

lemma cyc_surj : Function.Surjective (cyc (G := G) (d := d)) := by
  intro H
  obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp H.property.1
  have he : zpowers (x : G) = H.val := by
    have ht : (⊤ : Subgroup H.val).map H.val.subtype = H.val := by
      ext z; exact ⟨fun ⟨w, _, hw⟩ => hw ▸ w.property, fun hz => ⟨⟨z,hz⟩, mem_top _, rfl⟩⟩
    simpa only [MonoidHom.map_zpowers, ht, Subgroup.coe_subtype] using congrArg (Subgroup.map H.val.subtype) hx
  refine ⟨⟨x, ?_⟩, Subtype.ext he⟩
  rw [← Nat.card_zpowers, he, H.property.2]

lemma smul_zp (g : ConjAct G) (x : G) : g • zpowers x = zpowers (g • x) :=
  MonoidHom.map_zpowers _ _

lemma ord_smul (g : ConjAct G) (x : G) : orderOf (g • x) = orderOf x :=
  (MulAut.conj (ConjAct.ofConjAct g)).orderOf_eq x

lemma zp_eq_iff [Finite G] {x y : G} (he : orderOf x = orderOf y) :
    zpowers x = zpowers y ↔ x ∈ zpowers y := by
  refine ⟨fun h => h ▸ mem_zpowers x, fun h => ?_⟩
  have hl : zpowers x ≤ zpowers y := zpowers_le.mpr h
  exact Subgroup.eq_of_le_of_card_ge hl (by simp only [Nat.card_zpowers, he, le_refl])

lemma exp_exists [Finite G] {x y : G} (hx : orderOf x = d) (hy : orderOf y = d) (hm : y ∈ zpowers x) :
    ∃ a : ℕ, a < d ∧ a.Coprime d ∧ x ^ a = y := by
  obtain ⟨b, hb⟩ := mem_zpowers_iff.mp hm
  have hd : 0 < d := hx ▸ orderOf_pos x
  let a := (b % (d : ℤ)).toNat
  have ha : (a : ℤ) = b % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have alt : a < d := by have := Int.emod_lt_of_pos b (show 0 < (d : ℤ) by omega); omega
  have hep : x ^ a = y := by
    rw [← zpow_natCast, ← hb, zpow_eq_zpow_iff_modEq, hx, ha]
    exact Int.mod_modEq _ _
  have hh : d / d.gcd a = d := by simpa only [orderOf_pow, hx] using (congrArg orderOf hep).trans hy
  have he := Nat.div_mul_cancel (Nat.gcd_dvd_left d a)
  rw [hh] at he
  have hg : d.gcd a = 1 := Nat.eq_of_mul_eq_mul_left hd (by simpa only [mul_one] using he)
  exact ⟨a, alt, Nat.Coprime.symm hg, hep⟩

abbrev Agent (G : Type*) (d : ℕ) := ConjAct G × (ZMod d)ˣ

instance [Finite G] [NeZero d] : MulAction (Agent G d) (El G d) where
  smul a x := ⟨a.1 • (x.val ^ (a.2.val).val), (ord_smul _ _).trans
    ((Nat.Coprime.orderOf_pow (x.property.symm ▸ (ZMod.val_coe_unit_coprime a.2).symm)).trans x.property)⟩
  one_smul x := by
    apply Subtype.ext
    change (1 : ConjAct G) • (x.val ^ ((1 : ZMod d).val)) = x.val
    rw [one_smul]
    calc
      _ = x.val ^ (1 : ℕ) := by
        rw [pow_eq_pow_iff_modEq, x.property, ← ZMod.natCast_eq_natCast_iff]
        simp
      _ = _ := pow_one _
  mul_smul a b x := by
    apply Subtype.ext
    change (a.1 * b.1) • (x.val ^ ((a.2 * b.2 : (ZMod d)ˣ).val).val) =
      a.1 • ((b.1 • x.val ^ b.2.val.val) ^ a.2.val.val)
    rw [mul_smul, ← smul_pow', ← pow_mul]
    congr 2
    rw [pow_eq_pow_iff_modEq, x.property, ← ZMod.natCast_eq_natCast_iff]
    simp [mul_comm]

abbrev Es (G : Type*) [Group G] [Finite G] (d : ℕ) [NeZero d] :=
  MulAction.orbitRel (Agent G d) (El G d)

lemma orbit_cyc [Finite G] [NeZero d] (y x : El G d) :
    Es G d y x ↔ Cs G d (cyc y) (cyc x) := by
  change (∃ a : Agent G d, a • x = y) ↔ (∃ g : ConjAct G, g • zpowers x.val = zpowers y.val)
  constructor
  · rintro ⟨⟨g,u⟩, h⟩
    have he : g • (x.val ^ u.val.val) = y.val := congrArg Subtype.val h
    have hp : zpowers (x.val ^ u.val.val) = zpowers x.val :=
      (zp_eq_iff (Nat.Coprime.orderOf_pow (x.property.symm ▸ (ZMod.val_coe_unit_coprime u).symm))).2
        (npow_mem_zpowers _ _)
    exact ⟨g, by rw [← hp, smul_zp, he]⟩
  · rintro ⟨g, hg⟩
    have hm : y.val ∈ zpowers (g • x.val) := by
      rw [← smul_zp, hg]; exact mem_zpowers _
    obtain ⟨a, ha, hc, he⟩ := exp_exists ((ord_smul _ _).trans x.property) y.property hm
    refine ⟨(g, ZMod.unitOfCoprime a hc), Subtype.ext ?_⟩
    change g • (x.val ^ ((a : ZMod d).val)) = y.val
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt ha, smul_pow']

noncomputable def quotEquiv [Finite G] [NeZero d] : Quotient (Es G d) ≃ Cq G d :=
  quotMapEquiv _ _ cyc orbit_cyc (fun b => by
    obtain ⟨a, rfl⟩ := cyc_surj b
    exact ⟨a, (Cs G d).refl _⟩)

def exps (d : ℕ) := (Finset.range d).filter (fun a => a.Coprime d)
abbrev Exp (d : ℕ) := ↥(exps d)

def unitExp [NeZero d] : (ZMod d)ˣ ≃ Exp d where
  toFun u := ⟨u.val.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩⟩
  invFun a := ZMod.unitOfCoprime a.val (Finset.mem_filter.mp a.property).2
  left_inv u := Units.ext (ZMod.natCast_zmod_val _)
  right_inv a := by
    apply Subtype.ext
    change ((a.val : ZMod d).val) = a.val
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp a.property).1)]

abbrev Pairs (G : Type*) [Group G] (d a : ℕ) := { z : G × G //
  orderOf z.2 = d ∧ z.1 * z.2 ^ a * z.1⁻¹ = z.2 }

lemma pair_sum [Fintype G] (a : ℕ) : Nat.card (Pairs G d a) =
    ∑ g : G, Nat.card { z : El G d // g * z.val ^ a * g⁻¹ = z.val } := by
  classical
  letI : ∀ g : G, Fintype { z : El G d // g * z.val ^ a * g⁻¹ = z.val } := fun _ => Fintype.ofFinite _
  let e : Pairs G d a ≃ Σ g : G, { z : El G d // g * z.val ^ a * g⁻¹ = z.val } :=
    ⟨fun z => ⟨z.val.1, ⟨⟨z.val.2, z.property.1⟩, z.property.2⟩⟩,
      fun z => ⟨(z.1,z.2.val.val), z.2.val.property,z.2.property⟩,
      by rintro ⟨⟨g,x⟩,h⟩; rfl, by rintro ⟨g,⟨⟨x,h⟩,h'⟩⟩; rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Nat.card_eq_fintype_card]

lemma fixed_sum [Fintype G] [NeZero d] :
    ∑ a ∈ exps d, Nat.card (Pairs G d a) =
      Nat.card (Cq G d) * (Nat.card G * Nat.totient d) := by
  classical
  letI : Fintype (Agent G d) := Fintype.ofFinite _
  letI : ∀ a : Agent G d, Fintype (MulAction.fixedBy (El G d) a) := fun _ => Fintype.ofFinite _
  letI : Fintype (Quotient (Es G d)) := Fintype.ofFinite _
  have hb := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Agent G d) (El G d)
  simp_rw [← Nat.card_eq_fintype_card] at hb
  rw [Nat.card_congr quotEquiv, Nat.card_prod] at hb
  have hG : Nat.card (ConjAct G) = Nat.card G := Nat.card_congr ConjAct.ofConjAct.toEquiv
  have hd : Nat.card (ZMod d)ˣ = Nat.totient d := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  rw [hG, hd] at hb
  rw [← hb, ← Finset.sum_attach]
  let e : (Exp d × G) ≃ Agent G d :=
    (Equiv.prodCongr unitExp.symm ConjAct.toConjAct.toEquiv).trans (Equiv.prodComm _ _)
  calc
    _ = ∑ z : Exp d × G, Nat.card {x : El G d // z.2 * x.val ^ z.1.val * z.2⁻¹ = x.val} := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl (fun a _ => pair_sum a.val)
    _ = _ := by
      apply Finset.sum_equiv e (by simp)
      intro z hz
      have ha := congrArg Subtype.val (unitExp.apply_symm_apply z.1)
      change ((unitExp.symm z.1).val).val = z.1.val at ha
      apply Nat.card_congr
      apply Equiv.subtypeEquivRight
      intro x
      change (z.2 * x.val ^ z.1.val * z.2⁻¹ = x.val) ↔ (e z) • x = x
      rw [Subtype.ext_iff]
      change _ ↔ z.2 * x.val ^ ((unitExp.symm z.1).val).val * z.2⁻¹ = x.val
      rw [ha]

lemma formula [Finite G] (hd : 0 < d) : cyclicConjCount G d = powerConjCountFormula G d := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  letI : NeZero d := ⟨hd.ne'⟩
  change Nat.card (Cq G d) = (∑ a ∈ exps d, Nat.card (Pairs G d a)) / _
  rw [fixed_sum, Nat.mul_div_cancel]
  exact Nat.mul_pos (Nat.card_pos) (Nat.totient_pos.mpr hd)

lemma orbit_iff [Finite G] [NeZero d] (y x : El G d) : Es G d y x ↔
    ∃ (g : G) (u : (ZMod d)ˣ), g * x.val ^ u.val.val * g⁻¹ = y.val := by
  constructor
  · rintro ⟨⟨g,u⟩, h⟩
    exact ⟨ConjAct.ofConjAct g, u, congrArg Subtype.val h⟩
  · rintro ⟨g,u,h⟩
    exact ⟨(ConjAct.toConjAct g, u), Subtype.ext h⟩

end

section
variable {G H : Type*} [Group G] [Group H] (f : G →* H) {k : ℕ}

lemma ker_pow (x : G) (hx : f x = 1) : x ^ Nat.card f.ker = 1 := by
  have h : (⟨x,hx⟩ : f.ker) ^ Nat.card f.ker = 1 := pow_card_eq_one'
  simpa only [Subgroup.coe_pow, Subgroup.coe_one] using congrArg (fun a : f.ker => (a : G)) h

lemma ord_reduce (hc : k.Coprime (Nat.card f.ker)) (x : G) (hx : x ^ k = 1) :
    orderOf (f x) = orderOf x := by
  let t := orderOf (f x)
  have hkt : (x ^ t) ^ k = 1 := by rw [← pow_mul, Nat.mul_comm t k, pow_mul, hx, one_pow]
  have hnt : (x ^ t) ^ Nat.card f.ker = 1 := ker_pow f (x ^ t) (by rw [map_pow, pow_orderOf_eq_one])
  have ht : orderOf (x ^ t) ∣ 1 := hc.gcd_eq_one ▸
    Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hkt) (orderOf_dvd_iff_pow_eq_one.mpr hnt)
  have hx1 : x ^ t = 1 := by simpa only [pow_one] using (orderOf_dvd_iff_pow_eq_one.mp ht)
  exact Nat.dvd_antisymm (orderOf_map_dvd f x) (orderOf_dvd_iff_pow_eq_one.mpr hx1)

lemma pw_of_ord {x : G} (hx : orderOf x = k) : x ^ k = 1 := hx ▸ pow_orderOf_eq_one x

noncomputable def reduceEquiv [Finite G] [Finite H] [NeZero k]
    (hf : Function.Surjective f) (hc : k.Coprime (Nat.card f.ker))
    (hconj : ∀ x y : G, x ^ k = 1 → y ^ k = 1 → f x = f y → ∃ g : G, g * x * g⁻¹ = y) :
    Quotient (Es G k) ≃ Quotient (Es H k) := by
  let F : El G k → El H k := fun x => ⟨f x.val, (ord_reduce f hc x.val (pw_of_ord x.property)).trans x.property⟩
  refine quotMapEquiv _ _ F ?_ ?_
  · intro y x
    rw [orbit_iff, orbit_iff]
    constructor
    · rintro ⟨g,u,he⟩
      exact ⟨f g, u, by simpa only [F, map_mul, map_pow, map_inv] using congrArg f he⟩
    · rintro ⟨g,u,he⟩
      obtain ⟨b, hb⟩ := hf g
      let z : El G k := ((ConjAct.toConjAct b, u) : Agent G k) • x
      have hz : f z.val = f y.val := by
        change f (b * x.val ^ u.val.val * b⁻¹) = f y.val
        simpa only [map_mul, map_pow, map_inv, hb] using he
      obtain ⟨c, hcz⟩ := hconj z.val y.val (pw_of_ord z.property) (pw_of_ord y.property) hz
      refine ⟨c*b,u, ?_⟩
      change c * (b * x.val ^ u.val.val * b⁻¹) * c⁻¹ = y.val at hcz
      simpa only [_root_.mul_inv_rev, mul_assoc] using hcz
  · intro y
    obtain ⟨z, hz⟩ := hf y.val
    let N := Nat.card f.ker
    have hzk : f (z ^ k) = 1 := by rw [map_pow, hz, pw_of_ord y.property]
    have hzNk : (z ^ N) ^ k = 1 := by
      rw [← pow_mul, Nat.mul_comm N k, pow_mul]
      exact ker_pow f (z ^ k) hzk
    have hzN : f (z ^ N) = y.val ^ N := by rw [map_pow, hz]
    have horder : orderOf (z ^ N) = k := by
      rw [← ord_reduce f hc (z ^ N) hzNk, hzN,
        Nat.Coprime.orderOf_pow (y.property.symm ▸ hc), y.property]
    refine ⟨⟨z^N,horder⟩, (orbit_iff _ _).mpr ⟨1, ZMod.unitOfCoprime N hc.symm, ?_⟩⟩
    change (1 : H) * y.val ^ ((N : ZMod k).val) * 1⁻¹ = f (z ^ N)
    rw [hzN, one_mul, inv_one, mul_one, ZMod.val_natCast]
    simpa only [y.property] using pow_mod_orderOf y.val N

end

abbrev Mat (n r : ℕ) := Matrix (Fin n) (Fin n) (ZMod r)

def red (p s : ℕ) (hs : 0 < s) : ZMod (p ^ s) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p hs.ne') _

abbrev redMat {p s : ℕ} (hs : 0 < s) (n : ℕ) : Mat n (p ^ s) →+* Mat n p :=
  (red p s hs).mapMatrix

abbrev redGL {p s : ℕ} (hs : 0 < s) (n : ℕ) : GLMod n (p ^ s) →* GLMod n p :=
  GeneralLinearGroup.map (red p s hs)

lemma red_unit {p s : ℕ} (hp : p.Prime) (hs : 0 < s) (n : ℕ)
    (A : Mat n (p ^ s)) (h : IsUnit (redMat hs n A)) : IsUnit A := by
  change IsUnit ((red p s hs).mapMatrix A) at h
  rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det] at h
  rw [Matrix.isUnit_iff_isUnit_det]
  letI : NeZero (p ^ s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have ha := ZMod.natCast_zmod_val A.det
  rw [← ha, ZMod.isUnit_natCast_iff_not_dvd_pow hp hs]
  rw [← ha, map_natCast, ZMod.isUnit_iff_coprime] at h
  exact (hp.coprime_iff_not_dvd.mp h.symm)

lemma red_mat_surj {p s : ℕ} (hs : 0 < s) (n : ℕ) :
    Function.Surjective (redMat (p := p) hs n) := by
  classical
  let f := red p s hs
  have hf := ZMod.ringHom_surjective f
  intro A
  refine ⟨fun i j => (hf (A i j)).choose, Matrix.ext fun i j => ?_⟩
  exact (hf (A i j)).choose_spec

lemma red_GL_surj {p s : ℕ} (hp : p.Prime) (hs : 0 < s) (n : ℕ) :
    Function.Surjective (redGL (p := p) hs n) := by
  intro u
  obtain ⟨A, hA⟩ := red_mat_surj hs n u.val
  obtain ⟨v, hv⟩ := red_unit hp hs n A (hA.symm ▸ u.isUnit)
  exact ⟨v, Units.ext (by change redMat hs n v.val = u.val; rw [hv,hA])⟩

lemma mat_card (n r : ℕ) [NeZero r] : Nat.card (Mat n r) = r ^ (n*n) := by
  change Nat.card (Fin n → Fin n → ZMod r) = _
  rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, ← pow_mul]
  simp only [Nat.card_eq_fintype_card, ZMod.card]

noncomputable def ker_equiv {p s : ℕ} (hp : p.Prime) (hs : 0 < s) (n : ℕ) :
    (redGL (p := p) hs n).ker ≃ (redMat (p := p) hs n).toAddMonoidHom.ker := by
  let f := redMat (p := p) hs n
  let u := redGL (p := p) hs n
  let funF : u.ker → f.toAddMonoidHom.ker := fun x =>
    ⟨x.val.val - 1, by
      change f (x.val.val - 1) = 0
      have h : f x.val.val = 1 := congrArg Units.val x.property
      rw [map_sub, map_one, h, sub_self]⟩
  refine Equiv.ofBijective funF ⟨?_, ?_⟩
  · intro x y h
    apply Subtype.ext
    apply Units.ext
    have he : x.val.val - 1 = y.val.val - 1 := congrArg Subtype.val h
    exact sub_left_injective he
  · intro A
    have h : f (A.val + 1) = 1 := by
      have hA : f A.val = 0 := A.property
      rw [map_add, hA, map_one, zero_add]
    obtain ⟨v, hv⟩ := red_unit hp hs n (A.val + 1) (h.symm ▸ isUnit_one)
    refine ⟨⟨v, Units.ext ?_⟩, Subtype.ext ?_⟩
    · change f v.val = 1; rw [hv,h]
    · change v.val - 1 = A.val; rw [hv,add_sub_cancel_right]

lemma ker_card {p s : ℕ} (hp : p.Prime) (hs : 0 < s) (n : ℕ) :
    Nat.card (redGL (p := p) hs n).ker = p ^ ((s-1)*(n*n)) := by
  let f := redMat (p := p) hs n
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero (p^s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [Nat.card_congr (ker_equiv hp hs n)]
  have h := AddSubgroup.card_mul_index f.toAddMonoidHom.ker
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr (red_mat_surj hs n)] at h
  rw [Nat.card_congr AddSubgroup.topEquiv.toEquiv, mat_card, mat_card, ← pow_mul] at h
  change Nat.card f.toAddMonoidHom.ker = _
  apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos (n*n))
  rw [h, ← pow_add]
  congr 1
  rw [← Nat.succ_mul]
  congr 1
  omega

lemma conj_same_red {p s k n : ℕ} (hp : p.Prime) (hs : 0 < s) (hc : k.Coprime p)
    (x y : GLMod n (p ^ s)) (hx : x ^ k = 1) (hy : y ^ k = 1)
    (he : redGL hs n x = redGL hs n y) : ∃ g : GLMod n (p ^ s), g * x * g⁻¹ = y := by
  let X : Mat n (p ^ s) := x.val
  let Yi : Mat n (p ^ s) := (y⁻¹ : GLMod n (p ^ s)).val
  let Y : Mat n (p ^ s) := y.val
  let T : ℕ → Mat n (p ^ s) := fun i => Yi ^ i * X ^ i
  let A := ∑ i ∈ Finset.range k, T i
  have hA : redMat hs n A = (k : Mat n p) := by
    change redMat hs n (∑ i ∈ Finset.range k, T i) = _
    rw [map_sum]
    trans ∑ _i ∈ Finset.range k, (1 : Mat n p)
    · apply Finset.sum_congr rfl
      intro i hi
      have hh : redGL hs n (y⁻¹ ^ i * x ^ i) = 1 := by
        rw [map_mul, map_pow, map_pow, map_inv, he, inv_pow, inv_mul_cancel]
      exact congrArg Units.val hh
    · simp
  have hku : IsUnit (k : ZMod p) := (ZMod.isUnit_iff_coprime k p).mpr hc
  have hunit : IsUnit (redMat hs n A) := by
    rw [hA]
    simpa only [map_natCast] using hku.map (algebraMap (ZMod p) (Mat n p))
  obtain ⟨g,hg⟩ := red_unit hp hs n A hunit
  have hshift : ∑ i ∈ Finset.range k, T (i+1) = A := by
    have hTk : T k = T 0 := by
      have hX : X ^ k = 1 := congrArg Units.val hx
      have hi : y⁻¹ ^ k = 1 := by rw [inv_pow, hy, inv_one]
      have hY : Yi ^ k = 1 := congrArg Units.val hi
      simp [T,hX,hY]
    have ht := (Finset.sum_range_succ T k).symm.trans (Finset.sum_range_succ' T k)
    change A + T k = _ at ht
    rw [hTk] at ht
    exact add_right_cancel ht.symm
  have hYAX : Yi * A * X = A := by
    change Yi * (∑ i ∈ Finset.range k, T i) * X = A
    rw [Finset.mul_sum, Finset.sum_mul, ← hshift]
    apply Finset.sum_congr rfl
    intro i hi
    change Yi * (Yi ^ i * X ^ i) * X = Yi ^ (i+1) * X ^ (i+1)
    rw [pow_succ' Yi, pow_succ X]
    noncomm_ring
  refine ⟨g, mul_inv_eq_iff_eq_mul.mpr (Units.ext ?_)⟩
  change g.val * X = Y * g.val
  rw [hg]
  have ht := congrArg (Y * ·) hYAX
  have hyi : Y * Yi = 1 := y.val_inv
  simpa only [← mul_assoc, hyi, one_mul] using ht

lemma reduce_count {p s k n : ℕ} (hp : p.Prime) (hs : 0 < s) (hc : k.Coprime p) [NeZero k] :
    cyclicConjCount (GLMod n (p ^ s)) k = cyclicConjCount (GLMod n p) k := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero (p ^ s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hcop : k.Coprime (Nat.card (redGL (p := p) hs n).ker) := by
    rw [ker_card hp hs n]
    exact hc.pow_right _
  let e := reduceEquiv (redGL hs n) (red_GL_surj hp hs n) hcop (conj_same_red hp hs hc)
  exact Nat.card_congr (quotEquiv.symm.trans (e.trans quotEquiv))

end OMA.Work245325

namespace Production27

open OMA.S_mo_245325 OMA.Work245325

private def forgetGenerator {G : Type*} [Group G] (k : ℕ) :
    CyclicSub G k → CyclicSubgroupsOfOrder G k := fun H => by
  refine ⟨H.val, ?_⟩
  obtain ⟨x, hx, hxH⟩ := H.property
  exact ⟨hxH ▸ inferInstanceAs (IsCyclic (Subgroup.zpowers x)), by
    rw [← hxH, Nat.card_zpowers, hx]⟩

private theorem forgetGenerator_surjective {G : Type*} [Group G] (k : ℕ) :
    Function.Surjective (forgetGenerator (G := G) k) := by
  intro H
  obtain ⟨x, he⟩ := cyc_surj H
  have hh : Subgroup.zpowers x.val = H.val := congrArg Subtype.val he
  refine ⟨⟨H.val, x.val, x.property, hh⟩, ?_⟩
  apply Subtype.ext
  rfl

theorem classCount_eq_old {G : Type*} [Group G] [Finite G] (k : ℕ) :
    classCount G k = cyclicConjCount G k := by
  classical
  apply Nat.card_congr
  apply quotMapEquiv (MulAction.orbitRel G (CyclicSub G k)) (Cs G k) (forgetGenerator k)
  · intro H J
    change (∃ g : G, g • J = H) ↔ (∃ g : ConjAct G, g • J.val = H.val)
    constructor
    · rintro ⟨g, e⟩
      refine ⟨ConjAct.toConjAct g, ?_⟩
      exact congrArg Subtype.val e
    · rintro ⟨g, e⟩
      refine ⟨ConjAct.ofConjAct g, Subtype.ext ?_⟩
      exact e
  · intro J
    obtain ⟨H, rfl⟩ := forgetGenerator_surjective k J
    exact ⟨H, (Cs G k).refl _⟩


end Production27
namespace Production27

open OMA.S_mo_245325 OMA.Work245325

private theorem conjugation_flip {G : Type*} [Group G] (g x y : G) :
    g * y * g⁻¹ = x ↔ g⁻¹ * x * (g⁻¹)⁻¹ = y := by
  constructor
  · intro h
    calc
      _ = g⁻¹ * (g * y * g⁻¹) * (g⁻¹)⁻¹ := congrArg (fun z => g⁻¹ * z * (g⁻¹)⁻¹) h.symm
      _ = y := by group
  · intro h
    calc
      _ = g * (g⁻¹ * x * (g⁻¹)⁻¹) * g⁻¹ := congrArg (fun z => g * z * g⁻¹) h.symm
      _ = x := by group

private abbrev Fixed {G : Type*} [Group G] (k a : ℕ) (g : G) :=
  {x : G // orderOf x = k ∧ g * x * g⁻¹ = x ^ a}

private def fixedEquiv {G : Type*} [Group G] (k a : ℕ) :
    Pairs G k a ≃ Σ g : G, Fixed k a g where
  toFun z := ⟨z.val.1⁻¹, z.val.2, z.property.1, (conjugation_flip _ _ _).mp z.property.2⟩
  invFun z := ⟨(z.1⁻¹, z.2.val), z.2.property.1,
    (conjugation_flip _ _ _).mpr (by simpa only [inv_inv] using z.2.property.2)⟩
  left_inv z := Subtype.ext (Prod.ext (inv_inv _) rfl)
  right_inv z := by
    rcases z with ⟨g, x, hx⟩
    apply Sigma.ext (inv_inv g)
    apply (Subtype.heq_iff_coe_eq (fun z => by simp only [inv_inv])).mpr
    rfl

private theorem oldTerm_eq_sum {G : Type*} [Group G] [Fintype G] (k : ℕ) (a : Fin k) :
    Nat.card (Pairs G k a.val) = ∑ g : G, fixedGen k g a := by
  classical
  letI : (g : G) → Fintype (Fixed k a.val g) := fun _ => Fintype.ofFinite _
  rw [Nat.card_congr (fixedEquiv k a.val), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [fixedGen, Fixed, Nat.card_eq_fintype_card]

noncomputable def burnsideAnswer (G : Type*) [Group G] [Fintype G] (k : ℕ) : ℕ :=
  (∑ a : Fin k, if a.val.Coprime k then ∑ g : G, fixedGen k g a else 0) /
    (Fintype.card G * k.totient)

theorem classCount_eq_burnside (G : Type*) [Group G] [Fintype G] (k : ℕ) (hk : 0 < k) :
    classCount G k = burnsideAnswer G k := by
  classical
  rw [classCount_eq_old, formula hk, powerConjCountFormula, burnsideAnswer]
  rw [Finset.sum_filter, ← Fin.sum_univ_eq_sum_range (fun a : ℕ =>
      if a.Coprime k then Nat.card (Pairs G k a) else 0), Nat.card_eq_fintype_card]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  split_ifs with hh
  · exact oldTerm_eq_sum k a
  · rfl

theorem current_local_formula (p n k m : ℕ) [Fact p.Prime] (hk : 0 < k)
    (hc : k.Coprime p) (hm : 0 < m) :
    classCount (matrixGroup n (p^m)) k = localAnswer p n k := by
  have hp : Nat.Prime p := Fact.out
  letI : NeZero k := ⟨hk.ne'⟩
  rw [classCount_eq_old, reduce_count hp hm hc, ← classCount_eq_old, classCount_eq_burnside _ _ hk]
  simp only [burnsideAnswer, localAnswer]
  congr 1
  trans ∑ a : Fin k, ∑ g : matrixGroup n p, if a.val.Coprime k then fixedGen k g a else 0
  · apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> simp
  · exact Finset.sum_comm


end Production27
namespace Production27

open OMA.S_mo_245325

private abbrev OfOrder {G : Type*} [Group G] (d a : ℕ) (g : G) :=
  {x : G // orderOf x = d ∧ g * x * g⁻¹ = x ^ a}

private def ProductPieces {G H : Type*} [Group G] [Group H] (k a : ℕ) (g : G × H) :=
  Σ d : OrderPairs k, OfOrder d.1.1.val a g.1 × OfOrder d.1.2.val a g.2

private def forgetOrders {G H : Type*} [Group G] [Group H] (k a : ℕ) (g : G × H) :
    ProductPieces k a g → Fixed k a g := fun ⟨d, x, y⟩ => by
  refine ⟨(x.val, y.val), ?_, ?_⟩
  · rw [Prod.orderOf, x.property.1, y.property.1]
    exact d.property
  · exact Prod.ext x.property.2 y.property.2

private noncomputable def productEquiv {G H : Type*} [Group G] [Group H]
    (k a : ℕ) (hk : 0 < k) (g : G × H) :
    ProductPieces k a g ≃ Fixed k a g :=
  Equiv.ofBijective (forgetOrders k a g) ⟨by
    rintro ⟨d, x, y⟩ ⟨e, x', y'⟩ he
    have hx : x.val = x'.val := congrArg (fun z : Fixed k a g => z.val.1) he
    have hy : y.val = y'.val := congrArg (fun z : Fixed k a g => z.val.2) he
    have hde : d = e := Subtype.ext (Prod.ext
      (Fin.ext (x.property.1.symm.trans ((congrArg orderOf hx).trans x'.property.1)))
      (Fin.ext (y.property.1.symm.trans ((congrArg orderOf hy).trans y'.property.1))))
    subst e
    exact congrArg (Sigma.mk d) (Prod.ext (Subtype.ext hx) (Subtype.ext hy)), by
    intro z
    have hg : (orderOf z.val.1).lcm (orderOf z.val.2) = k := (Prod.orderOf _).symm.trans z.property.1
    have h1 : orderOf z.val.1 ≤ k := Nat.le_of_dvd hk
      ((congrArg (fun t => orderOf z.val.1 ∣ t) z.property.1).mp orderOf_fst_dvd_orderOf)
    have h2 : orderOf z.val.2 ≤ k := Nat.le_of_dvd hk
      ((congrArg (fun t => orderOf z.val.2 ∣ t) z.property.1).mp orderOf_snd_dvd_orderOf)
    let d : OrderPairs k := ⟨(⟨_, Nat.lt_succ_of_le h1⟩, ⟨_, Nat.lt_succ_of_le h2⟩), hg⟩
    exact ⟨⟨d, ⟨z.val.1, rfl, congrArg Prod.fst z.property.2⟩,
      ⟨z.val.2, rfl, congrArg Prod.snd z.property.2⟩⟩, Subtype.ext rfl⟩⟩

private theorem fixedGen_prod {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (k : ℕ) (hk : 0 < k) (g : G × H) (a : Fin k) :
    fixedGen k g a = ∑ d : OrderPairs k,
      Nat.card (OfOrder d.1.1.val a.val g.1) * Nat.card (OfOrder d.1.2.val a.val g.2) := by
  classical
  letI (d : OrderPairs k) : Fintype (OfOrder d.1.1.val a.val g.1) := Fintype.ofFinite _
  letI (d : OrderPairs k) : Fintype (OfOrder d.1.2.val a.val g.2) := Fintype.ofFinite _
  change Nat.card (Fixed k a.val g) = _
  rw [← Nat.card_congr (productEquiv k a.val hk g)]
  change Nat.card (Σ d : OrderPairs k,
    OfOrder d.1.1.val a.val g.1 × OfOrder d.1.2.val a.val g.2) = _
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_prod]

private theorem sum_fixedGen_prod (G H : Type*) [Group G] [Group H] [Fintype G] [Fintype H]
    (k : ℕ) (hk : 0 < k) (a : Fin k) :
    ∑ g : G × H, fixedGen k g a = ∑ d : OrderPairs k,
      twistedOrder G d.1.1.val a.val * twistedOrder H d.1.2.val a.val := by
  classical
  simp_rw [fixedGen_prod k hk]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  simp only [twistedOrder, Fintype.sum_prod_type, Fintype.sum_mul_sum, OfOrder]

theorem current_product_formula (G H : Type*) [Group G] [Group H] [Fintype G] [Fintype H]
    (k : ℕ) (hk : 0 < k) :
    classCount (G × H) k = productAnswer G H k := by
  classical
  rw [classCount_eq_burnside _ _ hk, burnsideAnswer, productAnswer, Fintype.card_prod]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  split_ifs
  · exact sum_fixedGen_prod G H k hk a
  · rfl


end Production27
open Production27

theorem OMA.solution : type_of% @OMA.S_mo_245325.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q n m hP hQ _ _ _
    exact current_product_formula _ _ _ (Nat.mul_pos hP.out.pos hQ.out.pos)
  · intro p n k hP _ hk hc
    let : NeZero k := ⟨hk.ne'⟩
    exact current_local_formula p n k _ hk hc (orderOf_pos _)
  · intro p n k m hP hk hc hm
    exact current_local_formula p n k m hk hc hm


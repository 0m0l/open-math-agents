import OMAStatements.S_mo_420572
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.Tactic

namespace OMA.ConductorProof

open OMA.S_mo_420572
open scoped Pointwise

variable {K : Type*} [Field K] {A B : Subring K} (h : A ≤ B) (I : Ideal B)

private abbrev AI := I.comap (Subring.inclusion h)

private def aq : A ⧸ AI h I →+* B ⧸ I :=
  Ideal.Quotient.lift (AI h I) ((Ideal.Quotient.mk I).comp (Subring.inclusion h))
    (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)

private lemma aq_mk (a : A) :
    aq h I (Ideal.Quotient.mk (AI h I) a) = Ideal.Quotient.mk I (Subring.inclusion h a) := rfl

private lemma aq_inj : Function.Injective (aq h I) := by
  intro x y he
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [aq_mk, aq_mk, Ideal.Quotient.eq] at he
  apply Ideal.Quotient.eq.mpr
  change (Subring.inclusion h) (a - b) ∈ I
  simpa only [map_sub] using he

private def P (u : B ⧸ I) : Submodule A K where
  carrier := {x | ∃ b : B, (b : K) = x ∧ ∃ a : A ⧸ AI h I,
    Ideal.Quotient.mk I b = aq h I a * u}
  zero_mem' := ⟨0, rfl, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨b, rfl, a, ha⟩ ⟨d, rfl, c, hc⟩
    exact ⟨b + d, rfl, a + c, by rw [map_add, map_add, add_mul, ha, hc]⟩
  smul_mem' := by
    rintro a _ ⟨b, rfl, c, hc⟩
    refine ⟨Subring.inclusion h a * b, rfl, Ideal.Quotient.mk (AI h I) a * c, ?_⟩
    rw [map_mul, map_mul, aq_mk, hc, mul_assoc]

private lemma mem_P {u : B ⧸ I} {b : B} :
    (b : K) ∈ P h I u ↔ ∃ a : A ⧸ AI h I, Ideal.Quotient.mk I b = aq h I a * u := by
  constructor
  · rintro ⟨d, hd, a, ha⟩
    obtain rfl : d = b := Subtype.ext hd
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨b, rfl, a, ha⟩

private lemma mem_P_ideal {u : B ⧸ I} {b : B} (hb : b ∈ I) : (b : K) ∈ P h I u :=
  (mem_P h I).2 ⟨0, by simp [Ideal.Quotient.eq_zero_iff_mem.mpr hb]⟩

private lemma mem_P_rep {u : B ⧸ I} {b : B} (hb : Ideal.Quotient.mk I b = u) :
    (b : K) ∈ P h I u :=
  (mem_P h I).2 ⟨1, by simpa using hb⟩

private lemma P_one (hI : ∀ b ∈ I, (b : K) ∈ A) : P h I 1 = 1 := by
  ext x
  rw [Submodule.mem_one]
  constructor
  · rintro ⟨b, rfl, a, ha⟩
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [mul_one, aq_mk, Ideal.Quotient.eq] at ha
    refine ⟨⟨b, ?_⟩, rfl⟩
    have hh := A.add_mem (hI _ ha) c.property
    change (b : K) - (c : K) + (c : K) ∈ A at hh
    simpa using hh
  · rintro ⟨a, rfl⟩
    exact ⟨Subring.inclusion h a, rfl, Ideal.Quotient.mk (AI h I) a, by rw [mul_one, aq_mk]⟩

private lemma P_mul (u : (B ⧸ I)ˣ) (s : B ⧸ I) :
    P h I (u : B ⧸ I) * P h I s = P h I ((u : B ⧸ I) * s) := by
  apply le_antisymm
  · rw [Submodule.mul_le]
    rintro _ ⟨b, rfl, a, ha⟩ _ ⟨d, rfl, c, hc⟩
    refine ⟨b * d, rfl, a * c, ?_⟩
    rw [map_mul, map_mul, ha, hc]
    ac_rfl
  · obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (u : B ⧸ I)
    obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective ((u⁻¹ : (B ⧸ I)ˣ) : B ⧸ I)
    rintro _ ⟨z, rfl, a, ha⟩
    have hvz : ((v * z : B) : K) ∈ P h I s := by
      apply (mem_P h I).2
      refine ⟨a, ?_⟩
      rw [map_mul, hv, ha]
      calc
        _ = aq h I a * (((u⁻¹ : (B ⧸ I)ˣ) : B ⧸ I) * ↑u) * s := by ring
        _ = _ := by rw [Units.inv_mul, mul_one]
    have he : 1 - b * v ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, map_one, map_mul, hb, hv, Units.mul_inv, sub_self]
    have hideal : ∀ i : B, i ∈ I → (i : K) ∈ P h I (u : B ⧸ I) * P h I s := by
      intro i hi
      have hm := Submodule.mul_mem_mul (mem_P_rep h I hb)
        (mem_P_ideal h I (u := s) (I.mul_mem_left v hi))
      have hn := Submodule.mul_mem_mul (mem_P_ideal h I (u := (u : B ⧸ I)) he)
        (mem_P_ideal h I (u := s) hi)
      have hh := Submodule.add_mem _ hm hn
      convert hh using 1
      change (i : K) = (b : K) * ((v : K) * i) + (1 - (b : K) * v) * i
      ring
    have hm := Submodule.mul_mem_mul (mem_P_rep h I hb) hvz
    have hn := hideal ((1 - b * v) * z) (I.mul_mem_right z he)
    have hh := Submodule.add_mem _ hm hn
    convert hh using 1
    change (z : K) = (b : K) * ((v : K) * z) + (1 - (b : K) * v) * z
    ring


private def glue (hI : ∀ b ∈ I, (b : K) ∈ A) : (B ⧸ I)ˣ →* (Submodule A K)ˣ where
  toFun u :=
    { val := P h I (u : B ⧸ I)
      inv := P h I ((u⁻¹ : (B ⧸ I)ˣ) : B ⧸ I)
      val_inv := by rw [P_mul, Units.mul_inv, P_one h I hI]
      inv_val := by rw [mul_comm, P_mul, Units.mul_inv, P_one h I hI] }
  map_one' := Units.ext (P_one h I hI)
  map_mul' u v := Units.ext (P_mul h I u (v : B ⧸ I)).symm

private lemma glue_ext (hI : ∀ b ∈ I, (b : K) ∈ A) (u : (B ⧸ I)ˣ) :
    extUnit h (glue h I hI u) = 1 := by
  apply Units.ext
  change Submodule.span B (P h I (u : B ⧸ I) : Set K) = 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨b, rfl, _⟩
    exact Submodule.mem_one.mpr ⟨b, rfl⟩
  · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (u : B ⧸ I)
    obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective ((u⁻¹ : (B ⧸ I)ˣ) : B ⧸ I)
    have he : 1 - v * b ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, map_one, map_mul, hv, hb, Units.inv_mul, sub_self]
    have hm := Submodule.smul_mem (Submodule.span B (P h I (u : B ⧸ I) : Set K)) v
      (Submodule.subset_span (mem_P_rep h I hb))
    have hn : ((1 - v * b : B) : K) ∈ Submodule.span B (P h I (u : B ⧸ I) : Set K) :=
      Submodule.subset_span (mem_P_ideal h I he)
    have hsum : (1 : K) = v • (b : K) + ((1 - v * b : B) : K) := by
      change (1 : K) = (v : K) * b + (1 - (v : K) * b)
      ring
    rw [hsum]
    exact Submodule.add_mem _ hm hn

private def gluePic (hI : ∀ b ∈ I, (b : K) ∈ A) :
    (B ⧸ I)ˣ →* (picPullback h).ker where
  toFun u := ⟨QuotientGroup.mk (glue h I hI u), by
    change QuotientGroup.mk (extUnit h (glue h I hI u)) = 1
    rw [glue_ext]
    rfl⟩
  map_one' := by
    apply Subtype.ext
    exact ((QuotientGroup.mk' (prinFrac A)).comp (glue h I hI)).map_one
  map_mul' u v := by
    apply Subtype.ext
    exact ((QuotientGroup.mk' (prinFrac A)).comp (glue h I hI)).map_mul u v

private def principal (C : Subring K) (x : Kˣ) : (Submodule C K)ˣ where
  val := Submodule.span C {(x : K)}
  inv := Submodule.span C {((x⁻¹ : Kˣ) : K)}
  val_inv := by
    rw [Submodule.span_mul_span, Submodule.one_eq_span]
    congr 1
    ext z
    simp
  inv_val := by
    rw [Submodule.span_mul_span, Submodule.one_eq_span]
    congr 1
    ext z
    simp

private lemma principal_ext (x : Kˣ) : extUnit h (principal A x) = principal B x := by
  apply Units.ext
  change Submodule.span B (Submodule.span A {(x : K)} : Set K) = Submodule.span B {(x : K)}
  apply le_antisymm
  · rw [Submodule.span_le]
    intro z hz
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact Submodule.mem_span_singleton.mpr ⟨Subring.inclusion h a, rfl⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span (Submodule.mem_span_singleton_self _)

private lemma integral {J : (Submodule A K)ˣ} (he : extUnit h J = 1)
    {z : K} (hz : z ∈ (J : Submodule A K)) : z ∈ B := by
  have hh : z ∈ ((extUnit h J).val : Submodule B K) := Submodule.subset_span hz
  rw [he] at hh
  obtain ⟨b, rfl⟩ := Submodule.mem_one.mp hh
  exact b.property

private lemma absorb (hI : ∀ b ∈ I, (b : K) ∈ A) {J : (Submodule A K)ˣ}
    (he : extUnit h J = 1) (b : B) (hb : b ∈ I) : (b : K) ∈ (J : Submodule A K) := by
  have hi : extUnit h J⁻¹ = 1 := by rw [map_inv, he, inv_one]
  have ho : (1 : K) ∈ J.inv * J.val := by
    rw [J.inv_val]
    exact Submodule.mem_one.mpr ⟨1, rfl⟩
  have hh : (b : K) * 1 ∈ J.val := by
    refine Submodule.mul_induction_on ho (fun x hx y hy => ?_) (fun x y hx hy => ?_)
    · let c : B := ⟨x, integral h hi hx⟩
      have ha := hI (b * c) (I.mul_mem_right c hb)
      have hm := J.val.smul_mem (⟨(b : K) * x, ha⟩ : A) hy
      change ((b : K) * x) * y ∈ J.val at hm
      simpa only [mul_assoc] using hm
    · simpa only [mul_add] using J.val.add_mem hx hy
  simpa only [mul_one] using hh

private lemma local_pair [IsLocalRing (A ⧸ AI h I)] (J : (Submodule A K)ˣ) :
    ∃ x ∈ J.val, ∃ y ∈ J.inv, ∃ a : A, (a : K) = x * y ∧
      IsUnit (Ideal.Quotient.mk (AI h I) a) := by
  by_contra! hn
  have ho : (1 : K) ∈ J.val * J.inv := by
    rw [J.val_inv]
    exact Submodule.mem_one.mpr ⟨1, rfl⟩
  have hh : ∃ a : A, (a : K) = 1 ∧ ¬ IsUnit (Ideal.Quotient.mk (AI h I) a) := by
    refine Submodule.mul_induction_on ho (fun x hx y hy => ?_) (fun x y hx hy => ?_)
    · have hxy := Submodule.mul_mem_mul hx hy
      rw [J.val_inv] at hxy
      obtain ⟨a, ha⟩ := Submodule.mem_one.mp hxy
      exact ⟨a, ha, hn x hx y hy a ha⟩
    · obtain ⟨a, rfl, ha⟩ := hx
      obtain ⟨b, rfl, hb⟩ := hy
      refine ⟨a + b, rfl, ?_⟩
      rw [map_add]
      exact IsLocalRing.nonunits_add ha hb
  obtain ⟨a, ha, hna⟩ := hh
  obtain rfl : a = 1 := Subtype.ext ha
  exact hna (by rw [map_one]; exact isUnit_one)


private lemma glue_normalized (hI : ∀ b ∈ I, (b : K) ∈ A)
    [IsLocalRing (A ⧸ AI h I)] {J : (Submodule A K)ˣ} (he : extUnit h J = 1) :
    ∃ u, glue h I hI u = J := by
  obtain ⟨x, hx, y, hy, a, ha, w, hw⟩ := local_pair h I J
  have hi : extUnit h J⁻¹ = 1 := by rw [map_inv, he, inv_one]
  let b : B := ⟨x, integral h he hx⟩
  let c : B := ⟨y, integral h hi hy⟩
  let q := Ideal.Quotient.mk I
  let m := Units.map (aq h I).toMonoidHom w
  have hbc : q b * q c = (m : B ⧸ I) := by
    change q b * q c = aq h I (w : A ⧸ AI h I)
    rw [hw, aq_mk, ← map_mul]
    exact congrArg q (Subtype.ext ha.symm)
  let u : (B ⧸ I)ˣ :=
    { val := q b
      inv := q c * ↑m⁻¹
      val_inv := by rw [← mul_assoc, hbc, Units.mul_inv]
      inv_val := by rw [mul_comm, ← mul_assoc, hbc, Units.mul_inv] }
  refine ⟨u, Units.ext ?_⟩
  change P h I (u : B ⧸ I) = J.val
  apply le_antisymm
  · rintro _ ⟨z, rfl, d, hd⟩
    obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective d
    change q z = aq h I (Ideal.Quotient.mk (AI h I) e) * q b at hd
    rw [aq_mk, ← map_mul] at hd
    have hdiff := Ideal.Quotient.eq.mp hd
    have hh := J.val.add_mem (J.val.smul_mem e hx) (absorb h I hI he _ hdiff)
    convert hh using 1
    change (z : K) = (e : K) * x + ((z : K) - (e : K) * x)
    ring
  · intro z hz
    let d : B := ⟨z, integral h he hz⟩
    have hdc := Submodule.mul_mem_mul hz hy
    rw [J.val_inv] at hdc
    obtain ⟨e, heq⟩ := Submodule.mem_one.mp hdc
    have hprod : q d * q c = aq h I (Ideal.Quotient.mk (AI h I) e) := by
      rw [aq_mk, ← map_mul]
      exact congrArg q (Subtype.ext heq.symm)
    change (d : K) ∈ P h I (u : B ⧸ I)
    apply (mem_P h I).2
    refine ⟨Ideal.Quotient.mk (AI h I) e * ↑w⁻¹, ?_⟩
    change q d = aq h I (Ideal.Quotient.mk (AI h I) e * ↑w⁻¹) * q b
    rw [map_mul, ← hprod]
    change q d = (q d * q c) * (↑m⁻¹ : B ⧸ I) * q b
    calc
      _ = q d * ((q b * q c) * (↑m⁻¹ : B ⧸ I)) := by rw [hbc, Units.mul_inv, mul_one]
      _ = _ := by ring

private lemma glue_surj (hI : ∀ b ∈ I, (b : K) ∈ A) [IsLocalRing (A ⧸ AI h I)] :
    Function.Surjective (gluePic h I hI) := by
  rintro ⟨g, hg⟩
  obtain ⟨J, rfl⟩ := QuotientGroup.mk_surjective g
  change QuotientGroup.mk (extUnit h J) = 1 at hg
  obtain ⟨x, hx⟩ := (QuotientGroup.eq_one_iff _).mp hg
  have he : extUnit h J = principal B x := Units.ext hx
  have hn : extUnit h (J * (principal A x)⁻¹) = 1 := by
    rw [map_mul, map_inv, principal_ext, he, mul_inv_cancel]
  obtain ⟨u, hu⟩ := glue_normalized h I hI hn
  refine ⟨u, Subtype.ext ?_⟩
  change QuotientGroup.mk' (prinFrac A) (glue h I hI u) = QuotientGroup.mk' (prinFrac A) J
  have hp : QuotientGroup.mk' (prinFrac A) (principal A x) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨x, rfl⟩
  simp only [hu, map_mul, map_inv, hp, inv_one]
  exact mul_one (QuotientGroup.mk' (prinFrac A) J : Pic A)

private lemma P_unit (hI : ∀ b ∈ I, (b : K) ∈ A) (v : Bˣ) :
    P h I (Ideal.Quotient.mk I (v : B)) = Submodule.span A {((v : B) : K)} := by
  apply le_antisymm
  · rintro _ ⟨b, rfl, a, ha⟩
    have hm : ((b * ↑v⁻¹ : B) : K) ∈ P h I 1 := by
      apply (mem_P h I).2
      refine ⟨a, ?_⟩
      rw [map_mul, ha, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
    rw [P_one h I hI] at hm
    obtain ⟨c, hc⟩ := Submodule.mem_one.mp hm
    apply Submodule.mem_span_singleton.mpr
    refine ⟨c, ?_⟩
    change (c : K) * ((v : B) : K) = (b : K)
    change (c : K) = (b : K) * ((↑v⁻¹ : B) : K) at hc
    rw [hc, mul_assoc, ← Subring.coe_mul, Units.inv_mul, Subring.coe_one, mul_one]
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact mem_P_rep h I rfl

private lemma P_aunit (hI : ∀ b ∈ I, (b : K) ∈ A) (v : (A ⧸ AI h I)ˣ) :
    P h I (aq h I ↑v) = 1 := by
  rw [← P_one h I hI]
  apply le_antisymm
  · rintro _ ⟨b, rfl, a, ha⟩
    exact (mem_P h I).2 ⟨a * ↑v, by rw [map_mul, mul_one, ha]⟩
  · rintro _ ⟨b, rfl, a, ha⟩
    apply (mem_P h I).2
    refine ⟨a * ↑v⁻¹, ?_⟩
    rw [map_mul, mul_assoc, ← map_mul, Units.inv_mul, map_one, ← ha]

private lemma glue_ker (hI : ∀ b ∈ I, (b : K) ∈ A) :
    (gluePic h I hI).ker = conductorSubgroup h I := by
  apply le_antisymm
  · intro u hu
    have hu0 : QuotientGroup.mk (glue h I hI u) = (1 : Pic A) :=
      congrArg Subtype.val (show gluePic h I hI u = 1 from hu)
    obtain ⟨x, hx⟩ := (QuotientGroup.eq_one_iff _).mp hu0
    change P h I (u : B ⧸ I) = Submodule.span A {(x : K)} at hx
    have hpr : glue h I hI u = principal A x := Units.ext hx
    have he : extUnit h (principal A x) = 1 := hpr ▸ glue_ext h I hI u
    have hi : extUnit h (principal A x)⁻¹ = 1 := by rw [map_inv, he, inv_one]
    let v : Bˣ :=
      { val := ⟨x, integral h he (Submodule.mem_span_singleton_self (x : K))⟩
        inv := ⟨(x⁻¹ : Kˣ), integral h hi (Submodule.mem_span_singleton_self ((x⁻¹ : Kˣ) : K))⟩
        val_inv := Subtype.ext (Units.mul_inv x)
        inv_val := Subtype.ext (Units.inv_mul x) }
    let q := Ideal.Quotient.mk I
    obtain ⟨a, ha⟩ := (mem_P h I (b := (v : B))).mp
      (hx.symm ▸ Submodule.mem_span_singleton_self (x : K))
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (u : B ⧸ I)
    have hmem := mem_P_rep h I hb
    rw [hx] at hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hcb : Subring.inclusion h c * (v : B) = b := Subtype.ext hc
    have hd : (u : B ⧸ I) = aq h I (Ideal.Quotient.mk (AI h I) c) * q (v : B) := by
      rw [aq_mk, ← map_mul, hcb, hb]
    have hca : Ideal.Quotient.mk (AI h I) c * a = 1 := by
      apply aq_inj h I
      rw [map_mul, map_one]
      have ht : (u : B ⧸ I) = (aq h I (Ideal.Quotient.mk (AI h I) c) * aq h I a) * ↑u := by
        calc
          _ = aq h I (Ideal.Quotient.mk (AI h I) c) * q (v : B) := hd
          _ = _ := by rw [ha, mul_assoc]
      have hh := congrArg (fun z : B ⧸ I => z * (↑u⁻¹ : B ⧸ I)) ht
      simpa only [mul_assoc, Units.mul_inv, mul_one] using hh.symm
    let w : (A ⧸ AI h I)ˣ :=
      { val := Ideal.Quotient.mk (AI h I) c
        inv := a
        val_inv := hca
        inv_val := by rw [mul_comm, hca] }
    have hu' : u = Units.map q.toMonoidHom v * Units.map (aq h I).toMonoidHom w := by
      apply Units.ext
      exact hd.trans (mul_comm _ _)
    rw [hu']
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨v, rfl⟩)
      (Subgroup.mem_sup_right ⟨w, rfl⟩)
  · apply sup_le
    · rintro _ ⟨v, rfl⟩
      apply Subtype.ext
      change QuotientGroup.mk (glue h I hI _) = (1 : Pic A)
      exact (QuotientGroup.eq_one_iff _).mpr
        ⟨Units.map B.subtype.toMonoidHom v, P_unit h I hI v⟩
    · rintro _ ⟨v, rfl⟩
      apply Subtype.ext
      change QuotientGroup.mk (glue h I hI _) = (1 : Pic A)
      refine (QuotientGroup.eq_one_iff _).mpr ⟨1, ?_⟩
      change P h I (aq h I ↑v) = Submodule.span A {(1 : K)}
      rw [P_aunit h I hI v, Submodule.one_eq_span]


section Model

variable {K : Type*} [Field K] {A B : Subring K} (h : A ≤ B)
variable {k R G : Type*} [Field k] [CommRing R] [CommGroup G]

private noncomputable def model
    (q : B →+* R) (j : k →+* R) (r : R →+* k) (s : k →+* B)
    (hq : Function.Surjective q) (hqs : ∀ a, q (s a) = j a)
    (hrj : ∀ a, r (j a) = a)
    (hA : ∀ b : B, (b : K) ∈ A ↔ q b = j (r (q b)))
    (hB : ∀ b : Bˣ, q (b : B) = j (r (q (b : B))))
    (d : Rˣ →* G) (hd : Function.Surjective d)
    (hker : ∀ v : Rˣ, d v = 1 ↔ (v : R) = j (r (v : R))) :
    G ≃* (picPullback h).ker := by
  let I := RingHom.ker q
  have hI : ∀ b ∈ I, (b : K) ∈ A := by
    intro b hb
    change q b = 0 at hb
    exact (hA b).2 (by rw [hb, map_zero, map_zero])
  let rA := (r.comp q).comp (Subring.inclusion h)
  have hrA : Function.Surjective rA := by
    intro a
    have hs : (s a : K) ∈ A := (hA _).2 (by rw [hqs, hrj])
    refine ⟨⟨s a, hs⟩, ?_⟩
    change r (q (s a)) = a
    rw [hqs, hrj]
  have hrker : RingHom.ker rA = AI h I := by
    ext a
    let b := Subring.inclusion h a
    change r (q b) = 0 ↔ q b = 0
    constructor
    · intro hb
      rw [(hA b).1 a.property, hb, map_zero]
    · intro hb
      rw [hb, map_zero]
  let eA : (A ⧸ AI h I) ≃+* k :=
    (Ideal.quotEquivOfEq hrker.symm).trans (RingHom.quotientKerEquivOfSurjective hrA)
  letI : IsLocalRing (A ⧸ AI h I) := eA.symm.isLocalRing
  let e := RingHom.quotientKerEquivOfSurjective hq
  have he (b : B) : e (Ideal.Quotient.mk I b) = q b :=
    RingHom.quotientKerEquivOfSurjective_apply_mk hq b
  let t := Units.mapEquiv e.toMulEquiv
  let g := d.comp t.toMonoidHom
  have hg : Function.Surjective g := hd.comp t.surjective
  have hk : g.ker = conductorSubgroup h I := by
    apply le_antisymm
    · intro u hu
      have hu' := (hker (t u)).1 hu
      let c := Units.map r.toMonoidHom (t u)
      let v := Units.map s.toMonoidHom c
      have hv : u = Units.map (Ideal.Quotient.mk I).toMonoidHom v := by
        apply t.injective
        apply Units.ext
        change (t u : R) = e (Ideal.Quotient.mk I (s (r (t u : R))))
        rw [he, hqs]
        exact hu'
      rw [hv]
      exact Subgroup.mem_sup_left ⟨v, rfl⟩
    · apply sup_le
      · rintro _ ⟨v, rfl⟩
        apply (hker _).2
        change e (Ideal.Quotient.mk I (v : B)) = j (r (e (Ideal.Quotient.mk I (v : B))))
        rw [he]
        exact hB v
      · rintro _ ⟨v, rfl⟩
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (v : A ⧸ AI h I)
        apply (hker _).2
        change e (aq h I (v : A ⧸ AI h I)) = j (r (e (aq h I (v : A ⧸ AI h I))))
        rw [← ha, aq_mk, he]
        exact (hA _).1 a.property
  exact ((QuotientGroup.quotientKerEquivOfSurjective g hg).symm.trans
    (QuotientGroup.quotientMulEquivOfEq (hk.trans (glue_ker h I hI).symm))).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ (glue_surj h I hI))

end Model

section Curves

open Polynomial

variable (k : Type*) [Field k]

private noncomputable def polyE : Polynomial k ≃+* polySubring k :=
  RingEquiv.ofBijective
    (algebraMap (Polynomial k) (FractionRing (Polynomial k))).rangeRestrict
    ⟨fun _ _ h => IsFractionRing.injective (Polynomial k) (FractionRing (Polynomial k))
      (congrArg Subtype.val h), fun ⟨_, f, hf⟩ => ⟨f, Subtype.ext hf⟩⟩

private noncomputable def constants : k →+* polySubring k :=
  (polyE k).toRingHom.comp C

private lemma unit_constant (v : (polySubring k)ˣ) : ∃ c : k, constants k c = (v : polySubring k) := by
  let e := (polyE k).symm
  have he : IsUnit (e (v : polySubring k)) := (Units.map e.toMonoidHom v).isUnit
  obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp he
  exact ⟨c, (polyE k).symm.injective (by simpa [constants, e] using hc)⟩

private lemma node_le : nodalSubring k ≤ polySubring k :=
  fun _ ⟨f, _, hf⟩ => ⟨f, hf⟩

private lemma cusp_le : cuspidalSubring k ≤ polySubring k :=
  fun _ ⟨f, _, hf⟩ => ⟨f, hf⟩

private lemma node_mem (f : Polynomial k) :
    ((polyE k f : polySubring k) : FractionRing (Polynomial k)) ∈ nodalSubring k ↔
      f.eval 0 = f.eval 1 := by
  change (∃ g : Polynomial k, g.eval 0 = g.eval 1 ∧
    algebraMap _ (FractionRing (Polynomial k)) g =
    algebraMap _ (FractionRing (Polynomial k)) f) ↔ _
  constructor
  · rintro ⟨g, hg, he⟩
    rwa [IsFractionRing.injective (Polynomial k) (FractionRing (Polynomial k)) he] at hg
  · exact fun hf => ⟨f, hf, rfl⟩

private lemma cusp_mem (f : Polynomial k) :
    ((polyE k f : polySubring k) : FractionRing (Polynomial k)) ∈ cuspidalSubring k ↔
      f.derivative.eval 0 = 0 := by
  change (∃ g : Polynomial k, g.derivative.eval 0 = 0 ∧
    algebraMap _ (FractionRing (Polynomial k)) g =
    algebraMap _ (FractionRing (Polynomial k)) f) ↔ _
  constructor
  · rintro ⟨g, hg, he⟩
    rwa [IsFractionRing.injective (Polynomial k) (FractionRing (Polynomial k)) he] at hg
  · exact fun hf => ⟨f, hf, rfl⟩

private def nodeUnits : (k × k)ˣ →* kˣ :=
  let e : (k × k)ˣ ≃* kˣ × kˣ := MulEquiv.prodUnits
  { toFun := fun u => (e u).1 * (e u).2⁻¹
    map_one' := by rw [map_one]; simp
    map_mul' := fun u v => by
      simp only [map_mul, Prod.fst_mul, Prod.snd_mul, mul_inv_rev]
      ac_rfl }

private noncomputable def node : kˣ ≃* (picPullback (node_le k)).ker := by
  let evals : Polynomial k →+* k × k := (evalRingHom 0).prod (evalRingHom 1)
  let q := evals.comp (polyE k).symm.toRingHom
  let j : k →+* k × k := (RingHom.id k).prod (RingHom.id k)
  let r : k × k →+* k := RingHom.fst k k
  have he (f : Polynomial k) : q (polyE k f) = (f.eval 0, f.eval 1) := by
    change evals ((polyE k).symm (polyE k f)) = _
    rw [RingEquiv.symm_apply_apply]
    rfl
  have hqs (a : k) : q (constants k a) = j a := by
    change q (polyE k (C a)) = (a, a)
    rw [he]
    simp
  refine model (node_le k) q j r (constants k) ?_ hqs (fun _ => rfl)
    ?_ ?_ (nodeUnits k) ?_ ?_
  · rintro ⟨a, b⟩
    refine ⟨polyE k (C a * (1 - X) + C b * X), ?_⟩
    rw [he]
    simp
  · intro b
    obtain ⟨f, rfl⟩ := (polyE k).surjective b
    rw [node_mem, he]
    change f.eval 0 = f.eval 1 ↔ (f.eval 0, f.eval 1) = (f.eval 0, f.eval 0)
    simp [eq_comm]
  · intro v
    obtain ⟨c, hc⟩ := unit_constant k v
    rw [← hc, hqs]
    rfl
  · intro a
    refine ⟨MulEquiv.prodUnits.symm (a, 1), ?_⟩
    change (MulEquiv.prodUnits (MulEquiv.prodUnits.symm (a, (1 : kˣ)))).1 *
      (MulEquiv.prodUnits (MulEquiv.prodUnits.symm (a, (1 : kˣ)))).2⁻¹ = a
    simp
  · intro v
    let e : (k × k)ˣ ≃* kˣ × kˣ := MulEquiv.prodUnits
    change (e v).1 * (e v).2⁻¹ = 1 ↔
      ((v : k × k).1, (v : k × k).2) = ((v : k × k).1, (v : k × k).1)
    rw [mul_inv_eq_one]
    exact ⟨fun h => Prod.ext rfl (congrArg Units.val h.symm),
      fun h => Units.ext (congrArg Prod.snd h).symm⟩

private def dual (a b : k) : DualNumber k := ⟨a, b⟩

private noncomputable def jet : Polynomial k →+* DualNumber k where
  toFun f := dual k (f.eval 0) (f.derivative.eval 0)
  map_zero' := TrivSqZeroExt.ext (by simp [dual]) (by simp [dual])
  map_one' := TrivSqZeroExt.ext (by simp [dual]) (by simp [dual])
  map_add' f g := by
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_add]
      simp [dual]
    · rw [TrivSqZeroExt.snd_add]
      simp [dual]
  map_mul' f g := by
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_mul]
      simp [dual]
    · rw [DualNumber.snd_mul]
      simp [dual, Polynomial.derivative_mul, mul_comm, add_comm]

private def dualFst : DualNumber k →+* k :=
  (TrivSqZeroExt.fstHom k k k).toRingHom

private lemma dual_fst_ne_zero (u : (DualNumber k)ˣ) : (u : DualNumber k).fst ≠ 0 :=
  (Units.map (dualFst k).toMonoidHom u).ne_zero

private def cuspUnits : (DualNumber k)ˣ →* Multiplicative k where
  toFun u := Multiplicative.ofAdd ((u : DualNumber k).snd / (u : DualNumber k).fst)
  map_one' := by
    change Multiplicative.ofAdd ((1 : DualNumber k).snd / (1 : DualNumber k).fst) = _
    simp
  map_mul' u v := by
    change Multiplicative.ofAdd (((u : DualNumber k) * (v : DualNumber k)).snd /
      ((u : DualNumber k) * (v : DualNumber k)).fst) =
        Multiplicative.ofAdd (((u : DualNumber k).snd / (u : DualNumber k).fst) +
          ((v : DualNumber k).snd / (v : DualNumber k).fst))
    congr 1
    rw [DualNumber.snd_mul, TrivSqZeroExt.fst_mul]
    field_simp [dual_fst_ne_zero k u, dual_fst_ne_zero k v]
    ring

private noncomputable def cusp : Multiplicative k ≃* (picPullback (cusp_le k)).ker := by
  let q := (jet k).comp (polyE k).symm.toRingHom
  let j := TrivSqZeroExt.inlHom k k
  let r := dualFst k
  have he (f : Polynomial k) : q (polyE k f) = (⟨f.eval 0, f.derivative.eval 0⟩ : DualNumber k) := by
    change jet k ((polyE k).symm (polyE k f)) = _
    rw [RingEquiv.symm_apply_apply]
    rfl
  have hqs (a : k) : q (constants k a) = j a := by
    change q (polyE k (C a)) = dual k a 0
    rw [he]
    change dual k ((C a).eval 0) ((C a).derivative.eval 0) = dual k a 0
    rw [eval_C, derivative_C, eval_zero]
  refine model (cusp_le k) q j r (constants k) ?_ hqs (fun _ => rfl)
    ?_ ?_ (cuspUnits k) ?_ ?_
  · intro z
    refine ⟨polyE k (C z.fst + C z.snd * X), ?_⟩
    rw [he]
    apply TrivSqZeroExt.ext <;> simp [Polynomial.derivative_mul]
  · intro b
    obtain ⟨f, rfl⟩ := (polyE k).surjective b
    rw [cusp_mem, he]
    change f.derivative.eval 0 = 0 ↔
      (⟨f.eval 0, f.derivative.eval 0⟩ : DualNumber k) = ⟨f.eval 0, 0⟩
    exact ⟨fun h => TrivSqZeroExt.ext rfl h, congrArg TrivSqZeroExt.snd⟩
  · intro v
    obtain ⟨c, hc⟩ := unit_constant k v
    rw [← hc, hqs]
    rfl
  · intro a
    let u : (DualNumber k)ˣ :=
      Units.mkOfMulEqOne (dual k 1 (Multiplicative.toAdd a)) (dual k 1 (-Multiplicative.toAdd a)) (by
        apply TrivSqZeroExt.ext
        · change (1 : k) * 1 = 1
          simp
        · rw [DualNumber.snd_mul]
          change (1 : k) * -Multiplicative.toAdd a + Multiplicative.toAdd a * 1 = 0
          simp)
    exact ⟨u, by change Multiplicative.ofAdd (Multiplicative.toAdd a / 1) = a; simp⟩
  · intro v
    change Multiplicative.ofAdd ((v : DualNumber k).snd / (v : DualNumber k).fst) = 1 ↔
      (v : DualNumber k) = ⟨(v : DualNumber k).fst, 0⟩
    have hh : (v : DualNumber k).snd / (v : DualNumber k).fst = 0 ↔ (v : DualNumber k).snd = 0 := by
      rw [div_eq_zero_iff]
      exact or_iff_left (dual_fst_ne_zero k v)
    exact ⟨fun hv => TrivSqZeroExt.ext rfl (hh.mp (congrArg Multiplicative.toAdd hv)),
      fun hv => congrArg Multiplicative.ofAdd (hh.mpr (congrArg TrivSqZeroExt.snd hv))⟩

end Curves

private theorem result : type_of% @OMA.S_mo_420572.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ A B h I hI hl
    exact ⟨gluePic h I hI, @glue_surj K _ A B h I hI hl, glue_ker h I hI⟩
  · intro K _ A g
    obtain ⟨J, hJ⟩ := QuotientGroup.mk_surjective g.val
    have hg : picPullback (le_refl A) g.val = 1 := g.property
    rw [← hJ] at hg
    change QuotientGroup.mk (extUnit (le_refl A) J) = 1 at hg
    have he : extUnit (le_refl A) J = J :=
      Units.ext (Submodule.span_eq (J : Submodule A K))
    rw [he, hJ] at hg
    exact Subtype.ext hg
  · intro K _ A B h I hI hl ht
    exact IsMulTorsion.of_surjective (@glue_surj K _ A B h I hI hl) ht
  · intro k _
    exact ⟨node k⟩
  · intro ht
    have hq : IsMulTorsion (ℚˣ) :=
      IsMulTorsion.of_surjective (f := (node ℚ).symm.toMonoidHom) (node ℚ).symm.surjective ht
    obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp
      (hq (Units.mk0 (2 : ℚ) (by norm_num)))
    have he : (2 : ℚ) ^ n = 1 := congrArg Units.val hp
    have hl : (1 : ℚ) < 2 ^ n := one_lt_pow₀ (by norm_num) hn.ne'
    exact (ne_of_gt hl) he
  · intro k _
    exact ⟨cusp k⟩
  · intro k _ _ ht
    have hk : IsMulTorsion (Multiplicative k) :=
      IsMulTorsion.of_surjective (f := (cusp k).symm.toMonoidHom) (cusp k).symm.surjective ht
    obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp (hk (Multiplicative.ofAdd (1 : k)))
    rw [← ofAdd_nsmul] at hp
    have he : n • (1 : k) = 0 := congrArg Multiplicative.toAdd hp
    have hz : (n : k) = 0 := by simpa using he
    exact hn.ne' (Nat.cast_eq_zero.mp hz)
  · intro k _ p _ hp
    have hpow (g : (picPullback (cusp_le k)).ker) : g ^ p = 1 := by
      let e := (cusp k).symm
      apply e.injective
      rw [map_pow, map_one]
      change Multiplicative.ofAdd (Multiplicative.toAdd (e g)) ^ p = 1
      rw [← ofAdd_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
      rfl
    exact ⟨hpow, fun g => isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp, hpow g⟩⟩

end OMA.ConductorProof

theorem OMA.solution : type_of% @OMA.S_mo_420572.main :=
  OMA.ConductorProof.result

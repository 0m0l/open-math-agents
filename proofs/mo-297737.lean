import OMAStatements.S_mo_297737
import Mathlib

-- Problem: mo-297737
-- Upstream: https://mathoverflow.net/questions/297737
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_297737
open OMA.S_mo_297737

variable {R : Type} [CommRing R] (O : Subring R)

lemma inside {x : R} (h : x ∈ conductorIdeal O) : x ∈ O := by
  simpa using h 1

lemma descend (I : Ideal O) {x : R} (hx : x ∈ Ideal.map O.subtype I) :
    ∀ c ∈ conductorIdeal O, ∃ y ∈ I, (y : R) = c * x := by
  change x ∈ Submodule.span R (O.subtype '' (I : Set O)) at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    intro c hc
    exact ⟨_, I.mul_mem_left ⟨c, inside O hc⟩ ha, rfl⟩
  | zero =>
    intro c _
    exact ⟨0, I.zero_mem, (mul_zero c).symm⟩
  | add x y _ _ ih jh =>
    intro c hc
    obtain ⟨a, ha, ea⟩ := ih c hc
    obtain ⟨b, hb, eb⟩ := jh c hc
    exact ⟨_, I.add_mem ha hb, by rw [mul_add, ← ea, ← eb]; rfl⟩
  | smul a x _ ih =>
    intro c hc
    rw [smul_eq_mul, ← mul_assoc, mul_comm c a]
    exact ih _ ((conductorIdeal O).mul_mem_left a hc)

lemma extend (I : Ideal O) (h : I ⊔ conductorSubIdeal O = ⊤) :
    Ideal.map O.subtype I ⊔ conductorIdeal O = ⊤ ∧
    Ideal.comap O.subtype (Ideal.map O.subtype I) = I ∧
    Nonempty (O ⧸ I ≃+* R ⧸ Ideal.map O.subtype I) ∧
    Nat.card (O ⧸ I) = Nat.card (R ⧸ Ideal.map O.subtype I) := by
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.mp (show (1 : O) ∈ I ⊔ conductorSubIdeal O by rw [h]; trivial)
  have er : (a : R) + b = 1 := congrArg O.subtype e
  have bc : (b : R) ∈ conductorIdeal O := hb
  let J := Ideal.map O.subtype I
  have aj : (a : R) ∈ J := Ideal.mem_map_of_mem O.subtype ha
  have eq : Ideal.comap O.subtype J = I := by
    refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.mp le_rfl)
    intro x hx
    obtain ⟨y, hy, ey⟩ := descend O I (x := x) hx b bc
    have ey' : y = b * x := Subtype.ext ey
    rw [ey'] at hy
    simpa [← add_mul, e] using I.add_mem (I.mul_mem_right x ha) hy
  refine ⟨(Ideal.eq_top_iff_one _).mpr (Submodule.mem_sup.mpr ⟨_, aj, _, bc, er⟩), eq, ?_⟩
  let f := (Ideal.Quotient.mk J).comp O.subtype
  have k : RingHom.ker f = I := by
    rw [← eq]
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  have s : Function.Surjective f := by
    intro z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨⟨b * r, bc r⟩, Ideal.Quotient.eq.mpr ?_⟩
    change (b : R) * r - r ∈ J
    rw [show (b : R) * r - r = -(a * r) by linear_combination r * er]
    exact J.neg_mem (J.mul_mem_right r aj)
  have ne : Nonempty (O ⧸ I ≃+* R ⧸ J) := by
    exact k ▸ (show Nonempty (O ⧸ RingHom.ker f ≃+* R ⧸ J) from
      ⟨RingHom.quotientKerEquivOfSurjective s⟩)
  exact ⟨ne, Nat.card_congr ne.some.toEquiv⟩

lemma contract (J : Ideal R) (h : J ⊔ conductorIdeal O = ⊤) :
    Ideal.comap O.subtype J ⊔ conductorSubIdeal O = ⊤ ∧
    Ideal.map O.subtype (Ideal.comap O.subtype J) = J := by
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.mp (show (1 : R) ∈ J ⊔ conductorIdeal O by rw [h]; trivial)
  have ao : a ∈ O := by rw [eq_sub_of_add_eq e]; exact O.sub_mem O.one_mem (inside O hb)
  let u : O := ⟨a, ao⟩
  let v : O := ⟨b, inside O hb⟩
  have hu : u ∈ Ideal.comap O.subtype J := ha
  have hv : v ∈ conductorSubIdeal O := hb
  refine ⟨(Ideal.eq_top_iff_one _).mpr (Submodule.mem_sup.mpr ⟨u, hu, v, hv, Subtype.ext e⟩),
    le_antisymm (Ideal.map_le_iff_le_comap.mpr le_rfl) ?_⟩
  intro x hx
  let K := Ideal.map O.subtype (Ideal.comap O.subtype J)
  have ka : a ∈ K := Ideal.mem_map_of_mem O.subtype hu
  have kb : b * x ∈ K := Ideal.mem_map_of_mem O.subtype
    (show (⟨b * x, hb x⟩ : O) ∈ Ideal.comap O.subtype J from J.mul_mem_left b hx)
  simpa [← add_mul, e] using K.add_mem (K.mul_mem_right x ka) kb

lemma unitsBound :
    MonoidHom.ker (Units.map (Ideal.Quotient.mk (conductorIdeal O)).toMonoidHom) ≤
      unitSubgroup O ∧
    (Finite (R ⧸ conductorIdeal O)ˣ →
      (unitSubgroup O).FiniteIndex ∧
      (unitSubgroup O).index ∣ Nat.card (R ⧸ conductorIdeal O)ˣ) := by
  let f := Units.map (Ideal.Quotient.mk (conductorIdeal O)).toMonoidHom
  have aux (u : Rˣ) (hu : f u = 1) : (u : R) ∈ O := by
    have e : Ideal.Quotient.mk (conductorIdeal O) (u : R) = 1 := congrArg Units.val hu
    rw [← map_one (Ideal.Quotient.mk (conductorIdeal O))] at e
    simpa using O.add_mem (inside O (Ideal.Quotient.eq.mp e)) O.one_mem
  have hk : f.ker ≤ unitSubgroup O := by
    intro u hu
    exact ⟨aux u hu, aux _ (f.ker.inv_mem hu)⟩
  refine ⟨hk, fun hf => ?_⟩
  have hd := Subgroup.index_dvd_of_le hk
  rw [Subgroup.index_ker] at hd
  have d := hd.trans f.range.card_subgroup_dvd_card
  exact ⟨⟨ne_zero_of_dvd_ne_zero Nat.card_pos.ne' d⟩, d⟩

lemma mult (I : Ideal O) :
    O ≤ multiplierRing O I ∧
    (∀ a : O, (∀ r : R, r * (a : R) = 0 → r = 0) →
      I = Ideal.span {a} → multiplierRing O I = O) := by
  have le : O ≤ multiplierRing O I := fun r hr x hx =>
    ⟨_, I.mul_mem_left ⟨r, hr⟩ hx, rfl⟩
  refine ⟨le, fun a ha hi => le_antisymm ?_ le⟩
  subst I
  intro r hr
  obtain ⟨y, hy, ey⟩ := hr a (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hy
  change r * (a : R) = (a : R) * z at ey
  have h := ha (r - z) (by rw [sub_mul, ey, mul_comm, sub_self])
  rw [sub_eq_zero.mp h]
  exact z.property

lemma idx {A B : Type} [AddCommGroup A] [AddCommGroup B] (H : AddSubgroup A)
    (f : A →+ B) (s : Function.Surjective f) (k : ∀ a, a ∈ H ↔ f a = 0) :
    H.index = Nat.card B := by
  have e : H = f.ker := by ext a; exact k a
  rw [e]
  exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f s).toEquiv

lemma qcard {B : Type} [AddCommGroup B] (I : Ideal R)
    (f : R →+ B) (s : Function.Surjective f) (k : ∀ a, a ∈ I ↔ f a = 0) :
    Nat.card (R ⧸ I) = Nat.card B :=
  idx I.toAddSubgroup f s k

lemma cond (m : ℕ) (x : EisensteinInt) :
    x ∈ conductorIdeal (eisensteinOrder m) ↔ (m : ℤ) ∣ x.re ∧ (m : ℤ) ∣ x.im := by
  constructor
  · intro hx
    have hi : (m : ℤ) ∣ x.im := inside _ hx
    have hr : (m : ℤ) ∣ x.re * 1 + x.im * 0 - x.im * 1 := hx ⟨0, 1⟩
    exact ⟨by simpa using dvd_add hr hi, hi⟩
  · rintro ⟨hr, hi⟩ r
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_left hr r.im) (dvd_mul_of_dvd_left hi r.re))
      (dvd_mul_of_dvd_left hi r.im)

lemma castE (m : ℕ) : (m : EisensteinInt) = ⟨m, 0⟩ := by
  induction m with
  | zero => rfl
  | succ n ih =>
    rw [Nat.cast_succ, ih]
    change EisensteinInt.mk ((n : ℤ) + 1) (0 + 0) = _
    simp

lemma principal (m : ℕ) :
    conductorIdeal (eisensteinOrder m) = Ideal.span {(m : EisensteinInt)} := by
  ext x
  rw [cond, Ideal.mem_span_singleton, castE]
  cases x with
  | mk a b =>
    constructor
    · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
      refine ⟨⟨u,v⟩, ?_⟩
      change EisensteinInt.mk a b = ⟨(m : ℤ) * u - 0 * v, (m : ℤ) * v + 0 * u - 0 * v⟩
      change a = _ at hu
      change b = _ at hv
      simp [hu, hv]
    · rintro ⟨⟨u,v⟩, h⟩
      rw [h]
      change (m : ℤ) ∣ (m : ℤ) * u - 0 * v ∧ (m : ℤ) ∣ (m : ℤ) * v + 0 * u - 0 * v
      simp

lemma orderIndex (m : ℕ) : (eisensteinOrder m).toAddSubgroup.index = m := by
  let f : EisensteinInt →+ ZMod m :=
    { toFun := fun x => x.im
      map_zero' := Int.cast_zero
      map_add' := fun x y => Int.cast_add x.im y.im }
  refine Eq.trans ?_ (Nat.card_zmod m)
  exact idx _ f (fun z => by
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective z
    exact ⟨⟨0,a⟩, ha⟩) (fun x => (ZMod.intCast_zmod_eq_zero_iff_dvd x.im m).symm)

lemma smallCard (m : ℕ) :
    Nat.card (eisensteinOrder m ⧸ conductorSubIdeal (eisensteinOrder m)) = m := by
  let f : eisensteinOrder m →+ ZMod m :=
    { toFun := fun x => x.val.re
      map_zero' := Int.cast_zero
      map_add' := fun x y => Int.cast_add x.val.re y.val.re }
  refine Eq.trans (qcard _ f ?_ ?_) (Nat.card_zmod m)
  · intro z
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective z
    exact ⟨⟨⟨a,0⟩, dvd_zero _⟩, ha⟩
  · intro x
    change x.val ∈ conductorIdeal (eisensteinOrder m) ↔ (x.val.re : ZMod m) = 0
    rw [cond, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact and_iff_left x.property

lemma bigCard (m : ℕ) :
    Nat.card (EisensteinInt ⧸ conductorIdeal (eisensteinOrder m)) = m * m := by
  let f : EisensteinInt →+ ZMod m × ZMod m :=
    { toFun := fun x => (x.re, x.im)
      map_zero' := Prod.ext Int.cast_zero Int.cast_zero
      map_add' := fun x y => Prod.ext (Int.cast_add x.re y.re) (Int.cast_add x.im y.im) }
  refine Eq.trans (qcard _ f ?_ ?_) (by rw [Nat.card_prod, Nat.card_zmod])
  · rintro ⟨u,v⟩
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective u
    obtain ⟨b, hb⟩ := ZMod.intCast_surjective v
    exact ⟨⟨a,b⟩, Prod.ext ha hb⟩
  · intro x
    rw [cond, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

lemma allMult :
    multiplierRing O (conductorSubIdeal O) = ⊤ := by
  refine top_unique ?_
  intro r _ x hx
  have h := (conductorIdeal O).mul_mem_left r (show (x : R) ∈ conductorIdeal O from hx)
  exact ⟨⟨_, inside O h⟩, h, rfl⟩

lemma fewUnits (h : 1 < Nat.card R) :
    Finite Rˣ ∧ 0 < Nat.card Rˣ ∧ Nat.card Rˣ < Nat.card R := by
  let := Nat.finite_of_card_ne_zero (show Nat.card R ≠ 0 by omega)
  have : Nontrivial R := by
    by_contra! hs
    have e : Nat.card R = 1 := Nat.card_eq_one_iff_unique.mpr ⟨hs, inferInstance⟩
    omega
  let := Fintype.ofFinite R
  let := Fintype.ofFinite Rˣ
  refine ⟨inferInstance, Nat.card_pos, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective Units.val Units.val_injective
  intro s
  obtain ⟨u, hu⟩ := s 0
  exact u.ne_zero hu

def w : EisensteinIntˣ where
  val := ⟨0, 1⟩
  inv := ⟨-1, -1⟩
  val_inv := by decide
  inv_val := by decide

lemma special :
    (unitSubgroup (eisensteinOrder 2)).index = 3 ∧
    Nat.card (EisensteinInt ⧸ conductorIdeal (eisensteinOrder 2))ˣ = 3 ∧
    Nat.card (eisensteinOrder 2 ⧸ conductorSubIdeal (eisensteinOrder 2))ˣ = 1 := by
  have b := bigCard 2
  have s := smallCard 2
  obtain ⟨hf, hp, hl⟩ := fewUnits (R := EisensteinInt ⧸ conductorIdeal (eisensteinOrder 2))
    (by rw [b]; decide)
  obtain ⟨_, hq, ht⟩ := fewUnits (R := eisensteinOrder 2 ⧸ conductorSubIdeal (eisensteinOrder 2))
    (by rw [s]; decide)
  obtain ⟨_, hd⟩ := (unitsBound (eisensteinOrder 2)).2 hf
  let H := unitSubgroup (eisensteinOrder 2)
  have hm := H.pow_index_mem w
  have h1 : H.index ≠ 1 := by
    intro e
    rw [e, pow_one] at hm
    exact (by decide : ¬ (2 : ℤ) ∣ 1) hm.1
  have h2 : H.index ≠ 2 := by
    intro e
    rw [e, pow_two] at hm
    exact (by decide : ¬ (2 : ℤ) ∣ -1) hm.1
  have pos := Nat.pos_of_dvd_of_pos hd hp
  have le := Nat.le_of_dvd hp hd
  unfold H at h1 h2
  exact ⟨by omega, by omega, by omega⟩

end OMA.Aux_mo_297737

open OMA.S_mo_297737 OMA.Aux_mo_297737

theorem OMA.solution : type_of% @OMA.S_mo_297737.main := by
  refine ⟨?_, fun _ _ => extend, fun _ _ => contract, fun _ _ => unitsBound,
    fun _ _ => mult, ?_, special⟩
  · intro R _ O _
    refine ⟨AddSubgroup.FiniteIndex.index_ne_zero, fun r => ?_⟩
    rw [← nsmul_eq_mul]
    exact O.toAddSubgroup.nsmul_index_mem r
  · intro m hm
    refine ⟨orderIndex m, principal m, smallCard m, allMult _, ?_⟩
    rw [allMult]
    intro e
    have h : (⟨0,1⟩ : EisensteinInt) ∈ eisensteinOrder m := by rw [← e]; trivial
    have d : (m : ℤ) ∣ 1 := h
    have l := Int.le_of_dvd (by decide : (0 : ℤ) < 1) d
    omega

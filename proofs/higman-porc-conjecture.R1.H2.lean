import OMAReductions.R_higman_porc_conjecture_R1

-- Credit: @para1lel

namespace OMA.S_higman_porc_conjecture

private structure FiniteGroupRep where
  carrier : Type
  group : Group carrier
  finite : Finite carrier

private instance : CoeSort FiniteGroupRep Type := ⟨FiniteGroupRep.carrier⟩
private instance (G : FiniteGroupRep) : Group G := G.group
private instance (G : FiniteGroupRep) : Finite G := G.finite

private def finiteGroupIso : Setoid FiniteGroupRep where
  r G H := Nonempty (G ≃* H)
  iseqv := ⟨fun _ => ⟨MulEquiv.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- Isomorphism classes of finite groups with carriers in `Type`. -/
def Classes := Quotient finiteGroupIso

namespace Classes

/-- The isomorphism class of a finite group. -/
def ofGroup (G : Type) [Group G] [Finite G] : Classes :=
  Quotient.mk finiteGroupIso ⟨G, inferInstance, inferInstance⟩

theorem ofGroup_eq_iff (G H : Type) [Group G] [Group H] [Finite G] [Finite H] :
    ofGroup G = ofGroup H ↔ Nonempty (G ≃* H) :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

/-- Prove a property of classes by proving it for the class of every finite group. -/
theorem inductionOn {p : Classes → Prop} (a : Classes)
    (h : ∀ (G : Type) [Group G] [Finite G], p (ofGroup G)) : p a :=
  Quotient.inductionOn a fun G => @h G.carrier G.group G.finite

private def prod : Classes → Classes → Classes :=
  Quotient.map₂ (fun G H => ⟨G × H, inferInstance, inferInstance⟩)
    (by
      rintro G G' ⟨e⟩ H H' ⟨f⟩
      exact ⟨e.prodCongr f⟩)

instance : CommMonoid Classes where
  one := ofGroup (PUnit : Type)
  mul := prod
  one_mul a :=
    inductionOn (p := fun a => prod (ofGroup (PUnit : Type)) a = a) a fun G =>
      (ofGroup_eq_iff _ _).2 ⟨MulEquiv.uniqueProd⟩
  mul_one a :=
    inductionOn (p := fun a => prod a (ofGroup (PUnit : Type)) = a) a fun G =>
      (ofGroup_eq_iff _ _).2 ⟨MulEquiv.prodUnique⟩
  mul_assoc a b c := by
    refine inductionOn (p := fun a => prod (prod a b) c = prod a (prod b c)) a ?_
    intro G _ _
    refine inductionOn (p := fun b => prod (prod (ofGroup G) b) c = prod (ofGroup G) (prod b c)) b ?_
    intro H _ _
    refine inductionOn (p := fun c =>
      prod (prod (ofGroup G) (ofGroup H)) c = prod (ofGroup G) (prod (ofGroup H) c)) c ?_
    intro K _ _
    exact (ofGroup_eq_iff _ _).2 ⟨MulEquiv.prodAssoc⟩
  mul_comm a b := by
    refine inductionOn (p := fun a => prod a b = prod b a) a ?_
    intro G _ _
    refine inductionOn (p := fun b => prod (ofGroup G) b = prod b (ofGroup G)) b ?_
    intro H _ _
    exact (ofGroup_eq_iff _ _).2 ⟨MulEquiv.prodComm⟩

@[simp] theorem ofGroup_prod (G H : Type) [Group G] [Group H] [Finite G] [Finite H] :
    ofGroup (G × H) = ofGroup G * ofGroup H := rfl

@[simp] theorem ofGroup_punit : ofGroup (PUnit : Type) = 1 := rfl

private noncomputable def sizeFun : Classes → ℕ :=
  Quotient.lift (fun G : FiniteGroupRep => Nat.card G)
    (fun _ _ ⟨e⟩ => Nat.card_congr e.toEquiv)

/-- The order of a group, multiplicative under direct products. -/
noncomputable def size : Classes →* ℕ where
  toFun := sizeFun
  map_one' := Nat.card_unique
  map_mul' a b := by
    refine inductionOn (p := fun a => sizeFun (a * b) = sizeFun a * sizeFun b) a ?_
    intro G _ _
    refine inductionOn (p := fun b => sizeFun (ofGroup G * b) = sizeFun (ofGroup G) * sizeFun b) b ?_
    intro H _ _
    exact Nat.card_prod G H

@[simp] theorem size_ofGroup (G : Type) [Group G] [Finite G] :
    size (ofGroup G) = Nat.card G := rfl

theorem size_pos (a : Classes) : 0 < size a :=
  inductionOn (p := fun a => 0 < size a) a fun _ => Nat.card_pos

@[simp] theorem size_eq_one_iff (a : Classes) : size a = 1 ↔ a = 1 := by
  refine ⟨?_, fun h => h ▸ size.map_one⟩
  induction a using Classes.inductionOn with
  | h G =>
    intro h
    let : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h).1
    let : Unique G := uniqueOfSubsingleton 1
    exact (ofGroup_eq_iff G (PUnit : Type)).2 ⟨MulEquiv.ofUnique⟩

private def fromFin (m : ℕ) : Quotient (groupIso m) → {a : Classes // size a = m} :=
  Quotient.lift (fun G => ⟨@ofGroup (Fin m) G inferInstance, Nat.card_fin m⟩)
    (fun _ _ h => Subtype.ext (Quotient.sound h))

private theorem fromFin_injective (m : ℕ) : Function.Injective (fromFin m) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro G H h
  exact Quotient.sound ((@ofGroup_eq_iff (Fin m) (Fin m) G H _ _).mp (congrArg Subtype.val h))

private theorem fromFin_surjective (m : ℕ) : Function.Surjective (fromFin m) := by
  rintro ⟨a, h⟩
  revert h
  refine inductionOn (p := fun a => ∀ h : size a = m, ∃ q, fromFin m q = ⟨a, h⟩) a ?_
  intro G _ _ h
  let : Fintype G := Fintype.ofFinite G
  let e : Fin m ≃ G := (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans h)).symm
  let : Group (Fin m) := e.group
  refine ⟨Quotient.mk (groupIso m) (inferInstance : Group (Fin m)), Subtype.ext ?_⟩
  exact (ofGroup_eq_iff _ _).2 ⟨e.mulEquiv⟩

/-- The classes of order `m` are exactly the group structures on `Fin m` modulo isomorphism. -/
noncomputable def fiberEquiv (m : ℕ) : {a : Classes // size a = m} ≃ Quotient (groupIso m) :=
  (Equiv.ofBijective (fromFin m) ⟨fromFin_injective m, fromFin_surjective m⟩).symm

@[simp] theorem fiberEquiv_symm_mk_val (m : ℕ) (G : Group (Fin m)) :
    ((fiberEquiv m).symm (Quotient.mk (groupIso m) G)).val =
      @ofGroup (Fin m) G inferInstance := rfl

instance (m : ℕ) : Finite {a : Classes // size a = m} := by
  let : Finite (Group (Fin m)) :=
    Finite.of_injective (fun G : Group (Fin m) => G.mul) (fun _ _ h => Group.ext h)
  exact Finite.of_equiv (Quotient (groupIso m)) (fiberEquiv m).symm

theorem card_fiber (m : ℕ) : Nat.card {a : Classes // size a = m} = groupCount m :=
  Nat.card_congr (fiberEquiv m)

end Classes
end OMA.S_higman_porc_conjecture

namespace OMA.S_higman_porc_conjecture

universe u

open scoped BigOperators

private def homProdEquiv (D G C : Type u) [Group D] [Group G] [Group C] :
    (D →* G × C) ≃ (D →* G) × (D →* C) where
  toFun f := ((MonoidHom.fst G C).comp f, (MonoidHom.snd G C).comp f)
  invFun f := f.1.prod f.2
  left_inv := MonoidHom.prod_unique
  right_inv := fun _ => rfl

private def kernelFiberEquiv {D K : Type u} [Group D] [Group K]
    (N : Subgroup D) [N.Normal] :
    {f : D →* K // f.ker = N} ≃ {f : D ⧸ N →* K // Function.Injective f} where
  toFun f :=
    ⟨QuotientGroup.lift N f.1 f.2.ge,
      (QuotientGroup.injective_lift_iff N f.1 f.2.ge).2 f.2.symm⟩
  invFun f :=
    ⟨f.1.comp (QuotientGroup.mk' N),
      (MonoidHom.ker_comp_of_injective _ _ f.2).trans (QuotientGroup.ker_mk' N)⟩
  left_inv f := Subtype.ext (QuotientGroup.lift_comp_mk' N f.1 f.2.ge)
  right_inv _ := Subtype.ext (QuotientGroup.monoidHom_ext N rfl)

private theorem quotient_card_lt {D : Type u} [Group D] [Finite D]
    (N : Subgroup D) [N.Normal] (hN : N ≠ ⊥) : Nat.card (D ⧸ N) < Nat.card D := by
  rw [← N.index_eq_card, ← N.index_mul_card]
  exact lt_mul_of_one_lt_right (N.index_eq_card ▸ Nat.card_pos) (N.one_lt_card_iff_ne_bot.2 hN)

private theorem card_ker_bot_eq_card_injective (D K : Type u) [Group D] [Group K] :
    Nat.card {f : D →* K // f.ker = ⊥} =
      Nat.card {f : D →* K // Function.Injective f} :=
  Nat.card_congr (Equiv.subtypeEquivRight MonoidHom.ker_eq_bot_iff)

private theorem card_injective_hom_eq {G H : Type u} [Group G] [Group H] [Finite G] [Finite H]
    (h : ∀ (D : Type u) [Group D] [Finite D], Nat.card (D →* G) = Nat.card (D →* H))
    (D : Type u) [Group D] [Finite D] :
    Nat.card {f : D →* G // Function.Injective f} =
      Nat.card {f : D →* H // Function.Injective f} := by
  classical
  suffices aux : ∀ (n : ℕ) (D : Type u) [Group D] [Finite D], Nat.card D = n →
      Nat.card {f : D →* G // Function.Injective f} =
        Nat.card {f : D →* H // Function.Injective f} from aux (Nat.card D) D rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D _ _ hD
    let Normal := {N : Subgroup D // N.Normal}
    let bottom : Normal := ⟨⊥, inferInstance⟩
    let _ : Finite (Subgroup D) := Finite.of_injective (SetLike.coe : Subgroup D → Set D)
      SetLike.coe_injective
    let _ : Fintype Normal := Fintype.ofFinite _
    let fiber (K : Type u) [Group K] (N : Normal) := {f : D →* K // f.ker = N.1}
    have count (K : Type u) [Group K] [Finite K] :
        Nat.card (D →* K) = ∑ N : Normal, Nat.card (fiber K N) := by
      let _ : Finite (D →* K) := FunLike.finite _
      let ker (f : D →* K) : Normal := ⟨f.ker, inferInstance⟩
      calc
        Nat.card (D →* K) = Nat.card (Σ N : Normal, {f : D →* K // ker f = N}) :=
          Nat.card_congr (Equiv.sigmaFiberEquiv ker).symm
        _ = ∑ N : Normal, Nat.card (fiber K N) := by
          rw [Nat.card_sigma]
          apply Finset.sum_congr rfl
          intro N _
          exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => Subtype.ext_iff))
    have rest : ∑ N ∈ Finset.univ.erase bottom, Nat.card (fiber G N) =
        ∑ N ∈ Finset.univ.erase bottom, Nat.card (fiber H N) := by
      apply Finset.sum_congr rfl
      intro N hN
      have hne : N.1 ≠ ⊥ := fun he => (Finset.mem_erase.mp hN).1 (Subtype.ext he)
      let _ : N.1.Normal := N.2
      rw [Nat.card_congr (kernelFiberEquiv (K := G) N.1),
        Nat.card_congr (kernelFiberEquiv (K := H) N.1)]
      exact ih (Nat.card (D ⧸ N.1)) (hD ▸ quotient_card_lt N.1 hne) (D ⧸ N.1) rfl
    have heq := (count G).symm.trans ((h D).trans (count H))
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ bottom),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ bottom), rest] at heq
    have hb := Nat.add_left_cancel heq
    exact (card_ker_bot_eq_card_injective D G).symm.trans
      (hb.trans (card_ker_bot_eq_card_injective D H))

/-- A common direct factor cancels from a multiplicative equivalence of finite groups. -/
theorem finiteGroup_mulEquiv_cancel_right {G H C : Type u} [Group G] [Group H] [Group C]
    [Finite G] [Finite H] [Finite C] :
    Nonempty ((G × C) ≃* (H × C)) → Nonempty (G ≃* H) := by
  rintro ⟨e⟩
  have hhom (D : Type u) [Group D] [Finite D] : Nat.card (D →* G) = Nat.card (D →* H) := by
    let _ : Finite (D →* C) := FunLike.finite _
    have : Nonempty (D →* C) := ⟨1⟩
    have hG := Nat.card_congr (homProdEquiv D G C)
    have hH := Nat.card_congr (homProdEquiv D H C)
    have he := hG.symm.trans ((Nat.card_congr (e.monoidHomCongrRightEquiv (M := D))).trans hH)
    rw [Nat.card_prod, Nat.card_prod] at he
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos he
  have hcard := Nat.card_congr e.toEquiv
  rw [Nat.card_prod, Nat.card_prod] at hcard
  have hGH : Nat.card G = Nat.card H := Nat.eq_of_mul_eq_mul_right Nat.card_pos hcard
  have hinj := card_injective_hom_eq hhom G
  let _ : Finite (G →* G) := FunLike.finite _
  let _ : Nonempty {f : G →* G // Function.Injective f} := ⟨⟨MonoidHom.id G, fun _ _ h => h⟩⟩
  have hpos : 0 < Nat.card {f : G →* H // Function.Injective f} := hinj ▸ Nat.card_pos
  obtain ⟨f, hf⟩ := (Nat.card_pos_iff.mp hpos).1.some
  exact ⟨MulEquiv.ofBijective f (hf.bijective_of_nat_card_le hGH.ge)⟩

end OMA.S_higman_porc_conjecture

namespace OMA.S_higman_porc_conjecture

/-- A section of a group retraction whose image lies in the center. -/
def CentralFactor (C G : Type*) [Group C] [Group G] : Prop :=
  ∃ i : C →* G, ∃ r : G →* C, r.comp i = MonoidHom.id C ∧
    ∀ c, i c ∈ Subgroup.center G

namespace CentralFactor

variable {C D G H : Type*} [Group C] [Group D] [Group G] [Group H]

theorem of_factor_equiv (h : CentralFactor C G) (e : D ≃* C) : CentralFactor D G := by
  obtain ⟨i, r, hri, hi⟩ := h
  refine ⟨i.comp e.toMonoidHom, e.symm.toMonoidHom.comp r, ?_, fun d => hi (e d)⟩
  ext d : 1
  change e.symm (r (i (e d))) = d
  exact (congrArg e.symm (DFunLike.congr_fun hri (e d))).trans (e.symm_apply_apply d)

theorem of_mulEquiv_prod {A : Type*} [CommGroup A] (e : G ≃* A × H) : CentralFactor A G := by
  refine ⟨e.symm.toMonoidHom.comp (MonoidHom.inl A H),
    (MonoidHom.fst A H).comp e.toMonoidHom, ?_, ?_⟩
  · ext d : 1
    change (e (e.symm (d, 1))).1 = d
    rw [e.apply_symm_apply]
  · intro d
    apply Subgroup.mem_center_iff.mpr
    intro g
    apply e.injective
    simp only [map_mul, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.inl_apply,
      MulEquiv.apply_symm_apply]
    exact Prod.ext (mul_comm _ _) (by simp)

theorem exists_mulEquiv_prod (h : CentralFactor C G) :
    ∃ K : Subgroup G, Nonempty (G ≃* C × K) := by
  obtain ⟨i, r, hri, hi⟩ := h
  have hr (c : C) : r (i c) = c := DFunLike.congr_fun hri c
  let m : C × r.ker →* G := i.noncommCoprod r.ker.subtype
    (fun c k => (Subgroup.mem_center_iff.mp (hi c) (k : G)).symm)
  refine ⟨r.ker, ⟨(MulEquiv.ofBijective m ⟨?_, ?_⟩).symm⟩⟩
  · rintro ⟨a, k⟩ ⟨b, l⟩ hkl
    change i a * (k : G) = i b * (l : G) at hkl
    have hab : a = b := by
      simpa [map_mul, hr, MonoidHom.mem_ker.mp k.property, MonoidHom.mem_ker.mp l.property]
        using congrArg r hkl
    subst b
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel hkl))
  · intro g
    refine ⟨⟨r g, ⟨(i (r g))⁻¹ * g, ?_⟩⟩, ?_⟩
    · simp [MonoidHom.mem_ker, hr]
    · change i (r g) * ((i (r g))⁻¹ * g) = g
      simp

private theorem of_left_inverse {i : C →* G} {r : G →* C}
    (hi : ∀ c, i c ∈ Subgroup.center G)
    (h : ∃ s : C →* C, s.comp (r.comp i) = MonoidHom.id C) : CentralFactor C G := by
  obtain ⟨s, hs⟩ := h
  exact ⟨i, s.comp r, hs, hi⟩

private theorem prod_split {A : Type*} [CommGroup A]
    (hEnd : ∀ f g : A →* A, f * g = MonoidHom.id A →
      (∃ s : A →* A, s.comp f = MonoidHom.id A) ∨
      (∃ s : A →* A, s.comp g = MonoidHom.id A))
    (h : CentralFactor A (G × H)) : CentralFactor A G ∨ CentralFactor A H := by
  obtain ⟨i, r, hri, hi⟩ := h
  let iG := (MonoidHom.fst G H).comp i
  let iH := (MonoidHom.snd G H).comp i
  let rG := r.comp (MonoidHom.inl G H)
  let rH := r.comp (MonoidHom.inr G H)
  have hsum : rG.comp iG * rH.comp iH = MonoidHom.id A := by
    ext c : 1
    change r ((i c).1, 1) * r (1, (i c).2) = c
    rw [← map_mul]
    simpa using DFunLike.congr_fun hri c
  have hcentral (c : A) : iG c ∈ Subgroup.center G ∧ iH c ∈ Subgroup.center H :=
    Subgroup.mem_prod.mp (Subgroup.center_prod (G := G) (H := H) ▸ hi c)
  exact (hEnd _ _ hsum).imp
    (of_left_inverse fun c => (hcentral c).1) (of_left_inverse fun c => (hcentral c).2)

private theorem zmod_isUnit_or_isUnit {p k : ℕ} (hp : p.Prime) {a b : ZMod (p ^ k)}
    (hab : a + b = 1) : IsUnit a ∨ IsUnit b := by
  by_cases hk : k = 0
  · subst k
    have ha : a = 1 := Subsingleton.elim (α := ZMod 1) _ _
    rw [ha]
    exact Or.inl isUnit_one
  let : Fact (1 < p) := ⟨hp.one_lt⟩
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let red := ZMod.castHom (dvd_pow_self p hk) (ZMod p)
  have red_eq_zero (x : ZMod (p ^ k)) (hx : ¬ IsUnit x) : red x = 0 := by
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective x
    rw [map_natCast]
    exact (ZMod.natCast_eq_zero_iff n p).2
      (not_not.mp (mt (ZMod.isUnit_natCast_iff_not_dvd_pow hp (Nat.pos_of_ne_zero hk)).2 hx))
  by_contra! h
  have h01 : (0 : ZMod p) = 1 := by
    simpa only [map_add, map_one, red_eq_zero a h.1, red_eq_zero b h.2, zero_add]
      using congrArg red hab
  exact zero_ne_one h01

private theorem zmod_addHom_apply {n : ℕ} [NeZero n] (f : ZMod n →+ ZMod n) (x : ZMod n) :
    f x = f 1 * x := by
  obtain ⟨m, rfl⟩ := ZMod.natCast_zmod_surjective x
  simpa [nsmul_eq_mul, mul_comm] using f.map_nsmul m (1 : ZMod n)

private theorem zmod_left_inverse {n : ℕ} [NeZero n]
    (f : Multiplicative (ZMod n) →* Multiplicative (ZMod n))
    (h : IsUnit (AddMonoidHom.toMultiplicative.symm f 1)) :
    ∃ s : Multiplicative (ZMod n) →* Multiplicative (ZMod n), s.comp f = MonoidHom.id _ := by
  obtain ⟨u, hu⟩ := h
  refine ⟨(AddMonoidHom.mulLeft (↑u⁻¹ : ZMod n)).toMultiplicative, ?_⟩
  apply MonoidHom.ext
  intro x
  change (↑u⁻¹ : ZMod n) * AddMonoidHom.toMultiplicative.symm f x.toAdd = x.toAdd
  rw [zmod_addHom_apply, ← hu, ← mul_assoc]
  simp

/-- A central cyclic direct factor of prime-power order exchanges into one coordinate. -/
theorem zmod_prime_pow_of_prod {p k : ℕ} (hp : p.Prime)
    (h : CentralFactor (Multiplicative (ZMod (p ^ k))) (G × H)) :
    CentralFactor (Multiplicative (ZMod (p ^ k))) G ∨
      CentralFactor (Multiplicative (ZMod (p ^ k))) H := by
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine prod_split (fun f g hfg => ?_) h
  have hsum : AddMonoidHom.toMultiplicative.symm f 1 +
      AddMonoidHom.toMultiplicative.symm g 1 = 1 :=
    congrArg Multiplicative.toAdd (DFunLike.congr_fun hfg (Multiplicative.ofAdd 1))
  exact (zmod_isUnit_or_isUnit hp hsum).imp (zmod_left_inverse f) (zmod_left_inverse g)

/-- Exchange for an arbitrary cyclic group presented by its cardinality. -/
theorem cyclic_prime_pow_of_prod {p k : ℕ} (hp : p.Prime) (hC : IsCyclic C)
    (hcard : Nat.card C = p ^ k) (h : CentralFactor C (G × H)) :
    CentralFactor C G ∨ CentralFactor C H := by
  let e : Multiplicative (ZMod (p ^ k)) ≃* C := by
    rw [← hcard]
    exact zmodCyclicMulEquiv hC
  exact (zmod_prime_pow_of_prod hp (h.of_factor_equiv e)).imp
    (fun hG => hG.of_factor_equiv e.symm) (fun hH => hH.of_factor_equiv e.symm)

/-- A nontrivial cyclic group of smaller prime-power order cannot split off a larger one. -/
theorem not_zmod_prime_pow_of_lt {p j k : ℕ} (hp : p.Prime) (hjk : j < k) :
    ¬ CentralFactor (Multiplicative (ZMod (p ^ (j + 1))))
      (Multiplicative (ZMod (p ^ (k + 1)))) := by
  rintro ⟨i, r, hri, _⟩
  let : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : Fact (1 < p) := ⟨hp.one_lt⟩
  let f := AddMonoidHom.toMultiplicative.symm i
  let g := AddMonoidHom.toMultiplicative.symm r
  have hgf : g (f 1) = 1 :=
    congrArg Multiplicative.toAdd (DFunLike.congr_fun hri (Multiplicative.ofAdd 1))
  obtain ⟨a, ha⟩ := ZMod.natCast_zmod_surjective (f 1)
  have hzero : ((p ^ (j + 1) * a : ℕ) : ZMod (p ^ (k + 1))) = 0 := by
    simpa [nsmul_eq_mul, ← ha, Nat.cast_mul] using (f.map_nsmul (p ^ (j + 1)) 1).symm
  have hdiv : p ^ (k + 1) ∣ p ^ (j + 1) * a := (ZMod.natCast_eq_zero_iff _ _).mp hzero
  have hpow : p ^ (j + 1) * p ∣ p ^ (k + 1) := by
    rw [← pow_succ]
    exact pow_dvd_pow p (Nat.succ_le_succ hjk)
  obtain ⟨b, rfl⟩ := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) (hpow.trans hdiv)
  have hab : f 1 = p • (b : ZMod (p ^ (k + 1))) := by
    rw [← ha, Nat.cast_mul, nsmul_eq_mul]
  let red := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero j)) (ZMod p)
  rw [hab, map_nsmul] at hgf
  have h01 : (0 : ZMod p) = 1 := by
    simpa [nsmul_eq_mul] using congrArg red hgf
  exact zero_ne_one h01

end CentralFactor

end OMA.S_higman_porc_conjecture

namespace OMA.S_higman_porc_conjecture.Classes

/-- Direct product with a fixed finite group is injective on isomorphism classes. -/
theorem mul_left_injective (a : Classes) : Function.Injective (a * ·) := by
  refine inductionOn (p := fun a => Function.Injective (a * ·)) a ?_
  intro C _ _ b c
  refine inductionOn (p := fun b => ofGroup C * b = ofGroup C * c → b = c) b ?_
  intro G _ _
  refine inductionOn (p := fun c => ofGroup C * ofGroup G = ofGroup C * c → ofGroup G = c) c ?_
  intro H _ _ h
  have hprod : ofGroup (G × C) = ofGroup (H × C) := by
    rw [ofGroup_prod, ofGroup_prod, mul_comm (ofGroup G), mul_comm (ofGroup H)]
    exact h
  exact (ofGroup_eq_iff G H).2
    (finiteGroup_mulEquiv_cancel_right ((ofGroup_eq_iff (G × C) (H × C)).1 hprod))

/-- The cyclic class of order `p ^ (j + 1)` for prime `p`. -/
def cyclicClass (p j : ℕ) : Classes :=
  if hp : p.Prime then
    letI : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    ofGroup (Multiplicative (ZMod (p ^ (j + 1))))
  else 1

theorem cyclicClass_of_prime {p : ℕ} (hp : p.Prime) (j : ℕ) :
    let : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    cyclicClass p j = ofGroup (Multiplicative (ZMod (p ^ (j + 1)))) :=
  dif_pos hp

theorem size_cyclicClass {p : ℕ} (hp : p.Prime) (j : ℕ) :
    size (cyclicClass p j) = p ^ (j + 1) := by
  let : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [cyclicClass_of_prime hp j, size_ofGroup]
  change Nat.card (ZMod (p ^ (j + 1))) = _
  exact Nat.card_eq_fintype_card.trans (ZMod.card _)

private theorem ofGroup_dvd_iff_centralFactor (C G : Type) [CommGroup C] [Group G]
    [Finite C] [Finite G] : ofGroup C ∣ ofGroup G ↔ CentralFactor C G := by
  constructor
  · rintro ⟨a, h⟩
    revert h
    refine inductionOn (p := fun a => ofGroup G = ofGroup C * a → CentralFactor C G) a ?_
    intro H _ _ h
    rw [← ofGroup_prod] at h
    obtain ⟨e⟩ := (ofGroup_eq_iff G (C × H)).1 h
    exact CentralFactor.of_mulEquiv_prod e
  · intro h
    obtain ⟨K, e⟩ := h.exists_mulEquiv_prod
    refine ⟨ofGroup K, ?_⟩
    rw [← ofGroup_prod]
    exact (ofGroup_eq_iff G (C × K)).2 e

theorem cyclicClass_dvd_ofGroup_iff {p : ℕ} (hp : p.Prime) (j : ℕ) (G : Type)
    [Group G] [Finite G] :
    cyclicClass p j ∣ ofGroup G ↔ CentralFactor (Multiplicative (ZMod (p ^ (j + 1)))) G := by
  let : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [cyclicClass_of_prime hp j, ofGroup_dvd_iff_centralFactor]

theorem cyclicClass_dvd_mul {p : ℕ} (hp : p.Prime) (j : ℕ) {a b : Classes}
    (h : cyclicClass p j ∣ a * b) : cyclicClass p j ∣ a ∨ cyclicClass p j ∣ b := by
  revert h
  let t := cyclicClass p j
  refine inductionOn (p := fun a => t ∣ a * b → t ∣ a ∨ t ∣ b) a ?_
  intro G _ _
  refine inductionOn (p := fun b => t ∣ ofGroup G * b → t ∣ ofGroup G ∨ t ∣ b) b ?_
  intro H _ _
  rw [← ofGroup_prod]
  intro h
  exact (CentralFactor.zmod_prime_pow_of_prod hp ((cyclicClass_dvd_ofGroup_iff hp j (G × H)).1 h)).imp
    (cyclicClass_dvd_ofGroup_iff hp j G).2 (cyclicClass_dvd_ofGroup_iff hp j H).2

theorem cyclicClass_not_dvd {p j k : ℕ} (hp : p.Prime) (hjk : j < k) :
    ¬ cyclicClass p j ∣ cyclicClass p k := by
  let : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [cyclicClass_of_prime hp k, cyclicClass_dvd_ofGroup_iff hp j]
  exact CentralFactor.not_zmod_prime_pow_of_lt hp hjk

end OMA.S_higman_porc_conjecture.Classes

namespace HigmanPeel
variable {M : Type*} [CommMonoid M]

def Avoid (t : ℕ → M) (k : ℕ) (a : M) : Prop := ∀ j < k, ¬ t j ∣ a

def Layer (s : M →* ℕ) (t : ℕ → M) (p k n : ℕ) := {a : M // s a = p ^ n ∧ Avoid t k a}

theorem avoid_succ (t : ℕ → M) (k : ℕ) (a : M) :
    Avoid t (k+1) a ↔ Avoid t k a ∧ ¬ t k ∣ a := by
  constructor
  · exact fun h ↦ ⟨fun j hj ↦ h j (by omega), h k (by omega)⟩
  · rintro ⟨h,hk⟩ j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
    · exact h j hj
    · exact hk

noncomputable def peel (s : M →* ℕ) (t : ℕ → M) {p : ℕ} (hp : 0 < p)
    (hs : ∀ j, s (t j) = p^(j+1)) (prime : ∀ j x y, t j ∣ x*y → t j ∣ x ∨ t j ∣ y)
    (indep : ∀ ⦃j k⦄, j < k → ¬ t j ∣ t k) (cancel : ∀ k, Function.Injective (t k * ·))
    (k n : ℕ) : Layer s t p k (k+1+n) ≃ Layer s t p (k+1) (k+1+n) ⊕ Layer s t p k n := by
  classical
  let split : Layer s t p (k+1) (k+1+n) ⊕ Layer s t p k n → Layer s t p k (k+1+n) :=
    Sum.elim (fun x ↦ ⟨x.1, x.2.1, ((avoid_succ ..).mp x.2.2).1⟩) (fun x ↦ ⟨t k*x.1, by
      rw [map_mul, hs, x.2.1, pow_add p (k+1) n], fun j hj h ↦ (prime j _ _ h).elim (indep hj) (x.2.2 j hj)⟩)
  refine (Equiv.ofBijective split ⟨?_,?_⟩).symm
  · rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : Layer s t p k (k+1+n) ↦ z.val) h))
    · exact False.elim (((avoid_succ ..).mp x.2.2).2 ⟨y.1, congrArg Subtype.val h⟩)
    · exact False.elim (((avoid_succ ..).mp y.2.2).2 ⟨x.1, congrArg Subtype.val h.symm⟩)
    · exact congrArg Sum.inr (Subtype.ext (cancel k (congrArg Subtype.val h)))
  · intro a
    by_cases h : t k ∣ a.1
    · obtain ⟨z,hz⟩ := h
      have he : p^(k+1)*s z = p^(k+1)*p^n := by calc
        _ = s (t k*z) := by rw [map_mul,hs]
        _ = p^(k+1+n) := hz ▸ a.2.1
        _ = _ := pow_add p (k+1) n
      have hs' := Nat.eq_of_mul_eq_mul_left (pow_pos hp (k+1)) he
      refine ⟨Sum.inr ⟨z,hs',fun j hj hd ↦ a.2.2 j hj ?_⟩,Subtype.ext hz.symm⟩
      rw [hz]
      exact dvd_mul_of_dvd_right hd _
    · exact ⟨Sum.inl ⟨a.1,a.2.1,(avoid_succ ..).mpr ⟨a.2.2,h⟩⟩,rfl⟩

theorem above (s : M →* ℕ) (t : ℕ → M) {p : ℕ} (hp : 1 < p)
    (hs : ∀ j, s (t j) = p^(j+1)) {a : M} {n j : ℕ} (ha : s a = p^n) (hj : n ≤ j) : ¬ t j ∣ a := by
  rintro ⟨z,hz⟩
  have hd : p^(j+1) ∣ p^n := ⟨s z, by rw [← ha,hz,map_mul,hs]⟩
  have hle := Nat.le_of_dvd (pow_pos (by omega : 0 < p) n) hd
  exact (not_le_of_gt (Nat.pow_lt_pow_right hp (by omega : n < j+1))) hle

end HigmanPeel

namespace HigmanPeel
variable {M : Type*} [CommMonoid M] (s : M →* ℕ) (t : ℕ → M)

noncomputable def count (p k n : ℕ) : ℕ := Nat.card (Layer s t p k n)

instance layerFinite (p k n : ℕ) [Finite {a : M // s a = p^n}] : Finite (Layer s t p k n) :=
  Finite.of_injective (fun x ↦ (⟨x.1,x.2.1⟩ : {a : M // s a = p^n}))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun x : {a : M // s a = p^n} ↦ x.val) h))

theorem count_zero (p n : ℕ) : count s t p 0 n = Nat.card {a : M // s a = p^n} := by
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun a ↦ ⟨And.left,fun h ↦ ⟨h,fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩⟩)

theorem count_stable {p : ℕ} (hp : 1 < p) (hs : ∀ j, s (t j) = p^(j+1)) {n k : ℕ} (hn : n ≤ k) :
    count s t p k n = count s t p n n := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro a
  constructor
  · exact fun h ↦ ⟨h.1, fun j hj ↦ h.2 j (hj.trans_le hn)⟩
  · intro h
    refine ⟨h.1,fun j _ ↦ ?_⟩
    by_cases hj : j < n
    · exact h.2 j hj
    · exact above s t hp hs h.1 (Nat.le_of_not_gt hj)

theorem count_succ {p : ℕ} (hp : 0 < p) (hs : ∀ j, s (t j) = p^(j+1))
    (prime : ∀ j x y, t j ∣ x*y → t j ∣ x ∨ t j ∣ y)
    (indep : ∀ ⦃j k⦄, j < k → ¬ t j ∣ t k) (cancel : ∀ k, Function.Injective (t k * ·))
    (k n : ℕ) [Finite {a : M // s a = p^n}] [Finite {a : M // s a = p^(k+1+n)}] :
    count s t p k (k+1+n) = count s t p (k+1) (k+1+n) + count s t p k n :=
  (Nat.card_congr (peel s t hp hs prime indep cancel k n)).trans Nat.card_sum

end HigmanPeel

namespace OMA.S_higman_porc_conjecture

/-- The coefficient of diagonal term `i` in layer `k` at degree `n`.
The two recursive terms correspond to skipping the part `k + 1` or using one copy of it. -/
def partitionWeight (k n i : ℕ) : ℕ :=
  if n ≤ k then
    if i = n then 1 else 0
  else
    partitionWeight (k + 1) n i + partitionWeight k (n - (k + 1)) i
termination_by (n, n - k)
decreasing_by
  · apply Prod.Lex.right
    omega
  · apply Prod.Lex.left
    omega

private theorem partitionWeight_of_le (k n i : ℕ) (h : n ≤ i) :
    partitionWeight k n i = if i = n then 1 else 0 := by
  by_cases hkn : n ≤ k
  · rw [partitionWeight, if_pos hkn]
  · have hsmall : i ≠ n - (k + 1) := by omega
    rw [partitionWeight, if_neg hkn, partitionWeight_of_le (k + 1) n i h,
      partitionWeight_of_le k (n - (k + 1)) i (by omega), if_neg hsmall, add_zero]
termination_by (n, n - k)
decreasing_by
  · apply Prod.Lex.right
    omega
  · apply Prod.Lex.left
    omega

@[simp] theorem partitionWeight_self (k n : ℕ) : partitionWeight k n n = 1 := by
  rw [partitionWeight_of_le k n n le_rfl, if_pos rfl]

private theorem layer_eq_sum_partitionWeight_range {T : ℕ → ℕ → ℕ → ℕ}
    (peel : ∀ k n p, p.Prime →
      T k (k + 1 + n) p = T (k + 1) (k + 1 + n) p + T k n p)
    (stable : ∀ n k, n ≤ k → ∀ p, p.Prime → T k n p = T n n p)
    (p : ℕ) (hp : p.Prime) (bound k n : ℕ) (hb : n < bound) :
    T k n p = ∑ i ∈ Finset.range bound, partitionWeight k n i * T i i p := by
  by_cases hkn : n ≤ k
  · have weight (i : ℕ) : partitionWeight k n i = if i = n then 1 else 0 := by
      rw [partitionWeight, if_pos hkn]
    rw [stable n k hkn p hp]
    simp only [weight, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_range.mpr hb, if_true]
  · have weight (i : ℕ) : partitionWeight k n i =
        partitionWeight (k + 1) n i + partitionWeight k (n - (k + 1)) i := by
      rw [partitionWeight, if_neg hkn]
    have hindex : k + 1 + (n - (k + 1)) = n := by omega
    calc
      T k n p = T (k + 1) n p + T k (n - (k + 1)) p := by
        simpa only [hindex] using peel k (n - (k + 1)) p hp
      _ = (∑ i ∈ Finset.range bound, partitionWeight (k + 1) n i * T i i p) +
          ∑ i ∈ Finset.range bound, partitionWeight k (n - (k + 1)) i * T i i p := by
        rw [layer_eq_sum_partitionWeight_range peel stable p hp bound (k + 1) n hb,
          layer_eq_sum_partitionWeight_range peel stable p hp bound k (n - (k + 1)) (by omega)]
      _ = ∑ i ∈ Finset.range bound, partitionWeight k n i * T i i p := by
        simp only [weight, add_mul, Finset.sum_add_distrib]
termination_by (n, n - k)
decreasing_by
  · apply Prod.Lex.right
    omega
  · apply Prod.Lex.left
    omega

/-- The layer recurrence expresses every layer as a sum of diagonal terms with natural weights. -/
theorem layer_eq_sum_partitionWeight {T : ℕ → ℕ → ℕ → ℕ}
    (peel : ∀ k n p, p.Prime →
      T k (k + 1 + n) p = T (k + 1) (k + 1 + n) p + T k n p)
    (stable : ∀ n k, n ≤ k → ∀ p, p.Prime → T k n p = T n n p)
    (k n p : ℕ) (hp : p.Prime) :
    T k n p = ∑ i : Fin (n + 1), partitionWeight k n i.val * T i.val i.val p := by
  rw [Fin.sum_univ_eq_sum_range (fun i => partitionWeight k n i * T i i p)]
  exact layer_eq_sum_partitionWeight_range peel stable p hp (n + 1) k n (Nat.lt_succ_self n)

/-- The initial layer has weights independent of the prime, with final coefficient one. -/
theorem exists_partition_weights {T : ℕ → ℕ → ℕ → ℕ}
    (peel : ∀ k n p, p.Prime →
      T k (k + 1 + n) p = T (k + 1) (k + 1 + n) p + T k n p)
    (stable : ∀ n k, n ≤ k → ∀ p, p.Prime → T k n p = T n n p)
    (n : ℕ) : ∃ w : Fin (n + 1) → ℕ, w (Fin.last n) = 1 ∧
      ∀ p, p.Prime → T 0 n p = ∑ i, w i * T i.val i.val p :=
  ⟨fun i => partitionWeight 0 n i.val, partitionWeight_self 0 n,
    layer_eq_sum_partitionWeight peel stable 0 n⟩

end OMA.S_higman_porc_conjecture

namespace OMA.S_higman_porc_conjecture

noncomputable def factorCount (k n p : ℕ) := HigmanPeel.count Classes.size (Classes.cyclicClass p) p k n

theorem factorCount_zero (n p : ℕ) : factorCount 0 n p = groupCount (p^n) :=
  (HigmanPeel.count_zero ..).trans (Classes.card_fiber _)

theorem factorCount_succ (k n p : ℕ) (hp : p.Prime) :
    factorCount k (k+1+n) p = factorCount (k+1) (k+1+n) p + factorCount k n p :=
  HigmanPeel.count_succ _ _ hp.pos (Classes.size_cyclicClass hp)
    (fun j _ _ ↦ Classes.cyclicClass_dvd_mul hp j) (fun {_ _} h ↦ Classes.cyclicClass_not_dvd hp h)
    (fun _ ↦ Classes.mul_left_injective _) k n

theorem factorCount_stable (n k : ℕ) (hn : n ≤ k) (p : ℕ) (hp : p.Prime) :
    factorCount k n p = factorCount n n p :=
  HigmanPeel.count_stable _ _ hp.one_lt (Classes.size_cyclicClass hp) hn

theorem groupCount_expansion (n : ℕ) : ∃ w : Fin (n+1) → ℕ, w (Fin.last n) = 1 ∧
    ∀ p, p.Prime → groupCount (p^n) = ∑ i, w i * factorCount i.val i.val p := by
  obtain ⟨w,h1,hw⟩ := exists_partition_weights factorCount_succ factorCount_stable n
  exact ⟨w,h1,fun p hp ↦ (factorCount_zero n p).symm.trans (hw p hp)⟩

end OMA.S_higman_porc_conjecture

namespace OMA.S_higman_porc_conjecture

/-- The number of group classes of order `p ^ n` without a nontrivial central cyclic factor. -/
noncomputable def pureCount (p n : ℕ) : ℕ :=
  Nat.card {q : Quotient (groupIso (p ^ n)) //
    letI : Group (Fin (p ^ n)) := q.out
    ∀ j < n, ¬ CentralFactor (Multiplicative (ZMod (p ^ (j + 1)))) (Fin (p ^ n))}

theorem pureCount_eq_layer {p : ℕ} (hp : p.Prime) (n : ℕ) :
    pureCount p n = Nat.card (HigmanPeel.Layer Classes.size (Classes.cyclicClass p) p n n) := by
  apply Nat.card_congr
  refine ((Classes.fiberEquiv (p ^ n)).symm.subtypeEquiv ?_).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter _ (HigmanPeel.Avoid (Classes.cyclicClass p) n))
  intro q
  let : Group (Fin (p ^ n)) := q.out
  have hq : ((Classes.fiberEquiv (p ^ n)).symm q).val = Classes.ofGroup (Fin (p ^ n)) := by
    simpa only [Quotient.out_eq] using Classes.fiberEquiv_symm_mk_val (p ^ n) q.out
  change (∀ j < n, ¬ CentralFactor (Multiplicative (ZMod (p ^ (j + 1)))) (Fin (p ^ n))) ↔
    HigmanPeel.Avoid (Classes.cyclicClass p) n ((Classes.fiberEquiv (p ^ n)).symm q).val
  rw [hq]
  exact forall_congr' fun j => forall_congr' fun _ =>
    (Classes.cyclicClass_dvd_ofGroup_iff hp j (Fin (p ^ n))).not.symm

end OMA.S_higman_porc_conjecture

open OMA.S_higman_porc_conjecture

theorem OMA.solution : OMA.R_higman_porc_conjecture_R1.H2 := by
  intro n
  obtain ⟨w,h1,h⟩ := groupCount_expansion n
  refine ⟨w,h1,fun p hp ↦ (h p hp).trans ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (w i * ·) (pureCount_eq_layer hp i.val).symm

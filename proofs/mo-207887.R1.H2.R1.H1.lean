import OMAReductions.R_mo_207887_R1_H2_R1

/-!
# Descent from profinite to free metabelian word solutions

For a positive-degree one-variable equation with two coefficients, a solution
in the free profinite group yields a solution in the discrete free metabelian
quotient. Fix the abelianization by finite congruences. On this coset the
word acts affinely on the derived group, a module over the integral group
ring of the abelianization. Every failure of this linear equation survives
in a finite quotient, contradicting the profinite solution.

Credit: @shalunov
-/

section
open OMA.S_mo_207887 OMA.R_mo_207887_R1
open scoped IsMulCommutative commutatorElement

namespace WordMetabelian
noncomputable section

private abbrev F := FreeGroup (Fin 2)
private abbrev a : F := .of 0
private abbrev b : F := .of 1
private abbrev G := F ⧸ derivedSeries F 2
private abbrev π : F →* G := QuotientGroup.mk' _

def ab2 : F →* (Fin 2 → Multiplicative ℤ) :=
  FreeGroup.lift fun j i => if i = j then .ofAdd 1 else 1

private theorem affine (w : FreeGroup (Fin 3)) (t : F) (i : Fin 2) :
    (ab2 (eval w a b t) i).toAdd = (ab2 (eval w a b 1) i).toAdd +
      (eval w (1 : Multiplicative ℤ) 1 (.ofAdd 1)).toAdd * (ab2 t i).toAdd := by
  induction w using FreeGroup.induction_on with
  | C1 => simp [eval]
  | of j => fin_cases j <;> simp [eval]
  | inv_of j => fin_cases j <;> simp [eval]
  | mul x y hx hy => simp only [eval, map_mul, Pi.mul_apply, toAdd_mul] at *; rw [hx, hy]; ring

/-- A positive-degree equation soluble in every finite group admits a fixed
abelianization for its solutions in all two-generated finite images. -/
theorem fixed_coset (w : FreeGroup (Fin 3))
    (pos : 0 < (eval w (1 : Multiplicative ℤ) 1 (.ofAdd 1)).toAdd)
    (loc : ∀ (K : Type) [Group K] [Finite K], ∀ a b : K, ∃ z : K, eval w a b z = 1) :
    ∃ s : F, ab2 (eval w a b s) = 1 ∧
      ∀ (K : Type) [Group K] [Finite K] (f : F →* K), ∃ t, ab2 t = ab2 s ∧ f (eval w a b t) = 1 := by
  have key (K : Type) [Group K] [Finite K] (f : F →* K) :
      ∃ t, ab2 (eval w a b t) = 1 ∧ f (eval w a b t) = 1 := by
    have : NeZero ((eval w (1 : Multiplicative ℤ) 1 (.ofAdd 1)).toAdd.natAbs * Nat.card K) :=
      ⟨mul_ne_zero (by omega) Nat.card_pos.ne'⟩
    let g := f.prod ((MonoidHom.compLeft (Int.castAddHom (ZMod
      ((eval w (1 : Multiplicative ℤ) 1 (.ofAdd 1)).toAdd.natAbs * Nat.card K))).toMultiplicative _).comp ab2)
    obtain ⟨z, hz⟩ := loc g.range (g.rangeRestrict a) (g.rangeRestrict b)
    obtain ⟨t, rfl⟩ := g.rangeRestrict_surjective z
    have ht : g (eval w a b t) = 1 := congrArg Subtype.val ((natural_eval ..).trans hz)
    choose q hq using fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congr_fun (congrArg Prod.snd ht) i)
    refine ⟨t * (a ^ (-q 0) * b ^ (-q 1)) ^ Nat.card K, funext fun i => Multiplicative.toAdd.injective ?_, ?_⟩
    · have := hq i
      rw [affine] at this ⊢
      rw [Nat.cast_mul, Int.natCast_natAbs, abs_of_pos pos] at this
      fin_cases i <;> simp [ab2] at this ⊢ <;> linear_combination this
    · rw [natural_eval, map_mul, map_pow, pow_card_eq_one', mul_one, ← natural_eval]
      exact congrArg Prod.fst ht
  obtain ⟨s, hs, -⟩ := key Unit 1
  refine ⟨s, hs, fun K _ _ f => ?_⟩
  obtain ⟨t, ht, hf⟩ := key K f
  refine ⟨t, funext fun i => Multiplicative.toAdd.injective (mul_left_cancel₀ pos.ne' ?_), hf⟩
  have h1 := affine w t i
  have h2 := affine w s i
  simp only [ht, hs] at h1 h2
  linarith

instance : IsMulCommutative (commutator G) :=
  (commutator_eq_bot_iff _).1 <| (Subgroup.map_eq_bot_iff_of_injective _ (Subgroup.subtype_injective _)).1 <|
    (Subgroup.map_subtype_commutator _).trans <| (map_derivedSeries_eq
      (QuotientGroup.mk'_surjective (derivedSeries F 2)) 2).symm.trans (QuotientGroup.map_mk'_self _)

/-- The exponent sums identify precisely the commutator subgroup. -/
theorem ab2_ker : ab2.ker = commutator F := by
  refine le_antisymm ?_ (Abelianization.commutator_subset_ker ab2)
  rw [← Abelianization.ker_of, ← (FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp [ab2] :
    ({ toFun v := Abelianization.of a ^ (v 0).toAdd * Abelianization.of b ^ (v 1).toAdd
       map_one' := by simp
       map_mul' _ _ := by simp [zpow_add, mul_mul_mul_comm] } :
      (Fin 2 → Multiplicative ℤ) →* Abelianization F).comp ab2 = Abelianization.of)]
  rw [← MonoidHom.comap_ker]
  exact ab2.ker_le_comap _

private abbrev χ : G →* (Fin 2 → Multiplicative ℤ) :=
  QuotientGroup.lift _ ab2 ((derivedSeries_antitone F one_le_two).trans
    (Abelianization.commutator_subset_ker _))

theorem hχ : χ.ker = commutator G := by
  rw [QuotientGroup.ker_lift, ab2_ker, map_commutator_eq, QuotientGroup.range_mk']; rfl

/-- Every element outside a submodule of a finite module over a finitely generated commutative
ring survives in a finite module quotient containing the submodule. -/
theorem separate_submodule {R M : Type*} [CommRing R] [Algebra.FiniteType ℤ R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (L : Submodule R M) (x : M) (hx : x ∉ L) :
    ∃ N : Submodule R M, L ≤ N ∧ x ∉ N ∧ Finite (M ⧸ N) := by
  have := Algebra.FiniteType.isNoetherianRing ℤ R
  obtain ⟨p, hmax, hap⟩ := Ideal.exists_le_maximal ((⊥ : Submodule R (M ⧸ L)).colon {L.mkQ x})
    fun h => hx <| by simpa [Submodule.mem_colon_singleton] using h.ge (Submodule.mem_top (x := (1 : R)))
  obtain ⟨n, hn⟩ : ∃ n : ℕ, L.mkQ x ∉ p ^ n • (⊤ : Submodule R (M ⧸ L)) := by
    by_contra! h
    obtain ⟨r, hr⟩ := (p.mem_iInf_smul_pow_eq_bot_iff _).1 (Submodule.mem_iInf _ |>.2 h)
    exact p.one_notMem (by simpa using p.add_mem (hap (show 1 - (r : R) ∈ _ by
      simpa [Submodule.mem_colon_singleton, sub_smul, sub_eq_zero] using hr.symm)) r.2)
  have : Finite (R ⧸ p) := by
    let := Ideal.Quotient.field p
    have : IsJacobsonRing ℤ := isJacobsonRing_iff_prime_eq.2 fun (P : Ideal ℤ) hP => if h : P = ⊥ then
      h ▸ bot_unique fun x hx => by
        have := Int.isUnit_iff.1 (Ideal.mem_jacobson_bot.1 hx 1)
        have := Int.isUnit_iff.1 (Ideal.mem_jacobson_bot.1 hx (-1))
        simp; omega
      else have := hP.isMaximal h; Ideal.jacobson_eq_self_of_isMaximal
    have := finite_of_finite_type_of_isJacobsonRing ℤ (R ⧸ p)
    let I : Ideal (R ⧸ p) := ⊥
    have : Finite (ℤ ⧸ I.under ℤ) := Ring.HasFiniteQuotients.finiteQuotient
      (Ring.ne_bot_of_isMaximal_of_not_isField (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal I)
        Int.not_isField)
    have := Module.Finite.of_restrictScalars_finite ℤ (ℤ ⧸ I.under ℤ) ((R ⧸ p) ⧸ I)
    have := Module.finite_of_finite (ℤ ⧸ I.under ℤ) (M := (R ⧸ p) ⧸ I)
    exact .of_equiv _ (RingEquiv.quotientBot _).toEquiv
  have : Finite (R ⧸ p ^ n) := p.finite_quotient_pow (IsNoetherian.noetherian _) n
  have := Submodule.finite_quotient_smul (I := p ^ n) (N := (⊤ : Submodule R (M ⧸ L)))
    (IsNoetherian.noetherian _)
  let f := (p ^ n • ⊤ : Submodule R (M ⧸ L)).mkQ.comp L.mkQ
  exact ⟨LinearMap.ker f, fun y hy => by simp [f, (Submodule.Quotient.mk_eq_zero L).2 hy],
    fun h => hn ((Submodule.Quotient.mk_eq_zero _).1 h),
    .of_injective f.quotKerEquivRange f.quotKerEquivRange.injective⟩

/-- Conjugation on the derived group of a metabelian group factors through its abelianization. -/
def conjugationRep : Representation ℤ (Abelianization G) (Additive (commutator G)) :=
  letI : MulDistribMulAction (Abelianization G) (commutator G) := .compHom _ (QuotientGroup.lift _
    (MulAut.conjNormal (H := commutator G)) fun g hg => MulEquiv.ext fun m => Subtype.ext <|
      mul_inv_eq_iff_eq_mul.2 (congrArg Subtype.val (mul_comm' (⟨g, hg⟩ : commutator G) m)))
  .ofMulDistribMulAction _ _

private abbrev V := conjugationRep.asModule
private abbrev R := MonoidAlgebra ℤ (Abelianization G)

/-- Regard an element of the derived subgroup as an element of its conjugation module. -/
def asVector (c : commutator G) : V := conjugationRep.asModuleEquiv.symm (.ofMul c)

/-- Embed the derived module back into the ambient group. -/
def fromVector (v : V) : G := (conjugationRep.asModuleEquiv v).toMul.1

@[simp] theorem fromVector_asVector (c : commutator G) : fromVector (asVector c) = c := rfl

@[simp] theorem fromVector_zero : fromVector 0 = 1 := rfl

@[simp] theorem fromVector_add (u v : V) : fromVector (u + v) = fromVector u * fromVector v := rfl

@[simp] theorem fromVector_neg (u : V) : fromVector (-u) = (fromVector u)⁻¹ := rfl

theorem vector_conj (g : G) (c : commutator G) :
    asVector (MulAut.conjNormal g c) = MonoidAlgebra.of ℤ _ (Abelianization.of g) • asVector c :=
  conjugationRep.asModuleEquiv_symm_map_rho (Abelianization.of g) (.ofMul c)

theorem fromVector_action (g : G) (u : V) :
    fromVector (MonoidAlgebra.of ℤ _ (Abelianization.of g) • u) = g * fromVector u * g⁻¹ :=
  congrArg fromVector (vector_conj g (conjugationRep.asModuleEquiv u).toMul).symm

/-- Deducing a normal subgroup from a conjugation-stable subgroup. -/
def fromSubmodule (L : Submodule R V) : Subgroup G where
  carrier := {g | ∃ c : commutator G, c.1 = g ∧ asVector c ∈ L}
  one_mem' := ⟨1, rfl, L.zero_mem⟩
  mul_mem' := fun ⟨c, hc, h⟩ ⟨d, hd, k⟩ => ⟨c * d, hc ▸ hd ▸ rfl, L.add_mem h k⟩
  inv_mem' := fun ⟨c, hc, h⟩ => ⟨c⁻¹, hc ▸ rfl, L.neg_mem h⟩

instance (L : Submodule R V) : (fromSubmodule L).Normal :=
  ⟨fun _ ⟨c, hc, h⟩ g => ⟨MulAut.conjNormal g c, hc ▸ rfl,
    vector_conj g c ▸ L.smul_mem _ h⟩⟩

theorem fromSubmodule_iff (L : Submodule R V) (c : commutator G) :
    c.1 ∈ fromSubmodule L ↔ asVector c ∈ L :=
  ⟨fun ⟨_, hd, h⟩ => Subtype.ext hd ▸ h, fun h => ⟨c, rfl, h⟩⟩

theorem conjugationModule_finite : Module.Finite R V := by
  let c : commutator G := ⟨⁅π a, π b⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _)
    (Subgroup.mem_top _)⟩
  let N := fromSubmodule (.span R {asVector c})
  let ρ := (QuotientGroup.mk' N).comp π
  have eq : ρ a * ρ b = ρ b * ρ a := commutatorElement_eq_one_iff_mul_comm.1
    ((QuotientGroup.eq_one_iff _).2 ((fromSubmodule_iff _ c).2 (Submodule.mem_span_singleton_self _)))
  have := Subgroup.isMulCommutative_closure (k := Set.range (ρ ∘ FreeGroup.of)) (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; fin_cases i <;> fin_cases j <;> first | rfl | exact eq | exact eq.symm)
  have gc : Subgroup.closure (Set.range (ρ ∘ FreeGroup.of)) = ⊤ := by
    rw [Set.range_comp, ← MonoidHom.map_closure, FreeGroup.closure_range_of, ← MonoidHom.range_eq_map,
      MonoidHom.range_eq_top]
    exact (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)
  have total : commutator G ≤ N := Subgroup.Normal.quotient_commutative_iff_commutator_le.1
    (isMulCommutative_iff.2 fun x y => congrArg Subtype.val (mul_comm'
      (⟨x, gc ▸ Subgroup.mem_top x⟩ : Subgroup.closure _) ⟨y, gc ▸ Subgroup.mem_top y⟩))
  exact ⟨⟨{asVector c}, top_unique fun v _ => by
    simpa [asVector] using (fromSubmodule_iff _ _).1 (total (conjugationRep.asModuleEquiv v).toMul.2)⟩⟩

/-- On any fixed abelianization coset, the error in a one-variable word is multiplication
by a single group-ring scalar on the derived module. -/
theorem word_scalar (s : G) (w : FreeGroup (Fin 3)) : ∃ P : R, ∀ u : V,
    FreeGroup.lift ![π a, π b, fromVector u * s] w = fromVector (P • u) * FreeGroup.lift ![π a, π b, s] w := by
  let ev := fun t : G => FreeGroup.lift ![π a, π b, t]
  have generator (i : Fin 3) : ∃ P : R, ∀ u : V,
      ev (fromVector u * s) (.of i) = fromVector (P • u) * ev s (.of i) :=
    ⟨if i = 2 then 1 else 0, fun u => by fin_cases i <;> simp [ev] <;> exact (one_mul _).symm⟩
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨0, fun u => by simp⟩
  | of x => exact generator x
  | inv_of x =>
    obtain ⟨P, hp⟩ := generator x
    refine ⟨-(MonoidAlgebra.of ℤ _ (Abelianization.of (ev s (.of x))⁻¹) * P), fun u => ?_⟩
    change ev _ (FreeGroup.of x)⁻¹ = _ * ev s (FreeGroup.of x)⁻¹
    rw [map_inv (ev _), map_inv (ev s), hp, neg_smul, mul_smul, fromVector_neg, fromVector_action]
    group
  | mul v w hv hw =>
    obtain ⟨P, hp⟩ := hv
    obtain ⟨Q, hq⟩ := hw
    refine ⟨P + MonoidAlgebra.of ℤ _ (Abelianization.of (ev s v)) * Q, fun u => ?_⟩
    rw [map_mul, map_mul, hp, hq, add_smul, mul_smul, fromVector_add, fromVector_action]
    dsimp [ev]
    group

/-- A finite subgroup which is the kernel of a homomorphism from a finitely
generated group to a torsion-free abelian group embeds in a finite quotient. -/
theorem finite_kernel_separate {H A : Type} [Group H] [Group.FG H] [CommGroup A]
    [IsMulTorsionFree A] (χ : H →* A) [Finite χ.ker] (c : H) (hc : c ≠ 1) (hk : χ c = 1) :
    ∃ (K : Type) (_ : Group K) (_ : Finite K) (f : H →* K), f c ≠ 1 := by
  have : Finite (commutatorSet H) := ((Set.toFinite (χ.ker : Set H)).subset (by
    rintro _ ⟨x, y, rfl⟩
    exact Abelianization.commutator_subset_ker χ (Subgroup.commutator_mem_commutator
      (Subgroup.mem_top x) (Subgroup.mem_top y)))).to_subtype
  have hN : Nat.card χ.ker ≠ 0 := Nat.card_pos.ne'
  have := Subgroup.finiteIndex_range_powMonoidHom_of_fg (Subgroup.center H) hN
  let V := (powMonoidHom (α := Subgroup.center H) (Nat.card χ.ker)).range.map (Subgroup.center H).subtype
  have : V.FiniteIndex := ⟨by
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩
  refine ⟨H ⧸ V.normalCore, inferInstance, inferInstance, QuotientGroup.mk' V.normalCore, fun h => ?_⟩
  obtain ⟨_, ⟨y, rfl⟩, e⟩ := V.normalCore_le ((QuotientGroup.eq_one_iff c).1 h)
  have : χ y = 1 := (pow_eq_one_iff_left hN).1 ((map_pow χ (y : H) _).symm.trans ((congrArg χ e).trans hk))
  exact hc (e.symm.trans (congrArg Subtype.val (pow_card_eq_one' (x := (⟨y, this⟩ : χ.ker)))))

theorem finite_image_from_derived (S : Submodule R V) [Finite (V ⧸ S)] :
    Finite ((commutator G).map (QuotientGroup.mk' (fromSubmodule S))) := by
  let f : commutator G →* Multiplicative (V ⧸ S) :=
    { toFun c := .ofAdd (S.mkQ (asVector c))
      map_one' := map_zero S.mkQ
      map_mul' c d := map_add S.mkQ (asVector c) (asVector d) }
  exact .of_surjective (QuotientGroup.lift f.ker ((QuotientGroup.mk' _).subgroupMap _) fun c h =>
    Subtype.ext <| (QuotientGroup.eq_one_iff _).2 <| (fromSubmodule_iff S c).2 <|
      (Submodule.Quotient.mk_eq_zero S (x := asVector c)).1 h)
    fun ⟨_, c, hc, e⟩ => ⟨QuotientGroup.mk ⟨c, hc⟩, Subtype.ext e⟩

/-- Every coset disjoint from the image of a scalar on the derived module can be separated by a
finite group quotient. -/
theorem separate_derived_coset (P : R) (c : commutator G)
    (hc : ¬∃ v, P • v = asVector c) :
    ∃ (K : Type) (_ : Group K) (_ : Finite K) (f : G →* K),
      f c ≠ 1 ∧ ∀ v, f (fromVector (P • v)) = 1 := by
  have := conjugationModule_finite
  have : Group.FG (Abelianization G) :=
    Group.fg_of_surjective (f := Abelianization.of) (QuotientGroup.mk'_surjective _)
  have : @Algebra.FiniteType ℤ R _ _ (Ring.toIntAlgebra _) := by
    convert! (MonoidAlgebra.finiteType_of_fg (R := ℤ) (M := Abelianization G)) using 1
  obtain ⟨S, incl, outside, hfin⟩ := separate_submodule (LinearMap.lsmul R V P).range _ hc
  let q := QuotientGroup.mk' (fromSubmodule S)
  let ψ := QuotientGroup.lift (fromSubmodule S) χ fun _ ⟨t, e, _⟩ => e ▸ hχ.ge t.2
  have : Finite ψ.ker := by rw [QuotientGroup.ker_lift, hχ]; exact finite_image_from_derived S
  obtain ⟨K, _, _, f, hf⟩ := finite_kernel_separate ψ (q c)
    (fun h => outside ((fromSubmodule_iff S c).1 ((QuotientGroup.eq_one_iff _).1 h))) (hχ.ge c.2)
  exact ⟨K, ‹_›, ‹_›, f.comp q, hf, fun v => (congrArg f ((QuotientGroup.eq_one_iff _).2
    ((fromSubmodule_iff S _).2 (incl ⟨v, rfl⟩)))).trans f.map_one⟩

end
end WordMetabelian

theorem OMA.solution : OMA.R_mo_207887_R1_H2_R1.H1 := by
  intro w pos hprof
  obtain ⟨s, hs, localRoot⟩ := WordMetabelian.fixed_coset w pos ((WordProfinite.free_pair w).2 hprof)
  have hz : eval w (WordMetabelian.π WordMetabelian.a) (WordMetabelian.π WordMetabelian.b)
      (WordMetabelian.π s) ∈ commutator WordMetabelian.G :=
    WordMetabelian.hχ ▸ natural_eval WordMetabelian.π w _ _ s ▸ hs
  obtain ⟨P, lin⟩ := WordMetabelian.word_scalar (WordMetabelian.π s) w
  have inL : ∃ v, P • v = WordMetabelian.asVector ⟨_, hz⟩ := by
    by_contra h
    obtain ⟨K, _, _, f, hc, hL⟩ := WordMetabelian.separate_derived_coset _ _ h
    obtain ⟨t, hts, good⟩ := localRoot K (f.comp WordMetabelian.π)
    have hd : WordMetabelian.π t * (WordMetabelian.π s)⁻¹ ∈ commutator WordMetabelian.G :=
      WordMetabelian.hχ ▸ by rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]; exact hts
    have := congrArg f (lin (WordMetabelian.asVector ⟨_, hd⟩))
    rw [WordMetabelian.fromVector_asVector, inv_mul_cancel_right, map_mul, hL, one_mul] at this
    exact hc (this.symm.trans ((congrArg f (natural_eval WordMetabelian.π w _ _ t)).symm.trans good))
  obtain ⟨v, hv⟩ := inL
  obtain ⟨t, ht⟩ := QuotientGroup.mk'_surjective _ (WordMetabelian.fromVector (-v) * WordMetabelian.π s)
  refine ⟨t, ?_⟩
  rw [eval, ht, lin, smul_neg, hv, WordMetabelian.fromVector_neg,
    WordMetabelian.fromVector_asVector]
  exact inv_mul_cancel _

end

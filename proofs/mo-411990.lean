import OMAStatements.S_mo_411990

open OMA.S_mo_411990
open scoped Padic
open Polynomial

noncomputable section

namespace Counterexample411990

theorem coefficient_rank : Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) = 2 := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  rw [Module.finrank_prod, Module.finrank_self]

/-- The universal property of the maximal elementary abelian quotient of
the free pro-2 group on two generators. -/
theorem coefficient_free (M : Type) [AddCommGroup M] [Module (ZMod 2) M] (a b : M) :
    ∃! f : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] M, f (1, 0) = a ∧ f (0, 1) = b := by
  let f := (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)).smulRight a +
    (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)).smulRight b
  refine ⟨f, by simp [f], ?_⟩
  intro g hg
  apply LinearMap.ext
  rintro ⟨u, v⟩
  have hz : (u, v) = u • (1, 0) + v • (0, 1) := by ext <;> simp
  rw [hz, map_add, map_smul, map_smul, hg.1, hg.2]
  simp [f]

theorem trivial_base_action : Subsingleton (ℚ ≃ₐ[ℚ] ℚ) :=
  ⟨fun σ τ => AlgEquiv.ext fun a => (σ.commutes a).trans (τ.commutes a).symm⟩

theorem rational_has_mu_two : (-1 : ℚ) ^ 2 = 1 ∧ (-1 : ℚ) ≠ 1 := by norm_num

theorem localization_open (v : Place) (x : H1 ℚ) :
    IsOpen ((localization v x.1).ker : Set (AG v.localField)) :=
  x.2.preimage (restrictGalContinuous v.embedding).continuous_toFun

private def flip : C₂ := Multiplicative.ofAdd 1

private theorem flip_ne_one : flip ≠ 1 := by decide

private theorem flip_mul_flip : flip * flip = 1 := by decide

private theorem binary (a : C₂) : a = 1 ∨ a = flip := by
  have h : ∀ n : Fin 2, (ZMod.finEquiv 2 n : ZMod 2) = 0 ∨
      (ZMod.finEquiv 2 n : ZMod 2) = 1 := by decide
  change Multiplicative.toAdd a = 0 ∨ Multiplicative.toAdd a = 1
  simpa only [RingEquiv.apply_symm_apply] using h ((ZMod.finEquiv 2).symm (Multiplicative.toAdd a))

private def root {F : Type} [Field F] (a : F) : AlgebraicClosure F :=
  (IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) a) (by decide : 0 < 2)).choose

private theorem root_sq {F : Type} [Field F] (a : F) :
    root a ^ 2 = algebraMap F (AlgebraicClosure F) a :=
  (IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) a) (by decide : 0 < 2)).choose_spec

private theorem root_sign {F : Type} [Field F] {r s : F} (h : r ^ 2 = s ^ 2) :
    r = s ∨ r = -s := by
  have hz : (r - s) * (r + s) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hz with h₁ | h₂
  · exact Or.inl (sub_eq_zero.mp h₁)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h₂)

private theorem image_sign {F : Type} [Field F] (a : F) (σ : AG F) :
    σ (root a) = root a ∨ σ (root a) = -root a :=
  root_sign (by rw [← map_pow, root_sq, σ.commutes])

/-- The Kummer character of a single square root. -/
private def quad {F : Type} [Field F] (a : F) : AG F →* C₂ := by
  classical
  refine { toFun := fun σ => if σ (root a) = root a then 1 else flip
           map_one' := by simp
           map_mul' := ?_ }
  intro σ τ
  change (if σ (τ (root a)) = root a then 1 else flip) =
    (if σ (root a) = root a then 1 else flip) * (if τ (root a) = root a then 1 else flip)
  by_cases hs : σ (root a) = root a <;> by_cases ht : τ (root a) = root a
  · simp [hs, ht]
  · have ht' := (image_sign a τ).resolve_left ht
    have hn : -root a ≠ root a := fun h => ht (ht'.trans h)
    simp [ht', hs, hn]
  · simp [hs, ht]
  · have hs' := (image_sign a σ).resolve_left hs
    have ht' := (image_sign a τ).resolve_left ht
    have hn : -root a ≠ root a := fun h => ht (ht'.trans h)
    simp [ht', hs', hn, flip_mul_flip]

private theorem quad_one {F : Type} [Field F] (a : F) (σ : AG F) :
    quad a σ = 1 ↔ σ (root a) = root a := by
  classical
  change (if _ then _ else flip) = 1 ↔ _
  split <;> simp_all [flip_ne_one]

private theorem quad_trivial {F : Type} [Field F] [CharZero F] (a : F) :
    quad a = 1 ↔ IsSquare a := by
  constructor
  · intro h
    have hf : ∀ σ : AG F, σ (root a) = root a := fun σ =>
      (quad_one a σ).mp (by rw [h]; rfl)
    obtain ⟨b, hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr hf
    exact ⟨b, (algebraMap F (AlgebraicClosure F)).injective (by
      rw [map_mul, ← sq, hb, root_sq]) |>.symm⟩
  · rintro ⟨b, hb⟩
    have hr : root a = algebraMap F (AlgebraicClosure F) b ∨
        root a = -algebraMap F (AlgebraicClosure F) b :=
      root_sign (by rw [root_sq, hb, ← map_pow, sq])
    ext σ
    change quad a σ = 1
    exact (quad_one a σ).mpr (by rcases hr with h | h <;> simp [h])

private def pairQuad {F : Type} [Field F] (a b : F) : AG F →* E :=
  (quad a).prod (quad b)

private theorem pair_open {F : Type} [Field F] (a b : F) :
    IsOpen ((pairQuad a b).ker : Set (AG F)) := by
  convert (stabilizer_isOpen_of_isIntegral (K := F) (root a)).inter
    (stabilizer_isOpen_of_isIntegral (K := F) (root b)) using 1
  ext σ
  change (quad a σ, quad b σ) = (1, 1) ↔
    σ (root a) = root a ∧ σ (root b) = root b
  simp only [Prod.mk.injEq, quad_one]

private def global (a b : ℚ) : H1 ℚ := ⟨pairQuad a b, pair_open a b⟩

private theorem quad_restrict {F L : Type} [Field F] [Field L] (i : F →+* L) (a : F) :
    (quad a).comp (restrictGal i) = quad (i a) := by
  letI : Algebra F L := i.toAlgebra
  let j : AlgebraicClosure F →ₐ[F] AlgebraicClosure L := IsAlgClosed.lift
  letI : Algebra (AlgebraicClosure F) (AlgebraicClosure L) := j.toAlgebra
  have hj : j (root a) ^ 2 = root (i a) ^ 2 := by
    rw [← map_pow, root_sq, root_sq, j.commutes, IsScalarTower.algebraMap_apply F L]
    rfl
  have hh := root_sign hj
  ext σ
  change quad a (restrictGal i σ) = quad (i a) σ
  classical
  change (if restrictGal i σ (root a) = root a then 1 else flip) =
    (if σ (root (i a)) = root (i a) then 1 else flip)
  congr 1
  apply propext
  have hcomm : σ (j (root a)) = j (restrictGal i σ (root a)) :=
    (AlgEquiv.restrictNormal_commutes (σ.restrictScalars F) (AlgebraicClosure F) (root a)).symm
  rw [← j.injective.eq_iff]
  change j (restrictGal i σ (root a)) = j (root a) ↔ _
  rw [← hcomm]
  rcases hh with h | h <;> simp [h]

private theorem local_pair (v : Place) (a b : ℚ) :
    localization v (global a b).1 = pairQuad (v.embedding a) (v.embedding b) := by
  apply MonoidHom.ext
  intro σ
  exact Prod.ext (DFunLike.congr_fun (quad_restrict v.embedding a) σ)
    (DFunLike.congr_fun (quad_restrict v.embedding b) σ)

private theorem cyclic_of_range {F : Type} [Field F] [CharZero F] (f : AG F →* E)
    (hf : IsOpen (f.ker : Set (AG F))) [IsCyclic f.range] : Cyclic F f := by
  let H : ClosedSubgroup (AG F) := ⟨f.ker, f.ker.isClosed_of_isOpen hf⟩
  letI : H.Normal := inferInstanceAs f.ker.Normal
  let L := IntermediateField.fixedField H.1
  have hL : L.fixingSubgroup = f.ker := InfiniteGalois.fixingSubgroup_fixedField H
  have hfin := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois L).mp
    (by rw [hL]; exact ⟨hf, inferInstance⟩)
  let e := (QuotientGroup.quotientKerEquivRange f).symm.trans (InfiniteGalois.normalAutEquivQuotient H)
  exact ⟨L, hfin.1, hfin.2, isCyclic_of_surjective e.toMonoidHom e.surjective, hL.le⟩

private theorem range_of_cyclic {F : Type} [Field F] [CharZero F] (f : AG F →* E)
    (hf : Cyclic F f) : IsCyclic f.range := by
  obtain ⟨L, fin, gal, cycl, hL⟩ := hf
  let H : ClosedSubgroup (AG F) :=
    ⟨L.fixingSubgroup, InfiniteGalois.fixingSubgroup_isClosed L⟩
  letI : H.Normal := inferInstanceAs L.fixingSubgroup.Normal
  let e : AG F ⧸ H.1 ≃* (L ≃ₐ[F] L) :=
    (InfiniteGalois.normalAutEquivQuotient H).trans
      (by rw [InfiniteGalois.fixedField_fixingSubgroup])
  let g := QuotientGroup.lift H.1 f.rangeRestrict (by simpa using hL)
  exact isCyclic_of_surjective (g.comp e.symm.toMonoidHom) <|
    (by
      intro c
      obtain ⟨σ, rfl⟩ := f.rangeRestrict_surjective c
      exact ⟨e (QuotientGroup.mk σ), by simp [g]⟩)

private theorem cyclic_if_line {F : Type} [Field F] [CharZero F] {a b : F}
    (h : quad a = 1 ∨ quad b = 1 ∨ quad a = quad b) : Cyclic F (pairQuad a b) := by
  haveI : IsCyclic C₂ := inferInstanceAs (IsCyclic (Multiplicative (ZMod 2)))
  let f := pairQuad a b
  have hc : IsCyclic f.range := by
    rcases h with h | h | h
    · apply isCyclic_of_injective ((MonoidHom.snd C₂ C₂).comp f.range.subtype)
      rintro ⟨u, σ, rfl⟩ ⟨v, τ, rfl⟩ hs
      exact Subtype.ext (Prod.ext (by change quad a σ = quad a τ; simp [h]) hs)
    · apply isCyclic_of_injective ((MonoidHom.fst C₂ C₂).comp f.range.subtype)
      rintro ⟨u, σ, rfl⟩ ⟨v, τ, rfl⟩ hs
      exact Subtype.ext (Prod.ext hs (by change quad b σ = quad b τ; simp [h]))
    · apply isCyclic_of_injective ((MonoidHom.fst C₂ C₂).comp f.range.subtype)
      rintro ⟨u, σ, rfl⟩ ⟨v, τ, rfl⟩ hs
      change quad a σ = quad a τ at hs
      exact Subtype.ext (Prod.ext hs (by change quad b σ = quad b τ; simpa [h] using hs))
  exact cyclic_of_range f (pair_open a b)

private theorem cyclic_requires_line {F : Type} [Field F] [CharZero F] {a b : F}
    (h : Cyclic F (pairQuad a b)) : quad a = 1 ∨ quad b = 1 ∨ quad a = quad b := by
  let f := pairQuad a b
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (range_of_cyclic f h)
  have hpow (σ : AG F) : ∃ n : ℤ, (g.1 : E) ^ n = f σ := by
    have hm : f.rangeRestrict σ ∈ Subgroup.zpowers g := by rw [hg]; trivial
    obtain ⟨n, hn⟩ := hm
    exact ⟨n, congrArg Subtype.val hn⟩
  rcases binary g.1.1 with h₁ | h₁ <;> rcases binary g.1.2 with h₂ | h₂
  · left; ext σ
    obtain ⟨n, hn⟩ := hpow σ
    simpa [f, pairQuad, h₁] using (congrArg Prod.fst hn).symm
  · left; ext σ
    obtain ⟨n, hn⟩ := hpow σ
    simpa [f, pairQuad, h₁] using (congrArg Prod.fst hn).symm
  · right; left; ext σ
    obtain ⟨n, hn⟩ := hpow σ
    simpa [f, pairQuad, h₂] using (congrArg Prod.snd hn).symm
  · right; right; ext σ
    obtain ⟨n, hn⟩ := hpow σ
    have hfst : flip ^ n = quad a σ := by simpa [f, pairQuad, h₁] using congrArg Prod.fst hn
    have hsnd : flip ^ n = quad b σ := by simpa [f, pairQuad, h₂] using congrArg Prod.snd hn
    exact hfst.symm.trans hsnd

private theorem quad_mul {F : Type} [Field F] [CharZero F] {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) : quad (a * b) = quad a * quad b := by
  have hr : (root a * root b) ^ 2 = root (a * b) ^ 2 := by
    rw [mul_pow, root_sq, root_sq, root_sq, map_mul]
  have hn : root a * root b ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0), root_sq] at hr
    exact mul_ne_zero ha hb ((algebraMap F (AlgebraicClosure F)).injective (by simpa using hr.symm))
  have hneg : -(root a * root b) ≠ root a * root b := by
    intro h
    apply hn
    linear_combination (-1 / 2) * h
  ext σ
  have heq : σ (root (a * b)) = root (a * b) ↔ σ (root a * root b) = root a * root b := by
    rcases root_sign hr with h | h
    · rw [h]
    · rw [h, map_neg, neg_inj]
  classical
  change (if σ (root (a * b)) = root (a * b) then 1 else flip) =
    (if σ (root a) = root a then 1 else flip) * (if σ (root b) = root b then 1 else flip)
  rw [heq, map_mul]
  by_cases hs : σ (root a) = root a <;> by_cases ht : σ (root b) = root b
  · simp [hs, ht]
  · simp only [if_pos hs, if_neg ht, one_mul]
    rw [hs, (image_sign b σ).resolve_left ht, mul_neg, if_neg hneg]
  · simp only [if_neg hs, if_pos ht, mul_one]
    rw [(image_sign a σ).resolve_left hs, ht, neg_mul, if_neg hneg]
  · simp only [if_neg hs, if_neg ht, flip_mul_flip]
    rw [(image_sign a σ).resolve_left hs, (image_sign b σ).resolve_left ht, neg_mul_neg, if_pos rfl]

private theorem pair_mul {F : Type} [Field F] [CharZero F] {a b c : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    pairQuad a b * pairQuad c c = pairQuad (a * c) (b * c) := by
  apply MonoidHom.ext
  intro σ
  exact Prod.ext (DFunLike.congr_fun (quad_mul ha hc) σ).symm
    (DFunLike.congr_fun (quad_mul hb hc) σ).symm

private theorem sq_of_hensel (p : ℕ) [Fact p.Prime] (d t : ℤ)
    (h : ‖((t ^ 2 - d : ℤ) : ℤ_[p])‖ < ‖((2 * t : ℤ) : ℤ_[p])‖ ^ 2) :
    IsSquare (d : ℚ_[p]) := by
  let f := X ^ 2 - C (d : ℤ_[p])
  have he (z : ℤ_[p]) : f.aeval z = z ^ 2 - (d : ℤ_[p]) := by simp [f]
  have hd (z : ℤ_[p]) : f.derivative.aeval z = 2 * z := by simp [f, one_add_one_eq_two]
  have hi : ‖f.aeval (t : ℤ_[p])‖ < ‖f.derivative.aeval (t : ℤ_[p])‖ ^ 2 := by
    simpa only [he, hd, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat] using h
  obtain ⟨z, hz, _⟩ := hensels_lemma hi
  refine ⟨(z : ℚ_[p]), ?_⟩
  have hz' := sub_eq_zero.mp ((he z).symm.trans hz)
  simpa [sq] using (congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) hz').symm

private theorem sq_odd (p : ℕ) [Fact p.Prime] (d t : ℤ)
    (h₁ : (p : ℤ) ∣ t ^ 2 - d) (h₂ : IsCoprime (2 * t) (p : ℤ)) :
    IsSquare (d : ℚ_[p]) := by
  apply sq_of_hensel p d t
  rw [PadicInt.norm_intCast_eq_one_iff.mpr h₂, one_pow]
  exact PadicInt.norm_intCast_lt_one_iff.mpr h₁

private theorem sq_two [Fact (Nat.Prime 2)] (d : ℤ) (h : (8 : ℤ) ∣ 1 - d) :
    IsSquare (d : ℚ_[2]) := by
  apply sq_of_hensel 2 d 1
  have hle : ‖((1 - d : ℤ) : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-3 : ℤ) :=
    (PadicInt.norm_int_le_pow_iff_dvd (p := 2) (n := 3)).mpr (by simpa using h)
  change ‖((1 - d : ℤ) : ℤ_[2])‖ < ‖(2 : ℤ_[2])‖ ^ 2
  have hp : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := PadicInt.norm_p (p := 2)
  rw [hp]
  norm_num at hle
  norm_num
  linarith

private theorem nsq_odd (p : ℕ) [Fact p.Prime] (d : ℕ)
    (h : ¬ IsSquare (d : ZMod p)) : ¬ IsSquare (d : ℚ_[p]) := by
  rintro ⟨z, hz⟩
  have hn : ‖z‖ ≤ 1 := by
    have hm : ‖z‖ * ‖z‖ ≤ 1 := by
      rw [← norm_mul, ← hz]
      exact PadicInt.norm_le_one (d : ℤ_[p])
    nlinarith [norm_nonneg z]
  let w : ℤ_[p] := ⟨z, hn⟩
  have hw : (d : ℤ_[p]) = w * w := PadicInt.ext hz
  exact h ⟨PadicInt.toZMod w, by simpa using congrArg PadicInt.toZMod hw⟩

private theorem nsq_val (p : ℕ) [Fact p.Prime] (d : ℕ)
    (h : padicValNat p d = 1) : ¬ IsSquare (d : ℚ_[p]) := by
  rintro ⟨z, hz⟩
  have hv := congrArg Padic.valuation hz
  rw [← sq, Padic.valuation_pow, Padic.valuation_natCast, h] at hv
  omega

private theorem unramified_of_one (v : Place) :
    v.unramified (1 : AG v.localField →* E) := by
  cases v with
  | real => rfl
  | finite q h => exact fun _ _ _ _ _ => rfl

private theorem pair_unram (q : ℕ) [Fact q.Prime] (a b : ℕ)
    (ha : (4 * a : ZMod q) ≠ 0) (hb : (4 * b : ZMod q) ≠ 0) :
    LocalUnramified q (pairQuad (a : ℚ_[q]) (b : ℚ_[q])) := by
  intro P _ hP σ hσ
  have hfix (d : ℕ) (hd : (4 * d : ZMod q) ≠ 0) : quad (d : ℚ_[q]) σ = 1 := by
    apply (quad_one _ _).mpr
    by_contra hf
    let r := root (d : ℚ_[q])
    have hr : r ^ 2 = (d : AlgebraicClosure ℚ_[q]) := by simp [r, root_sq]
    have hint : IsIntegral ℤ_[q] r := IsIntegral.of_pow (by decide : 0 < 2)
      (by rw [hr, ← map_natCast (algebraMap ℤ_[q] (AlgebraicClosure ℚ_[q]))]; exact isIntegral_algebraMap)
    obtain ⟨w, hw, hw'⟩ := hσ ⟨r, hint⟩
    have hneg := (image_sign (d : ℚ_[q]) σ).resolve_left hf
    change (w : AlgebraicClosure ℚ_[q]) = σ r - r at hw'
    change σ r = -r at hneg
    rw [hneg] at hw'
    have hww : w * w = algebraMap ℤ_[q] _ (4 * d) := by
      apply Subtype.ext
      change (w : AlgebraicClosure ℚ_[q]) * w =
        (algebraMap ℤ_[q] (AlgebraicClosure ℚ_[q])) (4 * d)
      simp only [map_mul, map_natCast, map_ofNat]
      rw [hw']
      linear_combination 4 * hr
    have hm : (4 * d : ℤ_[q]) ∈ IsLocalRing.maximalIdeal ℤ_[q] := by
      rw [← hP]
      change algebraMap ℤ_[q] _ (4 * d) ∈ P
      rw [← hww]
      exact P.mul_mem_left w hw
    rw [← PadicInt.ker_toZMod] at hm
    exact hd (by simpa only [RingHom.mem_ker, map_mul, map_natCast, map_ofNat] using hm)
  exact Prod.ext (hfix a ha) (hfix b hb)

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
local instance : Fact (Nat.Prime 73) := ⟨by decide⟩
local instance : Fact (Nat.Prime 89) := ⟨by decide⟩

private abbrev vp (q : ℕ) [h : Fact q.Prime] := Place.finite q h

private def phi : H1 ℚ := global 17 89
private def x : H1 ℚ := global 7081 7081
private def T₀ : Set Place := {vp 5, vp 13}

private theorem local_nat (q : ℕ) [Fact q.Prime] (a b : ℕ) :
    localization (vp q) (global a b).1 = pairQuad (a : ℚ_[q]) (b : ℚ_[q]) := by
  rw [local_pair]
  change pairQuad (Rat.castHom ℚ_[q] (a : ℚ)) (Rat.castHom ℚ_[q] (b : ℚ)) = _
  rw [map_natCast, map_natCast]

private theorem phi_loc (q : ℕ) [Fact q.Prime] :
    localization (vp q) phi.1 = pairQuad (17 : ℚ_[q]) (89 : ℚ_[q]) :=
  local_nat q 17 89

private theorem x_loc (q : ℕ) [Fact q.Prime] :
    localization (vp q) x.1 = pairQuad (7081 : ℚ_[q]) (7081 : ℚ_[q]) :=
  local_nat q 7081 7081

private theorem pair_trivial {F : Type} [Field F] [CharZero F] {a b : F}
    (ha : IsSquare a) (hb : IsSquare b) : pairQuad a b = 1 := by
  apply MonoidHom.ext
  intro σ
  exact Prod.ext (DFunLike.congr_fun ((quad_trivial a).mpr ha) σ)
    (DFunLike.congr_fun ((quad_trivial b).mpr hb) σ)

private theorem sq_real {a : ℝ} (ha : 0 ≤ a) : IsSquare a :=
  ⟨Real.sqrt a, (Real.mul_self_sqrt ha).symm⟩

private theorem phi_bad (v : Place) (hv : v ∈ badPlaces) :
    localization v phi.1 = 1 := by
  rcases (show v = Place.real ∨ v = vp 2 from hv) with rfl | rfl
  · rw [phi, local_pair]
    exact pair_trivial (by change IsSquare (17 : ℝ); exact sq_real (by norm_num))
      (by change IsSquare (89 : ℝ); exact sq_real (by norm_num))
  · rw [phi_loc]
    apply pair_trivial <;> exact sq_two _ (by decide)

private theorem x_real : localization Place.real x.1 = 1 := by
  rw [x, local_pair]
  apply pair_trivial <;> change IsSquare (7081 : ℝ) <;> exact sq_real (by norm_num)

private theorem x_two : localization (vp 2) x.1 = 1 := by
  rw [x_loc]
  apply pair_trivial <;> exact sq_two _ (by decide)

private theorem x_aux (v : Place) (hv : v ∈ T₀) : localization v x.1 = 1 := by
  rcases (show v = vp 5 ∨ v = vp 13 from hv) with rfl | rfl
  · rw [x_loc]
    have hs : IsSquare (7081 : ℚ_[5]) := sq_odd 5 7081 1 (by decide) ⟨-2, 1, by norm_num⟩
    exact pair_trivial hs hs
  · rw [x_loc]
    have hs : IsSquare (7081 : ℚ_[13]) := sq_odd 13 7081 3 (by decide) ⟨-2, 1, by norm_num⟩
    exact pair_trivial hs hs

private theorem x_old₁ : localization (vp 17) x.1 = 1 := by
  rw [x_loc]
  have hs : IsSquare (7081 : ℚ_[17]) := sq_odd 17 7081 3 (by decide) ⟨-14, 5, by norm_num⟩
  exact pair_trivial hs hs

private theorem x_old₂ : localization (vp 89) x.1 = 1 := by
  rw [x_loc]
  have hs : IsSquare (7081 : ℚ_[89]) := sq_odd 89 7081 36 (by decide) ⟨-21, 17, by norm_num⟩
  exact pair_trivial hs hs

private theorem cast_ne (q : ℕ) [Fact q.Prime] {a : ℕ} (ha : a.Prime) (h : q ≠ a) :
    (a : ZMod q) ≠ 0 := by
  intro hz
  rcases (Nat.dvd_prime ha).mp ((ZMod.natCast_eq_zero_iff a q).mp hz) with he | he
  · exact (Fact.out : q.Prime).ne_one he
  · exact h he

private theorem phi_unram (q : ℕ) [Fact q.Prime] (h₂ : q ≠ 2) (ha : q ≠ 17) (hb : q ≠ 89) :
    (vp q).unramified (localization (vp q) phi.1) := by
  rw [phi_loc]
  have h : (2 : ZMod q) ≠ 0 := cast_ne q (by decide : Nat.Prime 2) h₂
  have h₄ : (4 : ZMod q) ≠ 0 := by
    rw [← show (2 : ZMod q) * 2 = 4 by ring]
    exact mul_ne_zero h h
  exact pair_unram q 17 89 (mul_ne_zero h₄ (cast_ne q (by decide) ha))
    (mul_ne_zero h₄ (cast_ne q (by decide) hb))

private theorem old_places {v : Place} (hv : v ∈ ramification phi) : v = vp 17 ∨ v = vp 89 := by
  cases v with
  | real =>
    exact False.elim (hv (by rw [phi_bad _ (by left; rfl)]; exact unramified_of_one _))
  | finite q h =>
    let _ : Fact q.Prime := h
    by_cases h₁ : q = 17
    · subst q; exact Or.inl rfl
    by_cases h₂ : q = 89
    · subst q; exact Or.inr rfl
    by_cases h₃ : q = 2
    · subst q
      exact False.elim (hv (by rw [phi_bad _ (by right; rfl)]; exact unramified_of_one _))
    exact False.elim (hv (phi_unram q h₃ h₁ h₂))

private theorem find_flip {F : Type} [Field F] [CharZero F] {a : F} (h : ¬ IsSquare a) :
    ∃ σ : AG F, quad a σ = flip := by
  classical
  by_contra noFlip
  apply h
  apply (quad_trivial a).mp
  ext σ
  exact (binary (quad a σ)).resolve_right (fun hf => noFlip ⟨σ, hf⟩)

private theorem aux_at_five : (flip, 1) ∈ Set.range (localization (vp 5) phi.1) := by
  rw [phi_loc]
  obtain ⟨σ, hσ⟩ := find_flip (nsq_odd 5 17 (by
    change ¬ ∃ z : ZMod 5, 17 = z * z
    decide))
  have hs : IsSquare (89 : ℚ_[5]) := sq_odd 5 89 2 (by decide) ⟨-1, 1, by norm_num⟩
  exact ⟨σ, Prod.ext hσ (DFunLike.congr_fun ((quad_trivial _).mpr hs) σ)⟩

private theorem aux_at_thirteen : (1, flip) ∈ Set.range (localization (vp 13) phi.1) := by
  rw [phi_loc]
  obtain ⟨σ, hσ⟩ := find_flip (nsq_odd 13 89 (by
    change ¬ ∃ z : ZMod 13, 89 = z * z
    decide))
  have hs : IsSquare (17 : ℚ_[13]) := sq_odd 13 17 2 (by decide) ⟨-3, 1, by norm_num⟩
  exact ⟨σ, Prod.ext (DFunLike.congr_fun ((quad_trivial _).mpr hs) σ) hσ⟩

private theorem generates {G : Subgroup E} (h₁ : (flip, 1) ∈ G) (h₂ : (1, flip) ∈ G) :
    G = ⊤ := by
  apply top_unique
  rintro ⟨a, b⟩ -
  rcases binary a with rfl | rfl <;> rcases binary b with rfl | rfl
  · exact G.one_mem
  · exact h₂
  · exact h₁
  · simpa using G.mul_mem h₁ h₂

private theorem x_exceptional (v : Place) (hv : v ∈ exceptional phi T₀) :
    localization v x.1 = 1 := by
  rcases hv with (hr | hb) | ha
  · rcases old_places hr with rfl | rfl
    · exact x_old₁
    · exact x_old₂
  · rcases (show v = Place.real ∨ v = vp 2 from hb) with rfl | rfl
    · exact x_real
    · exact x_two
  · exact x_aux _ ha

private theorem admissible : Admissible phi x x T₀ where
  proper := MonoidHom.range_eq_top.mp (generates
    (by obtain ⟨σ, hσ⟩ := aux_at_five; exact ⟨restrictGal (vp 5).embedding σ, hσ⟩)
    (by obtain ⟨σ, hσ⟩ := aux_at_thirteen; exact ⟨restrictGal (vp 13).embedding σ, hσ⟩))
  split_bad := phi_bad
  auxiliary := by
    intro v hv hc
    rcases (show v = vp 5 ∨ v = vp 13 from hv) with rfl | rfl
    · rcases hc with hr | hb
      · rcases old_places hr with h | h <;> cases h
      · rcases (show vp 5 = Place.real ∨ vp 5 = vp 2 from hb) with h | h <;> cases h
    · rcases hc with hr | hb
      · rcases old_places hr with h | h <;> cases h
      · rcases (show vp 13 = Place.real ∨ vp 13 = vp 2 from hb) with h | h <;> cases h
  auxiliary_generate := generates
    (Subgroup.subset_closure (Set.mem_iUnion₂.mpr ⟨vp 5, Or.inl rfl, aux_at_five⟩))
    (Subgroup.subset_closure (Set.mem_iUnion₂.mpr ⟨vp 13, Or.inr rfl, aux_at_thirteen⟩))
  finite_exceptional := by
    have hf : (ramification phi).Finite :=
      (Set.finite_insert.mpr (Set.finite_singleton (vp 89)) :
        ({vp 17, vp 89} : Set Place).Finite).subset fun _ h => old_places h
    exact (hf.union (Set.finite_insert.mpr (Set.finite_singleton _))).union
      (Set.finite_insert.mpr (Set.finite_singleton _))
  vanishes := by
    intro v hv
    apply x_exceptional
    rcases hv with hl | hr
    · exact Or.inl (Or.inr hl)
    · exact Or.inr hr
  unramified_data := by
    intro v hv
    rw [x_exceptional v hv]
    exact unramified_of_one v
  matches_corestriction := fun _ _ => rfl
  corrects_old_ramification := by
    intro v hv
    rcases old_places hv.1 with rfl | rfl
    · rw [x_old₁, mul_one, phi_loc]
      exact cyclic_if_line (Or.inr (Or.inl ((quad_trivial _).mpr
        (sq_odd 17 89 2 (by decide) ⟨-4, 1, by norm_num⟩))))
    · rw [x_old₂, mul_one, phi_loc]
      exact cyclic_if_line (Or.inl ((quad_trivial _).mpr
        (sq_odd 89 17 27 (by decide) ⟨-28, 17, by norm_num⟩)))
  cyclic_correction := by
    intro v _
    cases v with
    | real =>
      rw [x, local_pair]
      exact cyclic_if_line (Or.inr (Or.inr rfl))
    | finite q h =>
      let _ : Fact q.Prime := h
      rw [x_loc]
      exact cyclic_if_line (Or.inr (Or.inr rfl))

private theorem val_at_73 (n : ℕ) (hn : n ≠ 0) (hd : ¬ 73 ∣ n) :
    padicValNat 73 (73 * n) = 1 := by
  rw [padicValNat.mul (by decide) hn, padicValNat_self, padicValNat.eq_zero_of_not_dvd hd, add_zero]

/-- At 73 the correction adds the same ramified character in both coordinates.
The two corrected characters are nontrivial and unequal. -/
theorem refutation : ¬ (type_of% @OMA.S_mo_411990.main) := by
  intro h
  have hv : vp 73 ∉ exceptional phi T₀ := by
    rintro ((hr | hb) | ha)
    · rcases old_places hr with hu | hu <;> cases hu
    · rcases (show vp 73 = Place.real ∨ vp 73 = vp 2 from hb) with hu | hu <;> cases hu
    · rcases (show vp 73 = vp 5 ∨ vp 73 = vp 13 from ha) with hu | hu <;> cases hu
  have hc := h phi x x T₀ admissible (vp 73) hv
  have hloc : Cyclic ℚ_[73] (pairQuad 17 89 * pairQuad 7081 7081) := by
    simpa only [phi_loc, x_loc] using hc
  rw [pair_mul (by norm_num) (by norm_num) (by norm_num)] at hloc
  have hval₁ : ¬ IsSquare (120377 : ℚ_[73]) := nsq_val 73 120377 (val_at_73 1649 (by decide) (by decide))
  have hval₂ : ¬ IsSquare (630209 : ℚ_[73]) := nsq_val 73 630209 (val_at_73 8633 (by decide) (by decide))
  rcases cyclic_requires_line hloc with h₁ | h₂ | he
  · exact hval₁ ((quad_trivial _).mp (by norm_num at h₁; exact h₁))
  · exact hval₂ ((quad_trivial _).mp (by norm_num at h₂; exact h₂))
  · rw [quad_mul (by norm_num) (by norm_num), quad_mul (by norm_num) (by norm_num)] at he
    have heq := mul_right_cancel he
    have hns := nsq_odd 73 17 (by
      change ¬ ∃ z : ZMod 73, 17 = z * z
      decide)
    have hsq : IsSquare (89 : ℚ_[73]) := sq_odd 73 89 4 (by decide) ⟨-9, 1, by norm_num⟩
    exact hns ((quad_trivial _).mp (heq.trans ((quad_trivial _).mpr hsq)))

end Counterexample411990

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_411990.main) :=
  Counterexample411990.refutation

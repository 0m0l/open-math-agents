import OMAStatements.S_mo_243973
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Localization.Basic
import Mathlib.Algebra.Polynomial.FieldDivision

-- Credit: @bigdegenenergy
namespace OMA.R_mo_243973_R1

open OMA.S_mo_243973

/-- The equicharacteristic coordinate-place case: compose the two places at zero
and retain all constants. The extra constant inclusion is needed for the mixed case. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F], ∃ W : Subring (RatFunc (RatFunc F)),
    IsValSubring W ∧ HasDim2 W ∧
    (∃ τ : W →+* F, IsResidueMap W τ) ∧
    ∀ c : F, algebraMap (RatFunc F) (RatFunc (RatFunc F)) (algebraMap F (RatFunc F) c) ∈ W

/-- The rank-one rational p-adic place. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    IsValSubring (padicSubring p) ∧ HasDim1 (padicSubring p) ∧
    ∃ π₀ : padicSubring p →+* ZMod p, IsResidueMap (padicSubring p) π₀

/-- The rank-one two-variable Gauss place, with the normalized reduction of
rational constants specified independently of any choice of rational residue map. -/
def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    ∃ V : Subring (RatFunc (RatFunc ℚ)),
      IsValSubring V ∧ HasDim1 V ∧ V.comap constEmbedQ = padicSubring p ∧
      ∃ π : V →+* RatFunc (RatFunc (ZMod p)), IsResidueMap V π ∧
        ∀ (q : ℚ) (_ : q ∈ padicSubring p) (hv : constEmbedQ q ∈ V),
          π ⟨constEmbedQ q, hv⟩ = algebraMap (RatFunc (ZMod p)) (RatFunc (RatFunc (ZMod p)))
            (algebraMap (ZMod p) (RatFunc (ZMod p)) ((q.num : ZMod p) / (q.den : ZMod p)))

section

private theorem unit_iff_inv_mem {K : Type*} [Field K] {V : Subring K} (x : V)
    (hx : (x : K) ≠ 0) : IsUnit x ↔ (x : K)⁻¹ ∈ V := by
  constructor
  · intro hu
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
    have hxy : (x : K) * (y : K) = 1 := congrArg (fun z : V => (z : K)) hy
    rw [inv_eq_of_mul_eq_one_right hxy]
    exact y.property
  · intro h
    exact isUnit_iff_exists_inv.mpr ⟨⟨(x : K)⁻¹, h⟩, Subtype.ext (mul_inv_cancel₀ hx)⟩

private theorem image_inv {K k : Type*} [Field K] [Field k] {V : Subring K}
    (π : V →+* k) (x : V) (hx : (x : K) ≠ 0) (hi : (x : K)⁻¹ ∈ V) :
    π ⟨(x : K)⁻¹, hi⟩ = (π x)⁻¹ := by
  have hm : x * (⟨(x : K)⁻¹, hi⟩ : V) = 1 := Subtype.ext (mul_inv_cancel₀ hx)
  have he := congrArg π hm
  simp only [map_mul, map_one] at he
  exact (inv_eq_of_mul_eq_one_right he).symm

private theorem unit_of_image_ne_zero {K k : Type*} [Field K] [Field k]
    {V : Subring K} {π : V →+* k} (hπ : IsResidueMap V π) {x : V}
    (h : π x ≠ 0) : IsUnit x := by
  classical
  exact not_not.mp (fun hn => h ((hπ.2 x).2 hn))

private theorem pullback_le {K k : Type*} [Field K] [Field k]
    (V : Subring K) (π : V →+* k) (W : Subring k) : pullbackSubring V π W ≤ V :=
  fun _ hx => hx.choose

private theorem restricted_map {K k : Type*} [Field K] [Field k]
    {V : Subring K} {π : V →+* k} (hπ : Function.Surjective π) (W : Subring k) :
    ∃ σ : pullbackSubring V π W →+* W, Function.Surjective σ ∧
      ∀ (x : pullbackSubring V π W) (hx : (x : K) ∈ V),
        (σ x : k) = π ⟨(x : K), hx⟩ := by
  let f := π.comp (Subring.inclusion (pullback_le V π W))
  have hf (x : pullbackSubring V π W) : f x ∈ W := x.property.choose_spec
  let σ := f.codRestrict W hf
  refine ⟨σ, ?_, fun x hx => rfl⟩
  intro w
  obtain ⟨v, hv⟩ := hπ (w : k)
  have hm : (v : K) ∈ pullbackSubring V π W := ⟨v.property, hv.symm ▸ w.property⟩
  exact ⟨⟨(v : K), hm⟩, Subtype.ext hv⟩

/-- The case proved here: a nonunit maps to zero, and a unit and its inverse
have inverse images in the residue field. The same test identifies the new nonunits. -/
private theorem compose_valuation {K k l : Type*} [Field K] [Field k] [Field l]
    (V : Subring K) (π : V →+* k) (W : Subring k)
    (hV : IsValSubring V) (hπ : IsResidueMap V π) (hW : IsValSubring W) :
    IsValSubring (pullbackSubring V π W) ∧
    ∀ (ρ : W →+* l), IsResidueMap W ρ →
      ∃ τ : pullbackSubring V π W →+* l, IsResidueMap (pullbackSubring V π W) τ := by
  constructor
  · have step (x : K) (hx : x ∈ V) :
        x ∈ pullbackSubring V π W ∨ x⁻¹ ∈ pullbackSubring V π W := by
      by_cases hz : π ⟨x, hx⟩ = 0
      · exact Or.inl ⟨hx, hz.symm ▸ W.zero_mem⟩
      · let v : V := ⟨x, hx⟩
        have hu : IsUnit v := unit_of_image_ne_zero hπ hz
        have hx0 : x ≠ 0 := fun e => hu.ne_zero (Subtype.ext e)
        have hi : x⁻¹ ∈ V := (unit_iff_inv_mem v hx0).1 hu
        rcases hW (π v) with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hi, (image_inv π v hx0 hi).symm ▸ h⟩
    intro x
    rcases hV x with hx | hx
    · exact step x hx
    · simpa only [inv_inv] using (step x⁻¹ hx).symm
  · intro ρ hρ
    obtain ⟨σ, hσ, hval⟩ := restricted_map hπ.1 W
    refine ⟨ρ.comp σ, hρ.1.comp hσ, ?_⟩
    intro x
    change ρ (σ x) = 0 ↔ ¬ IsUnit x
    constructor
    · intro he hu
      exact ((hu.map σ).map ρ).ne_zero he
    · intro hn
      by_contra he
      have hwu : IsUnit (σ x) := unit_of_image_ne_zero hρ he
      let hv := pullback_le V π W x.property
      let v : V := ⟨(x : K), hv⟩
      have hne : π v ≠ 0 := by
        rw [← hval x hv]
        exact fun e => hwu.ne_zero (Subtype.ext e)
      have hvu : IsUnit v := unit_of_image_ne_zero hπ hne
      have hx0 : (x : K) ≠ 0 := fun e => hvu.ne_zero (Subtype.ext e)
      have hi : (x : K)⁻¹ ∈ V := (unit_iff_inv_mem v hx0).1 hvu
      have hwne : (σ x : k) ≠ 0 := fun e => hwu.ne_zero (Subtype.ext e)
      have hw := (unit_iff_inv_mem (σ x) hwne).1 hwu
      apply hn ((unit_iff_inv_mem x hx0).2 ⟨hi, ?_⟩)
      rw [image_inv π v hx0 hi, ← hval x hv]
      exact hw

/-- A rank-one outer ring has only one nonzero prime. For a nonzero `a`
in a pullback prime, every outer nonunit `y` is in the radical of `(a)`
in the outer ring. Multiplying the divisibility relation by `y` brings the
coefficient into the pullback, so primality puts `y` in the pullback prime. -/
private theorem lower_spectrum {K k : Type*} [Field K] [Field k]
    (V : Subring K) (π : V →+* k) (W : Subring k) (hπ : IsResidueMap V π)
    (hV : HasDim1 V) (P : Ideal (pullbackSubring V π W)) (hP : P.IsPrime)
    (hne : P ≠ ⊥) (y : pullbackSubring V π W) (hyV : (y : K) ∈ V)
    (hy : π ⟨(y : K), hyV⟩ = 0) : y ∈ P := by
  rcases hV with ⟨I, hI, hIlt, hcases⟩
  obtain ⟨b, hb, hb0⟩ := SetLike.exists_of_lt hIlt
  have hbker : b ∈ RingHom.ker π :=
    RingHom.mem_ker.mpr ((hπ.2 b).2 (fun hu => hI.ne_top (I.eq_top_of_isUnit_mem hb hu)))
  have hkprime : (RingHom.ker π).IsPrime := RingHom.ker_isPrime π
  have hk : RingHom.ker π = I := (hcases _ hkprime).resolve_left (fun e => hb0 (e ▸ hbker))
  obtain ⟨a, ha, ha0⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hne)
  let av : V := ⟨(a : K), pullback_le V π W a.property⟩
  let yv : V := ⟨(y : K), hyV⟩
  have hyrad : yv ∈ (Ideal.span ({av} : Set V)).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    intro J hJ
    have haJ := hJ.1 (Ideal.mem_span_singleton_self av)
    rcases hcases J hJ.2 with hbot | he
    · have hav0 : av = 0 := Ideal.mem_bot.mp (hbot ▸ haJ)
      exact (ha0 (Ideal.mem_bot.mpr (Subtype.ext (congrArg (fun t : V => (t : K)) hav0)))).elim
    · have hym : yv ∈ RingHom.ker π := RingHom.mem_ker.mpr hy
      exact he.symm ▸ hk ▸ hym
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hyrad
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hn
  have hzy : (↑(z * yv) : K) ∈ pullbackSubring V π W :=
    ⟨(z * yv).property, by change π (z * yv) ∈ W; rw [map_mul, show π yv = 0 from hy, mul_zero]; exact W.zero_mem⟩
  let zy : pullbackSubring V π W := ⟨↑(z * yv), hzy⟩
  have he : zy * a = y ^ (n + 1) := by
    apply Subtype.ext
    change ((↑z : K) * (y : K)) * (a : K) = (y : K) ^ (n + 1)
    have h := congrArg (fun t : V => (t : K)) hz
    change (↑z : K) * (a : K) = (y : K) ^ n at h
    rw [pow_succ, ← h, mul_right_comm]
  exact hP.mem_of_pow_mem _ (he ▸ P.mul_mem_left zy ha)

/-- Surjective-map ideal correspondence splices the residue spectrum above
its nonzero kernel. -/
private theorem add_dimensions {K k : Type*} [Field K] [Field k]
    (V : Subring K) (π : V →+* k) (W : Subring k) (hπ : IsResidueMap V π)
    (hV : HasDim1 V) :
    (HasDim1 W → HasDim2 (pullbackSubring V π W)) ∧
    (HasDim2 W → HasDim3 (pullbackSubring V π W)) := by
  let R := pullbackSubring V π W
  obtain ⟨σ, hσ, hval⟩ := restricted_map hπ.1 W
  have hker : (⊥ : Ideal R) < Ideal.comap σ ⊥ := by
    rcases hV with ⟨I, hI, hlt, _⟩
    obtain ⟨v, hv, hvbot⟩ := SetLike.exists_of_lt hlt
    have hnv : ¬ IsUnit v := fun hu => hI.ne_top (I.eq_top_of_isUnit_mem hv hu)
    have hz := (hπ.2 v).2 hnv
    have hx : (v : K) ∈ R := ⟨v.property, hz.symm ▸ W.zero_mem⟩
    let x : R := ⟨(v : K), hx⟩
    have hσx : σ x = 0 := Subtype.ext ((hval x v.property).trans hz)
    refine lt_of_le_of_ne bot_le (fun e => hvbot ?_)
    have hm : x ∈ Ideal.comap σ (⊥ : Ideal W) := by
      change σ x ∈ (⊥ : Ideal W)
      rw [hσx]
      exact Ideal.zero_mem _
    have hx0 : x = 0 := Ideal.mem_bot.mp (e.symm ▸ hm)
    exact Ideal.mem_bot.mpr (Subtype.ext (congrArg (fun t : R => (t : K)) hx0))
  have hcomap (J : Ideal W) (hJ : J.IsPrime) : (Ideal.comap σ J).IsPrime :=
    Ideal.comap_isPrime σ J
  have hstrict : StrictMono (Ideal.comap σ) :=
    (Ideal.orderEmbeddingOfSurjective σ hσ).strictMono
  have hclass (P : Ideal R) (hP : P.IsPrime) (hne : P ≠ ⊥) :
      ∃ J : Ideal W, J.IsPrime ∧ P = Ideal.comap σ J := by
    have hk : RingHom.ker σ ≤ P := by
      intro x hx
      have hxV := pullback_le V π W x.property
      apply lower_spectrum V π W hπ hV P hP hne x hxV
      rw [← hval x hxV, RingHom.mem_ker.mp hx]
      rfl
    refine ⟨Ideal.map σ P, Ideal.map_isPrime_of_surjective hσ hk, ?_⟩
    rw [Ideal.comap_map_of_surjective σ hσ, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hk]
  constructor
  · rintro ⟨J, hj, hjlt, hcases⟩
    refine ⟨Ideal.comap σ ⊥, Ideal.comap σ J, hcomap _ Ideal.bot_prime,
      hcomap _ hj, hker, hstrict hjlt, ?_⟩
    intro P hP
    by_cases h : P = ⊥
    · exact Or.inl h
    · obtain ⟨L, hL, rfl⟩ := hclass P hP h
      rcases hcases L hL with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  · rintro ⟨J, L, hj, hl, hjlt, hllt, hcases⟩
    refine ⟨Ideal.comap σ ⊥, Ideal.comap σ J, Ideal.comap σ L, hcomap _ Ideal.bot_prime,
      hcomap _ hj, hcomap _ hl, hker, hstrict hjlt, hstrict hllt, ?_⟩
    intro P hP
    by_cases h : P = ⊥
    · exact Or.inl h
    · obtain ⟨M, hM, rfl⟩ := hclass P hP h
      rcases hcases M hM with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))

private theorem const_mem_at_zero {F : Type*} [Field F] (c : F) :
    algebraMap F (RatFunc F) c ∈ valSubringAtZero F := by
  refine ⟨Polynomial.C c, 1, by simp, ?_⟩
  simpa only [Polynomial.C_eq_algebraMap, map_one, div_one] using
    (RatFunc.algebraMap_apply (K := F) c)

/-- Evaluation at zero is obtained by localizing the constant-coefficient map.
Nonzero primes contract to nonzero primes of the polynomial PID, so the
kernel of evaluation is the unique nonzero prime. -/
private theorem at_zero (F : Type*) [Field F] :
    IsValSubring (valSubringAtZero F) ∧ HasDim1 (valSubringAtZero F) ∧
    ∃ π : valSubringAtZero F →+* F, IsResidueMap (valSubringAtZero F) π ∧
      ∀ (c : F) (hc : algebraMap F (RatFunc F) c ∈ valSubringAtZero F),
        π ⟨algebraMap F (RatFunc F) c, hc⟩ = c := by
  let R := valSubringAtZero F
  let A := algebraMap (Polynomial F) (RatFunc F)
  let Cc : Polynomial F →+* F := Polynomial.constantCoeff
  have hA := IsFractionRing.injective (Polynomial F) (RatFunc F)
  let g := A.codRestrict R (fun p => ⟨p, 1, by simp, by simp [A]⟩)
  let M : Submonoid (Polynomial F) := {
    carrier := {q | q.coeff 0 ≠ 0}
    one_mem' := by simp
    mul_mem' := by
      intro p q hp hq
      change (p * q).coeff 0 ≠ 0
      rw [Polynomial.mul_coeff_zero]
      exact mul_ne_zero hp hq }
  have nz (q : Polynomial F) (hq : q.coeff 0 ≠ 0) : A q ≠ 0 :=
    fun e => hq (by rw [hA (e.trans (map_zero A).symm)]; simp)
  have den_unit (q : Polynomial F) (hq : q.coeff 0 ≠ 0) : IsUnit (g q) := by
    apply (unit_iff_inv_mem (g q) (nz q hq)).2
    refine ⟨1, q, hq, ?_⟩
    change (A q)⁻¹ = A 1 / A q
    rw [map_one, one_div]
  have rep (x : R) : ∃ p q : Polynomial F, q.coeff 0 ≠ 0 ∧ x * g q = g p := by
    obtain ⟨p, q, hq, he⟩ := x.property
    exact ⟨p, q, hq, Subtype.ext ((eq_div_iff (nz q hq)).mp he)⟩
  letI : Algebra (Polynomial F) R := g.toAlgebra
  letI : IsLocalization M R := {
    map_units := fun q => den_unit q q.property
    surj := fun x => by
      obtain ⟨p, q, hq, he⟩ := rep x
      exact ⟨(p, ⟨q, hq⟩), he⟩
    exists_of_eq := fun e => by
      have epq := hA (congrArg (fun z : R => (z : RatFunc F)) e)
      exact ⟨1, by rw [epq]⟩ }
  have hCc (q : M) : IsUnit (Cc q) := isUnit_iff_ne_zero.mpr q.property
  let π : R →+* F := IsLocalization.lift hCc
  have hπg (q : Polynomial F) : π (g q) = Cc q := IsLocalization.lift_eq hCc q
  have hconst (c : F) (hc : algebraMap F (RatFunc F) c ∈ R) :
      π ⟨algebraMap F (RatFunc F) c, hc⟩ = c := by
    have e : (⟨algebraMap F (RatFunc F) c, hc⟩ : R) = g (Polynomial.C c) := by
      apply Subtype.ext
      change algebraMap F (RatFunc F) c = A (Polynomial.C c)
      simpa only [Polynomial.C_eq_algebraMap, map_one, div_one, A] using
        (RatFunc.algebraMap_apply (K := F) c)
    rw [e, hπg]
    exact Polynomial.coeff_C_zero
  have zero_iff (x : R) (p q : Polynomial F) (hq : q.coeff 0 ≠ 0)
      (he : x * g q = g p) : π x = 0 ↔ Cc p = 0 := by
    have e := congrArg π he
    rw [map_mul, hπg, hπg] at e
    rw [← e, mul_eq_zero]
    exact ⟨Or.inl, fun h => h.resolve_right hq⟩
  have hres : IsResidueMap R π := by
    refine ⟨fun c => ⟨⟨_, const_mem_at_zero c⟩, hconst c _⟩, ?_⟩
    intro x
    constructor
    · intro h hu
      exact (hu.map π).ne_zero h
    · intro hu
      obtain ⟨p, q, hq, he⟩ := rep x
      by_contra hn
      have hnp : p.coeff 0 ≠ 0 := fun hz => hn ((zero_iff x p q hq he).2 hz)
      exact hu (isUnit_of_mul_isUnit_left (he.symm ▸ den_unit p hnp))
  refine ⟨?_, ?_, π, hres, hconst⟩
  · intro x
    by_cases hd : x.denom.coeff 0 ≠ 0
    · exact Or.inl ⟨x.num, x.denom, hd, (RatFunc.num_div_denom x).symm⟩
    · have hd0 : x.denom.coeff 0 = 0 := Classical.not_not.mp hd
      have hn : x.num.coeff 0 ≠ 0 := by
        intro hn0
        obtain ⟨a, b, h⟩ := (RatFunc.isCoprime_num_denom x).map Cc
        have hn' : Cc x.num = 0 := hn0
        have hd' : Cc x.denom = 0 := hd0
        rw [hn', hd', mul_zero, mul_zero, add_zero] at h
        exact zero_ne_one h
      exact Or.inr ⟨x.denom, x.num, hn, by
        simpa only [inv_div] using congrArg Inv.inv (RatFunc.num_div_denom x).symm⟩
  · have hkprime : (RingHom.ker π).IsPrime := RingHom.ker_isPrime π
    refine ⟨RingHom.ker π, hkprime, ?_, ?_⟩
    · apply lt_of_le_of_ne bot_le
      intro e
      have hX : g Polynomial.X ∈ RingHom.ker π := by
        rw [RingHom.mem_ker, hπg]
        exact Polynomial.coeff_X_zero
      have hg0 := Ideal.mem_bot.mp (e.symm ▸ hX)
      have hX0 : A Polynomial.X = 0 := congrArg (fun z : R => (z : RatFunc F)) hg0
      exact Polynomial.X_ne_zero (hA (hX0.trans (map_zero A).symm))
    · intro P hp
      by_cases he : P = ⊥
      · exact Or.inl he
      right
      have hQ : (Ideal.comap g P).IsPrime := Ideal.comap_isPrime g P
      have hQne : Ideal.comap g P ≠ ⊥ := by
        intro e
        obtain ⟨x, hx, hx0⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr he)
        obtain ⟨p, q, hq, h⟩ := rep x
        have hgp : p ∈ Ideal.comap g P := by
          change g p ∈ P
          rw [← h]
          exact P.mul_mem_right (g q) hx
        have hp0 := Ideal.mem_bot.mp (e ▸ hgp)
        have hprod : x * g q = 0 := by rw [h, hp0, map_zero]
        exact hx0 (Ideal.mem_bot.mpr ((mul_eq_zero.mp hprod).resolve_right (den_unit q hq).ne_zero))
      haveI : (Ideal.comap g P).IsPrime := hQ
      have hmax := IsPrime.to_maximal_ideal hQne
      have hle : Ideal.comap g P ≤ RingHom.ker Cc := by
        intro p hp'
        apply RingHom.mem_ker.mpr
        by_contra h
        exact hp.ne_top (P.eq_top_of_isUnit_mem hp' (den_unit p h))
      have heq : Ideal.comap g P = RingHom.ker Cc :=
        hmax.eq_of_le (RingHom.ker_isPrime Cc).ne_top hle
      ext x
      obtain ⟨p, q, hq, h⟩ := rep x
      have hmem : x ∈ P ↔ p ∈ Ideal.comap g P := by
        constructor
        · intro hx
          change g p ∈ P
          rw [← h]
          exact P.mul_mem_right (g q) hx
        · intro hp'
          have hm : x * g q ∈ P := h.symm ▸ (show g p ∈ P from hp')
          exact (hp.mem_or_mem hm).resolve_right (fun hq' => hp.ne_top
            (P.eq_top_of_isUnit_mem hq' (den_unit q hq)))
      rw [hmem, heq, RingHom.mem_ker, RingHom.mem_ker]
      exact (zero_iff x p q hq h).symm

/-- Two successive coordinate places give the rank-two equicharacteristic case. -/
theorem coordinate_case : H1 := by
  intro F _
  obtain ⟨hx, hdx, πx, hπx, _⟩ := at_zero F
  obtain ⟨hy, hdy, πy, hπy, hyconst⟩ := at_zero (RatFunc F)
  let W := pullbackSubring (valSubringAtZero (RatFunc F)) πy (valSubringAtZero F)
  have hc := compose_valuation (l := F) _ πy _ hy hπy hx
  refine ⟨W, hc.1, (add_dimensions _ πy _ hπy hdy).1 hdx, hc.2 πx hπx, ?_⟩
  intro c
  refine ⟨const_mem_at_zero _, ?_⟩
  rw [hyconst]
  exact const_mem_at_zero c

/-- Pull back the equicharacteristic rank-two place along the Gauss place.
Since the former contains all constants, this pullback does not shrink the
rational p-adic subring. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_243973.main := by
  intro h₁ h₂ h₃
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro K k _ _ V π W hV hπ hW
    exact (compose_valuation (l := k) V π W hV hπ hW).1
  · intro K k _ _ V π W hπ _ hV hW
    exact (add_dimensions V π W hπ hV).1 hW
  · intro K k _ _ V π W hπ _ hV hW
    exact (add_dimensions V π W hπ hV).2 hW
  · intro F _
    obtain ⟨hv, hd, π, hπ, _⟩ := at_zero F
    exact ⟨hv, hd, π, hπ⟩
  · intro p _
    obtain ⟨hy, hdy, πy, hπy, _⟩ := at_zero (RatFunc (ZMod p))
    obtain ⟨W, hw, hdw, hres, _⟩ := h₁ (ZMod p)
    exact ⟨⟨_, hy, hdy, πy, hπy⟩, ⟨W, hw, hdw, hres⟩⟩
  · intro p _
    obtain ⟨V, hv, hdv, he, π, hπ, hcompat⟩ := h₃ p
    obtain ⟨W, hw, hdw, _, hconst⟩ := h₁ (ZMod p)
    refine ⟨h₂ p, ⟨V, hv, hdv, he, π, hπ⟩,
      ⟨pullbackSubring V π W, (compose_valuation (l := ZMod p) V π W hv hπ hw).1,
        (add_dimensions V π W hπ hdv).2 hdw, ?_⟩⟩
    ext q
    constructor
    · intro h
      have hq : q ∈ V.comap constEmbedQ := pullback_le V π W h
      exact he ▸ hq
    · intro hq
      have hvq : constEmbedQ q ∈ V := by
        change q ∈ V.comap constEmbedQ
        rwa [he]
      refine ⟨hvq, ?_⟩
      rw [hcompat q hq hvq]
      exact hconst _

end

end OMA.R_mo_243973_R1

import OMAStatements.S_mo_427639
import Mathlib

namespace OMA_Helpers

open IsDedekindDomain OMA.S_mo_427639
open scoped IsDedekindDomain.FiniteAdeleRing

theorem val_rat (v : HeightOneSpectrum ℤ) (k : ℚ) :
    Valued.v (algebraMap ℚ (v.adicCompletion ℚ) k) = v.valuation ℚ k :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v k

theorem approx (N : ℕ) (v : HeightOneSpectrum ℤ) (x : v.adicCompletion ℚ) (hx : Valued.v x ≤ 1) :
    ∃ n : ℤ, Valued.v (x - n) ≤ WithZero.exp (-(N : ℤ)) := by
  have he : (WithZero.exp (-(N : ℤ))) ≠ (0 : WithZero (Multiplicative ℤ)) := WithZero.exp_ne_zero
  obtain ⟨c, hc⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective ℚ v (WithZero.exp (N : ℤ))
  have hiff : ∀ y : v.adicCompletion ℚ, y * c ∈ v.adicCompletionIntegers ℚ ↔
      Valued.v y ≤ WithZero.exp (-(N : ℤ)) := by
    intro y
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, hc, WithZero.exp_neg,
      ← le_mul_inv_iff₀ (zero_lt_iff.mpr WithZero.exp_ne_zero), one_mul]
  have hopen : IsOpen {y : v.adicCompletion ℚ | (x - y) * c ∈ v.adicCompletionIntegers ℚ} :=
    (Valued.isOpen_valuationSubring (v.adicCompletion ℚ)).preimage
      ((continuous_const.sub continuous_id).mul continuous_const)
  obtain ⟨k, hk⟩ := (HeightOneSpectrum.denseRange_algebraMap ℚ v).exists_mem_open hopen
    ⟨x, by simp⟩
  have hk' : Valued.v (x - algebraMap ℚ (v.adicCompletion ℚ) k) ≤ WithZero.exp (-(N : ℤ)) :=
    (hiff _).mp hk
  have hN : WithZero.exp (-(N : ℤ)) ≤ (1 : WithZero (Multiplicative ℤ)) := by
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  have hk1 : v.valuation ℚ k ≤ 1 := by
    rw [← val_rat]
    have : algebraMap ℚ (v.adicCompletion ℚ) k = x - (x - algebraMap ℚ (v.adicCompletion ℚ) k) := by
      ring
    rw [this]
    exact (Valuation.map_sub _ _ _).trans (max_le hx (hk'.trans hN))
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hk1 (Units.mk0 _ he)
  refine ⟨a, ?_⟩
  rw [← val_rat, map_sub] at ha
  have h2 : algebraMap ℚ (v.adicCompletion ℚ) (algebraMap ℤ ℚ a) = (a : v.adicCompletion ℚ) := by
    simp
  rw [h2] at ha
  have : x - (a : v.adicCompletion ℚ) = (x - algebraMap ℚ (v.adicCompletion ℚ) k)
    - (a - algebraMap ℚ (v.adicCompletion ℚ) k) := by ring
  rw [this]
  exact (Valuation.map_sub _ _ _).trans (max_le hk' ha.le)

theorem mem_zhat (u : 𝔸ᶠ[ℤ, ℚ]ˣ) :
    u ∈ zhatUnits ↔ ∀ v : HeightOneSpectrum ℤ, Valued.v ((u : 𝔸ᶠ[ℤ, ℚ]) v) = 1 := by
  have key : ∀ v : HeightOneSpectrum ℤ, Valued.v ((u : 𝔸ᶠ[ℤ, ℚ]) v) *
      Valued.v (((u⁻¹ : 𝔸ᶠ[ℤ, ℚ]ˣ) : 𝔸ᶠ[ℤ, ℚ]) v) = 1 := by
    intro v
    have h1 : (u : 𝔸ᶠ[ℤ, ℚ]) v * ((u⁻¹ : 𝔸ᶠ[ℤ, ℚ]ˣ) : 𝔸ᶠ[ℤ, ℚ]) v = 1 :=
      congrArg (fun x : 𝔸ᶠ[ℤ, ℚ] => x v) u.val_inv
    rw [← map_mul, h1, map_one]
  constructor
  · intro h v
    have h1 := (HeightOneSpectrum.mem_adicCompletionIntegers ℤ ℚ v).mp (h v).1
    have h2 := (HeightOneSpectrum.mem_adicCompletionIntegers ℤ ℚ v).mp (h v).2
    refine le_antisymm h1 ?_
    rw [← key v]
    exact mul_le_of_le_one_right' h2
  · intro h v
    have h2 := key v
    rw [h v, one_mul] at h2
    exact ⟨(HeightOneSpectrum.mem_adicCompletionIntegers ℤ ℚ v).mpr (h v).le,
      (HeightOneSpectrum.mem_adicCompletionIntegers ℤ ℚ v).mpr h2.le⟩

theorem exists_gen (v : HeightOneSpectrum ℤ) : ∃ g : ℚ, g ≠ 0 ∧
    v.valuation ℚ g = WithZero.exp (-1 : ℤ) ∧
    ∀ w : HeightOneSpectrum ℤ, w ≠ v → w.valuation ℚ g = 1 := by
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal v.asIdeal).principal
  have hg' : v.asIdeal = Ideal.span {g} := hg
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact v.ne_bot (by simpa using hg')
  refine ⟨algebraMap ℤ ℚ g, by simpa using hg0, ?_, ?_⟩
  · rw [← v.intValuation_singleton hg0 hg']
    exact v.valuation_of_algebraMap g
  · intro w hw
    rw [HeightOneSpectrum.valuation_eq_one_iff_notMem]
    intro hm
    apply hw
    have hle : v.asIdeal ≤ w.asIdeal := by
      rw [hg', Ideal.span_singleton_le_iff_mem]; exact hm
    exact (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hle)).symm

theorem exists_rat (u : 𝔸ᶠ[ℤ, ℚ]ˣ) : ∃ q : ℚˣ, ∀ v : HeightOneSpectrum ℤ,
    v.valuation ℚ (q : ℚ) = Valued.v ((u : 𝔸ᶠ[ℤ, ℚ]) v) := by
  classical
  obtain ⟨h0, hfin⟩ := FiniteAdeleRing.isUnit_iff.mp u.isUnit
  rw [Filter.eventually_cofinite] at hfin
  choose g hg0 hg1 hg2 using exists_gen
  let k : HeightOneSpectrum ℤ → ℤ := fun v => -WithZero.log (Valued.v ((u : 𝔸ᶠ[ℤ, ℚ]) v))
  refine ⟨Units.mk0 (∏ v ∈ hfin.toFinset, g v ^ k v)
    (Finset.prod_ne_zero_iff.mpr fun v _ => zpow_ne_zero _ (hg0 v)), fun w => ?_⟩
  have hw0 : Valued.v ((u : 𝔸ᶠ[ℤ, ℚ]) w) ≠ 0 := (Valuation.ne_zero_iff _).mpr (h0 w)
  have hself : w.valuation ℚ (g w ^ k w) = Valued.v ((u : 𝔸ᶠ[ℤ, ℚ]) w) := by
    rw [map_zpow₀, hg1, ← WithZero.exp_zsmul]
    simp [k, WithZero.exp_log hw0]
  rw [Units.val_mk0, map_prod, Finset.prod_eq_single w, hself]
  · intro v _ hv
    rw [map_zpow₀, hg2 v w hv.symm, one_zpow]
  · intro hw
    rw [hself]
    simpa using hw

theorem rat_unit (q : ℚˣ) (h : ∀ v : HeightOneSpectrum ℤ, v.valuation ℚ (q : ℚ) = 1) :
    q = 1 ∨ q = -1 := by
  obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one ℚ (q : ℚ)
    (fun v => (h v).le)
  obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one ℚ ((q : ℚ)⁻¹)
    (fun v => by rw [map_inv₀, h v, inv_one])
  have hab : a * b = 1 := by
    have : (a : ℚ) * b = 1 := by
      have ha' : (a : ℚ) = q := ha
      have hb' : (b : ℚ) = (q : ℚ)⁻¹ := hb
      rw [ha', hb', mul_inv_cancel₀ q.ne_zero]
    exact_mod_cast this
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hab with rfl | rfl
  · left; ext; rw [← ha]; simp
  · right; ext; rw [← ha]; simp

section
variable (p : ℕ) (hp : Nat.Prime p) (N : ℕ)

theorem val_int (v : HeightOneSpectrum ℤ) (n : ℤ) :
    Valued.v ((n : v.adicCompletion ℚ)) = v.intValuation n := by
  rw [← v.valuation_of_algebraMap (K := ℚ), ← val_rat]
  congr 1
  exact (map_intCast (algebraMap ℚ (v.adicCompletion ℚ)) n).symm

theorem val_int_le (n : ℤ) :
    Valued.v ((n : (primePlace p hp).adicCompletion ℚ)) ≤ WithZero.exp (-(N : ℤ)) ↔
      ((n : ℤ) : ZMod (p ^ N)) = 0 := by
  rw [val_int, HeightOneSpectrum.intValuation_le_pow_iff_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
  change n ∈ Ideal.span {(p : ℤ)} ^ N ↔ _
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  simp

theorem approx_unique (x : (primePlace p hp).adicCompletion ℚ) (n m : ℤ)
    (hn : Valued.v (x - n) ≤ WithZero.exp (-(N : ℤ)))
    (hm : Valued.v (x - m) ≤ WithZero.exp (-(N : ℤ))) :
    (n : ZMod (p ^ N)) = m := by
  rw [← sub_eq_zero, ← Int.cast_sub, ← val_int_le p hp N]
  have : ((n - m : ℤ) : (primePlace p hp).adicCompletion ℚ) = (x - m) - (x - n) := by
    push_cast; ring
  rw [this]
  exact (Valuation.map_sub _ _ _).trans (max_le hm hn)

theorem exists_phi : ∃ φ : zhatUnits →* (ZMod (p ^ N))ˣ, ∀ (z : zhatUnits) (n : ℤ),
    Valued.v (((z : 𝔸ᶠ[ℤ, ℚ]ˣ) : 𝔸ᶠ[ℤ, ℚ]) (primePlace p hp) - n) ≤ WithZero.exp (-(N : ℤ)) ↔
      ((φ z : (ZMod (p ^ N))ˣ) : ZMod (p ^ N)) = n := by
  have hz := fun z : zhatUnits => (mem_zhat z.1).mp z.2 (primePlace p hp)
  choose f hf using fun z : zhatUnits => approx N (primePlace p hp) _ (hz z).le
  let φ : zhatUnits →* ZMod (p ^ N) :=
    { toFun := fun z => (f z : ZMod (p ^ N))
      map_one' := by
        have := approx_unique p hp N _ (f 1) 1 (hf 1) (by
          change Valued.v ((1 : (primePlace p hp).adicCompletion ℚ) - _) ≤ _
          simp)
        simpa using this
      map_mul' := by
        intro z w
        rw [← Int.cast_mul]
        refine approx_unique p hp N _ _ _ (hf (z * w)) ?_
        change Valued.v (((z : 𝔸ᶠ[ℤ, ℚ]ˣ) : 𝔸ᶠ[ℤ, ℚ]) (primePlace p hp) *
          ((w : 𝔸ᶠ[ℤ, ℚ]ˣ) : 𝔸ᶠ[ℤ, ℚ]) (primePlace p hp) - _) ≤ _
        have e : ∀ a b : (primePlace p hp).adicCompletion ℚ, a * b - ((f z * f w : ℤ) :
            (primePlace p hp).adicCompletion ℚ) = a * (b - f w) + f w * (a - f z) := by
          intro a b; push_cast; ring
        rw [e]
        refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
        · rw [map_mul, hz z, one_mul]; exact hf w
        · rw [map_mul, val_int]
          exact (mul_le_of_le_one_left' (HeightOneSpectrum.intValuation_le_one _ _)).trans (hf z) }
  refine ⟨φ.toHomUnits, fun z n => ?_⟩
  change _ ↔ (f z : ZMod (p ^ N)) = n
  constructor
  · exact approx_unique p hp N _ _ _ (hf z)
  · intro h
    rw [← sub_eq_zero, ← Int.cast_sub, ← val_int_le p hp N] at h
    have : ((z : 𝔸ᶠ[ℤ, ℚ]ˣ) : 𝔸ᶠ[ℤ, ℚ]) (primePlace p hp) - (n : (primePlace p hp).adicCompletion ℚ)
        = (((z : 𝔸ᶠ[ℤ, ℚ]ˣ) : 𝔸ᶠ[ℤ, ℚ]) (primePlace p hp) - f z) + ((f z - n : ℤ) :
          (primePlace p hp).adicCompletion ℚ) := by push_cast; ring
    rw [this]
    exact (Valuation.map_add _ _ _).trans (max_le (hf z) h)

theorem exists_idele (n : ℤ) (hn : ¬ (p : ℤ) ∣ n) : ∃ z : zhatUnits,
    ((z : 𝔸ᶠ[ℤ, ℚ]ˣ) : 𝔸ᶠ[ℤ, ℚ]) (primePlace p hp) = n := by
  classical
  let g : ∀ v : HeightOneSpectrum ℤ, v.adicCompletion ℚ := fun v =>
    if v = primePlace p hp then (n : v.adicCompletion ℚ) else 1
  have hg : ∀ v, Valued.v (g v) = 1 := by
    intro v
    by_cases h : v = primePlace p hp
    · subst h
      simp only [g, if_true]
      rw [val_int, HeightOneSpectrum.intValuation_eq_one_iff]
      change n ∉ Ideal.span {(p : ℤ)}
      rwa [Ideal.mem_span_singleton]
    · simp [g, h]
  let a : 𝔸ᶠ[ℤ, ℚ] := ⟨g, Filter.Eventually.of_forall fun v => (hg v).le⟩
  have ha : IsUnit a := FiniteAdeleRing.isUnit_iff.mpr
    ⟨fun v => (Valuation.ne_zero_iff Valued.v).mp (by
      change Valued.v (g v) ≠ 0
      rw [hg v]; exact one_ne_zero), Filter.Eventually.of_forall hg⟩
  refine ⟨⟨ha.unit, (mem_zhat _).mpr hg⟩, ?_⟩
  change g _ = _
  simp [g]

end

end OMA_Helpers

open OMA.S_mo_427639 OMA_Helpers IsDedekindDomain in
open scoped IsDedekindDomain.FiniteAdeleRing in
theorem OMA.solution : type_of% @OMA.S_mo_427639.main := by
  intro p hp N hN
  have hlt : 1 < p ^ N := Nat.one_lt_pow (by omega) hp.one_lt
  haveI : NeZero (p ^ N) := ⟨by omega⟩
  suffices H : Nonempty ((𝔸ᶠ[ℤ, ℚ]ˣ ⧸ (levelSubgroup p hp N ⊔ qUnits)) ≃*
        ((ZMod (p ^ N))ˣ ⧸ Subgroup.zpowers (-1 : (ZMod (p ^ N))ˣ))) by
    refine ⟨H, ?_⟩
    rintro ⟨e⟩
    obtain ⟨e'⟩ := H
    have h1 := Nat.card_congr (e'.toEquiv.symm.trans e)
    have h2 := Nat.card_le_card_of_surjective _
      (QuotientGroup.mk'_surjective (Subgroup.zpowers (-1 : (ZMod (p ^ N))ˣ)))
    rw [h1, Nat.card_zmod, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at h2
    exact absurd (Nat.totient_lt _ hlt) (not_lt.mpr h2)
  obtain ⟨φ, hφ⟩ := exists_phi p hp N
  have hV : ∀ z : zhatUnits, (z : 𝔸ᶠ[ℤ, ℚ]ˣ) ∈ levelSubgroup p hp N ↔ φ z = 1 := by
    intro z
    have := hφ z 1
    rw [Int.cast_one, Int.cast_one, Units.val_eq_one] at this
    exact ⟨fun h => this.mp h.2, fun h => ⟨z.2, this.mpr h⟩⟩
  have hneg : (-1 : 𝔸ᶠ[ℤ, ℚ]ˣ) ∈ zhatUnits := by
    rw [mem_zhat]
    intro v
    change Valued.v (-1 : v.adicCompletion ℚ) = 1
    simp
  have hφneg : φ ⟨-1, hneg⟩ = -1 := by
    have := (hφ ⟨-1, hneg⟩ (-1)).mp (by
      change Valued.v ((-1 : (primePlace p hp).adicCompletion ℚ) - _) ≤ _
      simp)
    ext
    simpa using this
  have hφs : Function.Surjective φ := by
    intro a
    have hc := ZMod.val_coe_unit_coprime a
    have hnd : ¬ (p : ℤ) ∣ ((a : ZMod (p ^ N)).val : ℤ) := by
      rw [Int.natCast_dvd_natCast]
      intro h
      exact hp.one_lt.ne' (Nat.dvd_one.mp (hc ▸ Nat.dvd_gcd h (dvd_pow_self p (by omega))))
    obtain ⟨z, hz⟩ := exists_idele p hp _ hnd
    refine ⟨z, ?_⟩
    have := (hφ z ((a : ZMod (p ^ N)).val : ℤ)).mp (by rw [hz]; simp)
    ext
    rw [this]
    simp
  let f : zhatUnits →* (𝔸ᶠ[ℤ, ℚ]ˣ ⧸ (levelSubgroup p hp N ⊔ qUnits)) :=
    (QuotientGroup.mk' _).comp zhatUnits.subtype
  let g : zhatUnits →* ((ZMod (p ^ N))ˣ ⧸ Subgroup.zpowers (-1 : (ZMod (p ^ N))ˣ)) :=
    (QuotientGroup.mk' _).comp φ
  have hg : Function.Surjective g := (QuotientGroup.mk'_surjective _).comp hφs
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective _ x
    obtain ⟨q, hq⟩ := exists_rat u
    let Q : 𝔸ᶠ[ℤ, ℚ]ˣ := Units.map (algebraMap ℚ 𝔸ᶠ[ℤ, ℚ]).toMonoidHom q
    have hQ : Q ∈ qUnits := ⟨q, rfl⟩
    have hz : u * Q⁻¹ ∈ zhatUnits := by
      rw [mem_zhat]
      intro v
      have h1 : ((u * Q⁻¹ : 𝔸ᶠ[ℤ, ℚ]ˣ) : 𝔸ᶠ[ℤ, ℚ]) v * (algebraMap ℚ (v.adicCompletion ℚ) q)
          = (u : 𝔸ᶠ[ℤ, ℚ]) v :=
        congrArg (fun x : 𝔸ᶠ[ℤ, ℚ]ˣ => (x : 𝔸ᶠ[ℤ, ℚ]) v) (inv_mul_cancel_right u Q)
      have h2 := congrArg Valued.v h1
      rw [map_mul, val_rat, ← hq v] at h2
      exact (mul_eq_right₀ ((Valuation.ne_zero_iff _).mpr q.ne_zero)).mp h2
    refine ⟨⟨u * Q⁻¹, hz⟩, ?_⟩
    refine QuotientGroup.eq.mpr ?_
    change (u * Q⁻¹)⁻¹ * u ∈ _
    rw [mul_inv_rev, inv_inv, inv_mul_cancel_right]
    exact Subgroup.mem_sup_right hQ
  have hker : f.ker = g.ker := by
    ext z
    have e1 : z ∈ f.ker ↔ (z : 𝔸ᶠ[ℤ, ℚ]ˣ) ∈ levelSubgroup p hp N ⊔ qUnits :=
      QuotientGroup.eq_one_iff _
    have e2 : z ∈ g.ker ↔ φ z ∈ Subgroup.zpowers (-1 : (ZMod (p ^ N))ˣ) :=
      QuotientGroup.eq_one_iff _
    rw [e1, e2, Subgroup.mem_sup]
    constructor
    · rintro ⟨x, hx, y, ⟨q, rfl⟩, hxy⟩
      have hyz : Units.map (algebraMap ℚ 𝔸ᶠ[ℤ, ℚ]).toMonoidHom q ∈ zhatUnits := by
        have hxy' := eq_inv_mul_iff_mul_eq.mpr hxy
        rw [hxy']
        exact mul_mem (inv_mem hx.1) z.2
      have hq := rat_unit q (fun v => by
        rw [← val_rat]
        exact (mem_zhat _).mp hyz v)
      have hzz : z = ⟨x, hx.1⟩ * ⟨_, hyz⟩ := Subtype.ext hxy.symm
      rw [hzz, map_mul, (hV ⟨x, hx.1⟩).mp hx, one_mul]
      rcases hq with rfl | rfl
      · have : (⟨_, hyz⟩ : zhatUnits) = 1 := Subtype.ext (map_one _)
        rw [this, map_one]; exact one_mem _
      · have : (⟨_, hyz⟩ : zhatUnits) = ⟨-1, hneg⟩ := by
          apply Subtype.ext; ext1; simp
        rw [this, hφneg]; exact Subgroup.mem_zpowers _
    · intro h
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h
      have hm : (-1 : 𝔸ᶠ[ℤ, ℚ]ˣ) ∈ qUnits := ⟨-1, by ext1; simp⟩
      let y : zhatUnits := ⟨-1, hneg⟩ ^ k
      have hy : φ y = φ z := by rw [map_zpow, hφneg, hk]
      refine ⟨((z * y⁻¹ : zhatUnits) : 𝔸ᶠ[ℤ, ℚ]ˣ),
        (hV _).mpr (by rw [map_mul, map_inv, hy, mul_inv_cancel]), (y : 𝔸ᶠ[ℤ, ℚ]ˣ), ?_, ?_⟩
      · exact zpow_mem hm k
      · exact congrArg Subtype.val (inv_mul_cancel_right z y)
  exact ⟨(QuotientGroup.quotientKerEquivOfSurjective f hf).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivOfSurjective g hg))⟩

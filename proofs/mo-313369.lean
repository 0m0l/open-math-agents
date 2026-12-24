import OMAStatements.S_mo_313369
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_313369

namespace X149W4

section Gen
variable {k : Type} [Field k] (B : CechBicomplex k)

theorem totD1_apply (y : B.K10) (z : B.K01) : B.totD1 (y, z) = B.dv1 y - B.dh1 z := by
  simp [CechBicomplex.totD1]

theorem totD0_apply (x : B.K00) : B.totD0 x = (B.dh0 x, B.dv0 x) := rfl

theorem comm_apply (x : B.K00) : B.dv1 (B.dh0 x) = B.dh1 (B.dv0 x) :=
  LinearMap.congr_fun B.comm x

theorem d1_0_val (x : B.E1_00) : (B.d1_0 x).1 = B.dh0 x.1 := rfl

theorem d1_1_mk (z : B.K01) :
    B.d1_1 (Submodule.Quotient.mk z) = Submodule.Quotient.mk (B.dh1 z) := rfl

noncomputable def e0 : B.H0Tot ≃ₗ[k] B.E2_00 where
  toFun x := ⟨⟨x.1, by
      have h := x.2; rw [LinearMap.mem_ker, totD0_apply] at h
      exact LinearMap.mem_ker.2 (congrArg Prod.snd h)⟩, by
      have h := x.2; rw [LinearMap.mem_ker, totD0_apply] at h
      rw [LinearMap.mem_ker]; apply Subtype.ext; exact congrArg Prod.fst h⟩
  invFun y := ⟨y.1.1, by
      rw [LinearMap.mem_ker, totD0_apply]
      have h1 := y.1.2; have h2 := y.2
      rw [LinearMap.mem_ker] at h1 h2
      have h3 : B.dh0 y.1.1 = 0 := congrArg Subtype.val h2
      exact Prod.ext h3 h1⟩
  map_add' x y := rfl
  map_smul' c x := rfl
  left_inv x := rfl
  right_inv y := rfl

theorem range_d1_1 : LinearMap.range B.d1_1 =
    (LinearMap.range B.totD1).map (LinearMap.range B.dv1).mkQ := by
  apply le_antisymm
  · rintro _ ⟨q, rfl⟩
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ q
    refine ⟨B.totD1 (0, -z), ⟨_, rfl⟩, ?_⟩
    rw [totD1_apply]
    simp [d1_1_mk]
  · rintro _ ⟨w, ⟨⟨y, z⟩, rfl⟩, rfl⟩
    refine ⟨Submodule.Quotient.mk (-z), ?_⟩
    rw [d1_1_mk, totD1_apply]
    simp only [Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]
    refine ⟨-y, ?_⟩
    simp only [map_neg]
    abel

noncomputable def e2 : B.H2Tot ≃ₗ[k] B.E2_11 :=
  ((Submodule.quotEquivOfEq _ _ (range_d1_1 B)).trans
    (Submodule.quotientQuotientEquivQuotient (LinearMap.range B.dv1) (LinearMap.range B.totD1)
      (by rintro _ ⟨y, rfl⟩; exact ⟨(y, 0), by rw [totD1_apply]; simp⟩))).symm

noncomputable def iota0 : B.E1_10 →ₗ[k] LinearMap.ker B.totD1 :=
  ((LinearMap.inl k B.K10 B.K01).comp (LinearMap.ker B.dv1).subtype).codRestrict _ (by
    intro y
    rw [LinearMap.mem_ker]
    simp only [LinearMap.comp_apply, LinearMap.inl_apply, Submodule.coe_subtype]
    rw [totD1_apply, LinearMap.mem_ker.1 y.2]; simp)

noncomputable def iotaM : B.E2_10 →ₗ[k] B.H1Tot :=
  Submodule.liftQ _ ((Submodule.mkQ _).comp (iota0 B)) (by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    refine ⟨x.1, ?_⟩
    rw [totD0_apply, LinearMap.mem_ker.1 x.2]
    rfl)

noncomputable def pi0 : LinearMap.ker B.totD1 →ₗ[k] B.E2_01 :=
  ((Submodule.mkQ _).comp ((LinearMap.snd k B.K10 B.K01).comp
    (LinearMap.ker B.totD1).subtype)).codRestrict _ (by
    rintro ⟨⟨y, z⟩, h⟩
    rw [LinearMap.mem_ker, totD1_apply, sub_eq_zero] at h
    rw [LinearMap.mem_ker]
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.snd_apply,
      Submodule.mkQ_apply, d1_1_mk]
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨y, h⟩)

noncomputable def piM : B.H1Tot →ₗ[k] B.E2_01 :=
  Submodule.liftQ _ (pi0 B) (by
    rintro ⟨⟨y, z⟩, h⟩ hm
    rw [Submodule.mem_comap] at hm
    obtain ⟨x, hx⟩ := hm
    rw [totD0_apply] at hx
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    simp only [pi0, LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearMap.snd_apply, Submodule.mkQ_apply, ZeroMemClass.coe_zero]
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨x, congrArg Prod.snd hx⟩)

theorem iotaM_inj : Function.Injective (iotaM B) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro q hq
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
  rw [LinearMap.mem_ker] at hq
  simp only [iotaM, Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.comp_apply,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hq
  obtain ⟨x, hx⟩ := hq
  rw [totD0_apply] at hx
  simp only [iota0, LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.coe_subtype,
    LinearMap.inl_apply, Prod.mk.injEq] at hx
  rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨⟨x, LinearMap.mem_ker.2 hx.2⟩, ?_⟩
  apply Subtype.ext
  rw [d1_0_val]
  exact hx.1

theorem piM_surj : Function.Surjective (piM B) := by
  rintro ⟨q, hq⟩
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ q
  rw [LinearMap.mem_ker, Submodule.mkQ_apply, d1_1_mk, Submodule.Quotient.mk_eq_zero] at hq
  obtain ⟨y, hy⟩ := hq
  refine ⟨Submodule.Quotient.mk ⟨(y, z), by rw [LinearMap.mem_ker, totD1_apply, hy, sub_self]⟩, ?_⟩
  rfl

theorem iota_pi_exact : LinearMap.range (iotaM B) = LinearMap.ker (piM B) := by
  apply le_antisymm
  · rintro _ ⟨q, rfl⟩
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    show Submodule.Quotient.mk (0 : B.K01) = 0
    exact Submodule.Quotient.mk_zero _
  · intro h hh
    obtain ⟨⟨⟨y, z⟩, hyz⟩, rfl⟩ := Submodule.mkQ_surjective _ h
    rw [LinearMap.mem_ker] at hh
    have hz := congrArg Subtype.val hh
    change Submodule.Quotient.mk z = 0 at hz
    rw [Submodule.Quotient.mk_eq_zero] at hz
    obtain ⟨x, rfl⟩ := hz
    have hyz' := hyz
    rw [LinearMap.mem_ker, totD1_apply, sub_eq_zero, ← comm_apply] at hyz'
    refine ⟨Submodule.Quotient.mk ⟨y - B.dh0 x, by
      rw [LinearMap.mem_ker, map_sub, hyz', sub_self]⟩, ?_⟩
    simp only [iotaM, Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.comp_apply]
    rw [Submodule.Quotient.eq, Submodule.mem_comap]
    refine ⟨-x, ?_⟩
    rw [totD0_apply]
    simp [iota0]

theorem split_equiv {A H C : Type} [AddCommGroup A] [Module k A] [AddCommGroup H]
    [Module k H] [AddCommGroup C] [Module k C] (ι : A →ₗ[k] H) (π : H →ₗ[k] C)
    (hi : Function.Injective ι) (hp : Function.Surjective π)
    (he : LinearMap.range ι = LinearMap.ker π) : Nonempty (H ≃ₗ[k] A × C) := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective π (LinearMap.range_eq_top.2 hp)
  have hs' : ∀ c, π (s c) = c := fun c => LinearMap.congr_fun hs c
  have hpi : ∀ a, π (ι a) = 0 := fun a => by
    have : ι a ∈ LinearMap.ker π := he ▸ LinearMap.mem_range_self ι a
    exact this
  refine ⟨(LinearEquiv.ofBijective (ι.coprod s) ⟨?_, ?_⟩).symm⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨a, c⟩ h
    rw [LinearMap.mem_ker, LinearMap.coprod_apply] at h
    have hc : c = 0 := by
      have := congrArg π h
      rw [map_add, hpi, hs', zero_add, map_zero] at this
      exact this
    subst hc
    rw [map_zero, add_zero] at h
    have : a = 0 := hi (by rw [h, map_zero])
    rw [this]; rfl
  · intro h
    have hm : h - s (π h) ∈ LinearMap.range ι := by
      rw [he, LinearMap.mem_ker, map_sub, hs', sub_self]
    obtain ⟨a, ha⟩ := hm
    exact ⟨(a, π h), by rw [LinearMap.coprod_apply, ha]; abel⟩

theorem gen_part :
      Nonempty (B.H0Tot ≃ₗ[k] B.E2_00) ∧
      Nonempty (B.H2Tot ≃ₗ[k] B.E2_11) ∧
      (∃ (ι : B.E2_10 →ₗ[k] B.H1Tot) (π : B.H1Tot →ₗ[k] B.E2_01),
        Function.Injective ι ∧ Function.Surjective π ∧
        LinearMap.range ι = LinearMap.ker π) ∧
      Nonempty (B.H1Tot ≃ₗ[k] B.E2_10 × B.E2_01) :=
  ⟨⟨e0 B⟩, ⟨e2 B⟩, ⟨iotaM B, piM B, iotaM_inj B, piM_surj B, iota_pi_exact B⟩,
    split_equiv _ _ (iotaM_inj B) (piM_surj B) (iota_pi_exact B)⟩

end Gen
section Conc
variable {k : Type} [Field k]

theorem filt_supp (f : ℤ × ℤ →₀ k) (P Q R : ℤ × ℤ → Prop) [DecidablePred Q]
    (hf : ∀ m ∈ f.support, P m) (h : ∀ m, P m → Q m → R m) :
    ∀ m ∈ (f.filter Q).support, R m := by
  intro m hm
  rw [Finsupp.support_filter, Finset.mem_filter] at hm
  exact h m (hf m hm.1) hm.2

theorem nfilt_supp (f : ℤ × ℤ →₀ k) (P Q R : ℤ × ℤ → Prop) [DecidablePred Q]
    (hf : ∀ m ∈ f.support, P m) (h : ∀ m, P m → Q m → R m) :
    ∀ m ∈ (-(f.filter Q)).support, R m := by
  rw [Finsupp.support_neg]
  exact filt_supp f P Q R hf h

theorem zero_out {P : ℤ × ℤ → Prop} (f : laurentSub k P) (m : ℤ × ℤ) (h : ¬ P m) :
    (f : ℤ × ℤ →₀ k) m = 0 := by
  by_contra hc
  exact h (f.2 m (Finsupp.mem_support_iff.2 hc))

theorem zero_out' {f : ℤ × ℤ →₀ k} {P : ℤ × ℤ → Prop} (hf : ∀ m ∈ f.support, P m)
    (m : ℤ × ℤ) (h : ¬ P m) : f m = 0 := by
  by_contra hc
  exact h (hf m (Finsupp.mem_support_iff.2 hc))

noncomputable abbrev LB (k : Type) [Field k] (a b : ℤ) := lineBundleP1xP1 k a b

theorem LB_dv0 (a b : ℤ) (x : (LB k a b).K00) :
    (LB k a b).dv0 x = (⟨x.1.2.1 - x.1.1.1, fun m hm => by
            rcases Finset.mem_union.mp (Finsupp.support_sub hm) with h | h
            · exact (x.1.2.2 m h).1
            · exact (x.1.1.2 m h).1⟩,
         ⟨x.2.2.1 - x.2.1.1, fun m hm => by
            rcases Finset.mem_union.mp (Finsupp.support_sub hm) with h | h
            · exact (x.2.2.2 m h).1
            · exact (x.2.1.2 m h).1⟩) := rfl

theorem single_supp (P : ℤ × ℤ → Prop) (m0 : ℤ × ℤ) (c : k) (h : P m0) :
    Finsupp.single m0 c ∈ laurentSub k P := by
  show ∀ m ∈ (Finsupp.single m0 c).support, P m
  intro m hm
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hm)]; exact h

theorem quot_equiv_k {V : Type} [AddCommGroup V] [Module k V] (S : Submodule k V)
    (φ : V →ₗ[k] k) (h1 : ∀ s ∈ S, φ s = 0) (h2 : ∀ v, φ v = 0 → v ∈ S) (v0 : V)
    (h3 : φ v0 = 1) : Nonempty ((V ⧸ S) ≃ₗ[k] k) := by
  have hS : S = LinearMap.ker φ := le_antisymm (fun s hs => h1 s hs) (fun v hv => h2 v hv)
  have hsurj : Function.Surjective φ := fun c =>
    ⟨c • v0, by rw [map_smul, h3, smul_eq_mul, mul_one]⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hS).trans (φ.quotKerEquivOfSurjective hsurj)⟩

theorem ker_equiv_k {V Q : Type} [AddCommGroup V] [Module k V] [AddCommGroup Q] [Module k Q]
    (S : Submodule k V) (L : (V ⧸ S) →ₗ[k] Q) (φ : V →ₗ[k] k) (h1 : ∀ s ∈ S, φ s = 0)
    (h2 : ∀ v, L (Submodule.Quotient.mk v) = 0 → φ v = 0 → v ∈ S) (v0 : V)
    (h3 : L (Submodule.Quotient.mk v0) = 0) (h4 : φ v0 = 1) :
    Nonempty (LinearMap.ker L ≃ₗ[k] k) := by
  let ψ : LinearMap.ker L →ₗ[k] k := (S.liftQ φ (fun s hs => h1 s hs)).comp (LinearMap.ker L).subtype
  refine ⟨LinearEquiv.ofBijective ψ ⟨?_, ?_⟩⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨q, hq⟩ hψ
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
    rw [Submodule.mem_bot]
    apply Subtype.ext
    show Submodule.Quotient.mk v = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact h2 v hq hψ
  · intro c
    refine ⟨c • ⟨Submodule.Quotient.mk v0, h3⟩, ?_⟩
    rw [map_smul]
    show c • φ v0 = c
    rw [h4, smul_eq_mul, mul_one]

theorem ker_subsing {V Q : Type} [AddCommGroup V] [Module k V] [AddCommGroup Q] [Module k Q]
    (S : Submodule k V) (L : (V ⧸ S) →ₗ[k] Q)
    (h : ∀ v, L (Submodule.Quotient.mk v) = 0 → v ∈ S) : Subsingleton (LinearMap.ker L) := by
  constructor
  suffices ∀ x : LinearMap.ker L, x = 0 by intro x y; rw [this x, this y]
  rintro ⟨q, hq⟩
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
  apply Subtype.ext
  show Submodule.Quotient.mk v = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact h v hq

theorem B1a (y : (LB k (-2) 0).K10) (hy : (LB k (-2) 0).dv1 y = 0)
    (h0 : (y.1 : ℤ × ℤ →₀ k) (-1, 0) = 0) :
    ∃ x, (LB k (-2) 0).dv0 x = 0 ∧ (LB k (-2) 0).dh0 x = y := by
  have hy' : (y.2 : ℤ × ℤ →₀ k) = y.1 := sub_eq_zero.1 hy
  have hf : ∀ m ∈ (y.1 : ℤ × ℤ →₀ k).support, 0 ≤ m.2 ∧ m.2 ≤ (0:ℤ) := fun m hm =>
    ⟨y.1.2 m hm, y.2.2 m (hy' ▸ hm)⟩
  set f : ℤ × ℤ →₀ k := y.1.1 with hfdef
  refine ⟨((⟨-(f.filter (fun m => 0 ≤ m.1)), nfilt_supp f _ _ _ hf (fun m h1 h2 => ⟨h2, h1.1⟩)⟩,
            ⟨-(f.filter (fun m => 0 ≤ m.1)), nfilt_supp f _ _ _ hf (fun m h1 h2 => ⟨h2, h1.2⟩)⟩),
           (⟨f.filter (fun m => m.1 ≤ -2), filt_supp f _ _ _ hf (fun m h1 h2 => ⟨h2, h1.1⟩)⟩,
            ⟨f.filter (fun m => m.1 ≤ -2), filt_supp f _ _ _ hf (fun m h1 h2 => ⟨h2, h1.2⟩)⟩)),
            ?_, ?_⟩
  · apply Prod.ext <;> apply Subtype.ext <;> exact sub_self _
  · have key : f.filter (fun m => m.1 ≤ -2) - -(f.filter (fun m => 0 ≤ m.1)) = f := by
      ext m
      by_cases h1 : m.1 ≤ -2
      · have h2 : ¬ 0 ≤ m.1 := by omega
        simp [h1, h2]
      · by_cases h2 : 0 ≤ m.1
        · simp [h1, h2]
        · have hm1 : m.1 = -1 := by omega
          have : f m = 0 := by
            by_contra hc
            have := hf m (Finsupp.mem_support_iff.2 hc)
            have hm : m = (-1, 0) := Prod.ext hm1 (by omega)
            rw [hm] at hc; exact hc h0
          simp [h1, h2, this]
    apply Prod.ext <;> apply Subtype.ext
    · exact key
    · exact key.trans hy'.symm

noncomputable def phi10 (a b : ℤ) (m0 : ℤ × ℤ) : (LB k a b).E1_10 →ₗ[k] k where
  toFun y := (y.1.1 : ℤ × ℤ →₀ k) m0
  map_add' _ _ := Finsupp.add_apply _ _ _
  map_smul' _ _ := Finsupp.smul_apply _ _ _

theorem B1_E2_10 : Nonempty ((LB k (-2) 0).E2_10 ≃ₗ[k] k) := by
  refine quot_equiv_k _ (phi10 (-2) 0 (-1, 0)) ?_ ?_
    ⟨(⟨Finsupp.single (-1, 0) 1, single_supp _ _ _ (by norm_num)⟩,
      ⟨Finsupp.single (-1, 0) 1, single_supp _ _ _ (by norm_num)⟩), sub_self _⟩
    (Finsupp.single_eq_same)
  · rintro _ ⟨x, rfl⟩
    show ((x.1.2.1.1 : ℤ × ℤ →₀ k) - x.1.1.1.1) (-1, 0) = 0
    rw [Finsupp.sub_apply, zero_out _ _ (by norm_num), zero_out _ _ (by norm_num), sub_zero]
  · intro v hv
    obtain ⟨x, hx1, hx2⟩ := B1a v.1 v.2 hv
    exact ⟨⟨x, hx1⟩, Subtype.ext hx2⟩

theorem B2a (a : ℤ) (y : (LB k a (-2)).K10) (hy : (LB k a (-2)).dv1 y = 0) : y = 0 := by
  have hy' : (y.2 : ℤ × ℤ →₀ k) = y.1 := sub_eq_zero.1 hy
  have h1 : (y.1 : ℤ × ℤ →₀ k) = 0 := by
    ext m
    by_cases hm : 0 ≤ m.2
    · rw [← hy', zero_out _ _ (by omega)]; rfl
    · rw [zero_out _ _ hm]; rfl
  apply Prod.ext <;> apply Subtype.ext
  · exact h1
  · exact hy'.trans h1

theorem sub_quot {V : Type} [AddCommGroup V] [Module k V] [Subsingleton V] (S : Submodule k V) :
    Subsingleton (V ⧸ S) := by
  constructor
  intro p q
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ p
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
  rw [Subsingleton.elim x y]

theorem B2_E1_10 (a : ℤ) : Subsingleton (LB k a (-2)).E1_10 := by
  constructor
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  apply Subtype.ext
  show x = y
  rw [B2a a x hx, B2a a y hy]

theorem B2_E2_10 (a : ℤ) : Subsingleton (LB k a (-2)).E2_10 := by
  have := B2_E1_10 (k := k) a
  exact sub_quot _

theorem split_h (f : ℤ × ℤ →₀ k) :
    f.filter (fun m => m.2 < 0) - -(f.filter (fun m => 0 ≤ m.2)) = f := by
  ext m
  by_cases h : 0 ≤ m.2
  · have h' : ¬ m.2 < 0 := by omega
    simp [h, h']
  · have h' : m.2 < 0 := by omega
    simp [h, h']

theorem B1b (a : ℤ) (t : (LB k a 0).K01) : ∃ x, (LB k a 0).dv0 x = t := by
  have hf1 : ∀ m ∈ (t.1.1 : ℤ × ℤ →₀ k).support, 0 ≤ m.1 := t.1.2
  have hf2 : ∀ m ∈ (t.2.1 : ℤ × ℤ →₀ k).support, m.1 ≤ a := t.2.2
  refine ⟨((⟨-((t.1.1 : ℤ × ℤ →₀ k).filter (fun m => 0 ≤ m.2)),
              nfilt_supp _ _ _ _ hf1 (fun m h1 h2 => ⟨h1, h2⟩)⟩,
            ⟨(t.1.1 : ℤ × ℤ →₀ k).filter (fun m => m.2 < 0),
              filt_supp _ _ _ _ hf1 (fun m h1 h2 => ⟨h1, by omega⟩)⟩),
           (⟨-((t.2.1 : ℤ × ℤ →₀ k).filter (fun m => 0 ≤ m.2)),
              nfilt_supp _ _ _ _ hf2 (fun m h1 h2 => ⟨h1, h2⟩)⟩,
            ⟨(t.2.1 : ℤ × ℤ →₀ k).filter (fun m => m.2 < 0),
              filt_supp _ _ _ _ hf2 (fun m h1 h2 => ⟨h1, by omega⟩)⟩)), ?_⟩
  apply Prod.ext <;> apply Subtype.ext
  · exact split_h _
  · exact split_h _

theorem split_v (f : ℤ × ℤ →₀ k) (hrow : ∀ m : ℤ × ℤ, m.2 = -1 → f m = 0) :
    f.filter (fun m => m.2 ≤ -2) - -(f.filter (fun m => 0 ≤ m.2)) = f := by
  ext m
  by_cases h : 0 ≤ m.2
  · have h' : ¬ m.2 ≤ -2 := by omega
    simp [h, h']
  · by_cases h' : m.2 ≤ -2
    · simp [h, h']
    · simp [h, h', hrow m (by omega)]

theorem B2b (a : ℤ) (ha : a ≤ 0) (t : (LB k a (-2)).K01) (u : (LB k a (-2)).K10)
    (hu : (LB k a (-2)).dv1 u = (LB k a (-2)).dh1 t)
    (h0 : a < 0 ∨ (t.1.1 : ℤ × ℤ →₀ k) (0, -1) = 0) : ∃ x, (LB k a (-2)).dv0 x = t := by
  have hf1 : ∀ m ∈ (t.1.1 : ℤ × ℤ →₀ k).support, 0 ≤ m.1 := t.1.2
  have hf2 : ∀ m ∈ (t.2.1 : ℤ × ℤ →₀ k).support, m.1 ≤ a := t.2.2
  have hu' : (u.2.1 : ℤ × ℤ →₀ k) - u.1.1 = t.2.1 - t.1.1 := hu
  have heq : ∀ m : ℤ × ℤ, m.2 = -1 → (t.2.1 : ℤ × ℤ →₀ k) m = t.1.1 m := by
    intro m hm
    have := congrArg (fun g : ℤ × ℤ →₀ k => g m) hu'
    simp only [Finsupp.coe_sub, Pi.sub_apply] at this
    rw [zero_out u.1 m (by omega), zero_out u.2 m (by omega), sub_zero] at this
    exact (sub_eq_zero.1 this.symm)
  have hr1 : ∀ m : ℤ × ℤ, m.2 = -1 → (t.1.1 : ℤ × ℤ →₀ k) m = 0 := by
    intro m hm
    rcases lt_trichotomy m.1 0 with h | h | h
    · exact zero_out t.1 m (by omega)
    · rcases h0 with h0 | h0
      · rw [← heq m hm]; exact zero_out t.2 m (by omega)
      · have : m = (0, -1) := Prod.ext h hm
        rw [this]; exact h0
    · rw [← heq m hm]; exact zero_out t.2 m (by omega)
  have hr2 : ∀ m : ℤ × ℤ, m.2 = -1 → (t.2.1 : ℤ × ℤ →₀ k) m = 0 := fun m hm =>
    (heq m hm).trans (hr1 m hm)
  refine ⟨((⟨-((t.1.1 : ℤ × ℤ →₀ k).filter (fun m => 0 ≤ m.2)),
              nfilt_supp _ _ _ _ hf1 (fun m h1 h2 => ⟨h1, h2⟩)⟩,
            ⟨(t.1.1 : ℤ × ℤ →₀ k).filter (fun m => m.2 ≤ -2),
              filt_supp _ _ _ _ hf1 (fun m h1 h2 => ⟨h1, h2⟩)⟩),
           (⟨-((t.2.1 : ℤ × ℤ →₀ k).filter (fun m => 0 ≤ m.2)),
              nfilt_supp _ _ _ _ hf2 (fun m h1 h2 => ⟨h1, h2⟩)⟩,
            ⟨(t.2.1 : ℤ × ℤ →₀ k).filter (fun m => m.2 ≤ -2),
              filt_supp _ _ _ _ hf2 (fun m h1 h2 => ⟨h1, h2⟩)⟩)), ?_⟩
  apply Prod.ext <;> apply Subtype.ext
  · exact split_v _ hr1
  · exact split_v _ hr2

theorem B1_E2_01 (a : ℤ) : Subsingleton (LB k a 0).E2_01 :=
  ker_subsing _ _ (fun v _ => B1b a v)

noncomputable def phi01 (a b : ℤ) (m0 : ℤ × ℤ) : (LB k a b).K01 →ₗ[k] k where
  toFun t := (t.1.1 : ℤ × ℤ →₀ k) m0
  map_add' _ _ := Finsupp.add_apply _ _ _
  map_smul' _ _ := Finsupp.smul_apply _ _ _

noncomputable def v01 : (LB k 0 (-2)).K01 :=
  (⟨Finsupp.single (0, -1) 1, single_supp _ _ _ (by norm_num)⟩,
      ⟨Finsupp.single (0, -1) 1, single_supp _ _ _ (by norm_num)⟩)

theorem B2_E2_01 : Nonempty ((LB k 0 (-2)).E2_01 ≃ₗ[k] k) := by
  refine ker_equiv_k _ _ (phi01 0 (-2) (0, -1)) ?_ ?_ v01 ?_ Finsupp.single_eq_same
  · rintro _ ⟨x, rfl⟩
    show ((x.1.2.1 : ℤ × ℤ →₀ k) - x.1.1.1) (0, -1) = 0
    rw [Finsupp.sub_apply, zero_out _ _ (by norm_num), zero_out _ _ (by norm_num), sub_zero]
  · intro v hv h0
    rw [CechBicomplex.d1_1, Submodule.liftQ_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hv
    obtain ⟨u, hu⟩ := hv
    obtain ⟨x, hx⟩ := B2b 0 le_rfl v u hu (Or.inr h0)
    exact ⟨x, hx⟩
  · rw [d1_1_mk, Submodule.Quotient.mk_eq_zero]
    exact ⟨0, by rw [map_zero]; exact (sub_self _).symm⟩

theorem B3_E2_01 : Subsingleton (LB k (-2) (-2)).E2_01 := by
  refine ker_subsing _ _ (fun v hv => ?_)
  rw [d1_1_mk, Submodule.Quotient.mk_eq_zero] at hv
  obtain ⟨u, hu⟩ := hv
  obtain ⟨x, hx⟩ := B2b (-2) (by norm_num) v u hu (Or.inl (by norm_num))
  exact ⟨x, hx⟩

theorem B3_H1 : Subsingleton (LB k (-2) (-2)).H1Tot := by
  obtain ⟨e⟩ := (gen_part (LB k (-2) (-2))).2.2.2
  have := B2_E2_10 (k := k) (-2)
  have := B3_E2_01 (k := k)
  exact e.toEquiv.subsingleton

theorem LB_totD1 (a b : ℤ) (y : (LB k a b).K10) (z : (LB k a b).K01) :
    ((LB k a b).totD1 (y, z) : ℤ × ℤ →₀ k) = ((y.2.1 : ℤ × ℤ →₀ k) - y.1.1) - (z.2.1 - z.1.1) := by
  rw [totD1_apply]; rfl

noncomputable def phi11 (a b : ℤ) (m0 : ℤ × ℤ) : (LB k a b).K11 →ₗ[k] k where
  toFun w := (show ℤ × ℤ →₀ k from w) m0
  map_add' _ _ := Finsupp.add_apply _ _ _
  map_smul' _ _ := Finsupp.smul_apply _ _ _

noncomputable def v11 : (LB k (-2) (-2)).K11 := Finsupp.single (-1, -1) 1

theorem B3_H2 : Nonempty ((LB k (-2) (-2)).H2Tot ≃ₗ[k] k) := by
  refine quot_equiv_k _ (phi11 (-2) (-2) (-1, -1)) ?_ ?_ v11
    (by show (Finsupp.single ((-1 : ℤ), (-1 : ℤ)) (1 : k)) (-1, -1) = 1; exact Finsupp.single_eq_same)
  · rintro _ ⟨⟨y, z⟩, rfl⟩
    refine (congrArg (fun g : ℤ × ℤ →₀ k => g (-1, -1)) (LB_totD1 (-2) (-2) y z)).trans ?_
    simp only [Finsupp.coe_sub, Pi.sub_apply]
    rw [zero_out y.1 _ (by norm_num), zero_out y.2 _ (by norm_num),
      zero_out z.1 _ (by norm_num), zero_out z.2 _ (by norm_num)]
    simp
  · intro w0 hw
    obtain ⟨w, rfl⟩ : ∃ w : ℤ × ℤ →₀ k, w = w0 := ⟨w0, rfl⟩
    have hw' : w (-1, -1) = 0 := hw
    have htriv : ∀ m ∈ w.support, True := fun _ _ => trivial
    let y : (LB k (-2) (-2)).K10 :=
      (⟨-((w : ℤ × ℤ →₀ k).filter (fun m => 0 ≤ m.2)),
          nfilt_supp _ _ _ _ htriv (fun m _ h2 => h2)⟩,
       ⟨(w : ℤ × ℤ →₀ k).filter (fun m => m.2 ≤ -2),
          filt_supp _ _ _ _ htriv (fun m _ h2 => h2)⟩)
    let z : (LB k (-2) (-2)).K01 :=
      (⟨(w : ℤ × ℤ →₀ k).filter (fun m => m.2 = -1 ∧ 0 ≤ m.1),
          filt_supp _ _ _ _ htriv (fun m _ h2 => h2.2)⟩,
       ⟨-((w : ℤ × ℤ →₀ k).filter (fun m => m.2 = -1 ∧ m.1 ≤ -2)),
          nfilt_supp _ _ _ _ htriv (fun m _ h2 => h2.2)⟩)
    refine ⟨(y, z), ?_⟩
    refine (LB_totD1 (-2) (-2) y z).trans ?_
    apply Finsupp.ext
    intro m
    simp only [y, z, Finsupp.coe_sub, Finsupp.coe_neg, Pi.sub_apply, Pi.neg_apply,
      Finsupp.filter_apply]
    by_cases h1 : 0 ≤ m.2
    · have h2 : ¬ m.2 ≤ -2 := by omega
      have h3 : ¬ m.2 = -1 := by omega
      simp [h1, h2, h3]
    · by_cases h2 : m.2 ≤ -2
      · have h3 : ¬ m.2 = -1 := by omega
        simp [h1, h2, h3]
      · have h3 : m.2 = -1 := by omega
        by_cases h4 : 0 ≤ m.1
        · have h5 : ¬ m.1 ≤ -2 := by omega
          simp [h3, h4, h5]
        · by_cases h5 : m.1 ≤ -2
          · simp [h3, h4, h5]
          · have hm : m = (-1, -1) := Prod.ext (by omega) h3
            subst hm
            simp [hw']

theorem B3_E2_11 : Nonempty ((LB k (-2) (-2)).E2_11 ≃ₗ[k] k) := by
  obtain ⟨e⟩ := B3_H2 (k := k)
  exact ⟨(e2 _).symm.trans e⟩

noncomputable abbrev DS (k : Type) [Field k] :=
  CechBicomplex.directSum (LB k (-2) 0) (LB k 0 (-2))

noncomputable def phiDS10 : (DS k).E1_10 →ₗ[k] k where
  toFun y := (y.1.1.1.1 : ℤ × ℤ →₀ k) (-1, 0)
  map_add' _ _ := Finsupp.add_apply _ _ _
  map_smul' _ _ := Finsupp.smul_apply _ _ _

noncomputable def p10 : (LB k (-2) 0).K10 :=
  (⟨Finsupp.single (-1, 0) 1, single_supp _ _ _ (by norm_num)⟩,
      ⟨Finsupp.single (-1, 0) 1, single_supp _ _ _ (by norm_num)⟩)

noncomputable def vDS10 : (DS k).E1_10 :=
  ⟨(p10, 0), LinearMap.mem_ker.2 (Prod.ext (sub_self _) (map_zero (LB k 0 (-2)).dv1))⟩

theorem DS_E2_10 : Nonempty ((DS k).E2_10 ≃ₗ[k] k) := by
  refine quot_equiv_k _ phiDS10 ?_ ?_ vDS10
    (by show (Finsupp.single ((-1 : ℤ), (0 : ℤ)) (1 : k)) (-1, 0) = 1; exact Finsupp.single_eq_same)
  · rintro _ ⟨x, rfl⟩
    show ((x.1.1.2.1.1 : ℤ × ℤ →₀ k) - x.1.1.1.1.1) (-1, 0) = 0
    rw [Finsupp.sub_apply, zero_out _ _ (by norm_num), zero_out _ _ (by norm_num), sub_zero]
  · intro v hv
    have hk := LinearMap.mem_ker.1 v.2
    have hv1 : (LB k (-2) 0).dv1 v.1.1 = 0 := congrArg Prod.fst hk
    have hv2 : (LB k 0 (-2)).dv1 v.1.2 = 0 := congrArg Prod.snd hk
    have h2 := B2a 0 v.1.2 hv2
    obtain ⟨x1, hx1, hx2⟩ := B1a v.1.1 hv1 hv
    refine ⟨⟨(x1, 0), LinearMap.mem_ker.2 (Prod.ext hx1 (map_zero (LB k 0 (-2)).dv0))⟩, ?_⟩
    exact Subtype.ext (Prod.ext hx2 ((map_zero (LB k 0 (-2)).dh0).trans h2.symm))

noncomputable def phiDS01 : (DS k).K01 →ₗ[k] k where
  toFun t := (t.2.1.1 : ℤ × ℤ →₀ k) (0, -1)
  map_add' _ _ := Finsupp.add_apply _ _ _
  map_smul' _ _ := Finsupp.smul_apply _ _ _

noncomputable def vDS01 : (DS k).K01 := (0, v01)

theorem DS_E2_01 : Nonempty ((DS k).E2_01 ≃ₗ[k] k) := by
  refine ker_equiv_k _ _ phiDS01 ?_ ?_ vDS01 ?_ Finsupp.single_eq_same
  · rintro _ ⟨x, rfl⟩
    show ((x.2.1.2.1 : ℤ × ℤ →₀ k) - x.2.1.1.1) (0, -1) = 0
    rw [Finsupp.sub_apply, zero_out _ _ (by norm_num), zero_out _ _ (by norm_num), sub_zero]
  · intro v hv h0
    rw [d1_1_mk, Submodule.Quotient.mk_eq_zero] at hv
    obtain ⟨u, hu⟩ := hv
    have hu2 : (LB k 0 (-2)).dv1 u.2 = (LB k 0 (-2)).dh1 v.2 := congrArg Prod.snd hu
    obtain ⟨x2, hx2⟩ := B2b 0 le_rfl v.2 u.2 hu2 (Or.inr h0)
    obtain ⟨x1, hx1⟩ := B1b (-2) v.1
    exact ⟨(x1, x2), Prod.ext hx1 hx2⟩
  · rw [d1_1_mk, Submodule.Quotient.mk_eq_zero]
    refine ⟨0, ?_⟩
    rw [map_zero]
    exact Prod.ext (map_zero (LB k (-2) 0).dh1).symm (sub_self _).symm

theorem DS_H1 : Nonempty ((DS k).H1Tot ≃ₗ[k] k × k) := by
  obtain ⟨e⟩ := (gen_part (DS k)).2.2.2
  obtain ⟨e1⟩ := DS_E2_10 (k := k)
  obtain ⟨e2'⟩ := DS_E2_01 (k := k)
  exact ⟨e.trans (LinearEquiv.prodCongr e1 e2')⟩

theorem prod_sub {A C : Type} [AddCommGroup A] [Module k A] [AddCommGroup C] [Module k C]
    [Subsingleton C] (e : A ≃ₗ[k] k) : Nonempty ((A × C) ≃ₗ[k] k) := by
  let f : (A × C) ≃ₗ[k] A :=
    { toFun := Prod.fst, invFun := fun a => (a, 0), map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl, left_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _),
      right_inv := fun _ => rfl }
  exact ⟨f.trans e⟩

theorem sub_prod {A C : Type} [AddCommGroup A] [Module k A] [AddCommGroup C] [Module k C]
    [Subsingleton A] (e : C ≃ₗ[k] k) : Nonempty ((A × C) ≃ₗ[k] k) := by
  let f : (A × C) ≃ₗ[k] C :=
    { toFun := Prod.snd, invFun := fun c => (0, c), map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl, left_inv := fun p => Prod.ext (Subsingleton.elim _ _) rfl,
      right_inv := fun _ => rfl }
  exact ⟨f.trans e⟩

theorem B1_H1 : Nonempty ((LB k (-2) 0).H1Tot ≃ₗ[k] k) := by
  obtain ⟨e⟩ := (gen_part (LB k (-2) 0)).2.2.2
  obtain ⟨e1⟩ := B1_E2_10 (k := k)
  have := B1_E2_01 (k := k) (-2)
  obtain ⟨f⟩ := prod_sub (C := (LB k (-2) 0).E2_01) e1
  exact ⟨e.trans f⟩

theorem B2_H1 : Nonempty ((LB k 0 (-2)).H1Tot ≃ₗ[k] k) := by
  obtain ⟨e⟩ := (gen_part (LB k 0 (-2))).2.2.2
  obtain ⟨e1⟩ := B2_E2_01 (k := k)
  have := B2_E2_10 (k := k) 0
  obtain ⟨f⟩ := sub_prod (A := (LB k 0 (-2)).E2_10) e1
  exact ⟨e.trans f⟩

end Conc

end X149W4

theorem OMA.solution : type_of% @OMA.S_mo_313369.main := by
  refine ⟨fun k _ B => X149W4.gen_part B, fun k _ => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact ⟨X149W4.B1_E2_10, X149W4.B1_E2_01 (-2), X149W4.B1_H1⟩
  · exact ⟨X149W4.B2_E2_10 0, X149W4.B2_E2_01, X149W4.B2_H1⟩
  · exact ⟨X149W4.B3_H1, X149W4.B3_E2_11, X149W4.B3_H2⟩
  · exact ⟨X149W4.DS_E2_10, X149W4.DS_E2_01, X149W4.DS_H1⟩

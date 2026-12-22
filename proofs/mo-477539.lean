import OMAStatements.S_mo_477539
import Mathlib




open CategoryTheory Limits groupCohomology groupHomology

namespace OMA.Aux477539

noncomputable instance instModZ2 : Module ℤ_[2] (ZMod 2) := Module.compHom (ZMod 2) (PadicInt.toZMod (p := 2))

abbrev V := ℤ_[2] × ZMod 2 × ℤ_[2]

theorem smul_z2 (c : ℤ_[2]) (y : ZMod 2) : c • y = PadicInt.toZMod c * y := rfl

theorem smul_V (c : ℤ_[2]) (v : V) :
    c • v = (c * v.1, PadicInt.toZMod c * v.2.1, c * v.2.2) := rfl

theorem toZMod_two : PadicInt.toZMod (2 : ℤ_[2]) = 0 := by
  rw [map_ofNat]; rfl

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

theorem even_of_toZMod (x : ℤ_[2]) (hx : PadicInt.toZMod x = 0) : ∃ y, x = 2 * y := by
  have : x ∈ RingHom.ker (PadicInt.toZMod (p := 2)) := hx
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at this
  obtain ⟨y, hy⟩ := this
  exact ⟨y, by rw [← hy]; push_cast; ring⟩

theorem toZMod_lift (y : ZMod 2) : PadicInt.toZMod ((y.val : ℕ) : ℤ_[2]) = y := by
  rw [map_natCast]; exact ZMod.natCast_zmod_val y

noncomputable def T : V →ₗ[ℤ_[2]] V where
  toFun v := (-v.1 - 2 * v.2.2, PadicInt.toZMod v.1 + v.2.1, v.2.2)
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    ext <;> simp <;> ring
  map_smul' c v := by
    simp only [smul_V, map_mul, RingHom.id_apply]
    ext <;> simp <;> ring

theorem T_apply (v : V) : T v = (-v.1 - 2 * v.2.2, PadicInt.toZMod v.1 + v.2.1, v.2.2) := rfl

theorem T_T (v : V) : T (T v) = v := by
  simp only [T_apply]
  ext
  · simp
  · simp only [map_sub, map_neg, map_mul, toZMod_two]
    have := zmod2_cases (PadicInt.toZMod v.1)
    rcases this with h | h <;> rw [h] <;> ring_nf
  · rfl

abbrev G := Multiplicative (ZMod 2)

def gen : G := Multiplicative.ofAdd 1

theorem G_cases (x : G) : x = 1 ∨ x = gen := by
  revert x; decide

theorem gen_ne : gen ≠ 1 := by decide

theorem gen_mul : gen * gen = 1 := by decide

noncomputable def rho : Representation ℤ_[2] G V where
  toFun g := if g = 1 then LinearMap.id else T
  map_one' := by simp; rfl
  map_mul' a b := by
    rcases G_cases a with rfl | rfl <;> rcases G_cases b with rfl | rfl
    · simp; rfl
    · simp [gen_ne]; rfl
    · simp [gen_ne]; rfl
    · rw [gen_mul]
      simp only [gen_ne, if_true, if_false]
      exact LinearMap.ext fun v => (T_T v).symm

theorem rho_one (v : V) : rho 1 v = v := by simp [rho]
theorem rho_gen (v : V) : rho gen v = T v := by simp [rho, gen_ne]

theorem two_ne : (2 : ℤ_[2]) ≠ 0 := by norm_num

theorem haT (v : V) (h : T v = v) : ∃ w, w + T w = v := by
  obtain ⟨x, y, z⟩ := v
  simp only [T_apply, Prod.mk.injEq] at h
  obtain ⟨h1, h2, -⟩ := h
  have hx : PadicInt.toZMod x = 0 := by linear_combination h2
  obtain ⟨x', rfl⟩ := even_of_toZMod x hx
  have hz : z = -(2 * x') := by
    have : (2 : ℤ_[2]) * (2 * x' + z) = 0 := by linear_combination -h1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h two_ne
    · linear_combination h
  refine ⟨(((y.val : ℕ) : ℤ_[2]), 0, -x'), ?_⟩
  simp only [T_apply, Prod.mk_add_mk, Prod.mk.injEq, toZMod_lift]
  refine ⟨by ring, by ring, by rw [hz]; ring⟩

theorem hbT (v : V) (h : v + T v = 0) : ∃ w, T w - w = v := by
  obtain ⟨x, y, z⟩ := v
  simp only [T_apply, Prod.mk_add_mk, Prod.mk_eq_zero] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hz : z = 0 := by
    have : (2 : ℤ_[2]) * z = 0 := by linear_combination h3
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h two_ne
    · exact h
  have hx : PadicInt.toZMod x = 0 := by
    have h22 : (2 : ZMod 2) = 0 := rfl
    linear_combination h2 - y * h22
  obtain ⟨x', rfl⟩ := even_of_toZMod x hx
  subst hz
  refine ⟨(((y.val : ℕ) : ℤ_[2]), 0, -(((y.val : ℕ) : ℤ_[2])) - x'), ?_⟩
  simp only [T_apply, Prod.mk_sub_mk, Prod.mk.injEq, toZMod_lift]
  refine ⟨by ring, by ring, by ring⟩

theorem sum_top (f : G → V) [Fintype ↥(⊤ : Subgroup G)] :
    ∑ h : ↥(⊤ : Subgroup G), f h = f 1 + f gen := by
  rw [Fintype.sum_equiv (Subgroup.topEquiv (G := G)).toEquiv (fun h => f h) f (fun _ => rfl)]
  rw [Fintype.sum_eq_add 1 gen gen_ne.symm]
  intro x hx
  rcases G_cases x with h | h
  · exact absurd h hx.1
  · exact absurd h hx.2

theorem sum_bot (f : G → V) [Fintype ↥(⊥ : Subgroup G)] :
    ∑ h : ↥(⊥ : Subgroup G), f h = f 1 := by
  rw [Fintype.sum_unique]
  rfl

theorem tate_zero_of_cyclic {k K : Type} [CommRing k] [CommGroup K] [Fintype K]
    (M : Rep k K) (g : K) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (ha : ∀ x : M, M.ρ g x = x → ∃ y, M.ρ.norm y = x)
    (hb : ∀ x : M, M.ρ.norm x = 0 → ∃ y, M.ρ g y - y = x) :
    ∀ n : ℤ, IsZero (tateCohomology M n) := by
  classical
  have e1 : (Rep.FiniteCyclicGroup.normHomCompSub M g).Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    have hx' : M.ρ g x = x := by
      have := hx
      simp [Rep.sub_hom, Rep.applyAsHom] at this
      exact sub_eq_zero.mp this
    obtain ⟨y, hy⟩ := ha x hx'
    exact ⟨y, by simpa [Rep.norm] using hy⟩
  have e2 : (Rep.FiniteCyclicGroup.subCompNormHom M g).Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    have hx' : M.ρ.norm x = 0 := by simpa [Rep.norm] using hx
    obtain ⟨y, hy⟩ := hb x hx'
    exact ⟨y, by simpa [Rep.sub_hom, Rep.applyAsHom] using hy⟩
  intro n
  rcases n with (_ | m) | m
  · show IsZero ((tateComplex M).homology 0)
    rw [← HomologicalComplex.exactAt_iff_isZero_homology,
      HomologicalComplex.exactAt_iff' _ (-1) 0 1 (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro x hx
    set mm := (cochainsIso₀ M).hom x with hmm
    have hxm : (cochainsIso₀ M).inv mm = x := Iso.hom_inv_id_apply _ x
    have hx' : (inhomogeneousCochains M).d 0 1 ((cochainsIso₀ M).inv mm) = 0 := by
      rw [hxm]; exact hx
    have key := ConcreteCategory.congr_hom (eq_d₀₁_comp_inv M) mm
    simp only [ConcreteCategory.comp_apply] at key
    rw [key] at hx'
    have h3 : d₀₁ M mm = 0 := by
      have := congrArg (cochainsIso₁ M).hom hx'
      simpa using this
    have h4 : M.ρ g mm = mm := by
      have h5 := congrFun h3 g
      simp only [d₀₁_hom_apply] at h5
      exact sub_eq_zero.mp h5
    obtain ⟨y, hy⟩ := ha mm h4
    refine ⟨(chainsIso₀ M).inv y, ?_⟩
    show M.tateNorm ((chainsIso₀ M).inv y) = x
    rw [← hxm, Rep.tateNorm]
    simp [Rep.norm, hy]
  · refine IsZero.of_iso ?_ ((TateCohomology.isoGroupCohomology (m + 1)).app M)
    show IsZero (groupCohomology M (m + 1))
    rcases Nat.even_or_odd (m + 1) with he | ho
    · exact IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).1 e1)
        (Rep.FiniteCyclicGroup.groupCohomologyIsoEven M g hg (m + 1) he)
    · exact IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).1 e2)
        (Rep.FiniteCyclicGroup.groupCohomologyIsoOdd M g hg (m + 1) ho)
  · rcases m with _ | m
    · show IsZero ((tateComplex M).homology (-1))
      rw [← HomologicalComplex.exactAt_iff_isZero_homology,
        HomologicalComplex.exactAt_iff' _ (-2) (-1) 0 (by simp) (by simp),
        ShortComplex.moduleCat_exact_iff]
      intro x hx
      change M.tateNorm x = 0 at hx
      set mm := (chainsIso₀ M).hom x with hmm
      have hxm : (chainsIso₀ M).inv mm = x := Iso.hom_inv_id_apply _ x
      have h3 : M.ρ.norm mm = 0 := by
        rw [← hxm, Rep.tateNorm] at hx
        have := congrArg (cochainsIso₀ M).hom hx
        simpa [Rep.norm] using this
      obtain ⟨y, hy⟩ := hb mm h3
      refine ⟨(chainsIso₁ M).inv (Finsupp.single g⁻¹ y), ?_⟩
      show (inhomogeneousChains M).d 1 0 ((chainsIso₁ M).inv (Finsupp.single g⁻¹ y)) = x
      have key := ConcreteCategory.congr_hom (eq_d₁₀_comp_inv M) (Finsupp.single g⁻¹ y)
      simp only [ConcreteCategory.comp_apply] at key
      rw [key, d₁₀_single, inv_inv, hy, hxm]
    · refine IsZero.of_iso ?_ ((TateCohomology.isoGroupHomology (Int.negSucc (m + 1)) (m + 1)
        (by simp [Int.negSucc_eq])).app M)
      show IsZero (groupHomology M (m + 1))
      rcases Nat.even_or_odd (m + 1) with he | ho
      · exact IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).1 e2)
          (Rep.FiniteCyclicGroup.groupHomologyIsoEven M g hg (m + 1) he)
      · exact IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).1 e1)
          (Rep.FiniteCyclicGroup.groupHomologyIsoOdd M g hg (m + 1) ho)


theorem ct : OMA.S_mo_477539.IsCohomologicallyTrivial (p := 2) rho := by
  intro H n
  let _ := Fintype.ofFinite H
  have : Fact (Nat.card G).Prime := ⟨by rw [Nat.card_eq_fintype_card]; decide⟩
  rcases Subgroup.eq_bot_or_eq_top_of_prime_card H with rfl | rfl
  · refine tate_zero_of_cyclic (Rep.of (rho.comp (⊥ : Subgroup G).subtype)) 1
      (fun x => by rw [Subsingleton.elim x 1]; exact Subgroup.one_mem _) ?_ ?_ n
    · intro x _
      refine ⟨x, ?_⟩
      show (∑ h : ↥(⊥ : Subgroup G), rho h) x = x
      rw [LinearMap.sum_apply, sum_bot (fun h => rho h x)]
      exact rho_one x
    · intro x hx
      refine ⟨0, ?_⟩
      change (∑ h : ↥(⊥ : Subgroup G), rho h) x = 0 at hx
      rw [LinearMap.sum_apply, sum_bot (fun h => rho h x), rho_one] at hx
      rw [hx]; simp
  · refine tate_zero_of_cyclic (Rep.of (rho.comp (⊤ : Subgroup G).subtype))
      ⟨gen, Subgroup.mem_top _⟩ ?_ ?_ ?_ n
    · intro x
      rcases G_cases x.1 with h | h
      · rw [show x = 1 from Subtype.ext h]; exact Subgroup.one_mem _
      · rw [show x = ⟨gen, Subgroup.mem_top _⟩ from Subtype.ext h]
        exact Subgroup.mem_zpowers _
    · intro x hx
      change rho gen x = x at hx
      rw [rho_gen] at hx
      obtain ⟨w, hw⟩ := haT x hx
      refine ⟨w, ?_⟩
      show (∑ h : ↥(⊤ : Subgroup G), rho h) w = x
      rw [LinearMap.sum_apply, sum_top (fun h => rho h w), rho_one, rho_gen]
      exact hw
    · intro x hx
      change (∑ h : ↥(⊤ : Subgroup G), rho h) x = 0 at hx
      rw [LinearMap.sum_apply, sum_top (fun h => rho h x), rho_one, rho_gen] at hx
      obtain ⟨w, hw⟩ := hbT x hx
      refine ⟨w, ?_⟩
      show rho gen w - w = x
      rw [rho_gen]; exact hw

theorem tors_f : ((0 : ℤ_[2]), (1 : ZMod 2), (0 : ℤ_[2])) ∈ OMA.S_mo_477539.torsionSub 2 V := by
  rw [OMA.S_mo_477539.torsionSub, Submodule.mem_torsion'_iff]
  refine ⟨⟨((2 : ℕ) : ℤ_[2]), Submonoid.mem_powers _⟩, ?_⟩
  show ((2 : ℕ) : ℤ_[2]) • ((0 : ℤ_[2]), (1 : ZMod 2), (0 : ℤ_[2])) = 0
  rw [smul_V]
  simp only [Nat.cast_ofNat, mul_zero, toZMod_two, mul_one, Prod.mk_eq_zero, and_self]

theorem tors_coords (t : V) (ht : t ∈ OMA.S_mo_477539.torsionSub 2 V) : t.1 = 0 ∧ t.2.2 = 0 := by
  rw [OMA.S_mo_477539.torsionSub, Submodule.mem_torsion'_iff] at ht
  obtain ⟨⟨a, n, rfl⟩, h⟩ := ht
  change ((2 : ℕ) : ℤ_[2]) ^ n • t = 0 at h
  rw [smul_V] at h
  simp only [Prod.mk_eq_zero] at h
  obtain ⟨h1, -, h3⟩ := h
  have hne : ((2 : ℕ) : ℤ_[2]) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  exact ⟨(mul_eq_zero.mp h1).resolve_left hne, (mul_eq_zero.mp h3).resolve_left hne⟩

theorem f_ne : ((0 : ℤ_[2]), (1 : ZMod 2), (0 : ℤ_[2])) ≠ 0 := by
  intro h
  have := congrArg (fun u : V => u.2.1) h
  simp at this

theorem nonsplit : ¬ ∃ F : Subrepresentation rho,
    IsCompl (OMA.S_mo_477539.torsionSub 2 V) F.toSubmodule := by
  rintro ⟨F, hF⟩
  have he : ((1 : ℤ_[2]), (0 : ZMod 2), (0 : ℤ_[2])) ∈
      OMA.S_mo_477539.torsionSub 2 V ⊔ F.toSubmodule := by
    rw [hF.sup_eq_top]; trivial
  obtain ⟨t, ht, w, hw, htw⟩ := Submodule.mem_sup.mp he
  obtain ⟨ht1, ht3⟩ := tors_coords t ht
  have hw' : w = (1, -t.2.1, 0) := by
    obtain ⟨t1, t2, t3⟩ := t
    obtain ⟨w1, w2, w3⟩ := w
    simp only at ht1 ht3
    subst ht1 ht3
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at htw
    obtain ⟨h1, h2, h3⟩ := htw
    simp only [Prod.mk.injEq]
    refine ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩
  have hTw := F.apply_mem_toSubmodule gen hw
  have hsum := F.toSubmodule.add_mem hw hTw
  have hfe : w + rho gen w = ((0 : ℤ_[2]), (1 : ZMod 2), (0 : ℤ_[2])) := by
    rw [rho_gen, hw', T_apply]
    simp only [Prod.mk_add_mk, Prod.mk.injEq, map_one]
    refine ⟨by ring, ?_, by ring⟩
    have h22 : (2 : ZMod 2) = 0 := rfl
    linear_combination (-t.2.1) * h22
  rw [hfe] at hsum
  have hbot := Submodule.mem_inf.mpr ⟨tors_f, hsum⟩
  rw [hF.inf_eq_bot, Submodule.mem_bot] at hbot
  exact f_ne hbot

noncomputable def psiv (v : V) : V →ₗ[ℤ_[2]] ZMod 2 where
  toFun u := PadicInt.toZMod v.2.2 * PadicInt.toZMod u.1 - PadicInt.toZMod v.1 * PadicInt.toZMod u.2.2
  map_add' a b := by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
  map_smul' c a := by simp only [smul_V, map_mul, RingHom.id_apply, smul_z2]; ring

noncomputable def psi1 : V →ₗ[ℤ_[2]] ZMod 2 where
  toFun u := PadicInt.toZMod u.1
  map_add' a b := by simp
  map_smul' c a := by simp only [smul_V, map_mul, RingHom.id_apply, smul_z2]

theorem noncyclic : ¬ ∃ v : V, Submodule.span ℤ_[2] (Set.range fun g => rho g v) = ⊤ := by
  rintro ⟨v, hv⟩
  have h22 : (2 : ZMod 2) = 0 := rfl
  have hle : Submodule.span ℤ_[2] (Set.range fun g => rho g v) ≤ LinearMap.ker (psiv v) := by
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    rcases G_cases g with rfl | rfl
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, rho_one]
      show PadicInt.toZMod v.2.2 * PadicInt.toZMod v.1 -
        PadicInt.toZMod v.1 * PadicInt.toZMod v.2.2 = 0
      ring
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, rho_gen]
      show PadicInt.toZMod v.2.2 * PadicInt.toZMod (T v).1 -
        PadicInt.toZMod v.1 * PadicInt.toZMod (T v).2.2 = 0
      simp only [T_apply, map_sub, map_neg, map_mul, toZMod_two]
      have : -PadicInt.toZMod v.1 = PadicInt.toZMod v.1 := ZMod.neg_eq_self_mod_two _
      linear_combination (PadicInt.toZMod v.2.2) * this
  rw [hv] at hle
  have hz : PadicInt.toZMod v.2.2 = 0 := by
    have := hle (Submodule.mem_top (x := ((1 : ℤ_[2]), (0 : ZMod 2), (0 : ℤ_[2]))))
    simpa [psiv] using this
  have hx : PadicInt.toZMod v.1 = 0 := by
    have := hle (Submodule.mem_top (x := ((0 : ℤ_[2]), (0 : ZMod 2), (1 : ℤ_[2]))))
    simpa [psiv] using this
  have hle1 : Submodule.span ℤ_[2] (Set.range fun g => rho g v) ≤ LinearMap.ker psi1 := by
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    rcases G_cases g with rfl | rfl
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, rho_one]
      exact hx
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, rho_gen]
      show PadicInt.toZMod (T v).1 = 0
      simp only [T_apply, map_sub, map_neg, map_mul, toZMod_two, hx]
      ring
  rw [hv] at hle1
  have := hle1 (Submodule.mem_top (x := ((1 : ℤ_[2]), (0 : ZMod 2), (0 : ℤ_[2]))))
  simp [psi1] at this

theorem one_sub_ne (a : ℤ_[2]) (ha : PadicInt.toZMod a = 0) : (1 : ℤ_[2]) - a ≠ 0 := by
  intro h
  have : PadicInt.toZMod ((1 : ℤ_[2]) - a) = 0 := by rw [h, map_zero]
  rw [map_sub, map_one, ha, sub_zero] at this
  exact absurd this (by decide)

theorem toZMod_one_sub (a : ℤ_[2]) (ha : PadicInt.toZMod a = 0) :
    PadicInt.toZMod ((1 : ℤ_[2]) - a) = 1 := by
  rw [map_sub, map_one, ha, sub_zero]

theorem eq_zero_of_smul (a : ℤ_[2]) (ha : PadicInt.toZMod a = 0) (c : V)
    (h : ((1 : ℤ_[2]) - a) • c = 0) : c = 0 := by
  rw [smul_V, toZMod_one_sub a ha] at h
  simp only [Prod.mk_eq_zero, one_mul] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hne := one_sub_ne a ha
  ext
  · exact (mul_eq_zero.mp h1).resolve_left hne
  · exact h2
  · exact (mul_eq_zero.mp h3).resolve_left hne

theorem key_dec (B C : Subrepresentation rho) (hBC : IsCompl B.toSubmodule C.toSubmodule)
    (hf : ((0 : ℤ_[2]), (1 : ZMod 2), (0 : ℤ_[2])) ∈ B.toSubmodule) : C.toSubmodule = ⊥ := by
  have h22 : (2 : ZMod 2) = 0 := rfl
  have uniq : ∀ b b' c c' : V, b ∈ B.toSubmodule → b' ∈ B.toSubmodule → c ∈ C.toSubmodule →
      c' ∈ C.toSubmodule → b + c = b' + c' → c = c' := by
    intro b b' c c' hb hb' hc hc' h
    have h1 : c - c' ∈ B.toSubmodule ⊓ C.toSubmodule := by
      refine Submodule.mem_inf.mpr ⟨?_, C.toSubmodule.sub_mem hc hc'⟩
      have : c - c' = b' - b := by
        rw [sub_eq_sub_iff_add_eq_add]; rw [add_comm c b, h, add_comm]
      rw [this]; exact B.toSubmodule.sub_mem hb' hb
    rw [hBC.inf_eq_bot, Submodule.mem_bot] at h1
    exact sub_eq_zero.mp h1
  have hy : ∀ y : ZMod 2, ((0 : ℤ_[2]), y, (0 : ℤ_[2])) ∈ B.toSubmodule := by
    intro y
    rcases zmod2_cases y with rfl | rfl
    · exact B.toSubmodule.zero_mem
    · exact hf
  have htop : ∀ u : V, u ∈ B.toSubmodule ⊔ C.toSubmodule := fun u => by
    rw [hBC.sup_eq_top]; trivial
  have TB : ∀ b, b ∈ B.toSubmodule → T b ∈ B.toSubmodule := fun b hb => by
    rw [← rho_gen]; exact B.apply_mem_toSubmodule gen hb
  have TC : ∀ c, c ∈ C.toSubmodule → T c ∈ C.toSubmodule := fun c hc => by
    rw [← rho_gen]; exact C.apply_mem_toSubmodule gen hc
  -- first basis vector
  obtain ⟨b1, hb1, c1, hc1, h1⟩ := Submodule.mem_sup.mp (htop ((1 : ℤ_[2]), (0 : ZMod 2), (0 : ℤ_[2])))
  have hTc1 : T c1 = -c1 := by
    refine uniq (T b1) (-b1 + ((0 : ℤ_[2]), (1 : ZMod 2), (0 : ℤ_[2]))) (T c1) (-c1) (TB b1 hb1)
      (B.toSubmodule.add_mem (B.toSubmodule.neg_mem hb1) hf) (TC c1 hc1)
      (C.toSubmodule.neg_mem hc1) ?_
    rw [← map_add, h1,
      show -b1 + ((0 : ℤ_[2]), (1 : ZMod 2), (0 : ℤ_[2])) + -c1 =
        -(b1 + c1) + ((0 : ℤ_[2]), (1 : ZMod 2), (0 : ℤ_[2])) by abel, h1, T_apply]
    ext <;> simp
  have hc1z : c1 = 0 := by
    obtain ⟨a1, β1, γ1⟩ := c1
    rw [T_apply] at hTc1
    simp only [Prod.neg_mk, Prod.mk.injEq] at hTc1
    obtain ⟨e1, e2, e3⟩ := hTc1
    have hγ : γ1 = 0 := by
      have : (2 : ℤ_[2]) * γ1 = 0 := by linear_combination e3
      exact (mul_eq_zero.mp this).resolve_left two_ne
    have ha : PadicInt.toZMod a1 = 0 := by
      linear_combination e2 - β1 * h22
    subst hγ
    apply eq_zero_of_smul a1 ha
    have hmem : ((1 : ℤ_[2]) - a1) • ((a1, β1, (0 : ℤ_[2])) : V) ∈
        B.toSubmodule ⊓ C.toSubmodule := by
      refine Submodule.mem_inf.mpr ⟨?_, C.toSubmodule.smul_mem _ hc1⟩
      have hb1' : b1 = ((1 : ℤ_[2]), (0 : ZMod 2), (0 : ℤ_[2])) - (a1, β1, 0) :=
        eq_sub_of_add_eq h1
      have : ((1 : ℤ_[2]) - a1) • ((a1, β1, (0 : ℤ_[2])) : V) =
          a1 • b1 + ((0 : ℤ_[2]), β1, (0 : ℤ_[2])) := by
        rw [hb1', smul_V, smul_V, toZMod_one_sub a1 ha, ha]
        ext <;> simp <;> ring
      rw [this]
      exact B.toSubmodule.add_mem (B.toSubmodule.smul_mem _ hb1) (hy β1)
    rw [hBC.inf_eq_bot, Submodule.mem_bot] at hmem
    exact hmem
  have he1 : ((1 : ℤ_[2]), (0 : ZMod 2), (0 : ℤ_[2])) ∈ B.toSubmodule := by
    rw [← h1, hc1z, add_zero]; exact hb1
  -- third basis vector
  obtain ⟨b3, hb3, c3, hc3, h3⟩ := Submodule.mem_sup.mp (htop ((0 : ℤ_[2]), (0 : ZMod 2), (1 : ℤ_[2])))
  have hTc3 : T c3 = c3 := by
    refine uniq (T b3) ((-2 : ℤ_[2]) • ((1 : ℤ_[2]), (0 : ZMod 2), (0 : ℤ_[2])) + b3) (T c3) c3
      (TB b3 hb3) (B.toSubmodule.add_mem (B.toSubmodule.smul_mem _ he1) hb3) (TC c3 hc3) hc3 ?_
    rw [← map_add, h3, add_assoc, h3, T_apply, smul_V]
    ext <;> simp
  have hc3z : c3 = 0 := by
    obtain ⟨a3, β3, γ3⟩ := c3
    rw [T_apply] at hTc3
    simp only [Prod.mk.injEq] at hTc3
    obtain ⟨e1, e2, -⟩ := hTc3
    have ha : PadicInt.toZMod a3 = 0 := by linear_combination e2
    have hγ : γ3 = -a3 := by
      have : (2 : ℤ_[2]) * (a3 + γ3) = 0 := by linear_combination -e1
      have := (mul_eq_zero.mp this).resolve_left two_ne
      linear_combination this
    have hγz : PadicInt.toZMod γ3 = 0 := by rw [hγ, map_neg, ha, neg_zero]
    apply eq_zero_of_smul γ3 hγz
    have hmem : ((1 : ℤ_[2]) - γ3) • ((a3, β3, γ3) : V) ∈
        B.toSubmodule ⊓ C.toSubmodule := by
      refine Submodule.mem_inf.mpr ⟨?_, C.toSubmodule.smul_mem _ hc3⟩
      have hb3' : b3 = ((0 : ℤ_[2]), (0 : ZMod 2), (1 : ℤ_[2])) - (a3, β3, γ3) :=
        eq_sub_of_add_eq h3
      have : ((1 : ℤ_[2]) - γ3) • ((a3, β3, γ3) : V) =
          a3 • ((1 : ℤ_[2]), (0 : ZMod 2), (0 : ℤ_[2])) + ((0 : ℤ_[2]), β3, (0 : ℤ_[2])) +
            γ3 • b3 := by
        rw [hb3', smul_V, smul_V, smul_V, toZMod_one_sub γ3 hγz, hγz]
        ext <;> simp <;> ring
      rw [this]
      exact B.toSubmodule.add_mem (B.toSubmodule.add_mem (B.toSubmodule.smul_mem _ he1) (hy β3))
        (B.toSubmodule.smul_mem _ hb3)
    rw [hBC.inf_eq_bot, Submodule.mem_bot] at hmem
    exact hmem
  have he3 : ((0 : ℤ_[2]), (0 : ZMod 2), (1 : ℤ_[2])) ∈ B.toSubmodule := by
    rw [← h3, hc3z, add_zero]; exact hb3
  have hBtop : B.toSubmodule = ⊤ := by
    rw [eq_top_iff]
    intro u _
    have : u = u.1 • ((1 : ℤ_[2]), (0 : ZMod 2), (0 : ℤ_[2])) + ((0 : ℤ_[2]), u.2.1, (0 : ℤ_[2])) +
        u.2.2 • ((0 : ℤ_[2]), (0 : ZMod 2), (1 : ℤ_[2])) := by
      rw [smul_V, smul_V]; ext <;> simp
    rw [this]
    exact B.toSubmodule.add_mem (B.toSubmodule.add_mem (B.toSubmodule.smul_mem _ he1) (hy _))
      (B.toSubmodule.smul_mem _ he3)
  have := hBC.inf_eq_bot
  rwa [hBtop, top_inf_eq] at this

theorem two_smul_eq (b : V) (h : (2 : ℤ_[2]) • b = 0) : b = ((0 : ℤ_[2]), b.2.1, (0 : ℤ_[2])) := by
  rw [smul_V] at h
  simp only [Prod.mk_eq_zero] at h
  obtain ⟨h1, -, h3⟩ := h
  ext
  · exact (mul_eq_zero.mp h1).resolve_left two_ne
  · rfl
  · exact (mul_eq_zero.mp h3).resolve_left two_ne

theorem indec : OMA.S_mo_477539.IsIndecomposable (p := 2) rho := by
  refine ⟨inferInstance, fun B C hBC => ?_⟩
  have hf : ((0 : ℤ_[2]), (1 : ZMod 2), (0 : ℤ_[2])) ∈ B.toSubmodule ⊔ C.toSubmodule := by
    rw [hBC.sup_eq_top]; trivial
  obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.mp hf
  have h2 : (2 : ℤ_[2]) • b ∈ B.toSubmodule ⊓ C.toSubmodule := by
    refine Submodule.mem_inf.mpr ⟨B.toSubmodule.smul_mem _ hb, ?_⟩
    have : (2 : ℤ_[2]) • b = -((2 : ℤ_[2]) • c) := by
      rw [eq_neg_iff_add_eq_zero, ← smul_add, hbc, smul_V]
      simp [toZMod_two]
    rw [this]; exact C.toSubmodule.neg_mem (C.toSubmodule.smul_mem _ hc)
  rw [hBC.inf_eq_bot, Submodule.mem_bot] at h2
  have h2c : (2 : ℤ_[2]) • c = 0 := by
    have : (2 : ℤ_[2]) • c = (2 : ℤ_[2]) • ((0 : ℤ_[2]), (1 : ZMod 2), (0 : ℤ_[2])) - (2 : ℤ_[2]) • b := by
      rw [← hbc, smul_add]; abel
    rw [this, h2, sub_zero, smul_V]
    simp [toZMod_two]
  have hb' := two_smul_eq b h2
  have hc' := two_smul_eq c h2c
  have hsum : b.2.1 + c.2.1 = 1 := by
    have := congrArg (fun u : V => u.2.1) hbc
    simpa using this
  rcases zmod2_cases b.2.1 with h0 | h0
  · left
    have hc1 : c.2.1 = 1 := by rw [h0, zero_add] at hsum; exact hsum
    apply key_dec C B hBC.symm
    rw [hc', hc1] at hc; exact hc
  · right
    apply key_dec B C hBC
    rw [hb', h0] at hb; exact hb

theorem pgroup : IsPGroup 2 G := IsPGroup.of_card (n := 1) (by rw [Nat.card_eq_fintype_card]; decide)

end OMA.Aux477539

theorem OMA.solution : type_of% @OMA.S_mo_477539.main := by
  refine ⟨⟨2, inferInstance, OMA.Aux477539.G, inferInstance, inferInstance, OMA.Aux477539.pgroup,
    OMA.Aux477539.V, inferInstance, inferInstance, OMA.Aux477539.rho, inferInstance,
    OMA.Aux477539.ct, OMA.Aux477539.nonsplit⟩, ?_⟩
  intro h
  obtain ⟨v, hv⟩ := h 2 inferInstance OMA.Aux477539.G inferInstance inferInstance
    OMA.Aux477539.pgroup OMA.Aux477539.V inferInstance inferInstance OMA.Aux477539.rho
    inferInstance OMA.Aux477539.ct OMA.Aux477539.indec
  exact OMA.Aux477539.noncyclic ⟨v, hv⟩

import OMAStatements.S_mo_331379

namespace OMA.S_mo_331379

open AlgebraicGeometry AlgebraicGeometry.StructureSheaf Opposite TopologicalSpace PrimeSpectrum
open scoped BigOperators

universe u

variable {R : Type u} [CommRing R]

private def openOf (I : Ideal R) : Opens (PrimeSpectrum R) :=
  ⟨(zeroLocus (I : Set R))ᶜ, (isClosed_zeroLocus _).isOpen_compl⟩

private theorem mem_denom (I : Ideal R) (s : R) :
    s ∈ denominators (openOf I) ↔ I ≤ principalRadical s := by
  change openOf I ≤ basicOpen s ↔ _
  rw [show principalRadical s = vanishingIdeal (zeroLocus ({s} : Set R)) by
    rw [principalRadical, ← vanishingIdeal_zeroLocus_eq_radical, zeroLocus_span]]
  rw [← subset_zeroLocus_iff_le_vanishingIdeal]
  rw [← SetLike.coe_subset_coe, basicOpen_eq_zeroLocus_compl]
  exact Set.compl_subset_compl

private theorem openOf_surjective (U : Opens (PrimeSpectrum R)) :
    ∃ I : Ideal R, openOf I = U := by
  obtain ⟨I, hI⟩ := (isClosed_iff_zeroLocus_ideal _).mp U.2.isClosed_compl
  refine ⟨I, SetLike.coe_injective ?_⟩
  change (zeroLocus (I : Set R))ᶜ = (U : Set _)
  rw [← hI, compl_compl]
  rfl

private theorem point_has_denominator {I : Ideal R} (p : openOf I) :
    ∃ x : I, x.1 ∉ p.1.asIdeal := by
  have h : ¬ (I : Set R) ⊆ p.1.asIdeal := p.2
  obtain ⟨x, hx, hpx⟩ := Set.not_subset.mp h
  exact ⟨⟨x, hx⟩, hpx⟩

private theorem le_basicOpen_one (U : Opens (PrimeSpectrum R)) : U ≤ basicOpen (1 : R) := by
  rw [basicOpen_one]
  exact le_top

private theorem unit_of_mem {U : Opens (PrimeSpectrum R)} (s : denominators U) :
    IsUnit (algebraMap R (Sections U) s.1) := by
  apply isUnit_iff_exists_inv.mpr
  exact ⟨const (1 : R) s.1 U s.2, const_mul_rev s.1 1 U (le_basicOpen_one U) s.2⟩

private theorem zero_iff_pointwise (U : Opens (PrimeSpectrum R)) (a : R) :
    algebraMap R (Sections U) a = 0 ↔
      ∀ p : U, ∃ s : R, s ∉ p.1.asIdeal ∧ s * a = 0 := by
  change const a 1 U (le_basicOpen_one U) = 0 ↔ _
  constructor
  · intro h p
    have hp := congrArg (fun x : Sections U => x.1 p) h
    letI := p.1.isPrime
    change LocalizedModule.mk a (1 : p.1.asIdeal.primeCompl) = 0 at hp
    rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at hp
    obtain ⟨s, hs⟩ := hp
    exact ⟨s.1, s.2, by simpa [Submonoid.smul_def, smul_eq_mul] using hs⟩
  · intro h
    apply Subtype.ext (funext fun p => ?_)
    letI := p.1.isPrime
    change LocalizedModule.mk a (1 : p.1.asIdeal.primeCompl) = 0
    obtain ⟨s, hs, hz⟩ := h p
    rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
    exact ⟨⟨s, hs⟩, by simpa [Submonoid.smul_def, smul_eq_mul] using hz⟩

private theorem kill_kernel [IsNoetherianRing R] (U : Opens (PrimeSpectrum R))
    (h : ∀ a : R, algebraMap R (Sections U) a = 0 →
      ∃ s : denominators U, s.1 * a = 0) :
    ∃ s : denominators U, ∀ a : R, algebraMap R (Sections U) a = 0 → s.1 * a = 0 := by
  classical
  let K := RingHom.ker (algebraMap R (Sections U))
  obtain ⟨t, ht⟩ := K.fg_of_isNoetherianRing
  choose w hw using fun x : t => h x.1 (show x.1 ∈ K from ht ▸ Ideal.subset_span x.2)
  let s : denominators U := ∏ x : t, w x
  refine ⟨s, fun a ha => ?_⟩
  have hle : K ≤ annihilatorOf s.1 := by
    rw [← ht]
    apply Ideal.span_le.mpr
    intro x hx
    change x * s.1 = 0
    have hdiv : (w ⟨x, hx⟩).1 ∣ s.1 := by
      obtain ⟨d, hd⟩ := (show w ⟨x, hx⟩ ∣ s from
        Finset.dvd_prod_of_mem w (Finset.mem_univ (⟨x, hx⟩ : t)))
      exact ⟨d.1, congrArg Subtype.val hd⟩
    obtain ⟨z, hz⟩ := hdiv
    rw [hz, ← mul_assoc, mul_comm x, hw ⟨x, hx⟩, zero_mul]
  rw [mul_comm]
  exact hle (show a ∈ K from ha)

private noncomputable def idealSection (I : Ideal R) (f : I →ₗ[R] R) :
    Sections (openOf I) := by
  classical
  choose b hb using fun p : openOf I => point_has_denominator p
  refine ⟨fun p => LocalizedModule.mk (f (b p)) ⟨(b p).1, hb p⟩, fun p => ?_⟩
  let V := openOf I ⊓ basicOpen (b p).1
  refine ⟨V, ⟨p.2, hb p⟩, (show V ≤ openOf I from inf_le_left).hom,
    f (b p), (b p).1, fun q => ⟨q.2.2, ?_⟩⟩
  apply LocalizedModule.mk_eq.mpr
  refine ⟨1, ?_⟩
  simp only [one_smul, Submonoid.smul_def, smul_eq_mul]
  change (b p).1 * f (b ⟨q.1, q.2.1⟩) = (b ⟨q.1, q.2.1⟩).1 * f (b p)
  exact (f.map_smul (b p).1 (b ⟨q.1, q.2.1⟩)).symm.trans
    (by rw [show (b p).1 • b ⟨q.1, q.2.1⟩ = (b ⟨q.1, q.2.1⟩).1 • b p from
      Subtype.ext (mul_comm _ _), f.map_smul, smul_eq_mul])

private theorem idealSection_mul (I : Ideal R) (f : I →ₗ[R] R) (x : I) :
    idealSection I f * algebraMap R (Sections (openOf I)) x.1 =
      algebraMap R (Sections (openOf I)) (f x) := by
  classical
  unfold idealSection
  apply Subtype.ext (funext fun p => ?_)
  letI := p.1.isPrime
  let b : I := Classical.choose (point_has_denominator p)
  let v : p.1.asIdeal.primeCompl := ⟨b.1, Classical.choose_spec (point_has_denominator p)⟩
  change LocalizedModule.mk (f b) v * LocalizedModule.mk x.1 1 =
    LocalizedModule.mk (f x) 1
  refine (LocalizedModule.mk_mul_mk
    (a₁ := f b) (a₂ := x.1) (s₁ := v) (s₂ := 1)).trans ?_
  apply LocalizedModule.mk_eq.mpr
  refine ⟨1, ?_⟩
  simp only [one_smul, Submonoid.smul_def, mul_one, smul_eq_mul]
  change f b * x.1 = b.1 * f x
  rw [mul_comm (f b)]
  exact (f.map_smul x.1 b).symm.trans (by
    rw [show x.1 • b = b.1 • x from Subtype.ext (mul_comm _ _), f.map_smul, smul_eq_mul])

private theorem radical_ann (h : SectionLocalization R) (a : R) :
    ∃ s : R, s * a = 0 ∧ annihilatorOf a ≤ principalRadical s := by
  let U := openOf (annihilatorOf a)
  haveI := h U
  have ha : algebraMap R (Sections U) a = 0 :=
    (zero_iff_pointwise U a).mpr fun p => by
      obtain ⟨s, hs⟩ := point_has_denominator p
      exact ⟨s.1, hs, s.2⟩
  have hh : algebraMap R (Sections U) a = algebraMap R (Sections U) 0 := by simpa using ha
  obtain ⟨s, hs⟩ := IsLocalization.eq_iff_exists (denominators U) (S := Sections U) |>.mp hh
  exact ⟨s.1, by simpa using hs, (mem_denom _ _).mp s.2⟩

private theorem of_localization [IsNoetherianRing R] (h : SectionLocalization R) :
    IdealCriterion R := by
  refine ⟨radical_ann h, fun I f => ?_⟩
  let U := openOf I
  haveI := h U
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (denominators U) (idealSection I f)
  have hker (a : R) (ha : algebraMap R (Sections U) a = 0) :
      ∃ q : denominators U, q.1 * a = 0 := by
    have hh : algebraMap R (Sections U) a = algebraMap R (Sections U) 0 := by simpa using ha
    simpa using (IsLocalization.eq_iff_exists (denominators U) (S := Sections U)).mp hh
  obtain ⟨t, ht⟩ := kill_kernel U hker
  refine ⟨(t * s).1, t.1 * r, (mem_denom I _).mp (t * s).2, fun x => ?_⟩
  have he := congrArg (fun y => y * algebraMap R (Sections U) x.1) hrs
  dsimp only at he
  rw [mul_right_comm, idealSection_mul] at he
  change _ * _ = _ * _ at he
  have hz := ht (f x * s.1 - r * x.1) (by
    rw [map_sub, map_mul, map_mul]
    exact sub_eq_zero.mpr he)
  change (t.1 * s.1) * f x = (t.1 * r) * x.1
  rw [mul_sub, sub_eq_zero, mul_comm (f x) s.1] at hz
  simpa only [mul_assoc] using hz

private theorem denominators_cover [IsNoetherianRing R] (U : Opens (PrimeSpectrum R))
    (z : Sections U) :
    ∀ p : U, ∃ b a : R, b ∉ p.1.asIdeal ∧
      b • z = algebraMap R (Sections U) a := by
  classical
  choose g hg hsub a h using fun p : U => exists_const U z p.1 p.2
  have value (i : U) (p : U) (hp : p.1 ∈ basicOpen (g i)) :
      z.1 p = LocalizedModule.mk (a i) ⟨g i, hp⟩ := by
    have he := congrArg (fun t => t.1 ⟨p.1, hp⟩) (h i)
    exact he.symm
  have compatibility (i j : U) :
      ∃ n : ℕ, (g i * g j) ^ n * (g i * a j - g j * a i) = 0 := by
    let d := g i * a j - g j * a i
    suffices g i * g j ∈ (annihilatorOf d).radical from this
    rw [← vanishingIdeal_zeroLocus_eq_radical, mem_vanishingIdeal]
    intro p hp
    by_contra hnp
    have hpi : p ∈ basicOpen (g i) := fun hm => hnp (Ideal.mul_mem_right _ _ hm)
    have hpj : p ∈ basicOpen (g j) := fun hm => hnp (Ideal.mul_mem_left _ _ hm)
    let q : U := ⟨p, hsub i hpi⟩
    obtain ⟨w, hw⟩ := LocalizedModule.mk_eq.mp
      ((value j q hpj).symm.trans (value i q hpi))
    apply w.2
    apply hp
    change w.1 * d = 0
    rw [mul_sub, sub_eq_zero, ← mul_assoc, ← mul_assoc]
    simpa [Submonoid.smul_def, smul_eq_mul, mul_assoc] using hw
  choose n hn using compatibility
  obtain ⟨t, ht⟩ := (NoetherianSpace.isCompact (U : Set (PrimeSpectrum R))).elim_finite_subcover
    (fun i => (basicOpen (g i) : Set (PrimeSpectrum R)))
    (fun _ => (basicOpen _).2) (fun p hp => Set.mem_iUnion_of_mem ⟨p, hp⟩ (hg _))
  have cover (p : U) : ∃ i ∈ t, p.1 ∈ basicOpen (g i) := by simpa using ht p.2
  let N := (t ×ˢ t).sup fun ij => n ij.1 ij.2
  intro p
  obtain ⟨i, hit, hip⟩ := cover p
  refine ⟨g i ^ (N + 1), g i ^ N * a i, ?_, ?_⟩
  · letI := p.1.isPrime
    exact p.1.asIdeal.primeCompl.pow_mem hip (N + 1)
  apply Subtype.ext (funext fun q => ?_)
  obtain ⟨j, hjt, hjq⟩ := cover q
  letI := q.1.isPrime
  change (g i ^ (N + 1)) • z.1 q =
    LocalizedModule.mk (g i ^ N * a i) (1 : q.1.asIdeal.primeCompl)
  rw [value j q hjq, LocalizedModule.smul'_mk]
  apply LocalizedModule.mk_eq.mpr
  have hpow : g j ^ N ∈ q.1.asIdeal.primeCompl :=
    q.1.asIdeal.primeCompl.pow_mem hjq N
  refine ⟨⟨g j ^ N, hpow⟩, ?_⟩
  have hle : n i j ≤ N := Finset.le_sup
    (f := fun ij => n ij.1 ij.2) (b := (i, j)) (by simp [hit, hjt])
  have hN : (g i * g j) ^ N * (g i * a j - g j * a i) = 0 := by
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, hn, mul_zero]
  rw [mul_sub, sub_eq_zero] at hN
  simp only [Submonoid.smul_def, one_smul, smul_eq_mul]
  calc
    g j ^ N * (g i ^ (N + 1) * a j) = (g i * g j) ^ N * (g i * a j) := by
      rw [pow_succ, mul_pow]; ring
    _ = (g i * g j) ^ N * (g j * a i) := hN
    _ = g j ^ N * (g j * (g i ^ N * a i)) := by rw [mul_pow]; ring

private theorem to_localization [IsNoetherianRing R] (h : IdealCriterion R) :
    SectionLocalization R := by
  classical
  intro U
  let F := algebraMap R (Sections U)
  have hker (a : R) (ha : F a = 0) : ∃ s : denominators U, s.1 * a = 0 := by
    obtain ⟨s, hz, hs⟩ := h.1 a
    have hi : U ≤ openOf (annihilatorOf a) := fun p hp => by
      obtain ⟨c, hc, hcz⟩ := (zero_iff_pointwise U a).mp ha ⟨p, hp⟩
      exact fun he => hc (he hcz)
    exact ⟨⟨s, hi.trans ((mem_denom _ _).mpr hs : _ ≤ _)⟩, hz⟩
  obtain ⟨t, ht⟩ := kill_kernel U hker
  have hkill (a b : R) (he : F a = F b) : t.1 * a = t.1 * b := by
    have hz := ht (a - b) (show F (a - b) = 0 by rw [map_sub]; exact sub_eq_zero.mpr he)
    rwa [mul_sub, sub_eq_zero] at hz
  apply (isLocalization_iff _ _).mpr
  refine ⟨unit_of_mem, ?_, fun {a b} he => ⟨t, hkill a b he⟩⟩
  intro z
  let I : Ideal R :=
    { carrier := {b | ∃ a : R, b • z = F a}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro b c ⟨a, ha⟩ ⟨d, hd⟩
        exact ⟨a + d, by rw [add_smul, ha, hd, map_add]⟩
      smul_mem' := by
        rintro b c ⟨d, hd⟩
        refine ⟨b * d, ?_⟩
        rw [smul_eq_mul, mul_smul, hd]
        exact (Algebra.smul_def b (F d)).trans (map_mul F b d).symm }
  have hU : U ≤ openOf I := fun p hp => by
    obtain ⟨b, a, hb, ha⟩ := denominators_cover U z ⟨p, hp⟩
    exact fun he => hb (he (show b ∈ I from ⟨a, ha⟩))
  choose lift hlift using fun b : I => (show ∃ a, (b.1 : R) • z = F a from b.2)
  let f : I →ₗ[R] R :=
    { toFun := fun b => t.1 * lift b
      map_add' := fun b c => by
        rw [← mul_add]
        apply hkill
        rw [← hlift, map_add, ← hlift, ← hlift, ← add_smul]
        rfl
      map_smul' := fun b c => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [mul_left_comm]
        apply hkill
        rw [← hlift, map_mul, ← hlift, ← Algebra.smul_def, smul_smul]
        rfl }
  obtain ⟨s, r, hs, hr⟩ := h.2 I f
  have s_mem : s ∈ denominators U := hU.trans ((mem_denom _ _).mpr hs : _ ≤ _)
  refine ⟨⟨r, t * ⟨s, s_mem⟩⟩, ?_⟩
  have hm (b : I) : b.1 • (t.1 • (s • z)) = b.1 • F r := by
    have he := congrArg F (hr b)
    change F (s * (t.1 * lift b)) = F (r * b.1) at he
    rw [map_mul, map_mul, ← Algebra.smul_def, ← Algebra.smul_def, ← hlift,
      map_mul, mul_comm (F r), ← Algebra.smul_def] at he
    simpa only [smul_comm s t.1, smul_comm s b.1, smul_comm t.1 b.1] using he
  have hz : t.1 • (s • z) = F r := by
    apply Subtype.ext (funext fun p => ?_)
    obtain ⟨b, hb⟩ := point_has_denominator (⟨p.1, hU p.2⟩ : openOf I)
    have he := congrArg (fun a : Sections U => a.1 p) (hm b)
    letI := p.1.isPrime
    exact (IsLocalizedModule.smul_injective
      (LocalizedModule.mkLinearMap p.1.asIdeal.primeCompl R)
      (⟨b.1, hb⟩ : p.1.asIdeal.primeCompl)) he
  change z * F (t.1 * s) = F r
  rw [map_mul, mul_comm z, mul_assoc, ← Algebra.smul_def, ← Algebra.smul_def]
  exact hz

private theorem of_principal_radicals
    (h : ∀ I : Ideal R, ∃ s : R, I.radical = principalRadical s) :
    SectionLocalization R := by
  intro U
  obtain ⟨I, rfl⟩ := openOf_surjective U
  obtain ⟨s, hs⟩ := h I
  have hbasic : openOf I = basicOpen s := by
    have he := (zeroLocus_eq_iff (I := I) (J := Ideal.span ({s} : Set R))).mpr hs
    apply SetLike.coe_injective
    rw [basicOpen_eq_zeroLocus_compl]
    rw [zeroLocus_span] at he
    exact congrArg (fun x : Set (PrimeSpectrum R) => xᶜ) he
  rw [hbasic]
  letI : IsLocalization (Submonoid.powers s) (Sections (basicOpen s)) :=
    StructureSheaf.IsLocalization.to_basicOpen R s
  apply IsLocalization.of_le (Submonoid.powers s)
  · apply Submonoid.powers_le.mpr
    exact (le_rfl : basicOpen s ≤ basicOpen s)
  · exact fun r hr => unit_of_mem ⟨r, hr⟩

end OMA.S_mo_331379

theorem OMA.solution : type_of% @OMA.S_mo_331379.main := by
  intro R _ _
  exact ⟨⟨OMA.S_mo_331379.of_localization, OMA.S_mo_331379.to_localization⟩,
    OMA.S_mo_331379.of_principal_radicals⟩

import OMAStatements.S_mo_346835

namespace OMA.S_mo_346835
open MvPolynomial

abbrev Vec := Fin 4 → ℂ
abbrev Indep (y z : Vec) := ∀ s t : ℂ, s • y + t • z = 0 → s = 0 ∧ t = 0

@[local simp] lemma vec3two {α : Type*} (a b c : α) : ![a,b,c] (2 : Fin 3) = c := rfl
@[local simp] lemma vec4two {α : Type*} (a b c d : α) : ![a,b,c,d] (2 : Fin 4) = c := rfl
@[local simp] lemma vec4three {α : Type*} (a b c d : α) : ![a,b,c,d] (3 : Fin 4) = d := rfl

lemma eval_scale {σ : Type*} [Fintype σ] {f : MvPolynomial σ ℂ} {n : ℕ}
    (hf : f.IsHomogeneous n) (a : ℂ) (y : σ → ℂ) : eval (a • y) f = a^n * eval y f := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hh := hf (mem_support_iff.mp hd)
  rw [Finsupp.weight_eq_sum] at hh
  have hh' : ∑ i, d i = n := by simpa only [Pi.one_apply, smul_eq_mul, mul_one, Nat.cast_id] using hh
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hh']
  ring

noncomputable def substLine {m : ℕ} (y z : Fin m → ℂ) : MvPolynomial (Fin m) ℂ →ₐ[ℂ] Polynomial ℂ :=
  aeval fun i => Polynomial.C (y i) + Polynomial.C (z i) * Polynomial.X

@[simp] lemma substLine_eval {m : ℕ} (y z : Fin m → ℂ) (f : MvPolynomial (Fin m) ℂ) (t : ℂ) :
    (substLine y z f).eval t = eval (y+t • z) f := by
  have hh : (Polynomial.aeval t).comp (substLine y z) = aeval (y+t • z) := by
    ext i
    simp [substLine, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    try ring
  exact DFunLike.congr_fun hh f

lemma closed_punctured (U : Set (ProjectivePoints 2))
    (hU : @IsClosed _ (projectiveZariski 2) U) (p : ℂ → ProjectivePoints 2)
    (hp : ∀ t : ℂ, ∃ a : ℂˣ, (p t).rep = (a : ℂ) • (![1,t,0] : Fin 3 → ℂ))
    (hgood : ∀ t ≠ 0, p t ∈ U) : p 0 ∈ U := by
  let T : TopologicalSpace ℂ := TopologicalSpace.cofinite
  have hcont : @Continuous ℂ _ T (projectiveZariski 2) p := by
    apply continuous_generateFrom_iff.mpr
    rintro s ⟨f,d,hf,rfl⟩
    have hpre : p ⁻¹' {q : ProjectivePoints 2 | eval q.rep f ≠ 0} =
        {t | (substLine (![1,0,0] : Fin 3 → ℂ) ![0,1,0] f).eval t ≠ 0} := by
      ext t
      obtain ⟨a, ha⟩ := hp t
      have hvec : (![1,0,0] : Fin 3 → ℂ) + t • (![0,1,0] : Fin 3 → ℂ) = ![1,t,0] := by
        ext i
        fin_cases i <;> simp
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, substLine_eval, hvec, ha, eval_scale hf]
      simp [Units.ne_zero]
    rw [hpre]
    let g := substLine (![1,0,0] : Fin 3 → ℂ) ![0,1,0] f
    change @IsOpen ℂ T {t | g.eval t ≠ 0}
    by_cases hg : g = 0
    · simp [hg]
    · intro _
      convert Polynomial.finite_setOfPred_isRoot hg using 1
      ext t
      simp [Polynomial.IsRoot]
  by_contra hb
  have hc := @IsClosed.preimage ℂ _ T (projectiveZariski 2) p hcont U hU
  have hset : p ⁻¹' U = ({0} : Set ℂ)ᶜ := by
    ext t
    by_cases ht : t = 0
    · simpa [ht] using hb
    · simpa [ht] using hgood t ht
  rw [hset] at hc
  have ho := hc.isOpen_compl
  rw [compl_compl] at ho
  have hfin := ho ⟨0, rfl⟩
  apply (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ)))
  convert hfin using 1
  ext t
  simp

noncomputable abbrev H (n : ℕ) := homogeneousSubmodule (Fin 4) ℂ n
noncomputable abbrev K (I : Ideal FiberRing) (n : ℕ) := Submodule.comap (H n).subtype (Submodule.restrictScalars ℂ I)
noncomputable abbrev D (I : Ideal FiberRing) (n : ℕ) := ↥(H n) ⧸ K I n

instance (n : ℕ) : Module.Finite ℂ (H n) := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)

lemma vmem (I : Ideal FiberRing) [I.IsPrime] {f : FiberRing} :
    f ∈ I ↔ ∀ y ∈ zeroLocus ℂ I, eval y f = 0 := by
  conv_lhs => rw [← IsPrime.vanishingIdeal_zeroLocus (K := ℂ) I]
  simp only [mem_vanishingIdeal_iff, aeval_eq_eval]

lemma veval {I : Ideal FiberRing} {y : Vec} (hy : y ∈ zeroLocus ℂ I)
    {f : FiberRing} (hf : f ∈ I) : eval y f = 0 := by
  simpa only [aeval_eq_eval] using mem_zeroLocus_iff.mp hy f hf

noncomputable def qeval {I : Ideal FiberRing} {y : Vec}
    (hy : y ∈ zeroLocus ℂ I) (n : ℕ) : D I n →ₗ[ℂ] ℂ :=
  (K I n).liftQ ((aeval y : FiberRing →ₐ[ℂ] ℂ).toLinearMap.comp (H n).subtype)
    (fun _ hp => veval hy hp)

lemma qeval_mk {I : Ideal FiberRing} {y : Vec} (hy : y ∈ zeroLocus ℂ I)
    {n : ℕ} (p : H n) : qeval hy n ((K I n).mkQ p) = eval y p := rfl

noncomputable def hmul {l : FiberRing} (hl : l.IsHomogeneous 1) (n : ℕ) :
    H n →ₗ[ℂ] H (n+1) :=
  (((LinearMap.mulLeft ℂ l).comp (H n).subtype).codRestrict (H (n+1))
    (fun p => p.property.mul hl |> fun h => by simpa [mul_comm] using h))

noncomputable def qmul {I : Ideal FiberRing} {l : FiberRing} (hl : l.IsHomogeneous 1)
    (n : ℕ) : D I n →ₗ[ℂ] D I (n+1) :=
  (K I n).mapQ (K I (n+1)) (hmul hl n) (fun _ hp => I.mul_mem_left l hp)

lemma qmul_inj {I : Ideal FiberRing} [hI : I.IsPrime] {l : FiberRing} (hl : l.IsHomogeneous 1)
    (hli : l ∉ I) (n : ℕ) : Function.Injective (qmul (I := I) hl n) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro z hz
  obtain ⟨p, rfl⟩ := (K I n).mkQ_surjective z
  rw [LinearMap.mem_ker] at hz
  change (K I (n+1)).mkQ (hmul hl n p) = 0 at hz
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz ⊢
  exact (hI.mem_or_mem (show l * (p : FiberRing) ∈ I from hz)).resolve_left hli

noncomputable def lin (L : Vec →ₗ[ℂ] ℂ) : FiberRing := ∑ i, C (L (Pi.single i 1)) * X i

lemma lin_hom (L : Vec →ₗ[ℂ] ℂ) : (lin L).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro i hi
  exact isHomogeneous_C_mul_X _ _

@[simp] lemma lin_eval (L : Vec →ₗ[ℂ] ℂ) (y : Vec) : eval y (lin L) = L y := by
  simp only [lin, map_sum, map_mul, eval_C, eval_X]
  conv_rhs => rw [← show ∑ i, y i • Pi.single i (1 : ℂ) = y from by ext i; simp [Pi.single_apply]]
  simp [mul_comm]

lemma separating (S : Submodule ℂ Vec) (y : Vec) (hy : y ∉ S) :
    ∃ L : Vec →ₗ[ℂ] ℂ, (∀ z ∈ S, L z = 0) ∧ L y = 1 := by
  obtain ⟨L, hL, hV⟩ := S.exists_dual_map_eq_bot_of_notMem hy (inferInstance)
  refine ⟨(L y)⁻¹ • L, ?_, ?_⟩
  · intro z hz
    have hz' : L z ∈ S.map L := Submodule.mem_map_of_mem hz
    rw [hV, Submodule.mem_bot] at hz'
    simp [hz']
  · simp [hL]

lemma not_collinear {I : Ideal FiberRing} [I.IsPrime] (c : ℤ) (N : ℕ)
    (hd : ∀ n ≥ N, (Module.finrank ℂ (D I n) : ℤ) = (n : ℤ) + c)
    {y : Vec} (hy : y ∈ zeroLocus ℂ I) : ∃ z ∈ zeroLocus ℂ I, z ∉ ℂ ∙ y := by
  by_contra! hall
  let n := N + c.natAbs + 2
  have hinj : Function.Injective (qeval hy n) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    obtain ⟨p, rfl⟩ := (K I n).mkQ_surjective z
    rw [LinearMap.mem_ker, qeval_mk] at hz
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change (p : FiberRing) ∈ I
    apply (vmem I).mpr
    intro w hw
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp (hall w hw)
    rw [eval_scale p.property, hz, mul_zero]
  have hh := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_self] at hh
  have hn := hd n (by dsimp [n]; omega)
  have hc : -(c.natAbs : ℤ) ≤ c := by omega
  dsimp [n] at *
  omega

lemma not_section {I : Ideal FiberRing} [I.IsPrime] (c : ℤ) (N : ℕ)
    (hd : ∀ n ≥ N, (Module.finrank ℂ (D I n) : ℤ) = (n : ℤ) + c)
    {y z : Vec} (hy : y ∈ zeroLocus ℂ I) (hz : z ∈ zeroLocus ℂ I)
    (A B : Vec →ₗ[ℂ] ℂ) (hAy : A y = 1) (hAz : A z = 0) (hBy : B y = 0) (hBz : B z = 1)
    {l : FiberRing} (hl : l.IsHomogeneous 1) (hli : l ∉ I) (hly : eval y l = 0) (hlz : eval z l = 0) : False := by
  let M := (qeval hy (N+1)).prod (qeval hz (N+1))
  have hM : Function.Surjective M := by
    intro p
    let w : H (N+1) := ⟨C p.1 * lin A ^ (N+1) + C p.2 * lin B ^ (N+1), by
      apply IsHomogeneous.add <;> apply IsHomogeneous.C_mul <;> simpa using (lin_hom _).pow (N+1)⟩
    refine ⟨(K I (N+1)).mkQ w, ?_⟩
    apply Prod.ext
    · change qeval hy (N+1) ((K I (N+1)).mkQ w) = p.1
      rw [qeval_mk]
      simp [w,hAy,hBy]
    · change qeval hz (N+1) ((K I (N+1)).mkQ w) = p.2
      rw [qeval_mk]
      simp [w,hAz,hBz]
  have hle : LinearMap.range (qmul (I := I) hl N) ≤ LinearMap.ker M := by
    rintro _ ⟨p,rfl⟩
    obtain ⟨q,rfl⟩ := (K I N).mkQ_surjective p
    rw [LinearMap.mem_ker]
    change M ((K I (N+1)).mkQ (hmul hl N q)) = 0
    apply Prod.ext
    · change qeval hy (N+1) ((K I (N+1)).mkQ (hmul hl N q)) = 0
      rw [qeval_mk]
      change eval y (l * q) = 0
      simp [hly]
    · change qeval hz (N+1) ((K I (N+1)).mkQ (hmul hl N q)) = 0
      rw [qeval_mk]
      change eval z (l * q) = 0
      simp [hlz]
  have hdim := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj (qmul_inj hl hli N)] at hdim
  have hr := M.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hM, finrank_top, Module.finrank_prod, Module.finrank_self] at hr
  have h0 := hd N le_rfl
  have h1 := hd (N+1) (Nat.le_succ _)
  omega

lemma degree_one_line {I : Ideal FiberRing} (hi : IsCurveOfDegree I 1)
    {f : FiberRing} {k : ℕ} (hf : f.IsHomogeneous k) (hfi : f ∈ I) :
    ∃ y z : Vec, Indep y z ∧ ∀ s t : ℂ, eval (s • y + t • z) f = 0 := by
  classical
  obtain ⟨hp, _, _, c, N, hdim⟩ := hi
  letI : I.IsPrime := hp
  have hd : ∀ n ≥ N, (Module.finrank ℂ (D I n) : ℤ) = (n : ℤ) + c := by
    intro n hn
    simpa [hilbertFunction] using hdim n hn
  have hne : ∃ y : Vec, y ∈ zeroLocus ℂ I := by
    by_contra! hn
    exact hp.ne_top (Ideal.eq_top_of_isUnit_mem I ((vmem I).mpr (fun y hy => (hn y hy).elim)) isUnit_one)
  obtain ⟨w, hw⟩ := hne
  obtain ⟨y,hy,hyw⟩ := not_collinear c N hd hw
  obtain ⟨z,hz,hzy⟩ := not_collinear c N hd hy
  have hy0 : y ≠ 0 := fun h => hyw (h ▸ Submodule.zero_mem _)
  have hyz : y ∉ ℂ ∙ z := by
    intro h
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp h
    have ha0 : a ≠ 0 := by rintro rfl; exact hy0 (by simpa using ha.symm)
    exact hzy (Submodule.mem_span_singleton.mpr ⟨a⁻¹, by rw [← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]⟩)
  obtain ⟨A,hAz,hAy⟩ := separating (ℂ ∙ z) y hyz
  obtain ⟨B,hBy,hBz⟩ := separating (ℂ ∙ y) z hzy
  have hAz' := hAz z (Submodule.mem_span_singleton_self z)
  have hBy' := hBy y (Submodule.mem_span_singleton_self y)
  refine ⟨y,z,?_,?_⟩
  · intro s t h
    exact ⟨by simpa [hAy,hAz'] using congrArg A h, by simpa [hBy',hBz] using congrArg B h⟩
  have span_all (v : Vec) (hv : v ∈ zeroLocus ℂ I) : v ∈ ℂ ∙ y ⊔ ℂ ∙ z := by
    by_contra hn
    obtain ⟨L,hL,hLv⟩ := separating _ v hn
    have hly : L y = 0 := hL y (Submodule.mem_sup_left (Submodule.mem_span_singleton_self y))
    have hlz : L z = 0 := hL z (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z))
    have hli : lin L ∉ I := by intro hm; simpa [hLv] using veval hv hm
    exact not_section c N hd hy hz A B hAy hAz' hBy' hBz (lin_hom L) hli (by simpa) (by simpa)
  let g := substLine y z f
  have hg : g = 0 := by
    by_contra hg
    let L (r : ℂ) := lin B - C r * lin A
    have hprod : lin A * (∏ r ∈ g.roots.toFinset, L r) ∈ I := by
      apply (vmem I).mpr
      intro v hv
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp (span_all v hv)
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
      obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [map_mul, lin_eval, map_add, map_smul, map_smul]
      simp only [hAy,hAz',smul_eq_mul,mul_one,mul_zero,add_zero]
      by_cases ha : a = 0
      · simp [ha]
      · apply mul_eq_zero.mpr
        right
        have hv' : a • y + b • z = a • (y + (b/a) • z) := by
          rw [smul_add, smul_smul, show a*(b/a)=b by field_simp]
        have hr : g.eval (b/a) = 0 := by
          change (substLine y z f).eval (b/a) = 0
          rw [substLine_eval]
          have he := veval hv hfi
          rw [hv',eval_scale hf] at he
          exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ ha)
        have hr' : b/a ∈ g.roots.toFinset := by simpa [Polynomial.mem_roots hg, Polynomial.IsRoot] using hr
        rw [map_prod]
        apply Finset.prod_eq_zero hr'
        simp [L, hAy,hAz',hBy',hBz, smul_eq_mul]
        field_simp <;> ring
    have hnA : lin A ∉ I := by intro hm; simpa [hAy] using veval hy hm
    obtain ⟨r,hr,hrm⟩ := Ideal.IsPrime.prod_mem_iff.mp ((hp.mem_or_mem hprod).resolve_left hnA)
    have he := veval hz hrm
    simp [L,hAz',hBz] at he
  intro s t
  by_cases hs : s=0
  · simp [hs, eval_scale hf, veval hz hfi]
  · rw [show s • y + t • z = s • (y + (t/s) • z) by
        rw [smul_add, smul_smul, show s*(t/s)=t by field_simp], eval_scale hf]
    have he : g.eval (t/s) = 0 := by rw [hg, Polynomial.eval_zero]
    rw [substLine_eval] at he
    rw [he, mul_zero]

abbrev kg {R : Type*} [CommRing R] (a b c d : R) := a^3*b+b^3*c+c^3*a-d^4

lemma klein_chart (u v r s : ℂ) (h : ∀ a b, kg a b (u*a+v*b) (r*a+s*b) = 0) : False := by
  have h0 : u^3 = r^4 := by linear_combination h 1 0
  have h4 : v = s^4 := by linear_combination h 0 1
  have h1 : 1 + 3*u^2*v = 4*r^3*s := by
    linear_combination (8*h 1 1 - 8*h 1 (-1) - h 1 2 + h 1 (-2))/12
  have h2 : u*v^2 = 2*r^2*s^2 := by
    linear_combination (h 1 1 + h 1 (-1) - 2*h 1 0 - 2*h 0 1)/6
  have h3 : u+v^3 = 4*r*s^3 := by
    linear_combination (h 1 2 - h 1 (-2) - 2*h 1 1 + 2*h 1 (-1))/12
  have hu : u ≠ 0 := by
    intro hu
    have hr : r = 0 := by simpa [hu] using h0.symm
    norm_num [hu, hr] at h1
  have hv : v ≠ 0 := by
    intro hv
    have hs : s = 0 := by simpa [hv] using h4.symm
    norm_num [hv, hs] at h1
  have hh : v^3 = 4*u := by
    apply (mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hu) hv) : u^2*v*(v^3) = u^2*v*(4*u) → _)
    linear_combination (u*v^2+2*r^2*s^2)*h2 - 4*v*h0 - 4*r^4*h4
  have hg : (u+v^3)^2 = 8*u*v^3 := by
    linear_combination (u+v^3+4*r*s^3)*h3 - 8*v*h2 - 16*r^2*s^2*h4
  have : (7 : ℂ)*u^2 = 0 := by
    rw [hh] at hg
    linear_combination -hg
  exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu)) this

lemma klein_minor (y z : Vec) (hm : y 0*z 1-y 1*z 0 ≠ 0)
    (h : ∀ s t : ℂ, kg (s*y 0+t*z 0) (s*y 1+t*z 1)
      (s*y 2+t*z 2) (s*y 3+t*z 3) = 0) : False := by
  let D := y 0*z 1-y 1*z 0
  apply klein_chart ((z 1/D)*y 2-(y 1/D)*z 2) (-(z 0/D)*y 2+(y 0/D)*z 2)
    ((z 1/D)*y 3-(y 1/D)*z 3) (-(z 0/D)*y 3+(y 0/D)*z 3)
  intro a b
  convert h ((z 1/D)*a-(z 0/D)*b) (-(y 1/D)*a+(y 0/D)*b) using 2 <;>
    field_simp [show D ≠ 0 from hm] <;> (try dsimp [D]) <;> ring

lemma klein_no_line (y z : Vec) (hi : Indep y z)
    (h : ∀ s t : ℂ, kg (s*y 0+t*z 0) (s*y 1+t*z 1)
      (s*y 2+t*z 2) (s*y 3+t*z 3) = 0) : False := by
  by_cases h01 : y 0*z 1-y 1*z 0=0
  · by_cases h12 : y 1*z 2-y 2*z 1=0
    · by_cases h20 : y 2*z 0-y 0*z 2=0
      · have hv (s t : ℂ) (e0 : s*y 0+t*z 0=0) (e1 : s*y 1+t*z 1=0)
              (e2 : s*y 2+t*z 2=0) : s=0 ∧ t=0 := by
          have e3 : s*y 3+t*z 3=0 := by simpa [kg,e0,e1,e2] using h s t
          apply hi
          ext i
          fin_cases i <;> assumption
        have h0 : y 0=0 := by
          have hh := hv (z 0) (-y 0) (by ring) (by linear_combination -h01) (by linear_combination h20)
          simpa using hh.2
        have h1 : y 1=0 := by
          have hh := hv (z 1) (-y 1) (by linear_combination h01) (by ring) (by linear_combination -h12)
          simpa using hh.2
        have h2 : y 2=0 := by
          have hh := hv (z 2) (-y 2) (by linear_combination -h20) (by linear_combination h12) (by ring)
          simpa using hh.2
        have hh := hv 1 0 (by simp [h0]) (by simp [h1]) (by simp [h2])
        exact one_ne_zero hh.1
      · apply klein_minor ![y 2,y 0,y 1,y 3] ![z 2,z 0,z 1,z 3]
        · exact h20
        · intro s t
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vec4two, vec4three]
          linear_combination h s t
    · apply klein_minor ![y 1,y 2,y 0,y 3] ![z 1,z 2,z 0,z 3]
      · exact h12
      · intro s t
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vec4two, vec4three]
        linear_combination h s t
  · exact klein_minor y z h01 h

lemma gno (t : ℂ) (ht : t ≠ 0) (y z : Vec) (hi : Indep y z)
    (h : ∀ s r : ℂ,
      (s*y 0+r*z 0)^3*(s*y 1+r*z 1) - (s*y 3+r*z 3)^4 +
       t*((s*y 1+r*z 1)^3*(s*y 2+r*z 2)+(s*y 2+r*z 2)^3*(s*y 0+r*z 0)) = 0) : False := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq t (n := 14) (by decide)
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha; exact ht ha.symm
  let d : Vec := ![1,a^4,a^6,a]
  have hd (i) : d i ≠ 0 := by fin_cases i <;> norm_num [d, ha0]
  apply klein_no_line (fun i => d i*y i) (fun i => d i*z i)
  · intro s r hh
    apply hi s r
    ext i
    have hp := congrFun hh i
    change s*(d i*y i)+r*(d i*z i)=0 at hp
    exact (mul_eq_zero.mp (show d i*(s*y i+r*z i)=0 by linear_combination hp)).resolve_left (hd i)
  · intro s r
    have he := h s r
    rw [← ha] at he
    simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, vec4two, vec4three]
    linear_combination a^4*he

noncomputable def A (i : Fin 3) : IntegralForm := X (Sum.inl i)
noncomputable def B (i : Fin 4) : IntegralForm := X (Sum.inr i)
noncomputable def F : IntegralForm :=
  A 0 * (B 0 ^ 3 * B 1 - B 3 ^ 4) + A 1 * (B 1 ^ 3 * B 2 + B 2 ^ 3 * B 0) +
    A 2 * (B 0 ^ 4 + B 1 ^ 4 + B 2 ^ 4)

abbrev fval {R : Type*} [CommRing R] (x : Fin 3 → R) (a b c d : R) :=
  x 0 * (a ^ 3 * b - d ^ 4) + x 1 * (b ^ 3 * c + c ^ 3 * a) +
    x 2 * (a ^ 4 + b ^ 4 + c ^ 4)

lemma F_eval (x : Fin 3 → ℂ) (y : Vec) : evalForm F x y =
    fval x (y 0) (y 1) (y 2) (y 3) := by
  simp [evalForm, F, A, B, fval]

lemma F_dx (x : Fin 3 → ℂ) (y : Vec) (i : Fin 3) :
    evalForm (pderiv (Sum.inl i) F) x y =
      ![y 0 ^ 3 * y 1 - y 3 ^ 4, y 1 ^ 3 * y 2 + y 2 ^ 3 * y 0,
        y 0 ^ 4 + y 1 ^ 4 + y 2 ^ 4] i := by
  fin_cases i <;>
    simp [evalForm, F, A, B, Derivation.leibniz, Derivation.leibniz_pow]

abbrev fder (x : Fin 3 → ℂ) (a b c d : ℂ) : Fin 4 → ℂ :=
    ![x 0 * (3 * a ^ 2 * b) + x 1 * c ^ 3 + x 2 * (4 * a ^ 3),
      x 0 * a ^ 3 + x 1 * (3 * b ^ 2 * c) + x 2 * (4 * b ^ 3),
      x 1 * (b ^ 3 + 3 * c ^ 2 * a) + x 2 * (4 * c ^ 3),
      -(x 0 * (4 * d ^ 3))]

lemma F_dy (x : Fin 3 → ℂ) (y : Vec) (j : Fin 4) :
    evalForm (pderiv (Sum.inr j) F) x y = fder x (y 0) (y 1) (y 2) (y 3) j := by
  fin_cases j <;>
    simp [evalForm, F, A, B, fder, Derivation.leibniz, Derivation.leibniz_pow, nsmul_eq_mul] <;>
    ring_nf <;> simp

lemma F_fiber (x : Fin 3 → ℂ) : fiberForm F x =
    fval (fun i => C (x i)) (X 0) (X 1) (X 2) (X 3) := by
  simp [fiberForm, F, A, B]

lemma fiber_eval (x : Fin 3 → ℂ) (y : Vec) : eval y (fiberForm F x) = fval x (y 0) (y 1) (y 2) (y 3) := by
  simp [F_fiber, fval]

lemma fiber_dy (x : Fin 3 → ℂ) (y : Vec) (j : Fin 4) :
    eval y (pderiv j (fiberForm F x)) = fder x (y 0) (y 1) (y 2) (y 3) j := by
  fin_cases j <;>
    simp [F_fiber, fval, fder, Derivation.leibniz, Derivation.leibniz_pow, nsmul_eq_mul] <;>
    ring_nf <;> simp

lemma fiber_hom (x : Fin 3 → ℂ) : (fiberForm F x).IsHomogeneous 4 := by
  rw [F_fiber]
  let h (i : Fin 4) := isHomogeneous_X ℂ i
  exact (((((h 0).pow 3).mul (h 1)).sub ((h 3).pow 4)).C_mul _).add
    (((((h 1).pow 3).mul (h 2)).add (((h 2).pow 3).mul (h 0))).C_mul _) |>.add
    (((((h 0).pow 4).add ((h 1).pow 4)).add ((h 2).pow 4)).C_mul _)

lemma F_weight (k l : ℕ) : IsWeightedHomogeneous (Sum.elim (fun _ => k) (fun _ => l)) F (k + 4 • l) := by
  let w : Fin 3 ⊕ Fin 4 → ℕ := Sum.elim (fun _ => k) (fun _ => l)
  have ca (i : Fin 3) : IsWeightedHomogeneous w (A i) k := isWeightedHomogeneous_X ℤ w (.inl i)
  have cb (i : Fin 4) : IsWeightedHomogeneous w (B i) l := isWeightedHomogeneous_X ℤ w (.inr i)
  have cc (i j : Fin 4) : IsWeightedHomogeneous w (B i ^ 3 * B j) (4 • l) := by
    rw [show 4 • l = 3 • l + l by simp; omega]
    exact ((cb i).pow 3).mul (cb j)
  exact (((ca 0).mul ((cc 0 1).sub ((cb 3).pow 4))).add
    ((ca 1).mul ((cc 1 2).add (cc 2 0)))).add
    ((ca 2).mul ((((cb 0).pow 4).add ((cb 1).pow 4)).add ((cb 2).pow 4)))

lemma F_degree : HasBidegree F 1 4 := by
  refine ⟨?_, F_weight 1 0, F_weight 0 1⟩
  intro h
  have h' := F_eval ![1,0,0] ![0,0,0,1]
  rw [h] at h'
  norm_num [evalForm, fval] at h'

lemma total_num (a b c d t s r : ℂ) (hP : a^3*b-d^4=0) (hQ : b^3*c+c^3*a=0)
    (hR : a^4+b^4+c^4=0)
    (h0 : t*(3*a^2*b)+s*c^3+r*(4*a^3)=0)
    (h1 : t*a^3+s*(3*b^2*c)+r*(4*b^3)=0)
    (h2 : s*(b^3+3*c^2*a)+r*(4*c^3)=0)
    (h3 : -(t*(4*d^3))=0) (hy : ¬ (a=0 ∧ b=0 ∧ c=0 ∧ d=0)) :
    t=0 ∧ s=0 ∧ r=0 := by
  have ha : a ≠ 0 := by
    intro ha
    by_cases hb : b = 0
    · have hc : c = 0 := by simpa [ha,hb] using hR
      have hd : d = 0 := by simpa [ha] using hP
      exact hy ⟨ha,hb,hc,hd⟩
    · have hc : c = 0 := (mul_eq_zero.mp (by simpa [ha] using hQ)).resolve_left (pow_ne_zero 3 hb)
      exact hb (by simpa [ha,hc] using hR)
  have hb : b ≠ 0 := by
    intro hb
    have hc : c = 0 := by simpa [hb,ha] using hQ
    exact ha (by simpa [hb,hc] using hR)
  have hd : d ≠ 0 := by
    intro hd
    exact (mul_ne_zero (pow_ne_zero 3 ha) hb) (by simpa [hd] using hP)
  have ht : t = 0 := by simpa [hd] using h3
  refine ⟨ht, ?_⟩
  by_cases hc : c = 0
  · have hs : s = 0 := by simpa [hc,hb] using h2
    have hr : r = 0 := by simpa [ht,hc,ha] using h0
    exact ⟨hs,hr⟩
  · have eq1 : 3*s*c+4*r*b=0 := by
      apply (mul_eq_zero.mp (show b^2*(3*s*c+4*r*b)=0 by linear_combination h1-a^3*ht)).resolve_left (pow_ne_zero 2 hb)
    have eq2 : b^3+c^2*a=0 := by
      exact (mul_eq_zero.mp (show c*(b^3+c^2*a)=0 by linear_combination hQ)).resolve_left hc
    have hr : r=0 := by
      by_contra hr
      have eq3 : 3*a^3-b*c^2=0 := by
        apply (mul_eq_zero.mp (show (4*r*c)*(3*a^3-b*c^2)=0 by
          linear_combination 3*c*h0-c^3*eq1-9*c*a^2*b*ht)).resolve_left
          (mul_ne_zero (mul_ne_zero (by norm_num) hr) hc)
      have eq4 : 3*a^4+b^4=0 := by linear_combination a*eq3+b*eq2
      have eq5 : 3*c^4+2*b^4=0 := by linear_combination 3*hR-eq4
      have eq6 : c^8+3*b^8=0 := by
        apply (mul_eq_zero.mp (show b*(c^8+3*b^8)=0 by
          linear_combination -c^6*eq3+3*((c^2*a)^2-(c^2*a)*(b^3)+(b^3)^2)*eq2)).resolve_left hb
      have hz : 31*b^8=0 := by linear_combination 9*eq6-(3*c^4-2*b^4)*eq5
      exact (mul_ne_zero (by norm_num) (pow_ne_zero 8 hb)) hz
    exact ⟨by simpa [hr,hc] using eq1,hr⟩

lemma total : SmoothTotal F := by
  intro x y hx hy _
  by_contra h
  push Not at h
  have e0 := h (.inl 0)
  have e1 := h (.inl 1)
  have e2 := h (.inl 2)
  have e3 := h (.inr 0)
  have e4 := h (.inr 1)
  have e5 := h (.inr 2)
  have e6 := h (.inr 3)
  simp only [F_dx,F_dy,fder,Matrix.cons_val_zero,Matrix.cons_val_one,vec3two,vec4two,vec4three] at e0 e1 e2 e3 e4 e5 e6
  have hy' : ¬ (y 0=0 ∧ y 1=0 ∧ y 2=0 ∧ y 3=0) := by
    rintro ⟨a,b,c,d⟩
    apply hy
    ext i
    fin_cases i <;> assumption
  obtain ⟨a,b,c⟩ := total_num _ _ _ _ _ _ _ e0 e1 e2 e3 e4 e5 e6 hy'
  apply hx
  ext i
  fin_cases i <;> assumption

lemma grad_num (a b c u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0)
    (h0 : u*(3*a^2*b)+v*c^3=0) (h1 : u*a^3+v*(3*b^2*c)=0)
    (h2 : v*(b^3+3*c^2*a)=0) : a=0 ∧ b=0 ∧ c=0 := by
  have e0 : u*(3*a^2*b) = -(v*c^3) := by linear_combination h0
  have e1 : v*(3*b^2*c) = -(u*a^3) := by linear_combination h1
  have e2 : 3*c^2*a = -b^3 := by
    have he := (mul_eq_zero.mp h2).resolve_left hv
    linear_combination he
  have hprod : (28 : ℂ)*u*v*a^3*b^3*c^3 = 0 := by
    have he := congrArg₂ (· * ·) (congrArg₂ (· * ·) e0 e1) e2
    linear_combination he
  have hc : c = 0 := by
    by_contra hc
    have ha : a ≠ 0 := by intro ha; simpa [ha,hv,hc] using h0
    have hb : b ≠ 0 := by intro hb; simpa [hb,hv,hc] using h0
    have hne := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (show (28 : ℂ) ≠ 0 by norm_num) hu) hv) (pow_ne_zero 3 ha)) (pow_ne_zero 3 hb)) (pow_ne_zero 3 hc)
    exact hne hprod
  exact ⟨by simpa [hc,hu] using h1, by simpa [hc] using e2.symm,hc⟩

lemma smooth_x (x : Fin 3 → ℂ) (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) (h2 : x 2 = 0) :
    SmoothSurface (fiberForm F x) := by
  intro y hy _
  by_contra h
  push Not at h
  have e0 := h 0
  have e1 := h 1
  have e2 := h 2
  have e3 := h 3
  simp only [fiber_dy, fder, Matrix.cons_val_zero, Matrix.cons_val_one,vec4two,vec4three,h2,zero_mul,add_zero] at e0 e1 e2 e3
  obtain ⟨a,b,c⟩ := grad_num _ _ _ _ _ h0 h1 e0 e1 e2
  have d : y 3 = 0 := by simpa [h0] using e3
  apply hy
  ext i
  fin_cases i <;> assumption

lemma singular_x (x : Fin 3 → ℂ) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    ¬ SmoothSurface (fiberForm F x) := by
  intro h
  let y : Vec := ![0,0,1,0]
  have hy : y ≠ 0 := by intro e; have he := congrFun e 2; exact one_ne_zero he
  obtain ⟨j,hj⟩ := h y hy (by simp [fiber_eval,fval,y,h1,h2])
  apply hj
  fin_cases j <;> simp [fiber_dy,fder,y,h1,h2]

noncomputable def par (t : ℂ) : ProjectivePoints 2 :=
  Projectivization.mk ℂ ![1,t,0] (by intro h; exact one_ne_zero (congrFun h 0))

lemma par_rep (t : ℂ) : ∃ a : ℂˣ, (par t).rep = (a : ℂ) • (![1,t,0] : Fin 3 → ℂ) := by
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ (![1,t,0] : Fin 3 → ℂ)
    (by intro h; exact one_ne_zero (congrFun h 0))
  exact ⟨a,ha.symm⟩

lemma par_good (t : ℂ) (ht : t ≠ 0) : par t ∈ genericLocus F 4 := by
  obtain ⟨a,ha⟩ := par_rep t
  let x := (par t).rep
  have e0 : x 0 = (a : ℂ) := by simp [x,ha]
  have e1 : x 1 = (a : ℂ)*t := by simp [x,ha]
  have e2 : x 2 = 0 := by simp [x,ha]
  refine ⟨smooth_x x (e0 ▸ Units.ne_zero a) (e1 ▸ mul_ne_zero (Units.ne_zero a) ht) e2, ?_⟩
  rintro ⟨I,e,he,hi,hm⟩
  have hdeg : e = 1 := by have := hi.2.2.1; omega
  subst e
  obtain ⟨y,z,hyz,hy⟩ := degree_one_line hi (fiber_hom x) hm
  apply gno t ht y z hyz
  intro s r
  have h := hy s r
  simp only [fiber_eval,fval,e0,e1,e2,Pi.add_apply,Pi.smul_apply,smul_eq_mul,zero_mul,add_zero] at h
  apply (mul_eq_zero.mp ?_).resolve_left (Units.ne_zero a)
  linear_combination h

lemma par_bad : par 0 ∉ genericLocus F 4 := by
  intro h
  obtain ⟨a,ha⟩ := par_rep 0
  exact singular_x (par 0).rep (by simp [ha]) (by simp [ha]) h.1

end OMA.S_mo_346835

theorem OMA.solution : type_of% @OMA.S_mo_346835.main := by
  intro h
  open OMA.S_mo_346835 in
  have hc := h F 1 4 F_degree total le_rfl
  open OMA.S_mo_346835 in
  exact par_bad (closed_punctured (genericLocus F 4) hc par par_rep par_good)
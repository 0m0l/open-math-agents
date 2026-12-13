import OMAStatements.S_mo_456310
import Mathlib

namespace OMA_Helpers

open Set Function
open scoped ContDiff

noncomputable section

abbrev V (R : Type*) := Fin 4 → R

def step {R : Type*} [Ring R] (x : V R) : V R :=
  ![-x 3, x 0 + 2 * x 3, x 1 - x 3, x 2 + 2 * x 3]

def back {R : Type*} [Ring R] (x : V R) : V R :=
  ![x 1 + 2 * x 0, x 2 - x 0, x 3 + 2 * x 0, -x 0]

def A (R : Type*) [CommRing R] : V R ≃ₗ[R] V R where
  toFun := step
  invFun := back
  left_inv x := by ext i; fin_cases i <;> simp [step, back]
  right_inv x := by ext i; fin_cases i <;> simp [step, back]
  map_add' x y := by ext i; fin_cases i <;> simp [step, Pi.add_apply] <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [step, Pi.smul_apply] <;> ring

def castV (a : V ℤ) : V ℝ := fun i => a i

theorem castA (m : ℤ) (a : V ℤ) :
    castV ((A ℤ ^ m) a) = (A ℝ ^ m) (castV a) := by
  have hn (n : ℕ) (b : V ℤ) : castV ((A ℤ ^ n) b) = (A ℝ ^ n) (castV b) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply, ← ih]
      ext i
      fin_cases i <;> simp [A, step, castV]
  cases m with
  | ofNat n => simpa using hn n a
  | negSucc n =>
    simp only [zpow_negSucc]
    change castV ((A ℤ ^ (n + 1)).symm a) = (A ℝ ^ (n + 1)).symm (castV a)
    apply (A ℝ ^ (n + 1)).injective
    rw [LinearEquiv.apply_symm_apply, ← hn, LinearEquiv.apply_symm_apply]

abbrev N := Multiplicative (V ℤ)
abbrev Z := Multiplicative ℤ

def phi : Z →* MulAut N :=
  { toFun := fun m => AddEquiv.toMultiplicative (A ℤ).toAddEquiv ^ m.toAdd
    map_one' := zpow_zero _
    map_mul' := fun a b => zpow_add _ a.toAdd b.toAdd }

abbrev G := SemidirectProduct N Z phi

def f (g : G) (x : V ℝ × ℝ) : V ℝ × ℝ :=
  (castV g.left.toAdd + (A ℝ ^ g.right.toAdd) x.1, x.2 + (g.right.toAdd : ℝ))

theorem phi_apply (m : Z) (a : N) :
    (phi m a).toAdd = (A ℤ ^ m.toAdd) a.toAdd := by
  change ((AddEquiv.toMultiplicative (A ℤ).toAddEquiv ^ m.toAdd) a).toAdd = _
  let F : (V ℤ ≃ₗ[ℤ] V ℤ) →* MulAut N :=
    { toFun := fun e => AddEquiv.toMultiplicative e.toAddEquiv
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  exact congrArg (fun e : MulAut N => (e a).toAdd) (F.map_zpow (A ℤ) m.toAdd).symm

theorem f_one (x : V ℝ × ℝ) : f 1 x = x := by
  have hc : castV 0 = 0 := by ext i; simp [castV]
  simp [f, hc, SemidirectProduct.one_left, SemidirectProduct.one_right]

theorem f_mul (g h : G) (x : V ℝ × ℝ) : f (g*h) x = f g (f h x) := by
  have hc (a b : V ℤ) : castV (a + b) = castV a + castV b := by ext i; simp [castV]
  have hl : (g*h).left.toAdd = g.left.toAdd + (A ℤ ^ g.right.toAdd) h.left.toAdd := phi_apply _ _ ▸ rfl
  have hr : (g*h).right.toAdd = g.right.toAdd + h.right.toAdd := rfl
  simp only [f, hl, hr, hc, castA, Int.cast_add, zpow_add, LinearEquiv.mul_apply, map_add]
  apply Prod.ext
  · exact add_assoc _ _ _
  · dsimp
    ring

abbrev E := EuclideanSpace ℝ (Fin 5)

def coords : E ≃L[ℝ] (V ℝ × ℝ) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod, V])

instance : MulAction G E where
  smul g x := coords.symm (f g (coords x))
  one_smul x := by change coords.symm (f 1 (coords x)) = x; rw [f_one, coords.symm_apply_apply]
  mul_smul g h x := by
    change coords.symm (f (g*h) (coords x)) =
      coords.symm (f g (coords (coords.symm (f h (coords x)))))
    rw [coords.apply_symm_apply, f_mul]

theorem coords_smul (g : G) (x : E) : coords (g • x) = f g (coords x) :=
  coords.apply_symm_apply _

theorem smooth_smul (g : G) : ContDiff ℝ ⊤ (fun x : E => g • x) := by
  change ContDiff ℝ ⊤ (fun x : E => coords.symm (f g (coords x)))
  apply coords.symm.contDiff.comp
  let L : V ℝ →L[ℝ] V ℝ :=
    ((A ℝ ^ g.right.toAdd).toLinearMap).toContinuousLinearMap
  change ContDiff ℝ ⊤
    (fun x : E => (castV g.left.toAdd + L (coords x).1, (coords x).2 + (g.right.toAdd : ℝ)))
  fun_prop

instance : ContinuousConstSMul G E where
  continuous_const_smul g := (smooth_smul g).continuous

theorem eq_one_of_fix {g : G} {x : E} (h : g • x = x) : g = 1 := by
  have ht := congrArg (fun y : E => (coords y).2) h
  change (coords (g • x)).2 = (coords x).2 at ht
  rw [coords_smul] at ht
  have hr : g.right = 1 := by
    change (coords x).2 + (g.right.toAdd : ℝ) = (coords x).2 at ht
    apply Multiplicative.toAdd.injective
    change g.right.toAdd = 0
    exact_mod_cast (show (g.right.toAdd : ℝ) = 0 by linarith)
  have hv := congrArg (fun y : E => (coords y).1) h
  change (coords (g • x)).1 = (coords x).1 at hv
  rw [coords_smul] at hv
  have hl : g.left = 1 := by
    have hh : castV g.left.toAdd = 0 := by simpa [f, hr] using hv
    apply Multiplicative.toAdd.injective
    ext i
    exact_mod_cast (show (g.left.toAdd i : ℝ) = 0 from congrFun hh i)
  exact SemidirectProduct.ext hl hr

instance : IsCancelSMul G E :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr (fun _ _ h => eq_one_of_fix h)

theorem finite_int_compact {K : Set ℝ} (hK : IsCompact K) :
    {a : ℤ | (a : ℝ) ∈ K}.Finite := by
  obtain ⟨l, hl⟩ := hK.bddBelow
  obtain ⟨u, hu⟩ := hK.bddAbove
  exact (finite_Icc ⌈l⌉ ⌊u⌋).subset
    (fun _ ha => ⟨Int.ceil_le.mpr (hl ha), Int.le_floor.mpr (hu ha)⟩)

instance : ProperlyDiscontinuousSMul G E where
  finite_disjoint_inter_image {K L} hK hL := by
    let D := K ×ˢ L
    have hD : IsCompact D := hK.prod hL
    let T := (fun z : E × E => (coords z.2).2 - (coords z.1).2) '' D
    have hT : IsCompact T := hD.image (by fun_prop)
    let W (m : ℤ) (i : Fin 4) :=
      (fun z : E × E => (coords z.2).1 i - (A ℝ ^ m) (coords z.1).1 i) '' D
    have hW (m : ℤ) (i : Fin 4) : IsCompact (W m i) := by
      let F : V ℝ →L[ℝ] V ℝ := (A ℝ ^ m).toLinearMap.toContinuousLinearMap
      change IsCompact ((fun z : E × E => (coords z.2).1 i - F (coords z.1).1 i) '' D)
      exact hD.image (by fun_prop)
    let U (m : ℤ) : Set (V ℤ) := univ.pi (fun i => {a : ℤ | (a : ℝ) ∈ W m i})
    have hU (m : ℤ) : (U m).Finite := Set.Finite.pi fun i => finite_int_compact (hW m i)
    refine ((finite_int_compact hT).biUnion
      (fun m _ => (hU m).image (fun a => (⟨Multiplicative.ofAdd a, Multiplicative.ofAdd m⟩ : G)))).subset ?_
    rintro g ⟨y, ⟨x, hx, rfl⟩, hy⟩
    refine mem_iUnion₂.mpr ⟨g.right.toAdd, ?_, ?_⟩
    · refine ⟨(x, g • x), ⟨hx, hy⟩, ?_⟩
      change (coords (g • x)).2 - (coords x).2 = _
      rw [coords_smul]
      simp [f]
    · refine ⟨g.left.toAdd, ?_, by cases g; rfl⟩
      intro i _
      refine ⟨(x, g • x), ⟨hx, hy⟩, ?_⟩
      change (coords (g • x)).1 i - (A ℝ ^ g.right.toAdd) (coords x).1 i = _
      rw [coords_smul]
      simp [f, castV, Pi.add_apply]

abbrev M := MulAction.orbitRel.Quotient G E

def p : E → M := Quotient.mk _

theorem hp : IsQuotientCoveringMap p G :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

instance : SecondCountableTopology M :=
  hp.toIsQuotientMap.secondCountableTopology hp.isCoveringMap.isOpenMap

instance : CompactSpace M := by
  let B : Set (V ℝ × ℝ) := (univ.pi (fun _ : Fin 4 => Icc 0 1)) ×ˢ Icc 0 1
  have hB : IsCompact B := (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc
  rw [← isCompact_univ_iff]
  convert hB.image (hp.continuous.comp coords.symm.continuous) using 1
  symm
  apply eq_univ_of_forall
  intro y
  obtain ⟨x, rfl⟩ := hp.surjective y
  let m : ℤ := ⌊(coords x).2⌋
  let v : V ℝ := (A ℝ ^ (-m)) (coords x).1
  let a : V ℤ := fun i => ⌊v i⌋
  let t : V ℝ × ℝ := (v - castV a, (coords x).2 - (m : ℝ))
  have ht : t ∈ B := by
    constructor
    · intro i _
      change 0 ≤ v i - (a i : ℝ) ∧ v i - (a i : ℝ) ≤ 1
      exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    · change 0 ≤ (coords x).2 - (m : ℝ) ∧ (coords x).2 - (m : ℝ) ≤ 1
      exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  refine ⟨t, ht, ?_⟩
  have he : (⟨Multiplicative.ofAdd (-a), 1⟩ : G) •
      (⟨1, Multiplicative.ofAdd (-m)⟩ : G) • x = coords.symm t := by
    apply coords.injective
    rw [coords_smul, coords_smul, coords.apply_symm_apply]
    change (castV (-a) + (A ℝ ^ (0 : ℤ)) (castV 0 + v), (coords x).2 + ((-m : ℤ) : ℝ) + ((0 : ℤ) : ℝ)) = t
    have hc : castV 0 = 0 := by ext i; simp [castV]
    have hn : castV (-a) = -castV a := by ext i; simp [castV]
    simp [hc, hn, t, sub_eq_add_neg, add_comm]
  change p (coords.symm t) = p x
  rw [← he, hp.map_smul, hp.map_smul]

abbrev charts {X : Type*} [TopologicalSpace X] {r : E → X}
    (hr : IsQuotientCoveringMap r G) : ChartedSpace E X where
  atlas := range hr.isCoveringMap.isLocalHomeomorph.localInverseAt
  chartAt x := hr.isCoveringMap.isLocalHomeomorph.localInverseAt (hr.surjective x).choose
  mem_chart_source x := by
    have hh := hr.isCoveringMap.isLocalHomeomorph.apply_self_mem_localInverseAt_source
      (x := (hr.surjective x).choose)
    simpa only [(hr.surjective x).choose_spec] using hh
  chart_mem_atlas x := mem_range_self _

theorem smooth_charts {X : Type*} [TopologicalSpace X] {r : E → X}
    (hr : IsQuotientCoveringMap r G) :
    @IsManifold ℝ _ E _ _ E _ (modelWithCornersSelf ℝ E) ⊤ X _ (charts hr) := by
  let := charts hr
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
  let h := hr.isCoveringMap.isLocalHomeomorph
  let e := h.localInverseAt a
  let e' := h.localInverseAt b
  let s := (e.symm.trans e').source
  change ContDiffOn ℝ ⊤ (e.symm.trans e') (s ∩ range (id : E → E))
  rw [range_id, inter_univ]
  apply contDiffOn_of_locally_contDiffOn
  intro x hx
  have hx' : r x ∈ e'.source := by
    have hh : e.symm x ∈ e'.source := (show x ∈ (e.symm.trans e').source from hx) |>.2
    simpa [e, h] using hh
  obtain ⟨g, hg⟩ := hr.apply_eq_iff_mem_orbit.mp (h.apply_localInverseAt_of_mem hx')
  change g • x = e' (r x) at hg
  let u := (g • ·) ⁻¹' e'.target
  have hu : IsOpen u := e'.open_target.preimage (continuous_const_smul g)
  have hxu : x ∈ u := by
    change g • x ∈ e'.target
    rw [hg]
    exact e'.map_source hx'
  refine ⟨u, hu, hxu, (smooth_smul g).contDiffOn.congr ?_⟩
  intro y hy
  have hy' : r y ∈ e'.source := by
    have hh : e.symm y ∈ e'.source := (show y ∈ (e.symm.trans e').source from hy.1) |>.2
    simpa [e, h] using hh
  change e' (e.symm y) = g • y
  have he : e.symm y = r y := congrFun (h.localInverseAt_symm a) y
  rw [he]
  exact h.injOn_localInverseAt_target (e'.map_source hy') hy.2
    ((h.apply_localInverseAt_of_mem hy').trans (hr.map_smul g).symm)

def value (u : ℂ) (a : V ℤ) : ℂ :=
  a 0 + a 1 * u + a 2 * u^2 + a 3 * u^3

theorem cube_of_quad {u c : ℂ} (h : u^2 = c*u - 1) :
    u^3 = (c^2 - 1)*u - c := by
  linear_combination (u+c) * h

theorem quartic_of_quad {u c : ℂ} (h : u^2 = c*u - 1) (hc : c^2 = 2*c+1) :
    u^4 = 2*u^3 - u^2 + 2*u - 1 := by
  linear_combination (u^2 + (c-2)*u + 1) * h + u^2 * hc

theorem value_step {u : ℂ} (hu : u^4 = 2*u^3 - u^2 + 2*u - 1) (a : V ℤ) :
    value u (A ℤ a) = u * value u a := by
  simp [value, A, step]
  linear_combination - (a 3 : ℂ) * hu

theorem value_pow {u : ℂ} (hu : u^4 = 2*u^3 - u^2 + 2*u - 1) (j : ℕ) (a : V ℤ) :
    value u ((A ℤ ^ j) a) = u^j * value u a := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', pow_succ', LinearEquiv.mul_apply, value_step hu, ih, mul_assoc]

def s : ℝ := 1 - Real.sqrt 2
def b : ℝ := Real.sqrt (1 - (s/2)^2)
def z : ℂ := ⟨s/2, b⟩

theorem sqrt_two_bounds : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
  have hh := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hn := Real.sqrt_nonneg (2 : ℝ)
  constructor <;> nlinarith

theorem b_sq : b^2 = 1 - (s/2)^2 := by
  have hl := sqrt_two_bounds.1
  have hu := sqrt_two_bounds.2
  exact Real.sq_sqrt (by dsimp [s]; nlinarith)

theorem b_pos : 0 < b := by
  have hl := sqrt_two_bounds.1
  have hu := sqrt_two_bounds.2
  apply Real.sqrt_pos.2
  dsimp [s]
  nlinarith

theorem s_sq : s^2 = 2*s+1 := by
  dsimp [s]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem z_quad : z^2 = (s : ℂ)*z - 1 := by
  apply Complex.ext <;> simp [pow_two, z, Complex.mul_re, Complex.mul_im] <;> nlinarith [b_sq]

theorem z_quartic : z^4 = 2*z^3 - z^2 + 2*z - 1 :=
  quartic_of_quad z_quad (by exact_mod_cast s_sq)

theorem z_norm : ‖z‖ = 1 := by
  have h : Complex.normSq z = 1 := by
    simp [Complex.normSq_apply, z]
    nlinarith [b_sq]
  rw [Complex.norm_def, h, Real.sqrt_one]

theorem z_nonzero : z ≠ 0 := by
  intro h
  have := z_norm
  rw [h, norm_zero] at this
  norm_num at this

theorem value_zpow (m : ℤ) (a : V ℤ) :
    value z ((A ℤ ^ m) a) = z^m * value z a := by
  cases m with
  | ofNat n => simpa using value_pow z_quartic n a
  | negSucc n =>
    simp only [zpow_negSucc]
    have h := value_pow z_quartic (n+1) ((A ℤ ^ (n + 1))⁻¹ a)
    rw [← LinearEquiv.mul_apply, mul_inv_cancel] at h
    change value z a = _ at h
    rw [h, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ z_nonzero), one_mul]

theorem s_irrational : Irrational s := by
  simpa [s] using irrational_sqrt_two.intCast_sub 1

theorem coefficients {a c : ℤ} (h : (a : ℝ) + (c : ℝ)*s = 0) : a = 0 ∧ c = 0 := by
  by_cases hc : c = 0
  · subst c
    norm_num at h
    exact ⟨h, rfl⟩
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  exfalso
  apply s_irrational.ne_rational (-a) c
  push_cast
  apply (eq_div_iff hc').mpr
  linarith

theorem value_inj_zero (a : V ℤ) (h : value z a = 0) : a = 0 := by
  have hc : z^3 = (2*s : ℝ)*z - (s : ℂ) := by
    rw [cube_of_quad z_quad]
    have hs : (s : ℂ)^2 = 2*(s : ℂ)+1 := by exact_mod_cast s_sq
    push_cast
    rw [hs]
    ring
  have hh : ((a 0 : ℂ) - a 2 - (a 3 : ℂ)*(s : ℂ)) +
      ((a 1 : ℂ) + ((a 2 : ℂ) + 2*a 3)*(s : ℂ))*z = 0 := by
    unfold value at h
    rw [z_quad, hc] at h
    push_cast at h ⊢
    linear_combination h
  have hi := congrArg Complex.im hh
  simp [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.mul_re, z] at hi
  have hprod : ((a 1 : ℝ) + ((a 2 : ℝ) + 2*a 3)*s)*b = 0 := mul_eq_zero.mpr hi
  have h₁ := coefficients (a := a 1) (c := a 2 + 2 * a 3)
    (by push_cast; exact (mul_eq_zero.mp hprod).resolve_right b_pos.ne')
  have hj : (a 1 : ℂ) + ((a 2 : ℂ) + 2*a 3)*(s : ℂ) = 0 := by
    exact_mod_cast (show (a 1 : ℝ) + ((a 2 : ℝ) + 2*a 3)*s = 0 from
      (mul_eq_zero.mp hprod).resolve_right b_pos.ne')
  rw [hj, zero_mul, add_zero] at hh
  have hre := congrArg Complex.re hh
  simp [Complex.sub_re, Complex.mul_re] at hre
  have h₂ := coefficients (a := a 0 - a 2) (c := -a 3)
    (by push_cast; linarith only [hre])
  ext i
  fin_cases i <;> simp_all

theorem exists_large_root : ∃ w : ℝ, 1 < w ∧
    (w : ℂ)^4 = 2*(w : ℂ)^3 - (w : ℂ)^2 + 2*(w : ℂ) - 1 := by
  let c : ℝ := 1 + Real.sqrt 2
  let d : ℝ := Real.sqrt (c^2 - 4)
  have hc : 2 < c := by dsimp [c]; linarith [sqrt_two_bounds.1]
  have hd : d^2 = c^2 - 4 := Real.sq_sqrt (by nlinarith)
  have hd' : 0 ≤ d := Real.sqrt_nonneg _
  let w := (c+d)/2
  have hq : w^2 = c*w - 1 := by dsimp [w]; nlinarith
  have hs : c^2 = 2*c+1 := by
    dsimp [c]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  exact ⟨w, by dsimp [w]; linarith, quartic_of_quad (c := (c : ℂ)) (by exact_mod_cast hq) (by exact_mod_cast hs)⟩

abbrev W := WithLp 2 (ℂ × ℝ)
abbrev F := EuclideanSpace ℝ (Fin 3)

def isoWF : W ≃ᵢ F :=
  ((stdOrthonormalBasis ℝ W).equiv (EuclideanSpace.basisFun (Fin 3) ℝ)
    (finCongr (by
      rw [(WithLp.linearEquiv 2 ℝ (ℂ × ℝ)).finrank_eq, Module.finrank_prod,
        Complex.finrank_real_complex, Module.finrank_self]))).toIsometryEquiv

def actionW (g : G) (x : W) : W :=
  WithLp.toLp 2 (value z g.left.toAdd + z^g.right.toAdd * x.fst,
    x.snd + (g.right.toAdd : ℝ))

theorem value_add (u : ℂ) (a c : V ℤ) : value u (a+c) = value u a + value u c := by
  simp [value, Pi.add_apply]
  ring

theorem actionW_one (x : W) : actionW 1 x = x := by
  have hh : value z 0 = 0 := by simp [value]
  change WithLp.toLp 2 (value z 0 + z^(0 : ℤ)*x.fst, x.snd + ((0 : ℤ) : ℝ)) = x
  rw [hh, zpow_zero, one_mul, zero_add, Int.cast_zero, add_zero]
  exact WithLp.toLp_ofLp 2 x

theorem actionW_mul (g h : G) (x : W) :
    actionW (g*h) x = actionW g (actionW h x) := by
  have hl : (g*h).left.toAdd = g.left.toAdd + (A ℤ ^ g.right.toAdd) h.left.toAdd := phi_apply _ _ ▸ rfl
  have hr : (g*h).right.toAdd = g.right.toAdd + h.right.toAdd := rfl
  simp only [actionW, hl, hr, value_add, value_zpow, zpow_add₀ z_nonzero, Int.cast_add]
  congr 1
  apply Prod.ext <;> dsimp <;> ring

def repW (g : G) : W ≃ᵢ W where
  toFun := actionW g
  invFun := actionW g⁻¹
  left_inv x := by rw [← actionW_mul, inv_mul_cancel, actionW_one]
  right_inv x := by rw [← actionW_mul, mul_inv_cancel, actionW_one]
  isometry_toFun := Isometry.of_dist_eq (fun x y => by
    change dist (actionW g x) (actionW g y) = dist x y
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖(value z g.left.toAdd + z^g.right.toAdd*x.fst) -
      (value z g.left.toAdd + z^g.right.toAdd*y.fst)‖^2 +
      ‖(x.snd + (g.right.toAdd : ℝ)) - (y.snd + (g.right.toAdd : ℝ))‖^2 =
      ‖x.fst-y.fst‖^2 + ‖x.snd-y.snd‖^2
    rw [add_sub_add_left_eq_sub, add_sub_add_right_eq_sub, ← mul_sub,
      norm_mul, norm_zpow, z_norm, one_zpow, one_mul])

def rep : G →* (F ≃ᵢ F) where
  toFun g := (isoWF.symm.trans (repW g)).trans isoWF
  map_one' := by
    apply IsometryEquiv.ext
    intro x
    change isoWF (actionW 1 (isoWF.symm x)) = x
    rw [actionW_one, isoWF.apply_symm_apply]
  map_mul' g h := by
    apply IsometryEquiv.ext
    intro x
    change isoWF (actionW (g*h) (isoWF.symm x)) =
      isoWF (actionW g (isoWF.symm (isoWF (actionW h (isoWF.symm x)))))
    rw [isoWF.symm_apply_apply, actionW_mul]

theorem rep_inj : Injective rep := by
  rw [← MonoidHom.ker_eq_bot_iff]
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  have h : rep g = 1 := hg
  have hh := DFunLike.congr_fun h (isoWF 0)
  change isoWF (actionW g (isoWF.symm (isoWF 0))) = isoWF 0 at hh
  rw [isoWF.symm_apply_apply] at hh
  have he := isoWF.injective hh
  have hv : value z g.left.toAdd = 0 := by
    have := congrArg (fun x : W => x.fst) he
    simpa [actionW] using this
  have hm : (g.right.toAdd : ℝ) = 0 := by
    have := congrArg (fun x : W => x.snd) he
    simpa [actionW] using this
  exact SemidirectProduct.ext (Multiplicative.toAdd.injective (value_inj_zero _ hv))
    (Multiplicative.toAdd.injective (by exact_mod_cast hm))

def vertical : G := SemidirectProduct.inr (Multiplicative.ofAdd 1 : Z)

def basisZero : V ℤ := ![1, 0, 0, 0]

def horizontal : G := SemidirectProduct.inl (Multiplicative.ofAdd basisZero : N)

theorem powers_do_not_commute {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ¬ Commute (vertical^m) (horizontal^n) := by
  intro h
  have he := congrArg (fun g : G => g.left.toAdd) h.eq
  unfold vertical horizontal at he
  rw [← SemidirectProduct.inr.map_pow, ← SemidirectProduct.inl.map_pow] at he
  have hl (a : N) (j : ℕ) : (a ^ j).toAdd = j • a.toAdd := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', succ_nsmul]
      change a.toAdd + (a ^ j).toAdd = _
      rw [ih, add_comm]
  have hz (a : Z) (j : ℕ) : (a ^ j).toAdd = j • a.toAdd := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', succ_nsmul]
      change a.toAdd + (a ^ j).toAdd = _
      rw [ih, add_comm]
  have hh : (A ℤ ^ m) (n • basisZero) = n • basisZero := by
    change ((1 : N) * phi ((Multiplicative.ofAdd 1 : Z)^m)
      ((Multiplicative.ofAdd basisZero : N)^n)).toAdd =
      (((Multiplicative.ofAdd basisZero : N)^n) * phi 1 1).toAdd at he
    rw [one_mul, map_one (phi 1), mul_one, phi_apply, hl, hz] at he
    change (A ℤ ^ (m • (1 : ℤ))) (n • basisZero) = n • basisZero at he
    simpa [nsmul_eq_mul] using he
  obtain ⟨w, hw, hwq⟩ := exists_large_root
  have e := congrArg (value (w : ℂ)) hh
  rw [value_pow hwq] at e
  have hv : value (w : ℂ) (n • basisZero) = (n : ℂ) := by
    simp [value, basisZero, Pi.smul_apply]
  rw [hv] at e
  have e' : w^m * (n : ℝ) = n := by exact_mod_cast e
  have hwp : 1 < w^m := one_lt_pow₀ hw (Nat.ne_of_gt hm)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  nlinarith

theorem circle_comm (t : AddCircle (1 : ℝ)) (a b : FundamentalGroup (AddCircle (1 : ℝ)) t) :
    a * b = b * a := by
  let h := AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)
  obtain ⟨r, hr⟩ := h.surjective t
  let f := h.fundamentalGroupEquiv (x := t) ⟨r, hr⟩
  apply f.injective
  simp only [map_mul]
  exact mul_comm _ _

theorem torus_comm {n : ℕ} (t : UnitAddTorus (Fin n)) (a b : FundamentalGroup _ t) :
    a * b = b * a := by
  let fn (i : Fin n) : C(UnitAddTorus (Fin n), AddCircle (1 : ℝ)) :=
    ⟨fun v => v i, continuous_apply i⟩
  have h (i : Fin n) : FundamentalGroup.map (fn i) t (a * b) =
      FundamentalGroup.map (fn i) t (b * a) := by
    rw [map_mul, map_mul]
    exact circle_comm _ _ _
  have hp (i : Fin n) : Path.Homotopic.proj i (FundamentalGroup.toPath (a * b)) =
      Path.Homotopic.proj i (FundamentalGroup.toPath (b * a)) := h i
  exact (Path.Homotopic.pi_proj _).symm.trans
    ((congrArg Path.Homotopic.pi (funext hp)).trans (Path.Homotopic.pi_proj _))

theorem lift_if_fixed {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]
    {q : T → X} (hq : IsCoveringMap q) (t : T) (γ : FundamentalGroup X (q t))
    (hf : hq.monodromyPerm (q t) γ ⟨t, rfl⟩ = ⟨t, rfl⟩) :
    γ ∈ (FundamentalGroup.map ⟨q, hq.continuous⟩ t).range := by
  let e : q ⁻¹' ({q t} : Set X) := ⟨t, rfl⟩
  have he : hq.monodromy γ e = e := hf
  let Γ := hq.liftPathQuotient γ e
  have ht : (hq.monodromy γ e : T) = t := congrArg Subtype.val he
  refine ⟨Γ.cast rfl ht.symm, ?_⟩
  rw [FundamentalGroup.map_apply, Path.Homotopic.Quotient.map_cast,
      hq.map_liftPathQuotient]
  let γ' : Path.Homotopic.Quotient (q t) (q t) := γ
  have he' : q (hq.monodromy γ e : T) = q t := (hq.monodromy γ e).2
  exact (Path.Homotopic.Quotient.cast_cast γ' rfl he' rfl (congrArg q ht.symm)).trans
    (Path.Homotopic.Quotient.cast_rfl_rfl γ')

theorem no_torus_cover {X : Type*} [TopologicalSpace X] {r : E → X}
    (hr : IsQuotientCoveringMap r G) {q : UnitAddTorus (Fin 5) → X}
    (hq : IsCoveringMap q) (hf : ∀ y, Finite {t // q t = y}) : False := by
  let t : UnitAddTorus (Fin 5) := 0
  obtain ⟨x, hx⟩ := hr.surjective (q t)
  let e : r ⁻¹' ({q t} : Set X) := ⟨x, hx⟩
  let f := (hr.fundamentalGroupEquiv e).trans (MulEquiv.inv' G).symm
  let a := f.symm vertical
  let b' := f.symm horizontal
  let μ := hq.monodromyPerm (q t)
  let : Finite (q ⁻¹' ({q t} : Set X)) := hf (q t)
  let m := orderOf (μ a)
  let n := orderOf (μ b')
  have hm : 0 < m := orderOf_pos _
  have hn : 0 < n := orderOf_pos _
  have hma : μ (a^m) = 1 := by rw [map_pow, pow_orderOf_eq_one]
  have hnb : μ (b'^n) = 1 := by rw [map_pow, pow_orderOf_eq_one]
  obtain ⟨A', hA'⟩ := lift_if_fixed hq t (a^m) (by change μ (a^m) _ = _; rw [hma]; rfl)
  obtain ⟨B', hB'⟩ := lift_if_fixed hq t (b'^n) (by change μ (b'^n) _ = _; rw [hnb]; rfl)
  let Q := FundamentalGroup.map ⟨q, hq.continuous⟩ t
  have hc : a^m * b'^n = b'^n * a^m := by
    change Q A' = _ at hA'
    change Q B' = _ at hB'
    rw [← hA', ← hB', ← map_mul, ← map_mul, torus_comm t A' B']
  apply powers_do_not_commute hm hn
  show vertical^m * horizontal^n = horizontal^n * vertical^m
  simpa only [map_mul, map_pow, a, b', MulEquiv.apply_symm_apply] using congrArg f hc

end

end OMA_Helpers

open OMA_Helpers
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456310.main) := by
  intro h
  let L : ULift M ≃ₜ M := Homeomorph.ulift
  let r : E → ULift M := L.symm ∘ p
  have hr : IsQuotientCoveringMap r G := hp.homeomorph_comp L.symm
  let : T2Space (ULift M) := L.isEmbedding.t2Space
  let : SecondCountableTopology (ULift M) :=
    hr.toIsQuotientMap.secondCountableTopology hr.isCoveringMap.isOpenMap
  let : CompactSpace (ULift M) := L.symm.surjective.compactSpace L.symm.continuous
  let : ChartedSpace E (ULift M) := charts hr
  let : IsManifold (modelWithCornersSelf ℝ E) ⊤ (ULift M) := smooth_charts hr
  let e : r ⁻¹' ({r 0} : Set (ULift M)) := ⟨0, rfl⟩
  let f := (hr.fundamentalGroupEquiv e).trans (MulEquiv.inv' G).symm
  obtain ⟨q, hq, _, hfinite⟩ := h 5 3 (ULift M) (r 0) (by decide)
    ⟨r, hr.isCoveringMap, hr.surjective⟩
    ⟨rep.comp f.toMonoidHom, rep_inj.comp f.injective⟩
  exact no_torus_cover hr hq hfinite

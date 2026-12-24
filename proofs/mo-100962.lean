import OMAStatements.S_mo_100962

/-! ## Algebraic substitution on the formal plane -/

namespace OMA.S_mo_100962
noncomputable section
open MvPowerSeries

abbrev G := A ≃ₐ[ℝ] A
abbrev Arc := A →ₐ[ℝ] B
abbrev Table := H → Arc

/-- Simultaneous coordinate changes keep every element of the domain marked. -/
def Conjugate (ρ σ : H →* G) : Prop :=
  ∃ u : G, ∀ g, σ g = u * ρ g * u⁻¹

/-- Restrict every plane function to the arcs in the table. -/
def record (T : Table) : A →ₐ[ℝ] (H → B) := AlgHom.pi T

def orbitTable (ρ : H →* G) (e : Arc) : Table :=
  fun g => e.comp (ρ g).toAlgHom

/-- Monomials are indexed by their two nonnegative exponents. -/
def entry (T : Table) (i : H × ℕ) (d : D) : ℝ :=
  PowerSeries.coeff i.2 (T i.1 (MvPowerSeries.monomial d 1))

/-- Each test is a finite linear combination of arc coefficients. -/
def relations (T : Table) : Parameter := rowKernel (entry T)

/-- Every plane coefficient can be recovered by a finite linear measurement. -/
def Separates (T : Table) : Prop := RowsSpan (entry T)

def signature (ρ : H →* G) : Set Parameter :=
  {K | ∃ e : Arc, Separates (orbitTable ρ e) ∧ relations (orbitTable ρ e) = K}

def readTable (U : RawTable) : Table := fun g => readArc (U g)

def geometricCoordinates (ρ : H →* G) (g : H) : V → A :=
  fun i => ρ g⁻¹ (MvPowerSeries.X i)

abbrev x : A := X (some ())
abbrev y : A := X none
abbrev t : B := PowerSeries.X

/-- A real algebra map between these local power series rings preserves the origin. -/
lemma hom_variable_zero {ι : Type} (F : A →ₐ[ℝ] MvPowerSeries ι ℝ) (s : V) :
    constantCoeff (F (X s)) = 0 := by
  let a := constantCoeff (F (X s))
  change a = 0
  by_contra ha
  have hu : IsUnit ((X s : A) - algebraMap ℝ A a) := by
    rw [isUnit_iff_constantCoeff]
    simpa [MvPowerSeries.algebraMap_apply] using (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr ha))
  have hv := isUnit_iff_constantCoeff.mp (hu.map F)
  rw [map_sub, F.commutes, map_sub, MvPowerSeries.algebraMap_apply] at hv
  simp [a] at hv

def boxBound (n : ℕ) : D := Finsupp.equivFunOnFinite.symm (fun _ => n)

def box (n : ℕ) : Finset D := Finset.Iic (boxBound n)

lemma mem_box (d : D) (n : ℕ) : d ∈ box n ↔ d none ≤ n ∧ d (some ()) ≤ n := by
  change d ∈ Finset.Iic _ ↔ _
  rw [Finset.mem_Iic]
  constructor
  · intro h
    exact ⟨h none, h (some ())⟩
  · rintro ⟨h₁, h₂⟩ i
    rcases i with _ | ⟨⟩
    · exact h₁
    · exact h₂

def cut (n : ℕ) (p : A) : A := ∑ d ∈ box n, p.coeff d • monomial d 1

lemma coeff_cut (n : ℕ) (p : A) (d : D) (hd : d ∈ box n) : coeff d (cut n p) = coeff d p := by
  classical
  simp [cut, map_sum, coeff_monomial, hd, Finset.sum_ite_eq]

lemma split_tail (n : ℕ) (p : A) (h : ∀ d ∈ box n, coeff d p = 0) :
    ∃ u v : A, p = y^(n+1) * u + x^(n+1) * v := by
  classical
  let q : A := fun d => if n < d none then p.coeff d else 0
  have hq : y^(n+1) ∣ q := X_pow_dvd_iff.mpr fun d hd => by
    change (if n < d none then _ else _) = 0
    rw [if_neg (by omega)]
  have hr : x^(n+1) ∣ p-q := X_pow_dvd_iff.mpr fun d hd => by
    rw [map_sub]
    change p.coeff d - (if n < d none then _ else _) = 0
    split_ifs with he
    · simp
    · rw [h d ((mem_box ..).mpr ⟨by omega, by omega⟩), sub_zero]
  obtain ⟨u, hu⟩ := hq
  obtain ⟨v, hv⟩ := hr
  exact ⟨u,v, by rw [← hu, ← hv]; abel⟩

lemma coeff_hom_cut {ι : Type} (F : A →ₐ[ℝ] MvPowerSeries ι ℝ) (p : A) (d : ι →₀ ℕ)
    (n : ℕ) (hd : d.degree ≤ n) :
    coeff d (F p) = coeff d (F (cut n p)) := by
  have hh : ∀ i ∈ box n, coeff i (p - cut n p) = 0 := by
    intro i hi; rw [map_sub, coeff_cut _ _ _ hi, sub_self]
  obtain ⟨u,v,h⟩ := split_tail n _ hh
  have vanish (s : V) (a : A) :
      coeff d (F (X s ^ (n+1) * a)) = 0 := by
    rw [map_mul, map_pow]
    apply coeff_of_lt_order
    calc
      (d.degree : ℕ∞) < (↑(n+1) : ℕ∞) := by exact_mod_cast (by omega : d.degree < n+1)
      _ ≤ (F (X s) ^ (n+1)).order := le_order_pow_of_constantCoeff_eq_zero _ (hom_variable_zero F s)
      _ ≤ _ := (le_self_add.trans le_order_mul)
  have := congrArg (fun z : A => coeff d (F z)) h
  simpa only [map_sub, map_add, vanish, add_zero, sub_eq_zero] using this

lemma hom_ext_variables {ι : Type} {F J : A →ₐ[ℝ] MvPowerSeries ι ℝ}
    (h : ∀ s, F (X s) = J (X s)) : F = J := by
  have same (i : D) : F (monomial i 1) = J (monomial i 1) := by
    simp only [monomial_eq', map_one, one_mul, Finsupp.prod, map_prod, map_pow, h]
  apply AlgHom.ext
  intro p
  apply MvPowerSeries.ext
  intro d
  rw [coeff_hom_cut F p d d.degree le_rfl, coeff_hom_cut J p d d.degree le_rfl]
  simp only [cut, map_sum, map_smul, same]

/-- Algebraic arcs are exactly substitutions of ordinary zero-constant univariate series. -/
lemma hom_as_substitution {ι : Type} (F : A →ₐ[ℝ] MvPowerSeries ι ℝ) :
    F = substAlgHom (R := ℝ) (hasSubst_of_constantCoeff_zero (hom_variable_zero F)) := by
  apply hom_ext_variables
  intro s
  rw [substAlgHom_X]

end
end OMA.S_mo_100962

/-! ## Finite measurements and algebraic duality -/

namespace OMA.S_mo_100962
noncomputable section
open MvPowerSeries

abbrev Col := D →₀ ℝ

def fromSeries (p : A) : Module.Dual ℝ Col :=
  Finsupp.linearCombination ℝ (fun d => coeff d p)

def measure (b : H → B) : Module.Dual ℝ Weight :=
  Finsupp.linearCombination ℝ (fun i => PowerSeries.coeff i.2 (b i.1))

lemma fromSeries_bij : Function.Bijective fromSeries := by
  constructor
  · intro u v h
    apply MvPowerSeries.ext
    intro d
    simpa [fromSeries] using LinearMap.congr_fun h (Finsupp.single d 1)
  · intro L
    refine ⟨(fun d => L (Finsupp.single d 1) : A), ?_⟩
    apply Finsupp.lhom_ext'
    intro d
    apply LinearMap.ext
    intro r
    change _ = L (Finsupp.single d r)
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, fromSeries,
      Finsupp.linearCombination_single]
    change r • L (Finsupp.single d 1) = _
    rw [← L.map_smul]
    congr 1
    simp

lemma measure_inj : Function.Injective measure := by
  intro b c h
  funext g
  apply PowerSeries.ext
  intro n
  simpa [measure] using LinearMap.congr_fun h (Finsupp.single (g,n) 1)

def row (T : Table) (i : H × ℕ) : Col :=
  ∑ d ∈ box i.2, Finsupp.single d (entry T i d)

def matrix (T : Table) : Weight →ₗ[ℝ] Col := Finsupp.linearCombination ℝ (row T)

lemma row_apply_to_series (T : Table) (i : H × ℕ) (p : A) :
    fromSeries p (row T i) = PowerSeries.coeff i.2 (T i.1 p) := by
  let d := Finsupp.single () i.2
  change _ = coeff d (T i.1 p)
  rw [coeff_hom_cut (T i.1) p d i.2 (by simp [d])]
  simp only [row, map_sum, fromSeries, Finsupp.linearCombination_single, smul_eq_mul,
    cut, map_smul, entry]
  exact Finset.sum_congr rfl fun j _ => mul_comm ..

lemma record_dual (T : Table) (p : A) :
    (matrix T).dualMap (fromSeries p) = measure (record T p) := by
  apply Finsupp.lhom_ext'
  intro i
  apply LinearMap.ext
  intro r
  change fromSeries p (matrix T (Finsupp.single i r)) =
    measure (record T p) (Finsupp.single i r)
  simp [matrix, measure, row_apply_to_series, record]

lemma column_value (d : D) (v : Col) : fromSeries (monomial d 1) v = v d := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single i r =>
    simp [fromSeries, coeff_monomial, Finsupp.single_apply, eq_comm]

lemma matrix_value (T : Table) (w : Weight) (d : D) :
    matrix T w d = w.sum (fun i r => r * entry T i d) := by
  rw [← column_value d, ← LinearMap.dualMap_apply, record_dual]
  rfl

lemma read_coefficient (T : Table) (p : A) (d : D) (w : Weight)
    (hw : ReadsOne (entry T) d w) : coeff d p = measure (record T p) w := by
  have hrow : matrix T w = Finsupp.single d 1 := by
    ext j
    rw [matrix_value]
    simpa only [Finsupp.single_apply, eq_comm] using hw j
  calc
    coeff d p = fromSeries p (Finsupp.single d 1) := by simp [fromSeries]
    _ = fromSeries p (matrix T w) := by rw [hrow]
    _ = measure (record T p) w := LinearMap.congr_fun (record_dual T p) _

lemma mem_rel (T : Table) (w : Weight) : w ∈ relations T ↔ matrix T w = 0 := by
  change (∀ d, _ = 0) ↔ _
  simp only [← matrix_value, DFunLike.ext_iff, Finsupp.zero_apply]

lemma sep_iff_surj (T : Table) : Separates T ↔ Function.Surjective (matrix T) := by
  classical
  have hs (d : D) (w : Weight) : (∀ j : D, w.sum (fun i r => r * entry T i j) =
      if j = d then 1 else 0) ↔ matrix T w = Finsupp.single d 1 := by
    rw [DFunLike.ext_iff]
    simp only [← matrix_value, Finsupp.single_apply, eq_comm]
  simp only [Separates, RowsSpan, ReadsOne, hs]
  refine ⟨fun h c => ?_, fun h d => h _⟩
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨u, rfl⟩ := ha
    obtain ⟨v, rfl⟩ := hb
    exact ⟨u+v, map_add ..⟩
  | single i r =>
    obtain ⟨w, hw⟩ := h i
    exact ⟨r • w, by simp [hw]⟩

lemma sep_iff_inj (T : Table) : Separates T ↔ Function.Injective (record T) := by
  rw [sep_iff_surj, ← LinearMap.dualMap_injective_iff]
  constructor
  · intro h a b hab
    apply fromSeries_bij.1
    exact h (by simp only [record_dual, hab])
  · intro h a b hab
    obtain ⟨p, rfl⟩ := fromSeries_bij.2 a
    obtain ⟨q, rfl⟩ := fromSeries_bij.2 b
    rw [record_dual, record_dual] at hab
    rw [h (measure_inj hab)]

lemma mem_range_iff (T : Table) (b : H → B) :
    b ∈ (record T).range ↔ ∀ w ∈ relations T, measure b w = 0 := by
  have equiv : b ∈ (record T).range ↔ measure b ∈ (matrix T).dualMap.range := by
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨fromSeries p,record_dual T p⟩
    · rintro ⟨L,hL⟩
      obtain ⟨p,rfl⟩ := fromSeries_bij.2 L
      exact ⟨p,measure_inj ((record_dual T p).symm.trans hL)⟩
  rw [equiv, LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
  simp only [LinearMap.mem_ker, mem_rel]

lemma mem_rel_iff (T : Table) (w : Weight) :
    w ∈ relations T ↔ ∀ b ∈ (record T).range, measure b w = 0 := by
  constructor
  · intro hw b hb
    exact (mem_range_iff T b).mp hb w hw
  · intro h d
    exact h _ ⟨monomial d 1,rfl⟩

end
end OMA.S_mo_100962

/-! ## Prime ideals of the lines and parabolas -/

namespace OMA.S_mo_100962
noncomputable section
open MvPowerSeries
local instance planeDomain : IsDomain A := NoZeroDivisors.to_isDomain _

def axis : Arc where
  toRingHom := PowerSeries.constantCoeff.comp (optionEquivLeft Unit ℝ).toRingEquiv.toRingHom
  commutes' r := by simp [MvPowerSeries.algebraMap_apply]; rfl

@[simp] lemma axis_x : axis x = t := by
  change PowerSeries.constantCoeff (optionEquivLeft Unit ℝ (X (some ()))) = _
  simp; rfl

@[simp] lemma axis_y : axis y = 0 := by
  change PowerSeries.constantCoeff (optionEquivLeft Unit ℝ (X none)) = _
  simp

lemma equiv_dvd {R S : Type} [CommRing R] [CommRing S] [Algebra ℝ R] [Algebra ℝ S]
    (F : R ≃ₐ[ℝ] S) (a b : R) : F a ∣ F b ↔ a ∣ b := by
  refine ⟨fun h => ?_,fun h => map_dvd F h⟩
  simpa using map_dvd F.symm h

lemma axis_ker (f : A) : y ∣ f ↔ axis f = 0 := by
  rw [← equiv_dvd (optionEquivLeft Unit ℝ)]
  simp only [y, optionEquivLeft_X_none, PowerSeries.X_dvd_iff]
  rfl

lemma prime_y : Prime y := by
  have hy : y ≠ 0 := by
    intro h
    have := congrArg (optionEquivLeft Unit ℝ) h
    simp only [y, optionEquivLeft_X_none, map_zero, PowerSeries.X_ne_zero] at this
  refine ⟨hy, fun h => ?_, fun a b hab => ?_⟩
  · simpa using h.map axis
  · rw [axis_ker, map_mul, mul_eq_zero] at hab
    simpa only [axis_ker] using hab

def off (a b : ℝ) : A := algebraMap ℝ A a * x + algebraMap ℝ A b * x^2

def shearVars (a b : ℝ) : V → A
  | none => y + off a b
  | some _ => x

def shearHom (a b : ℝ) : A →ₐ[ℝ] A :=
  substAlgHom (hasSubst_of_constantCoeff_zero (a := shearVars a b) (by
    rintro (_ | ⟨⟩) <;> simp [shearVars,off,x,y]))

@[simp] lemma shear_x (a b : ℝ) : shearHom a b x = x := substAlgHom_X ..
@[simp] lemma shear_y (a b : ℝ) : shearHom a b y = y + off a b := substAlgHom_X ..

@[simp] lemma shear_off (a b c d : ℝ) : shearHom a b (off c d) = off c d := by
  simp [off]

lemma shear_inverse (a b : ℝ) :
    (shearHom a b).comp (shearHom (-a) (-b)) = AlgHom.id ℝ A := by
  apply hom_ext_variables
  rintro (_ | ⟨⟩)
  · change shearHom a b (shearHom (-a) (-b) y) = y
    simp [off]
    ring
  · change shearHom a b (shearHom (-a) (-b) x) = x
    simp

def shear (a b : ℝ) : G := AlgEquiv.ofAlgHom (shearHom a b) (shearHom (-a) (-b))
  (shear_inverse a b) (by simpa using shear_inverse (-a) (-b))

def curve (a b : ℝ) : A := (shear a b).symm y
def pencil (a b : ℝ) : Arc := axis.comp (shear a b).toAlgHom

lemma curve_eq (a b : ℝ) :
    curve a b = (y - algebraMap ℝ A b * x^2) - algebraMap ℝ A a * x := by
  change shearHom (-a) (-b) y = _
  rw [shear_y]
  simp only [off, map_neg]
  ring

lemma curve_prime (a b : ℝ) : Prime (curve a b) :=
  (MulEquiv.prime_iff (shear a b).symm).mpr prime_y

lemma curve_ker (a b : ℝ) (f : A) : curve a b ∣ f ↔ pencil a b f = 0 := by
  rw [← equiv_dvd (shear a b), curve, AlgEquiv.apply_symm_apply, axis_ker]
  rfl

@[simp] lemma pencil_x (a b : ℝ) : pencil a b x = t := by
  change axis (shearHom a b x) = _
  simp

@[simp] lemma pencil_y (a b : ℝ) : pencil a b y =
    algebraMap ℝ B a * t + algebraMap ℝ B b * t^2 := by
  change axis (shearHom a b y) = _
  simp [off]

lemma curve_distinct (b : ℝ) :
    Function.Injective (fun a => Associates.mk (curve a b)) := by
  intro a c h
  have hc := (Associates.mk_eq_mk_iff_associated.mp h).dvd
  rw [curve_ker, curve_eq] at hc
  simp only [map_sub, map_mul, map_pow, AlgHom.commutes, pencil_x, pencil_y] at hc
  have hprod : (algebraMap ℝ B a - algebraMap ℝ B c) * t = 0 := by
    linear_combination hc
  have hscalar := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right PowerSeries.X_ne_zero)
  exact (algebraMap ℝ B).injective hscalar

def primeDivs (f : A) : Set (Associates A) :=
  {z | ∃ p : A, Prime p ∧ p ∣ f ∧ Associates.mk p = z}

lemma finite_primeDivs (f : A) (hf : f ≠ 0) : (primeDivs f).Finite := by
  classical
  revert hf
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit u hu =>
    intro _
    apply Set.finite_empty.subset
    rintro z ⟨p,hp,h,_⟩
    exact (hp.not_isUnit (isUnit_of_dvd_unit h hu)).elim
  | mul a i ha hi ih =>
    intro _
    apply ((ih ha).insert (Associates.mk i)).subset
    rintro z ⟨p,hp,h,rfl⟩
    rcases hp.dvd_mul.mp h with hpi | hpa
    · exact Or.inl (Associates.mk_eq_mk_iff_associated.mpr
        (hp.irreducible.associated_of_dvd hi hpi))
    · exact Set.mem_insert_of_mem _ ⟨p,hp,hpa,rfl⟩

end
end OMA.S_mo_100962

/-! ## Existence of a separating arc for every faithful action -/

namespace OMA.S_mo_100962
noncomputable section
open MvPowerSeries
local instance : IsDomain A := NoZeroDivisors.to_isDomain _

lemma x_ne : x ≠ 0 := by
  intro h
  exact (PowerSeries.X_ne_zero (R := ℝ)) (by simpa using congrArg axis h)

def adjusted (b : ℝ) := y - algebraMap ℝ A b * x^2

def defect (F : G) (b : ℝ) : A := x * F (adjusted b) - adjusted b * F x

lemma curve_dvd_defect (F : G) (a b : ℝ) (h : curve a b ∣ F (curve a b)) :
    curve a b ∣ defect F b := by
  have he : defect F b = x * F (curve a b) - curve a b * F x := by
    simp only [defect, curve_eq, adjusted, map_sub, map_mul, map_pow, AlgEquiv.commutes]
    ring
  rw [he]
  exact dvd_sub (dvd_mul_of_dvd_right h x) (dvd_mul_right ..)

lemma preserving_mul {F J : G} {b : ℝ} (hf : defect F b = 0) (hj : defect J b = 0) :
    defect (F*J) b = 0 := by
  have hf' : x * F (adjusted b) = adjusted b * F x := sub_eq_zero.mp hf
  have hj' : F x * F (J (adjusted b)) = F (adjusted b) * F (J x) := by
    simpa only [map_mul] using congrArg F (sub_eq_zero.mp hj)
  apply sub_eq_zero.mpr
  change x * F (J (adjusted b)) = adjusted b * F (J x)
  apply mul_left_cancel₀ (show F x ≠ 0 from fun h => x_ne (F.injective (h.trans (map_zero F).symm)))
  linear_combination x * hj' + F (J x) * hf'

lemma preserving_pow {F : G} {b : ℝ} (h : defect F b = 0) (n : ℕ) :
    defect (F^n) b = 0 := by
  induction n with
  | zero => simp [defect,mul_comm]
  | succ n ih => rw [pow_succ]; exact preserving_mul ih h

lemma both_pencils {F : G} (h₀ : defect F 0 = 0) (h₁ : defect F 1 = 0) : F = 1 := by
  simp only [defect, adjusted, map_zero, zero_mul, sub_zero, map_one, one_mul,
    map_sub, map_pow] at h₀ h₁
  have hprod : (x * F x) * (F x - x) = 0 := by linear_combination h₀ - h₁
  have hFx : F x ≠ 0 := fun h => x_ne (F.injective (h.trans (map_zero F).symm))
  have hx : F x = x := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (mul_ne_zero x_ne hFx))
  have hy : F y = y := by
    apply mul_left_cancel₀ x_ne
    rw [hx] at h₀
    linear_combination h₀
  have he : F.toAlgHom = AlgHom.id ℝ A := by
    apply hom_ext_variables
    rintro (_ | ⟨⟩)
    · exact hy
    · exact hx
  exact AlgEquiv.ext fun p => AlgHom.congr_fun he p

lemma period_of_bad_record (ρ : H →* G) (g : H) (a b : ℝ)
    (h : ¬ Function.Injective (record (orbitTable ρ (pencil a b)))) :
    ∃ k : ℕ, 0 < k ∧ curve a b ∣ (ρ g ^ k) (curve a b) := by
  classical
  rw [injective_iff_map_eq_zero] at h
  push Not at h
  obtain ⟨f,hzero,hf⟩ := h
  let p := curve a b
  let z (n : ℕ) := (ρ g ^ n) p
  have hd (n : ℕ) : z n ∣ f := by
    rw [← equiv_dvd (ρ g ^ n).symm]
    change (ρ g ^ n).symm ((ρ g ^ n) p) ∣ _
    rw [AlgEquiv.symm_apply_apply,curve_ker]
    have he := congrFun hzero ((g^n)⁻¹)
    change pencil a b (ρ ((g^n)⁻¹) f) = 0 at he
    simpa only [map_inv,map_pow,AlgEquiv.aut_inv] using he
  have hmem (n : ℕ) : Associates.mk (z n) ∈ primeDivs f :=
    ⟨z n,(MulEquiv.prime_iff (ρ g ^ n)).mpr (curve_prime ..),hd n,rfl⟩
  let := (finite_primeDivs f hf).to_subtype
  obtain ⟨m,n,hmn,he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (⟨Associates.mk (z n),hmem n⟩ : primeDivs f))
  have he' := congrArg Subtype.val he
  have hlt : ∃ i j : ℕ, i < j ∧ Associates.mk (z i) = Associates.mk (z j) := by
    rcases lt_or_gt_of_ne hmn with hl | hl
    · exact ⟨m,n,hl,he'⟩
    · exact ⟨n,m,hl,he'.symm⟩
  obtain ⟨i,j,hij,heq⟩ := hlt
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hij.le
  have hdiv := (Associates.mk_eq_mk_iff_associated.mp heq).dvd
  change (ρ g ^ i) p ∣ (ρ g ^ j) p at hdiv
  rw [hk,pow_add,AlgEquiv.mul_apply] at hdiv
  exact ⟨k,by omega,(equiv_dvd (ρ g ^ i) _ _).mp hdiv⟩

lemma pencil_power (F : G) (b : ℝ) (h : ∀ a : ℝ, ∃ k : ℕ, 0 < k ∧
      curve a b ∣ (F^k) (curve a b)) :
    ∃ k : ℕ, 0 < k ∧ defect (F^k) b = 0 := by
  classical
  by_contra! hh
  let S (n : ℕ) : Set ℝ := {a | curve a b ∣ defect (F^(n+1)) b}
  have hfin (n : ℕ) : (S n).Finite := by
    apply ((finite_primeDivs _ (hh (n+1) (by omega))).preimage (curve_distinct b).injOn).subset
    intro a ha
    exact ⟨curve a b,curve_prime a b,ha,rfl⟩
  apply (Set.not_countable_univ (α := ℝ))
  apply (Set.countable_iUnion (fun n => (hfin n).countable)).mono
  intro a _
  obtain ⟨_ | k,hk,hdiv⟩ := h a
  · omega
  · exact Set.mem_iUnion.mpr ⟨k,curve_dvd_defect _ _ _ hdiv⟩

def generator : H := ⟨1,0,0⟩

lemma generator_infinite (n : ℕ) (hn : 0 < n) : generator ^ n ≠ 1 := by
  have he (k : ℕ) : (generator^k).a = (k : ℤ) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ]
      change (generator^k).a + 1 = _
      rw [ih]; push_cast; rfl
  intro h
  have h' := he n
  rw [h] at h'
  change 0 = (n : ℤ) at h'
  omega

lemma exists_pencil (ρ : H →* G) (hρ : Function.Injective ρ) :
    ∃ a b : ℝ, (b = 0 ∨ b = 1) ∧ Separates (orbitTable ρ (pencil a b)) := by
  by_contra! h
  have hpower (b : ℝ) (hb : b = 0 ∨ b = 1) :
      ∃ k : ℕ, 0 < k ∧ defect (ρ generator ^ k) b = 0 := by
    apply pencil_power
    intro a
    apply period_of_bad_record
    rw [← sep_iff_inj]
    exact h a b hb
  obtain ⟨k,hk,h₀⟩ := hpower 0 (.inl rfl)
  obtain ⟨l,hl,h₁⟩ := hpower 1 (.inr rfl)
  have hpow : ρ generator ^ (k*l) = 1 := both_pencils
    (by rw [pow_mul]; exact preserving_pow h₀ l)
    (by rw [Nat.mul_comm,pow_mul]; exact preserving_pow h₁ k)
  exact generator_infinite (k*l) (Nat.mul_pos hk hl)
    (hρ (by simpa only [map_pow,map_one] using hpow))

end
end OMA.S_mo_100962

/-! ## Reconstructing an action from right shifts and matching records -/

namespace OMA.S_mo_100962
noncomputable section

def shift (h : H) (v : H → B) : H → B := fun g => v (g*h)

lemma shift_one (v : H → B) : shift 1 v = v := by funext g; simp [shift]
lemma shift_mul (h k : H) (v : H → B) : shift h (shift k v) = shift (h*k) v := by
  funext g
  simp [shift, mul_assoc]

lemma measure_translate (v : H → B) (w : Weight) (h : H) :
    measure v (translate w h) = measure (shift h v) w := by
  simp only [measure, Finsupp.linearCombination_apply, smul_eq_mul, translate, shift]
  exact Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul ..)

lemma measure_difference (v : H → B) (h : H) (i : H × ℕ) :
    measure v (Finsupp.single (i.1*h,i.2) 1 - Finsupp.single i 1) =
      PowerSeries.coeff i.2 ((shift h v) i.1) - PowerSeries.coeff i.2 (v i.1) := by
  simp [measure,shift]

lemma orbit_shift (ρ : H →* G) (e : Arc) (h : H) (f : A) :
    shift h (record (orbitTable ρ e) f) = record (orbitTable ρ e) (ρ h f) := by
  funext g
  change e ((ρ (g*h)) f) = e ((ρ g) (ρ h f))
  rw [map_mul, AlgEquiv.mul_apply]

def Stable (S : Subalgebra ℝ (H → B)) : Prop :=
  ∀ h : H, ∀ v ∈ S, shift h v ∈ S

lemma stable_iff (T : Table) : Stable (record T).range ↔
    ∀ h w, w ∈ relations T → translate w h ∈ relations T := by
  constructor
  · intro hs h w hw
    rw [mem_rel_iff] at hw ⊢
    intro v hv
    rw [measure_translate]
    exact hw _ (hs h v hv)
  · intro hk h v hv
    rw [mem_range_iff] at hv ⊢
    intro w hw
    rw [← measure_translate]
    exact hv _ (hk h w hw)

lemma orbit_stable (ρ : H →* G) (e : Arc) : Stable (record (orbitTable ρ e)).range := by
  rintro h _ ⟨p,rfl⟩
  exact ⟨_,(orbit_shift ρ e h p).symm⟩

def restrictedShift {S : Subalgebra ℝ (H → B)} (hs : Stable S) (h : H) : S ≃ₐ[ℝ] S where
  toFun v := ⟨shift h v,hs h v v.property⟩
  invFun v := ⟨shift h⁻¹ v,hs h⁻¹ v v.property⟩
  left_inv v := Subtype.ext (by simp [shift_mul,shift_one])
  right_inv v := Subtype.ext (by simp [shift_mul,shift_one])
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def lifted (T : Table) (ht : Function.Injective (record T)) (hs : Stable (record T).range)
    (h : H) : G :=
  let E := AlgEquiv.ofInjective (record T) ht
  (E.trans (restrictedShift hs h)).trans E.symm

lemma lifted_spec (T : Table) (ht : Function.Injective (record T))
    (hs : Stable (record T).range) (h : H) (p : A) :
    record T (lifted T ht hs h p) = shift h (record T p) := by
  let E := AlgEquiv.ofInjective (record T) ht
  exact congrArg Subtype.val (E.apply_symm_apply ((restrictedShift hs h) (E p)))

def tableAction (T : Table) (ht : Function.Injective (record T)) (hs : Stable (record T).range) :
    H →* G where
  toFun := lifted T ht hs
  map_one' := by
    apply AlgEquiv.ext
    intro p
    exact ht ((lifted_spec ..).trans (shift_one _))
  map_mul' h k := by
    apply AlgEquiv.ext
    intro p
    apply ht
    rw [AlgEquiv.mul_apply,lifted_spec,lifted_spec,lifted_spec,shift_mul]

lemma action_spec (T : Table) (ht : Function.Injective (record T))
    (hs : Stable (record T).range) (h : H) (p : A) :
    record T (tableAction T ht hs h p) = shift h (record T p) :=
  lifted_spec ..

lemma faithful_shifts (T : Table) :
    (∀ h : H, h ≠ 1 → ∃ i : H × ℕ,
      Finsupp.single (i.1*h,i.2) 1 - Finsupp.single i 1 ∉ relations T) ↔
    (∀ h : H, (∀ v ∈ (record T).range, shift h v = v) → h = 1) := by
  constructor
  · intro hd h hf
    by_contra hh
    obtain ⟨i,hi⟩ := hd h hh
    apply hi
    rw [mem_rel_iff]
    intro v hv
    rw [measure_difference, hf v hv, sub_self]
  · intro hh h hn
    by_contra! hd
    apply hn
    apply hh
    intro v hv
    funext g
    apply PowerSeries.ext
    intro n
    have he := (mem_rel_iff T _).mp (hd (g,n)) v hv
    exact sub_eq_zero.mp ((measure_difference v h (g,n)).symm.trans he)

lemma equal_ranges {T U : Table} (hk : relations T = relations U) :
    (record T).range = (record U).range := by
  ext v
  simp only [mem_range_iff,hk]

lemma matched_records (T U : Table) (ht : Separates T) (hu : Separates U)
    (hk : relations T = relations U) : ∃ J : G, ∀ p, record T (J p) = record U p := by
  let E := AlgEquiv.ofInjective (record T) ((sep_iff_inj T).mp ht)
  let F := AlgEquiv.ofInjective (record U) ((sep_iff_inj U).mp hu)
  let R := Subalgebra.equivOfEq _ _ (equal_ranges hk.symm)
  refine ⟨(F.trans R).trans E.symm,fun p => ?_⟩
  exact congrArg Subtype.val (E.apply_symm_apply (R (F p)))

lemma records_intertwine {ρ σ : H →* G} {e f : Arc} (J : G)
    (he : Separates (orbitTable ρ e))
    (hJ : ∀ p, record (orbitTable ρ e) (J p) = record (orbitTable σ f) p)
    (g : H) : ρ g * J = J * σ g := by
  apply AlgEquiv.ext
  intro p
  apply (sep_iff_inj _).mp he
  simp only [AlgEquiv.mul_apply,hJ,← orbit_shift]

lemma common_conjugate {ρ σ : H →* G} {K : Parameter} (hr : K ∈ signature ρ)
    (hs : K ∈ signature σ) : Conjugate ρ σ := by
  obtain ⟨e,he,rfl⟩ := hr
  obtain ⟨f,hf,hk⟩ := hs
  obtain ⟨J,hJ⟩ := matched_records (orbitTable ρ e) (orbitTable σ f) he hf hk.symm
  refine ⟨J⁻¹,fun g => ?_⟩
  have h := records_intertwine J he hJ g
  exact (eq_inv_mul_iff_mul_eq.mpr h.symm).trans (by simp [mul_assoc])

lemma conjugate_subset {ρ σ : H →* G} (h : Conjugate ρ σ) : signature ρ ⊆ signature σ := by
  obtain ⟨c,hc⟩ := h
  rintro K ⟨e,he,rfl⟩
  let f := e.comp c.symm.toAlgHom
  let T := orbitTable ρ e
  let U := orbitTable σ f
  have same (p : A) : record U p = record T (c.symm p) := by
    funext g
    change e (c.symm (σ g p)) = e (ρ g (c.symm p))
    rw [hc g]
    simp only [AlgEquiv.mul_apply,AlgEquiv.symm_apply_apply,AlgEquiv.aut_inv]
  have ht := (sep_iff_inj T).mp he
  have hU : Separates U := (sep_iff_inj U).mpr fun a b h => c.symm.injective
    (ht ((same a).symm.trans (h.trans (same b))))
  have hr : (record U).range = (record T).range := by
    ext b
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨c.symm p,(same p).symm⟩
    · rintro ⟨p,rfl⟩
      refine ⟨c p,?_⟩
      change record U (c p) = record T p
      rw [same,AlgEquiv.symm_apply_apply]
  refine ⟨f,hU,?_⟩
  ext w
  change w ∈ relations U ↔ w ∈ relations T
  simp only [mem_rel_iff,hr]

lemma conjugate_symm {ρ σ : H →* G} (h : Conjugate ρ σ) : Conjugate σ ρ := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c⁻¹,fun g => ?_⟩
  rw [hc]
  group

end
end OMA.S_mo_100962

/-! ## The formal inverse theorem and linear parts -/

namespace OMA.S_mo_100962
noncomputable section
open MvPowerSeries

def coords (F : A →ₐ[ℝ] A) : V → A := fun i => F (X i)

def linearForm (v : V → ℝ) : A := ∑ i, v i • X i

lemma coefficient_linearForm (v : V → ℝ) (s : V) :
    coeff (Finsupp.single s 1) (linearForm v) = v s := by
  rcases s with _ | ⟨⟩ <;> simp [linearForm, coeff_index_single_X]

lemma at_least_two (p : A) (hc : constantCoeff p = 0)
    (hl : ∀ i : V, coeff (Finsupp.single i 1) p = 0) : 2 ≤ p.order := by
  apply nat_le_order (n := 2)
  intro d hd
  rcases Nat.lt_or_ge d.degree 1 with h | h
  · have h' := (Finsupp.degree_eq_zero_iff d).mp (by omega)
    subst d
    exact hc
  · have hd' : d ∈ {j : D | j.degree = 1} := by change d.degree = 1; omega
    rw [← Finsupp.range_single_one] at hd'
    obtain ⟨i,rfl⟩ := hd'
    exact hl i

lemma order_le_hom (F : A →ₐ[ℝ] A) (p : A) : p.order ≤ (F p).order := by
  let u := coords F
  have hu : HasSubst u := hasSubst_of_constantCoeff_zero (hom_variable_zero F)
  have hlow : 1 ≤ ⨅ i, (u i).order := le_iInf (fun i =>
    one_le_order_iff_constCoeff_eq_zero.mpr (hom_variable_zero F i))
  calc
    p.order ≤ (⨅ i, (u i).order) * p.order := le_mul_of_one_le_left' hlow
    _ ≤ (p.subst u).order := le_order_subst hu p
    _ = (F p).order := by
      apply congrArg MvPowerSeries.order
      change subst (fun s => F (X s)) p = F p
      have he := AlgHom.congr_fun (hom_as_substitution F) p
      rw [substAlgHom_apply] at he
      exact he.symm

lemma jac_comp (F J : A →ₐ[ℝ] A) :
    linearPart (coords (F.comp J)) = linearPart (coords J) * linearPart (coords F) := by
  ext i j
  let p := J (X i)
  let l := linearForm (linearPart (coords J) i)
  have ho : 2 ≤ (p-l).order := by
    apply at_least_two
    · simp only [p,l,linearForm,map_sub, map_sum,constantCoeff_smul,constantCoeff_X, smul_zero,
        Finset.sum_const_zero,sub_zero]
      exact hom_variable_zero J i
    · intro s
      simp only [l,map_sub,coefficient_linearForm,sub_eq_zero]
      rfl
  have hsmall : coeff (Finsupp.single j 1) (F (p-l)) = 0 := coeff_of_lt_order
    (lt_of_lt_of_le (by simp) (ho.trans (order_le_hom F _)))
  rw [map_sub,map_sub,sub_eq_zero] at hsmall
  change coeff (Finsupp.single j 1) (F p) = _
  rw [hsmall]
  simp only [l, linearForm, map_sum, map_smul, smul_eq_mul, Matrix.mul_apply]
  rfl

lemma jac_id : linearPart (coords (AlgHom.id ℝ A)) = 1 := by
  ext i j
  simp [linearPart,coords,coeff_index_single_X,Matrix.one_apply,eq_comm]

def linearSub (M : Matrix V V ℝ) : A →ₐ[ℝ] A :=
  substAlgHom (hasSubst_of_constantCoeff_zero (a := fun i => linearForm (M i)) (by
    intro i; simp [linearForm]))

lemma jac_linearSub (M : Matrix V V ℝ) : linearPart (coords (linearSub M)) = M := by
  ext i j
  change coeff _ (substAlgHom _ (X i)) = _
  rw [substAlgHom_X,coefficient_linearForm]

lemma tangent_variable (F : A →ₐ[ℝ] A) (hJ : linearPart (coords F) = 1) (i : V) :
    2 ≤ (F (X i) - X i).order := by
  apply at_least_two
  · rw [map_sub,hom_variable_zero,constantCoeff_X,sub_self]
  · intro j
    have he := congrFun (congrFun hJ i) j
    rw [map_sub, sub_eq_zero]
    simpa only [linearPart, coords, coeff_index_single_X, Matrix.one_apply, eq_comm] using he

lemma tangent_monomial (F : A →ₐ[ℝ] A) (hJ : linearPart (coords F) = 1) (d : D) :
    (↑(d.degree + 1) : ℕ∞) ≤ (F (monomial d 1) - monomial d 1).order := by
  classical
  induction hn : d.degree using Nat.strong_induction_on generalizing d with
  | h n ih =>
    subst n
    by_cases hzero : d = 0
    · subst d; simp [monomial_zero_eq_C]
    have hd : 1 ≤ d.degree := by
      have : d.degree ≠ 0 := mt (Finsupp.degree_eq_zero_iff d).mp hzero
      omega
    obtain ⟨s,hs,hsdeg⟩ := Finsupp.exists_le_degree_eq d 1 hd
    have hs' : s ∈ Set.range (fun i : V => Finsupp.single i 1) := by
      rw [Finsupp.range_single_one]; exact hsdeg
    obtain ⟨i,rfl⟩ := hs'
    obtain ⟨e,rfl⟩ := le_iff_exists_add.mp hs
    have hi := ih e.degree (by simp) e rfl
    let q : A := monomial e 1
    have he : (monomial (Finsupp.single i 1 + e) 1 : A) = X i * q := by
      simp [q,X,monomial_mul_monomial]
    have hq : (↑e.degree : ℕ∞) ≤ (F q).order := by
      calc
        _ = q.order := (order_monomial_of_ne_zero (one_ne_zero : (1 : ℝ) ≠ 0)).symm
        _ ≤ _ := order_le_hom F q
    have hx : 1 ≤ (X i : A).order := one_le_order_iff_constCoeff_eq_zero.mpr (constantCoeff_X i)
    have h₁ : (↑(e.degree+2) : ℕ∞) ≤ ((F (X i)-X i) * F q).order := by
      have H := add_le_add (tangent_variable F hJ i) hq
      simpa [Nat.cast_add,add_comm] using H.trans le_order_mul
    have h₂ : (↑(e.degree+2) : ℕ∞) ≤ (X i * (F q-q)).order := by
      calc
        (↑(e.degree+2) : ℕ∞) = 1 + (↑(e.degree+1) : ℕ∞) := by
          rw [← Nat.cast_one (R := ℕ∞), ← Nat.cast_add]
          congr 1
          omega
        _ ≤ _ := (add_le_add hx hi).trans le_order_mul
    rw [he,map_mul]
    have hdiff : F (X i)*F q - X i*q = (F (X i)-X i)*F q + X i*(F q-q) := by ring
    rw [hdiff]
    have H := (le_min h₁ h₂).trans min_order_le_add
    have hdeg : (Finsupp.single i 1 + e).degree + 1 = e.degree + 2 := by
      simp only [map_add, Finsupp.degree_single]
      omega
    rw [hdeg]
    exact H

lemma tangent_diagonal (F : A →ₐ[ℝ] A) (hJ : linearPart (coords F) = 1)
    (d : D) (p : A) (hp : ∀ j : D, j.degree < d.degree → coeff j p = 0) :
    coeff d (F p) = coeff d p := by
  classical
  rw [coeff_hom_cut F p d d.degree le_rfl]
  conv_rhs =>
    rw [← coeff_cut d.degree p d ((mem_box ..).mpr ⟨Finsupp.le_degree _ _,Finsupp.le_degree _ _⟩)]
  simp only [cut,map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j.degree < d.degree
  · simp [hp j h]
  · have h' : (↑d.degree : ℕ∞) < (↑(j.degree+1) : ℕ∞) := by exact_mod_cast (by omega : d.degree < j.degree+1)
    have he := coeff_of_lt_order (h'.trans_le (tangent_monomial F hJ j))
    rw [map_sub,sub_eq_zero] at he
    rw [he]

def solveCoefficients (F : A →ₐ[ℝ] A) (p : A) (d : D) : ℝ :=
  p.coeff d - coeff d (F (fun j => if _h : j.degree < d.degree then solveCoefficients F p j else 0))
termination_by d.degree

lemma tangent_bijective (F : A →ₐ[ℝ] A) (hJ : linearPart (coords F) = 1) : Function.Bijective F := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro p hp
    apply MvPowerSeries.ext
    intro d
    change coeff d p = 0
    induction hn : d.degree using Nat.strong_induction_on generalizing d with
    | h n ih =>
      subst n
      rw [← tangent_diagonal F hJ d p (fun j hj => ih j.degree hj j rfl), hp, map_zero]
  · intro p
    let q : A := solveCoefficients F p
    refine ⟨q,?_⟩
    apply MvPowerSeries.ext
    intro d
    let r : A := fun j => if j.degree < d.degree then q.coeff j else 0
    have he := tangent_diagonal F hJ d (q-r) (fun j hj => by
      rw [map_sub]; change q.coeff j - (if j.degree < d.degree then q.coeff j else 0) = 0; simp [hj])
    simp only [map_sub] at he
    have hr : coeff d r = 0 := by change (if d.degree < d.degree then q.coeff d else 0) = 0; simp
    have hq : coeff d q = coeff d p - coeff d (F r) := by
      change solveCoefficients F p d = _
      rw [solveCoefficients]
      rfl
    rw [hr,hq] at he
    linarith

lemma automorphism_coordinates (u : V → A) :
    ((∀ i, constantCoeff (u i) = 0) ∧ (linearPart u).det ≠ 0) ↔
      ∃! F : G, ∀ i : V, F (X i) = u i := by
  classical
  constructor
  · rintro ⟨hu,hdet⟩
    let F := substAlgHom (R := ℝ) (hasSubst_of_constantCoeff_zero hu)
    let L := linearSub (linearPart u)⁻¹
    have hf : coords F = u := funext (fun i => substAlgHom_X _ i)
    have h₁ : Function.Bijective (F.comp L) := tangent_bijective _ (by
      rw [jac_comp,hf,jac_linearSub]; exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet))
    have h₂ : Function.Bijective (L.comp F) := tangent_bijective _ (by
      rw [jac_comp,hf,jac_linearSub]; exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet))
    have hinj : Function.Injective F := fun p q he => h₂.1 (congrArg L he)
    have hsur : Function.Surjective F := fun p => by
      obtain ⟨q,hq⟩ := h₁.2 p
      exact ⟨L q,hq⟩
    let E := AlgEquiv.ofBijective F ⟨hinj,hsur⟩
    refine ⟨E,fun i => congrFun hf i,?_⟩
    intro J hJ
    exact AlgEquiv.ext (AlgHom.congr_fun (hom_ext_variables (F := J.toAlgHom) (J := F)
      (fun i => (hJ i).trans (congrFun hf i).symm)))
  · rintro ⟨F,hF,_⟩
    have he : coords F.toAlgHom = u := funext hF
    refine ⟨fun i => hF i ▸ hom_variable_zero F.toAlgHom i,?_⟩
    have hid : F.symm.toAlgHom.comp F.toAlgHom = AlgHom.id ℝ A :=
      AlgHom.ext (fun p => F.symm_apply_apply p)
    have hm := jac_comp F.symm.toAlgHom F.toAlgHom
    rw [hid,jac_id,he] at hm
    intro hn
    have := congrArg Matrix.det hm
    simp [Matrix.det_mul,hn] at this

end
end OMA.S_mo_100962

/-! ## Recovering coordinates from permitted one-variable tables -/

namespace OMA.S_mo_100962
noncomputable section
open MvPowerSeries

def arcValues (e : Arc) : RawArc := ⟨fun s => e (X s), hom_variable_zero e⟩

lemma read_values (e : Arc) : readArc (arcValues e) = e := (hom_as_substitution e).symm

lemma read_coord (u : RawArc) (s : V) : readArc u (X s) = u.val s :=
  substAlgHom_X (R := ℝ) (hasSubst_of_constantCoeff_zero u.property) s

lemma read_table_values (T : Table) : readTable (fun g => arcValues (T g)) = T :=
  funext (fun g => read_values (T g))

lemma read_parabola (a b : ℝ) : readArc (parabola a b) = pencil a b := by
  apply hom_ext_variables
  rintro (_ | ⟨⟩)
  · rw [read_coord,pencil_y]; rfl
  · rw [read_coord,pencil_x]; rfl

lemma recovered_coordinates (U : RawTable) (W : D → Weight) (hW : ReadsCoefficients U W)
    (ht : Function.Injective (record (readTable U))) (hs : Stable (record (readTable U)).range)
    (h : H) (s : V) :
    tableAction (readTable U) ht hs h (X s) = recovered U W h s := by
  let T := readTable U
  let p : A := tableAction T ht hs h (X s)
  apply MvPowerSeries.ext
  intro d
  have hw : ReadsOne (entry T) d (W d) := hW d
  calc
    coeff d p = measure (record T p) (W d) := read_coefficient T p d (W d) hw
    _ = measure (shift h (record T (X s))) (W d) := by rw [action_spec]
    _ = coeff d (recovered U W h s) := by
      simp only [measure,Finsupp.linearCombination_apply,smul_eq_mul,shift,record,AlgHom.pi_apply]
      change (W d).sum (fun i r => r * PowerSeries.coeff i.2 (readArc (U (i.1*h)) (X s))) = _
      simp only [read_coord]
      rfl

lemma family_eq (U : RawTable) (W : D → Weight) (ρ : H →* G)
    (hρ : ∀ h s, ρ h (X s) = recovered U W h s) :
    parameterFamily U W = signature ρ := by
  have hm (q : RawArc) : newEntry U W q = entry (orbitTable ρ (readArc q)) := by
    funext i d
    simp only [newEntry, entry, orbitTable, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      monomial_eq', map_one, one_mul, Finsupp.prod, map_prod, map_pow, hρ]
  ext K
  constructor
  · rintro ⟨q,h₁,h₂⟩
    rw [hm] at h₁ h₂
    exact ⟨readArc q,h₁,h₂⟩
  · rintro ⟨e,h₁,h₂⟩
    refine ⟨arcValues e,?_⟩
    rw [hm,read_values]
    exact ⟨h₁,h₂⟩

lemma realize_raw (U : RawTable) (W : D → Weight) (hU : Permitted U) (hW : ReadsCoefficients U W) :
    ∃ ρ : H →* G, Function.Injective ρ ∧ relations (readTable U) ∈ signature ρ ∧
      (∀ h s, ρ h (X s) = recovered U W h s) ∧ parameterFamily U W = signature ρ := by
  obtain ⟨hsep,hstab,hfaith⟩ := hU
  let T := readTable U
  let ht := (sep_iff_inj T).mp hsep
  let hs := (stable_iff T).mpr hstab
  let ρ := tableAction T ht hs
  have faithful : Function.Injective ρ := by
    rw [injective_iff_map_eq_one]
    intro h he
    apply (faithful_shifts T).mp hfaith
    rintro _ ⟨p,rfl⟩
    change shift h (record T p) = record T p
    rw [← action_spec T ht hs]
    change record T (ρ h p) = _
    rw [he]
    rfl
  have ht' : orbitTable ρ (T 1) = T := by
    funext h
    apply AlgHom.ext
    intro p
    change T 1 ((tableAction T ht hs h) p) = T h p
    simpa only [record, AlgHom.pi_apply, shift, one_mul] using congrFun (action_spec T ht hs h p) 1
  have hcoord := recovered_coordinates U W hW ht hs
  exact ⟨ρ,faithful,⟨T 1,by rw [ht']; exact hsep,by rw [ht']⟩,hcoord,family_eq U W ρ hcoord⟩

lemma raw_of_action (ρ : H →* G) (hρ : Function.Injective ρ) :
    ∃ (U : RawTable) (W : D → Weight), Permitted U ∧ ReadsCoefficients U W ∧
      ∀ h s, ρ h (X s) = recovered U W h s := by
  obtain ⟨a,b,_,hsep⟩ := exists_pencil ρ hρ
  let T := orbitTable ρ (pencil a b)
  let U : RawTable := fun g => arcValues (T g)
  have hu : readTable U = T := read_table_values T
  have ht : Function.Injective (record T) := (sep_iff_inj T).mp hsep
  have hs : Stable (record T).range := orbit_stable ρ (pencil a b)
  have hU : Permitted U := by
    change Separates (readTable U) ∧
      (∀ h w, w ∈ relations (readTable U) → translate w h ∈ relations (readTable U)) ∧
      ∀ h : H, h ≠ 1 → ∃ i : H × ℕ,
        Finsupp.single (i.1*h,i.2) 1 - Finsupp.single i 1 ∉ relations (readTable U)
    rw [hu]
    refine ⟨hsep,(stable_iff T).mp hs,(faithful_shifts T).mpr ?_⟩
    intro h hh
    apply hρ
    rw [map_one]
    apply AlgEquiv.ext
    intro p
    apply ht
    change record (orbitTable ρ (pencil a b)) (ρ h p) = _
    rw [← orbit_shift]
    exact hh _ ⟨p,rfl⟩
  choose W hw using hsep
  have hW : ReadsCoefficients U W := by
    change ∀ d, ReadsOne (entry (readTable U)) d (W d)
    rw [hu]
    exact hw
  have ht' : Function.Injective (record (readTable U)) := hu ▸ ht
  have hs' : Stable (record (readTable U)).range := hu ▸ hs
  refine ⟨U,W,hU,hW,fun h s => ?_⟩
  rw [← recovered_coordinates U W hW ht' hs']
  apply ht'
  rw [action_spec,hu]
  exact (orbit_shift ρ (pencil a b) h (X s)).symm

lemma representative_unique (U : RawTable) (hU : Permitted U)
    (W Z : D → Weight) (hW : ReadsCoefficients U W) (hZ : ReadsCoefficients U Z) :
    representative U Z = representative U W := by
  obtain ⟨hsep,hstable,_⟩ := hU
  let ht := (sep_iff_inj (readTable U)).mp hsep
  let hs := (stable_iff (readTable U)).mpr hstable
  funext g s
  exact (recovered_coordinates U Z hZ ht hs g⁻¹ s).symm.trans
    (recovered_coordinates U W hW ht hs g⁻¹ s)

end
end OMA.S_mo_100962

/-! ## Ordinary composition, geometric conjugacy and its coefficients -/

namespace OMA.S_mo_100962
noncomputable section
open MvPowerSeries

def autCoords (F : G) : V → A := fun i => F (X i)

lemma autCoords_injective : Function.Injective autCoords := by
  intro F J h
  exact AlgEquiv.ext (AlgHom.congr_fun (hom_ext_variables (F := F.toAlgHom)
    (J := J.toAlgHom) (congrFun h)))

lemma autCoords_formal (F : G) : FormalPair (autCoords F) :=
  (automorphism_coordinates _).mpr ⟨F,fun _ => rfl,fun _ h => autCoords_injective (funext h)⟩

lemma autCoords_one : autCoords 1 = X := rfl

lemma autCoords_mul (F J : G) : autCoords (F*J) = composePair (autCoords J) (autCoords F) := by
  funext i
  change F (J (X i)) = _
  have he := AlgHom.congr_fun (hom_as_substitution F.toAlgHom) (J (X i))
  rw [substAlgHom_apply] at he
  exact he

lemma geometric_formal (ρ : H →* G) : FormalAction (geometricCoordinates ρ) := by
  refine ⟨fun h => autCoords_formal _,?_,?_⟩
  · change autCoords (ρ (1 : H)⁻¹) = _
    rw [inv_one,map_one,autCoords_one]
  · intro g h
    change autCoords (ρ (g*h)⁻¹) = _
    rw [mul_inv_rev,map_mul,autCoords_mul]
    rfl

lemma geometric_unique {ρ σ : H →* G} (h : geometricCoordinates ρ = geometricCoordinates σ) :
    ρ = σ := by
  apply MonoidHom.ext
  intro g
  apply autCoords_injective
  have he := congrFun h g⁻¹
  change autCoords (ρ g⁻¹⁻¹) = autCoords (σ g⁻¹⁻¹) at he
  simpa only [inv_inv] using he

lemma geometric_correspondence (f : H → V → A) :
    FormalAction f ↔ ∃! ρ : H →* G, geometricCoordinates ρ = f := by
  constructor
  · rintro ⟨hpair,hone,hmul⟩
    have he (g : H) : ∃ F : G, autCoords F = f g := by
      obtain ⟨F,hF,_⟩ := (automorphism_coordinates _).mp (hpair g)
      exact ⟨F,funext hF⟩
    choose E hE using he
    let ρ : H →* G :=
      { toFun := fun g => E g⁻¹
        map_one' := autCoords_injective (by rw [inv_one,hE,hone,autCoords_one])
        map_mul' := fun g h => autCoords_injective (by rw [mul_inv_rev,hE,hmul,autCoords_mul,hE,hE]) }
    have hf : geometricCoordinates ρ = f := by
      funext g
      change autCoords (E g⁻¹⁻¹) = f g
      rw [inv_inv,hE]
    exact ⟨ρ,hf,fun σ hσ => geometric_unique (hσ.trans hf.symm)⟩
  · rintro ⟨ρ,rfl,_⟩
    exact geometric_formal ρ

lemma geometric_injective (ρ : H →* G) :
    Function.Injective (geometricCoordinates ρ) ↔ Function.Injective ρ := by
  constructor
  · intro hi g h he
    have hj : geometricCoordinates ρ g⁻¹ = geometricCoordinates ρ h⁻¹ := by
      change autCoords (ρ g⁻¹⁻¹) = autCoords (ρ h⁻¹⁻¹)
      rw [inv_inv,inv_inv,he]
    exact inv_injective (hi hj)
  · intro hi g h he
    exact inv_injective (hi (autCoords_injective he))

lemma geometric_conjugacy (ρ σ : H →* G) :
    CoordConjugate (geometricCoordinates ρ) (geometricCoordinates σ) ↔ Conjugate ρ σ := by
  constructor
  · rintro ⟨u,hpair,hh⟩
    obtain ⟨J,hJ,_⟩ := (automorphism_coordinates _).mp hpair
    have hu : autCoords J = u := funext hJ
    refine ⟨J⁻¹,fun g => ?_⟩
    have he := hh g⁻¹
    change composePair u (autCoords (ρ g⁻¹⁻¹)) = composePair (autCoords (σ g⁻¹⁻¹)) u at he
    rw [inv_inv,← hu,← autCoords_mul,← autCoords_mul] at he
    have hs := autCoords_injective he
    exact (eq_inv_mul_iff_mul_eq.mpr hs.symm).trans (by simp [mul_assoc])
  · rintro ⟨c,hc⟩
    refine ⟨autCoords c⁻¹,autCoords_formal _,fun g => ?_⟩
    change composePair _ (autCoords (ρ g⁻¹)) = composePair (autCoords (σ g⁻¹)) _
    rw [← autCoords_mul,← autCoords_mul,hc]
    congr 1
    group

lemma coord_matrix (ρ : H →* G) (q : RawArc) :
    coordEntry (geometricCoordinates ρ) q = entry (orbitTable ρ (readArc q)) := by
  funext i d
  simp only [coordEntry,geometricCoordinates,inv_inv,entry,orbitTable,
    AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,monomial_eq',map_one,one_mul,Finsupp.prod,map_prod,map_pow]

lemma coord_signature (ρ : H →* G) : coordSignature (geometricCoordinates ρ) = signature ρ := by
  ext K
  constructor
  · rintro ⟨q,h₁,h₂⟩
    rw [coord_matrix] at h₁ h₂
    exact ⟨readArc q,h₁,h₂⟩
  · rintro ⟨e,h₁,h₂⟩
    refine ⟨arcValues e,?_⟩
    rw [coord_matrix,read_values]
    exact ⟨h₁,h₂⟩

lemma recovered_conjugator (f k : H → V → A) (q r : RawArc) (W : D → Weight)
    (hf : FormalAction f) (hk : FormalAction k) (hw : ∀ d, ReadsOne (coordEntry f q) d (W d))
    (hs : RowsSpan (coordEntry k r)) (he : rowKernel (coordEntry f q) = rowKernel (coordEntry k r)) :
    FormalPair (conjugatingPair k r W) ∧ ∀ g,
      composePair (conjugatingPair k r W) (f g) = composePair (k g) (conjugatingPair k r W) := by
  obtain ⟨ρ,rfl,_⟩ := (geometric_correspondence f).mp hf
  obtain ⟨σ,rfl,_⟩ := (geometric_correspondence k).mp hk
  rw [coord_matrix] at hw hs
  rw [coord_matrix,coord_matrix] at he
  let T := orbitTable ρ (readArc q)
  let U := orbitTable σ (readArc r)
  have ht : Separates T := fun d => ⟨W d,hw d⟩
  obtain ⟨J,hJ⟩ := matched_records T U ht hs he
  have hu : autCoords J = conjugatingPair (geometricCoordinates σ) r W := by
    funext s
    apply MvPowerSeries.ext
    intro d
    calc
      coeff d (J (X s)) = measure (record T (J (X s))) (W d) :=
        read_coefficient T _ d (W d) (hw d)
      _ = measure (record U (X s)) (W d) := by rw [hJ]
      _ = _ := by
        simp only [U,measure,Finsupp.linearCombination_apply,smul_eq_mul,record,AlgHom.pi_apply,
          orbitTable,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom]
        change _ = (W d).sum (fun i z => z * PowerSeries.coeff i.2 (readArc r ((σ i.1⁻¹⁻¹) (X s))))
        simp only [inv_inv]
  rw [← hu]
  refine ⟨autCoords_formal J,fun g => ?_⟩
  change composePair _ (autCoords (ρ g⁻¹)) = composePair (autCoords (σ g⁻¹)) _
  rw [← autCoords_mul,← autCoords_mul]
  exact congrArg autCoords (records_intertwine J ht hJ g⁻¹)

end
end OMA.S_mo_100962

/-! ## The classification and its exact parameter space -/

namespace OMA.S_mo_100962
noncomputable section

lemma signature_nonempty (ρ : H →* G) (h : Function.Injective ρ) : (signature ρ).Nonempty := by
  obtain ⟨a,b,_,hs⟩ := exists_pencil ρ h
  exact ⟨_,pencil a b,hs,rfl⟩

lemma classify_records (ρ σ : H →* G) (hρ : Function.Injective ρ) :
    (Conjugate ρ σ ↔ signature ρ = signature σ) ∧
    (Conjugate ρ σ ↔ ∃ K, K ∈ signature ρ ∧ K ∈ signature σ) := by
  have same (h : Conjugate ρ σ) : signature ρ = signature σ :=
    Set.Subset.antisymm (conjugate_subset h) (conjugate_subset (conjugate_symm h))
  have common (h : signature ρ = signature σ) : ∃ K, K ∈ signature ρ ∧ K ∈ signature σ := by
    obtain ⟨K,hK⟩ := signature_nonempty ρ hρ
    exact ⟨K,hK,h ▸ hK⟩
  have back : (∃ K, K ∈ signature ρ ∧ K ∈ signature σ) → Conjugate ρ σ := by
    rintro ⟨K,h₁,h₂⟩
    exact common_conjugate h₁ h₂
  exact ⟨⟨same,back ∘ common⟩,⟨common ∘ same,back⟩⟩

lemma all_representatives (f : H → V → A) (hf : FormalAction f) (hi : Function.Injective f) :
    ∃ (U : RawTable) (W : D → Weight),
      Permitted U ∧ ReadsCoefficients U W ∧ representative U W = f := by
  obtain ⟨ρ,rfl,_⟩ := (geometric_correspondence f).mp hf
  obtain ⟨U,W,hU,hW,hc⟩ := raw_of_action ρ ((geometric_injective ρ).mp hi)
  exact ⟨U,W,hU,hW,funext (fun g => funext (fun s => (hc g⁻¹ s).symm))⟩

lemma realizes_representative (U : RawTable) (W : D → Weight) (hU : Permitted U)
    (hW : ReadsCoefficients U W) :
    FormalAction (representative U W) ∧ Function.Injective (representative U W) ∧
    rowKernel (tableEntry U) ∈ coordSignature (representative U W) ∧
    coordSignature (representative U W) = parameterFamily U W := by
  obtain ⟨ρ,hρ,hK,hcoord,hfamily⟩ := realize_raw U W hU hW
  have he : representative U W = geometricCoordinates ρ :=
    funext (fun g => funext (fun s => (hcoord g⁻¹ s).symm))
  rw [he,coord_signature]
  exact ⟨geometric_formal ρ,(geometric_injective ρ).mpr hρ,hK,hfamily.symm⟩

end
end OMA.S_mo_100962

open OMA.S_mo_100962 in
theorem OMA.solution : type_of% @OMA.S_mo_100962.main := by
  refine ⟨?_, ?_, all_representatives, ?_, ?_, recovered_conjugator⟩
  · intro f hf hi
    obtain ⟨ρ,rfl,_⟩ := (geometric_correspondence f).mp hf
    obtain ⟨a,b,hb,he⟩ := exists_pencil ρ ((geometric_injective ρ).mp hi)
    refine ⟨a,b,hb,?_⟩
    rw [coord_matrix,read_parabola]
    exact he
  · intro f k hf hk hi _
    obtain ⟨ρ,rfl,_⟩ := (geometric_correspondence f).mp hf
    obtain ⟨σ,rfl,_⟩ := (geometric_correspondence k).mp hk
    obtain ⟨same,common⟩ := classify_records ρ σ ((geometric_injective ρ).mp hi)
    rw [geometric_conjugacy,coord_signature,coord_signature]
    refine ⟨same,common,?_⟩
    intro q hq
    have hK : rowKernel (coordEntry (geometricCoordinates ρ) q) ∈ signature ρ := by
      rw [← coord_signature]
      exact ⟨q,hq,rfl⟩
    exact ⟨fun h => same.mp h ▸ hK,fun h => common.mpr ⟨_,hK,h⟩⟩
  · intro S
    constructor
    · rintro ⟨f,hf,hi,rfl⟩
      obtain ⟨U,W,hU,hW,rfl⟩ := all_representatives f hf hi
      exact ⟨U,W,hU,hW,(realizes_representative U W hU hW).2.2.2.symm⟩
    · rintro ⟨U,W,hU,hW,rfl⟩
      obtain ⟨hf,hi,_,hs⟩ := realizes_representative U W hU hW
      exact ⟨_,hf,hi,hs⟩
  · intro U W hU hW
    obtain ⟨hf,hi,hK,hs⟩ := realizes_representative U W hU hW
    exact ⟨hf,hi,hK,hs,fun Z hZ => representative_unique U hU W Z hW hZ⟩

import OMAStatements.S_mo_155482

/-!
Source: https://mathoverflow.net/questions/155482
Credit: @Cameron-Lyons (Codex)

Proof order. Establish unique factorization upstairs by Weierstrass
preparation after a change of direction. Characterize reflexive ideals
by a common factor and extract a single weight using the lowest order.
Compute the chart rings and their overlaps. Identify the completed
hypersurface by division using a normal form for each monomial. Prove
extension across codimension two for normal charts and use smallness
to establish reflexivity. The two extremal monomials cover the target.
-/

namespace OMA.S_mo_155482
noncomputable section
open scoped Classical
open MvPowerSeries
variable {σ K : Type} [Field K]

section

def slot (D : Finset σ) (d : σ →₀ ℕ) : Option σ :=
  if h : ∃ i ∈ D, 1 ≤ d i then some h.choose else none

def removeVar (D : Finset σ) (i : σ) (f : MvPowerSeries σ K) : MvPowerSeries σ K :=
  fun d =>
    let e := d + Finsupp.single i 1
    if slot D e = some i then coeff e f else 0

lemma part_coeff (D : Finset σ) (i : σ) (f : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (X i * removeVar D i f) = if slot D d = some i then coeff d f else 0 := by
  rw [X_def,coeff_monomial_mul]
  split
  · rename_i h
    rw [one_mul]
    change (if slot D (d - Finsupp.single i 1 + Finsupp.single i 1) = some i then
      coeff (d - Finsupp.single i 1 + Finsupp.single i 1) f else 0) = _
    rw [tsub_add_cancel_of_le h]
  · rename_i h
    symm
    apply if_neg
    unfold slot
    split
    · rename_i he
      intro ha
      have e := Option.some.inj ha
      subst i
      exact h (Finsupp.single_le_iff.mpr he.choose_spec.2)
    · simp

lemma by_variables (D : Finset σ) (f : MvPowerSeries σ K)
    (h : ∀ d, coeff d f ≠ 0 → ∃ i ∈ D, 1 ≤ d i) :
    f = ∑ i ∈ D, X i * removeVar D i f := by
  ext d
  rw [map_sum]
  simp only [part_coeff]
  by_cases hc : coeff d f = 0
  · simp [hc]
  · have he := h d hc
    simp [slot,dif_pos he,he.choose_spec.1]

lemma complete_local (σ K : Type) [Field K] [Finite σ] :
    IsAdicComplete (IsLocalRing.maximalIdeal (MvPowerSeries σ K)) (MvPowerSeries σ K) := by
  let : Fintype σ := Fintype.ofFinite σ
  have eq : IsLocalRing.maximalIdeal (MvPowerSeries σ K) =
      Ideal.span (Set.range X) := by
    apply le_antisymm
    · intro f hf
      change ¬IsUnit f at hf
      rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero,not_not] at hf
      have h (d : σ →₀ ℕ) (hd : coeff d f ≠ 0) : ∃ i ∈ Finset.univ, 1 ≤ d i := by
        by_contra! hh
        have he : d = 0 := by
          ext i
          exact Nat.lt_one_iff.mp (hh i (Finset.mem_univ _))
        exact hd (by rw [he,coeff_zero_eq_constantCoeff_apply,hf])
      rw [by_variables Finset.univ f h]
      exact Ideal.sum_mem _ fun i _ =>
        Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self i))
    · apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change ¬IsUnit (X i : MvPowerSeries σ K)
      simp [isUnit_iff_constantCoeff]
  rw [eq]
  infer_instance

end

section
open IsLocalRing
variable {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A]

lemma polynomial_unit {p q : Polynomial A} (hp : p.IsDistinguishedAt (maximalIdeal A))
    (hd : q ∣ p) (hu : IsUnit (q : PowerSeries A)) : IsUnit q := by
  have hl : IsUnit q.leadingCoeff := by
    obtain ⟨r,hr⟩ := hd
    apply isUnit_of_dvd_one
    exact ⟨r.leadingCoeff,by rw [← Polynomial.leadingCoeff_mul,← hr,hp.monic.leadingCoeff]⟩
  rw [PowerSeries.isUnit_iff_constantCoeff,Polynomial.constantCoeff_coe] at hu
  let t := q.map (residue A)
  have hh : t ∣ (Polynomial.X : Polynomial (ResidueField A)) ^ p.natDegree := by
    have hm : p.map (residue A) = Polynomial.X ^ p.natDegree := hp.map_eq_X_pow
    rw [← hm]
    exact Polynomial.map_dvd (residue A) hd
  have ht : IsUnit t := by
    obtain ⟨n,_,hn⟩ := (dvd_prime_pow Polynomial.prime_X _).mp hh
    rcases n with _|n
    · exact isUnit_of_dvd_one (by simpa only [pow_zero] using hn.dvd)
    · exfalso
      have ha : Polynomial.X ∣ t :=
        (dvd_pow_self Polynomial.X (Nat.succ_ne_zero n)).trans hn.symm.dvd
      have hb := Polynomial.X_dvd_iff.mp ha
      rw [show t = _ from rfl,Polynomial.coeff_map] at hb
      exact (hu.map (residue A)).ne_zero hb
  have hh' : q.natDegree ≤ t.natDegree := by
    apply Polynomial.le_natDegree_of_ne_zero
    rw [show t = _ from rfl,Polynomial.coeff_map]
    exact (hl.map (residue A)).ne_zero
  rw [Polynomial.natDegree_eq_zero_of_isUnit ht] at hh'
  exact Polynomial.isUnit_iff.mpr ⟨_,hu,(Polynomial.eq_C_of_natDegree_eq_zero
    (Nat.eq_zero_of_le_zero hh')).symm⟩

lemma weierstrass_prime [IsAdicComplete (maximalIdeal A) A] [UniqueFactorizationMonoid A]
    {g : PowerSeries A} (hg : Irreducible g) (hn : g.map (residue A) ≠ 0) : Prime g := by
  let p := g.weierstrassDistinguished hn
  have hp : p.IsDistinguishedAt (maximalIdeal A) :=
    PowerSeries.isDistinguishedAt_weierstrassDistinguished hn
  have ha : Associated (p : PowerSeries A) g :=
    ⟨(PowerSeries.isUnit_weierstrassUnit hn).unit,
      (PowerSeries.eq_weierstrassDistinguished_mul_weierstrassUnit hn).symm⟩
  have hi := ha.irreducible_iff.mpr hg
  have h : Irreducible p := by
    constructor
    · intro hu
      exact hi.not_isUnit (hu.map Polynomial.coeToPowerSeries.ringHom)
    · intro a b e
      have eq : (p : PowerSeries A) = a * (b : PowerSeries A) := by rw [e,Polynomial.coe_mul]
      exact (hi.isUnit_or_isUnit eq).imp
        (polynomial_unit hp (dvd_of_mul_right_eq b e.symm))
        (polynomial_unit hp (dvd_of_mul_left_eq a e.symm))
  have hdom : IsDomain (Polynomial A ⧸ Ideal.span {p}) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr ((Ideal.span_singleton_prime h.ne_zero).mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp h))
  let e := PowerSeries.algEquivQuotientWeierstrassDistinguished hn
  exact (Ideal.span_singleton_prime hg.ne_zero).mp ((Ideal.Quotient.isDomain_iff_prime _).mp
    (Function.Injective.isDomain e.symm e.symm.injective))
end

section
variable [Finite σ]

def sliceP (n : ℕ) (f : MvPowerSeries σ K) :=
  MvPolynomial.homogeneousComponent n (truncTotal (n+1) f)

lemma coeff_slice (n : ℕ) (f : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    MvPolynomial.coeff d (sliceP n f) = if d.degree = n then coeff d f else 0 := by
  rw [sliceP,MvPolynomial.coeff_homogeneousComponent]
  split
  · rename_i h
    exact coeff_truncTotal f (by omega)
  · rfl

def ray (o : σ) (v : σ → K) (i : σ) : MvPowerSeries σ K := C (v i) * X o

omit [Finite σ] in
lemma ray_coeff (o : σ) (v : σ → K) (d : σ →₀ ℕ) (n : ℕ) :
    coeff (Finsupp.single o n) (d.prod fun i k => (ray o v i) ^ k) =
      if d.degree = n then d.prod (fun i k => v i ^ k) else 0 := by
  simp only [ray,mul_pow,← map_pow,Finsupp.prod,Finset.prod_mul_distrib,
    ← map_prod,coeff_C_mul,Finset.prod_pow_eq_pow_sum,coeff_X_pow,
    (Finsupp.single_injective o).eq_iff]
  change _ * (if n = d.degree then (1:K) else 0) = _
  by_cases h : n = d.degree
  · simp [h]
  · simp [h,Ne.symm h]

lemma eval_ray (o : σ) (v : σ → K) (f : MvPowerSeries σ K) (n : ℕ) :
    coeff (Finsupp.single o n) (subst (ray o v) f) = MvPolynomial.eval v (sliceP n f) := by
  have h : HasSubst (ray o v) := ⟨by simp [ray],fun _ => Set.toFinite _⟩
  rw [coeff_subst h,MvPolynomial.eval_eq]
  have he (d : σ →₀ ℕ) :
      coeff d f • coeff (Finsupp.single o n) (d.prod fun i k => (ray o v i) ^ k) =
      MvPolynomial.coeff d (sliceP n f) * ∏ i ∈ d.support, v i ^ d i := by
    rw [ray_coeff,coeff_slice,smul_eq_mul]
    split <;> simp [Finsupp.prod]
  simp_rw [he]
  apply finsum_eq_sum_of_support_subset
  intro d hd
  exact MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hd)

lemma ray_nonzero [Infinite K] (o : σ) {f : MvPowerSeries σ K} (hf : f ≠ 0) :
    ∃ (v : σ → K) (n : ℕ), v o ≠ 0 ∧ coeff (Finsupp.single o n) (subst (ray o v) f) ≠ 0 := by
  obtain ⟨d,hd⟩ := (ne_zero_iff_exists_coeff_ne_zero f).mp hf
  have hp : sliceP d.degree f ≠ 0 := by
    intro h
    have e := coeff_slice d.degree f d
    simp [h] at e
    exact hd e.symm
  by_contra! h
  apply mul_ne_zero (MvPolynomial.X_ne_zero (R := K) o) hp
  apply MvPolynomial.funext
  intro v
  rw [map_mul,MvPolynomial.eval_X,map_zero]
  by_cases hv : v o = 0
  · rw [hv,zero_mul]
  rw [← eval_ray o,h v d.degree hv,mul_zero]
end

section
variable [Finite σ]

def shift (o : σ) (v : σ → K) (i : σ) : MvPowerSeries σ K :=
  if i = o then C (v o) * X o else X i + C (v i) * X o

def back (o : σ) (v : σ → K) (i : σ) : K :=
  if i = o then (v o)⁻¹ else -v i * (v o)⁻¹

lemma shift_ok (o : σ) (v : σ → K) : HasSubst (shift o v) := by
  refine ⟨fun i => ?_,fun _ => Set.toFinite _⟩
  by_cases h : i = o <;> simp [shift,h]

lemma undo_shift (o : σ) (v : σ → K) (h : v o ≠ 0) (f : MvPowerSeries σ K) :
    subst (shift o (back o v)) (subst (shift o v) f) = f := by
  rw [subst_comp_subst_apply (shift_ok o v) (shift_ok o (back o v))]
  have e : (fun s => subst (shift o (back o v)) (shift o v s)) =
      (X : σ → MvPowerSeries σ K) := by
    funext i
    have ha := shift_ok o (back o v)
    by_cases hi : i = o
    · subst i
      simp only [shift,ite_true,subst_mul ha,subst_C,subst_X ha,back]
      rw [← mul_assoc,← map_mul,mul_inv_cancel₀ h,map_one,one_mul]
    · rw [shift,if_neg hi,subst_add ha,subst_X ha,subst_mul ha,subst_C,subst_X ha]
      simp only [shift,hi,ite_false,ite_true,back,map_mul,map_neg]
      ring
  rw [e,subst_self]
  rfl

lemma shift_equiv (o : σ) (v : σ → K) (h : v o ≠ 0) :
    ∃ e : MvPowerSeries σ K ≃+* MvPowerSeries σ K,
      ∀ f, e f = subst (shift o v) f := by
  let g : MvPowerSeries σ K →ₐ[K] MvPowerSeries σ K := substAlgHom (shift_ok o v)
  have hg (f : MvPowerSeries σ K) : g f = subst (shift o v) f := substAlgHom_apply _ _
  have hu : Function.Bijective g := by
    refine ⟨(show Function.LeftInverse (subst (shift o (back o v))) g from
      fun f => by rw [hg,undo_shift o v h]).injective,
      fun f => ⟨subst (shift o (back o v)) f,?_⟩⟩
    have hev : back o (back o v) = v := by
      funext i
      by_cases hi : i = o
      · simp [back,hi]
      simp [back,hi,h]
    have hb : back o v o ≠ 0 := by simp [back,h]
    have hh := undo_shift o (back o v) hb f
    rw [hev] at hh
    rw [hg]
    exact hh
  exact ⟨RingEquiv.ofBijective g hu,hg⟩
end

section
variable [Finite σ]

lemma shift_coeff (o : σ) (v : σ → K) (f : MvPowerSeries σ K) (n : ℕ) :
    coeff (Finsupp.single o n) (subst (shift o v) f) =
    coeff (Finsupp.single o n) (subst (ray o v) f) := by
  let w : σ → K := fun i => if i = o then 1 else 0
  have ha := HasSubst.smul_X w
  have hv : (fun i => subst (w • X) (shift o v i)) = ray o v := by
    funext i
    by_cases h : i = o
    · subst i
      rw [shift,if_pos rfl,subst_mul ha,subst_C,subst_X ha]
      simp [ray,w]
    · rw [shift,if_neg h,subst_add ha,subst_X ha,subst_mul ha,subst_C,subst_X ha]
      simp [ray,w,h]
  have he : rescale w (subst (shift o v) f) = subst (ray o v) f := by
    rw [rescale_eq_subst,subst_comp_subst_apply (shift_ok o v) ha,hv]
  rw [← he,coeff_rescale]
  simp [Finsupp.prod_single_index,w]
end

lemma find_axis {n : ℕ} [Infinite K] {f : MvPowerSeries (Fin (n+1)) K} (hf : f ≠ 0) :
    ∃ e : MvPowerSeries (Fin (n+1)) K ≃+* PowerSeries (MvPowerSeries (Fin n) K),
      PowerSeries.map (IsLocalRing.residue _) (e f) ≠ 0 := by
  obtain ⟨v,d,hv,hd⟩ := ray_nonzero 0 hf
  obtain ⟨e,he⟩ := shift_equiv 0 v hv
  have ht : coeff (Finsupp.single 0 d) (e f) ≠ 0 := by
    rw [he,shift_coeff]
    exact hd
  refine ⟨e.trans (MvPowerSeries.finSuccEquiv K n).toRingEquiv,?_⟩
  intro h
  let g := MvPowerSeries.finSuccEquiv K n (e f)
  have hc : IsLocalRing.residue _ (PowerSeries.coeff d g) = 0 := by
    rw [← PowerSeries.coeff_map]
    exact (congrArg (PowerSeries.coeff d) h).trans (map_zero _)
  have hn : ¬IsUnit (PowerSeries.coeff d g) := Ideal.Quotient.eq_zero_iff_mem.mp hc
  apply hn
  rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero,← coeff_zero_eq_constantCoeff_apply]
  unfold g
  rw [coeff_coeff_finSuccEquiv,Finsupp.cons_zero_eq_single_zero]
  exact ht

lemma factorial_series (K : Type) [Field K] [Infinite K] (n : ℕ) :
    UniqueFactorizationMonoid (MvPowerSeries (Fin n) K) := by
  induction n with
  | zero =>
    have := NoZeroDivisors.to_isDomain (MvPowerSeries (Fin 0) K)
    have hw := (IsNoetherianRing.wfDvdMonoid : WfDvdMonoid (MvPowerSeries (Fin 0) K))
    refine { hw with irreducible_iff_prime := ?_ }
    intro f
    let e := MvPowerSeries.isEmptyEquiv (Fin 0) K
    rw [← MulEquiv.irreducible_iff e,← MulEquiv.prime_iff e]
    exact UniqueFactorizationMonoid.irreducible_iff_prime
  | succ n ih =>
    have := NoZeroDivisors.to_isDomain (MvPowerSeries (Fin n) K)
    have := NoZeroDivisors.to_isDomain (MvPowerSeries (Fin (n+1)) K)
    have hw := (IsNoetherianRing.wfDvdMonoid : WfDvdMonoid (MvPowerSeries (Fin (n+1)) K))
    have := complete_local (Fin n) K
    refine { hw with irreducible_iff_prime := ?_ }
    intro f
    refine ⟨fun hf => ?_,Prime.irreducible⟩
    obtain ⟨e,he⟩ := find_axis hf.ne_zero
    exact (MulEquiv.prime_iff e).mp (weierstrass_prime ((MulEquiv.irreducible_iff e).mpr hf) he)

section
variable {A : Type} [CommRing A] [IsDomain A]

/-- Express a reflexive ideal by divisibility tests with one denominator. -/
lemma double_dual (I : Ideal A) [Module.IsReflexive A I] {a x : A}
    (ha : a ∈ I) (ha' : a ≠ 0)
    (h : ∀ b : A, (∀ y ∈ I, a ∣ b*y) → a ∣ b*x) : x ∈ I := by
  let u : I := ⟨a,ha⟩
  have hd (f : Module.Dual A I) : a ∣ f u*x := by
    apply h
    intro y hy
    let v : I := ⟨y,hy⟩
    have ee : y • u = a • v := Subtype.ext (mul_comm y a)
    refine ⟨f v,?_⟩
    rw [mul_comm,← smul_eq_mul,← map_smul,ee,map_smul,smul_eq_mul]
  choose t ht using hd
  let F : Module.Dual A (Module.Dual A I) :=
    { toFun := t
      map_add' := by
        intro f g
        apply mul_left_cancel₀ ha'
        rw [← ht,mul_add,← ht,← ht,LinearMap.add_apply,add_mul]
      map_smul' := by
        intro c f
        apply mul_left_cancel₀ ha'
        rw [← ht,LinearMap.smul_apply,smul_eq_mul,RingHom.id_apply,smul_eq_mul,
          mul_left_comm a c,← ht,mul_assoc] }
  obtain ⟨y,hy⟩ := (Module.bijective_dual_eval A I).2 F
  have e : (y : A) = t I.subtype := DFunLike.congr_fun hy I.subtype
  have ex : x = y := mul_left_cancel₀ ha' (by rw [e,← ht];rfl)
  exact ex.symm ▸ y.property
end

section
variable {R S : Type} [CommRing R] [CommRing S]

lemma common_factor [UniqueFactorizationMonoid S] (e : R →+* S) (I : Ideal R) (hfg : I.FG) :
    ∃ g : S, (∀ x ∈ I, g ∣ e x) ∧
    ∀ a b : S, (∀ x ∈ I, a ∣ b * e x) → a ∣ b * g := by
  let := UniqueFactorizationMonoid.strongNormalizationMonoid (α := S)
  let := UniqueFactorizationMonoid.toNormalizedGCDMonoid S
  obtain ⟨t,ht⟩ := hfg
  let g := t.gcd e
  refine ⟨g,?_,?_⟩
  · have hi : I ≤ Ideal.comap e (Ideal.span {g}) := by
      rw [← ht]
      apply Ideal.span_le.mpr
      exact fun y hy => Ideal.mem_span_singleton.mpr (Finset.gcd_dvd hy)
    intro x hx
    exact Ideal.mem_span_singleton.mp (hi hx)
  · intro a b h
    apply (Finset.gcd_mul_left' t e b).dvd_iff_dvd_right.mp
    exact Finset.dvd_gcd fun y hy => h y (by rw [← ht]; exact Ideal.subset_span hy)

lemma contraction [IsDomain R] (e : R →+* S)
    (hp : ∀ x y : R, e x ∣ e y → x ∣ y)
    (I : Ideal R) [Module.IsReflexive R I] {a : R} (ha : a ∈ I) (ha' : a ≠ 0)
    (g : S) (hd : ∀ x ∈ I, g ∣ e x)
    (hm : ∀ b c : S, (∀ x ∈ I, b ∣ c * e x) → b ∣ c * g) (x : R) :
    x ∈ I ↔ g ∣ e x := by
  refine ⟨hd x,fun h => double_dual I ha ha' fun b hb => hp _ _ ?_⟩
  rw [map_mul]
  refine (hm (e a) (e b) ?_).trans (mul_dvd_mul_left _ h)
  intro y hy
  rw [← map_mul]
  exact map_dvd e (hb y hy)
end

def cut (r : ℤ) (f : Series K) : Series K :=
  fun d => if weight d = r then coeff d f else 0

lemma weight_add (m n : Fin 5 →₀ ℕ) : weight (m + n) = weight m + weight n := by
  simp [weight]
  ring

lemma ofWeight.mul {f g : Series K} {r s : ℤ} (hf : ofWeight r f) (hg : ofWeight s g) :
    ofWeight (r+s) (f*g) := by
  intro d h
  rw [coeff_mul] at h
  obtain ⟨x,hx,hx'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [← Finset.mem_antidiagonal.mp hx,weight_add,hf _ (left_ne_zero_of_mul hx'),
    hg _ (right_ne_zero_of_mul hx')]

lemma cut_coeff (r : ℤ) (f : Series K) (d : Fin 5 →₀ ℕ) :
    coeff d (cut r f) = if weight d = r then coeff d f else 0 := rfl

lemma cut_pure (r : ℤ) (f : Series K) : ofWeight r (cut r f) := by
  intro d hd
  by_contra h
  simp [cut_coeff,h] at hd

lemma ofWeight.eq_cut {r : ℤ} {f : Series K} (hf : ofWeight r f) : f = cut r f := by
  ext d
  rw [cut_coeff]
  split
  · rfl
  · rename_i h
    exact not_ne_iff.mp (mt (hf d) h)

lemma cut_mul {f : Series K} {r : ℤ} (hf : ofWeight r f) (g : Series K) (s : ℤ) :
    cut s (f*g) = f * cut (s-r) g := by
  ext d
  rw [cut_coeff,coeff_mul,coeff_mul]
  have hi (f : (Fin 5 →₀ ℕ) × (Fin 5 →₀ ℕ) → K) :
      (if weight d = s then ∑ x ∈ Finset.antidiagonal d, f x else 0) =
      ∑ x ∈ Finset.antidiagonal d, if weight d = s then f x else 0 := by
    rw [Finset.sum_ite_irrel,Finset.sum_const_zero]
  rw [hi]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [cut_coeff]
  by_cases h : coeff x.1 f = 0
  · simp [h]
  · have h' : (weight d = s) ↔ weight x.2 = s-r := by
      rw [← Finset.mem_antidiagonal.mp hx,weight_add,hf _ h]
      omega
    simp [h',mul_ite]

lemma weight_quot {f g : Series K} {r s : ℤ} (hf : ofWeight r f) (hn : f ≠ 0)
    (h : ofWeight s (f*g)) : ofWeight (s-r) g := by
  have e := h.eq_cut
  rw [cut_mul hf] at e
  rw [mul_left_cancel₀ hn e]
  exact cut_pure _ _

lemma pure_node (x : node K) : ofWeight 0 (x : Series K) := x.property

lemma pure_div (x y : node K) (h : (x : Series K) ∣ (y : Series K)) : x ∣ y := by
  obtain ⟨z,hz⟩ := h
  by_cases hx : (x : Series K) = 0
  · have he : y = 0 := Subtype.ext (by simp [hz,hx])
    rw [he]
    exact dvd_zero x
  have hw := weight_quot (pure_node x) hx (show ofWeight 0 (x.val*z) from hz ▸ pure_node y)
  rw [sub_zero] at hw
  exact ⟨⟨z,hw⟩,Subtype.ext hz⟩

lemma homogeneous_associate {f : Series K} (hf : f ≠ 0) (hd : ∀ r, f ∣ cut r f) :
    ∃ r, Associated f (cut r f) := by
  have h₀ := mt order_eq_top_iff.mp hf
  obtain ⟨d,hd',hn⟩ := exists_coeff_ne_zero_and_order (ENat.natCast_toNat h₀)
  let r := weight d
  have h : (cut r f).order ≤ f.order := by
    have he : coeff d (cut r f) ≠ 0 := by simp [cut_coeff,r,hd']
    exact (order_le he).trans_eq hn
  obtain ⟨u,hu⟩ := hd r
  rw [hu,order_mul] at h
  have hz : u.order ≤ 0 := (ENat.add_le_add_iff_left h₀).mp (by simpa using h)
  have hun : IsUnit u := by
    rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
    have e : u.order = (↑(0:ℕ) : ℕ∞) := by simpa using le_antisymm hz bot_le
    obtain ⟨a,ha,ha'⟩ := (order_eq_nat.mp e).1
    rw [(Finsupp.degree_eq_zero_iff _).mp ha',coeff_zero_eq_constantCoeff_apply] at ha
    exact ha
  exact ⟨r,hun.unit,hu.symm⟩

lemma component_dvd {f y u : Series K} (hf : ofWeight 0 f) (hy : ofWeight 0 y)
    (h : f ∣ u*y) (r : ℤ) : f ∣ cut r u * y := by
  obtain ⟨z,hz⟩ := h
  have e := congrArg (cut r) hz
  rw [mul_comm u y,cut_mul hy,cut_mul hf,sub_zero,mul_comm y] at e
  exact ⟨_,e⟩

lemma factor_weight [Infinite K] (I : Ideal (node K)) [Module.IsReflexive (node K) I]
    (hfg : I.FG) (hi : I ≠ ⊥) :
    ∃ (r : ℤ) (q : Series K), q ≠ 0 ∧ ofWeight (-r) q ∧
      ∀ x : node K, x ∈ I ↔ q ∣ (x : Series K) := by
  have := NoZeroDivisors.to_isDomain (Series K)
  have := factorial_series K 5
  obtain ⟨a,ha,han⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  have ha' : (a : Series K) ≠ 0 := fun h => han (Subtype.ext h)
  obtain ⟨g,hg,hm⟩ := common_factor (node K).subtype I hfg
  have hd := contraction (node K).subtype pure_div I ha han g hg hm
  obtain ⟨u,hu⟩ := hg a ha
  change (a : Series K) = g*u at hu
  have hgu : g*u ≠ 0 := hu ▸ ha'
  have hg' := left_ne_zero_of_mul hgu
  have hu' := right_ne_zero_of_mul hgu
  have h (r : ℤ) : u ∣ cut r u := by
    have hc : (a : Series K) ∣ cut r u * g := by
      apply hm
      intro y hy
      apply component_dvd (pure_node a) (pure_node y)
      rw [hu,mul_comm g]
      exact mul_dvd_mul_left u (hg y hy)
    rw [hu,mul_comm (cut r u)] at hc
    exact (show IsLeftRegular g from fun _ _ h => mul_left_cancel₀ hg' h).dvd_cancel_left.mp hc
  obtain ⟨r,z,hz⟩ := homogeneous_associate hu' h
  let q := g * (↑(z⁻¹) : Series K)
  have hq : Associated g q := ⟨z⁻¹,rfl⟩
  have e : cut r u * q = (a : Series K) := by
    rw [← hz,hu,show q = _ from rfl,mul_mul_mul_comm,Units.mul_inv, mul_one,mul_comm]
  have hw : ofWeight 0 (cut r u * q) := e.symm ▸ pure_node a
  have hn := weight_quot (cut_pure r u) (left_ne_zero_of_mul (e.symm ▸ ha')) hw
  rw [zero_sub] at hn
  exact ⟨r,q,right_ne_zero_of_mul (e.symm ▸ ha'),hn,fun x =>
    (hd x).trans hq.dvd_iff_dvd_left⟩

lemma index_ne (s i : Bool) : index s i ≠ index s (!i) := by
  cases s <;> cases i <;> decide

lemma weight_index (s i : Bool) :
    weight (Finsupp.single (index s i) 1) = sign s := by
  cases s <;> cases i <;> simp [index,weight,sign]

lemma axis_pure (s i : Bool) : ofWeight (sign s) (axis K s i) := by
  intro d hd
  by_cases h : d = Finsupp.single (index s i) 1
  · rw [h,weight_index]
  · simp [axis,coeff_X,h] at hd

lemma axis_ne (s i : Bool) : axis K s i ≠ 0 := by
  intro h
  have he := congrArg (coeff (Finsupp.single (index s i) 1)) h
  simp [axis] at he

lemma ofWeight.pow {f : Series K} {r : ℤ} (hf : ofWeight r f) (n : ℕ) :
    ofWeight (n*r) (f^n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,pow_zero]
    exact pure_node (1 : node K)
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul hf

lemma lower_weight (s i : Bool) (n : ℕ) {f : Series K}
    (hf : ofWeight ((n+1:ℕ)*sign s) f) (D : Finset (Fin 5)) :
    ofWeight (n*sign s) (removeVar D (index s i) f) := by
  intro d hd
  have he : coeff (d + Finsupp.single (index s i) 1) f ≠ 0 := by
    intro h
    apply hd
    simp [coeff_apply,removeVar,h]
  have hw := hf _ he
  rw [weight_add,weight_index,Nat.cast_succ,add_mul,one_mul] at hw
  exact add_right_cancel hw

lemma split_weight (s i : Bool) (n : ℕ) {f : Series K}
    (hf : ofWeight ((n+1:ℕ)*sign s) f) :
    ∃ a b, ofWeight (n*sign s) a ∧ ofWeight (n*sign s) b ∧
      f = axis K s i * a + axis K s (!i) * b := by
  let D : Finset (Fin 5) := {index s i,index s (!i)}
  have h (d : Fin 5 →₀ ℕ) (hd : coeff d f ≠ 0) : ∃ j ∈ D, 1 ≤ d j := by
    have hw := hf _ hd
    by_contra! h
    have h₁ := h (index s i) (by simp [D])
    have h₂ := h (index s (!i)) (by simp [D])
    cases s <;> cases i <;> simp [index,weight,sign] at hw h₁ h₂ <;> omega
  refine ⟨_,_,lower_weight s i n hf D,lower_weight s (!i) n hf D,?_⟩
  simpa [D,axis,index_ne] using by_variables D f h

section
variable {L : Type} [Field L] (e : Series K →+* L)

lemma old_mem (D : Set (Series K)) (y : Series K) {x : Series K} (hx : ofWeight 0 x) :
    e x ∈ patch e D y := Subring.subset_closure (Or.inl ⟨x,hx,rfl⟩)

lemma fraction_mem {D : Set (Series K)} (y : Series K) {x : Series K} (hx : x ∈ D) :
    e x / e y ∈ patch e D y := Subring.subset_closure (Or.inr ⟨x,hx,rfl⟩)

lemma patch_le {D : Set (Series K)} {y : Series K} (T : Subring L)
    (ho : ∀ x, ofWeight 0 x → e x ∈ T)
    (hf : ∀ x ∈ D, e x / e y ∈ T) : patch e D y ≤ T := by
  apply Subring.closure_le.mpr
  rintro _ (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
  · exact ho _ hx
  · exact hf _ hx

lemma ruling_mem (s i j : Bool) :
    e (axis K s j) / e (axis K s i) ∈ ruling e s i :=
  fraction_mem e _ (Set.mem_range_self j)

lemma big_ratio (i j k l : Bool) :
    e (entry K k l) / e (entry K i j) ∈ bigPatch e i j :=
  fraction_mem e _ (Set.mem_range_self (k,l))

lemma ruling_le (he : Function.Injective e) (s i j : Bool) :
    ruling e s (if s then i else j) ≤ bigPatch e i j := by
  apply patch_le
  · exact fun _ hx => old_mem e _ _ hx
  rintro _ ⟨k,rfl⟩
  have hn (a b : Bool) : e (axis K a b) ≠ 0 :=
    (map_ne_zero_iff e he).mpr (axis_ne _ _)
  cases s
  · change e (axis K false k) / e (axis K false j) ∈ _
    convert big_ratio e i j i k using 1
    simp only [entry,map_mul]
    field_simp [hn]
  · change e (axis K true k) / e (axis K true i) ∈ _
    convert big_ratio e i j k j using 1
    simp only [entry,map_mul]
    field_simp [hn]
end

section
variable {L : Type} [Field L] (e : Series K →+* L)

lemma normalized_mem (he : Function.Injective e) (s i : Bool) (n : ℕ)
    (f : Series K) (hf : ofWeight (n*sign s) f) :
    e f / e (axis K s i)^n ∈ ruling e s i := by
  induction n generalizing f with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at hf
    rw [pow_zero,div_one]
    exact old_mem e _ _ hf
  | succ n ih =>
    obtain ⟨a,b,ha,hb,h⟩ := split_weight s i n hf
    have hn := (map_ne_zero_iff e he).mpr (axis_ne s i)
    have hx := (ruling e s i).add_mem (ih a ha)
      ((ruling e s i).mul_mem (ruling_mem e s i (!i)) (ih b hb))
    convert hx using 1
    rw [h,map_add,map_mul,map_mul,pow_succ]
    field_simp

lemma generator_pure (s i : Bool) (n : ℕ) {q : Series K}
    (hq : ofWeight (-((n : ℤ)*sign s)) q) :
    ofWeight 0 (q * axis K s i ^ n) := by
  simpa only [neg_add_cancel] using hq.mul ((axis_pure s i).pow n)

lemma patch_in_ruling (he : Function.Injective e) (s i : Bool) (n : ℕ)
    {q : Series K} (hn : q ≠ 0) (hw : ofWeight (-((n : ℤ)*sign s)) q)
    (I : Ideal (node K)) (hI : ∀ x : node K, x ∈ I ↔ q ∣ (x : Series K))
    {x : node K} (hx : (x : Series K) = q * axis K s i ^ n) :
    smallPatch e I x ≤ ruling e s i := by
  apply patch_le
  · exact fun _ ht => old_mem e _ _ ht
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨f,hf⟩ := (hI y).mp hy
  have hg := weight_quot hw hn (show ofWeight 0 (q*f) from hf ▸ pure_node y)
  rw [zero_sub,neg_neg] at hg
  change e (y : Series K) / e (x : Series K) ∈ _
  rw [hf,hx,map_mul,map_mul,map_pow,mul_div_mul_left _ _ ((map_ne_zero_iff e he).mpr hn)]
  exact normalized_mem e he s i n f hg

lemma chart_ratio (I : Ideal (node K)) (x y : node K) (hy : y ∈ I) :
    e (y : Series K) / e (x : Series K) ∈ smallPatch e I x :=
  fraction_mem e _ ⟨y,hy,rfl⟩

lemma ruling_in_patch (he : Function.Injective e) (s i : Bool) (n : ℕ)
    {q : Series K} (hn : q ≠ 0) (hw : ofWeight (-(((n+1 : ℕ) : ℤ)*sign s)) q)
    (I : Ideal (node K)) (hI : ∀ x : node K, x ∈ I ↔ q ∣ (x : Series K))
    {x : node K} (hx : (x : Series K) = q * axis K s i ^ (n+1)) :
    ruling e s i ≤ smallPatch e I x := by
  apply patch_le
  · exact fun _ ht => old_mem e _ _ ht
  rintro _ ⟨j,rfl⟩
  let z := axis K s i^n * axis K s j
  have hz : ofWeight (((n+1:ℕ) : ℤ) * sign s) z := by
    rw [Nat.cast_succ,add_mul,one_mul]
    exact ((axis_pure s i).pow n).mul (axis_pure s j)
  have hy : ofWeight 0 (q*z) := by simpa only [neg_add_cancel] using hw.mul hz
  let y : node K := ⟨q*z,hy⟩
  have hm : y ∈ I := (hI _).mpr ⟨z,rfl⟩
  have hr := chart_ratio e I x y hm
  change e (q*z) / e (x : Series K) ∈ _ at hr
  unfold z at hr
  rw [hx,pow_succ,← mul_assoc,← mul_assoc q (axis K s i ^ n) (axis K s i),
    map_mul e _ (axis K s j),map_mul e _ (axis K s i)] at hr
  have h := (map_ne_zero_iff e he).mpr (mul_ne_zero hn (pow_ne_zero n (axis_ne s i)))
  rw [mul_div_mul_left _ _ h] at hr
  exact hr
end

section
variable {L : Type} [Field L] (e : Series K →+* L)

lemma patch_overlap (he : Function.Injective e) (D : Set (Series K))
    {x y : Series K} (hx : x ∈ D) (hn : x ≠ 0) :
    overlap e D x y = patch e D x ⊔ patch e D y := by
  unfold overlap
  apply le_antisymm
  · apply sup_le_sup_left
    exact Subring.closure_le.mpr (Set.singleton_subset_iff.mpr (fraction_mem e y hx))
  apply sup_le le_sup_left
  apply patch_le
  · exact fun _ ho => (show patch e D x ≤ _ from le_sup_left) (old_mem e D x ho)
  intro z hz
  have hx' := (map_ne_zero_iff e he).mpr hn
  have h : e z / e y = (e z / e x) * (e x / e y) := by
    rw [← mul_div_assoc,div_mul_cancel₀ _ hx']
  rw [h]
  apply Subring.mul_mem
  · exact (show patch e D x ≤ _ from le_sup_left) (fraction_mem e x hz)
  · exact (show Subring.closure {e x / e y} ≤ _ from le_sup_right)
      (Subring.subset_closure (Set.mem_singleton _))

lemma overlap_maps (he : Function.Injective e) (D E : Set (Series K))
    {x y a b : Series K} (hx : x ∈ D) (ha : a ∈ E) (hx' : x ≠ 0) (ha' : a ≠ 0)
    (h : patch e D x ≤ patch e E a) (h' : patch e D y ≤ patch e E b) :
    overlap e D x y ≤ overlap e E a b := by
  rw [patch_overlap e he D hx hx',patch_overlap e he E ha ha']
  exact sup_le_sup h h'

lemma all_patches [Infinite K] (I : Ideal (node K)) [Module.IsReflexive (node K) I]
    (hfg : I.FG) (hi : I ≠ ⊥) :
    ∃ (s : Bool) (n : ℕ) (q : Series K) (x : Bool → node K),
      q ≠ 0 ∧ ofWeight (-((n:ℤ)*sign s)) q ∧
      (∀ y : node K, y ∈ I ↔ q ∣ (y : Series K)) ∧
      (∀ i, x i ∈ I ∧ x i ≠ 0 ∧ (x i : Series K) = q * axis K s i ^ n) ∧
      ∀ (L : Type) [Field L] (e : Series K →+* L), Function.Injective e →
        ∀ i, smallPatch e I (x i) ≤ ruling e s i ∧
            (n ≠ 0 → smallPatch e I (x i) = ruling e s i) := by
  obtain ⟨r,q,hn,hw,hI⟩ := factor_weight I hfg hi
  have h : ∃ s n, r = (n : ℕ) * sign s := by
    by_cases hr : 0 ≤ r
    · exact ⟨true,r.toNat,by simp [sign,hr]⟩
    · exact ⟨false,(-r).toNat,by simp [sign,le_of_not_ge hr]⟩
  obtain ⟨s,n,rfl⟩ := h
  let x : Bool → node K := fun i => ⟨_,generator_pure s i n hw⟩
  refine ⟨s,n,q,x,hn,hw,hI,?_,?_⟩
  · intro i
    refine ⟨(hI _).mpr ⟨_,rfl⟩,fun h => ?_,rfl⟩
    exact mul_ne_zero hn (pow_ne_zero n (axis_ne s i)) (congrArg Subtype.val h)
  · intro L _ φ hφ i
    have ht := patch_in_ruling φ hφ s i n hn hw I hI (x := x i) rfl
    refine ⟨ht,fun h => le_antisymm ht ?_⟩
    cases n with
    | zero => exact (h rfl).elim
    | succ m => exact ruling_in_patch φ hφ s i m hn hw I hI rfl
end

abbrev Expo := Fin 5 →₀ ℕ

def imageExp (d : Expo) : Expo :=
  Finsupp.equivFunOnFinite.symm ![d 0 + d 1, d 2 + d 3, d 0 + d 2, d 1 + d 3, d 4]

def normalExp (m : Expo) : Expo :=
  let a := m 0 - m 3
  let b := m 0 - a
  Finsupp.equivFunOnFinite.symm ![a, b, m 2 - a, m 3 - b, m 4]

lemma image_balanced (d : Expo) : weight (imageExp d) = 0 := by
  simp [weight,imageExp]
  omega

lemma image_normal {m : Expo} (h : weight m = 0) : imageExp (normalExp m) = m := by
  unfold weight at h
  ext i
  fin_cases i <;> simp [imageExp,normalExp] <;> omega

def diag : Expo := Finsupp.single 0 1 + Finsupp.single 3 1
def anti : Expo := Finsupp.single 1 1 + Finsupp.single 2 1

lemma normal_image {d : Expo} (h : ¬diag ≤ d) : normalExp (imageExp d) = d := by
  have he : d 0 = 0 ∨ d 3 = 0 := by
    by_contra! hn
    apply h
    intro i
    fin_cases i <;> simp [diag] <;> omega
  ext i
  fin_cases i <;> simp [normalExp,imageExp] <;> omega

lemma image_product (d : Expo) :
    (d.prod fun i n => entries K i ^ n) = monomial (imageExp d) 1 := by
  rw [Finsupp.prod_pow]
  simp [Fin.prod_univ_succ,entries,entry,axis,index,mul_pow,X_pow_eq,monomial_mul_monomial]
  congr 2
  ext i
  fin_cases i <;> simp [imageExp]

lemma coefficients (f : Series K) (m : Expo) :
    coeff m (parametrize K f) =
      ∑ᶠ d : Expo, if m = imageExp d then coeff d f else 0 := by
  have hs : HasSubst (entries K) := by
    refine ⟨fun i => ?_,fun _ => Set.toFinite _⟩
    fin_cases i <;> simp [entries,entry,axis]
  change coeff m (substAlgHom (R := K) hs f) = _
  rw [substAlgHom_apply,coeff_subst hs]
  simp_rw [image_product,coeff_monomial,smul_eq_mul,mul_ite,mul_one,mul_zero]

lemma image_node (K : Type) [Field K] :
    (parametrize K).range = node K := by
  ext f
  constructor
  · rintro ⟨g,rfl⟩
    intro m hm
    by_contra h
    apply hm
    rw [coefficients]
    apply finsum_eq_zero_of_forall_eq_zero
    intro d
    have ht : m ≠ imageExp d := fun e => h (e.symm ▸ image_balanced d)
    simp [ht]
  · intro h
    let g : Series K := fun d =>
      if normalExp (imageExp d) = d then coeff (imageExp d) f else 0
    have hc (d : Expo) : coeff d g = if normalExp (imageExp d) = d then
        coeff (imageExp d) f else 0 := rfl
    refine ⟨g,?_⟩
    ext m
    rw [coefficients,finsum_eq_single _ (normalExp m)]
    · by_cases hm : weight m = 0
      · simp [image_normal hm,hc]
      · have he : m ≠ imageExp (normalExp m) :=
          fun e => hm (e.symm ▸ image_balanced _)
        rw [if_neg he]
        exact (not_ne_iff.mp (mt (h m) hm)).symm
    · intro d hd
      split
      · rename_i h
        rw [h] at hd
        simp [hc,Ne.symm hd]
      · rfl

lemma param_X (K : Type) [Field K] (i : Fin 5) : parametrize K (X i) = entries K i := by
  unfold parametrize
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,substAlgHom_X]

lemma det_image (K : Type) [Field K] : parametrize K (determinant K) = 0 := by
  simp only [determinant,map_sub,map_mul,param_X]
  simp [entries,entry]
  ring

lemma normal_injective {g : Series K} (hn : ∀ d, diag ≤ d → coeff d g = 0)
    (hg : parametrize K g = 0) : g = 0 := by
  ext d
  rw [map_zero]
  by_cases h : diag ≤ d
  · exact hn d h
  have hh := coefficients g (imageExp d)
  rw [hg,map_zero,finsum_eq_single _ d,if_pos rfl] at hh
  · exact hh.symm
  · intro e he
    split
    · rename_i hm
      by_cases hd : diag ≤ e
      · exact hn e hd
      apply False.elim
      exact he ((normal_image hd).symm.trans
        ((congrArg normalExp hm.symm).trans (normal_image h)))
    · rfl

/-- Formal division by x w - y z. Each recursive call consumes
one y, so every coefficient is computed by a finite sum. -/
def strip (f : Series K) (d : Expo) : K :=
  coeff (diag + d) f +
    if anti ≤ diag + d then strip f (diag + d - anti) else 0
termination_by d 1
decreasing_by
  rename_i h
  have h' := h 1
  simp [anti,diag] at h' ⊢
  omega

def cofactor (f : Series K) : Series K := strip f

lemma remove_diagonal (f : Series K) (d : Expo) (h : diag ≤ d) :
    coeff d (f - determinant K * cofactor f) = 0 := by
  obtain ⟨u,rfl⟩ := exists_add_of_le h
  have hdet : determinant K = monomial diag 1 - monomial anti 1 := by
    simp only [determinant,X_def,monomial_mul_monomial,one_mul,diag,anti]
  rw [hdet,sub_mul,map_sub,map_sub,coeff_add_monomial_mul,coeff_monomial_mul,one_mul,one_mul]
  change coeff (diag + u) f - (strip f u -
    if anti ≤ diag + u then strip f (diag + u - anti) else 0) = 0
  rw [strip,add_sub_cancel_right,sub_self]

lemma kernel_node (K : Type) [Field K] :
    RingHom.ker (parametrize K) = Ideal.span {determinant K} := by
  refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr (det_image K))
  intro f hf
  have hz : parametrize K (f - determinant K * cofactor f) = 0 := by
    rw [map_sub,map_mul,det_image,zero_mul,sub_zero]
    exact hf
  exact Ideal.mem_span_singleton.mpr ⟨cofactor f,
    sub_eq_zero.mp (normal_injective (remove_diagonal f) hz)⟩

lemma ring_node (K : Type) [Field K] :
    ∃ E : (Series K ⧸ Ideal.span {determinant K}) ≃+* node K,
      ∀ i, (E (Ideal.Quotient.mk _ (X i)) : Series K) = entries K i := by
  let π := (parametrize K).codRestrict (node K)
    (fun f => by rw [← image_node]; exact ⟨f,rfl⟩)
  have hs : Function.Surjective π := by
    intro x
    have hx : (x : Series K) ∈ (parametrize K).range := by
      rw [image_node]
      exact x.property
    obtain ⟨f,hf⟩ := hx
    exact ⟨f,Subtype.ext hf⟩
  have he : Ideal.span {determinant K} = RingHom.ker π := by
    rw [← kernel_node]
    ext f
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val (show π f = 0 from h)⟩
  let E := (Ideal.quotEquivOfEq he).trans (RingHom.quotientKerEquivOfSurjective hs)
  exact ⟨E,fun i => param_X K i⟩

section
variable {A : Type} [CommRing A]

def denominators (a b : A) : Ideal A where
  carrier := {x | a ∣ b*x}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change a ∣ b*(x+y)
    rw [mul_add]
    exact dvd_add hx hy
  smul_mem' := by
    intro r x hx
    change a ∣ b*(r*x)
    rw [mul_left_comm]
    exact dvd_mul_of_dvd_right hx _

lemma prime_denominator [IsNoetherianRing A] {a b : A} (h : ¬a ∣ b) :
    ∃ c, ¬a ∣ b*c ∧ (denominators a (b*c)).IsPrime := by
  let S := {P : Ideal A | ∃ c, ¬a ∣ b*c ∧ P = denominators a (b*c)}
  have hn : S.Nonempty := ⟨_,1,by simpa using h,rfl⟩
  obtain ⟨P,⟨c,hc,rfl⟩,hp⟩ := (IsNoetherian.wf (inferInstance : IsNoetherian A A)).has_min S hn
  refine ⟨c,hc,Ideal.isPrime_iff.mpr ⟨?_,?_⟩⟩
  · intro he
    have : 1 ∈ denominators a (b*c) := he.symm ▸ Submodule.mem_top
    exact hc (by simpa only [mul_one] using (show a ∣ b*c*1 from this))
  intro x y hxy
  by_cases hx : a ∣ b*c*x
  · exact Or.inl hx
  right
  have hx' : ¬a ∣ b*(c*x) := by rwa [← mul_assoc]
  have hl : denominators a (b*c) ≤ denominators a (b*(c*x)) := by
    intro r hr
    change a ∣ b*(c*x)*r
    rw [← mul_assoc,mul_right_comm]
    exact dvd_mul_of_dvd_left hr _
  have he := hl.eq_of_not_lt (hp _ ⟨c*x,hx',rfl⟩)
  rw [he]
  change a ∣ b*(c*x)*y
  rw [← mul_assoc,mul_assoc (b*c)]
  exact hxy

variable [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]

lemma denominator_escape {a b : A} (ha : a ≠ 0) (h : ¬a ∣ b) :
    ∃ t ∈ denominators a b, ∃ u, b*t = a*u ∧ u ∉ denominators a b := by
  let P := denominators a b
  let F := FractionRing A
  let e := algebraMap A F
  have hi := IsFractionRing.injective A F
  have hn : e a ≠ 0 := (map_ne_zero_iff e hi).mpr ha
  let M := Submodule.map (Algebra.linearMap A F) P
  have hM : M ≠ ⊥ := by
    intro hz
    apply hn
    have hm : e a ∈ M := ⟨a,show a ∣ b*a from dvd_mul_left _ _,rfl⟩
    rwa [hz,Submodule.mem_bot] at hm
  by_contra! hh
  have hel : IsIntegral A (e b / e a) := by
    apply isIntegral_of_smul_mem_submodule M hM 
      (Submodule.FG.map (Algebra.linearMap A F) P.fg_of_isNoetherianRing)
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨u,hu⟩ := (show a ∣ b*t from ht)
    refine ⟨u,hh t ht u hu,?_⟩
    change e u = e b / e a * e t
    rw [div_mul_eq_mul_div,← map_mul,hu,map_mul,mul_div_cancel_left₀ _ hn]
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hel
  exact h ⟨y,hi (by rw [map_mul,mul_comm];exact ((eq_div_iff hn).mp hy).symm)⟩
end

section
variable {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]

lemma denominator_height {a b : A} (ha : a ≠ 0) (h : ¬a ∣ b)
    (hp : (denominators a b).IsPrime) : (denominators a b).height ≤ 1 := by
  obtain ⟨t,ht,u,he,hu⟩ := denominator_escape ha h
  apply Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {t})
  refine ⟨⟨hp,(Ideal.span_singleton_le_iff_mem _).mpr ht⟩,?_⟩
  rintro Q ⟨hp',ht'⟩ hq x hx
  obtain ⟨v,hv⟩ := (show a ∣ b*x from hx)
  have hw : u*x = t*v := by
    apply mul_left_cancel₀ ha
    rw [← mul_assoc,← he,mul_right_comm, hv,mul_right_comm,mul_assoc]
  have hm : u*x ∈ Q := hw.symm ▸ Q.mul_mem_right v ((Ideal.span_singleton_le_iff_mem _).mp ht')
  exact (hp'.mul_mem_iff_mem_or_mem.mp hm).resolve_left fun ha' => hu (hq ha')

/-- A fraction on a normal chart extends if it is regular at every
prime of height at most one. -/
lemma no_poles {a b : A} (ha : a ≠ 0)
    (h : ∀ P : Ideal A, P.IsPrime → P.height ≤ 1 → ∃ t ∉ P, a ∣ b*t) : a ∣ b := by
  by_contra hh
  obtain ⟨c,hc,hp⟩ := prime_denominator hh
  obtain ⟨t,ht,he⟩ := h _ hp (denominator_height ha hc hp)
  apply ht
  change a ∣ b*c*t
  rw [mul_right_comm]
  exact dvd_mul_of_dvd_left he _
end

section
variable {A : Type} [CommRing A] [IsDomain A]

lemma reflexive_sections (I : Ideal A) (hi : I ≠ ⊥)
    (h : ∀ F : Module.Dual A (Module.Dual A I), F I.subtype ∈ I) :
    Module.IsReflexive A I := by
  constructor
  constructor
  · intro x y he
    exact Subtype.ext (DFunLike.congr_fun he I.subtype)
  intro F
  let x : I := ⟨F I.subtype,h F⟩
  obtain ⟨a,ha,ha'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  let u : I := ⟨a,ha⟩
  refine ⟨x,?_⟩
  apply LinearMap.ext
  intro f
  have h₁ : a • f = f u • I.subtype := by
    apply LinearMap.ext
    intro y
    have he : a • y = (y : A) • u := Subtype.ext (mul_comm _ _)
    change a • f y = f u * (y:A)
    rw [← map_smul,he,map_smul,smul_eq_mul,mul_comm]
  have he : a * F f = f u * (x:A) := by
    simpa only [map_smul,smul_eq_mul] using congrArg F h₁
  apply mul_left_cancel₀ ha'
  change a * f x = a * F f
  rw [he]
  exact DFunLike.congr_fun h₁ x
end

section
variable {L : Type} [Field L] {e : Series K →+* L} {I : Ideal (node K)}

lemma regular_ratio (he : Function.Injective e) (h : smallModel e I)
    (F : Module.Dual (node K) (Module.Dual (node K) I)) (a : node K)
    (ha : a ∈ I) (ha' : a ≠ 0) :
    e (F I.subtype : Series K) / e (a : Series K) ∈ smallPatch e I a := by
  obtain ⟨hN,hC,hP⟩ := h.2.2.2 a ha ha'
  let C := smallPatch e I a
  let g := baseMap e I a
  have hn : e (a : Series K) ≠ 0 :=
    (map_ne_zero_iff e he).mpr (fun ht => ha' (Subtype.ext ht))
  have hg : g a ≠ 0 := fun ht => hn (congrArg Subtype.val ht)
  suffices hs : g a ∣ g (F I.subtype) by
    obtain ⟨d,hd⟩ := hs
    have hx : e (F I.subtype : Series K) = e (a : Series K) * (d : L) :=
      congrArg Subtype.val hd
    rw [hx,mul_div_cancel_left₀ _ hn]
    exact d.property
  apply no_poles hg
  intro Q hQ ht
  obtain ⟨b,w,f,hb,hf⟩ := h.2.2.1 _ (Ideal.comap_isPrime g Q) (hP Q hQ ht)
  have hlin : b • I.subtype = (w : node K) • f := by
    apply LinearMap.ext
    exact hf
  have hF : b * F I.subtype = (w : node K) * F f := by
    simpa only [map_smul,smul_eq_mul] using congrArg F hlin
  let r : C := ⟨_,chart_ratio e I a w w.property⟩
  have hr : g w = g a * r := by
    apply Subtype.ext
    exact (mul_div_cancel₀ _ hn).symm
  refine ⟨g b,hb,r * g (F f),?_⟩
  rw [mul_comm (g (F I.subtype)),← map_mul,hF,map_mul,hr,mul_assoc]

lemma reflexive_model (he : Function.Injective e) (h : smallModel e I) :
    Module.IsReflexive (node K) I := by
  have := NoZeroDivisors.to_isDomain (Series K)
  exact reflexive_sections I h.1 (fun F => h.2.1 _ (regular_ratio he h F))
end

def dropPower (n : ℕ) (s i : Bool) (f : Series K) : Series K :=
  fun d =>
    if i && decide (n ≤ d (index s false)) then 0
    else coeff (d + Finsupp.single (index s i) n) f

lemma drop_pure (n : ℕ) (s i : Bool) {f : Series K}
    (hf : ofWeight ((n:ℤ)*sign s + n*sign s) f) :
    ofWeight (n*sign s) (dropPower n s i f) := by
  intro d hd
  have hm : coeff (d + Finsupp.single (index s i) n) f ≠ 0 := by
    intro h
    apply hd
    change dropPower n s i f d = 0
    simp [dropPower,h]
  have e := hf _ hm
  rw [weight_add] at e
  have hw : weight (Finsupp.single (index s i) n) = n*sign s := by
    cases i <;> cases s <;> simp [weight,index,sign]
  rw [hw] at e
  exact add_right_cancel e

lemma weight_square (n : ℕ) (s : Bool) {f : Series K}
    (hf : ofWeight ((n:ℤ)*sign s + n*sign s) f) :
    f = axis K s false ^ n * dropPower n s false f + axis K s true ^ n * dropPower n s true f := by
  ext d
  simp only [map_add,axis,X_pow_eq,coeff_monomial_mul,Finsupp.single_le_iff,one_mul]
  have he (i : Bool) (hi : n ≤ d (index s i)) :
      coeff (d - Finsupp.single (index s i) n) (dropPower n s i f) =
        if i && decide (n ≤ d (index s false)) then 0 else coeff d f := by
    rw [coeff_apply,dropPower,tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)]
    cases i
    · simp [coeff_apply]
    · have hi' : index s false ≠ index s true := index_ne s false
      simp [Finsupp.tsub_apply,hi',coeff_apply]
  by_cases h : n ≤ d (index s false)
  · rw [if_pos h,he false h]
    simp only [Bool.false_and,Bool.false_eq_true,ite_false]
    split
    · rename_i hx
      simp [he true hx,h]
    · simp
  · rw [if_neg h]
    split
    · rename_i hx
      simp [he true hx,h]
    · rename_i hx
      rw [zero_add]
      by_contra hm
      have ha := hf d hm
      cases s <;> simp [weight,index,sign] at ha h hx <;> omega

lemma two_charts_cover (s : Bool) (n : ℕ)
    {q : Series K} (hn : q ≠ 0) (hw : ofWeight (-((n:ℤ)*sign s)) q)
    (I : Ideal (node K)) (hI : ∀ x : node K, x ∈ I ↔ q ∣ (x : Series K))
    {x : Bool → node K} (hx : ∀ i, (x i : Series K) = q * axis K s i ^ n)
    (y z : node K) (hy : y ∈ I) (hz : z ∈ I) :
    ∃ u ∈ I, ∃ v ∈ I, y*z = x false * u + x true * v := by
  obtain ⟨f,hf⟩ := (hI _).mp hy
  obtain ⟨g,hg⟩ := (hI _).mp hz
  have hf' := weight_quot hw hn (show ofWeight 0 (q*f) from hf ▸ pure_node y)
  have hg' := weight_quot hw hn (show ofWeight 0 (q*g) from hg ▸ pure_node z)
  rw [zero_sub,neg_neg] at hf' hg'
  have hw' := hf'.mul hg'
  let d := fun i => dropPower n s i (f*g)
  have hd (i : Bool) : ofWeight 0 (q * d i) := by
    simpa only [neg_add_cancel] using hw.mul (drop_pure n s i hw')
  let a : Bool → node K := fun i => ⟨_,hd i⟩
  have ha (i : Bool) : a i ∈ I := (hI _).mpr ⟨d i,rfl⟩
  refine ⟨_,ha false,_,ha true,?_⟩
  apply Subtype.ext
  change (y:Series K) * (z:Series K) =
    (x false:Series K) * (q * d false) + (x true:Series K) * (q * d true)
  rw [hf,hg,hx,hx,mul_mul_mul_comm q f q g,weight_square n s hw']
  unfold d
  ring

lemma fg_node (K : Type) [Field K] (I : Ideal (node K)) : I.FG := by
  obtain ⟨E,_⟩ := ring_node K
  have := isNoetherianRing_of_ringEquiv _ E
  exact I.fg_of_isNoetherianRing

lemma classify [Infinite K] {L : Type} [Field L] (e : Series K →+* L)
    (he : Function.Injective e) (I : Ideal (node K)) [Module.IsReflexive (node K) I]
    (hi : I ≠ ⊥) :
    ∃ (s : Bool) (x : Bool → node K),
      covers I x ∧
      factors e I (fun a b => x (if s then a else b)) ∧
      (I.IsPrincipal ∨ ∀ i, smallPatch e I (x i) = ruling e s i) := by
  obtain ⟨s,n,q,x,hn,hw,hI,hx,hr⟩ := all_patches I (fg_node K I) hi
  have h (a b : Bool) :
      smallPatch e I (x (if s then a else b)) ≤ bigPatch e a b :=
    (hr L e he _).1.trans (ruling_le e he s a b)
  have hc := two_charts_cover s n hn hw I hI (x := x) (fun i => (hx i).2.2)
  refine ⟨s,x,⟨fun i => ⟨(hx i).1,(hx i).2.1⟩,fun y hy z hz => hc y z hy hz⟩,
    ⟨fun a b => ⟨(hx _).1,(hx _).2.1,h a b⟩,?_⟩,?_⟩
  · intro a b c d
    exact overlap_maps e he _ _ ⟨_,(hx _).1,rfl⟩ (Set.mem_range_self (a,b))
      (fun ht => (hx _).2.1 (Subtype.ext ht))
      (mul_ne_zero (axis_ne _ _) (axis_ne _ _)) (h a b) (h c d)
  · by_cases h₀ : n = 0
    · left
      refine ⟨x false,?_⟩
      have heq : (x false : Series K) = q := by simp [(hx false).2.2,h₀]
      ext y
      rw [Ideal.mem_span_singleton,hI,← heq]
      exact ⟨pure_div _ _,fun ha => map_dvd (node K).subtype ha⟩
    · exact Or.inr fun i => (hr L e he i).2 h₀

theorem projective_factorization :
    ∀ (K : Type) [Field K] [Infinite K],
      (∃ E : (Series K ⧸ Ideal.span {determinant K}) ≃+* node K,
        ∀ i, (E (Ideal.Quotient.mk _ (X i)) : Series K) = entries K i) ∧
      (∀ (L : Type) [Field L] (e : Series K →+* L), Function.Injective e →
        ∀ I : Ideal (node K), smallModel e I →
          Module.IsReflexive (node K) I ∧
          ∃ (s : Bool) (x : Bool → node K),
            covers I x ∧
            factors e I (fun a b => x (if s then a else b)) ∧
            (I.IsPrincipal ∨ ∀ i, smallPatch e I (x i) = ruling e s i)) := by
  intro K _ _
  refine ⟨ring_node K,?_⟩
  intro L _ e he I h
  have hr := reflexive_model he h
  exact ⟨hr,classify e he I h.1⟩

end
end OMA.S_mo_155482

open OMA.S_mo_155482

theorem OMA.solution : type_of% @OMA.S_mo_155482.main := by
  exact projective_factorization

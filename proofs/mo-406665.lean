import OMAStatements.S_mo_406665

/-!
Source: https://mathoverflow.net/questions/406665
Credit: @Cameron-Lyons (Codex)

When h(1,1)=1 and the top intersection vanishes on W, this is the
unique hyperplane on which it vanishes. On w+W the restriction has
a unique center of symmetry, since a second one would give a period
and hence a radical vector for the quadratic term. This recovers the
Kähler line intrinsically over the rationals. We carry out the descent,
including the fixed field calculation for arbitrary automorphisms of C.
-/

namespace OMA.S_mo_406665
noncomputable section
open Module Set
open scoped Classical ComplexConjugate

variable {b : ℕ}

open MvPolynomial

/-- Extend a change of coordinates on the pure transcendental algebra to ℂ. -/
lemma extendPolynomial {K : Type} [Field K] [Algebra K ℂ] {ι : Type} {v : ι → ℂ}
    (h : IsTranscendenceBasis K v) (σ : MvPolynomial ι K ≃+* MvPolynomial ι K) :
    ∃ τ : ℂ ≃+* ℂ, ∀ p : MvPolynomial ι K, τ (aeval v p) = aeval v (σ p) := by
  let S := Algebra.adjoin K (Set.range v)
  let _ : IsAlgClosure S ℂ := IsAlgClosed.isAlgClosure_of_transcendence_basis v h
  let e := h.1.aevalEquiv.toRingEquiv
  let f := (e.symm.trans σ).trans e
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ f,fun p => ?_⟩
  have hm (q : MvPolynomial ι K) : algebraMap S ℂ (e q) = aeval v q :=
    h.1.algebraMap_aevalEquiv q
  rw [← hm,IsAlgClosure.equivOfEquiv_algebraMap]
  simp only [f,RingEquiv.trans_apply,RingEquiv.symm_apply_apply]
  exact hm _

lemma extendSubfield (K : Type) [Field K] [Algebra K ℂ] (σ : K ≃+* K) :
    ∃ τ : ℂ ≃+* ℂ, ∀ x : K, τ (algebraMap K ℂ x) = algebraMap K ℂ (σ x) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K ℂ
  obtain ⟨τ,hτ⟩ := extendPolynomial hs (MvPolynomial.mapEquiv s σ)
  refine ⟨τ,fun x => ?_⟩
  simpa only [mapEquiv_apply,map_C,aeval_C,RingEquiv.coe_toRingHom] using hτ (C x)

lemma algebraic_fixed (z : ℂ) (h : ∀ σ : ℂ ≃+* ℂ, σ z = z) : IsAlgebraic ℚ z := by
  by_contra ht
  have ha : AlgebraicIndepOn ℚ id ({z} : Set ℂ) :=
    (algebraicIndependent_singleton_iff (⟨z,rfl⟩ : ({z} : Set ℂ))).mpr ht
  obtain ⟨s,hs,hb⟩ := exists_isTranscendenceBasis_superset ha
  let f : MvPolynomial s ℚ →ₐ[ℚ] MvPolynomial s ℚ := bind₁ fun i => -X i
  have hff : f.comp f = AlgHom.id ℚ _ := by
    ext i
    simp [f]
  let e := AlgEquiv.ofAlgHom f f hff hff
  obtain ⟨τ,hτ⟩ := extendPolynomial hb e.toRingEquiv
  let i : s := ⟨z,hs rfl⟩
  have hx := hτ (X i)
  have he : e.toRingEquiv (X i) = -X i := by
    change f _ = _
    simp [f]
  rw [he,map_neg,aeval_X] at hx
  change τ z = -z at hx
  rw [h] at hx
  have hz : z = 0 := by
    apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
    rw [mul_zero,two_mul]
    exact eq_neg_iff_add_eq_zero.mp hx
  exact ht (hz ▸ isAlgebraic_zero)

lemma subfield_fixed {F : Type} [Field F] [CharZero F] [Algebra F ℂ] (z : ℂ)
    (hz : IsAlgebraic F z) (h : ∀ σ : ℂ ≃+* ℂ, σ z = z) : ∃ r : F, algebraMap F ℂ r = z := by
  let K := algebraicClosure F ℂ
  let x : K := ⟨z,mem_algebraicClosure_iff.mpr hz⟩
  have hx : ∀ σ : K ≃ₐ[F] K, σ x = x := by
    intro σ
    obtain ⟨τ,hτ⟩ := extendSubfield K σ.toRingEquiv
    apply (algebraMap K ℂ).injective
    exact (hτ x).symm.trans (h τ)
  let _ : IsGalois F K := isGalois_iff.mpr ⟨inferInstance,IsAlgClosure.normal _ _⟩
  obtain ⟨r,hr⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr hx
  refine ⟨r,?_⟩
  have he := congrArg (algebraMap K ℂ) hr
  rw [← IsScalarTower.algebraMap_apply F K ℂ] at he
  exact he

lemma fixed_rational (z : ℂ) (h : ∀ σ : ℂ ≃+* ℂ, σ z = z) : ∃ r : ℚ, (r : ℂ) = z :=
  subfield_fixed z (algebraic_fixed z h) h

variable {n : ℕ} {D : Data b} {u v x y z : V b}

def twist (σ : ℂ ≃+* ℂ) (x : V b) : V b := fun i => σ (x i)

@[simp] lemma twist_add (σ : ℂ ≃+* ℂ) (x y : V b) :
    twist σ (x+y) = twist σ x + twist σ y := by ext; simp [twist]

@[simp] lemma twist_sub (σ : ℂ ≃+* ℂ) (x y : V b) :
    twist σ (x-y) = twist σ x - twist σ y := by ext; simp [twist]

@[simp] lemma twist_smul (σ : ℂ ≃+* ℂ) (c : ℂ) (x : V b) :
    twist σ (c • x) = σ c • twist σ x := by ext; simp [twist]

@[simp] lemma twist_symm (σ : ℂ ≃+* ℂ) (x : V b) :
    twist σ (twist σ.symm x) = x := by ext; simp [twist]

@[simp] lemma symm_twist (σ : ℂ ≃+* ℂ) (x : V b) :
    twist σ.symm (twist σ x) = x := by ext; simp [twist]

lemma twist_vol (D : Data b) (σ : ℂ ≃+* ℂ) (x : V b) :
    D.vol (twist σ x) = σ (D.vol x) := by
  unfold Data.vol
  induction D.P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C,aeval_C]
    exact (map_ratCast _ a).symm
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p i hp => rw [map_mul,map_mul,hp,map_mul,aeval_X,aeval_X];rfl

lemma eval_line (D : Data b) (x u : V b) (t : ℂ) :
    Polynomial.eval t (D.line x u) = D.vol (x + t • u) := by
  unfold Data.vol Data.line
  induction D.P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C,aeval_C]
    rw [Polynomial.algebraMap_apply,Polynomial.eval_C]
  | add p q hp hq => rw [map_add,Polynomial.eval_add,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,Polynomial.eval_mul,hp,aeval_X,Polynomial.eval_add,Polynomial.eval_C,
      Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,map_mul,aeval_X]
    rfl

lemma poly_ext_nat {p q : Polynomial ℂ}
    (h : ∀ k : ℕ, Polynomial.eval ((k:ℂ)+1) p = Polynomial.eval ((k:ℂ)+1) q) : p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hi : Function.Injective (fun k : ℕ => (k:ℂ)+1) := by
    intro i j he
    exact_mod_cast (add_right_cancel he : (i:ℂ) = j)
  exact (Set.infinite_range_of_injective hi).mono (by rintro _ ⟨k,rfl⟩;exact h k)

namespace Kahler

lemma vol_ne (h : Kahler D n) : D.vol D.w ≠ 0 := by
  intro he
  have hp := h.positive
  simp [he] at hp

lemma reflect (h : Kahler D n) (hx : x ∈ D.H) (hv : v ∈ D.W) :
    D.vol (x-v) = D.vol (x+v) := by
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hv
  simpa only [sub_eq_add_neg,neg_add,inv_neg,inv_one,neg_one_smul] using h.types x hx y hy z hz (-1) (by norm_num)

lemma zero_W (h : Kahler D n) (ho : Odd n) (hv : v ∈ D.W) : D.vol v = 0 := by
  have he := h.reflect D.H.zero_mem hv
  rw [zero_sub,zero_add,← neg_one_smul ℂ v,h.homogeneous,ho.neg_one_pow,neg_one_mul] at he
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  rw [mul_zero,two_mul]
  exact eq_neg_iff_add_eq_zero.mp he.symm

lemma pure (h : Kahler D n) (hx : x ∈ D.H) (hu : u ∈ D.A ∨ u ∈ D.B) :
    D.vol (x+u) = D.vol x := by
  have step (t : ℂ) (ht : t ≠ 0) : D.vol (x+t • u) = D.vol (x+u) := by
    rcases hu with hy|hz
    · simpa using h.types x hx u hy 0 D.B.zero_mem t ht
    · simpa using h.types x hx 0 D.A.zero_mem u hz t⁻¹ (inv_ne_zero ht)
  have he : D.line x u = Polynomial.C (D.vol (x+u)) := by
    apply poly_ext_nat
    intro k
    rw [eval_line,Polynomial.eval_C]
    exact step _ (by exact_mod_cast Nat.succ_ne_zero k)
  have he' := eval_line D x u 0
  simpa [he] using he'

end Kahler

namespace Kahler

lemma w_ne (h : Kahler D n) (ho : ∀ v ∈ D.W, D.vol v = 0) : D.w ≠ 0 := by
  intro he
  exact h.vol_ne (ho _ (he.symm ▸ D.W.zero_mem))

lemma split (h : Kahler D n) (ho : ∀ v ∈ D.W, D.vol v = 0) (one : finrank ℂ D.H = 1) (x : V b) :
    ∃ a : ℂ, x - a • D.w ∈ D.W := by
  have top : x ∈ D.H ⊔ D.W := by rw [h.decompose.sup_eq_top];trivial
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp top
  let w : D.H := ⟨D.w,h.type11⟩
  have hw : w ≠ 0 := fun e => h.w_ne ho (congrArg Subtype.val e)
  obtain ⟨a,ha⟩ := (finrank_eq_one_iff_of_nonzero' w hw).mp one ⟨y,hy⟩
  have hy' : a • D.w = y := congrArg Subtype.val ha
  exact ⟨a,by rw [hy',add_sub_cancel_left];exact hz⟩

lemma pure_twist (h : Kahler D n) (ho : ∀ v ∈ D.W, D.vol v = 0) (one : finrank ℂ D.H = 1)
    (σ : ℂ ≃+* ℂ) (hu : u ∈ D.A ∨ u ∈ D.B) : twist σ u ∈ D.W := by
  obtain ⟨a,ha⟩ := h.split ho one (twist σ u)
  by_cases he : a = 0
  · simpa [he] using ha
  obtain ⟨c,hc⟩ := h.split ho one (twist σ D.w)
  let d := -(c/a)
  have heq : c + d*a = 0 := by unfold d;field_simp;ring
  have hm : twist σ D.w + d • twist σ u ∈ D.W := by
    have hm' := D.W.add_mem hc (D.W.smul_mem d ha)
    rw [smul_sub,smul_smul,sub_add_sub_comm,← add_smul,heq,zero_smul,sub_zero] at hm'
    exact hm'
  have hd : σ.symm d • u ∈ D.A ∨ σ.symm d • u ∈ D.B :=
    hu.imp (D.A.smul_mem _) (D.B.smul_mem _)
  have hf := h.pure h.type11 hd
  have hr := ho _ hm
  rw [show twist σ D.w + d • twist σ u = twist σ (D.w + σ.symm d • u) by simp,
    twist_vol,hf] at hr
  exact ((map_ne_zero_iff σ σ.injective).mpr h.vol_ne hr).elim

lemma descend_W (h : Kahler D n) (ho : ∀ v ∈ D.W, D.vol v = 0) (one : finrank ℂ D.H = 1)
    (σ : ℂ ≃+* ℂ) (hu : u ∈ D.W) : twist σ u ∈ D.W := by
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hu
  rw [twist_add]
  exact D.W.add_mem (h.pure_twist ho one σ (Or.inl hy)) (h.pure_twist ho one σ (Or.inr hz))

end Kahler

/-- A polynomial periodic under a translation is constant along every
parallel affine line. Here all the lines are in w + W. -/
lemma period_second (D : Data b) (hu : u ∈ D.W)
    (hp : ∀ z ∈ D.W, D.vol (D.w + (z+u)) = D.vol (D.w+z))
    (hv : v ∈ D.W) : D.second (u+v) = D.second v := by
  have ht (z : V b) (hz : z ∈ D.W) (t : ℂ) :
      D.vol (D.w + z + t • u) = D.vol (D.w + z) := by
    have mul (k : ℕ) : D.vol (D.w + (z+(k:ℂ) • u)) = D.vol (D.w+z) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ,add_smul,one_smul,← add_assoc z]
        exact (hp _ (D.W.add_mem hz (D.W.smul_mem _ hu))).trans ih
    have he : D.line (D.w+z) u = Polynomial.C (D.vol (D.w+z)) := by
      apply poly_ext_nat
      intro k
      rw [eval_line,Polynomial.eval_C,add_assoc]
      simpa only [Nat.cast_succ] using mul (k+1)
    rw [← eval_line,he,Polynomial.eval_C]
  have eq : D.line D.w (u+v) = D.line D.w v := by
    apply poly_ext_nat
    intro k
    rw [eval_line,eval_line,smul_add,add_comm (_ • u),← add_assoc]
    exact ht _ (D.W.smul_mem _ hv) _
  rw [Data.second,Data.second,eq]

lemma second_zero (D : Data b) : D.second 0 = 0 := by
  have he : D.line D.w 0 = Polynomial.C (D.vol D.w) := by
    apply poly_ext_nat
    intro k
    rw [eval_line,smul_zero,add_zero,Polynomial.eval_C]
  simp [Data.second,he]

namespace Kahler

lemma center_unique (h : Kahler D n) (hn : 2 ≤ n) (hu : u ∈ D.W)
    (he : ∀ v ∈ D.W, D.vol ((D.w+u)-v) = D.vol ((D.w+u)+v)) : u = 0 := by
  have hp (z : V b) (hz : z ∈ D.W) : D.vol (D.w + (z+(u+u))) = D.vol (D.w+z) := by
    rw [show D.w + (z+(u+u)) = D.w + u + (u+z) by abel,
      ← he _ (D.W.add_mem hu hz),show D.w + u - (u+z) = D.w - z by abel,h.reflect h.type11 hz]
  have hh (v : V b) (hv : v ∈ D.W) := period_second D (D.W.add_mem hu hu) hp hv
  have h0 := hh 0 D.W.zero_mem
  rw [add_zero,second_zero] at h0
  have hz : u + u = 0 := by
    apply h.lefschetz hn _ (D.W.add_mem hu hu)
    intro v hv
    rw [hh v hv,h0,zero_add]
  have hz' : (2:ℂ) • u = 0 := by rw [two_smul,hz]
  exact (smul_eq_zero.mp hz').resolve_left (by norm_num)

lemma descend_axis (h : Kahler D n) (hn : 2 ≤ n) (ho : ∀ v ∈ D.W, D.vol v = 0) (one : finrank ℂ D.H = 1)
    (σ : ℂ ≃+* ℂ) : ∃ c : ℂ, c ≠ 0 ∧ twist σ D.w = c • D.w := by
  obtain ⟨c,hc⟩ := h.split ho one (twist σ D.w)
  have hc' : c ≠ 0 := by
    intro he
    rw [he,zero_smul,sub_zero] at hc
    have hv := ho _ hc
    rw [twist_vol] at hv
    exact (map_ne_zero_iff σ σ.injective).mpr h.vol_ne hv
  let u := c⁻¹ • twist σ D.w - D.w
  have hu : u ∈ D.W := by
    have ht := D.W.smul_mem c⁻¹ hc
    rwa [smul_sub,inv_smul_smul₀ hc'] at ht
  have heq : D.w + u = c⁻¹ • twist σ D.w := by unfold u;abel
  have hz : u = 0 := by
    apply h.center_unique hn hu
    intro v hv
    have h' := h.reflect (D.H.smul_mem (σ.symm c⁻¹) h.type11)
      (h.descend_W ho one σ.symm hv)
    have h'' := congrArg σ h'
    rw [heq]
    simpa only [← twist_vol,twist_sub,twist_add,twist_smul,RingEquiv.apply_symm_apply,
      twist_symm] using h''
  refine ⟨c,hc',?_⟩
  rw [hz,add_zero] at heq
  exact (inv_smul_eq_iff₀ hc').mp heq.symm

end Kahler

lemma approx_rat (x ε : ℝ) (he : 0 < ε) : ∃ r : ℚ, |(r:ℝ)-x| < ε := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show x-ε < x+ε by linarith)
  exact ⟨q,abs_lt.mpr ⟨by linarith,by linarith⟩⟩

lemma approx_line {r : Fin b → ℚ} {t : ℝ}
    (hr : rat r ∈ D.H) (ht : ∀ i, D.base i = t * (r i:ℝ)) : kodaira D := by
  intro ε hε
  obtain ⟨B,hB⟩ := Finite.bddAbove_range (fun i => |(r i : ℝ)|)
  have hpos : 0 < |B|+1 := by positivity
  obtain ⟨q,hq⟩ := approx_rat t _ (div_pos hε hpos)
  refine ⟨fun i => q * r i,?_,?_⟩
  · have he : rat (fun i => q * r i) = (q:ℂ) • rat r := by
      funext i
      simp [rat]
    rw [he]
    exact D.H.smul_mem _ hr
  · intro i
    rw [Rat.cast_mul,ht,← sub_mul,abs_mul]
    have hle : |(r i:ℝ)| ≤ |B|+1 :=
      (hB (show |(r i:ℝ)| ∈ _ from ⟨i,rfl⟩)).trans (by linarith [le_abs_self B])
    exact (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans_lt ((lt_div_iff₀ hpos).mp hq)

namespace Kahler

lemma basic (h : Kahler D n) (hz : D.A = ⊥) : kodaira D := by
  have hb : D.B = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have he := (h.opposite x).mp hx
    rw [hz,Submodule.mem_bot] at he
    rw [Submodule.mem_bot]
    funext i
    have hv := congrFun he i
    simpa [conjugate] using congrArg (fun z : ℂ => conj z) hv
  have ht : D.H = ⊤ := by
    simpa only [Data.W,hz,hb,sup_bot_eq] using h.decompose.sup_eq_top
  intro ε hε
  choose r hr using fun i => approx_rat (D.base i) ε hε
  exact ⟨r,by rw [ht];trivial,hr⟩

lemma rational_axis (h : Kahler D n) (hn : 2 ≤ n) (ho : ∀ v ∈ D.W, D.vol v = 0) (one : finrank ℂ D.H = 1) :
    kodaira D := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (h.w_ne ho)
  change D.w j ≠ 0 at hj
  have hq (i : Fin b) : ∃ r : ℚ, (r:ℂ) = D.w i / D.w j := by
    apply fixed_rational
    intro σ
    obtain ⟨c,hc,he⟩ := h.descend_axis hn ho one σ
    have hf (k : Fin b) : σ (D.w k) = c * D.w k := congrFun he k
    rw [map_div₀,hf,hf,mul_div_mul_left _ _ hc]
  choose r hr using hq
  apply approx_line (t:=D.base j) (r:=r)
  · have he : rat r = (D.w j)⁻¹ • D.w := by
      funext i
      rw [rat,hr,div_eq_inv_mul]
      rfl
    rw [he]
    exact D.H.smul_mem _ h.type11
  · intro i
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul,Complex.ofReal_ratCast,hr]
    exact (mul_div_cancel₀ (D.w i) hj).symm

lemma criterion (h : Kahler D n) (hc : test n (finrank ℂ D.A) (finrank ℂ D.H)) :
    kodaira D := by
  rcases hc with hz|⟨ho,one⟩
  · exact h.basic (Submodule.finrank_eq_zero.mp hz)
  by_cases hn : 2 ≤ n
  · exact h.rational_axis hn (fun _ => h.zero_W ho) one
  exact h.basic (h.curves (lt_of_not_ge hn))

end Kahler

def origin : Cube := fun _ => false

lemma shift_origin (x : Cube) : shift x origin = x := by
  funext i
  simp [shift,origin]

lemma flip_shift (a x : Cube) : shift a (flip x) = flip (shift a x) := by
  funext i
  simp [shift,flip]

lemma flip_flip (x : Cube) : flip (flip x) = x := by
  funext i
  simp [flip]

lemma shift_injective (a : Cube) : Function.Injective (shift a) := by
  have hinv (x : Cube) : shift a (shift a x) = x := by
    funext i
    simp [shift]
  intro x y hx
  exact (hinv x).symm.trans ((congrArg (shift a) hx).trans (hinv y))

lemma sign_shift (a x : Cube) : sign (shift a x) = sign a * sign x := by
  have hp : parity (shift a x) = xor (parity a) (parity x) := by
    unfold parity shift
    cases a 0 <;> cases a 1 <;> cases a 2 <;>
      cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl
  unfold sign
  rw [hp]
  cases parity a <;> cases parity x <;> simp

lemma sign_flip (x : Cube) : sign (flip x) = - sign x := by
  have hp : parity (flip x) = !(parity x) := by
    unfold parity flip
    cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl
  unfold sign
  rw [hp]
  cases parity x <;> simp

lemma invariants11 (T : Entries) :
    fixed11 T ↔ ∃ c : ℂ, T = c • identityForm := by
  constructor
  · rintro ⟨hd,ht⟩
    refine ⟨T origin origin,?_⟩
    funext x y
    by_cases hx : y = x
    · subst y
      simpa [identityForm,shift_origin] using ht x origin origin
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (Ne.symm hx)
    simp [identityForm,hx,hd x y i hi]
  · rintro ⟨c,rfl⟩
    constructor
    · intro x y i hi
      have hn : y ≠ x := fun he => hi (congrFun he.symm i)
      simp [identityForm,hn]
    · intro a x y
      simp only [Pi.smul_apply,identityForm,(shift_injective a).eq_iff]

lemma invariants20 (T : Entries) :
    fixed20 T ↔ ∃ c : ℂ, T = c • pairedForm := by
  constructor
  · rintro ⟨_,hd,ht⟩
    refine ⟨T origin (flip origin),?_⟩
    funext x y
    by_cases hx : y = flip x
    · subst y
      simpa [pairedForm,flip_shift,shift_origin,mul_comm] using ht x origin (flip origin)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    have he : x i = y i := by
      unfold flip at hi
      cases h₁ : x i <;> cases h₂ : y i <;> simp [h₁,h₂] at hi ⊢
    simp [pairedForm,hx,hd x y i he]
  · rintro ⟨c,rfl⟩
    refine ⟨?_,?_,?_⟩
    · intro x y
      by_cases hx : y = flip x
      · subst y
        simp [pairedForm,flip_flip,sign_flip]
      have hy : x ≠ flip y := by intro he;apply hx;rw [he,flip_flip]
      simp [pairedForm,hx,hy]
    · intro x y i hi
      have hn : y ≠ flip x := by
        intro he
        rw [he] at hi
        simp [flip] at hi
      simp [pairedForm,hn]
    · intro a x y
      simp only [Pi.smul_apply,smul_eq_mul,pairedForm,← flip_shift,
        (shift_injective a).eq_iff,sign_shift]
      split <;> ring

lemma one_fixed (L : Entries → Prop) (T : Entries) (hn : T ≠ 0)
    (ht : ∀ A, L A ↔ ∃ c : ℂ, A = c • T) :
    finrank ℂ (Submodule.span ℂ {A : Entries | L A}) = 1 := by
  have he : {A : Entries | L A} = (Submodule.span ℂ {T} : Set Entries) := by
    ext A
    change L A ↔ A ∈ Submodule.span ℂ {T}
    rw [ht,Submodule.mem_span_singleton]
    exact exists_congr (fun _ => eq_comm)
  rw [he,Submodule.span_eq,finrank_span_singleton hn]

lemma ex11 : dim11 = 1 := by
  apply one_fixed fixed11 identityForm _ invariants11
  intro hz
  have he := congrFun (congrFun hz origin) origin
  simp [identityForm] at he

lemma ex20 : dim20 = 1 := by
  apply one_fixed fixed20 pairedForm _ invariants20
  intro hz
  have he := congrFun (congrFun hz origin) (flip origin)
  simp [pairedForm,sign,parity,origin] at he

theorem projectivity :
    (∀ (n b : ℕ) (D : Data b), Kahler D n →
      test n (finrank ℂ D.A) (finrank ℂ D.H) → kodaira D) ∧
    (∀ (n b : ℕ) (D : Data b), Kahler D n → 2 ≤ n → finrank ℂ D.H = 1 →
      (∀ v ∈ D.W, D.vol v = 0) → kodaira D) ∧
    (∀ n h : ℕ, test n 0 h) ∧
    (∀ T : Entries, (fixed11 T ↔ ∃ c : ℂ, T = c • identityForm) ∧
      (fixed20 T ↔ ∃ c : ℂ, T = c • pairedForm)) ∧
    dim11 = 1 ∧ dim20 = 1 ∧ test 3 dim20 dim11 ∧ dim20 ≠ 0 := by
  refine ⟨fun _ _ _ h => h.criterion,
    fun _ _ _ h hn one ho => h.rational_axis hn ho one,fun _ _ => Or.inl rfl,
    fun T => ⟨invariants11 T,invariants20 T⟩,ex11,ex20,Or.inr ⟨⟨1,rfl⟩,ex11⟩,?_⟩
  rw [ex20]
  decide

end
end OMA.S_mo_406665

open OMA.S_mo_406665

theorem OMA.solution : type_of% @OMA.S_mo_406665.main := by
  exact projectivity

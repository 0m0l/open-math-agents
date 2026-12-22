import OMAStatements.S_mo_377202

namespace OMA.S_mo_377202

@[simp] theorem trigPoint_inl (z : Fin 3 → Circle) (j : Fin 3) :
    trigPoint z (Sum.inl j) = (z j : ℂ).re := by
  rfl

@[simp] theorem trigPoint_inr (z : Fin 3 → Circle) (j : Fin 3) :
    trigPoint z (Sum.inr j) = (z j : ℂ).im := by
  rfl

end OMA.S_mo_377202

namespace OMA.S_mo_377202

def RadRep (F : ℂ → ℂ) : Prop := ∃ (n : ℕ) (p : Polynomial ℂ), ∀ t ≠ 0, t^n * F t = p.eval t

theorem RadRep.add {F G : ℂ → ℂ} (h : RadRep F) (k : RadRep G) : RadRep (fun t => F t + G t) := by
  obtain ⟨n,p,h⟩ := h
  obtain ⟨m,q,k⟩ := k
  refine ⟨n+m, Polynomial.X^m*p+Polynomial.X^n*q, ?_⟩
  intro t ht
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, ← h t ht, ← k t ht, pow_add]
  ring

theorem RadRep.mul {F G : ℂ → ℂ} (h : RadRep F) (k : RadRep G) : RadRep (fun t => F t * G t) := by
  obtain ⟨n,p,h⟩ := h
  obtain ⟨m,q,k⟩ := k
  refine ⟨n+m,p*q,?_⟩
  intro t ht
  simp only [Polynomial.eval_mul, ← h t ht, ← k t ht, pow_add]
  ring

theorem RadRep.const (c : ℂ) : RadRep (fun _ => c) := ⟨0,Polynomial.C c,by simp⟩

end OMA.S_mo_377202

namespace OMA.S_mo_377202
abbrev Four := EuclideanSpace ℝ (Fin 4)
end OMA.S_mo_377202

namespace OMA.S_mo_377202
abbrev SphereFour := Metric.sphere (0 : Four) 1
end OMA.S_mo_377202

namespace OMA.S_mo_377202
noncomputable def normalizeFour (v : {v : Four // v ≠ 0}) : SphereFour :=
  ⟨‖v.val‖⁻¹ • v.val, by
    change dist _ 0 = 1
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr v.property)]⟩
end OMA.S_mo_377202

namespace OMA.S_mo_377202
theorem continuous_normalizeFour : Continuous normalizeFour := by
  apply Continuous.subtype_mk
  exact ((continuous_norm.comp continuous_subtype_val).inv₀ (fun v => norm_ne_zero_iff.mpr v.property)).smul continuous_subtype_val
end OMA.S_mo_377202

namespace OMA.S_mo_377202

theorem RadRep.smul (c : ℂ) {F : ℂ → ℂ} (h : RadRep F) :
    RadRep (fun t => c * F t) := by
  simpa [mul_comm] using (RadRep.const c).mul h

theorem RadRep.finset_sum {ι : Type} (s : Finset ι) (F : ι → ℂ → ℂ)
    (h : ∀ i ∈ s, RadRep (F i)) : RadRep (fun t => ∑ i ∈ s, F i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RadRep.const (0 : ℂ)
  | @insert a s ha ih =>
    have hi : RadRep (F a) := h a (Finset.mem_insert_self a s)
    have hs : RadRep (fun t => ∑ i ∈ s, F i t) := ih (fun i hi' => h i (Finset.mem_insert_of_mem hi'))
    simpa [Finset.sum_insert, ha] using hi.add hs

end OMA.S_mo_377202

namespace OMA.S_mo_377202

theorem RadRep.eq_zero_of_infinite_zeros {F : ℂ → ℂ} (hF : RadRep F)
    (hz : {t : ℂ | t ≠ 0 ∧ F t = 0}.Infinite) :
    ∀ t ≠ 0, F t = 0 := by
  obtain ⟨n,p,hp⟩ := hF
  have hv : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ hz
    intro t ht
    change p.eval t = 0
    rw [← hp t ht.1, ht.2, mul_zero]
  intro t ht
  have h := hp t ht
  rw [hv, Polynomial.eval_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero n ht)

end OMA.S_mo_377202

namespace OMA.S_mo_377202
theorem sphere_normFour (v : SphereFour) : ‖(v : Four)‖ = 1 := by simpa [Metric.mem_sphere] using v.property
end OMA.S_mo_377202

namespace OMA.S_mo_377202
noncomputable def normalizedFamily {X : Type*} [TopologicalSpace X] (H : C(X,Four)) (hn : ∀ x, H x ≠ 0) : C(X,SphereFour) :=
  ⟨fun x => normalizeFour ⟨H x, hn x⟩, continuous_normalizeFour.comp (H.continuous.subtype_mk _)⟩
end OMA.S_mo_377202

namespace OMA.S_mo_377202
theorem normalizedFamily_initial {X : Type*} [TopologicalSpace X] (H : C(unitInterval × X,Four)) (hn : ∀ p, H p ≠ 0) (f : C(X,SphereFour)) (h : ∀ x, H (0,x) = (f x : Four)) (x : X) : normalizedFamily H hn (0,x) = f x := by
  apply Subtype.ext
  change ‖H (0,x)‖⁻¹ • H (0,x) = _
  simp [h, sphere_normFour]
end OMA.S_mo_377202

namespace OMA.S_mo_377202

end OMA.S_mo_377202

namespace OMA.S_mo_377202
end OMA.S_mo_377202

namespace OMA.S_mo_377202

end OMA.S_mo_377202

namespace OMA.S_mo_377202
end OMA.S_mo_377202

namespace OMA.S_mo_377202

end OMA.S_mo_377202

namespace OMA.S_mo_377202
abbrev Tor3 := Fin 3 → Circle
end OMA.S_mo_377202

namespace OMA.S_mo_377202

end OMA.S_mo_377202

namespace OMA.S_mo_377202
noncomputable def monoT (e : Fin 3 → ℤ) (z : Tor3) : ℂ := ∏ j, ((z j : Circle) : ℂ) ^ (e j)
end OMA.S_mo_377202

namespace OMA.S_mo_377202

end OMA.S_mo_377202

namespace OMA.S_mo_377202
theorem monoT_ne (e : Fin 3 → ℤ) (z : Tor3) : monoT e z ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  exact zpow_ne_zero _ (Circle.coe_ne_zero _)
end OMA.S_mo_377202

namespace OMA.S_mo_377202

end OMA.S_mo_377202

namespace OMA.S_mo_377202
theorem monoT_cont (e : Fin 3 → ℤ) : Continuous (monoT e) := by
  unfold monoT
  apply continuous_finsetProd
  intro j _
  exact (continuous_subtype_val.comp (continuous_apply j)).zpow₀ _ (fun z => Or.inl (Circle.coe_ne_zero _))
end OMA.S_mo_377202

namespace OMA.S_mo_377202

theorem circle_infinite_aux : Infinite Circle := by
  letI : Infinite unitInterval := (Set.Icc_infinite (show (0:ℝ) < 1 by norm_num)).to_subtype
  let g : unitInterval → Circle := fun t => ⟨⟨t, Real.sqrt (1-(t:ℝ)^2)⟩, by
    change dist _ (0:ℂ) = 1
    rw [dist_zero_right, Complex.norm_def, Complex.normSq_apply]
    have ht := t.property
    have hs := Real.sq_sqrt (show 0 ≤ 1-(t:ℝ)^2 by nlinarith [ht.1, ht.2, mul_nonneg ht.1 (sub_nonneg.mpr ht.2)])
    change Real.sqrt ((t:ℝ)*t+_ * _) = 1
    convert Real.sqrt_one using 2 <;> nlinarith⟩
  apply Infinite.of_injective g
  intro a b hab
  exact Subtype.ext (congrArg (fun z : Circle => (z:ℂ).re) hab)

end OMA.S_mo_377202

namespace OMA.S_mo_377202
noncomputable def weightPoly (e : Fin 3 → ℤ) : Polynomial ℤ := Polynomial.C (e 0) + Polynomial.C (e 1) * Polynomial.X + Polynomial.C (e 2) * Polynomial.X ^ 2
end OMA.S_mo_377202

namespace OMA.S_mo_377202
theorem weightPoly_inj : Function.Injective weightPoly := by
  intro a b h
  funext j
  fin_cases j <;> first | change a 0 = b 0; simpa [weightPoly] using congrArg (fun p : Polynomial ℤ => p.eval 0) h | skip
  all_goals
    have h0 := congrArg (fun p : Polynomial ℤ => p.eval 0) h
    have h1 := congrArg (fun p : Polynomial ℤ => p.eval 1) h
    have h2 := congrArg (fun p : Polynomial ℤ => p.eval (-1)) h
    simp [weightPoly] at h0 h1 h2
    dsimp
    omega
end OMA.S_mo_377202

namespace OMA.S_mo_377202
theorem separate_weights (s : Finset (Fin 3 → ℤ)) : ∃ k : ℤ, Set.InjOn (fun e => (weightPoly e).eval k) (s : Set (Fin 3 → ℤ)) := by
  classical
  let bad := s.biUnion (fun a => s.biUnion (fun b => (weightPoly a - weightPoly b).roots.toFinset))
  obtain ⟨k,hk⟩ := Infinite.exists_notMem_finset bad
  refine ⟨k, ?_⟩
  intro a ha b hb hab
  by_contra h
  apply hk
  refine Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_biUnion.mpr ⟨b,hb,?_⟩⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (sub_ne_zero.mpr (weightPoly_inj.ne h))]
  simpa [Polynomial.IsRoot, Polynomial.eval_sub] using sub_eq_zero.mpr hab
end OMA.S_mo_377202

namespace OMA.S_mo_377202

theorem circle_coe_range_infinite :
    (Set.range (fun z : Circle => (z : ℂ))).Infinite := by
  letI : Infinite Circle := circle_infinite_aux
  apply Set.infinite_range_of_injective
  intro a b hab
  exact Subtype.ext (Complex.ext (congrArg Complex.re hab) (congrArg Complex.im hab))

theorem RadRep.eq_of_circle {F G : ℂ → ℂ} (hf : RadRep F) (hg : RadRep G)
    (h : ∀ z : Circle, F z = G z) : ∀ t ≠ 0, F t = G t := by
  have hsub := hf.add (hg.smul (-1))
  have hz := hsub.eq_zero_of_infinite_zeros (Set.Infinite.mono (by
    rintro _ ⟨z,rfl⟩
    exact ⟨Circle.coe_ne_zero z, by simp [h z]⟩) circle_coe_range_infinite)
  intro t ht
  exact sub_eq_zero.mp (show F t - G t = 0 by simpa [sub_eq_add_neg] using hz t ht)

theorem RadRep.zpow_var (n : ℤ) : RadRep (fun t : ℂ => t^n) := by
  cases n with
  | ofNat n => exact ⟨0,Polynomial.X^n, by simp⟩
  | negSucc n => exact ⟨n+1,1,by intro t ht; simp [zpow_negSucc,ht]⟩

theorem RadRep.zpow_smul (n : ℤ) (c : ℂ) :
    RadRep (fun t : ℂ => c * t^n) := by
  exact (RadRep.const c).mul (RadRep.zpow_var n)

end OMA.S_mo_377202

namespace OMA.S_mo_377202
theorem least_weight (s : Finset (Fin 3 → ℤ)) (hs : s.Nonempty) : ∃ k : ℤ, ∃ m, m ∈ s ∧ ∀ e ∈ s, e ≠ m → (weightPoly m).eval k < (weightPoly e).eval k := by
  obtain ⟨k,hk⟩ := separate_weights s
  obtain ⟨m,hm,hmin⟩ := s.exists_min_image (fun e => (weightPoly e).eval k) hs
  refine ⟨k,m,hm,fun e he hne => lt_of_le_of_ne (hmin e he) ?_⟩
  intro h
  exact hne (hk hm he h).symm
end OMA.S_mo_377202

namespace OMA.S_mo_377202
end OMA.S_mo_377202

namespace OMA.S_mo_377202

theorem radial_pair_nonvanishing {A B C D : ℂ → ℂ}
    (ha : RadRep A) (hb : RadRep B) (hc : RadRep C) (hd : RadRep D)
    (hu : ∀ u : Circle, A u * C u + B u * D u = 1) :
    ∀ t ≠ 0, A t ≠ 0 ∨ B t ≠ 0 := by
  have he := ((ha.mul hc).add (hb.mul hd)).eq_of_circle (RadRep.const 1) hu
  intro t ht
  have h := he t ht
  by_contra! hzero
  simpa [hzero.1,hzero.2] using h

noncomputable def radialSum {ι : Type} (s : Finset ι) (c : ι → ℂ) (w : ι → ℤ) (t : ℂ) :=
  ∑ i ∈ s, c i * t^(w i)

theorem radialSum_rep {ι : Type} (s : Finset ι) (c : ι → ℂ) (w : ι → ℤ) : RadRep (radialSum s c w) := by
  exact RadRep.finset_sum s _ (fun i _ => RadRep.zpow_smul (w i) (c i))

end OMA.S_mo_377202

namespace OMA.S_mo_377202
abbrev LRing := AddMonoidAlgebra ℂ (Fin 3 → ℤ)
end OMA.S_mo_377202

namespace OMA.S_mo_377202
theorem monoT_add (a b : Fin 3 → ℤ) (z : Tor3) : monoT (a+b) z = monoT a z * monoT b z := by
  simp [monoT, Pi.add_apply, zpow_add₀ (Circle.coe_ne_zero _), Finset.prod_mul_distrib]
end OMA.S_mo_377202

namespace OMA.S_mo_377202

open scoped ComplexConjugate

theorem conj_radialSum {ι : Type} (s : Finset ι) (c : ι → ℂ) (w : ι → ℤ) (u : Circle) :
    conj (radialSum s c w u) = radialSum s (fun i => conj (c i)) (fun i => -w i) u := by
  have hc : conj (u:ℂ) = (u:ℂ)⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, Circle.norm_coe]
    simp
  simp [radialSum, map_zpow₀, hc, zpow_neg]

theorem radialSum_pair_ne {ι : Type} (s : Finset ι) (a b : ι → ℂ) (w : ι → ℤ)
    (h : ∀ u : Circle, radialSum s a w u * conj (radialSum s a w u) + radialSum s b w u * conj (radialSum s b w u) = 1) :
    ∀ t ≠ 0, radialSum s a w t ≠ 0 ∨ radialSum s b w t ≠ 0 := by
  apply radial_pair_nonvanishing (radialSum_rep s a w) (radialSum_rep s b w) (radialSum_rep s (fun i => conj (a i)) (fun i => -w i)) (radialSum_rep s (fun i => conj (b i)) (fun i => -w i))
  intro u
  simpa only [conj_radialSum] using h u

end OMA.S_mo_377202

namespace OMA.S_mo_377202

noncomputable def scaleSum {ι : Type} (s : Finset ι) (c : ι → ℂ) (w : ι → ℤ) (m : ι) (t : ℂ) : ℂ := ∑ i ∈ s, c i * t ^ (w i - w m).toNat

theorem scaleSum_nonzero_arg {ι : Type} (s : Finset ι) (c : ι → ℂ) (w : ι → ℤ) (m : ι) (h : ∀ i ∈ s, w m ≤ w i) {t : ℂ} (ht : t ≠ 0) :
    scaleSum s c w m t = radialSum s c w t * t ^ (-w m) := by
  rw [radialSum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr (h i hi)), sub_eq_add_neg, zpow_add₀ ht]
  ring

theorem scaleSum_zero {ι : Type} (s : Finset ι) (c : ι → ℂ) (w : ι → ℤ) (m : ι) (hm : m ∈ s) (h : ∀ i ∈ s, i ≠ m → w m < w i) :
    scaleSum s c w m 0 = c m := by
  unfold scaleSum
  rw [Finset.sum_eq_single m]
  · simp
  · simp_all
  · simp [hm]

end OMA.S_mo_377202

namespace OMA.S_mo_377202

noncomputable def pairFour (a b : ℂ) : Four := WithLp.toLp 2 ![a.re,a.im,b.re,b.im]

theorem pairFour_ne_zero {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) : pairFour a b ≠ 0 := by
  intro hh
  have hz (i : Fin 4) := congrArg (fun v : Four => v i) hh
  rcases h with ha | hb
  · apply ha; exact Complex.ext (hz 0) (hz 1)
  · apply hb; exact Complex.ext (hz 2) (hz 3)

theorem continuous_pairFour {X : Type*} [TopologicalSpace X] {a b : X → ℂ} (ha : Continuous a) (hb : Continuous b) : Continuous (fun x => pairFour (a x) (b x)) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> first | exact Complex.continuous_re.comp ha | exact Complex.continuous_im.comp ha | exact Complex.continuous_re.comp hb | exact Complex.continuous_im.comp hb

end OMA.S_mo_377202

namespace OMA.S_mo_377202
end OMA.S_mo_377202

namespace OMA.S_mo_377202
noncomputable def charT (z : Tor3) : Multiplicative (Fin 3 → ℤ) →* ℂ where
  toFun e := monoT e.toAdd z
  map_one' := by change monoT 0 z = 1; simp [monoT]
  map_mul' e d := monoT_add _ _ _
end OMA.S_mo_377202

namespace OMA.S_mo_377202
noncomputable def evalT (z : Tor3) : LRing →ₐ[ℂ] ℂ := AddMonoidAlgebra.lift ℂ ℂ _ (charT z)
end OMA.S_mo_377202

namespace OMA.S_mo_377202
theorem evalT_single (e : Fin 3 → ℤ) (c : ℂ) (z : Tor3) : evalT z (AddMonoidAlgebra.single e c) = c * monoT e z := by
  exact AddMonoidAlgebra.lift_single _ _ _
end OMA.S_mo_377202

namespace OMA.S_mo_377202

open scoped BigOperators ComplexConjugate

noncomputable def shiftT (k : ℤ) (z : Tor3) (u : Circle) : Tor3 := ![z 0 * u, z 1 * u ^ k, z 2 * u ^ (k^2)]

theorem monoT_shift (e : Fin 3 → ℤ) (k : ℤ) (z : Tor3) (u : Circle) : monoT e (shiftT k z u) = monoT e z * (u : ℂ) ^ ((weightPoly e).eval k) := by
  simp [monoT, shiftT, Fin.prod_univ_three, weightPoly, mul_zpow, zpow_add₀ (Circle.coe_ne_zero u), ← zpow_mul, mul_comm, mul_left_comm, mul_assoc]

end OMA.S_mo_377202

namespace OMA.S_mo_377202
section
open scoped BigOperators ComplexConjugate
end
end OMA.S_mo_377202

namespace OMA.S_mo_377202

open scoped ComplexConjugate

theorem pairFour_unit {a b : ℂ} {v : SphereFour} (h : pairFour a b = (v : Four)) : a * conj a + b * conj b = 1 := by
  have hh := EuclideanSpace.norm_sq_eq (pairFour a b)
  rw [show ‖pairFour a b‖ = 1 by rw [h]; exact sphere_normFour v] at hh
  simp [Fin.sum_univ_four, pairFour, Real.norm_eq_abs, sq_abs] at hh
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> nlinarith

noncomputable def familyComp (s : Finset (Fin 3 → ℤ)) (a : (Fin 3 → ℤ) → ℂ) (w : (Fin 3 → ℤ) → ℤ) (m : Fin 3 → ℤ) (p : unitInterval × Tor3) := scaleSum s (fun e => a e * monoT e p.2) w m ((1 : ℂ) - (p.1 : ℝ))

theorem familyComp_cont (s a w m) : Continuous (familyComp s a w m) := by
  unfold familyComp scaleSum
  apply continuous_finset_sum
  intro e he
  apply Continuous.mul
  · exact continuous_const.mul ((monoT_cont e).comp continuous_snd)
  · fun_prop

open scoped ComplexConjugate

abbrev ExpT := Fin 3 → ℤ

noncomputable def sumT (s : Finset ExpT) (a : ExpT → ℂ) (z : Tor3) := ∑ e ∈ s, a e * monoT e z

theorem radial_eq_shift (s : Finset ExpT) (a : ExpT → ℂ) (k : ℤ) (z : Tor3) (u : Circle) : radialSum s (fun e => a e * monoT e z) (fun e => (weightPoly e).eval k) u = sumT s a (shiftT k z u) := by simp [sumT, radialSum, monoT_shift, mul_assoc]

theorem familyComp_ne (s : Finset ExpT) (a b : ExpT → ℂ) (f : C(Tor3,SphereFour)) (hf : ∀ z, pairFour (sumT s a z) (sumT s b z) = (f z : Four)) (k : ℤ) (m : ExpT) (hm : m ∈ s) (hl : ∀ e ∈ s, e ≠ m → (weightPoly m).eval k < (weightPoly e).eval k) (hc : a m ≠ 0 ∨ b m ≠ 0) (p : unitInterval × Tor3) : let w := fun e => (weightPoly e).eval k; pairFour (familyComp s a w m p) (familyComp s b w m p) ≠ 0 := by
  dsimp only
  apply pairFour_ne_zero
  unfold familyComp
  by_cases ht : (1:ℂ) - (p.1 : ℝ) = 0
  · simp only [ht, scaleSum_zero s _ _ m hm hl, mul_ne_zero_iff]; exact hc.imp (fun h => ⟨h,monoT_ne _ _⟩) (fun h => ⟨h,monoT_ne _ _⟩)
  · let w := fun e => (weightPoly e).eval k
    have hw : ∀ e ∈ s, w m ≤ w e := fun e he => if h : e = m then h ▸ le_rfl else (hl e he h).le
    rw [scaleSum_nonzero_arg s _ _ m hw ht, scaleSum_nonzero_arg s _ _ m hw ht]
    have h := radialSum_pair_ne s (fun e => a e * monoT e p.2) (fun e => b e * monoT e p.2) w (fun u => by dsimp [w]; rw [radial_eq_shift, radial_eq_shift]; exact pairFour_unit (hf _)) _ ht
    exact h.imp (fun hn => mul_ne_zero hn (zpow_ne_zero _ ht)) (fun hn => mul_ne_zero hn (zpow_ne_zero _ ht))

end OMA.S_mo_377202

namespace OMA.S_mo_377202
noncomputable def genL (j : Fin 3) (n : ℤ) : LRing := AddMonoidAlgebra.single (fun i => if i=j then n else 0) 1
end OMA.S_mo_377202

namespace OMA.S_mo_377202

end OMA.S_mo_377202

namespace OMA.S_mo_377202
theorem eval_genL (z : Tor3) (j : Fin 3) (n : ℤ) : evalT z (genL j n) = (z j : ℂ)^n := by
  rw [genL, evalT_single, one_mul, monoT, Finset.prod_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · simp
end OMA.S_mo_377202

namespace OMA.S_mo_377202

end OMA.S_mo_377202

namespace OMA.S_mo_377202
noncomputable def varL : Fin 3 ⊕ Fin 3 → LRing := Sum.elim (fun j => (2:ℂ)⁻¹ • (genL j 1 + genL j (-1))) (fun j => (2*Complex.I)⁻¹ • (genL j 1 - genL j (-1)))
end OMA.S_mo_377202

namespace OMA.S_mo_377202

end OMA.S_mo_377202

namespace OMA.S_mo_377202
theorem eval_varL (z : Tor3) (j : Fin 3 ⊕ Fin 3) : evalT z (varL j) = (trigPoint z j : ℂ) := by
  cases j with
  | inl j =>
    simp only [varL, Sum.elim_inl, trigPoint, map_smul, map_add, eval_genL, zpow_one, zpow_neg_one, smul_eq_mul]
    rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]; apply Complex.ext <;> simp <;> ring
  | inr j =>
    simp only [varL, Sum.elim_inr, trigPoint, map_smul, map_sub, eval_genL, zpow_one, zpow_neg_one, smul_eq_mul]
    rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]; field_simp; apply Complex.ext <;> simp <;> ring
end OMA.S_mo_377202

namespace OMA.S_mo_377202

end OMA.S_mo_377202

namespace OMA.S_mo_377202
noncomputable def polyL (p : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ) : LRing := MvPolynomial.eval₂ ((algebraMap ℂ LRing).comp Complex.ofRealHom) varL p
end OMA.S_mo_377202

namespace OMA.S_mo_377202
theorem eval_polyL (z : Tor3) (p : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ) : evalT z (polyL p) = (MvPolynomial.eval (trigPoint z) p : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [polyL, evalT_single, monoT]
  | add p q hp hq => simpa [polyL, MvPolynomial.eval₂_add] using congrArg₂ (·+·) hp hq
  | mul_X p j hp => simpa [polyL, MvPolynomial.eval₂_mul, eval_varL] using congrArg₂ (·*·) hp (eval_varL z j)
end OMA.S_mo_377202

namespace OMA.S_mo_377202

end OMA.S_mo_377202

namespace OMA.S_mo_377202
theorem eval_sumT (z : Tor3) (p : LRing) (s : Finset ExpT) (hs : p.coeff.support ⊆ s) : evalT z p = sumT s p.coeff z := by
  classical
  change (∑ e ∈ p.coeff.support, p.coeff e * monoT e z) = _
  apply Finset.sum_subset hs
  intro e he hn
  simp [Finsupp.notMem_support_iff.mp hn]
end OMA.S_mo_377202

namespace OMA.S_mo_377202

end OMA.S_mo_377202

namespace OMA.S_mo_377202
end OMA.S_mo_377202

namespace OMA.S_mo_377202

end OMA.S_mo_377202

namespace OMA.S_mo_377202
end OMA.S_mo_377202

namespace OMA.S_mo_377202

end OMA.S_mo_377202

namespace OMA.S_mo_377202
end OMA.S_mo_377202

namespace OMA.S_mo_377202

end OMA.S_mo_377202

namespace OMA.S_mo_377202
theorem poly_sumT_pair (P : Fin 4 → MvPolynomial (Fin 3 ⊕ Fin 3) ℝ) (f : C(Tor3,SphereFour)) (hf : ∀ z i, (f z : Four) i = MvPolynomial.eval (trigPoint z) (P i)) : ∃ (s : Finset ExpT) (a b : ExpT → ℂ), (∀ e ∈ s, a e ≠ 0 ∨ b e ≠ 0) ∧ ∀ z, pairFour (sumT s a z) (sumT s b z) = (f z : Four) := by
  classical
  let A := polyL (P 0) + Complex.I • polyL (P 1)
  let B := polyL (P 2) + Complex.I • polyL (P 3)
  let s := A.coeff.support ∪ B.coeff.support
  refine ⟨s,A.coeff,B.coeff,?_,?_⟩
  · intro e he; simpa [s,Finsupp.mem_support_iff] using he
  · intro z
    rw [← eval_sumT z A s Finset.subset_union_left, ← eval_sumT z B s Finset.subset_union_right]
    apply WithLp.ofLp_injective
    funext i
    fin_cases i <;> simp [A,B,pairFour,eval_polyL, ← hf, Complex.I_mul_re, Complex.I_mul_im]
end OMA.S_mo_377202

namespace OMA.S_mo_377202
theorem nonempty_sumT_pair {s : Finset ExpT} {a b : ExpT → ℂ} {f : C(Tor3,SphereFour)} (hf : ∀ z, pairFour (sumT s a z) (sumT s b z) = (f z : Four)) : s.Nonempty := by
  by_contra h
  have hs := Finset.not_nonempty_iff_eq_empty.mp h
  have hz := pairFour_unit (hf (fun _ => 1))
  simp [hs,sumT] at hz
end OMA.S_mo_377202

namespace OMA.S_mo_377202

theorem endpoint_contraction (a b : ℂ) (m : ExpT) (hab : a ≠ 0 ∨ b ≠ 0) : ∃ (H : C(unitInterval × Tor3, Four)) (v : Four), (∀ p, H p ≠ 0) ∧ (∀ z, H (0,z) = pairFour (a * monoT m z) (b * monoT m z)) ∧ (∀ z, H (1,z) = v) := by
  let t : unitInterval × Tor3 → ℂ := fun p => ((p.1 : ℝ) : ℂ)
  have ht : Continuous t := by dsimp [t]; fun_prop
  let L (c d : ℂ) (p : unitInterval × Tor3) := (1 - t p) * (c * monoT m p.2) + t p * d
  have hmono : Continuous (fun p : unitInterval × Tor3 => monoT m p.2) := monoT_cont m |>.comp continuous_snd
  have hL (c d : ℂ) : Continuous (L c d) := by dsimp [L]; fun_prop
  have hpair (c d : ℂ) : Continuous (fun p => pairFour (L a c p) (L b d p)) := continuous_pairFour (hL a c) (hL b d)
  rcases hab with ha|hb
  · refine ⟨⟨_, hpair 0 1⟩, pairFour 0 1, ?_, ?_, ?_⟩
    · intro p; apply pairFour_ne_zero; by_cases h : t p = 1
      · right; simp [L,h]
      · left; simpa [L] using mul_ne_zero (sub_ne_zero.mpr (Ne.symm h)) (mul_ne_zero ha (monoT_ne m p.2))
    · intro z; simp [L,t]
    · intro z; simp [L,t]
  · refine ⟨⟨_, hpair 1 0⟩, pairFour 1 0, ?_, ?_, ?_⟩
    · intro p; apply pairFour_ne_zero; by_cases h : t p = 1
      · left; simp [L,h]
      · right; simpa [L] using mul_ne_zero (sub_ne_zero.mpr (Ne.symm h)) (mul_ne_zero hb (monoT_ne m p.2))
    · intro z; simp [L,t]
    · intro z; simp [L,t]

end OMA.S_mo_377202

namespace OMA.S_mo_377202
section
open OMA.S_mo_377202
theorem radial_homotopy_data (P : Fin 4 → MvPolynomial (Fin 3 ⊕ Fin 3) ℝ) (f : C(Tor3,SphereFour)) (hf : ∀ z i, (f z : Four) i = MvPolynomial.eval (trigPoint z) (P i)) : ∃ (a b : ℂ) (m : ExpT) (H : C(unitInterval × Tor3,Four)), (a ≠ 0 ∨ b ≠ 0) ∧ (∀ p, H p ≠ 0) ∧ (∀ z, H (0,z) = (f z : Four)) ∧ ∀ z, H (1,z) = pairFour (a * monoT m z) (b * monoT m z) := by
  obtain ⟨s,a,b,hc,hr⟩ := poly_sumT_pair P f hf
  obtain ⟨k,m,hm,hl⟩ := least_weight s (nonempty_sumT_pair hr)
  let w := fun e => (weightPoly e).eval k
  let H : C(unitInterval × Tor3,Four) := ⟨fun p => pairFour (familyComp s a w m p) (familyComp s b w m p), by apply continuous_pairFour <;> apply familyComp_cont⟩
  refine ⟨a m,b m,m,H,hc m hm, familyComp_ne s a b f hr k m hm hl (hc m hm),?_,?_⟩
  · intro z; simpa [H,familyComp,scaleSum,sumT] using hr z
  · intro z; simp [H,familyComp, scaleSum_zero s _ w m hm hl]
end
end OMA.S_mo_377202

namespace OMA.S_mo_377202

theorem null_from_radial_end (f : C(Tor3,SphereFour)) (H : C(unitInterval × Tor3,Four)) (hn : ∀ p, H p ≠ 0) (h0 : ∀ z, H (0,z) = (f z : Four)) (a b : ℂ) (m : ExpT) (hab : a ≠ 0 ∨ b ≠ 0) (h1 : ∀ z, H (1,z) = pairFour (a * monoT m z) (b * monoT m z)) : f.Nullhomotopic := by
  obtain ⟨J,v,jn,j0,j1⟩ := endpoint_contraction a b m hab
  let G := normalizedFamily H hn
  let K := normalizedFamily J jn
  let g : C(Tor3,SphereFour) := ⟨fun z => G (1,z), G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let c := K (1,(1:Tor3))
  have u : f.Homotopic g := ⟨{toContinuousMap := G, map_zero_left := normalizedFamily_initial H hn f h0, map_one_left := fun _ => rfl}⟩
  have w : g.Homotopic (ContinuousMap.const _ c) := by
    refine ⟨{toContinuousMap := K, map_zero_left := ?_, map_one_left := ?_}⟩
    · intro z; apply congrArg normalizeFour; apply Subtype.ext; exact (j0 z).trans (h1 z).symm
    · intro z; apply congrArg normalizeFour; apply Subtype.ext; exact (j1 z).trans (j1 1).symm
  exact ⟨c, u.trans w⟩

end OMA.S_mo_377202

open OMA.S_mo_377202

theorem OMA.solution : type_of% @OMA.S_mo_377202.main := by
  intro P f hf
  obtain ⟨a,b,m,H,hab,hn,h0,h1⟩ := radial_homotopy_data P f hf
  exact null_from_radial_end f H hn h0 a b m hab h1

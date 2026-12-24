import OMAStatements.S_mo_100972

/-!
Source: https://mathoverflow.net/questions/100972
Credit: @Cameron-Lyons (Codex)

The ordered Čech matrices and exterior spaces occur explicitly in
the statement. We prove the cutoff first for every finite-dimensional
weight sum governed by integral threshold tests, then specialize to
presentations and the subspace complex of a smooth fan.
-/

namespace OMA.S_mo_100972
noncomputable section
open scoped Classical
open Module
open scoped BigOperators DirectSum

variable {n : ℕ} {I : Type}
variable {k U V W : Type} [Field k] [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module k U] [Module k V] [Module k W]

theorem same_bin (D L x y : ℤ) (_hd : 0 < D) (hl : 0 < L)
    (h : x % D / L = y % D / L) :
    |x - y - D*(x/D - y/D)| < L := by
  have h₁ := Int.ediv_mul_le (x%D) hl.ne'
  have h₂ := Int.ediv_mul_le (y%D) hl.ne'
  have h₃ := Int.lt_ediv_add_one_mul_self (x%D) hl
  have h₄ := Int.lt_ediv_add_one_mul_self (y%D) hl
  rw [h] at h₁ h₃
  have e : x - y - D*(x/D - y/D) = x%D - y%D := by
    rw [Int.emod_def,Int.emod_def]
    ring
  rw [e,abs_lt]
  constructor <;> linarith

theorem simultaneous (w : Weight n) (M : ℕ) (hm : 0 < M) (L : ℤ) (hl : 0 < L) :
    ∃ (k : ℤ) (v : Weight n), 0 < k ∧ k ≤ (M:ℤ)^n ∧
      ∀ j, |k*w j - (M*L)*v j| < L := by
  let D : ℤ := M*L
  have hd : 0 < D := by unfold D; positivity
  let box : ℤ → Fin M := fun z => ⟨(z%D/L).toNat,by
    have h := Int.ediv_lt_of_lt_mul hl (show z%D < M*L from Int.emod_lt_of_pos _ hd)
    omega⟩
  let f : Fin (M^n+1) → Fin n → Fin M := fun i j => box ((i.val:ℤ) * w j)
  obtain ⟨x,y,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have h : ∃ i j, i < j ∧ f i = f j := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨_,_,h,e⟩
    · exact ⟨_,_,h,e.symm⟩
  obtain ⟨i,j,hij,he⟩ := h
  refine ⟨(j.val:ℤ) - i.val,fun t => ((j.val:ℤ)*w t)/D - ((i.val:ℤ)*w t)/D,
    by omega,?_,?_⟩
  · have hpow : ((M^n:ℕ):ℤ) = (M:ℤ)^n := by simp
    omega
  · intro t
    have eq := congrArg Fin.val (congrFun he.symm t)
    dsimp only [f,box] at eq
    rw [sub_mul]
    apply same_bin D L _ _ hd hl
    have pos : ∀ z : ℤ, 0 ≤ z%D/L := fun z =>
      Int.ediv_nonneg (Int.emod_nonneg _ hd.ne') hl.le
    have heq := congrArg (fun a : ℕ => (a:ℤ)) eq
    simpa only [Int.toNat_of_nonneg (pos _)] using heq

theorem dot_error (w v a : Weight n) (k D L : ℤ)
    (he : ∀ j, |k*w j - D*v j| < L) :
    |k*pairing a w - D*pairing a v| ≤ (∑ j, |a j|) * L := by
  unfold pairing
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [show k*(a j*w j)-D*(a j*v j) = a j*(k*w j - D*v j) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left (he j).le (abs_nonneg _)

theorem preserves (x v b k D t : ℤ) (hk : 0 < k) (hd : 0 < D) (ht : 0 ≤ t)
    (hb : 2*k*|b| < D) (he : 2*|k*x - D*v| < D) :
    b ≤ x + t*v ↔ b ≤ x := by
  have hl : -D < 2*(k*x-D*v) := by linarith [neg_le_abs (k*x-D*v)]
  have hu : 2*(k*x-D*v) < D := by linarith [le_abs_self (k*x-D*v)]
  have ub := mul_le_mul_of_nonneg_left (le_abs_self b) (show 0 ≤ 2*k by omega)
  have lb := mul_le_mul_of_nonneg_left (neg_le_abs b) (show 0 ≤ 2*k by omega)
  by_cases h : b ≤ x
  · have hv : 0 ≤ v := by
      by_contra! hv
      have hv' := mul_le_mul_of_nonneg_left (show v ≤ -1 by omega) hd.le
      have hx := mul_le_mul_of_nonneg_left h hk.le
      linarith
    exact iff_of_true (h.trans (le_add_of_nonneg_right (mul_nonneg ht hv))) h
  · have hv : v ≤ 0 := by
      by_contra! hv
      have hv' := mul_le_mul_of_nonneg_left (show 1 ≤ v by omega) hd.le
      have hx := mul_le_mul_of_nonneg_left (show x ≤ b by omega) hk.le
      linarith
    exact iff_of_false (fun h' => h (h'.trans
      (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht hv)))) h

theorem width_bound (M B : ℕ) (hm : 0 < M) (n : ℕ) :
    2*(M:ℤ)^n*B < M * width n M B := by
  have h₁ : (1:ℤ) ≤ M := by omega
  have h := pow_le_pow_right₀ h₁ (show n ≤ n-1+1 by omega)
  rw [pow_succ] at h
  have hk := mul_le_mul_of_nonneg_right h (show (0:ℤ) ≤ B by omega)
  unfold width
  linarith

theorem large_direction (a : I → Weight n) (b : I → ℤ) (M B : ℕ) (hm : 0 < M)
    (ha : ∀ i, 2*(∑ j, |a i j|) < M) (hb : ∀ i, |b i| ≤ B)
    (w : Weight n) (hw : w ∉ window n M B) :
    ∃ γ : ℕ → Weight n, Function.Injective γ ∧ ∀ t, pattern a b (γ t) = pattern a b w := by
  let L := width n M B
  have hl : 0 < L := by unfold L width; positivity
  let D : ℤ := M*L
  have hd : 0 < D := by unfold D; positivity
  have h : ∃ j, L ≤ |w j| := by
    by_contra! h
    apply hw
    apply Fintype.mem_piFinset.mpr
    intro j
    obtain ⟨hl',hu'⟩ := abs_lt.mp (h j)
    change w j ∈ Finset.Icc (1-L) (L-1)
    rw [Finset.mem_Icc]
    omega
  obtain ⟨j,hj⟩ := h
  obtain ⟨k,v,hk,hkp,he⟩ := simultaneous w M hm L hl
  have hv : v j ≠ 0 := by
    intro hv
    have e := he j
    rw [hv,mul_zero,sub_zero,abs_mul,abs_of_pos hk] at e
    have f := mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) (abs_nonneg (w j))
    linarith
  refine ⟨fun t j => w j+(t:ℤ)*v j,?_,?_⟩
  · intro p q e
    have ee : (p:ℤ)*v j = (q:ℤ)*v j := add_left_cancel (congrFun e j)
    exact Int.ofNat_inj.mp (mul_right_cancel₀ hv ee)
  · intro t
    funext i
    apply propext
    have hp : pairing (a i) (fun j => w j+(t:ℤ)*v j) =
        pairing (a i) w + (t:ℤ)*pairing (a i) v := by
      simp only [pairing,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    unfold pattern
    rw [hp]
    refine preserves _ _ _ k D _ hk hd (by positivity) ?_ ?_
    · apply lt_of_le_of_lt _ (width_bound M B hm n)
      exact mul_le_mul (by linarith) (hb i) (abs_nonneg _) (by positivity)
    · have e := dot_error w v (a i) k D L he
      have m := mul_lt_mul_of_pos_right (ha i) hl
      unfold D at *
      linarith

section Components
variable (K : Type) [Field K] (E : Weight n → Type)
    [∀ w, AddCommGroup (E w)] [∀ w, Module K (E w)]

theorem project_onto (s : Finset (Weight n)) : Function.Surjective (project K E s) := by
  intro u
  refine ⟨DirectSum.mk E s u,?_⟩
  funext w
  exact DirectSum.mk_apply_of_mem w.property

variable [∀ w, Module.Finite K (E w)] [Module.Finite K (⨁ w, E w)]

theorem finite_bound (s : Finset (Weight n)) :
    ∑ w ∈ s, finrank K (E w) ≤ finrank K (⨁ w, E w) := by
  have h := LinearMap.finrank_le_finrank_of_surjective (project_onto K E s)
  rw [Module.finrank_pi_fintype] at h
  rw [← Finset.sum_attach]
  exact h

theorem outside_zero (a : I → Weight n) (b : I → ℤ) (M B : ℕ) (hm : 0 < M)
    (ha : ∀ i, 2*(∑ j, |a i j|) < M) (hb : ∀ i, |b i| ≤ B)
    (f : (I → Prop) → ℕ) (hf : ∀ w, finrank K (E w) = f (pattern a b w)) :
    ∀ w, w ∉ window n M B → Subsingleton (E w) := by
  intro w hw
  obtain ⟨γ,hγ,hpat⟩ := large_direction a b M B hm ha hb w hw
  apply (Module.finrank_zero_iff (R:=K)).mp
  rw [hf]
  by_contra! h
  let d := finrank K (⨁ w, E w)
  have hsum := finite_bound K E ((Finset.range (d+1)).image γ)
  rw [Finset.sum_image hγ.injOn] at hsum
  have hlow : d+1 ≤ ∑ t ∈ Finset.range (d+1), finrank K (E (γ t)) := by
    calc
      d+1 = ∑ _i ∈ Finset.range (d+1), (1:ℕ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro t _
        rw [hf,hpat]
        omega
  exact Nat.not_succ_le_self d (hlow.trans hsum)

theorem cutoff (a : I → Weight n) (b : I → ℤ) (M B : ℕ) (hm : 0 < M)
    (ha : ∀ i, 2*(∑ j, |a i j|) < M) (hb : ∀ i, |b i| ≤ B)
    (f : (I → Prop) → ℕ) (hf : ∀ w, finrank K (E w) = f (pattern a b w)) :
    Function.Bijective (project K E (window n M B)) ∧
    finrank K (⨁ w, E w) = ∑ w ∈ window n M B, f (pattern a b w) := by
  have h : Function.Bijective (project K E (window n M B)) := by
    refine ⟨?_,project_onto K E _⟩
    intro x y he
    apply DirectSum.ext
    intro w
    by_cases hw : w ∈ window n M B
    · exact congrFun he ⟨w,hw⟩
    · exact (outside_zero K E a b M B hm ha hb f hf w hw).elim _ _
  refine ⟨h,?_⟩
  have e := (LinearEquiv.ofBijective _ h).finrank_eq
  rw [Module.finrank_pi_fintype] at e
  rw [e,← Finset.sum_attach (window n M B) (fun w => f (pattern a b w))]
  exact Finset.sum_congr rfl fun (w : ↥(window n M B)) _ => hf w.val
end Components

theorem dimension_image [FiniteDimensional k V] (S : Submodule k V) (g : V →ₗ[k] W) :
    finrank k (S.map g) + finrank k ↥(S ⊓ g.ker) = finrank k S := by
  have h := (g.comp S.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp] at h
  have e := (Submodule.equivMapOfInjective S.subtype S.subtype_injective
    (g.ker.comap S.subtype)).finrank_eq
  rw [Submodule.map_comap_subtype] at e
  rw [e] at h
  exact h

theorem dimension_step [FiniteDimensional k V] [FiniteDimensional k W]
    (P : Step k U V W) (h : boundaries P ≤ cycles P) :
    finrank k (Coh P) = byRanks P := by
  have e := dimension_image P.mid (P.afterRel.mkQ.comp P.leave)
  rw [Submodule.map_comp,LinearMap.ker_comp,Submodule.ker_mkQ] at e
  have f := dimension_image (P.mid.map P.leave) P.afterRel.mkQ
  rw [Submodule.ker_mkQ] at f
  have g := Submodule.finrank_sup_add_finrank_inf_eq (P.mid.map P.leave) P.afterRel
  have q := ((boundaries P).comap (cycles P).subtype).finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe h).finrank_eq] at q
  unfold byRanks Coh cycles boundaries at *
  omega

theorem finite_calculation [FiniteDimensional k V] [FiniteDimensional k W]
    (a : I → Weight n) (b : I → ℤ) (M B : ℕ) (hm : 0 < M)
    (ha : ∀ i, 2*(∑ j, |a i j|) < M) (hb : ∀ i, |b i| ≤ B)
    (P : (I → Prop) → Step k U V W)
    (hp : ∀ w, boundaries (P (pattern a b w)) ≤ cycles (P (pattern a b w)))
    [FiniteDimensional k (TotalCoh a b P)] :
    Function.Bijective (project k (fun w => Coh (P (pattern a b w))) (window n M B)) ∧
    finrank k (TotalCoh a b P) = ∑ w ∈ window n M B, byRanks (P (pattern a b w)) := by
  exact cutoff k (fun w => Coh (P (pattern a b w))) a b M B hm ha hb
    (fun p => byRanks (P p)) (fun w => dimension_step _ (hp w))

theorem crossed_sign (k : Type) [Field k] {r : ℕ} (i : Fin (r+2)) (j : Fin (r+1)) :
    (-1:k)^(i.val+j.val) + (-1:k)^((i.succAbove j).val+(j.predAbove i).val) = 0 := by
  rcases le_or_gt i j.castSucc with h|h
  · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_of_le_castSucc _ _ h,
      Fin.val_succ, Fin.coe_castPred, show j.val+1+i.val = (i.val+j.val)+1 by omega,
      pow_succ]
    ring
  · rw [Fin.succAbove_of_castSucc_lt _ _ h,Fin.predAbove_of_castSucc_lt _ _ h,
      Fin.val_castSucc,Fin.val_pred,show i.val+j.val = j.val+(i.val-1)+1 by omega,pow_succ]
    ring

theorem cech_square (k J V : Type) [Field k] [AddCommGroup V] [Module k V]
    (r : ℕ) (x : Strings J V r) :
    coboundary k J V (r+1) (coboundary k J V r x) = 0 := by
  funext c
  change (∑ i : Fin (r+2), (-1:k)^i.val • (∑ j : Fin (r+1), (-1:k)^j.val •
    x ((c ∘ i.succAbove) ∘ j.succAbove))) = 0
  let term := fun z : Fin (r+2) × Fin (r+1) =>
    (-1:k)^(z.1.val+z.2.val) • x ((c ∘ z.1.succAbove) ∘ z.2.succAbove)
  suffices e : ∑ z, term z = 0 by
    rw [Fintype.sum_prod_type] at e
    simpa only [term,Finset.smul_sum,smul_smul,pow_add] using e
  apply Finset.sum_involution (fun z _ => (z.1.succAbove z.2,z.2.predAbove z.1))
  · rintro ⟨i,j⟩ _
    have e : (c ∘ (i.succAbove j).succAbove) ∘ (j.predAbove i).succAbove =
        (c ∘ i.succAbove) ∘ j.succAbove := by
      funext t
      exact congrArg c (Fin.succAbove_succAbove_succAbove_predAbove i j t)
    simp only [term,e,← add_smul,crossed_sign,zero_smul]
  · rintro ⟨i,j⟩ _ _ e
    exact Fin.succAbove_ne i j (congrArg Prod.fst e)
  · rintro ⟨i,j⟩ _
    exact Prod.ext (Fin.succAbove_succAbove_predAbove i j)
      (Fin.predAbove_predAbove_succAbove i j)
  · exact fun _ _ => Finset.mem_univ _

theorem cech_complex {J : Type} (σ : J → Set I) (L : I → Submodule k V) (q : ℕ) :
    boundaries (cechStep σ L q) ≤ cycles (cechStep σ L q) := by
  simp only [boundaries,cycles,cechStep,bot_sup_eq]
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨⟨fun h => by omega,?_⟩,?_⟩
  · intro c i h
    change (∑ j : Fin (q+1), (-1:k)^j.val • x (c ∘ j.succAbove)) ∈ L i
    apply (L i).sum_mem
    intro j _
    exact (L i).smul_mem _ (hx.2 _ i (fun t => h (j.succAbove t)))
  · exact cech_square k J V q x

theorem ray_value (k : Type) [Field k] (a : I → Weight n) (p : ℕ) (w : Weight n) (i : I) :
    raySpace k a p (pattern (rayRow a) rayLevel w) i =
      if 0 ≤ pairing (a i) w then ⊤ else
      if pairing (a i) w = -1 then wedgeKernel k p (a i) else ⊥ := by
  by_cases h : 0 ≤ pairing (a i) w
  · simp [raySpace,pattern,rayLevel,rayRow,h]
  · have h' : -1 ≤ pairing (a i) w ↔ pairing (a i) w = -1 := by omega
    simp [raySpace,pattern,rayLevel,rayRow,h,h']

theorem smooth_fan (k : Type) [Field k] {J : Type} [Fintype J]
    (σ : J → Set I) (a : I → Weight n) (p q M : ℕ)
    (hm : 0 < M) (ha : ∀ i, 2*(∑ j, |a i j|) < M)
    [FiniteDimensional k (PolyCoh k σ a p q)] :
    Function.Bijective (project k (fun w => Coh (polyStep k σ a p q
      (pattern (rayRow a) rayLevel w))) (window n M 1)) ∧
    finrank k (PolyCoh k σ a p q) = ∑ w ∈ window n M 1,
      byRanks (polyStep k σ a p q (pattern (rayRow a) rayLevel w)) := by
  exact finite_calculation (rayRow a) rayLevel M 1 hm (fun i => ha i.1)
    (by rintro ⟨i,b⟩; cases b <;> norm_num [rayLevel])
    (polyStep k σ a p q) (fun _ => cech_complex ..)

theorem wedge_factor (k : Type) [Field k] (p : ℕ) (a : Weight n)
    (ha : ∃ j, (a j : k) ≠ 0) (x : LogVectors k n p) :
    x ∈ wedgeKernel k p a ↔ ∃ y : ExteriorAlgebra k (Fin n → k),
      x.val = ExteriorAlgebra.ι k (fun j => (a j:k)) * y := by
  obtain ⟨j,hj⟩ := ha
  let v := fun i => (a i : k)
  let f : Module.Dual k (Fin n → k) := (a j:k)⁻¹ • LinearMap.proj j
  have hf : f v = 1 := by
    change (a j:k)⁻¹ * (a j:k) = 1
    exact inv_mul_cancel₀ hj
  change ExteriorAlgebra.ι k v * x.val = 0 ↔ _
  constructor
  · intro h
    let D : ExteriorAlgebra k (Fin n → k) →ₗ[k] ExteriorAlgebra k (Fin n → k) :=
      CliffordAlgebra.contractLeft f
    refine ⟨D x.val,?_⟩
    have e : D (ExteriorAlgebra.ι k v * x.val) =
        f v • x.val - ExteriorAlgebra.ι k v * D x.val :=
      CliffordAlgebra.contractLeft_ι_mul f v x.val
    rw [h,map_zero,hf,one_smul] at e
    exact sub_eq_zero.mp e.symm
  · rintro ⟨y,hy⟩
    change x.val = ExteriorAlgebra.ι k v * y at hy
    rw [hy,← mul_assoc, ExteriorAlgebra.ι_sq_zero,zero_mul]

section SurfaceCase
variable {R : Type} [CommRing R] [IsDomain R]

theorem separate_factors (x y a b c : R) (hx : Prime x) (hy : Prime y)
    (hxy : ¬ x ∣ y) (hyx : ¬ y ∣ x) (h : y^2*a+x^2*c = x*y*b) :
    ∃ f g : R, a = x*f ∧ c = y*g ∧ b = y*f+x*g := by
  have hu : x ∣ y^2*a := ⟨y*b-x*c,by linear_combination h⟩
  have hv : y ∣ x^2*c := ⟨x*b-y*a,by linear_combination h⟩
  obtain ⟨f,rfl⟩ := (hx.dvd_or_dvd hu).resolve_left (fun z => hxy (hx.dvd_of_dvd_pow z))
  obtain ⟨g,rfl⟩ := (hy.dvd_or_dvd hv).resolve_left (fun z => hyx (hy.dvd_of_dvd_pow z))
  refine ⟨f,g,rfl,rfl,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero hx.ne_zero hy.ne_zero)
  linear_combination -h

theorem tangent_chart (x y : R) (hx : Prime x) (hy : Prime y)
    (hxy : ¬ x ∣ y) (hyx : ¬ y ∣ x) (a b c : R) :
    tangentEq x y a b c ↔ ∃ f g : R, a = x*f ∧ c = y*g ∧ 2*b = y*f+x*g := by
  unfold tangentEq
  constructor
  · intro h
    exact separate_factors x y a (2*b) c hx hy hxy hyx (by linear_combination h)
  · rintro ⟨f,g,rfl,rfl,h⟩
    linear_combination -x*y*h

theorem symmetric_relations (x y : R) (hx : Prime x) (hy : Prime y)
    (hxy : ¬ x ∣ y) (hyx : ¬ y ∣ x) (a b c : R) :
    a*x^2+b*x*y+c*y^2 = 0 ↔
      ∃ u v : R, a = y*u ∧ b = y*v-x*u ∧ c = -x*v := by
  constructor
  · intro h
    obtain ⟨f,g,e,r,t⟩ := separate_factors x y c (-b) a hx hy hxy hyx (by linear_combination h)
    exact ⟨g,-f,r,by linear_combination -t,by linear_combination e⟩
  · rintro ⟨u,v,rfl,rfl,rfl⟩
    ring
end SurfaceCase

theorem polyvector_cohomology :
    (∀ (k : Type) [Field k] {n : ℕ} {I J : Type} [Fintype J]
      (σ : J → Set I) (a : I → Weight n) (p q M : ℕ), 0 < M →
      (∀ i, 2*(∑ j, |a i j|) < M) → ∀ [FiniteDimensional k (PolyCoh k σ a p q)],
      Function.Bijective (project k (fun w => Coh (polyStep k σ a p q
        (pattern (rayRow a) rayLevel w))) (window n M 1)) ∧
      finrank k (PolyCoh k σ a p q) = ∑ w ∈ window n M 1,
        byRanks (polyStep k σ a p q (pattern (rayRow a) rayLevel w))) ∧
    (∀ (k : Type) [Field k] {n : ℕ} {I : Type} (a : I → Weight n)
      (p : ℕ) (w : Weight n) (i : I),
      raySpace k a p (pattern (rayRow a) rayLevel w) i =
        if 0 ≤ pairing (a i) w then ⊤ else
        if pairing (a i) w = -1 then wedgeKernel k p (a i) else ⊥) ∧
    (∀ (k : Type) [Field k] {n : ℕ} (p : ℕ) (a : Weight n), (∃ j, (a j : k) ≠ 0) →
      ∀ x : LogVectors k n p, x ∈ wedgeKernel k p a ↔
        ∃ y : ExteriorAlgebra k (Fin n → k),
        x.val = ExteriorAlgebra.ι k (fun j => (a j:k)) * y) ∧
    (∀ (k J V : Type) [Field k] [AddCommGroup V] [Module k V] (r : ℕ) (x : Strings J V r),
      coboundary k J V (r+1) (coboundary k J V r x) = 0) ∧
    (∀ {n : ℕ} {I : Type} (a : I → Weight n) (b : I → ℤ) (M B : ℕ), 0 < M →
      (∀ i, 2*(∑ j, |a i j|) < M) → (∀ i, |b i| ≤ B) →
      ∀ w : Weight n, w ∉ window n M B → ∃ γ : ℕ → Weight n,
        Function.Injective γ ∧ ∀ t, pattern a b (γ t) = pattern a b w) ∧
    (∀ {n : ℕ} {I k U V W : Type} [Field k] [AddCommGroup U] [AddCommGroup V]
      [AddCommGroup W] [Module k U] [Module k V] [Module k W]
      [FiniteDimensional k V] [FiniteDimensional k W]
      (a : I → Weight n) (b : I → ℤ) (M B : ℕ), 0 < M →
      (∀ i, 2*(∑ j, |a i j|) < M) → (∀ i, |b i| ≤ B) →
      ∀ P : (I → Prop) → Step k U V W,
      (∀ w, boundaries (P (pattern a b w)) ≤ cycles (P (pattern a b w))) →
      ∀ [FiniteDimensional k (TotalCoh a b P)],
      Function.Bijective (project k (fun w => Coh (P (pattern a b w))) (window n M B)) ∧
      finrank k (TotalCoh a b P) = ∑ w ∈ window n M B, byRanks (P (pattern a b w))) ∧
    ∀ {R : Type} [CommRing R] [IsDomain R] (x y : R), Prime x → Prime y →
      (¬ x ∣ y) → (¬ y ∣ x) → ∀ a b c : R,
      (tangentEq x y a b c ↔ ∃ f g : R, a = x*f ∧ c = y*g ∧ 2*b = y*f+x*g) ∧
      (a*x^2+b*x*y+c*y^2 = 0 ↔ ∃ u v : R, a = y*u ∧ b = y*v-x*u ∧ c = -x*v) := by
  refine ⟨?_,?_,?_,@cech_square,@large_direction,@finite_calculation,?_⟩
  · intro K _ n I J _ σ a p q M hm ha _
    exact smooth_fan K σ a p q M hm ha
  · intro K _ n I a p w i
    exact ray_value K a p w i
  · intro K _ n p a ha x
    exact wedge_factor K p a ha x
  · intro R _ _ x y hx hy hxy hyx a b c
    exact ⟨tangent_chart x y hx hy hxy hyx a b c,symmetric_relations x y hx hy hxy hyx a b c⟩

end
end OMA.S_mo_100972

open OMA.S_mo_100972

theorem OMA.solution : type_of% @OMA.S_mo_100972.main := by
  exact polyvector_cohomology

import OMAStatements.S_mo_488068

namespace FPA488068
open OMA.S_mo_488068
open Set MeasureTheory Filter
open scoped Topology

private noncomputable def emb : C(ℝ,ℝ) →L[ℝ] E :=
  ContinuousLinearMap.compLeftContinuous ℝ ℝ Complex.ofRealCLM

private lemma denseTest (g : C(ℝ,ℝ)) (hg : Function.Injective g)
    {T U : Op} (h : ∀ n : ℕ, T (emb (g^n)) = U (emb (g^n))) : T = U := by
  let A := Algebra.adjoin ℝ ({g} : Set C(ℝ,ℝ))
  have sep : A.SeparatesPoints := by
    intro x y hn
    exact ⟨g,⟨g,Algebra.subset_adjoin (by simp),rfl⟩,hg.ne hn⟩
  have hd : Dense (A : Set C(ℝ,ℝ)) := by
    intro f
    apply (mem_closure_iff_nhds_basis (nhds_basis_uniformity
      (Metric.uniformity_basis_dist (α := ℝ)).compactConvergenceUniformity)).mpr
    rintro ⟨K,ε⟩ ⟨hK,hε⟩
    obtain ⟨u,hu,ha⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints sep f hK hε
    exact ⟨u,hu,fun x hx => by change dist (u x) (f x) < ε; simpa only [Real.dist_eq,Real.norm_eq_abs] using ha x hx⟩
  let t := (T.restrictScalars ℝ).comp emb
  let u := (U.restrictScalars ℝ).comp emb
  have eqr (f : C(ℝ,ℝ)) : t f = u f := by
    apply Set.EqOn.closure (s := (A : Set C(ℝ,ℝ))) _ t.continuous u.continuous (hd f)
    intro v hv
    change v ∈ (Algebra.adjoin ℝ {g}).toSubmodule at hv
    rw [Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure] at hv
    have inclusion : Submodule.span ℝ (Submonoid.powers g : Set _) ≤ (t-u).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨n,rfl⟩
      exact sub_eq_zero.mpr (h n)
    exact sub_eq_zero.mp (inclusion hv)
  ext1 f
  let a := (ContinuousLinearMap.compLeftContinuous ℝ ℝ Complex.reCLM) f
  let b := (ContinuousLinearMap.compLeftContinuous ℝ ℝ Complex.imCLM) f
  have he : f = emb a + Complex.I • emb b := by
    ext1 x
    change f x = ((f x).re : ℂ) + Complex.I * (↑(f x).im : ℂ)
    rw [mul_comm, Complex.re_add_im]
  rw [he,map_add,map_add,map_smul,map_smul]
  exact congrArg₂ (· + ·) (eqr a) (congrArg (Complex.I • ·) (eqr b))

private noncomputable def J : Op where
  toFun f := ⟨fun x => ∫ t in 0..x, f t, by apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (f := fun (_ t : ℝ) => f t) _ continuous_id; exact f.continuous.comp continuous_snd⟩
  map_add' f g := by
    ext x
    exact intervalIntegral.integral_add (f.continuous.intervalIntegrable ..) (g.continuous.intervalIntegrable ..)
  map_smul' c f := by
    ext x
    exact intervalIntegral.integral_smul c _
  cont := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact intervalIntegral.continuous_parametric_primitive_of_continuous continuous_eval

private noncomputable def con : Op :=
  (ContinuousMap.evalCLM ℂ (0:ℝ)).smulRight (1:E)

private lemma point (T : Op) (h : invariant T) (f : E) (s x : ℝ) :
    T (shift s f) x = T f (x+s) := by
  exact congrArg (fun A : Op => A f x) (h s)

private lemma eig (T : Op) (h : invariant T) (f : E) (a : ℝ → ℂ)
    (hs : ∀ s, shift s f = a s • f) (hf : ∀ x, a x = f x) :
    T f = (T f 0) • f := by
  ext1 x
  have he := point T h f x 0
  rw [hs,map_smul,zero_add] at he
  change a x * (T f 0) = T f x at he
  change T f x = (T f 0) * f x
  rw [← he,hf,mul_comm]

private lemma constEig (T : Op) (h : invariant T) : T 1 = (T 1 0) • (1:E) :=
  eig T h _ (fun _ => 1) (fun s => by simp; rfl) (fun _ => rfl)

private noncomputable def ex : C(ℝ,ℝ) := ⟨Real.exp,Real.continuous_exp⟩

private lemma exEig (T : Op) (h : invariant T) (n : ℕ) :
    T (emb (ex^n)) = (T (emb (ex^n)) 0) • emb (ex^n) := by
  apply eig T h _ (fun x => ((Real.exp x)^n : ℝ)) _ (fun _ => rfl)
  intro s
  ext1 x
  change (((Real.exp (x+s))^n : ℝ) : ℂ) = _ * _
  rw [Real.exp_add,mul_pow,Complex.ofReal_mul,mul_comm]
  rfl

private lemma commute (T U : Op) (ht : invariant T) (hu : invariant U) : T.comp U = U.comp T := by
  apply denseTest ex Real.exp_injective
  intro n
  change T (U _) = U (T _)
  rw [exEig U hu n,map_smul,exEig T ht n,map_smul,smul_comm,← exEig U hu n]

private lemma invComp (T U : Op) (ht : invariant T) (hu : invariant U) : invariant (T.comp U) := by
  intro s
  rw [ContinuousLinearMap.comp_assoc,hu,← ContinuousLinearMap.comp_assoc,ht,ContinuousLinearMap.comp_assoc]

private lemma mass (T U : Op) (hu : invariant U) :
    T.comp U 1 0 = U 1 0 * T 1 0 := by
  change T (U 1) 0 = _
  conv_lhs => rw [constEig U hu,map_smul]
  rfl

private lemma shiftJ (f : E) (s : ℝ) :
    shift s (J f) = J (shift s f) + (J f s) • (1:E) := by
  ext1 x
  change (∫ t in 0..x+s, f t) = (∫ t in 0..x, f (t+s)) + _ * 1
  rw [intervalIntegral.integral_comp_add_right,zero_add,mul_one]
  rw [add_comm (∫ t in s..x+s, f t)]
  exact (intervalIntegral.integral_add_adjacent_intervals (f.continuous.intervalIntegrable 0 s (μ := volume))
    (f.continuous.intervalIntegrable s (x+s) (μ := volume))).symm

private lemma invJ (T : Op) (h : invariant T) (z : T 1 = 0) : invariant (T.comp J) := by
  intro s
  ext1 f
  change T (J (shift s f)) = shift s (T (J f))
  rw [← show T (shift s (J f)) = shift s (T (J f)) from congrArg (fun A : Op => A (J f)) (h s),
    shiftJ,map_add,map_smul,z]
  change _ = _ + (J f s) • (0:E)
  ext1 x
  change _ = _ + (J f s) * (0:ℂ)
  ring

end FPA488068

namespace FPA488068
open OMA.S_mo_488068
open Set MeasureTheory

private lemma jex (n : ℕ) (hn : n ≠ 0) :
    J (emb (ex^n)) = ((n:ℂ)⁻¹) • (emb (ex^n) - 1) := by
  ext1 x
  change (∫ t in 0..x, (((Real.exp t)^n : ℝ) : ℂ)) = _ * ((((Real.exp x)^n : ℝ) : ℂ)-1)
  simp_rw [Complex.ofReal_pow,Complex.ofReal_exp,← Complex.exp_nat_mul]
  rw [integral_exp_mul_complex (by exact_mod_cast hn)]
  simp [div_eq_inv_mul]

private lemma jone (x : ℝ) : J 1 x = (x:ℂ) := by
  change (∫ _ in 0..x, (1:ℂ)) = _
  simp [Complex.real_smul]

private lemma constComm (T : Op) (ht : invariant T) (f : E) :
    ∃ c : ℂ, T (J f) = J (T f) + c • (1:E) := by
  let D := T.comp J - J.comp T
  have hd : D = con.comp D := by
    apply denseTest ex Real.exp_injective
    intro n
    have hc : ∃ c : ℂ, D (emb (ex^n)) = c • (1:E) := by
      by_cases hn : n = 0
      · subst n
        have e : emb (ex^0) = 1 := by ext1 x; simp [emb]
        rw [e]
        use T (J 1) 0
        ext1 x
        have hx := point T ht (J 1) x 0
        have tr : shift x (J 1) = J 1 + (x:ℂ) • (1:E) := by
          ext1 y
          change J 1 (y+x) = J 1 y + (x:ℂ)*1
          simp [jone]
        rw [tr,map_add,map_smul,zero_add] at hx
        change T (J 1) x - J (T 1) x = _ * 1
        rw [← hx,constEig T ht,map_smul]
        change T (J 1) 0 + (x:ℂ) * (T 1 0 * 1) - T 1 0 * J 1 x = _
        rw [jone]
        ring
      · let a := T (emb (ex^n)) 0
        let m := T 1 0
        have e : T (emb (ex^n)) = a • emb (ex^n) := exEig T ht n
        have em : T 1 = m • (1:E) := constEig T ht
        use (n:ℂ)⁻¹*(a-m)
        change T (J _) - J (T _) = _
        rw [e,map_smul,jex n hn,map_smul,map_sub,e,em]
        ext1 x
        change _ * (a * _ - m*1) - a * (_ * (_ - 1)) = _ * 1
        ring
    obtain ⟨c,hc⟩ := hc
    change D _ = con (D _)
    rw [hc]
    ext1 x
    change c*1 = (c*1)*1
    ring
  use D f 0
  have hh := congrArg (fun A : Op => A f) hd
  change T (J f) - J (T f) = D f 0 • (1:E) at hh
  exact (sub_eq_iff_eq_add.mp hh).trans (add_comm ..)

private noncomputable def V : ℕ → Submodule ℂ E
  | 0 => ⊥
  | n+1 => (V n).map J.toLinearMap ⊔ Submodule.span ℂ {1}

private lemma memV (n : ℕ) (f : E) : f ∈ V (n+1) ↔
    ∃ g ∈ V n, ∃ c : ℂ, f = J g + c • (1:E) := by
  change _ ∈ _ ⊔ _ ↔ _
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨u,⟨g,hg,rfl⟩,v,hv,rfl⟩
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
    exact ⟨g,hg,c,rfl⟩
  · rintro ⟨g,hg,c,rfl⟩
    exact ⟨_,⟨g,hg,rfl⟩,_,Submodule.smul_mem _ _ (Submodule.subset_span (by simp)),rfl⟩

private lemma vmono : Monotone V := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    intro f hf
    obtain ⟨g,hg,c,rfl⟩ := (memV n _).mp hf
    exact (memV _ _).mpr ⟨g,ih hg,c,rfl⟩

private noncomputable def monoP (n : ℕ) : E := emb ((ContinuousMap.id ℝ)^n)

private lemma jmon (n : ℕ) : J (monoP n) = ((n+1:ℂ)⁻¹) • monoP (n+1) := by
  ext1 x
  change (∫ t in 0..x, ((t^n : ℝ) : ℂ)) = _ * ((x^(n+1) : ℝ) : ℂ)
  rw [intervalIntegral.integral_ofReal,integral_pow]
  simp [div_eq_inv_mul]

private lemma powerOne : monoP 0 = 1 := by ext1 x; change ((x^0 : ℝ) : ℂ) = 1; simp

private lemma polydef : polys = Submodule.span ℂ (Set.range monoP) := by
  apply congrArg (Submodule.span ℂ)
  apply congrArg Set.range
  funext n
  ext1 x
  exact (Complex.ofReal_pow x n).symm

private lemma jpoly (f : E) (hf : f ∈ polys) : J f ∈ polys := by
  rw [polydef] at hf ⊢
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨n,rfl⟩ := hf
    rw [jmon]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)
  | zero => simp
  | add f g hf hg ih jh => simpa using Submodule.add_mem _ ih jh
  | smul c f hf ih => simpa using Submodule.smul_mem _ c ih

private lemma vnpoly (n : ℕ) : V n ≤ polys := by
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    intro f hf
    obtain ⟨g,hg,c,rfl⟩ := (memV _ _).mp hf
    apply Submodule.add_mem _ (jpoly g (ih hg))
    apply Submodule.smul_mem
    rw [← powerOne,polydef]
    exact Submodule.subset_span ⟨_,rfl⟩

private lemma monoIn (n : ℕ) : monoP n ∈ V (n+1) := by
  induction n with
  | zero =>
    rw [powerOne]
    exact (memV _ _).mpr ⟨0,Submodule.zero_mem _,1,by simp⟩
  | succ n ih =>
    apply (memV _ _).mpr
    refine ⟨(n+1:ℂ) • monoP n,Submodule.smul_mem _ _ ih,0,?_⟩
    rw [map_smul,jmon,smul_smul,mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n)]
    ext1 x
    change _ = (1:ℂ) * _ + 0 * 1
    ring

private lemma polyV (f : E) (hf : f ∈ polys) : ∃ n, f ∈ V n := by
  rw [polydef] at hf
  induction hf using Submodule.span_induction with
  | mem f hf => obtain ⟨n,rfl⟩ := hf; exact ⟨_,monoIn n⟩
  | zero => exact ⟨0,Submodule.zero_mem _⟩
  | add f g hf hg ih jh =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨m,hm⟩ := jh
    exact ⟨max n m,Submodule.add_mem _ (vmono (le_max_left ..) hn) (vmono (le_max_right ..) hm)⟩
  | smul c f hf ih => obtain ⟨n,hn⟩ := ih; exact ⟨n,Submodule.smul_mem _ c hn⟩

end FPA488068

namespace FPA488068
open OMA.S_mo_488068 Set

private noncomputable def up (T : Op) : ℕ → Op
  | 0 => T
  | n+1 => (up T n).comp J

private lemma upMono (T : Op) (n m : ℕ) :
    up T n (monoP m) = 0 ↔ T (monoP (m+n)) = 0 := by
  induction n generalizing m with
  | zero => simp [up]
  | succ n ih =>
    change up T n (J (monoP m)) = 0 ↔ _
    rw [jmon,map_smul]
    have hn : (m+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have cancel (v : E) : (m+1:ℂ)⁻¹ • v = 0 ↔ v = 0 := by
      constructor
      · intro h
        ext1 x
        exact (mul_eq_zero.mp (congrArg (fun q : E => q x) h)).resolve_left (inv_ne_zero hn)
      · rintro rfl
        ext1 x
        change _ * (0:ℂ) = 0
        ring
    rw [cancel,ih]
    rw [show m+1+n = m+(n+1) by omega]

private lemma peel (T : Op) (ht : stage T) : ∃ (S : Op) (k : ℕ),
    invariant S ∧ S 1 0 ≠ 0 ∧ ∀ f ∈ T.ker, S f ∈ V k := by
  classical
  have hex : ∃ n, up T n 1 ≠ 0 := by
    by_contra! h
    apply ht.1
    apply denseTest (ContinuousMap.id ℝ) (fun _ _ h => h)
    intro n
    have he := (upMono T n 0).mp (by rw [powerOne]; exact h n)
    simpa [monoP] using he
  let k := Nat.find hex
  have prop (j : ℕ) (hj : j ≤ k) :
      invariant (up T j) ∧ ∀ f ∈ T.ker, up T j f ∈ V j := by
    induction j with
    | zero =>
      exact ⟨ht.2,fun _ hf => hf⟩
    | succ j ih =>
      obtain ⟨hin,hm⟩ := ih (by omega)
      have hz : up T j 1 = 0 := by
        by_contra h
        have := Nat.find_min' hex h
        change k ≤ j at this
        omega
      refine ⟨invJ _ hin hz,fun f hf => ?_⟩
      obtain ⟨c,hc⟩ := constComm _ hin f
      exact (memV _ _).mpr ⟨_,hm f hf,c,hc⟩
  obtain ⟨hi,hm⟩ := prop k le_rfl
  refine ⟨up T k,k,hi,?_,hm⟩
  intro h
  apply Nat.find_spec hex
  rw [constEig _ hi,h]
  ext1 x
  change (0:ℂ)*1 = 0
  ring

private lemma lowers (U : Op) (hi : invariant U) (hz : U 1 = 0) (n : ℕ) :
    ∀ f ∈ V (n+1), U f ∈ V n := by
  induction n with
  | zero =>
    intro f hf
    obtain ⟨g,hg,c,rfl⟩ := (memV _ _).mp hf
    change g = 0 at hg
    subst g
    change U _ = 0
    simp only [map_zero,zero_add,map_smul,hz]
    ext1 x
    change c*0 = (0:ℂ)
    ring
  | succ n ih =>
    intro f hf
    obtain ⟨g,hg,c,rfl⟩ := (memV _ _).mp hf
    obtain ⟨d,hd⟩ := constComm _ hi g
    apply (memV _ _).mpr
    refine ⟨U g,ih g hg,d,?_⟩
    rw [map_add,map_smul,hz,hd]
    ext1 x
    change _ + c * (0:ℂ) = _
    ring

private noncomputable def residual (S : Op) : Op :=
  ContinuousLinearMap.id ℂ E - (S 1 0)⁻¹ • S

private lemma invRes (S : Op) (hi : invariant S) : invariant (residual S) := by
  intro s
  ext1 f
  change shift s f - (S 1 0)⁻¹ • S (shift s f) = shift s (f - (S 1 0)⁻¹ • S f)
  rw [map_sub,map_smul,show S (shift s f) = shift s (S f) from congrArg (fun A : Op => A f) (hi s)]

private lemma resOne (S : Op) (hi : invariant S) (hm : S 1 0 ≠ 0) : residual S 1 = 0 := by
  change 1 - (S 1 0)⁻¹ • S 1 = 0
  have h := congrArg (fun v : E => (S 1 0)⁻¹ • v) (constEig S hi)
  change (S 1 0)⁻¹ • S 1 = (S 1 0)⁻¹ • (S 1 0 • (1:E)) at h
  rw [h,smul_smul,inv_mul_cancel₀ hm,one_smul,sub_self]

private noncomputable def iter (U : Op) : ℕ → Op
  | 0 => ContinuousLinearMap.id ℂ E
  | n+1 => (iter U n).comp U

private lemma killV (U : Op) (hi : invariant U) (hz : U 1 = 0) (n : ℕ) :
    ∀ f ∈ V n, iter U n f = 0 := by
  induction n with
  | zero => exact fun _ hf => hf
  | succ n ih => exact fun f hf => ih _ (lowers U hi hz n f hf)

private lemma iterInv (U : Op) (hi : invariant U) (n : ℕ) : invariant (iter U n) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => exact invComp _ _ ih hi

private lemma itFix (U : Op) (f : E) (h : U f = f) (n : ℕ) : iter U n f = f := by
  induction n with
  | zero => rfl
  | succ n ih => change iter U n (U f) = f; rw [h,ih]

private lemma kerDis (S : Op) (hi : invariant S) (hm : S 1 0 ≠ 0) (f : E)
    (hp : f ∈ polys) (hf : S f = 0) : f = 0 := by
  obtain ⟨n,hn⟩ := polyV f hp
  have hfix : residual S f = f := by
    change f - (S 1 0)⁻¹ • S f = f
    rw [hf]
    ext1 x
    change f x - _ * 0 = f x
    ring
  exact (itFix _ _ hfix n).symm.trans (killV _ (invRes S hi) (resOne S hi hm) n _ hn)

end FPA488068

namespace FPA488068
open OMA.S_mo_488068 Set

private noncomputable def Q : Submodule ℂ E where
  carrier := {f | ∃ S : Op, invariant S ∧ S 1 0 ≠ 0 ∧ S f = 0}
  zero_mem' := ⟨ContinuousLinearMap.id ℂ E, fun _ => rfl, one_ne_zero, rfl⟩
  add_mem' := by
    rintro f g ⟨T,ht,mt,hf⟩ ⟨S,hs,ms,hg⟩
    refine ⟨T.comp S,invComp _ _ ht hs,by rw [mass _ _ hs]; exact mul_ne_zero ms mt,?_⟩
    rw [map_add]
    have he := congrArg (fun A : Op => A f) (commute T S ht hs)
    change T (S f) = S (T f) at he
    change T (S f) + T (S g) = 0
    rw [he,hf,hg,map_zero,map_zero,zero_add]
  smul_mem' := by
    rintro c f ⟨T,ht,mt,hf⟩
    refine ⟨T,ht,mt,?_⟩
    rw [map_smul,hf]
    ext1 x
    change c * 0 = (0:ℂ)
    ring

private lemma disQP : Disjoint Q polys := by
  apply Submodule.disjoint_def.mpr
  rintro f ⟨S,hs,ms,hf⟩ hp
  exact kerDis S hs ms f hp hf

private lemma tailPoly (U : Op) (hi : invariant U) (hz : U 1 = 0) (n : ℕ) :
    ∀ f : E, f-U f ∈ polys → f-iter U n f ∈ polys := by
  induction n with
  | zero => intro f _; exact (sub_self f).symm ▸ polys.zero_mem
  | succ n ih =>
    intro f hf
    have hU (g : E) (hg : g ∈ polys) : U g ∈ polys := by
      obtain ⟨d,hd⟩ := polyV _ hg
      exact vnpoly d (lowers U hi hz d g (vmono (Nat.le_succ _) hd))
    have he := hU (f-U f) hf
    rw [map_sub] at he
    have hj := polys.add_mem hf (ih (U f) he)
    change f - iter U n (U f) ∈ polys
    convert hj using 1 <;> abel

private lemma stagePart (T : Op) (ht : stage T) :
    ∃ R : Op, ∀ f ∈ T.ker, R f ∈ Q ∧ f - R f ∈ polys := by
  obtain ⟨S,k,hi,hm,hs⟩ := peel T ht
  let U := residual S
  have hu := invRes S hi
  have hz := resOne S hi hm
  refine ⟨iter U k,fun f hf => ⟨?_,?_⟩⟩
  · refine ⟨S,hi,hm,?_⟩
    have he := congrArg (fun A : Op => A f) (commute S (iter U k) hi (iterInv U hu k))
    exact he.trans (killV U hu hz k (S f) (hs f hf))
  · apply tailPoly U hu hz k
    change f - (f - (S 1 0)⁻¹ • S f) ∈ polys
    rw [sub_sub_cancel]
    exact polys.smul_mem _ (vnpoly _ (hs f hf))

private lemma projection : ∃ P : E →ₗ[ℂ] E,
    (∀ f, P f = 0 ↔ f ∈ polys) ∧ ∀ T : Op, stage T →
      ∃ R : Op, ∀ f ∈ T.ker, P f = R f := by
  obtain ⟨M,hQ,hM⟩ := disQP.exists_isCompl
  let P := M.projection polys hM
  have hk (f : E) : P f = 0 ↔ f ∈ polys := Submodule.projection_apply_eq_zero_iff hM
  refine ⟨P,hk,fun T ht => ?_⟩
  obtain ⟨R,hr⟩ := stagePart _ ht
  refine ⟨R,fun f hf => ?_⟩
  obtain ⟨hq,hp⟩ := hr f hf
  have hzero := (hk _).mpr hp
  rw [map_sub,sub_eq_zero] at hzero
  exact hzero.trans (Submodule.projection_apply_of_mem_left hM (hQ hq))

end FPA488068

namespace FPA488068
open OMA.S_mo_488068 Set

private lemma closedPoly : @IsClosed MP limitTopology {f : MP | f.val ∈ polys} := by
  obtain ⟨P,hk,hr⟩ := projection
  letI : TopologicalSpace MP := limitTopology
  constructor
  apply isOpen_iff_forall_mem_open.mpr
  intro f hf
  change f.val ∉ polys at hf
  have hx : ∃ x : ℝ, P f.val x ≠ 0 := by
    by_contra! h
    exact hf ((hk _).mp (ContinuousMap.ext h))
  obtain ⟨x,hx⟩ := hx
  let l := (ContinuousMap.evalCLM ℂ x).toLinearMap.comp (P.comp MP.subtype)
  let p : Seminorm ℂ MP := (normSeminorm ℂ ℂ).comp l
  have hpos : 0 < p f := norm_pos_iff.mpr hx
  have ha : admissible p := by
    intro T ht
    obtain ⟨R,hR⟩ := hr T ht
    have e (g : T.ker) : p (intoMP ht g) = ‖R g.val x‖ :=
      congrArg (fun v : E => ‖v x‖) (hR g g.property)
    simp_rw [e]
    exact (((ContinuousMap.evalCLM ℂ x).continuous.comp R.continuous).comp continuous_subtype_val).norm
  refine ⟨{g : MP | p (g-f) < p f},?_,?_,?_⟩
  · intro g hg hpoly
    change g.val ∈ polys at hpoly
    have hg0 : l g = 0 := by
      change P g.val x = 0
      rw [(hk _).mpr hpoly]
      rfl
    change ‖l (g-f)‖ < ‖l f‖ at hg
    rw [l.map_sub g f,hg0,zero_sub,norm_neg] at hg
    exact (lt_irrefl _ hg)
  · exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨p,f,p f,ha,hpos,rfl⟩
  · change p (f-f) < p f
    rw [sub_self f,map_zero p]
    exact hpos

end FPA488068

theorem OMA.solution : type_of% @OMA.S_mo_488068.main := by
  exact FPA488068.closedPoly

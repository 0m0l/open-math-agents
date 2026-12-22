import OMAStatements.S_mo_154486
import Mathlib
noncomputable section
namespace HomoclinicTorus
open OMA.S_mo_154486 Set Filter MeasureTheory Function
open scoped Topology
def s : ℝ := (1-Real.sqrt 5)/2
def u : ℝ := (1+Real.sqrt 5)/2
def a : ℝ := 1/Real.sqrt 5
theorem sqrt_bounds : 2<Real.sqrt 5 ∧ Real.sqrt 5<3 := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have nn := Real.sqrt_nonneg (5:ℝ)
  constructor <;> nlinarith
theorem scalar_facts : s^2=s+1 ∧ u^2=u+1 ∧ -1<s ∧ s<0 ∧ 1<u ∧ s≠u ∧ 0<a ∧ a<1 ∧ u*a=s*a+1 := by
  obtain ⟨hl,hh⟩ := sqrt_bounds
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have nz : Real.sqrt 5 ≠ 0 := by linarith
  dsimp [s,u,a]; refine ⟨by nlinarith,by nlinarith,by linarith,by linarith,by linarith,by linarith,by positivity,?_,?_⟩
  · exact (div_lt_one (by linarith)).mpr (by linarith)
  · field_simp [nz]; ring

theorem splitting : uniformSplitting := by
  let L : Plane →L[ℝ] Plane := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (ContinuousLinearMap.fst ℝ ℝ ℝ+ContinuousLinearMap.snd ℝ ℝ ℝ)
  obtain ⟨sp,up,sm,sn,ul,ne,_,_,_⟩ := scalar_facts
  refine ⟨L,s,u,abs_lt.mpr ⟨sm,by linarith⟩,by rwa [abs_of_pos (by linarith : 0<u)],ne,?_,?_,?_,?_⟩
  · intro x; exact L.hasFDerivAt
  · apply Prod.ext
    · change s=s*1; ring
    · change 1+s=s*s; nlinarith
  · apply Prod.ext
    · change u=u*1; ring
    · change 1+u=u*u; nlinarith
  · rintro ⟨x,y⟩
    refine ⟨(u*x-y)/(u-s),(y-s*x)/(u-s),?_⟩
    have d : u-s ≠ 0 := sub_ne_zero.mpr ne.symm
    apply Prod.ext <;> dsimp <;> field_simp [d] <;> ring

theorem lifts (x : Plane) : F (wrap x)=wrap (A x) ∧ G (wrap x)=wrap (B x) := by
  simp [F,G,wrap,A,B,QuotientAddGroup.mk_add,QuotientAddGroup.mk_sub]
theorem inverses : LeftInverse G F ∧ RightInverse G F := by
  constructor <;> rintro ⟨x,y⟩ <;> simp [F,G]
theorem zeroF : F 0=0 := by simp [F]
def mode (t k : ℝ) : Tor := wrap (k*a,k*(t*a))
theorem Fmode (t k : ℝ) (h : t^2=t+1) : F (mode t k)=mode t (k*t) := by
  rw [mode,(lifts _).1]
  apply congrArg wrap
  apply Prod.ext
  · change k*(t*a)=k*t*a; ring
  · change k*a+k*(t*a)=k*t*(t*a); linear_combination -k*a*h
theorem middle : mode u 1=mode s 1 := by
  have h := scalar_facts.2.2.2.2.2.2.2.2
  simp [mode,wrap,h]
theorem nonzero : mode s 1≠0 := by
  intro h
  have z : ((a:ℝ):UnitAddCircle)=0 := by simpa [mode,wrap] using congrArg Prod.fst h
  have ha := scalar_facts.2.2.2.2.2.2
  have aa := (AddCircle.coe_eq_zero_iff_of_mem_Ico (p:=(1:ℝ)) (show a∈Ico 0 1 from ⟨ha.1.le,ha.2.1⟩)).mp z
  exact ha.1.ne' aa

def o : ℤ → Tor
  | .ofNat n => mode s (s^n)
  | .negSucc n => mode u (u⁻¹^(n+1))
theorem forward (n : ℕ) : o n=mode s (s^n) := rfl
theorem backward (n : ℕ) : o (-(n:ℤ))=mode u (u⁻¹^n) := by
  cases n with
  | zero => simpa [o] using middle.symm
  | succ n => rfl
theorem moves (z : ℤ) : F (o z)=o (z+1) := by
  obtain ⟨sp,up,_,_,hu,_,_,_,_⟩ := scalar_facts
  have un : u≠0 := by linarith
  cases z with
  | ofNat n =>
    change F (mode s (s^n))=mode s (s^(n+1))
    rw [Fmode _ _ sp,pow_succ]
  | negSucc n =>
    cases n with
    | zero =>
      change F (mode u (u⁻¹^1))=mode s (s^0)
      rw [Fmode _ _ up,pow_one,inv_mul_cancel₀ un,pow_zero,middle]
    | succ n =>
      change F (mode u (u⁻¹^(n+1+1)))=mode u (u⁻¹^(n+1))
      rw [Fmode _ _ up,pow_succ (u⁻¹) (n+1),mul_assoc,inv_mul_cancel₀ un,mul_one]
theorem mode_limit (t : ℝ) : Tendsto (mode t) (𝓝 0) (𝓝 0) := by
  have cnt : Continuous (mode t) := by
    apply Continuous.prodMk
    · exact (AddCircle.continuous_mk' 1).comp (continuous_id.mul continuous_const)
    · exact (AddCircle.continuous_mk' 1).comp (continuous_id.mul continuous_const)
  have h : mode t 0=0 := by simp [mode,wrap]
  rw [← h]; exact cnt.continuousAt
theorem limits : Tendsto (fun n : ℕ => o n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => o (-(n:ℤ))) atTop (𝓝 0) := by
  obtain ⟨_,_,lo,hi,hu,_,_,_,_⟩ := scalar_facts
  constructor
  · exact (mode_limit s).comp (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (abs_lt.mpr ⟨lo,by linarith⟩))
  · simp only [backward]
    apply (mode_limit u).comp
    apply tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    exact inv_lt_one_of_one_lt₀ hu
end HomoclinicTorus
end

noncomputable section
namespace HomoclinicTorus
open OMA.S_mo_154486 Set Filter MeasureTheory Function
open scoped Topology
theorem iterates (i : ℤ) (n : ℕ) : F^[n] (o i)=o (i+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',ih,moves]
    congr 1; push_cast; ring

theorem positive_inj : Injective (fun n : ℕ => o n) := by
  obtain ⟨_,_,lo,hi,_,_,ha,_,_⟩ := scalar_facts
  have sp : 0 < |s| := abs_pos.mpr hi.ne
  have su : |s| < 1 := abs_lt.mpr ⟨lo,by linarith⟩
  have half : a ≤ 1/2 := by
    obtain ⟨l,_⟩ := sqrt_bounds
    dsimp [a]; apply (div_le_iff₀ (by linarith)).mpr; linarith
  have norm_fst (n : ℕ) : ‖(o n).1‖=|s|^n*a := by
    change ‖((s^n*a:ℝ):UnitAddCircle)‖=_
    rw [(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr,abs_mul,abs_pow,abs_of_pos ha]
    rw [abs_mul,abs_pow,abs_of_pos ha,abs_of_pos (by norm_num : (0:ℝ)<1)]
    exact (mul_le_of_le_one_left ha.le (pow_le_one₀ sp.le su.le)).trans half
  intro i j h
  have e := congrArg (fun z : Tor => ‖z.1‖) h
  change ‖(o (i:ℤ)).1‖=‖(o (j:ℤ)).1‖ at e
  rw [norm_fst,norm_fst] at e
  exact (pow_right_strictAnti₀ sp su).injective (mul_right_cancel₀ ha.ne' e)

theorem orbit_inj : Injective o := by
  intro i j he
  let N := (-i).toNat+(-j).toNat
  have hi : 0 ≤ i+N := by dsimp [N]; omega
  have hj : 0 ≤ j+N := by dsimp [N]; omega
  have eq := congrArg (F^[N]) he
  rw [iterates,iterates] at eq
  have zz : (i+N).toNat=(j+N).toNat := positive_inj (by
    simp only [Int.toNat_of_nonneg hi,Int.toNat_of_nonneg hj]; exact eq)
  omega
theorem not_zero (i : ℤ) : o i≠0 := by
  intro eq
  have same : o (i+1)=o i := by rw [← moves,eq,zeroF]
  have := orbit_inj same; omega

def K : Set Tor := insert 0 (range o)
theorem compact_K : IsCompact K := by
  have set_eq : K=insert 0 (range (fun n : ℕ => o n)) ∪ insert 0 (range (fun n : ℕ => o (-(n:ℤ)))) := by
    ext x; constructor
    · rintro (rfl|⟨z,rfl⟩)
      · exact Or.inl (Or.inl rfl)
      · cases z with
        | ofNat n => exact Or.inl (Or.inr ⟨n,rfl⟩)
        | negSucc n => exact Or.inr (Or.inr ⟨n+1,rfl⟩)
    · rintro ((rfl|⟨n,rfl⟩)|(rfl|⟨n,rfl⟩))
      · exact Or.inl rfl
      · exact Or.inr ⟨_,rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨_,rfl⟩
  rw [set_eq]
  exact limits.1.isCompact_insert_range.union limits.2.isCompact_insert_range
theorem invariant_K : F '' K=K := by
  ext x; constructor
  · rintro ⟨y,(rfl|⟨n,rfl⟩),rfl⟩
    · exact Or.inl zeroF
    · exact Or.inr ⟨n+1,(moves n).symm⟩
  · rintro (rfl|⟨n,rfl⟩)
    · exact ⟨0,Or.inl rfl,zeroF⟩
    · exact ⟨o (n-1),Or.inr ⟨_,rfl⟩,by simp [moves]⟩

theorem f_cont : Continuous F := continuous_snd.prodMk (continuous_fst.add continuous_snd)
theorem invariant_probs : {μ : Measure Tor | supportedInvariant K μ} = {Measure.dirac 0} := by
  ext μ; constructor
  · rintro ⟨pr,hp,hK⟩
    letI := pr
    have single (i : ℤ) : ∀ᵐ x ∂μ, x≠o i := by
      filter_upwards [hp.conservative.ae_mem_imp_frequently_image_mem
        ((measurableSet_singleton (o i)).nullMeasurableSet)] with x hx
      rintro rfl
      obtain ⟨m,hm,ret⟩ := frequently_atTop.mp (hx (mem_singleton _)) 1
      change F^[m] (o i)=o i at ret
      rw [iterates] at ret
      have := orbit_inj ret; omega
    have ae_eq : (id : Tor → Tor) =ᵐ[μ] (fun _ => 0) := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hK, ae_all_iff.mpr single] with x hx hall
      have mem : x∈K := by simpa using hx
      rcases mem with e|⟨j,rfl⟩
      · exact e
      · exact False.elim (hall j rfl)
    change μ=Measure.dirac 0
    simpa [Measure.map_const] using Measure.map_congr ae_eq
  · rintro rfl
    refine ⟨inferInstance,⟨f_cont.measurable,?_⟩,?_⟩
    · simp [Measure.map_dirac,zeroF]
    · simp [K]

theorem result : uniformSplitting ∧
    (∀ x : Plane, F (wrap x)=wrap (A x) ∧ G (wrap x)=wrap (B x)) ∧
    Function.LeftInverse G F ∧ Function.RightInverse G F ∧
    ∃ (p : ℤ → Tor) (S : Set Tor),
      Function.Injective p ∧ (∀ n, p n ≠ 0 ∧ F (p n)=p (n+1)) ∧
      Tendsto (fun n : ℕ => p n) atTop (𝓝 0) ∧ Tendsto (fun n : ℕ => p (-(n:ℤ))) atTop (𝓝 0) ∧
      S=insert 0 (range p) ∧ IsCompact S ∧ S.Countable ∧ S.Infinite ∧ F '' S=S ∧
      {μ : Measure Tor | supportedInvariant S μ} = {Measure.dirac 0} :=
  ⟨splitting,lifts,inverses.1,inverses.2,o,K,orbit_inj,fun n => ⟨not_zero n,moves n⟩,
    limits.1,limits.2,rfl,compact_K,(countable_range o).insert _,
    (infinite_range_of_injective orbit_inj).mono (subset_insert _ _),invariant_K,invariant_probs⟩
end HomoclinicTorus
end

theorem OMA.solution : type_of% @OMA.S_mo_154486.main := HomoclinicTorus.result

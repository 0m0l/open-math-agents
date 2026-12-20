import OMAStatements.S_mo_444232
import Mathlib

-- Problem: mo-444232
-- Upstream: https://mathoverflow.net/questions/444232
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_444232
open OMA.S_mo_444232 Real Set Filter
open scoped Topology
noncomputable section

abbrev E := ℝ × ℝ × ℝ × ℝ
def P (a b : ℝ) : E := (cos a, sin a, cos b, sin b)

lemma memP (a b : ℝ) : P a b ∈ Torus2 :=
  ⟨cos_sq_add_sin_sq a, cos_sq_add_sin_sq b⟩

lemma actP (t a b : ℝ) :
    kroneckerAct t (P a b) = P (a+t) (b+√2*t) := by
  simp [P, kroneckerAct, cos_add, sin_add, add_comm, mul_comm]

def Z (x y : ℝ) : ℂ := ↑x + ↑y * Complex.I

lemma polar (x y : ℝ) :
    ‖Z x y‖ * cos (Z x y).arg = x ∧ ‖Z x y‖ * sin (Z x y).arg = y := by
  rw [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  simp [Z]

lemma normZ (x y : ℝ) : ‖Z x y‖ ^ 2 = x^2+y^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Z, pow_two]

lemma unitArg {x y : ℝ} (h : x^2+y^2=1) :
    cos (Z x y).arg = x ∧ sin (Z x y).arg = y := by
  have hn : ‖Z x y‖ = 1 := by nlinarith [normZ x y, norm_nonneg (Z x y)]
  simpa [hn] using polar x y

lemma rep {p : E} (h : p ∈ Torus2) :
    ∃ a b, |b| ≤ π ∧ P a b = p := by
  refine ⟨(Z p.1 p.2.1).arg, (Z p.2.2.1 p.2.2.2).arg, abs_le.mpr
    ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, ?_⟩
  exact Prod.ext (unitArg h.1).1 (Prod.ext (unitArg h.1).2
    (Prod.ext (unitArg h.2).1 (unitArg h.2).2))

def L := AddSubgroup.closure ({√2 * (2*π), 2*π} : Set ℝ)

lemma denseL : Dense (L : Set ℝ) := by
  apply dense_addSubgroupClosure_pair_iff.mpr
  rw [mul_div_cancel_right₀ _ (by positivity : 2*π ≠ 0)]
  exact irrational_sqrt_two

lemma hit {a b c d : ℝ} (h : (d-√2*c)-(b-√2*a) ∈ L) :
    P c d ∈ Orbit kroneckerAct (P a b) := by
  obtain ⟨m,n,e⟩ := AddSubgroup.mem_closure_pair.mp h
  simp only [zsmul_eq_mul] at e
  refine ⟨c-a+m*(2*π), ?_⟩
  rw [actP, show a+(c-a+m*(2*π)) = c+m*(2*π) by ring,
    show b+√2*(c-a+m*(2*π)) = d+↑(-n)*(2*π) by push_cast; linarith]
  simp only [P, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

lemma period {a b : ℝ} (hc : cos a = cos b) (hs : sin a = sin b) :
    ∃ n : ℤ, ↑n*(2*π) = a-b := by
  apply (cos_eq_one_iff _).mp
  rw [cos_sub, hc, hs, ← sq, ← sq, cos_sq_add_sin_sq]



lemma angle {x y : ℝ → ℝ}
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt x t ∧ ContinuousAt y t ∧ x t^2+y t^2=1)
    (hz : Z (x 0) (y 0) ∈ Complex.slitPlane) :
    ∃ a : ℝ → ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt a t ∧ cos (a t) = x t ∧ sin (a t) = y t := by
  have hc : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt (fun s => Z (x s) (y s)) t := by
    filter_upwards [h] with t ht
    exact (Complex.continuous_ofReal.continuousAt.comp ht.1).add
      ((Complex.continuous_ofReal.continuousAt.comp ht.2.1).mul continuousAt_const)
  refine ⟨fun s => (Z (x s) (y s)).arg, ?_⟩
  filter_upwards [h, hc, hc.self_of_nhds.eventually
    (Complex.isOpen_slitPlane.eventually_mem hz)] with t ht ct zt
  exact ⟨(Complex.continuousAt_arg zt).comp (f := fun s => Z (x s) (y s)) ct, unitArg ht.2.2⟩

lemma chart {x y : ℝ → ℝ}
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt x t ∧ ContinuousAt y t ∧ x t^2+y t^2=1) :
    ∃ a : ℝ → ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt a t ∧ cos (a t) = x t ∧ sin (a t) = y t := by
  by_cases hz : Z (x 0) (y 0) ∈ Complex.slitPlane
  · exact angle h hz
  have hn : Z (-x 0) (-y 0) ∈ Complex.slitPlane := by
    simp [Complex.slitPlane, Z] at hz ⊢
    have := h.self_of_nhds.2.2
    left
    nlinarith [hz.1, hz.2]
  obtain ⟨a,ha⟩ := angle (x := fun t => -x t) (y := fun t => -y t)
    (h.mono fun t ht => ⟨ht.1.neg, ht.2.1.neg, by simpa using ht.2.2⟩) hn
  refine ⟨fun t => a t + π, ?_⟩
  filter_upwards [ha] with t ht
  exact ⟨ht.1.add continuousAt_const, by simp [ht.2.1, ht.2.2]⟩

lemma repeatVal {g : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hg : ContinuousOn g (Icc 0 r)) :
    ∃ t ∈ Icc 0 r, t ≠ 0 ∧ g t - g 0 ∈ L := by
  rcases lt_trichotomy (g r - g 0) 0 with h|h|h
  · obtain ⟨z,hz,h₁,h₂⟩ := denseL.exists_between h
    obtain ⟨t,ht,e⟩ := intermediate_value_Icc' hr.le hg
      (show z + g 0 ∈ Icc (g r) (g 0) from ⟨by linarith, by linarith⟩)
    exact ⟨t,ht,by rintro rfl; linarith, by rw [e, add_sub_cancel_right]; exact hz⟩
  · exact ⟨r,right_mem_Icc.mpr hr.le,hr.ne',h.symm ▸ L.zero_mem⟩
  · obtain ⟨z,hz,h₁,h₂⟩ := denseL.exists_between h
    obtain ⟨t,ht,e⟩ := intermediate_value_Icc hr.le hg
      (show z + g 0 ∈ Icc (g 0) (g r) from ⟨by linarith, by linarith⟩)
    exact ⟨t,ht,by rintro rfl; linarith, by rw [e, add_sub_cancel_right]; exact hz⟩


lemma collision (m : ℕ) (hm : 1 ≤ m) (f : (Fin m → ℝ) → E)
    (hf : ContinuousOn f (OpenDisk m)) (hu : ∀ v ∈ OpenDisk m, f v ∈ Torus2)
    (hi : InjOn f (OpenDisk m)) :
    ∃ v ∈ OpenDisk m, ∃ w ∈ OpenDisk m, f v ≠ f w ∧ f w ∈ Orbit kroneckerAct (f v) := by
  let v : ℝ → Fin m → ℝ := fun t _ => t
  let F := fun t => f (v t)
  have ho : IsOpen (OpenDisk m) := by
    unfold OpenDisk
    exact isOpen_lt (by fun_prop) continuous_const
  have cv : Continuous v := by unfold v; fun_prop
  have hv : ∀ᶠ t in 𝓝 (0 : ℝ), v t ∈ OpenDisk m :=
    cv.continuousAt.eventually (ho.eventually_mem (by simp [OpenDisk,v]))
  have hF : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt F t ∧ F t ∈ Torus2 :=
    hv.mono fun t ht => ⟨(hf.continuousAt (ho.mem_nhds ht)).comp cv.continuousAt, hu _ ht⟩
  obtain ⟨a,ha⟩ := chart (x := fun t => (F t).1) (y := fun t => (F t).2.1)
    (hF.mono fun _ h => ⟨h.1.fst, h.1.snd.fst, h.2.1⟩)
  obtain ⟨b,hb⟩ := chart (x := fun t => (F t).2.2.1) (y := fun t => (F t).2.2.2)
    (hF.mono fun _ h => ⟨h.1.snd.snd.fst, h.1.snd.snd.snd, h.2.2⟩)
  let g := fun t => b t - √2 * a t
  have H : ∀ᶠ t in 𝓝 (0 : ℝ), v t ∈ OpenDisk m ∧ ContinuousAt g t ∧ P (a t) (b t) = F t := by
    filter_upwards [hv,ha,hb] with t ht A B
    exact ⟨ht,B.1.sub (continuousAt_const.mul A.1),
      Prod.ext A.2.1 (Prod.ext A.2.2 (Prod.ext B.2.1 B.2.2))⟩
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp H
  have sub : Icc 0 (ε/2) ⊆ Metric.ball (0 : ℝ) ε := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2]
  obtain ⟨t,ht,hn,hl⟩ := repeatVal (g := g) (half_pos he)
    (fun s hs => (hε (sub hs)).2.1.continuousWithinAt)
  have A := H.self_of_nhds
  have B := hε (sub ht)
  refine ⟨v 0,A.1,v t,B.1,fun e => hn (congrFun (hi B.1 A.1 e.symm) ⟨0,hm⟩),?_⟩
  change F t ∈ Orbit kroneckerAct (F 0)
  rw [← A.2.2, ← B.2.2]
  exact hit hl

lemma noFinite {X : Set E} {p : E} (hp : p ∈ Torus2)
    (ho : IsOpen X) (hx : p ∈ X) {N : ℕ} (q : Fin N → E)
    (hq : ∀ i, q i ∈ Torus2)
    (hc : ∀ x ∈ X ∩ Torus2, ∃ i, x ∈ Orbit kroneckerAct (q i)) : False := by
  obtain ⟨a,b,_,rfl⟩ := rep hp
  choose c d hd using fun i => rep (hq i)
  let G : Fin N × ℤ × ℤ → ℝ := fun u =>
    d u.1 + √2 * (a-c u.1 + u.2.1*(2*π)) - u.2.2*(2*π)
  have op : IsOpen (P a ⁻¹' X) := ho.preimage (by unfold P; fun_prop)
  obtain ⟨y,hy,hn⟩ := ((countable_range G).dense_compl ℝ).inter_open_nonempty
    _ op ⟨b,hx⟩
  obtain ⟨i,t,e⟩ := hc (P a y) ⟨hy,memP _ _⟩
  rw [← (hd i).2,actP] at e
  obtain ⟨m,hm⟩ := period (a := c i+t) (b := a)
    (congrArg Prod.fst e) (congrArg (fun z => z.2.1) e)
  obtain ⟨n,hn'⟩ := period (a := d i+√2*t) (b := y)
    (congrArg (fun z => z.2.2.1) e) (congrArg (fun z => z.2.2.2) e)
  apply hn
  refine ⟨(i,m,n),?_⟩
  change d i + √2 * (a-c i + ↑m*(2*π)) - ↑n*(2*π) = y
  rw [hm, hn']
  ring


lemma forget {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : ℝ → V → V} {X U : Set V} {m : ℕ}
    (h : CoveredByRestrictedEmbeddings A X U m) : CoveredBySmoothFamilies A X U m := by
  obtain ⟨N,d,f,hd,hf,hc⟩ := h
  exact ⟨N,d,f,hd,fun i => (hf i).1,hc⟩

lemma finiteCover {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : ℝ → V → V} {X U : Set V} {m : ℕ} (hm : m < 1)
    (h : CoveredBySmoothFamilies A X U m) :
    ∃ (N : ℕ) (q : Fin N → V), (∀ i, q i ∈ X) ∧ ∀ x ∈ U ∩ X, ∃ i, x ∈ Orbit A (q i) := by
  obtain ⟨N,d,f,hd,hf,hc⟩ := h
  refine ⟨N,fun i => f i 0,fun i => (hf i).2 _ (by simp [OpenDisk]),?_⟩
  intro x hx
  obtain ⟨i,v,_,hv⟩ := hc x hx
  have e : v = 0 := by
    funext j
    have := hd i
    have := j.isLt
    omega
  rw [e] at hv
  exact ⟨i,hv⟩

lemma lowerT {p : E} (hp : p ∈ Torus2) (m : ℕ) (hm : m < 1)
    (U : Set E) (ho : IsOpen U) (hu : p ∈ U) :
    ¬ CoveredBySmoothFamilies kroneckerAct Torus2 U m := by
  intro h
  obtain ⟨_,q,hq,hc⟩ := finiteCover hm h
  exact noFinite hp ho hu q hq hc

lemma smoothT (p : E) (hp : p ∈ Torus2) : HasSmoothModality kroneckerAct Torus2 p 1 := by
  refine ⟨⟨univ,isOpen_univ,mem_univ _,1,fun _ => 1,
    fun _ v => P 0 (v 0),fun _ => le_rfl,fun _ =>
      ⟨ContDiff.contDiffOn (by unfold P; fun_prop),fun _ _ => memP _ _⟩,?_⟩,lowerT hp⟩
  intro x hx
  obtain ⟨a,b,_,rfl⟩ := rep hx.2
  obtain ⟨z,hz,h₁,h₂⟩ := denseL.exists_between
    (show b-√2*a-1 < b-√2*a by linarith)
  refine ⟨0,fun _ => b-√2*a-z,?_,hit ?_⟩
  · simp [OpenDisk]
    rw [abs_lt]; constructor <;> linarith
  · change b-√2*a-(b-√2*a-z-√2*0) ∈ L
    ring_nf
    exact hz

lemma restrictedT (p : E) (hp : p ∈ Torus2) (m : ℕ) :
    ¬ HasRestrictedModality kroneckerAct Torus2 p m := by
  rintro ⟨⟨U,ho,hu,N,d,f,_,hf,hc⟩,_⟩
  apply lowerT hp 0 (by decide) U ho hu
  refine ⟨N,d,f,?_,fun i => (hf i).1,hc⟩
  intro i
  by_contra! h
  have H := hf i
  have inj : InjOn (f i) (OpenDisk (d i)) := by
    intro x hx y hy e
    exact congrArg Subtype.val (H.2.1.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) e)
  obtain ⟨v,hv,w,hw,hn,hor⟩ := collision _ h _ H.1.1.continuousOn H.1.2 inj
  exact hn (H.2.2 _ (H.1.2 v hv) v hv w hw ⟨0,by simp [kroneckerAct]⟩ hor)

def R (p : ℝ × ℝ) := p.1^2+p.2^2

lemma invR (t : ℝ) (p : ℝ × ℝ) : R (rotAct t p) = R p := by
  unfold R rotAct
  dsimp
  linear_combination (p.1^2+p.2^2) * (cos_sq_add_sin_sq t)

lemma lowerR (p : ℝ × ℝ) (m : ℕ) (hm : m < 1)
    (U : Set (ℝ × ℝ)) (ho : IsOpen U) (hu : p ∈ U) :
    ¬ CoveredBySmoothFamilies rotAct univ U m := by
  intro h
  obtain ⟨N,q,_,hc⟩ := finiteCover hm h
  let G := fun i => √(R (q i) - p.2^2)
  have op : IsOpen ((fun x => (x,p.2)) ⁻¹' U) := ho.preimage (by fun_prop)
  obtain ⟨x,hx,hn⟩ := (((countable_range G).union
    (countable_range (fun i => -G i))).dense_compl ℝ).inter_open_nonempty _ op ⟨p.1,hu⟩
  obtain ⟨i,t,e⟩ := hc (x,p.2) ⟨hx,mem_univ _⟩
  have H := invR t (q i)
  rw [e] at H
  have ge : G i = |x| := by
    unfold G
    rw [← H, show R (x,p.2) - p.2^2 = x^2 by simp [R], sqrt_sq_eq_abs]
  apply hn
  rcases le_total 0 x with hx'|hx'
  · exact Or.inl ⟨i,ge.trans (abs_of_nonneg hx')⟩
  · exact Or.inr ⟨i,by change -G i = x; rw [ge,abs_of_nonpos hx',neg_neg]⟩


def ray (k : ℝ) (n : ℕ) (v : Fin n → ℝ) : ℝ × ℝ :=
  if n = 0 then 0 else (k * (1 + ∑ i, v i),0)

lemma rayOne (k : ℝ) (v : Fin 1 → ℝ) : ray k 1 v = (k*(1+v 0),0) := by
  simp [ray]

lemma rayEmb (k : ℝ) (hk : 0 < k) (n : ℕ) (hn : n ≤ 1) :
    IsRestrictedOrbitEmbedding rotAct univ n (ray k n) := by
  have sm : ContDiff ℝ (⊤ : ℕ∞) (ray k n) := by
    unfold ray
    by_cases h : n = 0 <;> simp only [h, if_true, if_false] <;> fun_prop
  refine ⟨⟨sm.contDiffOn,fun _ _ => mem_univ _⟩,?_,?_⟩
  · have eq : (fun p : ℝ × ℝ => fun _ : Fin n => p.1 / k - 1) ∘
        (fun v : OpenDisk n => ray k n v.val) = @Subtype.val _ (OpenDisk n) := by
      funext v i
      have en : n = 1 := by have := i.isLt; omega
      subst n
      simp [rayOne, Fin.eq_zero i, hk.ne']
    apply Topology.IsEmbedding.of_comp (g := fun p : ℝ × ℝ => fun _ : Fin n => p.1 / k - 1)
      (sm.continuous.comp continuous_subtype_val) (by fun_prop)
    exact (show Topology.IsEmbedding ((fun p : ℝ × ℝ => fun _ : Fin n => p.1 / k - 1) ∘ (fun v : OpenDisk n => ray k n v.val)) by rw [eq]; exact Topology.IsEmbedding.subtypeVal)
  · rintro x _ v hv w hw ⟨s,hs⟩ ⟨t,ht⟩
    have e : R (ray k n v) = R (ray k n w) := by
      rw [← hs, ← ht, invR, invR]
    interval_cases n
    · simp [ray]
    · simp only [rayOne, R, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        add_zero] at e
      simp [OpenDisk, abs_lt] at hv hw
      rw [rayOne,rayOne]
      have h₁ := mul_pos hk (show 0 < 1+v 0 by linarith [hv.1])
      have h₂ := mul_pos hk (show 0 < 1+w 0 by linarith [hw.1])
      exact Prod.ext (by dsimp; nlinarith) rfl

lemma upperR (p : ℝ × ℝ) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ CoveredByRestrictedEmbeddings rotAct univ U 1 := by
  let k := ‖Z p.1 p.2‖ + 1
  have hk : 0 < k := by unfold k; positivity
  refine ⟨{x | ‖Z x.1 x.2‖ < k},isOpen_lt (by unfold Z; fun_prop) continuous_const,
    show ‖Z p.1 p.2‖ < k by unfold k; linarith,2,fun i => i.val,
    fun i => ray k i.val,fun i => by change i.val ≤ 1; omega,fun i => rayEmb k hk _ (by change i.val ≤ 1; omega),?_⟩
  intro x hx
  let r := ‖Z x.1 x.2‖
  have hr : r < k := hx.1
  have hor : rotAct (Z x.1 x.2).arg (r,0) = x := by
    simp [rotAct,r,Z]
  rcases (norm_nonneg (Z x.1 x.2)).eq_or_lt with h|h
  · refine ⟨0,0,by simp [OpenDisk],(Z x.1 x.2).arg,?_⟩
    change 0 = r at h
    rw [← h] at hor
    exact hor
  · refine ⟨1,fun _ => r/k-1,?_,(Z x.1 x.2).arg,?_⟩
    · change (fun _ : Fin 1 => r/k-1) ∈ OpenDisk 1
      have h₁ := div_pos (show 0 < r from h) hk
      have h₂ := (div_lt_one hk).mpr hr
      simp [OpenDisk,abs_lt]
      constructor <;> linarith
    · change rotAct _ (ray k 1 (fun _ => r/k-1)) = x
      rw [rayOne,show k * (1+(r/k-1)) = r by field_simp; ring]
      exact hor


lemma modalitiesR (p : ℝ × ℝ) : HasSmoothModality rotAct univ p 1 ∧
    HasRestrictedModality rotAct univ p 1 := by
  obtain ⟨U,ho,hu,h⟩ := upperR p
  exact ⟨⟨⟨U,ho,hu,forget h⟩,lowerR p⟩,
    ⟨U,ho,hu,h⟩,fun m hm V hv hp hc => lowerR p m hm V hv hp (forget hc)⟩

end
end OMA.Aux_mo_444232

open OMA.S_mo_444232 OMA.Aux_mo_444232 Real

theorem OMA.solution : type_of% @OMA.S_mo_444232.main := by
  refine ⟨⟨?_,?_,?_,?_⟩,smoothT,collision,restrictedT,?_,?_,?_,modalitiesR⟩
  · unfold kroneckerAct
    fun_prop
  · intro p
    simp [kroneckerAct]
  · intro s t p
    ext <;> simp [kroneckerAct,mul_add,cos_add,sin_add] <;> ring
  · intro t p hp
    obtain ⟨a,b,_,rfl⟩ := rep hp
    rw [actP]
    exact memP _ _
  · unfold rotAct
    fun_prop
  · intro p
    simp [rotAct]
  · intro s t p
    ext <;> simp [rotAct,cos_add,sin_add] <;> ring


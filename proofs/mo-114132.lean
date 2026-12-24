import OMAStatements.S_mo_114132

/-!
Source: https://mathoverflow.net/questions/114132
Credit: @Cameron-Lyons (Codex)

Choose coefficients of a diagonal plane equation independent over
the field of definition. Differentiating each coefficient in turn
gives the tangent directions proving smoothness of the pullback.
The derivation extension argument below reuses the cited LTS Wiki
entry, with the original source linked at the point of use.

To bound gonality, trace the differentials of the smooth diagonal
plane curve along any proposed small pencil on the pullback. We prove
holomorphy, invariance under scaling, independence of local ordering,
removal at ramified values and vanishing on the sphere. Interpolation
then forces each projected inverse branch to be stationary. Even when
images coincide, identical germs contribute with positive multiplicity.
A countable dense subset would already account for all the plane
ratios. This contradicts surjectivity onto the diagonal curve.
-/

namespace OMA.S_mo_114132
noncomputable section
open Set Filter Topology
open scoped Classical

def fermat (m : ℕ) (a z : Three) : ℂ := ∑ i, a i * z i ^ m

def gradient (m : ℕ) (a z : Three) : Three := fun i => a i * z i ^ (m-1)

def transverse (m : ℕ) (a z v : Three) : Prop :=
  (∑ i, a i * ((m:ℂ)*z i ^ (m-1) * v i)) ≠ 0

namespace Equations
open MvPolynomial
variable {n : ℕ} {K : Type} [Field K] [Algebra K ℂ] (S : Equations n K)

def members (m : ℕ) (a : Three) : Set (Ambient n) :=
  {x ∈ S.cone | fermat m a (xyz x) = 0}

def smoothMember (m : ℕ) (a : Three) : Prop :=
  (∀ i, a i ≠ 0) ∧ (S.members m a).Nonempty ∧
  ∀ x ∈ S.members m a, ∃ v ∈ S.tangent x, transverse m a (xyz x) (xyz v)

end Equations

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/85ad5ef064f680d956f8441ec44650301c93ee15/proofs/Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.lean#L1152-L1190 (via LTS Wiki)
section
open KaehlerDifferential MvPolynomial
open scoped Classical TensorProduct IntermediateField.algebraAdjoinAdjoin
private theorem extend_etale (R S T : Type*) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T] [Algebra.FormallyEtale S T]
    (d : Derivation R S S) : ∃ E : Derivation R T T, ∀ s : S, E (algebraMap S T s)=algebraMap S T (d s) := by
  let f := (Algebra.linearMap S T).comp d.liftKaehlerDifferential
  let e := tensorKaehlerEquivOfFormallyEtale R S T
  let g := (f.liftBaseChange T).comp e.symm.toLinearMap
  refine ⟨g.compDer (D R T),?_⟩
  intro s
  change f.liftBaseChange T (e.symm (D R T (algebraMap S T s)))=_
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,LinearMap.liftBaseChange_tmul,one_smul]
  exact congrArg (algebraMap S T) (d.liftKaehlerDifferential_comp_D s)
private def transport {R A S : Type*} [CommRing R] [CommRing A] [CommRing S] [Algebra R A] [Algebra R S]
    (e : A ≃ₐ[R] S) (d : Derivation R A A) : Derivation R S S where
  toLinearMap := e.toLinearMap.comp (d.toLinearMap.comp e.symm.toLinearMap)
  map_one_eq_zero' := by simp
  leibniz' a b := by simp [d.leibniz,smul_eq_mul]
/-- Prescribe the values of a derivation on an entire transcendence basis. -/
theorem basis_derivation {k K ι : Type*} [Field k] [Field K] [Algebra k K] [CharZero K] {v : ι → K}
    (basis : IsTranscendenceBasis k v) (increments : ι → k) :
    ∃ d : Derivation k K K, ∀ i, d (v i)=algebraMap k K (increments i) := by
  let S := Algebra.adjoin k (Set.range v)
  let L := IntermediateField.adjoin k (Set.range v)
  have : Algebra.IsAlgebraic L K := basis.isAlgebraic_field
  have : Algebra.FormallyEtale L K := Algebra.FormallyEtale.of_isSeparable L K
  have : Algebra.FormallyEtale S L := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors S)
  have : IsScalarTower S L K := IsScalarTower.of_algebraMap_eq (congrFun rfl)
  have : Algebra.FormallyEtale S K := Algebra.FormallyEtale.comp S L K
  let e := basis.1.aevalEquiv
  let δ := MvPolynomial.mkDerivation k (fun i => (C (increments i) : MvPolynomial ι k))
  obtain ⟨d,h⟩ := extend_etale k S K (transport e δ)
  refine ⟨d,?_⟩
  intro i
  have coordinate : algebraMap S K (e (X i))=v i := by
    rw [basis.1.algebraMap_aevalEquiv,aeval_X]
  rw [← coordinate,h]
  change algebraMap S K (e (δ (e.symm (e (X i)))))=_
  rw [e.symm_apply_apply,MvPolynomial.mkDerivation_X,basis.1.algebraMap_aevalEquiv,aeval_C]
end

/- Independent coefficients give an explicit smoothness test at every point. -/
section
open Cardinal MvPolynomial
variable {K : Type} [Field K] [Algebra K ℂ] {n m : ℕ}

lemma perturb (K : Type) [Field K] [Countable K] [Algebra K ℂ] :
    ∃ a : Three, AlgebraicIndependent K a ∧
      ∀ i, ∃ δ : Derivation K ℂ ℂ, ∀ j, δ (a j) = if j = i then 1 else 0 := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K ℂ
  have hℂ : ℵ₀ < #ℂ := by rw [Cardinal.mk_complex];exact aleph0_lt_continuum
  have : Nonempty (↥s) := by
    rw [hs.nonempty_iff_transcendental,Algebra.transcendental_iff_not_isAlgebraic]
    intro h
    have ht := Algebra.IsAlgebraic.cardinalMk_le_max K ℂ
    exact hℂ.not_ge (ht.trans (sup_le Cardinal.mk_le_aleph0 le_rfl))
  have hle : #(Fin 3) ≤ #(↥s) := by
    have ht : #ℂ = #K ⊔ #(↥s) ⊔ ℵ₀ := by simpa using hs.lift_cardinalMk_eq_max_lift
    have hl : ℵ₀ < #(↥s) := by
      by_contra! hb
      exact hℂ.not_ge (ht.le.trans (sup_le (sup_le Cardinal.mk_le_aleph0 hb) le_rfl))
    rw [Cardinal.mk_fintype]
    exact Cardinal.natCast_lt_aleph0.le.trans hl.le
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hle
  refine ⟨_, hs.1.comp e e.injective,fun i => ?_⟩
  obtain ⟨δ,hδ⟩ := basis_derivation hs (fun t => if t = e i then 1 else 0)
  refine ⟨δ,fun j => ?_⟩
  simpa only [Function.comp_apply,apply_ite (algebraMap K ℂ),map_one,map_zero,EmbeddingLike.apply_eq_iff_eq]
    using hδ (e j)

lemma derivative_aeval (δ : Derivation K ℂ ℂ) (x : Ambient n)
    (F : MvPolynomial (Index n) K) :
    δ (aeval x F) = ∑ i, aeval x (pderiv i F) * δ (x i) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add P Q ih jh =>
    simp only [map_add,ih,jh,add_mul,Finset.sum_add_distrib]
  | mul_X P j ih =>
    simp only [map_mul,aeval_X,Derivation.leibniz,smul_eq_mul,ih,pderiv_X,
      map_add,Pi.single_apply,apply_ite (aeval x),map_one,map_zero,add_mul,Finset.sum_add_distrib]
    simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,
      mul_assoc,← Finset.mul_sum]

lemma derivative_in_cone (S : Equations n K) (δ : Derivation K ℂ ℂ)
    {x : Ambient n} (hx : x ∈ S.cone) : δ ∘ x ∈ S.tangent x := by
  intro P hP
  simp only [Function.comp_apply,← derivative_aeval δ x P, hx.2.2 P hP,map_zero]

lemma perturb_regular (a : Three) (i : Fin 3) (δ : Derivation K ℂ ℂ)
    (ha : ∀ j, δ (a j) = if j = i then 1 else 0) (z : Three)
    (hz : fermat m a z = 0) (hi : z i ≠ 0) :
    transverse m a z (δ ∘ z) := by
  have he := congrArg δ hz
  simp only [fermat,map_sum,map_zero,Derivation.leibniz,Derivation.leibniz_pow,
    smul_eq_mul,nsmul_eq_mul,ha,Finset.sum_add_distrib] at he
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] at he
  intro h
  simp only [Function.comp_apply,mul_assoc] at h
  try simp only [mul_assoc] at he
  rw [h,zero_add] at he
  exact pow_ne_zero m hi he

lemma hits_plane (S : Equations n K) (h : S.surface) (a : Three)
    (ha : ∀ i, a i ≠ 0) (hm : 0 < m) : (S.members m a).Nonempty := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (-(a 0)/a 1) hm
  let z : Three := ![1,u,0]
  have hz : z ≠ 0 := by
    intro he
    simpa [z] using congrFun he 0
  obtain ⟨x,hx,hz'⟩ := h.2.2.2.2 z hz
  refine ⟨x,hx,?_⟩
  rw [hz']
  simp [fermat,z,Fin.sum_univ_succ,hu,zero_pow hm.ne']
  field_simp [ha 1]
  ring

lemma smooth_choice [Countable K] (S : Equations n K) (h : S.surface) (hm : 0 < m) :
    ∃ a : Three, S.smoothMember m a := by
  obtain ⟨a,ha,hd⟩ := perturb K
  refine ⟨a,ha.ne_zero,hits_plane S h a ha.ne_zero hm,fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := hx.1.2.1
  obtain ⟨δ,hδ⟩ := hd i
  exact ⟨δ ∘ x,derivative_in_cone S δ hx.1,perturb_regular a i δ hδ (xyz x) hx.2 hi⟩
end

/- Holomorphic differentials on the plane curve. -/
open scoped Matrix
abbrev Path3 := ℂ → Three

def proportional (x y : Three) : Prop := ∀ i j, x i * y j = x j * y i

def dotPath (f : Path3) (t : ℂ) : Three := fun j => deriv (fun u => f u j) t

structure SmoothPlane (m : ℕ) (a : Three) : Prop where
  large : 3 ≤ m
  nz : ∀ i, a i ≠ 0

structure OnPlane (m : ℕ) (a : Three) (f : Path3) (t : ℂ) : Prop where
  an : ∀ j, AnalyticAt ℂ (fun u => f u j) t
  nz : ∃ j, f t j ≠ 0
  eqn : ∀ᶠ u in 𝓝 t, fermat m a (f u) = 0

structure Form (d : ℕ) (Q : Three → ℂ) : Prop where
  hom : ∀ r : ℂ, ∀ z, Q (r • z) = r ^ d * Q z
  an : ∀ (f : Path3) (c : ℂ), (∀ j, AnalyticAt ℂ (fun u => f u j) c) →
    AnalyticAt ℂ (fun u => Q (f u)) c

def pick (x : Three) : Fin 3 := if h : ∃ j, x j ≠ 0 then h.choose else 0
def speed (m : ℕ) (a : Three) (f : Path3) (t : ℂ) : ℂ :=
  (f t ⨯₃ dotPath f t) (pick (f t)) / gradient m a (f t) (pick (f t))
def omega (m : ℕ) (a : Three) (Q : Three → ℂ) (f : Path3) (t : ℂ) : ℂ :=
  Q (f t) * speed m a f t

variable {m n e : ℕ} {a : Three} {Q : Three → ℂ} {f g : Path3} {t : ℂ}

lemma OnPlane.near (h : OnPlane m a f t) : ∀ᶠ u in 𝓝 t, OnPlane m a f u := by
  obtain ⟨k,hk⟩ := h.nz
  have ha := eventually_all.mpr (fun j => (h.an j).eventually_analyticAt)
  filter_upwards [ha,(h.an k).continuousAt.eventually_ne hk,h.eqn.eventually_nhds]
    with u hu hv hw using ⟨hu,⟨k,hv⟩,hw⟩

lemma parallel_of_cross {x y : Three} (h : x ⨯₃ y = 0) : proportional x y := by
  have h0 := sub_eq_zero.mp (show x 1 * y 2 - x 2 * y 1 = 0 from congrFun h 0)
  have h1 := sub_eq_zero.mp (show x 2 * y 0 - x 0 * y 2 = 0 from congrFun h 1)
  have h2 := sub_eq_zero.mp (show x 0 * y 1 - x 1 * y 0 = 0 from congrFun h 2)
  intro i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact h0 | exact h1 | exact h2 | exact h0.symm | exact h1.symm | exact h2.symm

lemma OnPlane.tangent (H : SmoothPlane m a) (h : OnPlane m a f t) :
    proportional (f t ⨯₃ dotPath f t) (gradient m a (f t)) := by
  have hm : 0 < m := lt_of_lt_of_le (by decide : 0 < 3) H.large
  have hz : f t ⬝ᵥ gradient m a (f t) = 0 := by
    rw [← h.eqn.self_of_nhds]
    apply Finset.sum_congr rfl
    intro j _
    change f t j * (a j * f t j ^ (m-1)) = a j * f t j ^ m
    rw [mul_left_comm,← pow_succ',Nat.sub_add_cancel hm]
  have hd : HasDerivAt (fun u => fermat m a (f u))
      (∑ j, a j * ((m:ℂ) * f t j ^ (m-1) * dotPath f t j)) t := by
    exact HasDerivAt.fun_sum (fun j _ =>
      ((h.an j).differentiableAt.hasDerivAt.fun_pow m).const_mul (a j))
  have he := hd.unique ((hasDerivAt_const t (0:ℂ)).congr_of_eventuallyEq h.eqn)
  have hv : dotPath f t ⬝ᵥ gradient m a (f t) = 0 := by
    apply (mul_eq_zero.mp (show (m:ℂ) * (dotPath f t ⬝ᵥ gradient m a (f t)) = 0 from ?_)).resolve_left
      (Nat.cast_ne_zero.mpr hm.ne')
    rw [dotProduct,Finset.mul_sum,← he]
    apply Finset.sum_congr rfl
    intro j _
    unfold gradient
    ring
  apply parallel_of_cross
  rw [cross_cross_eq_smul_sub_smul,hz,hv,zero_smul,zero_smul,sub_zero]

lemma SmoothPlane.grad (H : SmoothPlane m a) {x : Three} {j : Fin 3} (hj : x j ≠ 0) :
    gradient m a x j ≠ 0 := mul_ne_zero (H.nz j) (pow_ne_zero _ hj)

lemma speed_mul (H : SmoothPlane m a) (h : OnPlane m a f t) (j : Fin 3) :
    speed m a f t * gradient m a (f t) j = (f t ⨯₃ dotPath f t) j := by
  have hh : f t (pick (f t)) ≠ 0 := by
    rw [pick,dif_pos h.nz]
    exact h.nz.choose_spec
  unfold speed
  rw [div_mul_eq_mul_div,div_eq_iff (H.grad hh)]
  exact h.tangent H _ _

lemma speed_eq (H : SmoothPlane m a) (h : OnPlane m a f t) {j : Fin 3} (hj : f t j ≠ 0) :
    speed m a f t = (f t ⨯₃ dotPath f t) j / gradient m a (f t) j :=
  (eq_div_iff (H.grad hj)).mpr (speed_mul H h j)

lemma analytic_omega (H : SmoothPlane m a) (hQ : Form (m-3) Q) (h : OnPlane m a f t) :
    AnalyticAt ℂ (omega m a Q f) t := by
  obtain ⟨j,hj⟩ := h.nz
  have ha : AnalyticAt ℂ (fun u => (f u ⨯₃ dotPath f u) j) t := by
    have hh (k l : Fin 3) := (h.an k).fun_mul (h.an l).deriv
    fin_cases j
    · exact (hh 1 2).fun_sub (hh 2 1)
    · exact (hh 2 0).fun_sub (hh 0 2)
    · exact (hh 0 1).fun_sub (hh 1 0)
  have hb : AnalyticAt ℂ (fun u => gradient m a (f u) j) t :=
    analyticAt_const.fun_mul ((h.an j).fun_pow (m-1))
  apply ((hQ.an f t h.an).fun_mul (ha.fun_div hb (H.grad hj))).congr
  filter_upwards [h.near,(h.an j).continuousAt.eventually_ne hj] with u hu hv
  simp only [omega,speed_eq H hu hv]

lemma proportional.scale {x y : Three} (h : proportional x y) {j : Fin 3} (hj : y j ≠ 0) :
    x = (x j / y j) • y := by
  ext k
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hj]
  exact h k j

lemma proportional.near_scale (hf : OnPlane m a f t) (hg : OnPlane m a g t)
    (he : ∀ᶠ u in 𝓝 t, proportional (f u) (g u)) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r t ∧ r t ≠ 0 ∧ ∀ᶠ u in 𝓝 t, f u = r u • g u := by
  obtain ⟨j,hj⟩ := hg.nz
  let r := fun u => f u j / g u j
  have h : ∀ᶠ u in 𝓝 t, f u = r u • g u := by
    filter_upwards [he,(hg.an j).continuousAt.eventually_ne hj] with u hu hv using hu.scale hv
  refine ⟨r,(hf.an j).fun_div (hg.an j) hj,?_,h⟩
  intro hz
  obtain ⟨k,hk⟩ := hf.nz
  apply hk
  rw [h.self_of_nhds,hz,zero_smul,Pi.zero_apply]

lemma omega_same (H : SmoothPlane m a) (hQ : Form (m-3) Q)
    (hf : OnPlane m a f t) (hg : OnPlane m a g t)
    (he : ∀ᶠ u in 𝓝 t, proportional (f u) (g u)) :
    omega m a Q f t = omega m a Q g t := by
  obtain ⟨r,hr,hr0,hrf⟩ := proportional.near_scale hf hg he
  obtain ⟨j,hj⟩ := hg.nz
  have hd : dotPath f t = deriv r t • g t + r t • dotPath g t := by
    ext k
    have hh : (fun u => f u k) =ᶠ[𝓝 t] (fun u => r u * g u k) :=
      hrf.mono (fun u hu => congrFun hu k)
    exact hh.deriv_eq.trans (deriv_fun_mul hr.differentiableAt (hg.an k).differentiableAt)
  have hcross : f t ⨯₃ dotPath f t = (r t)^2 • (g t ⨯₃ dotPath g t) := by
    rw [hd,hrf.self_of_nhds,map_smul,LinearMap.smul_apply,map_add,map_smul,
      cross_self,smul_zero,zero_add,map_smul,smul_smul,pow_two]
  have hgrad : gradient m a (f t) j = r t ^ (m-1) * gradient m a (g t) j := by
    simp only [gradient,hrf.self_of_nhds,Pi.smul_apply,smul_eq_mul,mul_pow]
    ring
  have hfj : f t j ≠ 0 := by
    rw [hrf.self_of_nhds,Pi.smul_apply,smul_eq_mul]
    exact mul_ne_zero hr0 hj
  have hm : m-1 = m-3 + 2 := by have := H.large; omega
  rw [omega,omega,speed_eq H hf hfj,speed_eq H hg hj,hcross,hgrad,
    Pi.smul_apply,smul_eq_mul,hrf.self_of_nhds,hQ.hom,hm,pow_add]
  field_simp [H.grad hj]

lemma OnPlane.comp {b : ℂ → ℂ} (hf : OnPlane m a f (b t)) (hb : AnalyticAt ℂ b t) :
    OnPlane m a (f ∘ b) t :=
  ⟨fun j => (hf.an j).comp hb,hf.nz,hb.continuousAt.eventually hf.eqn⟩

lemma omega_comp {b : ℂ → ℂ} (H : SmoothPlane m a)
    (hf : OnPlane m a f (b t)) (hb : AnalyticAt ℂ b t) :
    omega m a Q (f ∘ b) t = deriv b t * omega m a Q f (b t) := by
  obtain ⟨j,hj⟩ := hf.nz
  have hd : dotPath (f ∘ b) t = deriv b t • dotPath f (b t) := by
    ext k
    rw [Pi.smul_apply,smul_eq_mul,mul_comm]
    exact deriv_comp t (hf.an k).differentiableAt hb.differentiableAt
  rw [omega,omega,speed_eq H (hf.comp hb) (j := j) hj,speed_eq H hf hj,
    hd,map_smul,Pi.smul_apply,smul_eq_mul,Function.comp_apply]
  ring

lemma germ_test {p q : ℂ → ℂ} (hp : AnalyticAt ℂ p t) (hq : AnalyticAt ℂ q t) :
    ∀ᶠ u in 𝓝[≠] t, p u = q u → p =ᶠ[𝓝 t] q := by
  rcases (hp.fun_sub hq).eventually_eq_zero_or_eventually_ne_zero with h|h
  · exact Eventually.of_forall (fun _ _ => h.mono (fun _ he => sub_eq_zero.mp he))
  · exact h.mono (fun _ hn he => False.elim (hn (sub_eq_zero.mpr he)))

lemma proportional_test (hf : OnPlane m a f t) (hg : OnPlane m a g t) :
    ∀ᶠ u in 𝓝[≠] t, proportional (f u) (g u) → ∀ᶠ v in 𝓝 t, proportional (f v) (g v) := by
  have hall := eventually_all.mpr (fun i => eventually_all.mpr (fun j =>
    germ_test ((hf.an i).fun_mul (hg.an j)) ((hf.an j).fun_mul (hg.an i))))
  filter_upwards [hall] with u hu he
  exact eventually_all.mpr (fun i => eventually_all.mpr (fun j => hu i j (he i j)))

/- The trace on ordinary fibers is independent of every local ordering. -/
lemma samePoint.symm {x y : Ambient n} (h : samePoint x y) : samePoint y x := by
  obtain ⟨c,r,hc,hr,rfl⟩ := h
  refine ⟨c⁻¹,r⁻¹,inv_ne_zero hc,inv_ne_zero hr,?_⟩
  funext j
  cases j <;> simp [rescale,hc,hr]

lemma samePoint.trans {x y z : Ambient n} (h : samePoint x y) (k : samePoint y z) :
    samePoint x z := by
  obtain ⟨c,r,hc,hr,rfl⟩ := h
  obtain ⟨d,s,hd,hs,rfl⟩ := k
  refine ⟨d*c,s*r,mul_ne_zero hd hc,mul_ne_zero hs hr,?_⟩
  funext j
  cases j <;> simp [rescale,mul_assoc]

lemma samePoint.parallel {x y : Ambient n} (h : samePoint x y) :
    proportional (xyz x) (xyz y) := by
  obtain ⟨c,r,_,_,rfl⟩ := h
  intro i j
  simp only [xyz,rescale,Function.comp_apply,Sum.elim_inr]
  ring

variable {K : Type} [Field K] [Algebra K ℂ] {S : Equations n K}
  {Y : Set (Ambient n)} {P : Pencil n} {F G : Sheets n e}

lemma Pencil.fiber.relabel {B D : Fin e → Ambient n} (hb : P.fiber Y t B)
    (hd : P.fiber Y t D) :
    ∃ σ : Equiv.Perm (Fin e), ∀ i, proportional (xyz (B i)) (xyz (D (σ i))) := by
  choose u hu using fun i => hd.2.2 (B i) (hb.1 i).1 (hb.1 i).2
  have hi : Function.Injective u := by
    intro i j h
    have hj := hu j
    rw [← h] at hj
    exact hb.2.1 i j ((hu i).trans hj.symm)
  exact ⟨Equiv.ofBijective u ((Fintype.bijective_iff_injective_and_card u).mpr ⟨hi,rfl⟩),
    fun i => (hu i).parallel⟩

def proj (F : Sheets n e) (i : Fin e) : Path3 := xyz ∘ F i

lemma Pencil.germs.onPlane (h : Pencil.germs (S.members m a) F t) (i : Fin e) :
    OnPlane m a (proj F i) t :=
  ⟨fun j => h.1 i (.inr j),(h.2.self_of_nhds i).1.2.1,h.2.mono (fun _ hu => (hu i).2)⟩

def tally (m : ℕ) (a : Three) (Q : Three → ℂ) (F : Sheets n e) (t : ℂ) : ℂ :=
  ∑ i, omega m a Q (proj F i) t

lemma analytic_tally (H : SmoothPlane m a) (hQ : Form (m-3) Q)
    (hf : Pencil.germs (S.members m a) F t) : AnalyticAt ℂ (tally m a Q F) t :=
  Finset.analyticAt_fun_sum _ (fun i _ => analytic_omega H hQ (hf.onPlane i))

lemma tally_change (H : SmoothPlane m a) (hQ : Form (m-3) Q) {b : ℂ → ℂ}
    (hb : AnalyticAt ℂ b t) (hf : ∀ i, OnPlane m a (proj F i) t)
    (hg : ∀ i, OnPlane m a (proj G i) (b t))
    (hF : ∀ᶠ u in 𝓝 t, P.fiber Y (b u) (fun i => F i u))
    (hG : ∀ᶠ v in 𝓝 (b t), P.fiber Y v (fun i => G i v)) :
    tally m a Q F t = deriv b t * tally m a Q G (b t) := by
  have htest := eventually_all.mpr (fun i => eventually_all.mpr (fun j =>
    proportional_test (hf i) ((hg j).comp hb)))
  obtain ⟨u,ht,hf',hg'⟩ := (htest.and ((hF.and (hb.continuousAt.eventually hG)).filter_mono
    nhdsWithin_le_nhds)).exists
  obtain ⟨σ,hσ⟩ := hf'.relabel hg'
  unfold tally
  rw [← Equiv.sum_comp σ (fun j => omega m a Q (proj G j) (b t)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (omega_same H hQ (hf i) ((hg (σ i)).comp hb) (ht i (σ i) (hσ i))).trans
    (omega_comp H (hg (σ i)) hb)

/-- Choose an arbitrary local numbering for computation at each ordinary value. -/
def enumeration (P : Pencil n) (Y : Set (Ambient n)) (e : ℕ) (t : ℂ) : Sheets n e :=
  if h : ∃ F : Sheets n e, Pencil.germs Y F t ∧
      ∀ᶠ w in 𝓝 t, P.fiber Y w (fun i => F i w) then h.choose else 0

def traceForm (P : Pencil n) (Y : Set (Ambient n)) (e m : ℕ) (a : Three) (Q : Three → ℂ)
    (t : ℂ) : ℂ :=
  tally m a Q (enumeration P Y e t) t

lemma tally_trace (H : SmoothPlane m a) (hQ : Form (m-3) Q)
    (hp : P.hasDegree (S.members m a) e) {b : ℂ → ℂ} (hb : AnalyticAt ℂ b t)
    (ht : b t ∉ P.bad) (hf : ∀ i, OnPlane m a (proj F i) t)
    (hF : ∀ᶠ u in 𝓝 t, P.fiber (S.members m a) (b u) (fun i => F i u)) :
    tally m a Q F t = deriv b t * traceForm P (S.members m a) e m a Q (b t) := by
  have her := hp.ordinary (b t) ht
  rw [traceForm,enumeration,dif_pos her]
  exact tally_change H hQ hb hf her.choose_spec.1.onPlane hF her.choose_spec.2

lemma avoid {B : Finset ℂ} (ht : t ∉ B) : ∀ᶠ u in 𝓝 t, u ∉ B :=
  B.finite_toSet.isClosed.isOpen_compl.eventually_mem ht

lemma ordinary_trace (H : SmoothPlane m a) (hQ : Form (m-3) Q)
    (hp : P.hasDegree (S.members m a) e) (ht : t ∉ P.bad)
    (hf : Pencil.germs (S.members m a) F t)
    (hF : ∀ᶠ u in 𝓝 t, P.fiber (S.members m a) u (fun i => F i u)) :
    tally m a Q F =ᶠ[𝓝 t] traceForm P (S.members m a) e m a Q := by
  have hnear := eventually_all.mpr (fun i => (hf.onPlane i).near)
  filter_upwards [avoid ht,hnear,hF.eventually_nhds] with u hu hgu hfu
  simpa using tally_trace (b := id) H hQ hp analyticAt_id hu hgu hfu

lemma analytic_trace (H : SmoothPlane m a) (hQ : Form (m-3) Q)
    (hp : P.hasDegree (S.members m a) e) (ht : t ∉ P.bad) :
    AnalyticAt ℂ (traceForm P (S.members m a) e m a Q) t := by
  obtain ⟨F,hf,hF⟩ := hp.ordinary t ht
  exact (analytic_tally H hQ hf).congr (ordinary_trace H hQ hp ht hf hF)

/- Descent through the power parametrizations at the exceptional values. -/
lemma puncture_near {p : ℂ → Prop} (h : ∀ᶠ u in 𝓝[≠] t, p u) :
    ∀ᶠ u in 𝓝[≠] t, ∀ᶠ v in 𝓝 u, p v := by
  have h' := (eventually_nhdsWithin_iff.mp h).eventually_nhds
  filter_upwards [h'.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u hu hut
  exact (hu.and (eventually_ne_nhds (show u ≠ t from hut))).mono (fun _ hv => hv.1 hv.2)

lemma ramified_trace (H : SmoothPlane m a) (hQ : Form (m-3) Q)
    (hp : P.hasDegree (S.members m a) e) {b : ℂ → ℂ}
    (hf : Pencil.germs (S.members m a) F 0)
    (hb : ∀ w ≠ 0, AnalyticAt ℂ b w)
    (hF : ∀ᶠ w in 𝓝[≠] (0:ℂ), b w ∉ P.bad ∧
      P.fiber (S.members m a) (b w) (fun i => F i w)) :
    ∀ᶠ w in 𝓝[≠] (0:ℂ), tally m a Q F w =
      deriv b w * traceForm P (S.members m a) e m a Q (b w) := by
  have hnear := eventually_all.mpr (fun i => (hf.onPlane i).near)
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,puncture_near hF,self_mem_nhdsWithin]
    with u hu hv hw
  exact tally_trace H hQ hp (hb u hw) hv.self_of_nhds.1 hu (hv.mono (fun _ h => h.2))

lemma root_limit {N : ℕ} (hn : 0 < N) :
    ∃ r : ℂ → ℂ, (∀ z, r z ^ N = z) ∧ Tendsto r (𝓝[≠] 0) (𝓝[≠] 0) := by
  choose r hr using fun z : ℂ => IsAlgClosed.exists_pow_nat_eq z hn
  refine ⟨r,hr,tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℂ) (pow_pos hε N))]
      with z hz
    rw [Metric.mem_ball,dist_zero_right,← hr z,norm_pow] at hz
    rw [dist_zero_right]
    exact lt_of_not_ge (fun h => hz.not_ge (pow_le_pow_left₀ hε.le h N))
  · filter_upwards [self_mem_nhdsWithin] with z hz
    change r z ≠ 0
    intro h
    apply hz
    change z = 0
    rw [← hr z,h,zero_pow hn.ne']

lemma sub_limit (c : ℂ) : Tendsto (fun z => z-c) (𝓝[≠] c) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := c) (s := {c}ᶜ))).sub_const c)
  · exact eventually_mem_nhdsWithin.mono (fun _ h => sub_ne_zero.mpr h)

lemma trace_finite_limit (H : SmoothPlane m a) (hQ : Form (m-3) Q)
    (hp : P.hasDegree (S.members m a) e) {c : ℂ} (hc : c ∈ P.bad) :
    Tendsto (fun z => (z-c) * traceForm P (S.members m a) e m a Q z) (𝓝[≠] c) (𝓝 0) := by
  obtain ⟨N,hn,F,hf,_,hF⟩ := hp.branch c hc
  obtain ⟨r,hr,hr0⟩ := root_limit hn
  let b := fun w : ℂ => c + w^N
  have hb (w : ℂ) (_ : w ≠ 0) : AnalyticAt ℂ b w :=
    analyticAt_const.fun_add (analyticAt_id.fun_pow N)
  have he := ramified_trace H hQ hp hf hb hF
  have hlim : Tendsto (fun w => w * tally m a Q F w / (N:ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    have ht := (analytic_tally H hQ hf).continuousAt.tendsto
    simpa using (((tendsto_id.mul ht).div_const (N:ℂ)).mono_left
      (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ)))
  have hrc := hr0.comp (sub_limit c)
  apply (hlim.comp hrc).congr'
  filter_upwards [hrc.eventually he] with z hz
  let w := r (z-c)
  change tally m a Q F w = deriv b w * traceForm P (S.members m a) e m a Q (b w) at hz
  have hw : w ^ N = z-c := hr _
  have hw' : w * w^(N-1) = z-c := by rw [← pow_succ',Nat.sub_add_cancel hn,hw]
  have hdt : deriv b w = (N:ℂ) * w^(N-1) := by
    exact (((hasDerivAt_id' w).fun_pow N).const_add c).deriv.trans (by simp only [mul_one])
  have hbz : b w = z := by simp [b,hw]
  change w * tally m a Q F w / (N:ℂ) = _
  rw [hz,hdt,hbz,div_eq_iff (Nat.cast_ne_zero.mpr hn.ne')]
  linear_combination (N:ℂ) * traceForm P (S.members m a) e m a Q z * hw'

lemma trace_infinite_limit (H : SmoothPlane m a) (hQ : Form (m-3) Q)
    (hp : P.hasDegree (S.members m a) e) :
    Tendsto (traceForm P (S.members m a) e m a Q) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨N,hn,F,hf,_,hF⟩ := hp.infinity
  obtain ⟨r,hr,hr0⟩ := root_limit hn
  let b := fun w : ℂ => (w^N)⁻¹
  have hb (w : ℂ) (hw : w ≠ 0) : AnalyticAt ℂ b w :=
    (analyticAt_id.fun_pow N).inv (pow_ne_zero N hw)
  have he := ramified_trace H hQ hp hf hb hF
  have hlim : Tendsto (fun w => -(w^(N+1)) * tally m a Q F w / (N:ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    have ht := (analytic_tally H hQ hf).continuousAt.tendsto
    simpa using (((((tendsto_id.pow (N+1)).neg).mul ht).div_const (N:ℂ)).mono_left
      (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ)))
  rw [← Metric.cobounded_eq_cocompact]
  have hrc := hr0.comp tendsto_inv₀_cobounded'
  apply (hlim.comp hrc).congr'
  filter_upwards [hrc.eventually he,hrc.eventually eventually_mem_nhdsWithin] with z hz hw
  let w := r (z⁻¹)
  change w ≠ 0 at hw
  change tally m a Q F w = deriv b w * traceForm P (S.members m a) e m a Q (b w) at hz
  have hbz : b w = z := by simp [b,w,hr]
  have hdt : deriv b w = - (N:ℂ) / w^(N+1) := by
    have h' : deriv b w = -((N:ℂ) * w^(N-1)) / (w^N)^2 := by
      exact (((hasDerivAt_id' w).fun_pow N).inv (pow_ne_zero N hw)).deriv.trans (by simp only [mul_one])
    rw [h',div_eq_div_iff (pow_ne_zero _ (pow_ne_zero _ hw)) (pow_ne_zero _ hw)]
    have hi : w^(N-1) * w^(N+1) = (w^N)^2 := by
      rw [← pow_add,← pow_mul,show N-1+(N+1) = N*2 by omega]
    linear_combination -(N:ℂ) * hi
  change -(w^(N+1)) * tally m a Q F w / (N:ℂ) = _
  rw [hz,hdt,hbz]
  field_simp [Nat.cast_ne_zero (R := ℂ) |>.mpr hn.ne']

/- Removal and Liouville for a differential on the sphere. -/
lemma vanish_on_sphere {p : ℂ → ℂ} {B : Finset ℂ}
    (ha : ∀ t ∉ B, AnalyticAt ℂ p t)
    (hb : ∀ c ∈ B, Tendsto (fun z => (z-c) * p z) (𝓝[≠] c) (𝓝 0))
    (hi : Tendsto p (cocompact ℂ) (𝓝 0)) (ht : t ∉ B) :
    p t = 0 := by
  let q := fun z : ℂ => (𝓝[≠] z).limUnder p
  have hqp (z : ℂ) (hz : z ∉ B) : q z = p z :=
    ((ha z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  have hq : Differentiable ℂ q := by
    intro c
    by_cases hc : c ∈ B
    · have hrem : (fun z => p z - p c) =o[𝓝[≠] c] (fun z => (z-c)⁻¹) := by
        apply (Asymptotics.isLittleO_iff_tendsto' ?_).mpr
        · have hs : Tendsto (fun z => z-c) (𝓝[≠] c) (𝓝 0) :=
            (tendsto_nhdsWithin_iff.mp (sub_limit c)).1
          have hd := (hb c hc).sub (hs.mul_const (p c))
          simp only [zero_mul,sub_zero] at hd
          apply hd.congr'
          filter_upwards with z
          simp only [div_inv_eq_mul]
          ring
        · filter_upwards [self_mem_nhdsWithin] with z hz he
          exact (inv_ne_zero (sub_ne_zero.mpr hz) he).elim
      let V := (↑(B.erase c) : Set ℂ)ᶜ
      have hv : V ∈ 𝓝 c := avoid (Finset.notMem_erase c B)
      have hgood : ∀ z ∈ V, z ≠ c → z ∉ B :=
        fun z hz h he => hz (Finset.mem_erase.mpr ⟨h,he⟩)
      have hd : DifferentiableOn ℂ p (V \ {c}) := by
        intro z hz
        exact (ha z (hgood z hz.1 hz.2)).differentiableAt.differentiableWithinAt
      apply ((Complex.differentiableOn_update_limUnder_of_isLittleO hv hd hrem).differentiableAt
        hv).congr_of_eventuallyEq
      filter_upwards [hv] with z hz
      by_cases h : z = c
      · subst z
        exact (Function.update_self c (q c) p).symm
      · rw [Function.update_of_ne h,hqp z (hgood z hz h)]
    · exact (ha c hc).differentiableAt.congr_of_eventuallyEq ((avoid hc).mono hqp)
  have hev : ∀ᶠ z in cocompact ℂ, z ∉ B := B.finite_toSet.isCompact.compl_mem_cocompact
  rw [← hqp t ht]
  exact hq.apply_eq_of_tendsto_cocompact t (hi.congr' (hev.mono (fun z hz => (hqp z hz).symm)))

lemma tally_zero (H : SmoothPlane m a) (hQ : Form (m-3) Q)
    (hp : P.hasDegree (S.members m a) e) (ht : t ∉ P.bad)
    (hf : ∀ i, OnPlane m a (proj F i) t)
    (hF : ∀ᶠ u in 𝓝 t, P.fiber (S.members m a) u (fun i => F i u)) :
    tally m a Q F t = 0 := by
  have he := vanish_on_sphere (fun _ => analytic_trace H hQ hp)
    (fun _ => trace_finite_limit H hQ hp) (trace_infinite_limit H hQ hp) ht
  simpa [he] using (tally_trace (b := id) H hQ hp analyticAt_id ht hf hF)

/- Interpolate at any one image point, allowing coincidences. -/
lemma single_line (x y : Three) (hx : ∃ j, x j ≠ 0) :
    ∃ L : Three → ℂ, Form 1 L ∧ L x ≠ 0 ∧ (¬proportional y x → L y = 0) := by
  by_cases h : proportional y x
  · obtain ⟨j,hj⟩ := hx
    refine ⟨fun z => z j,⟨fun r z => ?_,fun f t hf => hf j⟩,hj,fun he => (he h).elim⟩
    simp
  · obtain ⟨i,hi⟩ := not_forall.mp h
    obtain ⟨j,hij⟩ := not_forall.mp hi
    refine ⟨fun z => y i * z j - y j * z i,⟨?_,?_⟩,sub_ne_zero.mpr hij,fun _ => ?_⟩
    · intro r z
      simp only [Pi.smul_apply,smul_eq_mul,pow_one]
      ring
    · intro f t hf
      exact (analyticAt_const.fun_mul (hf j)).fun_sub (analyticAt_const.fun_mul (hf i))
    · ring

lemma interpolate {d : ℕ} (x : Fin e → Three) (k : Fin e) (hk : ∃ j, x k j ≠ 0)
    (hle : e ≤ d+1) : ∃ Q : Three → ℂ, Form d Q ∧ Q (x k) ≠ 0 ∧
      ∀ i, ¬proportional (x i) (x k) → Q (x i) = 0 := by
  choose L hL hn hz using fun i => single_line (x k) (x i) hk
  obtain ⟨j,hj⟩ := hk
  let A := Finset.univ.erase k
  have hd : d - A.card + A.card = d := by
    have hc : A.card = e-1 := by simp [A]
    omega
  refine ⟨fun z => (z j)^(d - A.card) * ∏ i ∈ A, L i z,⟨?_,?_⟩,?_,?_⟩
  · intro r z
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,fun i => (hL i).hom r z,
      pow_one,Finset.prod_mul_distrib,Finset.prod_const]
    rw [mul_mul_mul_comm,← pow_add,hd]
  · intro f t hf
    exact ((hf j).fun_pow _).fun_mul (Finset.analyticAt_fun_prod A (fun i _ => (hL i).an f t hf))
  · exact mul_ne_zero (pow_ne_zero _ hj) (Finset.prod_ne_zero_iff.mpr (fun i _ => hn i))
  · intro i hi
    have hne : i ≠ k := by
      rintro rfl
      exact hi (fun _ _ => mul_comm _ _)
    apply mul_eq_zero.mpr
    right
    exact Finset.prod_eq_zero (show i ∈ A from Finset.mem_erase.mpr ⟨hne,Finset.mem_univ i⟩) (hz i hi)

lemma zero_speed (H : SmoothPlane m a) (hp : P.hasDegree (S.members m a) e)
    (he : e ≤ m-2) (ht : t ∉ P.bad) (hf : ∀ i, OnPlane m a (proj F i) t)
    (hF : ∀ᶠ u in 𝓝 t, P.fiber (S.members m a) u (fun i => F i u))
    (k : Fin e) (hn : ∀ i, proportional (proj F i t) (proj F k t) →
      ∀ᶠ v in 𝓝 t, proportional (proj F i v) (proj F k v)) :
    speed m a (proj F k) t = 0 := by
  have hle : e ≤ m-3+1 := by have := H.large; omega
  obtain ⟨Q,hQ,hq,hz⟩ := interpolate (fun i => proj F i t) k (hf k).nz hle
  let C := fun i => proportional (proj F i t) (proj F k t)
  let A := Finset.univ.filter C
  have hk : k ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ k,fun _ _ => mul_comm _ _⟩
  have hcard : (A.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨k,hk⟩).ne'
  have hsum : (A.card:ℂ) * omega m a Q (proj F k) t = tally m a Q F t := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    unfold A tally
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    split
    · next h => exact (omega_same H hQ (hf i) (hf k) (hn i h)).symm
    · next h => simp only [omega,hz i h,zero_mul]
  rw [tally_zero H hQ hp ht hf hF] at hsum
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_left hcard)).resolve_left hq

lemma speed_locally_zero (H : SmoothPlane m a) (hp : P.hasDegree (S.members m a) e)
    (he : e ≤ m-2) (ht : t ∉ P.bad)
    (hf : Pencil.germs (S.members m a) F t)
    (hF : ∀ᶠ u in 𝓝 t, P.fiber (S.members m a) u (fun i => F i u)) (k : Fin e) :
    ∀ᶠ u in 𝓝[≠] t, speed m a (proj F k) u = 0 := by
  have hnear := eventually_all.mpr (fun i => (hf.onPlane i).near)
  have hs := eventually_all.mpr (fun i => proportional_test (hf.onPlane i) (hf.onPlane k))
  have hstay : ∀ᶠ u in 𝓝 t, ∀ i, (∀ᶠ v in 𝓝 t, proportional (proj F i v) (proj F k v)) →
      ∀ᶠ v in 𝓝 u, proportional (proj F i v) (proj F k v) := by
    exact eventually_all.mpr (fun i => eventually_all.mpr (fun h => h.eventually_nhds))
  have hlocal := (avoid ht).and (hnear.and (hF.eventually_nhds.and hstay))
  filter_upwards [hs,hlocal.filter_mono nhdsWithin_le_nhds] with u hu hv
  exact zero_speed H hp he hv.1 hv.2.1 hv.2.2.1 k (fun i hi => hv.2.2.2 i (hu i hi))

/- Stationarity of all sheets would make the plane image countable. -/
def ratio (z : Three) := z 1 / z 0

lemma stationary (H : SmoothPlane m a) (hf : OnPlane m a f t) (h0 : f t 0 ≠ 0)
    (hz : ∀ᶠ u in 𝓝[≠] t, speed m a f u = 0) :
    ∀ᶠ u in 𝓝 t, ratio (f u) = ratio (f t) := by
  let p := fun u => ratio (f u)
  have ha : AnalyticAt ℂ p t := (hf.an 1).fun_div (hf.an 0) h0
  have hloc := hf.near.and ((hf.an 0).continuousAt.eventually_ne h0)
  have hd : ∀ᶠ u in 𝓝[≠] t, deriv p u = 0 := by
    filter_upwards [hz,hloc.filter_mono nhdsWithin_le_nhds] with u hu hv
    have hh := speed_mul H hv.1 2
    rw [hu,zero_mul] at hh
    change (0:ℂ) = f u 0 * deriv (fun v => f v 1) u - f u 1 * deriv (fun v => f v 0) u at hh
    rw [show p = fun v => f v 1 / f v 0 from rfl,
      deriv_fun_div (hv.1.an 1).differentiableAt (hv.1.an 0).differentiableAt hv.2,
      mul_comm _ (f u 0),← hh,zero_div]
  have ht : deriv p t = 0 :=
    isClosed_singleton.mem_of_tendsto (ha.deriv.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds) hd
  have hder : ∀ᶠ u in 𝓝 t, deriv p u = 0 := by
    filter_upwards [eventually_nhdsWithin_iff.mp hd] with u hu
    by_cases he : u = t
    · exact he.symm ▸ ht
    · exact hu he
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hder.and ha.eventually_analyticAt)
  filter_upwards [Metric.ball_mem_nhds t hε] with u hu
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t ε).isPreconnected
    (f := p) (fun _ hx => (hball hx).2.differentiableAt.differentiableWithinAt)
    (fun _ hx => (hball hx).1) hu (Metric.mem_ball_self hε)

lemma samePoint.ratio_eq {x y : Ambient n} (h : samePoint x y) :
    ratio (xyz x) = ratio (xyz y) := by
  obtain ⟨c,r,hc,hr,rfl⟩ := h
  simp [ratio,xyz,rescale,mul_div_mul_left _ _ hr]

lemma samePoint.first {x y : Ambient n} (h : samePoint x y) (hx : xyz x 0 ≠ 0) :
    xyz y 0 ≠ 0 := by
  obtain ⟨c,r,hc,hr,rfl⟩ := h
  exact mul_ne_zero hr hx

lemma dense_image (H : SmoothPlane m a) (hp : P.hasDegree (S.members m a) e)
    (he : e ≤ m-2) {D : Set ℂ} (hD : Dense D) {x : Ambient n} (hx : x ∈ S.members m a)
    (hx0 : xyz x 0 ≠ 0) : ∃ y ∈ S.members m a, ratio (xyz y) = ratio (xyz x) ∧
      P.value y ∈ insert none (some '' (D ∪ (P.bad : Set ℂ))) := by
  cases hv : P.value x with
  | none => exact ⟨x,hx,rfl,by simp [hv]⟩
  | some t =>
    by_cases ht : t ∈ P.bad
    · exact ⟨x,hx,rfl,by simp [hv,ht]⟩
    obtain ⟨F,hf,hF⟩ := hp.ordinary t ht
    obtain ⟨k,hk⟩ := hF.self_of_nhds.2.2 x hx hv
    have hs := stationary H (hf.onPlane k) (hk.first hx0) (speed_locally_zero H hp he ht hf hF k)
    obtain ⟨u,hu,her,hfu⟩ := hD.inter_nhds_nonempty (hs.and hF)
    refine ⟨F k u,(hfu.1 k).1,her.trans hk.ratio_eq.symm,?_⟩
    rw [(hfu.1 k).2]
    exact Or.inr ⟨u,Or.inl hu,rfl⟩

lemma all_ratios (H : SmoothPlane m a) (h : S.surface) (z : ℂ) :
    ∃ x ∈ S.members m a, xyz x 0 ≠ 0 ∧ ratio (xyz x) = z := by
  have hm : 0 < m := Nat.lt_of_lt_of_le (by decide : 0 < 3) H.large
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (-(a 0 + a 1 * z^m)/a 2) hm
  let p : Three := ![1,z,w]
  have hn : p ≠ 0 := by
    intro he
    simpa [p] using congrFun he 0
  obtain ⟨x,hx,hp⟩ := h.2.2.2.2 p hn
  refine ⟨x,⟨hx,?_⟩,by simp [hp,p],by simp [ratio,hp,p]⟩
  simp [hp,p,fermat,Fin.sum_univ_succ,hw]
  field_simp [H.nz 2]
  ring

lemma lower (H : SmoothPlane m a) (h : S.surface) :
    gonalityAbove (S.members m a) (m-2) := by
  intro e _ he P hp
  obtain ⟨D,hc,hd⟩ := TopologicalSpace.exists_countable_dense ℂ
  let T := insert none (some '' (D ∪ (P.bad : Set ℂ)))
  have hT : T.Countable := ((hc.union P.bad.finite_toSet.countable).image some).insert none
  choose A hA using hp.finite
  let R := ⋃ u ∈ T, (ratio ∘ xyz) '' (A u : Set (Ambient n))
  have hr : R.Countable := hT.biUnion fun u _ => (A u).finite_toSet.countable.image _
  have hu : (Set.univ : Set ℂ).Countable := by
    apply hr.mono
    intro z _
    obtain ⟨x,hx,hx0,hz⟩ := all_ratios H h z
    obtain ⟨y,hy,hyx,ht⟩ := dense_image H hp he hd hx hx0
    obtain ⟨w,hw,hs⟩ := hA (P.value y) y hy rfl
    exact mem_iUnion₂.mpr ⟨P.value y,ht,w,hw,hs.ratio_eq.symm.trans (hyx.trans hz)⟩
  have hc' := Cardinal.mk_le_aleph0_iff.mpr (Set.countable_univ_iff.mp hu)
  rw [Cardinal.mk_complex] at hc'
  exact Cardinal.aleph0_lt_continuum.not_ge hc'

theorem diagonal :
    ∀ (K : Type) [Field K] [Countable K] [Algebra K ℂ] (n : ℕ) (S : Equations n K),
    S.surface → ∀ d : ℕ, 0 < d →
    ∃ m : ℕ, m = d+2 ∧ ∃ a : Three, S.smoothMember m a ∧ gonalityAbove (S.members m a) d := by
  intro K _ _ _ n S h d hd
  obtain ⟨a,ha⟩ := smooth_choice (m := d+2) S h (by omega)
  refine ⟨d+2,rfl,a,ha,?_⟩
  simpa using lower (m := d+2) (a := a) ⟨by omega,ha.1⟩ h

lemma diagonal_an (m : ℕ) (a : Three) (x : Ambient n) :
    AnalyticAt ℂ (fun y : Ambient n => fermat m a (xyz y)) x := by
  have he (j : Fin 3) : AnalyticAt ℂ (fun y : Ambient n => xyz y j) x :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index n => ℂ) (.inr j)).analyticAt _
  exact Finset.analyticAt_fun_sum _ (fun i _ => analyticAt_const.fun_mul ((he i).fun_pow m))

lemma diagonal_section {m : ℕ} (S : Equations n K) (a : Three) :
    S.sectionOf m (fun x => fermat m a (xyz x)) := by
  constructor
  · intro x _ c r _ _
    simp only [fermat,xyz,rescale,Function.comp_apply,Sum.elim_inr,mul_pow,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _)
  · intro x _
    refine ⟨_,?_,EventuallyEq.rfl⟩
    exact diagonal_an m a x

lemma diagonal_smooth (h : S.smoothMember m a) :
    S.smoothCurve (fun x => fermat m a (xyz x)) := by
  refine ⟨h.2.1,fun x hx => ?_⟩
  obtain ⟨v,hv,hd⟩ := h.2.2 x hx
  refine ⟨_,diagonal_an m a x,EventuallyEq.rfl,v,hv,?_⟩
  have hlin (i : Fin 3) : HasDerivAt (fun t : ℂ => xyz (x + t • v) i) (xyz v i) 0 := by
    change HasDerivAt (fun t : ℂ => xyz x i + t * xyz v i) (xyz v i) 0
    simpa only [one_mul] using
      (((hasDerivAt_id' (0:ℂ)).mul_const (xyz v i)).const_add (xyz x i))
  have hh := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    ((hlin i).fun_pow m).const_mul (a i))
  simp only [zero_smul,add_zero] at hh
  exact hh.deriv.symm ▸ hd

theorem existence :
    ∀ (K : Type) [Field K] [Countable K] [Algebra K ℂ] (n : ℕ) (S : Equations n K),
    S.surface → ∀ d : ℕ, 0 < d →
    ∃ m : ℕ, 0 < m ∧ ∃ G : Ambient n → ℂ,
      S.sectionOf m G ∧ S.smoothCurve G ∧ gonalityAbove (S.zeros G) d := by
  intro K _ _ _ n S hs d hd
  obtain ⟨m,hm,a,ha,hg⟩ := diagonal K n S hs d hd
  exact ⟨m,by omega,_,diagonal_section S a,diagonal_smooth ha,hg⟩

end
end OMA.S_mo_114132

open OMA.S_mo_114132

theorem OMA.solution : type_of% @OMA.S_mo_114132.main := by
  exact existence

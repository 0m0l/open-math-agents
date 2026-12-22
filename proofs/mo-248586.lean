import OMAStatements.S_mo_248586
import Mathlib

-- Problem: mo-248586
-- Upstream: https://mathoverflow.net/questions/248586
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_248586
open OMA.S_mo_248586

lemma basic {M : Type} [TopologicalSpace M] (f : M → M) :
    periodicSet f ⊆ nonwanderingSet f ∧ IsClosed (nonwanderingSet f) := by
  constructor
  · rintro p ⟨n, hn, e⟩ U _ hp
    exact ⟨n, hn, p, hp, p, hp, e⟩
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro p hp
  change ¬ IsNonwandering f p at hp
  unfold IsNonwandering at hp
  push Not at hp
  obtain ⟨U, hu, h, bad⟩ := hp
  refine ⟨U, ?_, hu, h⟩
  intro q hq hq'
  obtain ⟨n, hn, hr⟩ := hq' U hu hq
  exact hr.ne_empty (bad n hn)

lemma params (t : ℝ) :
    0 ≤ mobiusTau t ∧ mobiusTau t < 1 ∧
    (t ≠ 0 → 0 < mobiusTau t) ∧ mobiusScale t ^ 2 + mobiusTau t ^ 2 = 1 := by
  unfold mobiusTau mobiusScale
  dsimp
  set s := t ^ 2 / (1 + t ^ 2)
  have hs : s < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_, ?_, ?_⟩
  · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hs.ne)]
  · intro ht
    have : 0 < s := by unfold s; positivity
    positivity
  · field_simp
    ring

noncomputable def z (p : UnitSphere) := p.val.2.2

lemma den (t : ℝ) (p : UnitSphere) : 0 < 1 - mobiusTau t * z p := by
  have hp := p.property
  have hz : z p ≤ 1 := by unfold z; nlinarith [sq_nonneg p.val.1, sq_nonneg p.val.2.1]
  nlinarith [(params t).1, (params t).2.1]

lemma cont : Continuous (fun p : ℝ × UnitSphere => sphereFamily p.1 p.2) := by
  have ht : Continuous mobiusTau := by unfold mobiusTau; fun_prop (disch := intros; positivity)
  have hc : Continuous mobiusScale := by unfold mobiusScale; fun_prop (disch := intros; positivity)
  unfold sphereFamily sphereMapRaw
  unfold UnitSphere
  apply Continuous.subtype_mk
  dsimp
  fun_prop (disch := first | positivity | intro p; exact (den p.1 p.2).ne')

def flip (p : UnitSphere) : UnitSphere :=
  ⟨(p.val.1, -p.val.2.1, -p.val.2.2), by simpa using p.property⟩

lemma invol (t : ℝ) (p : UnitSphere) :
    flip (sphereFamily t (flip (sphereFamily t p))) = p := by
  have h := (params t).2.2.2
  have d := (den t p).ne'
  have e := (den t (flip (sphereFamily t p))).ne'
  unfold z at d e
  apply Subtype.ext
  simp only [flip, sphereFamily, sphereMapRaw] at e ⊢
  have b : 1 - mobiusTau t ^ 2 ≠ 0 := by nlinarith [(params t).1,(params t).2.1]
  have r : 1 - mobiusTau t * -((p.val.2.2 - mobiusTau t) / (1 - mobiusTau t * p.val.2.2)) = (1 - mobiusTau t ^ 2) / (1 - mobiusTau t * p.val.2.2) := by field_simp; ring
  ext <;> dsimp <;> rw [r] <;> field_simp <;> grind

noncomputable def a : ℂ := ⟨3/5, 4/5⟩
noncomputable def xy (p : UnitSphere) : ℂ := ⟨p.val.1,p.val.2.1⟩

lemma infiniteOrder (n : ℕ) (hn : 0 < n) (h : a ^ n = 1) : False := by
  have i : IsIntegral ℤ a := IsIntegral.of_pow hn (by rw [h]; exact isIntegral_one)
  have j : IsIntegral ℤ (starRingEnd ℂ a) := IsIntegral.of_pow hn (by
    rw [← map_pow, h, map_one]; exact isIntegral_one)
  have k : IsIntegral ℤ ((6/5) : ℚ) := by
    apply IsIntegral.tower_bot (algebraMap ℚ ℂ).injective
    have e : algebraMap ℚ ℂ (6/5) = a + starRingEnd ℂ a := by
      apply Complex.ext <;> norm_num [a]
    rw [e]
    exact i.add j
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp k
  have eq : m * 5 = 6 := by
    norm_num at hm
    exact_mod_cast (eq_div_iff (by norm_num : (5:ℚ) ≠ 0)).mp hm
  omega

lemma orbit (p : UnitSphere) (n : ℕ) :
    xy ((sphereFamily 0)^[n] p) = a ^ n * xy p ∧ z ((sphereFamily 0)^[n] p) = z p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc, ← ih.1, ← ih.2]
    generalize (sphereFamily 0)^[n] p = q
    constructor
    · apply Complex.ext <;> norm_num [xy,a,sphereFamily,sphereMapRaw,mobiusTau,mobiusScale] <;> ring
    · norm_num [z,sphereFamily,sphereMapRaw,mobiusTau]

open Filter Topology
lemma recur : equatorPoint ∈ nonwanderingSet (sphereFamily 0) := by
  have ha : ‖a‖ = 1 := by
    have e : ‖a‖ ^ 2 = 1 := by rw [Complex.sq_norm, Complex.normSq_apply]; norm_num [a]
    nlinarith [norm_nonneg a]
  have ha' : a ≠ 0 := by intro h; simp [h] at ha
  obtain ⟨b,hb,u,hu,lim⟩ := (isCompact_sphere (0:ℂ) 1).tendsto_subseq
    (x := fun n => a ^ n) (by intro n; simp [norm_pow,ha])
  have hb' : b ≠ 0 := by intro h; simp [h] at hb
  let v := fun n => u (n+1) - u n
  have L : Tendsto (fun n => a ^ v n) atTop (𝓝 1) := by
    have H := (lim.comp (tendsto_add_atTop_nat 1)).div lim hb'
    rw [div_self hb'] at H
    exact H.congr (by
      intro n
      simp only [Pi.div_apply,Function.comp_apply,v,pow_sub₀ a ha' (hu (Nat.lt_succ_self n)).le,div_eq_mul_inv])
  have T : Tendsto (fun n => (sphereFamily 0)^[v n] equatorPoint) atTop (𝓝 equatorPoint) := by
    apply tendsto_subtype_rng.mpr
    have E (n : ℕ) : ((sphereFamily 0)^[v n] equatorPoint).val =
        ((a ^ v n).re,(a ^ v n).im, (0:ℝ)) := by
      obtain ⟨e,f⟩ := orbit equatorPoint (v n)
      rw [show xy equatorPoint = 1 from rfl, mul_one] at e
      exact Prod.ext (congrArg Complex.re e) (Prod.ext (congrArg Complex.im e) f)
    simp_rw [E]
    exact (Complex.continuous_re.continuousAt.tendsto.comp L).prodMk_nhds
      ((Complex.continuous_im.continuousAt.tendsto.comp L).prodMk_nhds tendsto_const_nhds)
  intro U ho he
  obtain ⟨n,hn⟩ := (T.eventually (ho.mem_nhds he)).exists
  exact ⟨v n, Nat.sub_pos_of_lt (hu (Nat.lt_succ_self n)), _, hn, _, he, rfl⟩

lemma cz : Continuous z := by unfold z UnitSphere; fun_prop

lemma cf (t : ℝ) : Continuous (sphereFamily t) :=
  cont.comp (f := fun p : UnitSphere => (t,p)) (continuous_const.prodMk continuous_id)

lemma bound (p : UnitSphere) : z p ^ 2 ≤ 1 := by
  unfold z
  nlinarith [p.property,sq_nonneg p.val.1,sq_nonneg p.val.2.1]

lemma drift (t : ℝ) (ht : t ≠ 0) (p : UnitSphere)
    (hp : z p ^ 2 < 1) : p ∉ nonwanderingSet (sphereFamily t) := by
  let f := sphereFamily t
  have dec (q : UnitSphere) : z (f q) ≤ z q := by
    change (z q - mobiusTau t) / (1 - mobiusTau t * z q) ≤ z q
    apply (div_le_iff₀ (den t q)).mpr
    nlinarith [mul_nonneg (params t).1 (sub_nonneg.mpr (bound q))]
  have strict : z (f p) < z p := by
    change (z p - mobiusTau t) / (1 - mobiusTau t * z p) < z p
    apply (div_lt_iff₀ (den t p)).mpr
    nlinarith [mul_pos ((params t).2.2.1 ht) (sub_pos.mpr hp)]
  obtain ⟨c,hc,cp⟩ := exists_between strict
  intro hw
  obtain ⟨n,hn,_,hq,q,hq',rfl⟩ := hw {q | c < z q ∧ z (f q) < c}
    ((isOpen_lt continuous_const cz).inter (isOpen_lt (cz.comp (cf t)) continuous_const)) ⟨cp,hc⟩
  have step (m : ℕ) : z (f^[m] (f q)) < c := by
    induction m with
    | zero => exact hq'.2
    | succ m ih => rw [Function.iterate_succ_apply']; exact lt_of_le_of_lt (dec _) ih
  cases n with
  | zero => omega
  | succ m => exact (step m).not_ge hq.1.le

lemma poles (t : ℝ) (ht : t ≠ 0) :
    nonwanderingSet (sphereFamily t) = ({northPole, southPole} : Set UnitSphere) ∧
    periodicSet (sphereFamily t) = ({northPole, southPole} : Set UnitSphere) := by
  have sub : nonwanderingSet (sphereFamily t) ⊆ ({northPole, southPole} : Set UnitSphere) := by
    intro p hp
    have e := le_antisymm (bound p) (le_of_not_gt (fun h => drift t ht p h hp))
    unfold z at e
    have x : p.val.1 = 0 := by nlinarith [p.property,sq_nonneg p.val.2.1]
    have y : p.val.2.1 = 0 := by nlinarith [p.property]
    rcases sq_eq_one_iff.mp e with h|h
    · left; apply Subtype.ext; exact Prod.ext x (Prod.ext y h)
    · right; apply Subtype.ext; exact Prod.ext x (Prod.ext y h)
  have rev : ({northPole, southPole} : Set UnitSphere) ⊆ periodicSet (sphereFamily t) := by
    have h := (params t).2.1
    have k := (params t).1
    rintro p (rfl|hp)
    · refine ⟨1,by decide,?_⟩
      apply Subtype.ext
      simp [sphereFamily,sphereMapRaw,northPole,div_self (by linarith : 1 - mobiusTau t ≠ 0)]
    · change p = southPole at hp
      subst p
      refine ⟨1,by decide,?_⟩
      apply Subtype.ext
      simp [sphereFamily,sphereMapRaw,southPole]
      apply (div_eq_iff (by linarith)).mpr
      ring
  exact ⟨Set.Subset.antisymm sub (rev.trans (basic _).1),
    Set.Subset.antisymm ((basic _).1.trans sub) rev⟩

lemma noPer (t : ℝ) (p : UnitSphere) (hp : z p ^ 2 < 1) :
    ¬ IsPeriodicPoint (sphereFamily t) p := by
  intro h
  by_cases ht : t = 0
  · subst t
    obtain ⟨n,hn,e⟩ := h
    have H := (orbit p n).1
    rw [e] at H
    have nz : xy p ≠ 0 := by
      intro he
      have x : p.val.1 = 0 := congrArg Complex.re he
      have y : p.val.2.1 = 0 := congrArg Complex.im he
      unfold z at hp
      nlinarith [p.property]
    exact infiniteOrder n hn (mul_right_cancel₀ nz (H.symm.trans (one_mul _).symm))
  exact drift t ht p hp ((basic _).1 h)

lemma homeo (t : ℝ) : ∃ h : UnitSphere ≃ₜ UnitSphere, ∀ p, h p = sphereFamily t p := by
  have C : Continuous flip := by
    unfold flip UnitSphere
    fun_prop
  have F (p : UnitSphere) : flip (flip p) = p := by
    apply Subtype.ext
    simp [flip]
  refine ⟨⟨⟨sphereFamily t, flip ∘ sphereFamily t ∘ flip, invol t, ?_⟩,
    cf t, C.comp ((cf t).comp C)⟩, fun _ => rfl⟩
  intro p
  have H := congrArg flip (invol t (flip p))
  rw [F,F] at H
  exact H

lemma converse {X M : Type} [TopologicalSpace X] [TopologicalSpace M]
    (B : ℕ → Set M) (ho : ∀ n, IsOpen (B n))
    (hb : ∀ U : Set M, IsOpen U → ∀ x ∈ U, ∃ n, x ∈ B n ∧ B n ⊆ U)
    (E : X → M → M) (H : SatisfiesPersistentClosing E) : SatisfiesGDT E := by
  let A := fun n => interior {g | (periodicSet (E g) ∩ B n).Nonempty}
  refine ⟨fun n => A n ∪ (closure (A n))ᶜ, fun n => ⟨isOpen_interior.union isClosed_closure.isOpen_compl, ?_⟩, ?_⟩
  · intro x
    by_cases h : x ∈ closure (A n)
    · exact closure_mono Set.subset_union_left h
    exact subset_closure (Or.inr h)
  intro f hf p hp
  apply mem_closure_iff.mpr
  intro V hv hV
  obtain ⟨n,hn,sub⟩ := hb V hv p hV
  rcases Set.mem_iInter.mp hf n with h|h
  · obtain ⟨q,hq,hbq⟩ := interior_subset h
    exact ⟨q,sub hbq,hq⟩
  obtain ⟨W,hw,⟨g,hg⟩,s,Hg⟩ := H f p hp _ isClosed_closure.isOpen_compl h _ (ho n) hn
  have ha : g ∈ A n := interior_maximal (fun x hx => Hg x hx) hw hg
  exact False.elim (s hg (subset_closure ha))

lemma bridge {X M : Type} [TopologicalSpace X] [BaireSpace X] [TopologicalSpace M]
    (E : X → M → M) (H : SatisfiesGDT E) (f : X) (L : IsOmegaLSC E f) :
    SatisfiesWeakClosingAt E f ∧
    (∀ p ∈ nonwanderingSet (E f), HasLocalConjugacy E f p → SatisfiesPointwiseClosingAt E f p) := by
  have weak : SatisfiesWeakClosingAt E f := by
    obtain ⟨U,hu,sub⟩ := H
    have D := dense_iInter_of_isOpen (fun n => (hu n).1) (fun n => (hu n).2)
    intro p hp W hw hf V hv hV
    obtain ⟨T,ht,hft,A⟩ := L p hp V hv hV
    obtain ⟨g,⟨hg,hgt⟩,gu⟩ := D.inter_open_nonempty _ (hw.inter ht) ⟨f,hf,hft⟩
    obtain ⟨q,hq,hqv⟩ := A g hgt
    exact ⟨g,hg,mem_closure_iff.mp (sub gu hq) V hv hqv⟩
  refine ⟨weak, ?_⟩
  intro p hp C W hw hf
  obtain ⟨T,ht,hft,V,hv,hpv,A⟩ := C W hw hf
  obtain ⟨g,hg,q,hq,n,hn,e⟩ := weak p hp T ht hft V hv hpv
  obtain ⟨r,hr,h,rfl,Hh⟩ := A g hg q hq
  have S : Function.Semiconj h (E g) (E r) := fun x => (Hh x).symm
  exact ⟨r,hr,n,hn,((S.iterate_right n) q).symm.trans (congrArg h e)⟩

end OMA.Aux_mo_248586

open OMA.S_mo_248586 OMA.Aux_mo_248586

theorem OMA.solution : type_of% @OMA.S_mo_248586.main := by
  refine ⟨?_, fun _ _ _ _ _ => bridge, ?_, fun _ _ _ _ _ => converse⟩
  · intro M _ f
    obtain ⟨s,c⟩ := basic f
    exact ⟨s,c,fun h => Set.Subset.antisymm (closure_minimal s c) h, fun h => h.ge⟩
  let V := {p : UnitSphere | z p ^ 2 < 1}
  have vo : IsOpen V := isOpen_lt (cz.pow 2) continuous_const
  have ve : equatorPoint ∈ V := by change (0 : ℝ) ^ 2 < 1; norm_num
  have D := dense_compl_singleton (0 : ℝ)
  refine ⟨cont,homeo,?_,poles,recur,⟨V,vo,ve,?_⟩,?_,?_,?_⟩
  · refine ⟨fun _ => ({0} : Set ℝ)ᶜ,fun _ => ⟨isOpen_compl_singleton,D⟩,?_⟩
    intro t ht
    obtain ⟨h,k⟩ := poles t (Set.mem_iInter.mp ht 0)
    change nonwanderingSet (sphereFamily t) ⊆ closure (periodicSet (sphereFamily t))
    rw [h,k]
    exact subset_closure
  · intro t
    exact Set.eq_empty_of_forall_notMem fun p hp => noPer t p hp.2 hp.1
  · intro H
    obtain ⟨t,_,p,hp,h⟩ := H _ recur Set.univ isOpen_univ trivial V vo ve
    exact noPer t p hp h
  · intro H
    obtain ⟨t,_,h⟩ := H Set.univ isOpen_univ trivial
    exact noPer t _ ve h
  · intro H
    obtain ⟨W,hw,h0,A⟩ := H _ recur V vo ve
    obtain ⟨t,ht,hn⟩ := D.inter_open_nonempty W hw ⟨0,h0⟩
    obtain ⟨p,hp,hv⟩ := A t ht
    exact drift t hn p hv hp

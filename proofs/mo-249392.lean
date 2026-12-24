import OMAStatements.S_mo_249392
open Matrix UpperHalfPlane Filter Topology OMA.S_mo_249392 ModularForm CongruenceSubgroup
open scoped MatrixGroups ModularForm
noncomputable section
namespace Aux249
variable {N p : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N)
abbrev Form (N : ℕ) := ModularForm (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) 1
variable (E : Form N)
open scoped Pointwise
open ArithmeticFunction LSeries
lemma coeff (hp : p.Prime) (hψ : ψ (p : ZMod N) = 1) (n : ℕ) :
    coefficient ψ (p*n) = 2 * coefficient ψ n -
      (if p ∣ n then coefficient ψ (n/p) else 0) := by
  by_cases hn : n = 0
  · simp [hn]; ring
  have H (k : ℕ) : ψ.zetaMul (p^k) = k+1 := by
    rw [DirichletCharacter.zetaMul, coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
    simp [
      toArithmeticFunction, hp.ne_zero, hψ]
  obtain ⟨k,m,hm,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  have M (j : ℕ) : coefficient ψ (p^j*m) = (j+1 : ℂ) * ψ.zetaMul m := by
    have m0 : m ≠ 0 := by rintro rfl; simp at hm
    rw [coefficient, if_neg (mul_ne_zero (pow_ne_zero _ hp.ne_zero) m0),
      ψ.isMultiplicative_zetaMul.map_mul_of_coprime ((hp.coprime_iff_not_dvd.mpr hm).pow_left _), H]
  rw [← mul_assoc, ← pow_succ', M, M]
  cases k with
  | zero => simp [hm]; ring_nf; simp
  | succ k =>
    rw [pow_succ', mul_assoc, if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp.pos, M]
    push_cast
    ring

open SlashInvariantFormClass
def C (g : SL(2,ℤ)) := valueAtInfty (⇑E ∣[(1:ℤ)] g)
lemma clim (g : SL(2,ℤ)) : Tendsto (⇑E ∣[(1:ℤ)] g) atImInfty (𝓝 (C E g)) := by
  have aux {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (f : ModularForm Γ 1) :
      Tendsto f atImInfty (𝓝 (valueAtInfty f)) := by
    have hh : 0 < Γ.strictWidthInfty := Γ.strictWidthInfty_pos_iff.mpr Fact.out
    have hΓ := Γ.strictWidthInfty_mem_strictPeriods
    have ha := ModularFormClass.analyticAt_cuspFunction_zero f hh hΓ
    rw [← cuspFunction_apply_zero hh ha (periodic_comp_ofComplex f hΓ)]
    exact (ha.continuousAt.tendsto.comp (qParam_tendsto_atImInfty hh)).congr
      (fun z => SlashInvariantFormClass.eq_cuspFunction f z hΓ hh.ne')
  rw [C, SL_slash, ← ModularForm.coe_translate]
  have hi : (ConjAct.toConjAct (g : GL (Fin 2) ℝ)⁻¹ • (Gamma1 N : Subgroup (GL (Fin 2) ℝ))).IsArithmetic := by
    simpa [(show Rat.castHom ℝ = algebraMap ℚ ℝ by rfl), map_inv, SpecialLinearGroup.map_mapGL]
      using! Subgroup.IsArithmetic.conj (Gamma1 N) (SpecialLinearGroup.mapGL ℚ g)⁻¹
  exact @aux _ hi _

def up (p : ℕ) (z : ℍ) := ofComplex ((p : ℂ)*z)
def dn (p : ℕ) (i : ℤ) (z : ℍ) := ofComplex (((z : ℂ)+i)/p)
lemma cup (hp : p.Prime) (z : ℍ) : (up p z : ℂ) = p*(z:ℂ) := by
  have := hp.pos
  rw [up, ofComplex_apply_of_im_pos]
  simp; positivity
lemma cdn (hp : p.Prime) (i : ℤ) (z : ℍ) : (dn p i z : ℂ) = ((z:ℂ)+i)/p := by
  have := hp.pos
  rw [dn, ofComplex_apply_of_im_pos]
  rw [div_eq_mul_inv]; simp; positivity

lemma hecke (hp : p.Prime) (hψ : ψ (p : ZMod N) = 1)
    (he : ∀ z, HasSum (fun n => coefficient ψ n * qParameter z ^ n) (E z)) (z : ℍ) :
    ∑ i ∈ Finset.range p, E (dn p i z) = p * (2 * E z - E (up p z)) := by
  have pn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  let w := 2 * (Real.pi : ℂ) * Complex.I
  let r := Complex.exp (w / p)
  let t := Complex.exp (w * (z:ℂ) / p)
  have hr : IsPrimitiveRoot r p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have ht : t^p = qParameter z := by
    unfold t
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ pn]
    rfl
  have hu : qParameter (up p z) = qParameter z ^ p := by
    unfold qParameter
    rw [cup hp, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hd (i : ℕ) : qParameter (dn p i z) = t * r^i := by
    change Complex.exp (w * (dn p i z : ℂ)) = _
    unfold t r
    rw [cdn hp, ← Complex.exp_nat_mul, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  have hs := hasSum_sum (s := Finset.range p) (fun (i : ℕ) _ => he (dn p i z))
  let F := fun n => coefficient ψ n * t^n * ∑ i ∈ Finset.range p, (r^n)^i
  have hf : HasSum F (∑ i ∈ Finset.range p, E (dn p i z)) := by
    convert hs using 1
    funext n
    unfold F
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hd, mul_pow, ← pow_mul, mul_comm n i, pow_mul, mul_assoc]
  have inj := mul_right_injective₀ hp.ne_zero
  have h0 (n : ℕ) (hn : n ∉ Set.range (p * ·)) : F n = 0 := by
    have hne : r^n ≠ 1 := fun h => hn (by obtain ⟨k,hk⟩ := (hr.pow_eq_one_iff_dvd n).mp h; exact ⟨k,hk.symm⟩)
    have h := geom_sum_mul (r^n) p
    rw [← pow_mul, mul_comm n p, pow_mul, hr.pow_eq_one, one_pow, sub_self] at h
    exact mul_eq_zero_of_right _ ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne))
  let G := fun n => (if p ∣ n then coefficient ψ (n/p) else 0) * qParameter z ^ n
  have hg : HasSum G (E (up p z)) := by
    apply (inj.hasSum_iff (fun n hn => show G n = 0 from by
      have h : ¬p ∣ n := fun ⟨k,hk⟩ => hn ⟨k,hk.symm⟩
      simp [G,h])).mp
    convert he (up p z) using 1
    funext n
    simp [G, Nat.mul_div_cancel_left _ hp.pos, hu, pow_mul]
  apply ((inj.hasSum_iff h0).mpr hf).unique
  convert! (((he z).mul_left 2).sub hg).mul_left (p:ℂ) using 1
  funext n
  simp [F, G, pow_mul, hr.pow_eq_one, ht, coeff ψ hp hψ]
  split <;> ring

lemma sl (g : SL(2,ℤ)) (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[(1:ℤ)] g) z = f (g • z) / ((g 1 0 : ℂ)*z+g 1 1) := by
  simp [SL_slash_apply,denom,div_eq_mul_inv]
lemma act (g : SL(2,ℤ)) (z : ℍ) :
    ((g • z : ℍ) : ℂ) = ((g 0 0 : ℂ)*z+g 0 1) / ((g 1 0 : ℂ)*z+g 1 1) := by
  rw [coe_specialLinearGroup_apply]
  simp
lemma td (hp : p.Prime) (i : ℤ) : Tendsto (dn p i) atImInfty atImInfty := by
  rw [atImInfty, tendsto_comap_iff]
  have h : Tendsto im (comap im atTop) atTop := tendsto_comap
  refine (h.atTop_div_const (show (0:ℝ) < p by exact_mod_cast hp.pos)).congr fun z => ?_
  simp [Function.comp, ← UpperHalfPlane.coe_im, cdn hp, div_eq_mul_inv]
  left
  have pn : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp
lemma tu (hp : p.Prime) : Tendsto (up p) atImInfty atImInfty := by
  rw [atImInfty, tendsto_comap_iff]
  have h : Tendsto im (comap im atTop) atTop := tendsto_comap
  refine (h.const_mul_atTop (show (0:ℝ) < p by exact_mod_cast hp.pos)).congr fun z => ?_
  simp [Function.comp, ← UpperHalfPlane.coe_im, cup hp]

def row (N : ℕ) (g : SL(2,ℤ)) : ZMod N × ZMod N := (g 1 0,g 1 1)
omit [NeZero N] in
lemma same (g h : SL(2,ℤ)) (e : row N g = row N h) : C E g = C E h := by
  have hm : g*h⁻¹ ∈ Gamma1 N := by
    have hg := g.det_coe
    have hh := h.det_coe
    rw [det_fin_two] at hg hh
    have eg := congrArg (Int.cast : ℤ → ZMod N) hg
    have eh := congrArg (Int.cast : ℤ → ZMod N) hh
    simp [row] at e
    rw [Gamma1_mem]
    simp [Matrix.two_mul_expl, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    push_cast at eg eh
    rw [e.1,e.2] at eg ⊢
    constructor
    · linear_combination eg
    constructor
    · linear_combination eh
    · ring
  have eq := SlashInvariantFormClass.slash_action_eq E _ (show (SpecialLinearGroup.mapGL ℝ (g*h⁻¹)) ∈
    (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) from ⟨_,hm,rfl⟩)
  unfold C
  rw [show g = g*h⁻¹*h by group, SlashAction.slash_mul]
  change valueAtInfty ((⇑E ∣[(1:ℤ)] SpecialLinearGroup.mapGL ℝ (g*h⁻¹)) ∣[(1:ℤ)] h) = _
  rw [eq]

def V (p : ℕ) (g : SL(2,ℤ)) := (fun z => E (up p z)) ∣[(1:ℤ)] g
lemma prev (hp : p.Prime) (g : SL(2,ℤ)) (hg : g ∈ Gamma0 p) :
    ∃ h : SL(2,ℤ), (p:ℤ)*h 1 0 = g 1 0 ∧ h 1 1 = g 1 1 ∧
      Tendsto (V E p g) atImInfty (𝓝 (C E h)) := by
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hg)
  let h : SL(2,ℤ) := ⟨!![g 0 0, (p:ℤ)*g 0 1; c, g 1 1], by
    have H := g.det_coe
    rw [det_fin_two,hc] at H
    simp [det_fin_two]
    linear_combination H⟩
  refine ⟨h,hc.symm,rfl, ((clim E h).comp (tu hp)).congr fun z => ?_⟩
  rw [Function.comp_apply, V, sl, sl]
  have den : (h 1 0 : ℂ)*(up p z : ℂ)+h 1 1 = (g 1 0 : ℂ)*z+g 1 1 := by
    simp [cup hp,h,hc]
    ring
  rw [den]
  congr 2
  apply UpperHalfPlane.ext
  rw [act,den,cup hp, cup hp, act]
  simp [h]
  ring

lemma child (hp : p.Prime) (hn : ¬ p ∣ N) (g : SL(2,ℤ)) (hg : g ∈ Gamma0 p) (i : ℤ) :
    ∃ h : SL(2,ℤ), h 1 0 = (p:ℤ)*g 1 0 ∧ (h 1 1 : ZMod N) = g 1 1 ∧
      Tendsto ((fun z => E (dn p i z)) ∣[(1:ℤ)] g) atImInfty (𝓝 (C E h)) := by
  let : Fact p.Prime := ⟨hp⟩
  have hc := Gamma0_mem.mp hg
  have ha : (g 0 0 : ZMod p) ≠ 0 := by
    have H := g.det_coe
    rw [det_fin_two] at H
    have H' := congrArg (Int.cast : ℤ → ZMod p) H
    intro he
    simp [hc,he] at H'
  let r : ZMod p := ((g 0 1 : ZMod p)+i*g 1 1) / ((g 0 0 : ZMod p)*N)
  let t : ℤ := N * (r.val : ℤ)
  have ht : (t : ZMod N) = 0 := by simp [t]
  have hk : (p : ℤ) ∣ g 0 1+i*g 1 1-(g 0 0+i*g 1 0)*t := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [hc,t,sub_eq_zero]
    rw [← mul_assoc]
    exact (mul_div_cancel₀ _ (mul_ne_zero ha (mt (ZMod.natCast_eq_zero_iff N p).mp hn))).symm
  obtain ⟨k,hk⟩ := hk
  let h : SL(2,ℤ) := ⟨!![g 0 0+i*g 1 0,k; (p:ℤ)*g 1 0,g 1 1-g 1 0*t], by
    have H := g.det_coe
    rw [det_fin_two] at H
    simp [det_fin_two]
    linear_combination H + g 1 0 * hk⟩
  refine ⟨h,rfl,by simp [h,ht], ((clim E h).comp (td hp t)).congr fun z => ?_⟩
  rw [Function.comp_apply, sl, sl]
  have pn : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have den : (h 1 0 : ℂ)*(dn p t z : ℂ)+h 1 1 = (g 1 0 : ℂ)*z+g 1 1 := by
    simp [cdn hp,h]
    field_simp
    ring
  rw [den]
  congr 2
  apply UpperHalfPlane.ext
  rw [act,den,cdn hp,cdn hp,act]
  have H := congrArg (Int.cast : ℤ → ℂ) hk
  push_cast at H
  have D : (g 1 0 : ℂ)*z+g 1 1 ≠ 0 := by
    simpa [denom] using denom_ne_zero (g : GL (Fin 2) ℝ) z
  simp only [h, of_apply, cons_val_zero, cons_val_one]
  push_cast
  field_simp
  linear_combination -H

lemma step (hp : p.Prime) (hn : ¬ p ∣ N) (hψ : ψ (p : ZMod N) = 1)
    (he : ∀ z, HasSum (fun n => coefficient ψ n * qParameter z ^ n) (E z))
    (g : SL(2,ℤ)) (hg : g ∈ Gamma0 p) (x : ℂ)
    (hx : Tendsto (V E p g) atImInfty (𝓝 x)) :
    ∃ h : SL(2,ℤ), h ∈ Gamma0 p ∧ C E h = 2*C E g - x ∧
      Tendsto (V E p h) atImInfty (𝓝 (C E g)) := by
  obtain ⟨h,hc,hd,_⟩ := child E hp hn g hg 0
  have hh : h ∈ Gamma0 p := by rw [Gamma0_mem,hc]; simp
  obtain ⟨k,hk,hkd,hl⟩ := prev E hp h hh
  rw [hc] at hk
  have ke := mul_left_cancel₀ (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne_zero) hk
  rw [same E k g (by simp [row,ke,hkd,hd])] at hl
  refine ⟨h,hh,?_,hl⟩
  have H (i : ℕ) : Tendsto ((fun z => E (dn p i z)) ∣[(1:ℤ)] g) atImInfty (𝓝 (C E h)) := by
    obtain ⟨u,uc,ud,ul⟩ := child E hp hn g hg i
    rwa [same E h u (by simp [row,hc,uc,hd,ud])]
  have Hs := tendsto_finset_sum (Finset.range p) (fun i _ => H i)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at Hs
  apply mul_left_cancel₀ (show (p:ℂ) ≠ 0 by exact_mod_cast hp.ne_zero)
  apply tendsto_nhds_unique Hs
  refine ((((clim E g).const_mul 2).sub hx).const_mul (p:ℂ)).congr fun z => ?_
  simp only [V,sl,← Finset.sum_div,hecke ψ E hp hψ he]
  ring

lemma finish (hp : p.Prime) (hn : ¬ p ∣ N) (hψ : ψ (p : ZMod N) = 1)
    (he : ∀ z, HasSum (fun n => coefficient ψ n * qParameter z ^ n) (E z))
    (g : SL(2,ℤ)) (hg : g ∈ Gamma0 p) :
    IsZeroAtImInfty (stabilization p E ∣[(1:ℤ)] g) := by
  obtain ⟨k,_,_,hl⟩ := prev E hp g hg
  let d := C E g - C E k
  have seq (n : ℕ) : ∃ h : SL(2,ℤ), h ∈ Gamma0 p ∧ C E h = C E g + n*d ∧
      Tendsto (V E p h) atImInfty (𝓝 (C E k + n*d)) := by
    induction n with
    | zero => exact ⟨g,hg,by simp,by simpa using hl⟩
    | succ n ih =>
      obtain ⟨h,hh,hc,ht⟩ := ih
      obtain ⟨u,hu,uc,ut⟩ := step ψ E hp hn hψ he h hh _ ht
      refine ⟨u,hu,?_,?_⟩
      · rw [uc,hc]
        unfold d
        push_cast
        ring
      · rw [show C E k + ((n+1:ℕ):ℂ)*d = C E h by rw [hc]; unfold d; push_cast; ring]
        exact ut
  choose f hf using seq
  have hd : d = 0 := by
    by_contra hne
    have hi : Function.Injective (fun n => row N (f n)) := by
      intro m n e
      have eq := same E (f m) (f n) e
      rw [(hf m).2.1,(hf n).2.1] at eq
      exact_mod_cast mul_right_cancel₀ hne (add_left_cancel eq)
    letI : Finite ℕ := Finite.of_injective _ hi
    exact not_finite ℕ
  have L := (clim E g).sub hl
  rw [show C E g - C E k = 0 from hd] at L
  unfold IsZeroAtImInfty ZeroAtFilter
  refine L.congr fun z => ?_
  simp only [V, sl, stabilization, up, sub_div]
end Aux249

theorem OMA.solution : type_of% @OMA.S_mo_249392.main := by
  intro N p inst hp hn ψ _ _ hψ E he g hg
  exact Aux249.finish ψ E hp hn hψ he g hg

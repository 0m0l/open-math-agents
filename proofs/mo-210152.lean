import OMAStatements.S_mo_210152
import Mathlib

/-!
# Three zero-real periods and a Picard–Lefschetz obstruction

Source: https://mathoverflow.net/questions/210152/can-every-hyperelliptic-genus-3-surface-be-minimally-immersed-in-flat-t3
Credit: @Cameron-Lyons

For the marked genus-three pencil in the statement the three
components of ω = (1−x², i(1+x²), 2x) dx/y span the holomorphic
differentials. In particular, any minimal immersion gives Aω with
A a complex similarity. The integral cycles with zero real period
contain a triple c whose periods are a complex basis. There are
countably many possible triples, even when the target lattice varies.

Fix a triple and a twist meeting its first cycle. Write pᵢ for the
three period columns and wᵢ for the integral twist coefficients.
The combination b = w₀p₁ − w₁p₀ is invariant under the twist.
Where the triple works, all A pᵢ and A b are purely imaginary,
and b is nonzero. The three ratios (p₀·pᵢ)/(b·b) are therefore real.

If the locus of this triple were dense in any disk, take a smaller
disk about a working point where the denominator stays nonzero.
Open mapping and analytic continuation give global identities
p₀·pᵢ = aᵢ b·b with constant coefficients. Compare the two loop
directions pᵢ ↦ pᵢ ± wᵢ v at the working point. Subtracting yields
w₀ v·pᵢ + wᵢ v·p₀ = 0. First use i = 0 and then the other two
indices. This forces v to be orthogonal to a basis, contradicting
the nonzero period of the vanishing cycle.

For the topological input, choose arcs with mutually disjoint
interiors and distinct tangent rays at the moving branch point.
Their lifts meet pairwise once there by the square-root coordinate.
The first six already have nonsingular intersection matrix mod 2.
Circling an endpoint is a full braid in a small disk containing
the arc. Its lift is a double twist of the annulus covering that
disk. The opposite braid gives the inverse. Equivalently the local
node smoothing parameter is the square of the branch separation.
Under transport on the universal cover these give the fixed linear
changes in the definition of twists.
-/

namespace OMA.S_mo_210152

open Set Function Filter Topology Matrix
open scoped Classical BigOperators ComplexConjugate

noncomputable section

/-! ## A nonisotropic period fixed by the twist -/

def fixedPeriod (P : Periods) (c : I3 → Cycle) (w : Cycle → ℤ) (z : ℂ) : Vec :=
  (w (c 0) : ℂ) • P z (c 1) - (w (c 1) : ℂ) • P z (c 0)

def den (P : Periods) (c : I3 → Cycle) (w : Cycle → ℤ) (z : ℂ) :=
  fixedPeriod P c w z ⬝ᵥ fixedPeriod P c w z

def gram (P : Periods) (c : I3 → Cycle) (i : I3) (z : ℂ) :=
  P z (c 0) ⬝ᵥ P z (c i)

lemma imaginary_real {a b : Vec} (ha : star a = -a) (hb : star b = -b) :
    star (a ⬝ᵥ b) = a ⬝ᵥ b := by
  rw [← star_dotProduct_star, ha, hb, neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_comm]

open scoped ComplexOrder in
lemma imaginary_nonnull {a : Vec} (ha : star a = -a) (hne : a ≠ 0) : a ⬝ᵥ a ≠ 0 := by
  intro h
  apply hne
  rw [← dotProduct_star_self_eq_zero, ha, neg_dotProduct, h, neg_zero]

lemma fixed_ne {P : Periods} {c : I3 → Cycle} {w : Cycle → ℤ} {z : ℂ}
    (h : closes P c z) (hw : w (c 0) ≠ 0) : fixedPeriod P c w z ≠ 0 := by
  obtain ⟨b,hb⟩ := h.1
  intro h0
  rw [fixedPeriod, ← hb, ← hb] at h0
  have e := congrArg (fun v => b.repr v 1) h0
  simp [Module.Basis.repr_self] at e
  exact hw e

lemma normalizer {P : Periods} {c : I3 → Cycle} {w : Cycle → ℤ} {z : ℂ}
    (h : closes P c z) (hw : w (c 0) ≠ 0) :
    den P c w z ≠ 0 ∧ ∀ i, (gram P c i z / den P c w z).im = 0 := by
  have ne := fixed_ne h hw
  obtain ⟨A,s,hs,sim,hi⟩ := h.2
  have pure : star (A (fixedPeriod P c w z)) = -A (fixedPeriod P c w z) := by
    simp only [fixedPeriod, map_sub, map_smul, star_sub, star_smul, hi, star_intCast, smul_neg]
    abel
  have nd := imaginary_nonnull pure (A.map_ne_zero_iff.mpr ne)
  rw [sim] at nd
  refine ⟨right_ne_zero_of_mul nd, fun i => Complex.conj_eq_iff_im.mp ?_⟩
  change star (_ / _) = _
  rw [← mul_div_mul_left _ _ hs, star_div₀]
  unfold gram den
  rw [← sim, ← sim, imaginary_real (hi _) (hi _), imaginary_real pure pure]

/-! ## Holomorphic scalar products -/

section

variable {P : Periods} {Ω : Set ℂ}

lemma fixed_analytic (h : family Ω P) (c : I3 → Cycle) (w : Cycle → ℤ) (i : I3) :
    AnalyticOnNhd ℂ (fun z => fixedPeriod P c w z i) Ω := by
  have ht := h.2.2.1
  exact (analyticOnNhd_const.mul (ht (c 1) i)).sub (analyticOnNhd_const.mul (ht (c 0) i))

lemma den_analytic (h : family Ω P) (c : I3 → Cycle) (w : Cycle → ℤ) :
    AnalyticOnNhd ℂ (den P c w) Ω := by
  intro z hz
  exact Finset.analyticAt_fun_sum (f := fun i x =>
      fixedPeriod P c w x i * fixedPeriod P c w x i) Finset.univ
    (fun i _ => (fixed_analytic h c w i z hz).mul (fixed_analytic h c w i z hz))

lemma gram_analytic (h : family Ω P) (c : I3 → Cycle) (i : I3) :
    AnalyticOnNhd ℂ (gram P c i) Ω := by
  intro z hz
  exact Finset.analyticAt_fun_sum (f := fun j x => P x (c 0) j * P x (c i) j) Finset.univ
    (fun j _ => (h.2.2.1 _ j z hz).mul (h.2.2.1 _ j z hz))

end

/-! ## From real quotients on a dense set to identities on the whole domain -/

lemma real_quotient {Ω S : Set ℂ} {f g : ℂ → ℂ}
    (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) (hf : AnalyticOnNhd ℂ f Ω)
    (hg : AnalyticOnNhd ℂ g Ω) (hr : ∀ x ∈ S, (f x / g x).im = 0)
    {z : ℂ} (hz : z ∈ Ω) (hd : g z ≠ 0) (hs : z ∈ interior (closure S)) :
    ∃ c : ℂ, ∀ x ∈ Ω, f x = c * g x := by
  have hn : ∀ᶠ y in 𝓝 z, g y ≠ 0 := (hg z hz).continuousAt.eventually_ne hd
  obtain ⟨r,hr0,hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (hΩ.mem_nhds hz) (mem_interior_iff_mem_nhds.mp hs)) hn)
  let U := Metric.ball z r
  have hU : U ⊆ Ω := fun x hx => (hsub hx).1.1
  have hne : ∀ x ∈ U, g x ≠ 0 := fun x hx => (hsub hx).2
  have ha := (hf.mono hU).div (hg.mono hU) hne
  have hreal : ∀ x ∈ U, (f x / g x).im = 0 := by
    intro x hx
    have ct : ContinuousAt (fun a => (f a / g a).im) x :=
      Complex.continuous_im.continuousAt.comp (ha x hx).continuousAt
    have hh : (f x / g x).im ∈ closure ({0} : Set ℝ) :=
      ct.continuousWithinAt.mem_closure (hsub hx).1.2 (fun y hy => hr y hy)
    simpa using hh
  have conn : IsConnected U :=
    ⟨⟨z,Metric.mem_ball_self hr0⟩,(convex_ball z r).isPreconnected⟩
  obtain ⟨c,eq⟩ := ha.eq_const_of_im_eq_const hreal Metric.isOpen_ball conn
  refine ⟨c,?_⟩
  have he : f =ᶠ[𝓝 z] (fun y => c * g y) := by
    filter_upwards [Metric.ball_mem_nhds z hr0] with y hy
    exact (div_eq_iff (hne y hy)).mp (eq y hy)
  have heq := hf.eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const.mul hg) hc hz he
  exact fun x hx => heq hx

/-! ## Opposite transvections and the bilinear form -/

section

variable {P : Periods} {c : I3 → Cycle} {w : Cycle → ℤ} {z u t : ℂ} {v : Vec}

lemma fixed_after
    (move : ∀ a, P u a = P z a + (w a : ℂ) • v ∧ P t a = P z a - (w a : ℂ) • v) :
    den P c w u = den P c w z ∧ den P c w t = den P c w z := by
  have e1 : fixedPeriod P c w u = fixedPeriod P c w z := by
    ext i
    simp only [fixedPeriod, (move _).1, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have e2 : fixedPeriod P c w t = fixedPeriod P c w z := by
    ext i
    simp only [fixedPeriod, (move _).2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [den, e1, e2, and_self]

lemma pair_difference
    (move : ∀ a, P u a = P z a + (w a : ℂ) • v ∧ P t a = P z a - (w a : ℂ) • v)
    (i : I3) (h : gram P c i u = gram P c i t) :
    (w (c 0) : ℂ) * (v ⬝ᵥ P z (c i)) + (w (c i) : ℂ) * (v ⬝ᵥ P z (c 0)) = 0 := by
  simp only [gram, (move _).1, (move _).2, add_dotProduct, dotProduct_add, sub_dotProduct,
    dotProduct_sub, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    dotProduct_comm (P z (c 0)) v] at h
  linear_combination h / 2

lemma orthogonal_zero (b : Module.Basis I3 ℂ Vec) (h : ∀ i, v ⬝ᵥ b i = 0) : v = 0 := by
  have hz (x : Vec) : v ⬝ᵥ x = 0 := by
    rw [← b.sum_repr x, dotProduct_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [dotProduct_smul, h, smul_zero]
  funext i
  simpa using hz (Pi.single i 1)

end

/-! ## No period triple works densely in an open set -/

section

variable {P : Periods} {Ω : Set ℂ}

def locus (Ω : Set ℂ) (P : Periods) (c : I3 → Cycle) := {z ∈ Ω | closes P c z}

lemma no_interior (hf : family Ω P) (c : I3 → Cycle) (z : ℂ)
    (hz : z ∈ Ω) (hc : closes P c z)
    (hs : z ∈ interior (closure (locus Ω P c))) : False := by
  obtain ⟨b,hb⟩ := hc.1
  have ha : c 0 ≠ 0 := by
    intro he
    apply b.ne_zero 0
    rw [hb, he, hf.2.2.2.1 z hz]
  obtain ⟨w,hw,loops⟩ := hf.2.2.2.2 _ ha
  obtain ⟨u,hu,t,ht,v,hv,move⟩ := loops z hz
  obtain ⟨eu,et⟩ := fixed_after (c := c) move
  have pair (i : I3) :
      (w (c 0) : ℂ) * (v ⬝ᵥ P z (c i)) + (w (c i) : ℂ) * (v ⬝ᵥ P z (c 0)) = 0 := by
    obtain ⟨a,h⟩ := real_quotient hf.1 hf.2.1.isPreconnected (gram_analytic hf c i)
      (den_analytic hf c w) (S := locus Ω P c)
      (fun x hx => (normalizer hx.2 hw).2 i) hz (normalizer hc hw).1 hs
    apply pair_difference move
    rw [h u hu, h t ht, eu, et]
  have he : (w (c 0) : ℂ) ≠ 0 := by exact_mod_cast hw
  have e0 : v ⬝ᵥ P z (c 0) = 0 := by
    apply (mul_eq_zero.mp (show (w (c 0) : ℂ) * (v ⬝ᵥ P z (c 0)) = 0 by
      linear_combination pair 0 / 2)).resolve_left he
  apply hv
  apply orthogonal_zero b
  intro i
  rw [hb]
  have hi := pair i
  rw [e0, mul_zero, add_zero] at hi
  exact (mul_eq_zero.mp hi).resolve_left he

lemma thin (hf : family Ω P) (c : I3 → Cycle) : IsNowhereDense (locus Ω P c) := by
  change interior (closure (locus Ω P c)) = ∅
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨z,hz,hΩ,hc⟩ := mem_closure_iff.mp (interior_subset hx) _ isOpen_interior hx
  exact no_interior hf c z hΩ hc hz

end

/-! ## Countably many triples and Baire category -/

theorem exception (Ω : Set ℂ) (P : Periods) (hf : family Ω P) :
    IsMeagre {z ∈ Ω | periodic P z} ∧ ∃ z ∈ Ω, ¬periodic P z := by
  have union_eq : {z ∈ Ω | periodic P z} = ⋃ c, locus Ω P c := by
    ext z
    simp only [Set.mem_ofPred_eq, periodic, mem_iUnion, locus]
    exact ⟨fun ⟨hz,c,h⟩ => ⟨c,hz,h⟩, fun ⟨c,hz,h⟩ => ⟨hz,c,h⟩⟩
  have hm : IsMeagre {z ∈ Ω | periodic P z} := by
    rw [union_eq]
    exact isMeagre_iUnion fun c => (thin hf c).isMeagre
  refine ⟨hm,?_⟩
  by_contra! h
  have heq : {z ∈ Ω | periodic P z} = Ω :=
    Set.Subset.antisymm (fun _ hz => hz.1) (fun z hz => ⟨hz,h z hz⟩)
  rw [heq] at hm
  exact not_isMeagre_of_isOpen hf.1 hf.2.1.nonempty hm

end

end OMA.S_mo_210152

theorem OMA.solution : type_of% @OMA.S_mo_210152.main := by
  exact OMA.S_mo_210152.exception

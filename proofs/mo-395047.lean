import OMAStatements.S_mo_395047

/-!
Source: https://mathoverflow.net/questions/395047
Credit: @Cameron-Lyons (Codex)

Take d = -17/4. Compare polynomial local equations at the vertices
and the open sides of the exceptional triangle. The residual unit
on each punctured line is a Laurent monomial. Its leading coefficients
at the two ends agree after removing coordinate powers. Transport
around the triangle forces (-2)^m = 1 for a Cartier multiple of
the line, which rules out all m > 0.
-/

namespace OMA.S_mo_395047
noncomputable section
open Polynomial Filter Topology
open scoped Classical



variable {G f : Form} {a b c m : ℕ} {U V W : Fraction}

lemma punctured : ∀ᶠ x : ℂ in 𝓝[≠] (0:ℂ), x ≠ 0 := self_mem_nhdsWithin

lemma near_eq {p q : ℂ → ℂ} (hp : ContinuousAt p 0) (hq : ContinuousAt q 0)
    (h : p =ᶠ[𝓝[≠] (0:ℂ)] q) : p 0 = q 0 :=
  tendsto_nhds_unique_of_eventuallyEq (hp.tendsto.mono_left nhdsWithin_le_nhds)
    (hq.tendsto.mono_left nhdsWithin_le_nhds) h

lemma near_poly {p q : ℂ[X]}
    (h : ∀ᶠ z in 𝓝[≠] (0:ℂ), eval z p = eval z q) : p = q := by
  apply eq_of_infinite_eval_eq
  intro hf
  have he : ∀ᶠ z in 𝓝[≠] (0:ℂ), eval z p ≠ eval z q := by
    apply (nhdsNE_le_cofinite 0)
    rw [mem_cofinite]
    exact hf.subset (fun _ h => Classical.byContradiction h)
  obtain ⟨_,hx,hy⟩ := (h.and he).exists
  exact hy hx

lemma monomial_of_nonvanishing (p : ℂ[X]) (hp : ∀ x : ℂ, x ≠ 0 → eval x p ≠ 0) :
    ∃ (d : ℂ) (n : ℕ), d ≠ 0 ∧ p = C d * X^n := by
  have hn : p ≠ 0 := by
    intro he
    exact hp 1 one_ne_zero (by simp [he])
  refine ⟨_,p.roots.card,leadingCoeff_ne_zero.mpr hn,?_⟩
  have he : p.roots.map (fun x => X - C x) = p.roots.map (fun _ => (X : ℂ[X])) := by
    apply Multiset.map_congr rfl
    intro x hx
    have hz : x = 0 := by
      by_contra h
      exact hp x h ((mem_roots hn).mp hx)
    simp [hz]
  have hr := (IsAlgClosed.splits p).eq_prod_roots
  rw [he,Multiset.map_const',Multiset.prod_replicate] at hr
  exact hr

def axis (p : Poly) : ℂ[X] :=
  MvPolynomial.eval₂Hom C ![X,0,0] p

lemma eval_axis (p : Poly) (s : ℂ) : eval s (axis p) = val p s 0 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [axis,val]
  | add p q hp hq =>
    simp only [axis,val] at *
    rw [map_add,eval_add,hp,hq,map_add]
  | mul_X p i hp =>
    simp only [axis,val] at *
    rw [map_mul,eval_mul,hp,map_mul]
    fin_cases i <;> simp

lemma cval (p : Poly) {u v t : ℂ → ℂ} (hu : ContinuousAt u 0) (hv : ContinuousAt v 0)
    (ht : ContinuousAt t 0) : ContinuousAt (fun x => val p (u x) (v x) (t x)) 0 := by
  refine (MvPolynomial.continuous_eval p).continuousAt.comp
    (f:=fun x => ![u x,v x,t x]) ?_
  rw [continuousAt_pi]
  intro i
  fin_cases i
  · exact hu
  · exact hv
  · exact ht

/-- Multipliers of powers are determined at the origin, independently
of the unknown orders of the powers. -/
lemma leading_compare {p q : ℂ → ℂ} (hp : ContinuousAt p 0) (hq : ContinuousAt q 0)
    (hp0 : p 0 ≠ 0) (hq0 : q 0 ≠ 0)
    (he : ∀ᶠ z in 𝓝[≠] (0:ℂ), z^a * p z = z^b * q z) : p 0 = q 0 := by
  have hle {r s : ℂ → ℂ} {i j : ℕ} (hr : ContinuousAt r 0) (hs : ContinuousAt s 0)
      (hr0 : r 0 ≠ 0) (hij : i ≤ j)
      (h : ∀ᶠ z in 𝓝[≠] (0:ℂ), z^i * r z = z^j * s z) : r 0 = s 0 := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hij
    have e : r 0 = (0:ℂ)^l * s 0 := by
      refine near_eq (q:=fun z => z^l * s z) hr (by fun_prop) ?_
      filter_upwards [punctured,h] with z hz h'
      apply mul_left_cancel₀ (pow_ne_zero i hz)
      rw [h',pow_add,mul_assoc]
    by_cases hl : l = 0
    · simpa [hl] using e
    · rw [zero_pow hl,zero_mul] at e
      exact (hr0 e).elim
  rcases le_total a b with h|h
  · exact hle hp hq hp0 h he
  · exact (hle hq hp hq0 h (he.mono fun _ he' => he'.symm)).symm

lemma compatible_units (A B : ℂ[X]) (hb : B ≠ 0)
    (h : ∀ x : ℂ, x ≠ 0 → ∃ P Q : ℂ[X], eval x P ≠ 0 ∧ eval x Q ≠ 0 ∧ A*Q = B*P) :
    ∃ (d : ℂ) (l r : ℕ), d ≠ 0 ∧
      ∀ x : ℂ, x ≠ 0 → eval x A * x^r = eval x B * (d * x^l) := by
  obtain ⟨P,Q,hA,hB,hg⟩ := extract_gcd A B
  have hG : GCDMonoid.gcd A B ≠ 0 := by
    intro he
    exact hb (hB.trans (by rw [he,zero_mul]))
  generalize hgg : GCDMonoid.gcd A B = J at hA hB hG
  have hc : IsCoprime P Q :=
    isRelPrime_iff_isCoprime.mp (fun _ h1 h2 => isUnit_of_dvd_unit (dvd_gcd h1 h2) hg)
  have hu (x : ℂ) (hx : x ≠ 0) : eval x P ≠ 0 ∧ eval x Q ≠ 0 := by
    obtain ⟨E,F,hE,hF,he⟩ := h x hx
    rw [hA,hB,mul_assoc,mul_assoc] at he
    have ee := congrArg (eval x) (mul_left_cancel₀ hG he)
    rw [eval_mul,eval_mul] at ee
    obtain ⟨u,v,huv⟩ := hc
    have huv' := congrArg (eval x) huv
    rw [eval_add,eval_mul,eval_mul,eval_one] at huv'
    constructor
    · intro hp
      rw [hp,zero_mul] at ee
      have hq := (mul_eq_zero.mp ee.symm).resolve_right hE
      simp [hp,hq] at huv'
    · intro hq
      rw [hq,zero_mul] at ee
      have hp := (mul_eq_zero.mp ee).resolve_right hF
      simp [hp,hq] at huv'
  obtain ⟨p,l,hp,hpl⟩ := monomial_of_nonvanishing P (fun x hx => (hu x hx).1)
  obtain ⟨q,r,hq,hqr⟩ := monomial_of_nonvanishing Q (fun x hx => (hu x hx).2)
  refine ⟨p/q,l,r,div_ne_zero hp hq,fun x _ => ?_⟩
  rw [hA,hB,hpl,hqr]
  simp only [eval_mul,eval_pow,eval_X,eval_C]
  field_simp

/-- Approach (s,0,0) by points of the surface off the exceptional divisor. -/
lemma approach {s : ℂ} (hs : s ≠ 0)
    (hG : ContinuousAt (fun v => G 1 s v) 0) (hg : G 1 s 0 ≠ 0)
    (p q : ℂ → ℂ → ℂ)
    (cp : ∀ t : ℂ → ℂ, ContinuousAt t 0 → ContinuousAt (fun v => p v (t v)) 0)
    (cq : ∀ t : ℂ → ℂ, ContinuousAt t 0 → ContinuousAt (fun v => q v (t v)) 0)
    (h : ∀ v t, t ≠ 0 → strict G s v t = 0 → p v t = q v t) : p 0 0 = q 0 0 := by
  let t := fun v => - (s*v) / G 1 s v
  have ct : ContinuousAt t 0 := ContinuousAt.div (by fun_prop) hG hg
  have he : p 0 (t 0) = q 0 (t 0) := by
    apply near_eq (cp t ct) (cq t ct)
    filter_upwards [punctured,(hG.eventually_ne hg).filter_mono nhdsWithin_le_nhds] with v hv hg'
    apply h
    · exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hs hv)) hg'
    · change s*v + (-(s*v) / G 1 s v) * G 1 s v = 0
      rw [div_mul_cancel₀ _ hg',add_neg_cancel]
  simpa [t] using he

def standard (G : Form) : Prop :=
  G 1 0 0 = 1 ∧ Continuous (fun z => G 1 z 0) ∧ ∀ z, Continuous (fun v => G 1 z v)

lemma standard.generic (hG : standard G) :
    ∀ᶠ s in 𝓝[≠] (0:ℂ), G 1 s 0 ≠ 0 := by
  exact (hG.2.1.continuousAt.eventually_ne
    (show G 1 0 0 ≠ 0 by rw [hG.1];exact one_ne_zero)).filter_mono nhdsWithin_le_nhds

lemma edgeAt.overlap (hG : standard G) (hU : edgeAt G f b m U)
    (hV : edgeAt G f b m V) :
    axis U.N * axis V.D = axis U.D * axis V.N := by
  apply near_poly
  have hh : ∀ᶠ s : ℂ in 𝓝[≠] (0:ℂ), s ≠ 2 :=
    (continuousAt_id.eventually_ne (show (0:ℂ) ≠ 2 by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [punctured,hG.generic,hh] with s hs hg hs'
  simp only [eval_mul,eval_axis]
  refine approach hs (hG.2.2 s).continuousAt hg
    (fun v t => val U.N s v t * val V.D s v t)
    (fun v t => val U.D s v t * val V.N s v t) ?_ ?_ ?_
  · intro t ht
    exact (cval _ continuousAt_const continuousAt_id ht).mul
      (cval _ continuousAt_const continuousAt_id ht)
  · intro t ht
    exact (cval _ continuousAt_const continuousAt_id ht).mul
      (cval _ continuousAt_const continuousAt_id ht)
  · intro v t ht he
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero b ht) (pow_ne_zero m (sub_ne_zero.mpr hs')))
    rw [← mul_assoc,← hU _ _ _ he,mul_comm (val U.D s v t) (val V.N s v t),
      ← mul_assoc (t^b * (s-2)^m),← hV _ _ _ he]
    ring

lemma away (p : Poly) (hp : axis p ≠ 0)
    {g : ℂ → ℂ} (hg : Function.Injective g) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), val p (g z) 0 0 ≠ 0 := by
  apply nhdsNE_le_cofinite
  rw [mem_cofinite]
  apply ((finite_setOfPred_isRoot hp).preimage hg.injOn).subset
  intro z hz
  change eval (g z) (axis p) = 0
  rw [eval_axis]
  exact Classical.byContradiction hz

lemma edge.units (hG : standard G) (h : edge G f b m) :
    ∃ (U : Fraction) (d : ℂ) (l r : ℕ), d ≠ 0 ∧ edgeAt G f b m U ∧ axis U.D ≠ 0 ∧
    ∀ x : ℂ, x ≠ 0 → val U.N x 0 0 * x^r = val U.D x 0 0 * (d * x^l) := by
  obtain ⟨U,hu,he⟩ := h 1 one_ne_zero
  have hb : axis U.D ≠ 0 := by
    intro hz
    apply hu.2
    rw [← eval_axis,hz,eval_zero]
  have hv (x : ℂ) (hx : x ≠ 0) : ∃ P Q : ℂ[X],
      eval x P ≠ 0 ∧ eval x Q ≠ 0 ∧ axis U.N * Q = axis U.D * P := by
    obtain ⟨V,hw,he'⟩ := h x hx
    refine ⟨axis V.N,axis V.D,?_,?_,he.overlap hG he'⟩
    · rw [eval_axis];exact hw.1
    · rw [eval_axis];exact hw.2
  obtain ⟨d,l,r,hd,hr⟩ := compatible_units _ _ hb hv
  refine ⟨U,d,l,r,hd,he,hb,fun x hx => ?_⟩
  rw [← eval_axis,← eval_axis,hr x hx]

lemma compare_near (hG : standard G) (hv : node G f a b V) (he : edgeAt G f b m U)
    {s : ℂ} (hs : s ≠ 0) (hg : G 1 s 0 ≠ 0) :
    s^b * (s-2)^m * val U.N s 0 0 * val V.D s 0 0 =
    s^a * (-G 1 s 0)^b * val V.N s 0 0 * val U.D s 0 0 := by
  refine approach hs (hG.2.2 s).continuousAt hg
    (fun v t => s^b * (s-2)^m * val U.N s v t * val V.D s v t)
    (fun v t => s^a * (-G 1 s v)^b * val V.N s v t * val U.D s v t) ?_ ?_ ?_
  · intro t ht
    exact (continuousAt_const.mul (cval _ continuousAt_const continuousAt_id ht)).mul
      (cval _ continuousAt_const continuousAt_id ht)
  · intro t ht
    exact ((continuousAt_const.mul ((hG.2.2 s).continuousAt.neg.pow b)).mul
      (cval _ continuousAt_const continuousAt_id ht)).mul
      (cval _ continuousAt_const continuousAt_id ht)
  · intro v t ht hs'
    have hnv := hv.2 s v t hs'
    have hne := he s v t hs'
    have h0 : t * (-G 1 s v) = s*v := by
      rw [mul_neg,neg_eq_iff_eq_neg]
      exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hs')
    apply mul_left_cancel₀ (pow_ne_zero b ht)
    calc
      _ = s^b * (t^b * (s-2)^m * val U.N s v t) * val V.D s v t := by ring
      _ = s^b * (f t (t*s) (t*v) * val V.D s v t) * val U.D s v t := by rw [← hne];ring
      _ = s^a * (s*v)^b * val V.N s v t * val U.D s v t := by rw [hnv,mul_pow];ring
      _ = _ := by rw [← h0,mul_pow];ring

def coherent (G : Form) : Prop :=
  standard G ∧ G 0 1 0 = 1 ∧ Continuous (fun z => G z 1 0) ∧
  ∀ s v : ℂ, s ≠ 0 → G 1 s v = s^4 * G s⁻¹ 1 (v/s)

lemma compare_far (hG : coherent G) (hv : node (rotate G) (rotate f) b c V)
    (he : edgeAt G f b m U) {s : ℂ} (hs : s ≠ 0) (hg : G 1 s 0 ≠ 0) :
    s^(2*b+c) * (s-2)^m * val U.N s 0 0 * val V.D 0 s⁻¹ 0 =
    (-G 1 s 0)^b * val V.N 0 s⁻¹ 0 * val U.D s 0 0 := by
  suffices hh : s^(2*b+c) * (s-2)^m * val U.N s 0 0 * val V.D (0/s) s⁻¹ (0*s) =
      (-G 1 s 0)^b * val V.N (0/s) s⁻¹ (0*s) * val U.D s 0 0 by simpa using hh
  refine approach hs (hG.1.2.2 s).continuousAt hg
    (fun v t => s^(2*b+c) * (s-2)^m * val U.N s v t * val V.D (v/s) s⁻¹ (t*s))
    (fun v t => (-G 1 s v)^b * val V.N (v/s) s⁻¹ (t*s) * val U.D s v t)
    ?_ ?_ ?_
  · intro t ht
    exact (continuousAt_const.mul (cval _ continuousAt_const continuousAt_id ht)).mul
      (cval _ (continuousAt_id.div_const s) continuousAt_const (ht.mul continuousAt_const))
  · intro t ht
    exact (((hG.1.2.2 s).continuousAt.neg.pow b).mul
      (cval _ (continuousAt_id.div_const s) continuousAt_const (ht.mul continuousAt_const))).mul
      (cval _ continuousAt_const continuousAt_id ht)
  · intro v t ht hs'
    have h0 : t * (-G 1 s v) = s*v := by
      rw [mul_neg,neg_eq_iff_eq_neg]
      exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hs')
    have hr : strict (rotate G) (v/s) s⁻¹ (t*s) = 0 := by
      unfold strict rotate
      unfold strict at hs'
      rw [hG.2.2.2 s v hs] at hs'
      apply mul_left_cancel₀ (pow_ne_zero 3 hs)
      rw [mul_zero]
      field_simp
      ring_nf at hs' ⊢
      exact hs'
    have hnv := hv.2 _ _ _ hr
    simp only [rotate,mul_inv_cancel_right₀ hs,show t*s*(v/s) = t*v by field_simp] at hnv
    have hne := he s v t hs'
    apply mul_left_cancel₀ (pow_ne_zero b ht)
    calc
      _ = s^(2*b+c) * (t^b * (s-2)^m * val U.N s v t) * val V.D (v/s) s⁻¹ (t*s) := by ring
      _ = s^(2*b+c) * (f t (t*s) (t*v) * val V.D (v/s) s⁻¹ (t*s)) * val U.D s v t := by
        rw [← hne];ring
      _ = (s*v)^b * val V.N (v/s) s⁻¹ (t*s) * val U.D s v t := by
        rw [hnv,pow_add,pow_mul,div_pow,inv_pow,mul_pow,← pow_mul,mul_comm 2,pow_mul]
        field_simp
      _ = _ := by rw [← h0,mul_pow];ring

lemma near_constant {l r : ℕ} {d : ℂ} (hd : d ≠ 0) (hG : standard G)
    (hv : node G f a b V) (he : edgeAt G f b m U) (hD : axis U.D ≠ 0)
    (hu : ∀ x : ℂ, x ≠ 0 → val U.N x 0 0 * x^r = val U.D x 0 0 * (d*x^l)) :
    (-2:ℂ)^m * d * val V.D 0 0 0 = (-1:ℂ)^b * val V.N 0 0 0 := by
  let p := fun z => (z-2)^m * d * val V.D z 0 0
  let q := fun z => (-G 1 z 0)^b * val V.N z 0 0
  have cp : ContinuousAt p 0 := ContinuousAt.mul (by fun_prop)
    (cval _ continuousAt_id continuousAt_const continuousAt_const)
  have cq : ContinuousAt q 0 := (hG.2.1.continuousAt.neg.pow b).mul
    (cval _ continuousAt_id continuousAt_const continuousAt_const)
  have hp : p 0 ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hd) hv.1.2
  have hq : q 0 ≠ 0 := mul_ne_zero (pow_ne_zero _ (by rw [hG.1];norm_num)) hv.1.1
  suffices hx : p 0 = q 0 by simpa [p,q,hG.1] using hx
  apply leading_compare (a:=b+l) (b:=a+r) cp cq hp hq
  filter_upwards [punctured,hG.generic,away _ hD Function.injective_id] with s hs hg hz
  change val U.D s 0 0 ≠ 0 at hz
  apply mul_left_cancel₀ hz
  unfold p q
  rw [pow_add,pow_add]
  calc
    _ = s^b * (s-2)^m * (val U.D s 0 0 * (d*s^l)) * val V.D s 0 0 := by ring
    _ = (s^b * (s-2)^m * val U.N s 0 0 * val V.D s 0 0) * s^r := by rw [← hu _ hs];ring
    _ = _ := by rw [compare_near hG hv he hs hg];ring

lemma coherent.inverse_generic (hG : coherent G) :
    ∀ᶠ w in 𝓝[≠] (0:ℂ), G 1 w⁻¹ 0 ≠ 0 := by
  have hx : ∀ᶠ w in 𝓝[≠] (0:ℂ), G w 1 0 ≠ 0 :=
    (hG.2.2.1.continuousAt.eventually_ne
      (show G 0 1 0 ≠ 0 by rw [hG.2.1];exact one_ne_zero)).filter_mono nhdsWithin_le_nhds
  filter_upwards [punctured,hx] with w hw hh
  rw [hG.2.2.2 w⁻¹ 0 (inv_ne_zero hw),inv_inv,zero_div]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hw)) hh

lemma invert_equality {l r : ℕ} {d n u v w : ℂ} (hw : w ≠ 0)
    (he : w⁻¹^(2*b+c) * (w⁻¹-2)^m * (d * (w⁻¹)^l) * v =
      (-((w⁻¹)^4 * n))^b * u * (w⁻¹)^r) :
    w^(4*b+r) * ((1-2*w)^m * d * v) = w^(2*b+c+m+l) * ((-n)^b * u) := by
  rw [show w⁻¹-2 = (1-2*w)/w by field_simp,
    show -((w⁻¹)^4 * n) = w⁻¹^4 * (-n) by ring,mul_pow,← pow_mul] at he
  simp only [inv_pow,div_pow,pow_add] at he ⊢
  field_simp at he
  convert he using 1 <;> ring

lemma far_constant {l r : ℕ} {d : ℂ} (hd : d ≠ 0) (hG : coherent G)
    (hv : node (rotate G) (rotate f) b c V) (he : edgeAt G f b m U) (hD : axis U.D ≠ 0)
    (hu : ∀ x : ℂ, x ≠ 0 → val U.N x 0 0 * x^r = val U.D x 0 0 * (d*x^l)) :
    d * val V.D 0 0 0 = (-1:ℂ)^b * val V.N 0 0 0 := by
  let p := fun z => (1-2*z)^m * d * val V.D 0 z 0
  let q := fun z => (-G z 1 0)^b * val V.N 0 z 0
  have cp : ContinuousAt p 0 := ContinuousAt.mul (by fun_prop)
    (cval _ continuousAt_const continuousAt_id continuousAt_const)
  have cq : ContinuousAt q 0 := (hG.2.2.1.continuousAt.neg.pow b).mul
    (cval _ continuousAt_const continuousAt_id continuousAt_const)
  have hp : p 0 ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hd) hv.1.2
  have hq : q 0 ≠ 0 := mul_ne_zero (pow_ne_zero _ (by rw [hG.2.1];norm_num)) hv.1.1
  suffices hx : p 0 = q 0 by simpa [p,q,hG.2.1] using hx
  apply leading_compare (a:=4*b+r) (b:=2*b+c+m+l) cp cq hp hq
  filter_upwards [punctured,hG.inverse_generic,away _ hD inv_injective] with w hw hg hz
  unfold p q
  apply invert_equality hw
  have hs := inv_ne_zero hw
  have h := compare_far hG hv he hs hg
  rw [hG.2.2.2 w⁻¹ 0 hs,inv_inv,zero_div] at h
  apply mul_left_cancel₀ hz
  calc
    _ = (w⁻¹)^(2*b+c) * (w⁻¹-2)^m * (val U.D w⁻¹ 0 0 * (d*(w⁻¹)^l)) * val V.D 0 w 0 := by ring
    _ = ((w⁻¹)^(2*b+c) * (w⁻¹-2)^m * val U.N w⁻¹ 0 0 * val V.D 0 w 0) * (w⁻¹)^r := by
      rw [← hu _ hs];ring
    _ = _ := by rw [h];ring

def Fraction.res (U : Fraction) : ℂ := val U.N 0 0 0 / val U.D 0 0 0

lemma transport (hG : coherent G)
    (hv : node G f a b V) (he : edge G f b m)
    (hw : node (rotate G) (rotate f) b c W) :
    V.res = (-2:ℂ)^m * W.res := by
  obtain ⟨U,d,l,r,hd,hU,hD,hu⟩ := he.units hG.1
  have hn := near_constant hd hG.1 hv hU hD hu
  have hf := far_constant hd hG hw hU hD hu
  apply mul_left_cancel₀ (show (-1:ℂ)^b ≠ 0 from pow_ne_zero _ (by norm_num))
  unfold Fraction.res
  rw [← mul_div_assoc,← hn,mul_div_cancel_right₀ _ hv.1.2,mul_left_comm,
    ← mul_div_assoc,← hf,mul_div_cancel_right₀ _ hw.1.2]

lemma obstruction (h₁ : coherent G) (h₂ : coherent (rotate G))
    (h₃ : coherent (rotate (rotate G))) (hm : 0 < m) :
    ¬ cartierMultiple G m := by
  rintro ⟨p,a,b,c,U,V,W,h⟩
  dsimp only at h
  obtain ⟨u,e,v,e',w,e''⟩ := h
  have hu := transport h₁ u e v
  have hv := transport h₂ v e' w
  have hw := transport h₃ w e'' u
  rw [pow_zero,one_mul] at hv hw
  rw [hv,hw] at hu
  have hz : U.res ≠ 0 := div_ne_zero u.1.1 u.1.2
  have he : (-2:ℂ)^m = 1 := mul_right_cancel₀ hz (hu.symm.trans (one_mul U.res).symm)
  have hn := congrArg norm he
  rw [norm_pow,norm_neg,Complex.norm_ofNat,norm_one] at hn
  exact (one_lt_pow₀ (show (1:ℝ) < 2 by norm_num) hm.ne').ne hn.symm

lemma diagonal (i) : meet (basisLine i) i = -3 := by
  simp [meet,basisLine,Pi.single_apply]

lemma kdeg (i) : canonical i = 1 := by rw [canonical,diagonal];norm_num

lemma exceptional : ellipticTriangle := by
  have adj (i : Fin 3) : meet reduced i = -1 := by norm_num [meet,reduced]
  have form (D : Cycle) :
      (∑ i, D i * meet D i) =
       -(D 0 ^ 2 + D 1 ^ 2 + D 2 ^ 2 + (D 0 - D 1)^2 + (D 0 - D 2)^2 + (D 1 - D 2)^2) := by
    simp only [meet,Fin.sum_univ_three]
    ring
  refine ⟨by intro i;rw [diagonal,adj,kdeg];norm_num,?_,?_,by simp [kdeg,adj],?_⟩
  · intro D hD
    rw [form]
    have hpos : 0 < D 0 ^ 2 + D 1 ^ 2 + D 2 ^ 2 := by
      by_contra! he
      apply hD
      funext i
      fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Pi.zero_apply] <;>
        nlinarith [sq_nonneg (D 0),sq_nonneg (D 1),sq_nonneg (D 2)]
    linarith [sq_nonneg (D 0-D 1),sq_nonneg (D 1-D 2),sq_nonneg (D 0-D 2)]
  · intro D hd hn ha i
    have hpos : 0 < ∑ j, D j := by
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hd
      exact Finset.sum_pos' (fun j _ => hn j) ⟨j,Finset.mem_univ _,lt_of_le_of_ne (hn j) (Ne.symm hj)⟩
    have h := ha i
    unfold meet at h
    change 1 ≤ D i
    omega
  · intro D _
    simp only [kdeg,mul_add,mul_one,Finset.sum_add_distrib,form,Fin.sum_univ_three]
    have hz (x : ℤ) : x ≤ x^2 := by
      rcases le_or_gt x 0 with h|h
      · exact h.trans (sq_nonneg _)
      · nlinarith [show (1:ℤ) ≤ x by omega]
    linarith [hz (D 0),hz (D 1),hz (D 2),sq_nonneg (D 0-D 1),
      sq_nonneg (D 1-D 2),sq_nonneg (D 0-D 2)]

lemma chart_test
    (h : ∀ u v t, equation G t (t*u) (t*v) = t^3 * strict G u v t)
    (hg : G 1 0 0 = 1) : triangleChart G := by
  refine ⟨h,?_,by simp [strict,mul_eq_zero],by rw [hg];exact one_ne_zero,?_⟩
  · intro u v t
    simp [Matrix.det_fin_three]
    ring
  · rintro u v ⟨_,hu,hv,ht⟩
    have hu' : v = 0 := by
      simpa [strict] using hu
    have hv' : u = 0 := by
      simpa [strict] using hv
    subst u v
    simp [strict,hg] at ht

lemma allCharts (d : ℂ) :
    triangleChart (quartic d) ∧ triangleChart (rotate (quartic d)) ∧
    triangleChart (rotate (rotate (quartic d))) := by
  refine ⟨chart_test ?_ ?_,chart_test ?_ ?_,chart_test ?_ ?_⟩ <;>
    intros <;> simp only [equation,rotate,quartic,strict] <;> ring

lemma allForms (d : ℂ) :
    coherent (quartic d) ∧ coherent (rotate (quartic d)) ∧
    coherent (rotate (rotate (quartic d))) := by
  refine ⟨⟨⟨?_,?_,?_⟩,?_,?_,?_⟩,⟨⟨?_,?_,?_⟩,?_,?_,?_⟩,⟨⟨?_,?_,?_⟩,?_,?_,?_⟩⟩ <;>
    intros <;> simp only [rotate,quartic] <;> first | fun_prop | ring1 | field_simp

lemma partial_x (x y z d : ℂ) :
    deriv (fun t => equation (quartic d) t y z) x =
      y*z + 4*x^3 + 2*d*x*y^2 := by
  simp only [equation,quartic]
  simp (disch:=fun_prop) [deriv_fun_pow]
  ring

lemma partial_y (x y z d : ℂ) :
    deriv (fun t => equation (quartic d) x t z) y =
      x*z + 4*y^3 + 2*d*y*x^2 := by
  simp only [equation,quartic]
  simp (disch:=fun_prop) [deriv_fun_pow]
  ring

lemma partial_z (x y z d : ℂ) :
    deriv (fun t => equation (quartic d) x y t) z =
      x*y + 4*z^3 := by
  simp only [equation,quartic]
  simp (disch:=fun_prop) [deriv_fun_pow]

lemma isolated (d x y z : ℂ) :
    singular (equation (quartic d)) x y z ↔ x = 0 ∧ y = 0 ∧ z = 0 := by
  rw [singular,partial_x,partial_y,partial_z]
  constructor
  · rintro ⟨h,hx,hy,hz⟩
    unfold equation quartic at h
    have he : x*y*z = 0 := by
      linear_combination 4*h - x*hx - y*hy - z*hz
    have hxy : x*y = 0 := by
      rcases mul_eq_zero.mp he with h₁|h₁
      · exact h₁
      · simpa [h₁] using hz
    have h₀ : z = 0 := by simpa [hxy] using hz
    rcases mul_eq_zero.mp hxy with h₁|h₁
    · exact ⟨h₁,by simpa [h₁] using hy,h₀⟩
    · exact ⟨by simpa [h₁] using hx,h₁,h₀⟩
  · rintro ⟨rfl,rfl,rfl⟩
    simp [equation,quartic]

theorem exhibit :
    ∃ d : ℂ, exampleAtOrigin d := by
  let d : ℂ := -(17/4)
  obtain ⟨hx,hy,hz⟩ := allCharts d
  obtain ⟨hu,hv,hw⟩ := allForms d
  refine ⟨d,isolated d,hx,hy,hz,exceptional,?_,?_,fun _ => obstruction hu hv hw⟩
  · intro t
    unfold equation quartic d
    ring
  · intro v t
    unfold strict quartic d
    ring

end
end OMA.S_mo_395047

open OMA.S_mo_395047

theorem OMA.solution : type_of% @OMA.S_mo_395047.main := by
  exact exhibit

import OMAStatements.S_mo_342319
import Mathlib

namespace OMA.Aux342319

open OMA.S_mo_342319

variable {n : ℕ}

lemma form_comm (s u v : V n) : form s u v = form s v u := by
  unfold form; exact Finset.sum_congr rfl (fun i _ => by ring)

lemma form_add_left (s u v w : V n) : form s (u + v) w = form s u w + form s v w := by
  unfold form; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by simp only [Pi.add_apply]; ring)

lemma form_add_right (s u v w : V n) : form s w (u + v) = form s w u + form s w v := by
  rw [form_comm, form_add_left, form_comm s u, form_comm s v]

lemma form_smul_left (s : V n) (a : ℝ) (u v : V n) : form s (a • u) v = a * form s u v := by
  unfold form; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

lemma form_smul_right (s : V n) (a : ℝ) (u v : V n) : form s u (a • v) = a * form s u v := by
  rw [form_comm, form_smul_left, form_comm]

lemma form_sub_left (s u v w : V n) : form s (u - v) w = form s u w - form s v w := by
  unfold form; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by simp only [Pi.sub_apply]; ring)

lemma form_sub_right (s u v w : V n) : form s w (u - v) = form s w u - form s w v := by
  rw [form_comm, form_sub_left, form_comm s u, form_comm s v]

lemma form_neg_left (s u v : V n) : form s (-u) v = - form s u v := by
  unfold form; rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => by simp only [Pi.neg_apply]; ring)

lemma form_neg_right (s u v : V n) : form s u (-v) = - form s u v := by
  rw [form_comm, form_neg_left, form_comm]

lemma form_zero_left (s v : V n) : form s 0 v = 0 := by simp [form]

lemma form_zero_right (s v : V n) : form s v 0 = 0 := by simp [form]

lemma form_nondeg {s : V n} (hs : ∀ i, s i ≠ 0) {z : V n} (h : ∀ y, form s z y = 0) :
    z = 0 := by
  funext i
  have := h (Pi.single i 1)
  simp [form, Pi.single_apply] at this
  simpa [hs i] using this

lemma hasFDerivAt_form {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (s : V n)
    {a b : X → V n} {a' b' : X →L[ℝ] V n} {x : X}
    (ha : HasFDerivAt a a' x) (hb : HasFDerivAt b b' x) :
    ∃ L : X →L[ℝ] ℝ, HasFDerivAt (fun y => form s (a y) (b y)) L x ∧
      ∀ w, L w = form s (a' w) (b x) + form s (a x) (b' w) := by
  have hai : ∀ i, HasFDerivAt (fun y => a y i) ((ContinuousLinearMap.proj i).comp a') x :=
    fun i => hasFDerivAt_pi'.1 ha i
  have hbi : ∀ i, HasFDerivAt (fun y => b y i) ((ContinuousLinearMap.proj i).comp b') x :=
    fun i => hasFDerivAt_pi'.1 hb i
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => ((hai i).const_mul (s i)).fun_mul (hbi i))
  refine ⟨_, hsum, fun w => ?_⟩
  simp only [form]
  simp
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma form_line (s x w : V n) (t : ℝ) (hw : form s x w = 0) :
    form s (x + t • w) (x + t • w) = form s x x + t ^ 2 * form s w w := by
  rw [form_add_left, form_add_right, form_add_right, form_smul_left, form_smul_right,
    form_smul_left, form_smul_right, form_comm s w x, hw]
  ring

lemma tangent_zero {s : V n} {c : ℝ} (hc : c ≠ 0) {x w : V n} (hx : x ∈ quadric s c)
    (hw : form s x w = 0) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : V n → E} {L : V n →L[ℝ] E} (hF : HasFDerivAt F L x)
    (h0 : ∀ y ∈ quadric s c, F y = 0) : L w = 0 := by
  have hxx : form s x x = c := hx
  set q := form s w w with hq
  let ρ : ℝ → ℝ := fun t => Real.sqrt (c / (c + t ^ 2 * q))
  let γ : ℝ → V n := fun t => ρ t • (x + t • w)
  have hd1 : HasDerivAt (fun t : ℝ => c + t ^ 2 * q) 0 0 := by
    have := ((hasDerivAt_pow 2 (0:ℝ)).mul_const q).const_add c
    simpa using this
  have hd2 : HasDerivAt (fun t : ℝ => c / (c + t ^ 2 * q)) 0 0 :=
    ((hasDerivAt_const (0:ℝ) c).div hd1 (by simp [hc])).congr_deriv (by simp)
  have hρ : HasDerivAt ρ 0 0 := by
    have := hd2.sqrt (by simp [hc])
    simpa using this
  have hlin : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
    have := ((hasDerivAt_id (0:ℝ)).smul_const w).const_add x
    simpa using this
  have hρ0 : ρ 0 = 1 := by simp [ρ, hc]
  have hγ : HasDerivAt γ w 0 :=
    (hρ.fun_smul hlin).congr_deriv (by simp [hρ0])
  have hγ0 : γ 0 = x := by simp [γ, hρ0]
  have hcomp : HasDerivAt (F ∘ γ) (L w) 0 := by
    have hF' : HasFDerivAt F L (γ 0) := by rw [hγ0]; exact hF
    exact hF'.comp_hasDerivAt 0 hγ
  have hev : ∀ᶠ t in nhds (0:ℝ), (F ∘ γ) t = 0 := by
    have hcont : ContinuousAt (fun t : ℝ => c / (c + t ^ 2 * q)) 0 := hd2.continuousAt
    have hpos : ∀ᶠ t in nhds (0:ℝ), 0 < c / (c + t ^ 2 * q) := by
      apply hcont.eventually (lt_mem_nhds _)
      simp [hc]
    filter_upwards [hpos] with t ht
    apply h0
    show form s (γ t) (γ t) = c
    have hne : c + t ^ 2 * q ≠ 0 := by
      intro h; rw [h, div_zero] at ht; exact lt_irrefl 0 ht
    simp only [γ, ρ]
    rw [form_smul_left, form_smul_right, form_line s x w t hw, hxx, ← mul_assoc,
      Real.mul_self_sqrt ht.le, div_mul_cancel₀ _ hne]
  have hz : HasDerivAt (F ∘ γ) 0 0 :=
    (hasDerivAt_const (0:ℝ) (0:E)).congr_of_eventuallyEq hev
  exact hcomp.unique hz


noncomputable def Pr (s : V n) (c : ℝ) (y u : V n) : V n := u - (form s y u / c) • y

lemma form_Pr {s : V n} {c : ℝ} (hc : c ≠ 0) {y : V n} (hy : y ∈ quadric s c) (u : V n) :
    form s y (Pr s c y u) = 0 := by
  have hyy : form s y y = c := hy
  simp only [Pr]
  rw [form_sub_right, form_smul_right, hyy]
  field_simp
  ring

lemma Pr_of_perp {s : V n} {c : ℝ} {y u : V n} (hu : form s y u = 0) : Pr s c y u = u := by
  simp [Pr, hu]

lemma hasFDerivAt_Pr (s : V n) (c : ℝ) (u x : V n) :
    ∃ L : V n →L[ℝ] V n, HasFDerivAt (fun y => Pr s c y u) L x ∧
      ∀ w, L w = -((form s w u / c) • x + (form s x u / c) • w) := by
  obtain ⟨L1, h1, hL1⟩ := hasFDerivAt_form s (hasFDerivAt_id x) (hasFDerivAt_const u x)
  have h2 := (h1.mul_const c⁻¹).fun_smul (hasFDerivAt_id x)
  have h3 := (hasFDerivAt_const u x).fun_sub h2
  refine ⟨_, h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_), fun w => ?_⟩
  · simp [Pr, div_eq_mul_inv]
  · simp [hL1, form_zero_right, div_eq_mul_inv]
    module

lemma hasFDerivAt_DfPr {f : V n → V n}
    (hD2 : ∀ y, HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y)
    (s : V n) (c : ℝ) (u x : V n) :
    ∃ L : V n →L[ℝ] V n, HasFDerivAt (fun y => fderiv ℝ f y (Pr s c y u)) L x ∧
      ∀ w, L w = fderiv ℝ (fderiv ℝ f) x w (Pr s c x u) +
        fderiv ℝ f x (-((form s w u / c) • x + (form s x u / c) • w)) := by
  obtain ⟨LP, hP, hLP⟩ := hasFDerivAt_Pr s c u x
  refine ⟨_, (hD2 x).clm_apply hP, fun w => ?_⟩
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply, hLP]
  abel

lemma step1 {s : V n} {c : ℝ} {f : V n → V n} (hc : c ≠ 0)
    (hfd : ∀ y, HasFDerivAt f (fderiv ℝ f y) y)
    (hmaps : Set.MapsTo f (quadric s c) (quadric s c)) {x w : V n}
    (hx : x ∈ quadric s c) (hw : form s x w = 0) :
    form s (f x) (fderiv ℝ f x w) = 0 := by
  obtain ⟨L, hL, hLw⟩ := hasFDerivAt_form s (hfd x) (hfd x)
  have hF : HasFDerivAt (fun y => form s (f y) (f y) - c) L x := hL.sub_const c
  have h := tangent_zero hc hx hw hF (fun y hy => by
    have : form s (f y) (f y) = c := hmaps hy
    simp [this])
  rw [hLw, form_comm s (fderiv ℝ f x w)] at h
  linarith

lemma step3 {s : V n} {c : ℝ} {f : V n → V n} (hc : c ≠ 0)
    (hfd : ∀ y, HasFDerivAt f (fderiv ℝ f y) y)
    (hD2 : ∀ y, HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y)
    (hmaps : Set.MapsTo f (quadric s c) (quadric s c))
    (hiso : preservesTangentMetric s c f) {x u w : V n}
    (hx : x ∈ quadric s c) (hu : form s x u = 0) (hw : form s x w = 0) :
    form s (f x) (fderiv ℝ (fderiv ℝ f) x w u) =
      -form s w u + (form s w u / c) * form s (f x) (fderiv ℝ f x x) := by
  obtain ⟨L1, h1, hL1⟩ := hasFDerivAt_DfPr hD2 s c u x
  obtain ⟨L, hL, hLw⟩ := hasFDerivAt_form s (hfd x) h1
  have h := tangent_zero hc hx hw hL (fun y hy => step1 hc hfd hmaps hy (form_Pr hc hy u))
  rw [hLw, hL1, Pr_of_perp hu, hu, hiso x hx w u hw hu] at h
  simp only [zero_div, zero_smul, add_zero, map_neg, map_smul, form_add_right, form_neg_right,
    form_smul_right] at h
  linarith

lemma step2 {s : V n} {c : ℝ} {f : V n → V n} (hc : c ≠ 0)
    (hD2 : ∀ y, HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y)
    (hiso : preservesTangentMetric s c f) {x u v w : V n}
    (hx : x ∈ quadric s c) (hu : form s x u = 0) (hv : form s x v = 0) (hw : form s x w = 0) :
    form s (fderiv ℝ (fderiv ℝ f) x w u - (form s w u / c) • fderiv ℝ f x x)
        (fderiv ℝ f x v) +
      form s (fderiv ℝ f x u)
        (fderiv ℝ (fderiv ℝ f) x w v - (form s w v / c) • fderiv ℝ f x x) = 0 := by
  obtain ⟨Lu, hLu, hLuw⟩ := hasFDerivAt_DfPr hD2 s c u x
  obtain ⟨Lv, hLv, hLvw⟩ := hasFDerivAt_DfPr hD2 s c v x
  obtain ⟨Pu, hPu, hPuw⟩ := hasFDerivAt_Pr s c u x
  obtain ⟨Pv, hPv, hPvw⟩ := hasFDerivAt_Pr s c v x
  obtain ⟨L1, h1, hL1⟩ := hasFDerivAt_form s hLu hLv
  obtain ⟨L2, h2, hL2⟩ := hasFDerivAt_form s hPu hPv
  have h := tangent_zero hc hx hw (h1.fun_sub h2) (fun y hy => by
    have := hiso y hy (Pr s c y u) (Pr s c y v) (form_Pr hc hy u) (form_Pr hc hy v)
    simp only [this, sub_self])
  have hu' : form s u x = 0 := by rw [form_comm]; exact hu
  have hv' : form s v x = 0 := by rw [form_comm]; exact hv
  simp only [ContinuousLinearMap.sub_apply, hL1, hL2, hLuw, hLvw, hPuw, hPvw, Pr_of_perp hu,
    Pr_of_perp hv, hu, hv, zero_div, zero_smul, add_zero] at h
  simp only [map_neg, map_smul, map_sub, form_add_left, form_add_right, form_neg_left,
    form_neg_right, form_smul_left, form_smul_right, form_sub_left, form_sub_right, hu', hv',
    hv, hu, mul_zero, neg_zero, add_zero] at h ⊢
  linarith


lemma koszul {W : Type*} (P : W → Prop) (T : W → W → W → ℝ)
    (hsym : ∀ a b c, P a → P b → P c → T a b c = T b a c)
    (hanti : ∀ a b c, P a → P b → P c → T a b c + T a c b = 0)
    {a b c : W} (ha : P a) (hb : P b) (hc : P c) : T a b c = 0 := by
  have h1 := hsym a b c ha hb hc
  have h2 := hanti b a c hb ha hc
  have h3 := hsym b c a hb hc ha
  have h4 := hanti c b a hc hb ha
  have h5 := hsym c a b hc ha hb
  have h6 := hanti a b c ha hb hc
  linarith

noncomputable def Nf (s : V n) (c : ℝ) (f : V n → V n) (y v : V n) : V n :=
  fderiv ℝ f y (Pr s c y v) + (form s y v / c) • f y

lemma Pr_add (s : V n) (c : ℝ) (y a b : V n) : Pr s c y (a + b) = Pr s c y a + Pr s c y b := by
  simp only [Pr, form_add_right, add_div, add_smul]; abel

lemma Pr_smul (s : V n) (c : ℝ) (y : V n) (r : ℝ) (a : V n) :
    Pr s c y (r • a) = r • Pr s c y a := by
  simp only [Pr, form_smul_right, smul_sub, smul_smul, mul_div_assoc]

noncomputable def Nlin (s : V n) (c : ℝ) (f : V n → V n) (y : V n) : V n →ₗ[ℝ] V n where
  toFun v := Nf s c f y v
  map_add' a b := by
    simp only [Nf, Pr_add, map_add, form_add_right, add_div, add_smul]; abel
  map_smul' r a := by
    simp only [Nf, Pr_smul, map_smul, form_smul_right, RingHom.id_apply, smul_add, smul_smul,
      mul_div_assoc]

lemma Nf_form {s : V n} {c : ℝ} {f : V n → V n} (hc : c ≠ 0)
    (hfd : ∀ y, HasFDerivAt f (fderiv ℝ f y) y)
    (hmaps : Set.MapsTo f (quadric s c) (quadric s c))
    (hiso : preservesTangentMetric s c f) {x : V n} (hx : x ∈ quadric s c) (v v' : V n) :
    form s (Nf s c f x v) (Nf s c f x v') = form s v v' := by
  have hxx : form s x x = c := hx
  have hfx : form s (f x) (f x) = c := hmaps hx
  have e1 := form_Pr hc hx v
  have e2 := form_Pr hc hx v'
  have e1' : form s (Pr s c x v) x = 0 := by rw [form_comm]; exact e1
  have h1 := step1 hc hfd hmaps hx e1
  have h2 := step1 hc hfd hmaps hx e2
  have h1' : form s (fderiv ℝ f x (Pr s c x v)) (f x) = 0 := by rw [form_comm]; exact h1
  have h3 := hiso x hx (Pr s c x v) (Pr s c x v') e1 e2
  have hv : v = Pr s c x v + (form s x v / c) • x := by simp [Pr]
  have hv' : v' = Pr s c x v' + (form s x v' / c) • x := by simp [Pr]
  have hR : form s v v' = form s (Pr s c x v) (Pr s c x v') +
      (form s x v / c) * (form s x v' / c) * c := by
    conv_lhs => rw [hv, hv']
    simp only [form_add_left, form_add_right, form_smul_left, form_smul_right, e1, e2, e1', hxx]
    ring
  rw [hR]
  simp only [Nf, form_add_left, form_add_right, form_smul_left, form_smul_right, h1, h2, h1', h3,
    hfx]
  ring

lemma Nlin_bij {s : V n} {c : ℝ} {f : V n → V n} (hs : ∀ i, s i ≠ 0) (hc : c ≠ 0)
    (hfd : ∀ y, HasFDerivAt f (fderiv ℝ f y) y)
    (hmaps : Set.MapsTo f (quadric s c) (quadric s c))
    (hiso : preservesTangentMetric s c f) {x : V n} (hx : x ∈ quadric s c) :
    Function.Bijective (Nlin s c f x) := by
  have hinj : Function.Injective (Nlin s c f x) := by
    refine (injective_iff_map_eq_zero (Nlin s c f x)).2 fun v hv => ?_
    apply form_nondeg hs
    intro y
    rw [← Nf_form hc hfd hmaps hiso hx v y]
    have : Nf s c f x v = 0 := hv
    rw [this, form_zero_left]
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

lemma S_zero {s : V n} {c : ℝ} {f : V n → V n} (hs : ∀ i, s i ≠ 0) (hc : c ≠ 0)
    (hf : ContDiff ℝ ⊤ f)
    (hfd : ∀ y, HasFDerivAt f (fderiv ℝ f y) y)
    (hD2 : ∀ y, HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y)
    (hmaps : Set.MapsTo f (quadric s c) (quadric s c))
    (hiso : preservesTangentMetric s c f) {x u w : V n}
    (hx : x ∈ quadric s c) (hu : form s x u = 0) (hw : form s x w = 0) :
    fderiv ℝ (fderiv ℝ f) x w u - (form s w u / c) • fderiv ℝ f x x +
      (form s w u / c) • f x = 0 := by
  have hsymm : IsSymmSndFDerivAt ℝ f x := hf.contDiffAt.isSymmSndFDerivAt_of_omega
  let S : V n → V n → V n := fun a b => fderiv ℝ (fderiv ℝ f) x a b -
    (form s a b / c) • fderiv ℝ f x x + (form s a b / c) • f x
  let T : V n → V n → V n → ℝ := fun a b d => form s (S a b) (fderiv ℝ f x d)
  have hfx : form s (f x) (f x) = c := hmaps hx
  have hT : ∀ d, form s x d = 0 → T w u d = 0 := by
    intro d hd
    refine koszul (fun z => form s x z = 0) T ?_ ?_ hw hu hd
    · intro a b d _ _ _
      simp only [T, S]
      rw [hsymm.eq a b, form_comm s a b]
    · intro a b d ha hb hd
      have k1 := step1 hc hfd hmaps hx hd
      have k2 := step1 hc hfd hmaps hx hb
      have k2' : form s (fderiv ℝ f x b) (f x) = 0 := by rw [form_comm]; exact k2
      have k3 := step2 hc hD2 hiso hx hb hd ha
      simp only [T, S]
      rw [form_comm s (_ + _) (fderiv ℝ f x b)]
      simp only [form_add_left, form_add_right, form_smul_left, form_smul_right, k1, k2', mul_zero,
        add_zero]
      exact k3
  have hTf : form s (S w u) (f x) = 0 := by
    have k := step3 hc hfd hD2 hmaps hiso hx hu hw
    simp only [S, form_add_left, form_sub_left, form_smul_left, hfx]
    rw [form_comm s _ (f x), k, form_comm s (fderiv ℝ f x x) (f x)]
    field_simp
    ring
  have hsurj := (Nlin_bij hs hc hfd hmaps hiso hx).2
  apply form_nondeg hs
  intro z
  obtain ⟨v', hv'⟩ := hsurj z
  have hz : z = Nf s c f x v' := hv'.symm
  rw [hz]
  simp only [Nf, form_add_right, form_smul_right]
  have := hT (Pr s c x v') (form_Pr hc hx v')
  simp only [T] at this
  rw [this, hTf]
  ring

lemma hasFDerivAt_Nf {f : V n → V n} (hfd : ∀ y, HasFDerivAt f (fderiv ℝ f y) y)
    (hD2 : ∀ y, HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y)
    (s : V n) (c : ℝ) (v x : V n) :
    ∃ L : V n →L[ℝ] V n, HasFDerivAt (fun y => Nf s c f y v) L x ∧
      ∀ w, L w = fderiv ℝ (fderiv ℝ f) x w (Pr s c x v) +
        fderiv ℝ f x (-((form s w v / c) • x + (form s x v / c) • w)) +
        ((form s x v / c) • fderiv ℝ f x w + (form s w v / c) • f x) := by
  obtain ⟨L1, h1, hL1⟩ := hasFDerivAt_DfPr hD2 s c v x
  obtain ⟨L2, h2, hL2⟩ := hasFDerivAt_form s (hasFDerivAt_id x) (hasFDerivAt_const v x)
  have h3 := (h2.mul_const c⁻¹).fun_smul (hfd x)
  refine ⟨_, (h1.fun_add h3).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_),
    fun w => ?_⟩
  · simp [Nf, div_eq_mul_inv]
  · rw [ContinuousLinearMap.add_apply, hL1]
    simp [hL2, form_zero_right, div_eq_mul_inv]
    module

lemma dNf_zero {s : V n} {c : ℝ} {f : V n → V n} (hs : ∀ i, s i ≠ 0) (hc : c ≠ 0)
    (hf : ContDiff ℝ ⊤ f)
    (hfd : ∀ y, HasFDerivAt f (fderiv ℝ f y) y)
    (hD2 : ∀ y, HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y)
    (hmaps : Set.MapsTo f (quadric s c) (quadric s c))
    (hiso : preservesTangentMetric s c f) {x : V n} (hx : x ∈ quadric s c) (v : V n) :
    ∃ L : V n →L[ℝ] V n, HasFDerivAt (fun y => Nf s c f y v) L x ∧
      ∀ w, form s x w = 0 → L w = 0 := by
  obtain ⟨L, hL, hLw⟩ := hasFDerivAt_Nf hfd hD2 s c v x
  refine ⟨L, hL, fun w hw => ?_⟩
  have hS := S_zero hs hc hf hfd hD2 hmaps hiso hx (form_Pr hc hx v) hw
  have hwv : form s w (Pr s c x v) = form s w v := by
    simp only [Pr, form_sub_right, form_smul_right, form_comm s w x, hw, mul_zero, sub_zero]
  rw [hwv] at hS
  rw [hLw]
  convert hS using 1
  simp only [map_neg, map_add, map_smul]
  module


noncomputable def rad (s : V n) (c : ℝ) (y : V n) : V n := Real.sqrt (c / form s y y) • y

lemma form_cont (s : V n) : Continuous (fun y : V n => form s y y) := by
  unfold form; fun_prop

lemma rad_pos {s : V n} {c : ℝ} {y : V n} (hy : 0 < c * form s y y) : 0 < c / form s y y := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact div_pos h1 h2
  · exact div_pos_of_neg_of_neg h1 h2

lemma rad_mem {s : V n} {c : ℝ} {y : V n} (hy : 0 < c * form s y y) :
    rad s c y ∈ quadric s c := by
  have hne : form s y y ≠ 0 := by intro h; rw [h, mul_zero] at hy; exact lt_irrefl 0 hy
  show form s (rad s c y) (rad s c y) = c
  simp only [rad]
  rw [form_smul_left, form_smul_right, ← mul_assoc, Real.mul_self_sqrt (rad_pos hy).le,
    div_mul_cancel₀ _ hne]

lemma rad_self {s : V n} {c : ℝ} (hc : c ≠ 0) {y : V n} (hy : y ∈ quadric s c) :
    rad s c y = y := by
  have h : form s y y = c := hy
  simp [rad, h, hc]

lemma rad_diff {s : V n} {c : ℝ} {y : V n} (hy : 0 < c * form s y y) :
    DifferentiableAt ℝ (rad s c) y := by
  have hne : form s y y ≠ 0 := by intro h; rw [h, mul_zero] at hy; exact lt_irrefl 0 hy
  obtain ⟨L, hL, -⟩ := hasFDerivAt_form s (hasFDerivAt_id y) (hasFDerivAt_id y)
  have hB : DifferentiableAt ℝ (fun z : V n => form s z z) y := hL.differentiableAt
  have h1 : DifferentiableAt ℝ (fun z : V n => c / form s z z) y := by
    have := (hB.inv hne).const_mul c
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    simp [div_eq_mul_inv]
  have h2 : DifferentiableAt ℝ (fun z : V n => Real.sqrt (c / form s z z)) y :=
    h1.sqrt (rad_pos hy).ne'
  exact h2.fun_smul differentiableAt_id

lemma rad_perp {s : V n} {c : ℝ} {y : V n} (hy : 0 < c * form s y y) (z : V n) :
    form s (rad s c y) (fderiv ℝ (rad s c) y z) = 0 := by
  have hr := (rad_diff hy).hasFDerivAt
  obtain ⟨L, hL, hLw⟩ := hasFDerivAt_form s hr hr
  have hU : IsOpen {y : V n | 0 < c * form s y y} :=
    isOpen_lt continuous_const (continuous_const.mul (form_cont s))
  have hconst : (fun y' => form s (rad s c y') (rad s c y')) =ᶠ[nhds y] fun _ => c := by
    filter_upwards [hU.mem_nhds hy] with y' hy'
    exact rad_mem hy'
  have h0 : HasFDerivAt (fun y' => form s (rad s c y') (rad s c y')) (0 : V n →L[ℝ] ℝ) y :=
    (hasFDerivAt_const c y).congr_of_eventuallyEq hconst
  have hL0 := hL.unique h0
  have := hLw z
  rw [hL0, form_comm s (fderiv ℝ (rad s c) y z), ContinuousLinearMap.zero_apply] at this
  linarith

lemma N_const {s : V n} {c : ℝ} {f : V n → V n} (hs : ∀ i, s i ≠ 0) (hc : c ≠ 0)
    (hf : ContDiff ℝ ⊤ f)
    (hfd : ∀ y, HasFDerivAt f (fderiv ℝ f y) y)
    (hD2 : ∀ y, HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y)
    (hmaps : Set.MapsTo f (quadric s c) (quadric s c))
    (hiso : preservesTangentMetric s c f) (hconn : IsPreconnected (quadric s c))
    {x₀ x : V n} (hx₀ : x₀ ∈ quadric s c) (hx : x ∈ quadric s c) (v : V n) :
    Nf s c f x v = Nf s c f x₀ v := by
  let U : Set (V n) := {y | 0 < c * form s y y}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_const.mul (form_cont s))
  have hQU : quadric s c ⊆ U := fun y hy => by
    show 0 < c * form s y y
    rw [show form s y y = c from hy]; exact mul_self_pos.2 hc
  have hU' : IsOpen (connectedComponentIn U x₀) := hU.connectedComponentIn
  have hQU' : quadric s c ⊆ connectedComponentIn U x₀ :=
    hconn.subset_connectedComponentIn hx₀ hQU
  have hU'U : connectedComponentIn U x₀ ⊆ U := connectedComponentIn_subset U x₀
  let G : V n → V n := fun y => Nf s c f (rad s c y) v
  have hG : ∀ y ∈ U, HasFDerivAt G (0 : V n →L[ℝ] V n) y := by
    intro y hy
    obtain ⟨L, hL, hLw⟩ := dNf_zero hs hc hf hfd hD2 hmaps hiso (rad_mem hy) v
    have hcomp := hL.comp y (rad_diff hy).hasFDerivAt
    have hz : L.comp (fderiv ℝ (rad s c) y) = 0 := by
      refine ContinuousLinearMap.ext fun z => ?_
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply]
      exact hLw _ (rad_perp hy z)
    rw [hz] at hcomp
    exact hcomp
  have hdiff : DifferentiableOn ℝ G (connectedComponentIn U x₀) :=
    fun y hy => (hG y (hU'U hy)).differentiableAt.differentiableWithinAt
  have hfd0 : (connectedComponentIn U x₀).EqOn (fderiv ℝ G) 0 :=
    fun y hy => (hG y (hU'U hy)).fderiv
  have := hU'.is_const_of_fderiv_eq_zero isPreconnected_connectedComponentIn hdiff hfd0
    (hQU' hx) (hQU' hx₀)
  simpa [G, rad_self hc hx, rad_self hc hx₀] using this

lemma iso_forward {s : V n} {c : ℝ} {f : V n → V n} (hs : ∀ i, s i ≠ 0) (hc : c ≠ 0)
    (hconn : IsConnected (quadric s c)) (hf : ContDiff ℝ ⊤ f)
    (hmaps : Set.MapsTo f (quadric s c) (quadric s c))
    (hiso : preservesTangentMetric s c f) :
    ∃! A : V n ≃ₗ[ℝ] V n, preservesForm s A ∧ ∀ x ∈ quadric s c, f x = A x := by
  have hfd : ∀ y, HasFDerivAt f (fderiv ℝ f y) y :=
    fun y => ((hf.differentiable (by simp)) y).hasFDerivAt
  have hD2 : ∀ y, HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y := by
    intro y
    have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right le_top
    exact ((h1.differentiable (by simp)) y).hasFDerivAt
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  have hbij := Nlin_bij hs hc hfd hmaps hiso hx₀
  let A : V n ≃ₗ[ℝ] V n := LinearEquiv.ofBijective (Nlin s c f x₀) hbij
  have hA : ∀ v, A v = Nf s c f x₀ v := fun v => rfl
  have hAform : preservesForm s A := fun u v => by
    rw [hA, hA]; exact Nf_form hc hfd hmaps hiso hx₀ u v
  have hAf : ∀ x ∈ quadric s c, f x = A x := by
    intro x hx
    have hxx : form s x x = c := hx
    rw [hA, ← N_const hs hc hf hfd hD2 hmaps hiso hconn.isPreconnected hx₀ hx x]
    simp [Nf, Pr, hxx, hc]
  refine ⟨A, ⟨hAform, hAf⟩, ?_⟩
  rintro A' ⟨-, hA'f⟩
  refine LinearEquiv.ext fun v => ?_
  have hd : HasFDerivAt (fun y => A' y - A y)
      (LinearMap.toContinuousLinearMap ((A' : V n →ₗ[ℝ] V n) - (A : V n →ₗ[ℝ] V n))) x₀ := by
    have := (LinearMap.toContinuousLinearMap
      ((A' : V n →ₗ[ℝ] V n) - (A : V n →ₗ[ℝ] V n))).hasFDerivAt (x := x₀)
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp
  have htan := tangent_zero hc hx₀ (form_Pr hc hx₀ v) hd
    (fun y hy => by rw [← hA'f y hy, ← hAf y hy, sub_self])
  have htan' : A' (Pr s c x₀ v) = A (Pr s c x₀ v) := by
    have := htan
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.sub_apply,
      LinearEquiv.coe_coe] at this
    exact sub_eq_zero.1 this
  have h0 : A' x₀ = A x₀ := by rw [← hA'f x₀ hx₀, ← hAf x₀ hx₀]
  have hv : v = Pr s c x₀ v + (form s x₀ v / c) • x₀ := by simp [Pr]
  rw [hv, map_add, map_add, map_smul, map_smul, h0, htan']

lemma iso_backward {s : V n} {c : ℝ} {f : V n → V n} (hc : c ≠ 0) (hf : ContDiff ℝ ⊤ f)
    (h : ∃! A : V n ≃ₗ[ℝ] V n, preservesForm s A ∧ ∀ x ∈ quadric s c, f x = A x) :
    preservesTangentMetric s c f := by
  obtain ⟨A, ⟨hAform, hAf⟩, -⟩ := h
  intro x hx u v hu hv
  have hfd : HasFDerivAt f (fderiv ℝ f x) x := ((hf.differentiable (by simp)) x).hasFDerivAt
  have hAd : HasFDerivAt (fun y => A y) (LinearMap.toContinuousLinearMap (A : V n →ₗ[ℝ] V n)) x := by
    have := (LinearMap.toContinuousLinearMap (A : V n →ₗ[ℝ] V n)).hasFDerivAt (x := x)
    exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp)
  have hd := hfd.fun_sub hAd
  have key : ∀ w, form s x w = 0 → fderiv ℝ f x w = A w := by
    intro w hw
    have := tangent_zero hc hx hw hd (fun y hy => by rw [hAf y hy, sub_self])
    simp only [ContinuousLinearMap.sub_apply, LinearMap.coe_toContinuousLinearMap',
      LinearEquiv.coe_coe] at this
    exact sub_eq_zero.1 this
  rw [key u hu, key v hv]
  exact hAform u v

lemma bij_of_form {s : V n} (hs : ∀ i, s i ≠ 0) (L : V n →ₗ[ℝ] V n)
    (hL : ∀ u v, form s (L u) (L v) = form s u v) : Function.Bijective L := by
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun v hv => form_nondeg hs fun y => ?_
    rw [← hL v y, hv, form_zero_left]
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

noncomputable def reflLin (s : V n) (a : V n) : V n →ₗ[ℝ] V n where
  toFun v := v - (2 * form s v a / form s a a) • a
  map_add' u v := by
    simp only [form_add_left, mul_add, add_div, add_smul]; abel
  map_smul' r u := by
    simp only [form_smul_left, RingHom.id_apply, smul_sub, smul_smul]
    congr 2
    ring

lemma reflLin_apply (s a v : V n) : reflLin s a v = v - (2 * form s v a / form s a a) • a := rfl

lemma reflLin_form (s : V n) (a : V n) (ha : form s a a ≠ 0) (u v : V n) :
    form s (reflLin s a u) (reflLin s a v) = form s u v := by
  rw [reflLin_apply, reflLin_apply]
  simp only [form_sub_left, form_sub_right, form_smul_left, form_smul_right]
  rw [form_comm s a v]
  field_simp
  ring

lemma part2a {s : V n} {c : ℝ} (hs : ∀ i, s i ≠ 0) (hc : c ≠ 0) :
    ∀ x ∈ quadric s c, ∀ y ∈ quadric s c,
      ∃ A : V n ≃ₗ[ℝ] V n, preservesForm s A ∧ A x = y := by
  intro x hx y hy
  have hxx : form s x x = c := hx
  have hyy : form s y y = c := hy
  by_cases h : form s (x - y) (x - y) = 0
  · have hQ : form s (x - y) (x - y) = 2 * c - 2 * form s x y := by
      rw [form_sub_left, form_sub_right, form_sub_right, hxx, hyy, form_comm s y x]; ring
    have hxy : form s x y = c := by linarith
    have hQ' : form s (x + y) (x + y) = 4 * c := by
      rw [form_add_left, form_add_right, form_add_right, hxx, hyy, form_comm s y x, hxy]; ring
    have hne : form s (x + y) (x + y) ≠ 0 := by rw [hQ']; exact mul_ne_zero (by norm_num) hc
    let L : V n →ₗ[ℝ] V n := -(reflLin s (x + y))
    have hLf : ∀ u v, form s (L u) (L v) = form s u v := by
      intro u v
      simp only [L, LinearMap.neg_apply, form_neg_left, form_neg_right, neg_neg]
      exact reflLin_form s (x + y) hne u v
    refine ⟨LinearEquiv.ofBijective L (bij_of_form hs L hLf), hLf, ?_⟩
    show L x = y
    simp only [L, LinearMap.neg_apply, reflLin_apply]
    have hxa : form s x (x + y) = 2 * c := by rw [form_add_right, hxx, hxy]; ring
    rw [hxa, hQ']
    have : 2 * (2 * c) / (4 * c) = 1 := by field_simp; ring
    rw [this, one_smul]
    abel
  · let L : V n →ₗ[ℝ] V n := reflLin s (x - y)
    have hLf : ∀ u v, form s (L u) (L v) = form s u v := reflLin_form s (x - y) h
    refine ⟨LinearEquiv.ofBijective L (bij_of_form hs L hLf), hLf, ?_⟩
    show L x = y
    simp only [L, reflLin_apply]
    have hQ : form s (x - y) (x - y) = 2 * (c - form s x y) := by
      rw [form_sub_left, form_sub_right, form_sub_right, hxx, hyy, form_comm s y x]; ring
    have hxa : form s x (x - y) = c - form s x y := by rw [form_sub_right, hxx]
    have hne : c - form s x y ≠ 0 := by
      intro h0; apply h; rw [hQ, h0, mul_zero]
    rw [hxa, hQ]
    have : 2 * (c - form s x y) / (2 * (c - form s x y)) = 1 := by field_simp
    rw [this, one_smul]
    abel

lemma part1 (s : V n) (f : V n → V n) (hs : ∀ i, s i ≠ 0) (hbij : Function.Bijective f) :
    (∀ x y, form s (f x - f y) (f x - f y) = form s (x - y) (x - y)) ↔
      ∃! A : V n ≃ₗ[ℝ] V n, preservesForm s A ∧ ∀ x, f x = A x + f 0 := by
  constructor
  · intro h
    let g : V n → V n := fun x => f x - f 0
    have pol : ∀ a b : V n, form s (a - b) (a - b) = form s a a - 2 * form s a b + form s b b := by
      intro a b; rw [form_sub_left, form_sub_right, form_sub_right, form_comm s b a]; ring
    have hgg : ∀ x y, form s (g x) (g y) = form s x y := by
      intro x y
      have h1 := h x y
      have h2 : form s (g x) (g x) = form s x x := by simpa [g] using h x 0
      have h3 : form s (g y) (g y) = form s y y := by simpa [g] using h y 0
      have e : g x - g y = f x - f y := by simp [g]
      have := pol (g x) (g y)
      rw [e, h1, pol x y, h2, h3] at this
      linarith
    have hgsurj : Function.Surjective g := by
      intro w
      obtain ⟨a, ha⟩ := hbij.2 (w + f 0)
      exact ⟨a, by simp [g, ha]⟩
    have hgadd : ∀ x y, g (x + y) = g x + g y := by
      intro x y
      have : g (x + y) - (g x + g y) = 0 := by
        apply form_nondeg hs
        intro w
        obtain ⟨z, rfl⟩ := hgsurj w
        rw [form_sub_left, form_add_left, hgg, hgg, hgg, form_add_left]; ring
      exact sub_eq_zero.1 this
    have hgsmul : ∀ (r : ℝ) x, g (r • x) = r • g x := by
      intro r x
      have : g (r • x) - r • g x = 0 := by
        apply form_nondeg hs
        intro w
        obtain ⟨z, rfl⟩ := hgsurj w
        rw [form_sub_left, form_smul_left, hgg, hgg, form_smul_left]; ring
      exact sub_eq_zero.1 this
    let gl : V n →ₗ[ℝ] V n :=
      { toFun := g, map_add' := hgadd, map_smul' := fun r x => by simpa using hgsmul r x }
    have hginj : Function.Injective g := by
      intro a b hab
      apply hbij.1
      simpa [g] using hab
    let A : V n ≃ₗ[ℝ] V n := LinearEquiv.ofBijective gl ⟨hginj, hgsurj⟩
    refine ⟨A, ⟨fun u v => hgg u v, fun x => ?_⟩, ?_⟩
    · show f x = g x + f 0
      simp [g]
    · rintro A' ⟨-, hA'⟩
      refine LinearEquiv.ext fun x => ?_
      show A' x = g x
      simp only [g]
      rw [hA' x]
      abel
  · rintro ⟨A, ⟨hA, hAf⟩, -⟩ x y
    rw [hAf x, hAf y, add_sub_add_right_eq_sub, ← map_sub]
    exact hA _ _

end OMA.Aux342319

theorem OMA.solution : type_of% @OMA.S_mo_342319.main := by
  refine ⟨fun n s f hs hbij => OMA.Aux342319.part1 s f hs hbij, fun n s c hs hc => ⟨?_, ?_, ?_⟩⟩
  · exact OMA.Aux342319.part2a hs hc
  · intro x _ A B
    exact (LinearEquiv.symm_apply_eq B).symm
  · intro hconn f h hf _ hmf _ _
    exact ⟨fun hiso => OMA.Aux342319.iso_forward hs hc hconn hf hmf hiso,
      fun hA => OMA.Aux342319.iso_backward hc hf hA⟩

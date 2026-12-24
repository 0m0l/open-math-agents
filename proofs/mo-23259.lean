import OMAStatements.S_mo_23259
import Mathlib
namespace OMA_H_O
open OMA.S_mo_23259

noncomputable def m (a b : ℝ) : ℝ := max 0 (min a b) + min 0 (max a b)

lemma m1 {a b : ℝ} (h : 0 ≤ a) (h2 : a ≤ b) : m a b = a := by
  unfold m; rw [min_eq_left h2, max_eq_right h2, max_eq_right h, min_eq_left (h.trans h2)]; ring
lemma m2 {a b : ℝ} (h : a ≤ 0) (h2 : b ≤ a) : m a b = a := by
  unfold m; rw [min_eq_right h2, max_eq_left h2, max_eq_left (h2.trans h), min_eq_right h]; ring
lemma m3 {a b : ℝ} (h : a ≤ 0) (h2 : 0 ≤ b) : m a b = 0 := by
  unfold m; rw [min_eq_left (h.trans h2), max_eq_right (h.trans h2), max_eq_left h, min_eq_left h2]; ring
lemma mc (a b : ℝ) : m a b = m b a := by unfold m; rw [min_comm a b, max_comm a b]
lemma ms (a : ℝ) : m a a = a := by
  rcases le_total 0 a with h | h
  · exact m1 h le_rfl
  · exact m2 h le_rfl
lemma m0 (b : ℝ) : m 0 b = 0 := by
  rcases le_total 0 b with h | h
  · exact m1 le_rfl h
  · exact m2 le_rfl h
lemma cm : Continuous (fun p : ℝ × ℝ => m p.1 p.2) := by unfold m; fun_prop

lemma cases6 (a b : ℝ) (P : Prop) (h1 : 0 ≤ a → a ≤ b → P) (h2 : 0 ≤ b → b ≤ a → P)
    (h3 : a ≤ 0 → b ≤ a → P) (h4 : b ≤ 0 → a ≤ b → P) (h5 : a ≤ 0 → 0 ≤ b → P)
    (h6 : b ≤ 0 → 0 ≤ a → P) : P := by
  rcases le_total 0 a with h | h <;> rcases le_total 0 b with h' | h' <;>
    rcases le_total a b with h'' | h'' <;> tauto

lemma inv1 {z : ℝ} (h0 : 0 < z) (h1 : z < 1) (a b : ℝ) :
    m ((a + (2*z-1) * m a b) / (2*z)) ((b - (2*z-1) * m a b) / (2*(1-z))) = m a b := by
  have hu : 0 < 2*z := by linarith
  have hv : 0 < 2*(1-z) := by linarith
  apply cases6 a b
  · intro h h'
    rw [m1 h h']
    have e : (a + (2*z-1)*a)/(2*z) = a := by field_simp; ring
    rw [e]; apply m1 h; rw [le_div_iff₀ hv]; nlinarith
  · intro h h'
    rw [mc a b, m1 h h']
    have e : (b - (2*z-1)*b)/(2*(1-z)) = b := by rw [div_eq_iff hv.ne']; ring
    rw [e, mc]; apply m1 h; rw [le_div_iff₀ hu]; nlinarith
  · intro h h'
    rw [m2 h h']
    have e : (a + (2*z-1)*a)/(2*z) = a := by field_simp; ring
    rw [e]; apply m2 h; rw [div_le_iff₀ hv]; nlinarith
  · intro h h'
    rw [mc a b, m2 h h']
    have e : (b - (2*z-1)*b)/(2*(1-z)) = b := by rw [div_eq_iff hv.ne']; ring
    rw [e, mc]; apply m2 h; rw [div_le_iff₀ hu]; nlinarith
  · intro h h'
    rw [m3 h h']; simp only [mul_zero, add_zero, sub_zero]
    exact m3 (div_nonpos_of_nonpos_of_nonneg h hu.le) (div_nonneg h' hv.le)
  · intro h h'
    rw [mc a b, m3 h h']; simp only [mul_zero, add_zero, sub_zero]
    rw [mc]
    exact m3 (div_nonpos_of_nonpos_of_nonneg h hv.le) (div_nonneg h' hu.le)

lemma inv2 {z : ℝ} (h0 : 0 < z) (h1 : z < 1) (a b : ℝ) :
    m (2*z*a - (2*z-1) * m a b) (2*(1-z)*b + (2*z-1) * m a b) = m a b := by
  apply cases6 a b
  · intro h h'
    rw [m1 h h', show 2*z*a - (2*z-1)*a = a by ring]
    apply m1 h; nlinarith
  · intro h h'
    rw [mc a b, m1 h h', show 2*(1-z)*b + (2*z-1)*b = b by ring, mc]
    apply m1 h; nlinarith
  · intro h h'
    rw [m2 h h', show 2*z*a - (2*z-1)*a = a by ring]
    apply m2 h; nlinarith
  · intro h h'
    rw [mc a b, m2 h h', show 2*(1-z)*b + (2*z-1)*b = b by ring, mc]
    apply m2 h; nlinarith
  · intro h h'
    rw [m3 h h']; apply m3 <;> nlinarith
  · intro h h'
    rw [mc a b, m3 h h', mc]; apply m3 <;> nlinarith

noncomputable def H (q : ℝ × (ℝ × ℝ)) : ℝ × ℝ :=
  (q.2.1 + (2*q.1-1) * m q.2.1 (q.2.2 - q.2.1), q.2.2)
noncomputable def K (q : ℝ × (ℝ × ℝ)) : ℝ × ℝ :=
  (q.2.1 - (2*q.1-1) * m (q.2.1/(2*q.1)) ((q.2.2 - q.2.1)/(2*(1-q.1))), q.2.2)

lemma KH {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) (p : ℝ × ℝ) : K (z, H (z, p)) = p := by
  obtain ⟨x, y⟩ := p
  have := inv1 hz.1 hz.2 x (y - x)
  simp only [H, K]
  rw [show y - (x + (2*z-1) * m x (y-x)) = y - x - (2*z-1) * m x (y-x) by ring, this]
  simp
lemma HK {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) (p : ℝ × ℝ) : H (z, K (z, p)) = p := by
  obtain ⟨x, y⟩ := p
  have h0 : z ≠ 0 := hz.1.ne'
  have h1 : 1 - z ≠ 0 := (sub_pos.2 hz.2).ne'
  have := inv2 hz.1 hz.2 (x/(2*z)) ((y - x)/(2*(1-z)))
  rw [show 2*z*(x/(2*z)) = x by field_simp,
    show 2*(1-z)*((y-x)/(2*(1-z))) = y - x by field_simp] at this
  simp only [H, K]
  rw [show ∀ t : ℝ, y - (x - t) = y - x + t by intro t; ring, this]
  simp

lemma lineH {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) (i : Fin 4) (p : ℝ × ℝ) :
    H (z, p) ∈ line z i ↔ p ∈ line (1/2) i := by
  constructor
  · intro h
    rw [← KH hz p]
    generalize H (z, p) = q at h
    obtain ⟨x, y⟩ := q
    have h0 : z ≠ 0 := hz.1.ne'
    have h1 : 1 - z ≠ 0 := (sub_pos.2 hz.2).ne'
    fin_cases i
    · change x = 0 at h
      subst h; simp [K, line, m0]
    · exact h
    · change x = y at h
      subst h; simp [K, line, mc _ 0, m0]
    · change x = z * y at h
      subst h
      change z*y - (2*z-1) * m (z*y/(2*z)) ((y-z*y)/(2*(1-z))) = 1/2*y
      rw [show z*y/(2*z) = y/2 by field_simp,
        show (y-z*y)/(2*(1-z)) = y/2 by rw [div_eq_iff (by simpa using h1)]; ring, ms]
      ring
  · intro h
    obtain ⟨x, y⟩ := p
    fin_cases i
    · change x = 0 at h
      subst h; simp [H, line, m0]
    · exact h
    · change x = y at h
      subst h; simp [H, line, mc _ 0, m0]
    · change x = 1/2 * y at h
      subst h
      change 1/2*y + (2*z-1) * m (1/2*y) (y-1/2*y) = z*y
      rw [show y - 1/2*y = 1/2*y by ring, ms]; ring

lemma mem4 (z x y : ℝ) : (x, y) ∈ fourLines z ↔ x = 0 ∨ y = 0 ∨ x = y ∨ x = z*y := by
  simp [fourLines, Set.mem_iUnion, Fin.exists_fin_succ, line]

lemma lineClosed (z : ℝ) (i : Fin 4) : IsClosed (line z i) := by
  fin_cases i
  · exact isClosed_eq continuous_fst continuous_const
  · exact isClosed_eq continuous_snd continuous_const
  · exact isClosed_eq continuous_fst continuous_snd
  · exact isClosed_eq continuous_fst (continuous_const.mul continuous_snd)
lemma lineSmul (z : ℝ) (i : Fin 4) (t : ℝ) (p : ℝ × ℝ) (h : p ∈ line z i) : t • p ∈ line z i := by
  obtain ⟨x, y⟩ := p
  fin_cases i
  · change x = 0 at h; change t * x = 0; simp [h]
  · change y = 0 at h; change t * y = 0; simp [h]
  · change x = y at h; change t * x = t * y; rw [h]
  · change x = z * y at h; change t * x = z * (t * y); rw [h]; ring
lemma fourClosed (z : ℝ) : IsClosed (fourLines z) := isClosed_iUnion_of_finite (lineClosed z)
lemma fourSmul (z : ℝ) (t : ℝ) (p : ℝ × ℝ) (h : p ∈ fourLines z) : t • p ∈ fourLines z := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
  exact Set.mem_iUnion.2 ⟨i, lineSmul z i t p hi⟩

lemma blow {S T : Set (ℝ × ℝ)} (hS : ∀ (t : ℝ) p, p ∈ S → t • p ∈ S) (hT : IsClosed T)
    (hT' : ∀ (t : ℝ) p, p ∈ T → t • p ∈ T) {φ : ℝ × ℝ → ℝ × ℝ} (h0 : φ (0,0) = (0,0))
    (hd : DifferentiableAt ℝ φ (0,0)) {r : ℝ} (hr : 0 < r)
    (h : ∀ p ∈ S, ‖p‖ < r → φ p ∈ T) : ∀ p ∈ S, fderiv ℝ φ (0,0) p ∈ T := by
  intro p hp
  have h1 : HasDerivAt (fun t : ℝ => t • p) p 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const p
  have h2 : HasFDerivAt φ (fderiv ℝ φ (0,0)) ((0:ℝ) • p) := by
    rw [zero_smul]; exact hd.hasFDerivAt
  have h3 := h2.comp_hasDerivAt (0:ℝ) h1
  have h4 := h3.tendsto_slope
  refine hT.mem_of_tendsto h4 ?_
  have h5 : ∀ᶠ t : ℝ in nhds 0, ‖t • p‖ < r := by
    have : Continuous (fun t : ℝ => ‖t • p‖) := by fun_prop
    exact this.continuousAt.eventually_lt continuousAt_const (by simpa using hr)
  filter_upwards [h5.filter_mono nhdsWithin_le_nhds] with t ht
  have e : φ ((0:ℝ) • p) = 0 := by rw [zero_smul]; exact h0
  rw [slope_def_module]
  simp only [Function.comp, e, sub_zero]
  exact hT' _ _ (h _ (hS t p hp) ht)

lemma expand (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (x y : ℝ) :
    A (x, y) = (x * (A (1,0)).1 + y * (A (0,1)).1, x * (A (1,0)).2 + y * (A (0,1)).2) := by
  have : ((x, y) : ℝ × ℝ) = x • ((1:ℝ), (0:ℝ)) + y • ((0:ℝ), (1:ℝ)) := by simp
  rw [this, map_add, map_smul, map_smul]; rfl

lemma det {A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} (hA : Function.Injective A) :
    (A (1,0)).1 * (A (0,1)).2 - (A (0,1)).1 * (A (1,0)).2 ≠ 0 := by
  intro h
  have key : ∀ x y : ℝ, A (x, y) = 0 → x = 0 ∧ y = 0 := by
    intro x y e
    have := hA (e.trans (map_zero A).symm)
    simpa using this
  have e1 := key (A (0,1)).2 (-(A (1,0)).2) (by
    rw [expand]; ext <;> simp <;> linarith)
  have e2 := key (A (0,1)).1 (-(A (1,0)).1) (by
    rw [expand]; ext <;> simp <;> linarith)
  have := key 1 0 (by ext <;> simp <;> linarith [e1.2, e2.2])
  exact one_ne_zero this.1

lemma alg {a b c d z w : ℝ} (hD : a*d - b*c ≠ 0)
    (h1 : a = 0 ∨ c = 0 ∨ a = c ∨ a = w*c) (h2 : b = 0 ∨ d = 0 ∨ b = d ∨ b = w*d)
    (h3 : a+b = 0 ∨ c+d = 0 ∨ a+b = c+d ∨ a+b = w*(c+d))
    (h4 : z*a+b = 0 ∨ z*c+d = 0 ∨ z*a+b = z*c+d ∨ z*a+b = w*(z*c+d)) 
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    w = z ∨ w = 1 - z ∨ z*w = 1 ∨ w*(1-z) = 1 ∨ z*(1-w) = 1 ∨ z*w = z+w := by
  rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;> subst h1 <;> subst h2 <;>
    first
    | (exfalso; apply hD; ring; done)
    | (rcases h3 with h3 | h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 | h4 <;> grind)

lemma rigid {z w : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    {A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} (hA : Function.Injective A)
    (h : ∀ p ∈ fourLines z, A p ∈ fourLines w) : w = z ∨ w = 1 - z := by
  have h1 := h (1,0) ((mem4 _ _ _).2 (by simp))
  have h2 := h (0,1) ((mem4 _ _ _).2 (by simp))
  have h3 := h (1,1) ((mem4 _ _ _).2 (by simp))
  have h4 := h (z,1) ((mem4 _ _ _).2 (by simp))
  rw [expand, mem4] at h1 h2 h3 h4
  simp only [one_mul, zero_mul, add_zero, zero_add] at h1 h2 h3 h4
  obtain ⟨a0, a1⟩ := hz
  obtain ⟨b0, b1⟩ := hw
  rcases alg (det hA) h1 h2 h3 h4 a0.ne' a1.ne b0.ne' b1.ne with e | e | e | e | e | e
  · exact Or.inl e
  · exact Or.inr e
  all_goals exfalso; nlinarith [mul_pos a0 b0, mul_pos a0 (sub_pos.2 b1), mul_pos b0 (sub_pos.2 a1)]

noncomputable def F : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
lemma F_apply (x y : ℝ) : F (x, y) = (y - x, y) := rfl
noncomputable def L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse F F
    (fun p => by obtain ⟨x, y⟩ := p; simp [F_apply]) (fun p => by obtain ⟨x, y⟩ := p; simp [F_apply])
lemma L_apply (x y : ℝ) : L (x, y) = (y - x, y) := rfl

lemma part4 : ∀ z1 ∈ Set.Ioo (0 : ℝ) 1, ∀ z2 ∈ Set.Ioo (0 : ℝ) 1, z2 ≠ z1 → z2 ≠ 1 - z1 →
      ¬ ∃ φ : ℝ × ℝ → ℝ × ℝ,
        φ (0, 0) = (0, 0) ∧
        DifferentiableAt ℝ φ (0, 0) ∧
        Function.Injective (fderiv ℝ φ (0, 0)) ∧
        ∃ r : ℝ, 0 < r ∧ ∀ p ∈ fourLines z1, ‖p‖ < r → φ p ∈ fourLines z2 := by
  rintro z hz w hw n1 n2 ⟨φ, h0, hd, hi, r, hr, h⟩
  rcases rigid hz hw hi (blow (fourSmul z) (fourClosed w) (fourSmul w) h0 hd hr h) with e | e
  · exact n1 e
  · exact n2 e
end OMA_H_O

open OMA.S_mo_23259 OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_23259.main := by
  refine ⟨⟨H, K, ?_, ?_, fun z hz p => KH hz p, fun z hz p => HK hz p, ?_, ?_,
    fun z hz i p => lineH hz i p, ?_⟩, ?_, ?_, part4, ?_⟩
  · apply Continuous.continuousOn
    have : Continuous (fun q : ℝ × (ℝ × ℝ) => m q.2.1 (q.2.2 - q.2.1)) :=
      cm.comp (by fun_prop : Continuous (fun q : ℝ × (ℝ × ℝ) => (q.2.1, q.2.2 - q.2.1)))
    unfold H; fun_prop
  · have : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => m (q.2.1/(2*q.1)) ((q.2.2 - q.2.1)/(2*(1-q.1))))
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ) := by
      refine cm.comp_continuousOn (ContinuousOn.prodMk (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
        (ContinuousOn.div (by fun_prop) (by fun_prop) ?_))
      · rintro q ⟨hq, -⟩; have := hq.1; positivity
      · rintro q ⟨hq, -⟩; have := hq.2; exact (by linarith : 0 < 2*(1-q.1)).ne'
    unfold K; fun_prop
  · intro p; simp [H]
  · intro z hz; simp [H, m0]
  · intro z hz p
    simp only [fourLines, Set.mem_iUnion]
    exact exists_congr fun i => lineH hz i p
  · rintro z hz w hw n ⟨φ, h0, hd, hi, r, hr, h⟩
    have h' := fun i => blow (lineSmul z i) (lineClosed w i) (lineSmul w i) h0 hd hr (h i)
    have h1 := h' 1 (1,0) rfl
    have h2 := h' 0 (0,1) rfl
    have h3 := h' 2 (1,1) rfl
    have h4 := h' 3 (z,1) (mul_one z).symm
    have hD := det hi
    rw [expand] at h3 h4
    generalize fderiv ℝ φ (0,0) (1,0) = u at *
    generalize fderiv ℝ φ (0,0) (0,1) = v at *
    change u.2 = 0 at h1
    change v.1 = 0 at h2
    change 1 * u.1 + 1 * v.1 = 1 * u.2 + 1 * v.2 at h3
    change z * u.1 + 1 * v.1 = w * (z * u.2 + 1 * v.2) at h4
    rw [h1, h2] at h3 h4 hD
    have e : u.1 = v.2 := by linarith
    rw [e] at h4 hD
    have hv : v.2 ≠ 0 := by rintro hv; apply hD; rw [hv]; ring
    exact n (mul_right_cancel₀ hv (by linarith))
  · intro z hz w hw
    constructor
    · rintro ⟨M, hM⟩
      exact rigid (A := (M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) hz hw M.injective (fun p hp => (hM p).2 hp)
    · rintro (e | e)
      · subst e; exact ⟨ContinuousLinearEquiv.refl ℝ _, fun p => Iff.rfl⟩
      · subst e
        refine ⟨L, ?_⟩
        rintro ⟨x, y⟩
        rw [L_apply, mem4, mem4]
        constructor
        · rintro (h | h | h | h)
          · right; right; left; linarith
          · right; left; exact h
          · left; linarith
          · right; right; right; linarith
        · rintro (h | h | h | h)
          · right; right; left; linarith
          · right; left; exact h
          · left; linarith
          · right; right; right; linarith
  · rintro z hz w hw n1 n2 ⟨φ, ψ, h0, h0', hd, hd', ⟨r, hr, h⟩, h2⟩
    refine part4 z hz w hw n1 n2 ⟨φ, h0, hd, ?_, h2⟩
    have hψ : HasFDerivAt ψ (fderiv ℝ ψ (0,0)) (φ (0,0)) := by rw [h0]; exact hd'.hasFDerivAt
    have hc := hψ.comp (0,0) hd.hasFDerivAt
    have hev : (id : ℝ × ℝ → ℝ × ℝ) =ᶠ[nhds (0,0)] ψ ∘ φ := by
      have : Metric.ball ((0,0) : ℝ × ℝ) r ∈ nhds ((0,0) : ℝ × ℝ) := Metric.ball_mem_nhds _ hr
      filter_upwards [this] with p hp
      exact (h p (mem_ball_zero_iff.1 hp)).symm
    have hu := (hc.congr_of_eventuallyEq hev).unique (hasFDerivAt_id _)
    intro p q hpq
    have e1 := congrArg (fun T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => T p) hu
    have e2 := congrArg (fun T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => T q) hu
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at e1 e2
    rw [← e1, ← e2, hpq]

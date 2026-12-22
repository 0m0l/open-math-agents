import OMAStatements.S_mo_428833

open Set OMA.S_mo_428833

namespace ConfigProof

variable {G S X : Type*} [Group G] [MulAction G S] [MulAction G X]

private lemma dichotomy (hc : CyclicOrderTest G S) {F : Finset S} (hn : F.card ≤ 3)
    {x : X} (hf : ∀ g : G, OMA.S_mo_428833.Fix F g → g • x = x)
    (hp : ∀ g : G, g • x = x → Preserve F g) :
    (∀ g : G, g • x = x ↔ OMA.S_mo_428833.Fix F g) ∨ (∀ g : G, g • x = x ↔ Preserve F g) := by
  classical
  by_cases h : ∀ g : G, g • x = x → OMA.S_mo_428833.Fix F g
  · exact Or.inl fun g => ⟨h g, hf g⟩
  unfold OMA.S_mo_428833.Fix at h
  push Not at h
  obtain ⟨g, hg, a, ha, hga⟩ := h
  have hgP := hp g hg
  have hb := (hgP a).mpr ha
  right
  intro p
  refine ⟨hp p, fun hP => ?_⟩
  by_contra hpx
  have moved : ∀ b ∈ F, b ≠ p • b :=
    fun b hB e => hpx (hf p (hc F hn p hP b hB e.symm))
  have h₁ : a ≠ p • (g • a) := by
    intro e
    have H : Preserve F (p * g) := by
      intro b
      rw [mul_smul, hP, hgP]
    have hx := hf _ (hc F hn _ H a ha (by rw [mul_smul, ← e]))
    rw [mul_smul, hg] at hx
    exact hpx hx
  have h₂ : g • a ≠ p • a := by
    intro e
    have H : Preserve F (p⁻¹ * g) := by
      intro b
      rw [mul_smul, ← hP (p⁻¹ • (g • b)), smul_inv_smul, hgP]
    have hx := hf _ (hc F hn _ H a ha (by rw [mul_smul, inv_smul_eq_iff, e]))
    rw [mul_smul, hg, inv_smul_eq_iff] at hx
    exact hpx hx.symm
  have h₃ : p • a ≠ p • (g • a) := fun e => hga (MulAction.injective p e).symm
  have hsub : ({a, g • a, p • a, p • (g • a)} : Finset S) ⊆ F := by
    simp [Finset.insert_subset_iff, ha, hb, (hP a).mpr ha, (hP _).mpr hb]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton] at hcard
  · omega
  · simp [h₃]
  · simp [h₂, moved _ hb]
  · simp [Ne.symm hga, moved _ ha, h₁]

private lemma transport {F D : Finset S} {t : G} (ht : ∀ a : S, t • a ∈ D ↔ a ∈ F)
    (g : G) :
    (OMA.S_mo_428833.Fix F g ↔ OMA.S_mo_428833.Fix D (t * g * t⁻¹)) ∧ (Preserve F g ↔ Preserve D (t * g * t⁻¹)) := by
  have eq (a : S) : (t * g * t⁻¹) • (t • a) = t • (g • a) := by
    rw [mul_smul, inv_smul_smul, mul_smul]
  have surj : Function.Surjective (fun a : S => t • a) :=
    fun b => ⟨t⁻¹ • b, smul_inv_smul t b⟩
  constructor
  · constructor
    · intro h b
      obtain ⟨a, rfl⟩ := surj b
      intro ha
      rw [eq, h a ((ht a).mp ha)]
    · intro h a ha
      have e := h _ ((ht a).mpr ha)
      rw [eq] at e
      exact MulAction.injective t e
  · constructor
    · intro h b
      obtain ⟨a, rfl⟩ := surj b
      rw [eq, ht, ht, h]
    · intro h a
      have e := h (t • a)
      rwa [eq, ht, ht] at e

private lemma five_types (hc : CyclicOrderTest G S) (ht : SmallTransitive G S)
    (hs : Supported G S X) :
    ∃ A : Fin 5 → Set G, ∀ x : X, ∃ (i : Fin 5) (t : G),
      ∀ g : G, g • x = x ↔ t * g * t⁻¹ ∈ A i := by
  obtain ⟨std, hstd⟩ := ht
  refine ⟨![{g | OMA.S_mo_428833.Fix (std 1) g}, {g | OMA.S_mo_428833.Fix (std 2) g}, {g | Preserve (std 2) g},
    {g | OMA.S_mo_428833.Fix (std 3) g}, {g | Preserve (std 3) g}], fun x => ?_⟩
  obtain ⟨F, hne, hn, hf, hp⟩ := hs x
  obtain ⟨t, h⟩ := hstd F hne hn
  have he := transport h
  have hpos := hne.card_pos
  have cases : F.card = 1 ∨ F.card = 2 ∨ F.card = 3 := by omega
  rcases cases with h1 | h2 | h3
  · rw [h1] at he
    refine ⟨0, t, fun g => Iff.trans ⟨?_, hf g⟩ (he g).1⟩
    intro hg a ha
    exact Finset.card_le_one.mp h1.le _ ((hp g hg a).mpr ha) _ ha
  · rw [h2] at he
    rcases dichotomy hc hn hf hp with H | H
    · exact ⟨1, t, fun g => (H g).trans (he g).1⟩
    · exact ⟨2, t, fun g => (H g).trans (he g).2⟩
  · rw [h3] at he
    rcases dichotomy hc hn hf hp with H | H
    · exact ⟨3, t, fun g => (H g).trans (he g).1⟩
    · exact ⟨4, t, fun g => (H g).trans (he g).2⟩

private noncomputable def arc (r : ℝ) : Circle := Circle.exp (Real.arccos r)

private lemma arc_re {r : ℝ} (hl : -1 ≤ r) (hu : r ≤ 1) : (arc r : ℂ).re = r := by
  rw [arc, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_arccos hl hu]

private lemma not_few {B : Type*} (f : Torus → B)
    (sep : ∀ r s : ℝ, r ∈ Ioo 0 1 → s ∈ Ioo 0 1 →
      f (1, arc r, 1) = f (1, arc s, 1) → r = s) :
    ¬ LocallyFew f := by
  let γ : ℝ → Torus := fun r => (1, arc r, 1)
  have hc : Continuous γ := by
    unfold γ arc
    fun_prop
  intro h
  obtain ⟨U, ho, hm, hf⟩ := h (γ 0)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (ho.preimage hc) 0 hm
  have sub : Ioo (0 : ℝ) (min ε 1) ⊆ Ioo 0 1 :=
    fun r hr => ⟨hr.1, (lt_min_iff.mp hr.2).2⟩
  have hi : InjOn (f ∘ γ) (Ioo 0 (min ε 1)) :=
    fun r hr s hs => sep r s (sub hr) (sub hs)
  have hmap : MapsTo (f ∘ γ) (Ioo 0 (min ε 1)) (f '' U) := by
    intro r hr
    refine ⟨γ r, hb ?_, rfl⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr.1]
    exact (lt_min_iff.mp hr.2).1
  exact Set.Ioo_infinite (lt_min hε zero_lt_one) (Set.Finite.of_injOn hmap hi hf)

private lemma effective : ∀ a, (∀ x, turn a x = x) → a = (1, 0) := by
  rintro ⟨z, s⟩ h
  have allr (r : ℝ) (hl : -1 ≤ r) (hu : r ≤ 1) : z * Circle.exp (s * r) = 1 := by
    have e := congrArg Prod.fst (h (1, arc r, 1))
    simpa only [turn, arc_re hl hu, mul_one] using e
  have hz : z = 1 := by simpa using allr 0 (by norm_num) (by norm_num)
  subst z
  suffices s = 0 by rw [this]
  by_contra hn
  let r := s / (s ^ 2 + 1)
  have hd : 0 < s ^ 2 + 1 := by positivity
  have hl : -1 ≤ r := by
    unfold r
    rw [le_div_iff₀ hd]
    nlinarith [sq_nonneg (s + 1)]
  have hu : r ≤ 1 := by
    unfold r
    rw [div_le_iff₀ hd]
    nlinarith [sq_nonneg (s - 1)]
  have he := allr r hl hu
  rw [one_mul, ← Circle.exp_zero] at he
  have pos : 0 < s * r := by
    unfold r
    rw [← mul_div_assoc]
    exact div_pos (mul_self_pos.mpr hn) hd
  have bound : s * r ≤ 1 := by
    unfold r
    rw [← mul_div_assoc, div_le_iff₀ hd]
    nlinarith
  exact pos.ne' (Circle.exp_injOn_Icc (a := 0) (b := 1) (by linarith [Real.two_le_pi])
    ⟨pos.le, bound⟩ ⟨le_rfl, zero_le_one⟩ he)

private lemma stabilizers : ¬ LocallyFew stabilizer := by
  apply not_few
  intro r s hr hs e
  have er := arc_re (show -1 ≤ r by linarith [hr.1]) hr.2.le
  have es := arc_re (show -1 ≤ s by linarith [hs.1]) hs.2.le
  by_contra hn
  let t := Real.pi / (r - s)
  let z := (Circle.exp (t * r))⁻¹
  have mem : (z, t) ∈ stabilizer (1, arc r, 1) := by
    simp [stabilizer, turn, er, z]
  rw [e] at mem
  change turn (z, t) (1, arc s, 1) = (1, arc s, 1) at mem
  have eq : z * Circle.exp (t * s) = 1 := by
    simpa only [turn, es, mul_one] using congrArg Prod.fst mem
  have ee : Circle.exp (t * r) = Circle.exp (t * s) :=
    mul_left_cancel ((show z * Circle.exp (t * r) = 1 from inv_mul_cancel _).trans eq.symm)
  have ht : t * (r - s) = Real.pi := div_mul_cancel₀ _ (sub_ne_zero.mpr hn)
  apply Circle.exp_pi_ne_one
  rw [← ht, mul_sub, Circle.exp_sub, ee, div_self']

end ConfigProof

open ConfigProof in
theorem OMA.solution : type_of% @OMA.S_mo_428833.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, effective, ?_, ?_, ?_, stabilizers⟩
  · intro G _ S _ X _ hc ht hs
    exact five_types hc ht hs
  · intro A hA act
    apply not_few
    intro r s hr hs e
    obtain ⟨g⟩ := hA
    have hm : (act g 1, arc r, (1 : Circle)) ∈
        range (fun a : A => (act a 1, arc s, (1 : Circle))) := by
      exact e ▸ (show (act g 1, arc r, (1 : Circle)) ∈
        range (fun a : A => (act a 1, arc r, (1 : Circle))) from ⟨g, rfl⟩)
    obtain ⟨a, ha⟩ := hm
    have H : arc r = arc s := congrArg (fun p : Torus => p.2.1) ha.symm
    rw [← arc_re (show -1 ≤ r by linarith [hr.1]) hr.2.le, H,
      arc_re (by linarith [hs.1]) hs.2.le]
  · unfold turn
    fun_prop
  · intro x
    simp [turn]
  · intro a b x
    apply Prod.ext
    · simp only [turn, add_mul, Circle.exp_add]
      ac_rfl
    · rfl
  · intro x
    refine ⟨(Circle.exp Real.pi, 0), fun e => Circle.exp_pi_ne_one ?_⟩
    suffices Circle.exp Real.pi * x.1 = 1 * x.1 from mul_right_cancel this
    simpa [turn] using congrArg Prod.fst e
  · intro x y
    constructor
    · rintro ⟨g, rfl⟩
      rfl
    · intro hy
      refine ⟨(y.1 * x.1⁻¹, 0), Prod.ext ?_ hy.symm⟩
      simp [turn]
  · intro x s
    refine ⟨(Circle.exp (s * (x.2.1 : ℂ).re))⁻¹, ?_⟩
    simp [stabilizer, turn]

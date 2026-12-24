import OMAStatements.S_mo_374339
import Mathlib

open MeasureTheory OMA.S_mo_374339

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem strict_map {E F : Type} [MeasurableSpace E] [MeasurableSpace F]
    {X : ℤ → Ω → E} (hX : ∀ t, Measurable (X t)) (hs : Strict μ X)
    {f : E → F} (hf : Measurable f) : Strict μ (fun t ω => f (X t ω)) := fun m t h => by
  have hg : Measurable fun (x : Fin m → E) i => f (x i) :=
    measurable_pi_lambda _ fun i => hf.comp (measurable_pi_apply i)
  exact (Measure.map_map hg (measurable_pi_lambda _ fun i => hX _)).symm.trans
    ((congrArg _ (hs m t h)).trans (Measure.map_map hg (measurable_pi_lambda _ fun i => hX _)))

private theorem strict_scale {X : ℤ → Ω → ℝ} (hX : ∀ t, Measurable (X t)) (hs : Strict μ X)
    (c : ℝ) : Strict μ (fun t ω => c * X t ω) :=
  strict_map hX hs (measurable_const.mul measurable_id)

private theorem pair_nonzero {X Y : ℤ → Ω → ℝ} (hX : IOne μ X) (hY : IOne μ Y) (a b : ℝ)
    (hn : a ≠ 0 ∨ b ≠ 0) (hs : Cointegrates μ X Y a b) : a ≠ 0 ∧ b ≠ 0 := by
  have inv (Z : ℤ → Ω → ℝ) (hZ : IOne μ Z) (c : ℝ) (hc : c ≠ 0)
      (h : Strict μ fun t ω => c * Z t ω) : False :=
    hZ.2.1 (by simpa [← mul_assoc, inv_mul_cancel₀ hc] using
      strict_scale (fun t => (hZ.1 t).const_mul c) h c⁻¹)
  exact ⟨fun ha => inv Y hY b (hn.resolve_left (· ha)) (by simpa [Cointegrates, ha] using hs),
    fun hb => inv X hX a (hn.resolve_right (· hb)) (by simpa [Cointegrates, hb] using hs)⟩

private theorem normalized {X Y : ℤ → Ω → ℝ} (hX : IOne μ X) (hY : IOne μ Y) {a b : ℝ}
    (hn : a ≠ 0 ∨ b ≠ 0) (hs : Cointegrates μ X Y a b) :
    ∃ q : ℝ, q ≠ 0 ∧ Cointegrates μ X Y q 1 := by
  have ⟨ha, hb⟩ := pair_nonzero hX hY a b hn hs
  refine ⟨a / b, div_ne_zero ha hb, ?_⟩
  unfold Cointegrates
  convert strict_scale (fun t => ((hX.1 t).const_mul a).add ((hY.1 t).const_mul b)) hs b⁻¹ using 1
  funext t ω
  simp only [Pi.add_apply]; field_simp

theorem OMA.solution : type_of% @OMA.S_mo_374339.main := by
  intro Ω _ μ _
  refine ⟨?_, ?_, ?_⟩
  · intro X Y hX hY a b hn hs
    have ⟨ha, hb⟩ := pair_nonzero hX hY a b hn hs
    refine ⟨⟨2*a, 2*b, Or.inl (mul_ne_zero two_ne_zero ha),
      fun he => ha (by linarith [congrArg Prod.fst he]), ?_⟩, normalized hX hY hn hs⟩
    unfold Cointegrates
    convert strict_scale (fun t => ((hX.1 t).const_mul a).add ((hY.1 t).const_mul b)) hs 2 using 1
    funext t ω
    simp only [Pi.add_apply]; ring
  · intro X Y hX hY a a' hs
    by_contra hn
    have hd : a - a' ≠ 0 := sub_ne_zero.mpr hn
    have hm : ∀ t, Measurable (fun ω => (a * X t ω + Y t ω, a' * X t ω + Y t ω)) :=
      fun t => ((measurable_const.mul (hX.1 t)).add (hY.1 t)).prodMk
        ((measurable_const.mul (hX.1 t)).add (hY.1 t))
    have hh := strict_map hm hs (f := fun p : ℝ × ℝ => (a - a')⁻¹ * (p.1 - p.2))
      (measurable_const.mul (measurable_fst.sub measurable_snd))
    apply hX.2.1
    convert hh using 1
    funext t ω
    field_simp
    <;> nlinarith
  · intro n T hT hp hj
    have hx (i : Fin (n + 1)) : ∃ r : ℝ, r ≠ 0 ∧ Strict μ (fun t ω => T i.succ t ω - r * T 0 t ω) := by
      obtain ⟨a,b,hn,hs⟩ := hp 0 i.succ (Fin.succ_ne_zero i).symm
      obtain ⟨q,hq,hqs⟩ := normalized (hT 0) (hT i.succ) hn hs
      refine ⟨-q, neg_ne_zero.mpr hq, ?_⟩
      simpa [Cointegrates, neg_mul, add_comm] using hqs
    choose r hr hstat using hx
    have hrs := hj r hstat
    let c : Fin (n + 2) → ℝ := Fin.cases (-(n + 1 : ℕ) : ℝ) (fun i => (r i)⁻¹)
    refine ⟨c, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
      · exact inv_ne_zero (hr j)
    let f : (Fin (n + 1) → ℝ) → ℝ := fun x => ∑ i, (r i)⁻¹ * x i
    have hf : Measurable f := Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
    have hh := strict_map (fun t => measurable_pi_lambda _ fun i =>
      ((hT i.succ).1 t).sub (measurable_const.mul ((hT 0).1 t))) hrs hf
    convert hh using 1
    funext t ω
    rw [Fin.sum_univ_succ]
    change -(↑(n + 1) : ℝ) * T 0 t ω + (∑ i, (r i)⁻¹ * T i.succ t ω) =
      ∑ i, (r i)⁻¹ * (T i.succ t ω - r i * T 0 t ω)
    simp_rw [mul_sub, ← mul_assoc _ (r _), inv_mul_cancel₀ (hr _), one_mul]
    rw [Finset.sum_sub_distrib]
    simp
    ring

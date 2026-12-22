import OMAStatements.S_mo_140435

open OMA.S_mo_140435

namespace OMA.P_mo_140435

noncomputable def Fq (l : PlaneLine) (O : ℝ × ℝ) : ℝ :=
  (1/4 + O.1^2) - (l.a*O.1 + l.b*O.2 - l.c)^2/(l.a^2+l.b^2)

noncomputable def R (O : ℝ × ℝ) : ℝ := Real.sqrt (1/4 + O.1^2)

lemma N_pos (l : PlaneLine) : 0 < l.a^2 + l.b^2 := by
  rcases l.ne with h | h
  · have h1 : 0 < l.a^2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h))
    nlinarith [sq_nonneg l.b]
  · have h1 : 0 < l.b^2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h))
    nlinarith [sq_nonneg l.a]

lemma dist_sq (l : PlaneLine) (O : ℝ × ℝ) :
    l.distTo O ^ 2 = (l.a*O.1 + l.b*O.2 - l.c)^2/(l.a^2+l.b^2) := by
  unfold PlaneLine.distTo
  rw [div_pow, sq_abs, Real.sq_sqrt (N_pos l).le]

lemma R_sq (O : ℝ × ℝ) : R O ^ 2 = 1/4 + O.1^2 := by
  unfold R; rw [Real.sq_sqrt (by positivity)]

lemma distTo_nonneg (l : PlaneLine) (O : ℝ × ℝ) : 0 ≤ l.distTo O := by
  unfold PlaneLine.distTo; positivity

lemma F_eq (l : PlaneLine) (O : ℝ × ℝ) : Fq l O = R O ^ 2 - l.distTo O ^ 2 := by
  rw [dist_sq, R_sq]; rfl

lemma reveal_pos (l : PlaneLine) (O : ℝ × ℝ) (h : 0 < Fq l O) :
    reveal l O (R O) = Reveal.chord (2 * Real.sqrt (Fq l O)) := by
  have hF := F_eq l O
  have hlt : l.distTo O < R O := by
    have := distTo_nonneg l O
    have : 0 ≤ R O := Real.sqrt_nonneg _
    nlinarith
  unfold reveal
  rw [if_pos hlt, hF]

lemma reveal_neg (l : PlaneLine) (O : ℝ × ℝ) (h : Fq l O < 0) :
    reveal l O (R O) = Reveal.miss := by
  have hF := F_eq l O
  have hlt : R O < l.distTo O := by
    have := distTo_nonneg l O
    have : 0 ≤ R O := Real.sqrt_nonneg _
    nlinarith
  unfold reveal
  rw [if_neg (not_lt.2 hlt.le), if_neg (ne_of_gt hlt)]

def L1 : PlaneLine := ⟨1, 0, 0, Or.inl one_ne_zero⟩
def L2 : PlaneLine := ⟨0, 1, 0, Or.inr one_ne_zero⟩

lemma cons (O : ℝ × ℝ) (hX : |O.1| = |O.2|) (hs : |O.1| < 1/2) :
    Consistent L1 L2 1 1 O (R O) := by
  have h2 : O.2^2 = O.1^2 := by rw [← sq_abs O.2, ← hX, sq_abs]
  have hq : Real.sqrt (1/4) = 1/2 := by
    rw [show (1/4:ℝ) = (1/2)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hF1 : Fq L1 O = 1/4 := by simp only [Fq, L1]; ring
  have hF2 : Fq L2 O = 1/4 := by simp only [Fq, L2]; linear_combination (-1:ℝ) * h2
  refine ⟨Real.sqrt_pos.2 (by positivity), ?_, ?_, ?_⟩
  · calc R O ≤ Real.sqrt 1 :=
          Real.sqrt_le_sqrt (by nlinarith [sq_abs O.1, abs_nonneg O.1])
      _ = 1 := Real.sqrt_one
  · rw [reveal_pos _ _ (by rw [hF1]; norm_num), hF1, hq]; norm_num
  · rw [reveal_pos _ _ (by rw [hF2]; norm_num), hF2, hq]; norm_num

lemma Fq_cont (l : PlaneLine) : Continuous (Fq l) := by
  show Continuous (fun O : ℝ × ℝ =>
    (1/4 + O.1^2) - (l.a*O.1 + l.b*O.2 - l.c)^2/(l.a^2+l.b^2))
  fun_prop

lemma locpos (g : ℝ × ℝ → ℝ) (hg : Continuous g) (h : 0 < g (0,0)) :
    ∃ ε > 0, ∀ O : ℝ × ℝ, |O.1| < ε → |O.2| < ε → 0 < g O := by
  have := (hg.tendsto (0,0)).eventually (lt_mem_nhds h)
  rcases Metric.eventually_nhds_iff.1 this with ⟨ε, hε, H⟩
  refine ⟨ε, hε, fun O h1 h2 => H ?_⟩
  simp only [Prod.dist_eq, Real.dist_eq, sub_zero]
  exact max_lt h1 h2

lemma ivt2 (u v : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v) (h0 : u 0 = v 0)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hs : (u 0 ≤ u δ ∧ u 0 ≤ v δ) ∨ (u δ ≤ u 0 ∧ v δ ≤ u 0)) :
    ∃ s₁ s₂, 0 ≤ s₁ ∧ s₁ ≤ δ ∧ 0 ≤ s₂ ∧ s₂ ≤ δ ∧ (s₁ = δ ∨ s₂ = δ) ∧ u s₁ = v s₂ ∧
      (u s₁ = u δ ∨ u s₁ = v δ) := by
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases le_total (u δ) (v δ) with h | h
  · obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ :=
      intermediate_value_Icc hδ hv.continuousOn ⟨by rw [← h0]; exact h1, h⟩
    exact ⟨δ, s, hδ, le_rfl, hs0, hs1, Or.inl rfl, hs.symm, Or.inl rfl⟩
  · obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := intermediate_value_Icc hδ hu.continuousOn ⟨h2, h⟩
    exact ⟨s, δ, hs0, hs1, hδ, le_rfl, Or.inr rfl, hs, Or.inr hs⟩
  · obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := intermediate_value_Icc' hδ hu.continuousOn ⟨h, h2⟩
    exact ⟨s, δ, hs0, hs1, hδ, le_rfl, Or.inr rfl, hs, Or.inr hs⟩
  · obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ :=
      intermediate_value_Icc' hδ hv.continuousOn ⟨h, by rw [← h0]; exact h1⟩
    exact ⟨δ, s, hδ, le_rfl, hs0, hs1, Or.inl rfl, hs.symm, Or.inl rfl⟩

lemma fromPair (l : PlaneLine) (e₁ e₂ f₁ f₂ : ℝ) (ha : |e₁| = 1) (hb : |e₂| = 1)
    (hc : |f₁| = 1) (hd : |f₂| = 1)
    (hne : f₁ = -e₁ ∨ f₂ = -e₂) (δ ε : ℝ) (hδ : 0 < δ) (hδε : δ < ε)
    (hs : (Fq l (0,0) ≤ Fq l (e₁*δ, e₂*δ) ∧ Fq l (0,0) ≤ Fq l (f₁*δ, f₂*δ)) ∨
          (Fq l (e₁*δ, e₂*δ) ≤ Fq l (0,0) ∧ Fq l (f₁*δ, f₂*δ) ≤ Fq l (0,0)))
    (p1 : 0 < Fq l (e₁*δ, e₂*δ)) (p2 : 0 < Fq l (f₁*δ, f₂*δ)) :
    ∃ O O' : ℝ × ℝ, O ≠ O' ∧ |O.1| = |O.2| ∧ |O'.1| = |O'.2| ∧ |O.1| < ε ∧ |O'.1| < ε ∧
      Fq l O = Fq l O' ∧ 0 < Fq l O := by
  have hu : Continuous fun t : ℝ => Fq l (e₁*t, e₂*t) := (Fq_cont l).comp (by fun_prop)
  have hv : Continuous fun t : ℝ => Fq l (f₁*t, f₂*t) := (Fq_cont l).comp (by fun_prop)
  have h0 : (fun t : ℝ => Fq l (e₁*t, e₂*t)) 0 = (fun t : ℝ => Fq l (f₁*t, f₂*t)) 0 := by
    simp only [mul_zero]
  obtain ⟨s₁, s₂, h1, h2, h3, h4, h5, h6, h7⟩ :=
    ivt2 _ _ hu hv h0 δ hδ.le (by simp only [mul_zero]; exact hs)
  refine ⟨(e₁*s₁, e₂*s₁), (f₁*s₂, f₂*s₂), ?_, ?_, ?_, ?_, ?_, h6, ?_⟩
  · intro heq
    rw [Prod.mk.injEq] at heq
    have he1 : e₁ ≠ 0 := by intro h; rw [h, abs_zero] at ha; norm_num at ha
    have he2 : e₂ ≠ 0 := by intro h; rw [h, abs_zero] at hb; norm_num at hb
    have hsum : s₁ + s₂ = 0 := by
      rcases hne with h | h
      · rw [h] at heq
        have : e₁ * (s₁ + s₂) = 0 := by linear_combination heq.1
        rcases mul_eq_zero.1 this with h' | h'
        · exact absurd h' he1
        · exact h'
      · rw [h] at heq
        have : e₂ * (s₁ + s₂) = 0 := by linear_combination heq.2
        rcases mul_eq_zero.1 this with h' | h'
        · exact absurd h' he2
        · exact h'
    rcases h5 with h | h <;> linarith
  · show |e₁ * s₁| = |e₂ * s₁|
    rw [abs_mul, abs_mul, ha, hb]
  · show |f₁ * s₂| = |f₂ * s₂|
    rw [abs_mul, abs_mul, hc, hd]
  · show |e₁ * s₁| < ε
    rw [abs_mul, ha, one_mul, abs_of_nonneg h1]; linarith
  · show |f₁ * s₂| < ε
    rw [abs_mul, hc, one_mul, abs_of_nonneg h3]; linarith
  · rcases h7 with h | h
    · rw [show Fq l (e₁*s₁, e₂*s₁) = Fq l (e₁*δ, e₂*δ) from h]; exact p1
    · rw [show Fq l (e₁*s₁, e₂*s₁) = Fq l (f₁*δ, f₂*δ) from h]; exact p2

lemma tpos (l : PlaneLine) (h0 : Fq l (0,0) = 0) (e₁ e₂ : ℝ) (he : e₁^2 = 1)
    (hs : 0 ≤ (l.a*e₁ + l.b*e₂) * l.c) :
    ∀ᶠ s in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < Fq l (e₁*s, e₂*s) := by
  have hN := N_pos l
  have hc : l.c^2 = 1/4 * (l.a^2+l.b^2) := by
    have h1 : Fq l (0,0) = 1/4 - l.c^2/(l.a^2+l.b^2) := by simp only [Fq]; ring
    rw [h1] at h0
    exact (div_eq_iff hN.ne').1 (by linarith)
  have key : ∀ s : ℝ, Fq l (e₁*s, e₂*s) * (l.a^2+l.b^2) =
      s * (s*((l.a^2+l.b^2) - (l.a*e₁+l.b*e₂)^2) + 2*((l.a*e₁+l.b*e₂)*l.c)) := by
    intro s
    simp only [Fq]
    rw [sub_mul, div_mul_cancel₀ _ hN.ne']
    linear_combination ((l.a^2+l.b^2)*s^2) * he - hc
  have fin : ∀ s : ℝ,
      0 < s * (s*((l.a^2+l.b^2) - (l.a*e₁+l.b*e₂)^2) + 2*((l.a*e₁+l.b*e₂)*l.c)) →
      0 < Fq l (e₁*s, e₂*s) := by
    intro s hp
    exact lt_of_mul_lt_mul_right (by rw [zero_mul, key s]; exact hp) hN.le
  rcases hs.lt_or_eq with hp | hz
  · have hcont : Continuous fun s : ℝ =>
        s*((l.a^2+l.b^2) - (l.a*e₁+l.b*e₂)^2) + 2*((l.a*e₁+l.b*e₂)*l.c) := by fun_prop
    have h1 := hcont.tendsto 0
    simp only [zero_mul, zero_add] at h1
    have ev := h1.eventually (lt_mem_nhds (a := (0:ℝ)) (by linarith))
    filter_upwards [nhdsWithin_le_nhds ev, self_mem_nhdsWithin] with s hs1 hs2
    exact fin s (mul_pos hs2 hs1)
  · have hc0 : l.c ≠ 0 := by intro h; rw [h] at hc; nlinarith
    have hp0 : l.a*e₁ + l.b*e₂ = 0 := by
      rcases mul_eq_zero.1 hz.symm with h | h
      · exact h
      · exact absurd h hc0
    filter_upwards [self_mem_nhdsWithin] with s hs2
    apply fin s
    rw [hp0]
    have hs2' : (0:ℝ) < s := hs2
    have : s*((l.a^2+l.b^2) - 0^2) + 2*(0*l.c) = s*(l.a^2+l.b^2) := by ring
    rw [this]
    exact mul_pos hs2' (mul_pos hs2' hN)

lemma collide (l : PlaneLine) (ε : ℝ) (hε : 0 < ε) (h0 : 0 ≤ Fq l (0,0)) :
    ∃ O O' : ℝ × ℝ, O ≠ O' ∧ |O.1| = |O.2| ∧ |O'.1| = |O'.2| ∧ |O.1| < ε ∧ |O'.1| < ε ∧
      Fq l O = Fq l O' ∧ 0 < Fq l O := by
  have a1 : |(1:ℝ)| = 1 := abs_one
  have a2 : |(-1:ℝ)| = 1 := by norm_num
  rcases h0.lt_or_eq with hp | hz
  · obtain ⟨ρ, hρ, H⟩ := locpos (Fq l) (Fq_cont l) hp
    obtain ⟨δ, hδ, hδρ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ρ ∧ δ < ε :=
      ⟨min ρ ε / 2, by have := lt_min hρ hε; linarith,
        by have := min_le_left ρ ε; have := lt_min hρ hε; linarith,
        by have := min_le_right ρ ε; have := lt_min hρ hε; linarith⟩
    have P : ∀ e₁ e₂ : ℝ, |e₁| = 1 → |e₂| = 1 → 0 < Fq l (e₁*δ, e₂*δ) := by
      intro e₁ e₂ h1 h2
      apply H
      · show |e₁ * δ| < ρ
        rw [abs_mul, h1, one_mul, abs_of_pos hδ]; exact hδρ
      · show |e₂ * δ| < ρ
        rw [abs_mul, h2, one_mul, abs_of_pos hδ]; exact hδρ
    rcases le_total (Fq l (0,0)) (Fq l (1*δ, 1*δ)) with c1 | c1 <;>
    rcases le_total (Fq l (0,0)) (Fq l ((-1)*δ, (-1)*δ)) with c2 | c2 <;>
    rcases le_total (Fq l (0,0)) (Fq l (1*δ, (-1)*δ)) with c3 | c3
    all_goals first
      | exact fromPair l 1 1 (-1) (-1) a1 a1 a2 a2 (Or.inl (by norm_num)) δ ε hδ hδε
          (Or.inl ⟨c1, c2⟩) (P _ _ a1 a1) (P _ _ a2 a2)
      | exact fromPair l 1 1 (-1) (-1) a1 a1 a2 a2 (Or.inl (by norm_num)) δ ε hδ hδε
          (Or.inr ⟨c1, c2⟩) (P _ _ a1 a1) (P _ _ a2 a2)
      | exact fromPair l 1 1 1 (-1) a1 a1 a1 a2 (Or.inr (by norm_num)) δ ε hδ hδε
          (Or.inl ⟨c1, c3⟩) (P _ _ a1 a1) (P _ _ a1 a2)
      | exact fromPair l 1 1 1 (-1) a1 a1 a1 a2 (Or.inr (by norm_num)) δ ε hδ hδε
          (Or.inr ⟨c1, c3⟩) (P _ _ a1 a1) (P _ _ a1 a2)
      | exact fromPair l (-1) (-1) 1 (-1) a2 a2 a1 a2 (Or.inl (by norm_num)) δ ε hδ hδε
          (Or.inl ⟨c2, c3⟩) (P _ _ a2 a2) (P _ _ a1 a2)
      | exact fromPair l (-1) (-1) 1 (-1) a2 a2 a1 a2 (Or.inl (by norm_num)) δ ε hδ hδε
          (Or.inr ⟨c2, c3⟩) (P _ _ a2 a2) (P _ _ a1 a2)
  · have hz' : Fq l (0,0) = 0 := hz.symm
    obtain ⟨e, he1, he2⟩ : ∃ e : ℝ, |e| = 1 ∧ 0 ≤ (l.a*e + l.b*e)*l.c := by
      rcases le_total 0 ((l.a*1 + l.b*1)*l.c) with h | h
      · exact ⟨1, a1, h⟩
      · exact ⟨-1, a2, by nlinarith⟩
    obtain ⟨f, hf1, hf2⟩ : ∃ f : ℝ, |f| = 1 ∧ 0 ≤ (l.a*f + l.b*(-f))*l.c := by
      rcases le_total 0 ((l.a*1 + l.b*(-1))*l.c) with h | h
      · exact ⟨1, a1, h⟩
      · exact ⟨-1, a2, by nlinarith⟩
    have esq : e^2 = 1 := by rw [← sq_abs, he1]; norm_num
    have fsq : f^2 = 1 := by rw [← sq_abs, hf1]; norm_num
    have hf1' : |-f| = 1 := by rw [abs_neg]; exact hf1
    have hne : f = -e ∨ -f = -e := by
      rcases (abs_eq zero_le_one).1 he1 with h | h <;>
        rcases (abs_eq zero_le_one).1 hf1 with h' | h' <;> rw [h, h'] <;> norm_num
    have ev := (tpos l hz' e e esq he2).and
      ((tpos l hz' f (-f) fsq hf2).and (Ioo_mem_nhdsGT hε))
    obtain ⟨s, hs1, hs2, hs3⟩ := ev.exists
    exact fromPair l e e f (-f) he1 he1 hf1 hf1' hne s ε hs3.1 hs3.2
      (Or.inl ⟨by rw [hz']; exact hs1.le, by rw [hz']; exact hs2.le⟩) hs1 hs2

end OMA.P_mo_140435

open OMA.P_mo_140435 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_140435.main) := by
  intro hmain
  obtain ⟨l₃, l₄, hl⟩ := hmain L1 L2 (by simp [L1, L2]) 1 1 (by norm_num) le_rfl one_pos
  have contra : ∀ O O' : ℝ × ℝ, O ≠ O' → |O.1| = |O.2| → |O'.1| = |O'.2| →
      |O.1| < 1/2 → |O'.1| < 1/2 →
      outcome l₃ l₄ O (R O) = outcome l₃ l₄ O' (R O') → False := by
    intro O O' hne h1 h2 h3 h4 heq
    exact hne (hl O O' (R O) (R O') (cons O h1 h3) (cons O' h2 h4) heq)
  have outHit : ∀ O O' : ℝ × ℝ, 0 < Fq l₃ O → Fq l₃ O = Fq l₃ O' →
      outcome l₃ l₄ O (R O) = outcome l₃ l₄ O' (R O') := by
    intro O O' hp he
    have h1 := reveal_pos l₃ O hp
    have h2 := reveal_pos l₃ O' (by rw [← he]; exact hp)
    unfold outcome
    rw [h1, h2, he]
  have outMiss : ∀ O O' : ℝ × ℝ, Fq l₃ O < 0 → Fq l₃ O' < 0 →
      reveal l₄ O (R O) = reveal l₄ O' (R O') →
      outcome l₃ l₄ O (R O) = outcome l₃ l₄ O' (R O') := by
    intro O O' h1 h2 h3
    unfold outcome
    rw [reveal_neg l₃ O h1, reveal_neg l₃ O' h2, h3]
  rcases le_or_gt 0 (Fq l₃ (0,0)) with h3 | h3
  · obtain ⟨O, O', hne, a1, a2, a3, a4, a5, a6⟩ := collide l₃ (1/2) (by norm_num) h3
    exact contra O O' hne a1 a2 a3 a4 (outHit O O' a6 a5)
  · obtain ⟨ρ, hρ, H⟩ := locpos (fun O => -Fq l₃ O) (Fq_cont l₃).neg (neg_pos.2 h3)
    have H' : ∀ O : ℝ × ℝ, |O.1| < ρ → |O.2| < ρ → Fq l₃ O < 0 :=
      fun O a b => neg_pos.1 (H O a b)
    rcases le_or_gt 0 (Fq l₄ (0,0)) with h4 | h4
    · obtain ⟨O, O', hne, a1, a2, a3, a4, a5, a6⟩ :=
        collide l₄ (min ρ (1/2)) (lt_min hρ (by norm_num)) h4
      have b1 : |O.1| < ρ := lt_of_lt_of_le a3 (min_le_left _ _)
      have b2 : |O'.1| < ρ := lt_of_lt_of_le a4 (min_le_left _ _)
      have b3 : |O.1| < 1/2 := lt_of_lt_of_le a3 (min_le_right _ _)
      have b4 : |O'.1| < 1/2 := lt_of_lt_of_le a4 (min_le_right _ _)
      refine contra O O' hne a1 a2 b3 b4 (outMiss O O' (H' O b1 (a1 ▸ b1))
        (H' O' b2 (a2 ▸ b2)) ?_)
      rw [reveal_pos l₄ O a6, reveal_pos l₄ O' (by rw [← a5]; exact a6), a5]
    · obtain ⟨σ, hσ, G⟩ := locpos (fun O => -Fq l₄ O) (Fq_cont l₄).neg (neg_pos.2 h4)
      obtain ⟨t, ht, htρ, htσ, ht2⟩ : ∃ t : ℝ, 0 < t ∧ t < ρ ∧ t < σ ∧ t < 1/2 :=
        ⟨min (min ρ σ) (1/2) / 2,
          by have := lt_min (lt_min hρ hσ) (by norm_num : (0:ℝ) < 1/2); linarith,
          by have := min_le_left (min ρ σ) (1/2); have := min_le_left ρ σ
             have := lt_min (lt_min hρ hσ) (by norm_num : (0:ℝ) < 1/2); linarith,
          by have := min_le_left (min ρ σ) (1/2); have := min_le_right ρ σ
             have := lt_min (lt_min hρ hσ) (by norm_num : (0:ℝ) < 1/2); linarith,
          by have := min_le_right (min ρ σ) (1/2)
             have := lt_min (lt_min hρ hσ) (by norm_num : (0:ℝ) < 1/2); linarith⟩
      have at1 : |t| = t := abs_of_pos ht
      have at2 : |-t| = t := by rw [abs_neg, at1]
      have hne : ((t, t) : ℝ × ℝ) ≠ (-t, -t) := by
        intro h
        have := congrArg Prod.fst h
        simp only at this
        linarith
      refine contra (t, t) (-t, -t) hne rfl rfl (by simp only [at1]; exact ht2)
        (by simp only [at2]; exact ht2) (outMiss _ _ ?_ ?_ ?_)
      · exact H' _ (by simp only [at1]; exact htρ) (by simp only [at1]; exact htρ)
      · exact H' _ (by simp only [at2]; exact htρ) (by simp only [at2]; exact htρ)
      · rw [reveal_neg l₄ _ (neg_pos.1 (G _ (by simp only [at1]; exact htσ)
            (by simp only [at1]; exact htσ))),
          reveal_neg l₄ _ (neg_pos.1 (G _ (by simp only [at2]; exact htσ)
            (by simp only [at2]; exact htσ)))]

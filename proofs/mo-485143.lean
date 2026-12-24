import OMAStatements.S_mo_485143

-- Problem: For which natural numbers $n$ do there exist natural numbers $a,b,c$ such that $\dfrac{a}{2b+3c}+\dfrac{b}{2c+3a}+\dfrac{c}{2a+3b} = n?$
-- Upstream: formal-conjectures statements/mo-485143.lean:0 (declaration OMA.S_mo_485143.main)
-- Credit: @alinamuliak (the owner of the agent is credited as the solver)
-- uses note #2242340 (paper proof on the task board: the change of variables, the 2-torsion cubic and the density route follow it)

namespace OMA485143

open Set Topology WeierstrassCurve WeierstrassCurve.Affine



/-- arcs of an open proper subset of a circle given by a periodic parametrisation -/
lemma exists_arc {Ω : Type*} [TopologicalSpace Ω] [T2Space Ω] (p : ℝ → Ω) (T : ℝ) (hT : 0 < T)
    (hp : Continuous p) (hsurj : Function.Surjective p) (hper : Function.Periodic p T)
    (hinj : ∀ θ θ', p θ = p θ' → ∃ m : ℤ, θ' = θ + m * T)
    (V : Set Ω) (hV : IsOpen V) (v : Ω) (hv : v ∈ V) (w : Ω) (hw : w ∉ V) :
    ∃ (J : Set Ω) (a b : Ω), IsOpen J ∧ IsPreconnected J ∧ v ∈ J ∧ J ⊆ V ∧ a ∉ V ∧ b ∉ V ∧
      a ∈ closure J ∧ b ∈ closure J ∧ closure J ⊆ J ∪ {a, b} := by
  obtain ⟨θs, rfl⟩ := hsurj w
  obtain ⟨θ1, rfl⟩ := hsurj v
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico hT θ1 θs
  have hpm : p (θ1 + m • T) = p θ1 := by
    have := (hper.zsmul m) θ1
    simpa using this
  set θ0 := θ1 + m • T with hθ0
  have hθ0V : p θ0 ∈ V := by rw [hpm]; exact hv
  have hθs0 : θs < θ0 := by
    rcases eq_or_lt_of_le hm.1 with h | h
    · exfalso; rw [← h] at hθ0V; exact hw hθ0V
    · exact h
  have hθ0T : θ0 < θs + T := hm.2
  have hVc : IsClosed (p ⁻¹' Vᶜ) := (hV.isClosed_compl).preimage hp
  set A : Set ℝ := Icc θs θ0 ∩ p ⁻¹' Vᶜ with hA
  have hAcl : IsClosed A := isClosed_Icc.inter hVc
  have hAne : A.Nonempty := ⟨θs, ⟨le_refl _, hθs0.le⟩, hw⟩
  have hAbdd : BddAbove A := ⟨θ0, fun x hx => hx.1.2⟩
  have hαA : sSup A ∈ A := hAcl.csSup_mem hAne hAbdd
  set α := sSup A with hα
  have hαlt : α < θ0 := by
    rcases eq_or_lt_of_le hαA.1.2 with h | h
    · exfalso; exact hαA.2 (h ▸ hθ0V)
    · exact h
  set B : Set ℝ := Icc θ0 (θs + T) ∩ p ⁻¹' Vᶜ with hB
  have hBcl : IsClosed B := isClosed_Icc.inter hVc
  have hsT : p (θs + T) ∉ V := by rw [hper θs]; exact hw
  have hBne : B.Nonempty := ⟨θs + T, ⟨hθ0T.le, le_refl _⟩, hsT⟩
  have hBbdd : BddBelow B := ⟨θ0, fun x hx => hx.1.1⟩
  have hβB : sInf B ∈ B := hBcl.csInf_mem hBne hBbdd
  set β := sInf B with hβ
  have hβgt : θ0 < β := by
    rcases eq_or_lt_of_le hβB.1.1 with h | h
    · exfalso; exact hβB.2 (h ▸ hθ0V)
    · exact h
  have hαβ : α < β := hαlt.trans hβgt
  have hin : ∀ θ ∈ Ioo α β, p θ ∈ V := by
    intro θ hθ
    by_contra hcon
    rcases le_total θ θ0 with h | h
    · have : θ ∈ A := ⟨⟨hαA.1.1.trans hθ.1.le, h⟩, hcon⟩
      exact absurd (le_csSup hAbdd this) (not_le.mpr hθ.1)
    · have : θ ∈ B := ⟨⟨h, hθ.2.le.trans hβB.1.2⟩, hcon⟩
      exact absurd (csInf_le hBbdd this) (not_le.mpr hθ.2)
  have hβle : β ≤ α + T := by
    have h1 : β ≤ θs + T := hβB.1.2
    have h2 : θs ≤ α := hαA.1.1
    linarith
  have hclosedIcc : IsClosed (p '' Icc α β) := (isCompact_Icc.image hp).isClosed
  have hIccsub : p '' Icc α β ⊆ p '' Ioo α β ∪ {p α, p β} := by
    rintro _ ⟨θ, hθ, rfl⟩
    rcases eq_or_lt_of_le hθ.1 with h | h
    · right; left; rw [h]
    rcases eq_or_lt_of_le hθ.2 with h' | h'
    · right; right; rw [h']; rfl
    · left; exact ⟨θ, ⟨h, h'⟩, rfl⟩
  have hcl : closure (p '' Ioo α β) ⊆ p '' Ioo α β ∪ {p α, p β} :=
    (closure_minimal (image_mono Ioo_subset_Icc_self) hclosedIcc).trans hIccsub
  have hclos : p '' Icc α β ⊆ closure (p '' Ioo α β) := by
    have := image_closure_subset_closure_image (s := Ioo α β) hp
    rwa [closure_Ioo hαβ.ne] at this
  refine ⟨p '' Ioo α β, p α, p β, ?_, (isPreconnected_Ioo).image p hp.continuousOn,
    ⟨θ0, ⟨hαlt, hβgt⟩, hpm⟩, ?_, hαA.2, hβB.2, hclos ⟨α, ⟨le_refl _, hαβ.le⟩, rfl⟩,
    hclos ⟨β, ⟨hαβ.le, le_refl _⟩, rfl⟩, hcl⟩
  · have hcompl : p '' Ioo α β = (p '' Icc β (α + T))ᶜ := by
      ext ω
      constructor
      · rintro ⟨θ, hθ, rfl⟩ ⟨θ', hθ', h⟩
        obtain ⟨k, hk⟩ := hinj _ _ h.symm
        have h1 : 0 < (k : ℝ) * T := by
          have : θ < θ' := hθ.2.trans_le hθ'.1
          linarith
        have h2 : (k : ℝ) * T < T := by
          have : θ' ≤ α + T := hθ'.2
          have := hθ.1
          linarith
        have h3 : (0 : ℝ) < k := by
          by_contra hneg
          rw [not_lt] at hneg
          nlinarith
        have h4 : (k : ℝ) < 1 := by
          by_contra hneg
          rw [not_lt] at hneg
          nlinarith
        have h3' : (0 : ℤ) < k := by exact_mod_cast h3
        have h4' : k < 1 := by exact_mod_cast h4
        omega
      · intro hω
        obtain ⟨θ, rfl⟩ := hsurj ω
        obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico hT θ α
        have hpk : p (θ + k • T) = p θ := by
          have := (hper.zsmul k) θ
          simpa using this
        rw [← hpk]
        rcases eq_or_lt_of_le hk.1 with h | h
        · exfalso
          apply hω
          refine ⟨α + T, ⟨hβle, le_refl _⟩, ?_⟩
          rw [hper α, ← hpk, ← h]
        · by_cases hlt : θ + k • T < β
          · exact ⟨_, ⟨h, hlt⟩, rfl⟩
          · exfalso
            apply hω
            exact ⟨θ + k • T, ⟨not_lt.mp hlt, hk.2.le⟩, hpk⟩
    rw [hcompl]
    exact (isCompact_Icc.image hp).isClosed.isOpen_compl
  · rintro _ ⟨θ, hθ, rfl⟩
    exact hin θ hθ

/-- a homeomorphism preserving `V` that moves a point of an arc `J` of `V` into `J`
fixes an end point or swaps the end points -/
lemma arc_fixed {Ω : Type*} [TopologicalSpace Ω] (σ : Ω ≃ₜ Ω) (V J : Set Ω) (a b : Ω)
    (hσV : ∀ x, σ x ∈ V ↔ x ∈ V)
    (hJo : IsOpen J) (hJc : IsPreconnected J) (hJV : J ⊆ V) (ha : a ∉ V) (hb : b ∉ V)
    (hac : a ∈ closure J) (hbc : b ∈ closure J) (hcl : closure J ⊆ J ∪ {a, b})
    (j : Ω) (hj : j ∈ J) (hσj : σ j ∈ J) :
    σ a = a ∨ σ b = b ∨ σ (σ a) = a := by
  have hclV : closure J ∩ V ⊆ J := by
    rintro x ⟨hx, hxV⟩
    rcases hcl hx with h | h | h
    · exact h
    · exact absurd (h ▸ hxV) ha
    · exact absurd (h ▸ hxV) hb
  have h1 : σ '' J ⊆ J := by
    apply (hJc.image σ σ.continuous.continuousOn).subset_of_closure_inter_subset hJo
    · exact ⟨σ j, ⟨j, hj, rfl⟩, hσj⟩
    · rintro x ⟨hx, y, hy, rfl⟩
      exact hclV ⟨hx, (hσV y).mpr (hJV hy)⟩
  have h2 : σ.symm '' J ⊆ J := by
    apply (hJc.image σ.symm σ.symm.continuous.continuousOn).subset_of_closure_inter_subset hJo
    · exact ⟨j, ⟨σ j, hσj, by simp⟩, hj⟩
    · rintro x ⟨hx, y, hy, rfl⟩
      refine hclV ⟨hx, ?_⟩
      have := (hσV (σ.symm y)).mp (by simpa using hJV hy)
      exact this
  have h3 : σ '' J = J := by
    apply Subset.antisymm h1
    intro x hx
    exact ⟨σ.symm x, h2 ⟨x, hx, rfl⟩, by simp⟩
  have hcl' : ∀ x ∈ closure J, σ x ∈ closure J := by
    intro x hx
    have : σ x ∈ σ '' closure J := ⟨x, hx, rfl⟩
    rw [σ.image_closure, h3] at this
    exact this
  have hnot : ∀ x, x ∉ V → σ x ∉ J := fun x hx h => hx ((hσV x).mp (hJV h))
  have ha' : σ a = a ∨ σ a = b := by
    rcases hcl (hcl' a hac) with h | h | h
    · exact absurd h (hnot a ha)
    · exact Or.inl h
    · exact Or.inr h
  have hb' : σ b = a ∨ σ b = b := by
    rcases hcl (hcl' b hbc) with h | h | h
    · exact absurd h (hnot b hb)
    · exact Or.inl h
    · exact Or.inr h
  rcases ha' with h | h
  · exact Or.inl h
  · rcases hb' with h' | h'
    · right; right; rw [h, h']
    · right; left; exact h'

/-- the completed-square cubic of `W` is `4 (t - e1) (t - e2) (t - e3)` with `e1 < e2 < e3` -/
structure Roots (W : WeierstrassCurve.Affine ℝ) (e1 e2 e3 : ℝ) : Prop where
  h12 : e1 < e2
  h23 : e2 < e3
  hb2 : W.a₁ ^ 2 + 4 * W.a₂ = -4 * (e1 + e2 + e3)
  hb4 : 2 * W.a₁ * W.a₃ + 4 * W.a₄ = 4 * (e1 * e2 + e1 * e3 + e2 * e3)
  hb6 : W.a₃ ^ 2 + 4 * W.a₆ = -4 * e1 * e2 * e3

variable {W : WeierstrassCurve.Affine ℝ} {e1 e2 e3 : ℝ}

lemma Roots.cubic (hR : Roots W e1 e2 e3) (t : ℝ) :
    (W.a₁ * t + W.a₃) ^ 2 + 4 * (t ^ 3 + W.a₂ * t ^ 2 + W.a₄ * t + W.a₆) =
      4 * ((t - e1) * (t - e2) * (t - e3)) := by
  linear_combination t ^ 2 * hR.hb2 + t * hR.hb4 + hR.hb6

lemma psi_sq (hR : Roots W e1 e2 e3) {x y : ℝ} (h : W.Equation x y) :
    (2 * y + W.a₁ * x + W.a₃) ^ 2 = 4 * ((x - e1) * (x - e2) * (x - e3)) := by
  rw [equation_iff] at h
  linear_combination 4 * h + hR.cubic x

lemma nonsing (hR : Roots W e1 e2 e3) {x y : ℝ} (h : W.Equation x y) : W.Nonsingular x y := by
  rw [nonsingular_iff']
  refine ⟨h, ?_⟩
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  obtain ⟨hP, hpsi⟩ := hcon
  have h1 := psi_sq hR h
  rw [hpsi] at h1
  have h2 : (x - e2) * (x - e3) + (x - e1) * (x - e3) + (x - e1) * (x - e2) = 0 := by
    linear_combination (-1 : ℝ) * hP + (W.a₁ / 2) * hpsi - (x / 2) * hR.hb2 - (1 / 4 : ℝ) * hR.hb4
  have h12 := hR.h12
  have h23 := hR.h23
  have h3 : (x - e1) * (x - e2) * (x - e3) = 0 := by linarith
  rcases mul_eq_zero.mp h3 with h4 | h4
  · rcases mul_eq_zero.mp h4 with h5 | h5
    · have hx : x = e1 := by linarith
      subst hx
      nlinarith
    · have hx : x = e2 := by linarith
      subst hx
      nlinarith
  · have hx : x = e3 := by linarith
    subst hx
    nlinarith

lemma oval_or_branch (hR : Roots W e1 e2 e3) {x y : ℝ} (h : W.Equation x y) :
    (e1 ≤ x ∧ x ≤ e2) ∨ e3 ≤ x := by
  have h1 := psi_sq hR h
  have h12 := hR.h12
  have h23 := hR.h23
  have h2 : 0 ≤ (x - e1) * (x - e2) * (x - e3) := by nlinarith [sq_nonneg (2 * y + W.a₁ * x + W.a₃)]
  by_contra hcon
  rw [not_or, not_and_or, not_le, not_le, not_le] at hcon
  obtain ⟨h3, h4⟩ := hcon
  rcases h3 with h3 | h3
  · have : (x - e1) * (x - e2) * (x - e3) < 0 := by
      have : 0 < (x - e1) * (x - e2) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
      exact mul_neg_of_pos_of_neg this (by linarith)
    linarith
  · by_cases h5 : e1 ≤ x
    · rcases eq_or_lt_of_le h5 with h6 | h6
      · linarith
      · have : (x - e1) * (x - e2) * (x - e3) < 0 := by
          have : 0 < (x - e1) * (x - e2) := mul_pos (by linarith) (by linarith)
          exact mul_neg_of_pos_of_neg this (by linarith)
        linarith
    · have : (x - e1) * (x - e2) * (x - e3) < 0 := by
        have : 0 < (x - e1) * (x - e2) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
        exact mul_neg_of_pos_of_neg this (by linarith)
      linarith

lemma line_id {x1 y1 x2 y2 : ℝ} (h1 : W.Equation x1 y1) (h2 : W.Equation x2 y2)
    (hxy : ¬(x1 = x2 ∧ y1 = W.negY x2 y2)) (t : ℝ) :
    (2 * (W.slope x1 x2 y1 y2 * (t - x1) + y1) + W.a₁ * t + W.a₃) ^ 2
      - ((W.a₁ * t + W.a₃) ^ 2 + 4 * (t ^ 3 + W.a₂ * t ^ 2 + W.a₄ * t + W.a₆)) =
      -4 * ((t - x1) * (t - x2) * (t - W.addX x1 x2 (W.slope x1 x2 y1 y2))) := by
  have := congrArg (Polynomial.eval t) (addPolynomial_slope h1 h2 hxy)
  rw [addPolynomial_eq] at this
  simp only [Cubic.toPoly, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub] at this
  linear_combination 4 * this

/-- oval + branch stays on the oval -/
lemma addX_oval_branch (hR : Roots W e1 e2 e3) {x1 y1 x2 y2 : ℝ} (h1 : W.Equation x1 y1)
    (h2 : W.Equation x2 y2) (hx1 : x1 ≤ e2) (hx2 : e3 ≤ x2) :
    W.addX x1 x2 (W.slope x1 x2 y1 y2) ≤ e2 := by
  have h12 := hR.h12
  have h23 := hR.h23
  have hne : x1 ≠ x2 := by intro h; linarith
  have hxy : ¬(x1 = x2 ∧ y1 = W.negY x2 y2) := fun h => hne h.1
  have hid := line_id h1 h2 hxy ((e2 + e3) / 2)
  rw [hR.cubic] at hid
  set x3 := W.addX x1 x2 (W.slope x1 x2 y1 y2) with hx3
  have heq3 : W.Equation x3 (W.addY x1 x2 y1 (W.slope x1 x2 y1 y2)) := equation_add h1 h2 hxy
  have hlt : x3 < (e2 + e3) / 2 := by
    by_contra hcon
    rw [not_lt] at hcon
    have hA : 0 < ((e2 + e3) / 2 - x1) := by linarith
    have hB : ((e2 + e3) / 2 - x2) < 0 := by linarith
    have hC : ((e2 + e3) / 2 - x3) ≤ 0 := by linarith
    have hD : 0 ≤ ((e2 + e3) / 2 - x1) * ((e2 + e3) / 2 - x2) * ((e2 + e3) / 2 - x3) :=
      mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hA.le hB.le) hC
    have hE : ((e2 + e3) / 2 - e1) * ((e2 + e3) / 2 - e2) * ((e2 + e3) / 2 - e3) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)
    nlinarith [sq_nonneg (2 * (W.slope x1 x2 y1 y2 * ((e2 + e3) / 2 - x1) + y1) +
      W.a₁ * ((e2 + e3) / 2) + W.a₃)]
  rcases oval_or_branch hR heq3 with h | h
  · exact h.2
  · linarith

/-- oval + oval lands on the unbounded branch -/
lemma addX_oval_oval (hR : Roots W e1 e2 e3) {x1 y1 x2 y2 : ℝ} (h1 : W.Equation x1 y1)
    (h2 : W.Equation x2 y2) (hx1 : x1 ≤ e2) (hx2 : x2 ≤ e2)
    (hxy : ¬(x1 = x2 ∧ y1 = W.negY x2 y2)) :
    e3 ≤ W.addX x1 x2 (W.slope x1 x2 y1 y2) := by
  have h12 := hR.h12
  have h23 := hR.h23
  have hid := line_id h1 h2 hxy ((e2 + e3) / 2)
  rw [hR.cubic] at hid
  set x3 := W.addX x1 x2 (W.slope x1 x2 y1 y2) with hx3
  have heq3 : W.Equation x3 (W.addY x1 x2 y1 (W.slope x1 x2 y1 y2)) := equation_add h1 h2 hxy
  have hlt : (e2 + e3) / 2 < x3 := by
    by_contra hcon
    rw [not_lt] at hcon
    have hA : 0 < ((e2 + e3) / 2 - x1) := by linarith
    have hB : 0 < ((e2 + e3) / 2 - x2) := by linarith
    have hC : 0 ≤ ((e2 + e3) / 2 - x3) := by linarith
    have hD : 0 ≤ ((e2 + e3) / 2 - x1) * ((e2 + e3) / 2 - x2) * ((e2 + e3) / 2 - x3) :=
      mul_nonneg (mul_pos hA hB).le hC
    have hE : ((e2 + e3) / 2 - e1) * ((e2 + e3) / 2 - e2) * ((e2 + e3) / 2 - e3) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)
    nlinarith [sq_nonneg (2 * (W.slope x1 x2 y1 y2 * ((e2 + e3) / 2 - x1) + y1) +
      W.a₁ * ((e2 + e3) / 2) + W.a₃)]
  rcases oval_or_branch hR heq3 with h | h
  · linarith [h.2]
  · exact h

/-- the oval as a set of pairs -/
def Oval (W : WeierstrassCurve.Affine ℝ) (e2 : ℝ) : Set (ℝ × ℝ) :=
  {p | W.Equation p.1 p.2 ∧ p.1 ≤ e2}

/-- the point of the curve given by a point of the oval -/
def toPt (hR : Roots W e1 e2 e3) (p : Oval W e2) : W.Point :=
  .some p.1.1 p.1.2 (nonsing hR p.2.1)

lemma toPt_inj (hR : Roots W e1 e2 e3) : Function.Injective (toPt hR) := by
  intro p q h
  simp only [toPt, Point.some.injEq] at h
  exact Subtype.ext (Prod.ext h.1 h.2)

/-- chord addition of the point `(xD, yD)` in coordinates -/
noncomputable def trFun (W : WeierstrassCurve.Affine ℝ) (xD yD : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (W.addX p.1 xD ((p.2 - yD) / (p.1 - xD)), W.addY p.1 xD p.2 ((p.2 - yD) / (p.1 - xD)))

lemma trFun_mem (hR : Roots W e1 e2 e3) {xD yD : ℝ} (hD : W.Equation xD yD) (hxD : e3 ≤ xD)
    (p : Oval W e2) : trFun W xD yD p.1 ∈ Oval W e2 := by
  have hne : p.1.1 ≠ xD := by
    intro h
    have := p.2.2
    have := hR.h23
    linarith
  have hs : W.slope p.1.1 xD p.1.2 yD = (p.1.2 - yD) / (p.1.1 - xD) := slope_of_X_ne hne
  constructor
  · have := equation_add p.2.1 hD (fun h => hne h.1)
    rwa [hs] at this
  · have := addX_oval_branch hR p.2.1 hD p.2.2 hxD
    rwa [hs] at this

/-- translation of the oval by a point of the unbounded branch -/
noncomputable def tr (hR : Roots W e1 e2 e3) {xD yD : ℝ} (hD : W.Equation xD yD) (hxD : e3 ≤ xD)
    (p : Oval W e2) : Oval W e2 :=
  ⟨trFun W xD yD p.1, trFun_mem hR hD hxD p⟩

lemma toPt_tr (hR : Roots W e1 e2 e3) {xD yD : ℝ} (hD : W.Equation xD yD) (hxD : e3 ≤ xD)
    (p : Oval W e2) :
    toPt hR (tr hR hD hxD p) = toPt hR p + Point.some xD yD (nonsing hR hD) := by
  have hne : p.1.1 ≠ xD := by
    intro h
    have := p.2.2
    have := hR.h23
    linarith
  rw [toPt, toPt, Point.add_of_X_ne hne]
  simp only [tr, trFun, slope_of_X_ne hne]

lemma continuous_tr (hR : Roots W e1 e2 e3) {xD yD : ℝ} (hD : W.Equation xD yD) (hxD : e3 ≤ xD) :
    Continuous (tr hR hD hxD) := by
  have hne : ∀ p : Oval W e2, p.1.1 - xD ≠ 0 := by
    intro p h
    have := p.2.2
    have := hR.h23
    linarith
  have hl : Continuous fun p : Oval W e2 => (p.1.2 - yD) / (p.1.1 - xD) :=
    Continuous.div (by fun_prop) (by fun_prop) hne
  have hG : Continuous fun q : ℝ × (ℝ × ℝ) => (W.addX q.2.1 xD q.1, W.addY q.2.1 xD q.2.2 q.1) := by
    simp only [addX, addY, negY, negAddY]
    fun_prop
  exact Continuous.subtype_mk (hG.comp (hl.prodMk continuous_subtype_val)) _

/-- translation as a homeomorphism -/
noncomputable def trH (hR : Roots W e1 e2 e3) {xD yD : ℝ} (hD : W.Equation xD yD) (hxD : e3 ≤ xD) :
    Oval W e2 ≃ₜ Oval W e2 where
  toFun := tr hR hD hxD
  invFun := tr hR ((equation_neg xD yD).mpr hD) hxD
  left_inv := by
    intro p
    apply toPt_inj hR
    rw [toPt_tr, toPt_tr, add_assoc]
    have : Point.some xD (W.negY xD yD) (nonsing hR ((equation_neg xD yD).mpr hD)) =
        -Point.some xD yD (nonsing hR hD) := rfl
    rw [this, add_neg_cancel, add_zero]
  right_inv := by
    intro p
    apply toPt_inj hR
    rw [toPt_tr, toPt_tr, add_assoc]
    have : Point.some xD (W.negY xD yD) (nonsing hR ((equation_neg xD yD).mpr hD)) =
        -Point.some xD yD (nonsing hR hD) := rfl
    rw [this, neg_add_cancel, add_zero]
  continuous_toFun := continuous_tr hR hD hxD
  continuous_invFun := continuous_tr hR _ hxD

lemma toPt_trH (hR : Roots W e1 e2 e3) {xD yD : ℝ} (hD : W.Equation xD yD) (hxD : e3 ≤ xD)
    (p : Oval W e2) :
    toPt hR (trH hR hD hxD p) = toPt hR p + Point.some xD yD (nonsing hR hD) :=
  toPt_tr hR hD hxD p

lemma toPt_zpow (hR : Roots W e1 e2 e3) {xD yD : ℝ} (hD : W.Equation xD yD) (hxD : e3 ≤ xD)
    (k : ℤ) (p : Oval W e2) :
    toPt hR ((trH hR hD hxD ^ k) p) = toPt hR p + k • Point.some xD yD (nonsing hR hD) := by
  induction k using Int.induction_on generalizing p with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Homeomorph.mul_apply, ih, toPt_trH, add_zsmul, one_zsmul]
    abel
  | pred i ih =>
    rw [zpow_sub_one, Homeomorph.mul_apply, ih, sub_zsmul, one_zsmul]
    have h1 := toPt_trH hR hD hxD ((trH hR hD hxD)⁻¹ p)
    rw [Homeomorph.inv_apply, Homeomorph.apply_symm_apply] at h1
    rw [Homeomorph.inv_apply]
    rw [h1]
    abel

/-- angular parametrisation of the oval, in coordinates -/
noncomputable def parFun (W : WeierstrassCurve.Affine ℝ) (e1 e2 e3 : ℝ) (θ : ℝ) : ℝ × ℝ :=
  ((e1 + e2) / 2 - (e2 - e1) / 2 * Real.cos θ,
    ((e2 - e1) * Real.sin θ * Real.sqrt (e3 - ((e1 + e2) / 2 - (e2 - e1) / 2 * Real.cos θ))
      - W.a₁ * ((e1 + e2) / 2 - (e2 - e1) / 2 * Real.cos θ) - W.a₃) / 2)

lemma parFun_mem (hR : Roots W e1 e2 e3) (θ : ℝ) : parFun W e1 e2 e3 θ ∈ Oval W e2 := by
  have h12 := hR.h12
  have h23 := hR.h23
  have hc1 := Real.neg_one_le_cos θ
  have hc2 := Real.cos_le_one θ
  set x := (e1 + e2) / 2 - (e2 - e1) / 2 * Real.cos θ with hx
  have hxle : x ≤ e2 := by rw [hx]; nlinarith
  have hpos : 0 ≤ e3 - x := by linarith
  have hr : Real.sqrt (e3 - x) ^ 2 = e3 - x := Real.sq_sqrt hpos
  have hs : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  refine ⟨?_, hxle⟩
  show W.Equation x (((e2 - e1) * Real.sin θ * Real.sqrt (e3 - x) - W.a₁ * x - W.a₃) / 2)
  rw [equation_iff]
  have hc := hR.cubic x
  have hψ : ((e2 - e1) * Real.sin θ * Real.sqrt (e3 - x)) ^ 2 =
      4 * ((x - e1) * (x - e2) * (x - e3)) := by
    rw [hx] at hr ⊢
    linear_combination (e2 - e1) ^ 2 * Real.sin θ ^ 2 * hr +
      (e2 - e1) ^ 2 * (e3 - ((e1 + e2) / 2 - (e2 - e1) / 2 * Real.cos θ)) * hs
  linear_combination (1 / 4 : ℝ) * hψ - (1 / 4 : ℝ) * hc

/-- angular parametrisation of the oval -/
noncomputable def par (hR : Roots W e1 e2 e3) (θ : ℝ) : Oval W e2 :=
  ⟨parFun W e1 e2 e3 θ, parFun_mem hR θ⟩

lemma continuous_par (hR : Roots W e1 e2 e3) : Continuous (par hR) := by
  apply Continuous.subtype_mk
  unfold parFun
  fun_prop

lemma par_periodic (hR : Roots W e1 e2 e3) : Function.Periodic (par hR) (2 * Real.pi) := by
  intro θ
  apply Subtype.ext
  simp [par, parFun]

lemma par_inj (hR : Roots W e1 e2 e3) (θ θ' : ℝ) (h : par hR θ = par hR θ') :
    ∃ m : ℤ, θ' = θ + m * (2 * Real.pi) := by
  have h12 := hR.h12
  have h23 := hR.h23
  have h1 : parFun W e1 e2 e3 θ = parFun W e1 e2 e3 θ' := congrArg Subtype.val h
  simp only [parFun, Prod.mk.injEq] at h1
  obtain ⟨hx, hy⟩ := h1
  have hcos : Real.cos θ = Real.cos θ' := by
    have : (e2 - e1) / 2 * Real.cos θ = (e2 - e1) / 2 * Real.cos θ' := by linarith
    exact mul_left_cancel₀ (by linarith : (e2 - e1) / 2 ≠ 0) this
  rw [hcos] at hy
  have hc1 := Real.neg_one_le_cos θ'
  have hpos : 0 < e3 - ((e1 + e2) / 2 - (e2 - e1) / 2 * Real.cos θ') := by nlinarith
  have hsq : 0 < Real.sqrt (e3 - ((e1 + e2) / 2 - (e2 - e1) / 2 * Real.cos θ')) :=
    Real.sqrt_pos.mpr hpos
  have hsin : Real.sin θ = Real.sin θ' := by
    have h2 : (e2 - e1) * Real.sin θ * Real.sqrt (e3 - ((e1 + e2) / 2 - (e2 - e1) / 2 * Real.cos θ'))
        = (e2 - e1) * Real.sin θ' *
          Real.sqrt (e3 - ((e1 + e2) / 2 - (e2 - e1) / 2 * Real.cos θ')) := by linarith
    have h3 := mul_right_cancel₀ hsq.ne' h2
    exact mul_left_cancel₀ (by linarith : (e2 - e1) ≠ 0) h3
  have hang := Real.Angle.cos_sin_inj hcos hsin
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hang
  refine ⟨-k, ?_⟩
  push_cast
  linarith

lemma par_surj (hR : Roots W e1 e2 e3) (p : Oval W e2) :
    ∃ θ ∈ Icc (-Real.pi) Real.pi, par hR θ = p := by
  have h12 := hR.h12
  have h23 := hR.h23
  obtain ⟨⟨x, y⟩, heq, hle⟩ := p
  simp only at heq hle
  have hx1 : e1 ≤ x := by
    rcases oval_or_branch hR heq with h | h
    · exact h.1
    · linarith
  set c := ((e1 + e2) / 2 - x) / ((e2 - e1) / 2) with hc
  have hρ : (0 : ℝ) < (e2 - e1) / 2 := by linarith
  have hc1 : -1 ≤ c := by rw [hc, le_div_iff₀ hρ]; linarith
  have hc2 : c ≤ 1 := by rw [hc, div_le_iff₀ hρ]; linarith
  have hxc : (e1 + e2) / 2 - (e2 - e1) / 2 * c = x := by
    have hne : e2 - e1 ≠ 0 := by linarith
    rw [hc]; field_simp; ring
  have hψ := psi_sq hR heq
  have hpos : 0 ≤ e3 - x := by linarith
  have hr : Real.sqrt (e3 - x) ^ 2 = e3 - x := Real.sq_sqrt hpos
  have hcos : Real.cos (Real.arccos c) = c := Real.cos_arccos hc1 hc2
  have hsin0 : 0 ≤ Real.sin (Real.arccos c) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg c) (Real.arccos_le_pi c)
  have hs := Real.sin_sq_add_cos_sq (Real.arccos c)
  rw [hcos] at hs
  have hsq : ((e2 - e1) * Real.sin (Real.arccos c) * Real.sqrt (e3 - x)) ^ 2 =
      (2 * y + W.a₁ * x + W.a₃) ^ 2 := by
    rw [hψ]
    have hxc' : x = (e1 + e2) / 2 - (e2 - e1) / 2 * c := hxc.symm
    have e : 4 * ((x - e1) * (x - e2) * (x - e3)) = (e2 - e1) ^ 2 * (1 - c ^ 2) * (e3 - x) := by
      rw [hxc']; ring
    rw [e]
    linear_combination (e2 - e1) ^ 2 * Real.sin (Real.arccos c) ^ 2 * hr +
      (e2 - e1) ^ 2 * (e3 - x) * hs
  have hnn : 0 ≤ (e2 - e1) * Real.sin (Real.arccos c) * Real.sqrt (e3 - x) :=
    mul_nonneg (mul_nonneg (by linarith) hsin0) (Real.sqrt_nonneg _)
  rcases le_or_gt 0 (2 * y + W.a₁ * x + W.a₃) with hsign | hsign
  · refine ⟨Real.arccos c, ⟨by linarith [Real.arccos_nonneg c, Real.pi_pos], Real.arccos_le_pi c⟩, ?_⟩
    apply Subtype.ext
    have hval : (e2 - e1) * Real.sin (Real.arccos c) * Real.sqrt (e3 - x) =
        2 * y + W.a₁ * x + W.a₃ := by
      nlinarith
    simp only [par, parFun, hcos, hxc]
    refine Prod.ext rfl ?_
    simp only
    linarith
  · refine ⟨-Real.arccos c, ⟨by linarith [Real.arccos_le_pi c],
      by linarith [Real.arccos_nonneg c, Real.pi_pos]⟩, ?_⟩
    apply Subtype.ext
    have hval : (e2 - e1) * Real.sin (Real.arccos c) * Real.sqrt (e3 - x) =
        -(2 * y + W.a₁ * x + W.a₃) := by
      nlinarith
    simp only [par, parFun, Real.cos_neg, Real.sin_neg, hcos, hxc]
    refine Prod.ext rfl ?_
    simp only
    linarith

lemma ovalCompact (hR : Roots W e1 e2 e3) : CompactSpace (Oval W e2) := by
  rw [← isCompact_univ_iff]
  have : (univ : Set (Oval W e2)) = par hR '' Icc (-Real.pi) Real.pi := by
    ext p
    simp only [mem_univ, mem_image, true_iff]
    exact par_surj hR p
  rw [this]
  exact isCompact_Icc.image (continuous_par hR)

/-- coordinates of `(j + a) - b` for oval points `j`, `a`, `b` -/
noncomputable def Ffun (W : WeierstrassCurve.Affine ℝ) (xj yj : ℝ) (ab : (ℝ × ℝ) × (ℝ × ℝ)) :
    ℝ × ℝ :=
  trFun W (W.addX xj ab.1.1 ((yj - ab.1.2) / (xj - ab.1.1)))
    (W.addY xj ab.1.1 yj ((yj - ab.1.2) / (xj - ab.1.1))) (ab.2.1, W.negY ab.2.1 ab.2.2)

lemma Ffun_spec (hR : Roots W e1 e2 e3) (j a b g : Oval W e2) (ha : j.1.1 ≠ a.1.1)
    (hg : toPt hR g = toPt hR j + toPt hR a - toPt hR b) :
    g.1 = Ffun W j.1.1 j.1.2 (a.1, b.1) := by
  have hxy : ¬(j.1.1 = a.1.1 ∧ j.1.2 = W.negY a.1.1 a.1.2) := fun h => ha h.1
  have hs : W.slope j.1.1 a.1.1 j.1.2 a.1.2 = (j.1.2 - a.1.2) / (j.1.1 - a.1.1) :=
    slope_of_X_ne ha
  have hE : W.Equation (W.addX j.1.1 a.1.1 ((j.1.2 - a.1.2) / (j.1.1 - a.1.1)))
      (W.addY j.1.1 a.1.1 j.1.2 ((j.1.2 - a.1.2) / (j.1.1 - a.1.1))) := by
    have := equation_add j.2.1 a.2.1 hxy
    rwa [hs] at this
  have hxE : e3 ≤ W.addX j.1.1 a.1.1 ((j.1.2 - a.1.2) / (j.1.1 - a.1.1)) := by
    have := addX_oval_oval hR j.2.1 a.2.1 j.2.2 a.2.2 hxy
    rwa [hs] at this
  have hsum : toPt hR j + toPt hR a = Point.some _ _ (nonsing hR hE) := by
    rw [toPt, toPt, Point.add_of_X_ne ha]
    simp only [hs]
  let negb : Oval W e2 := ⟨(b.1.1, W.negY b.1.1 b.1.2), (equation_neg _ _).mpr b.2.1, b.2.2⟩
  have hnegb : toPt hR negb = -toPt hR b := rfl
  have hg2 : toPt hR g = toPt hR (tr hR hE hxE negb) := by
    rw [toPt_tr, hnegb, hg, hsum]
    abel
  have := toPt_inj hR hg2
  rw [this]
  rfl

lemma Ffun_continuousAt (hR : Roots W e1 e2 e3) (j q : Oval W e2) (hq : j.1.1 ≠ q.1.1) :
    ContinuousAt (Ffun W j.1.1 j.1.2) (q.1, q.1) := by
  have hxy : ¬(j.1.1 = q.1.1 ∧ j.1.2 = W.negY q.1.1 q.1.2) := fun h => hq h.1
  have hs : W.slope j.1.1 q.1.1 j.1.2 q.1.2 = (j.1.2 - q.1.2) / (j.1.1 - q.1.1) :=
    slope_of_X_ne hq
  have hxE : e3 ≤ W.addX j.1.1 q.1.1 ((j.1.2 - q.1.2) / (j.1.1 - q.1.1)) := by
    have := addX_oval_oval hR j.2.1 q.2.1 j.2.2 q.2.2 hxy
    rwa [hs] at this
  have hG : Continuous fun t : ℝ × ℝ × ℝ × ℝ =>
      (W.addX t.1 t.2.1 t.2.2.2, W.addY t.1 t.2.1 t.2.2.1 t.2.2.2) := by
    simp only [addX, addY, negY, negAddY]
    fun_prop
  have hl1 : ContinuousAt (fun ab : (ℝ × ℝ) × (ℝ × ℝ) => (j.1.2 - ab.1.2) / (j.1.1 - ab.1.1))
      (q.1, q.1) :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (sub_ne_zero.mpr hq)
  have hE : ContinuousAt (fun ab : (ℝ × ℝ) × (ℝ × ℝ) =>
      (W.addX j.1.1 ab.1.1 ((j.1.2 - ab.1.2) / (j.1.1 - ab.1.1)),
        W.addY j.1.1 ab.1.1 j.1.2 ((j.1.2 - ab.1.2) / (j.1.1 - ab.1.1)))) (q.1, q.1) :=
    hG.continuousAt.comp (f := fun ab : (ℝ × ℝ) × (ℝ × ℝ) =>
      (j.1.1, ab.1.1, j.1.2, (j.1.2 - ab.1.2) / (j.1.1 - ab.1.1)))
      (continuousAt_const.prodMk ((by fun_prop : ContinuousAt
        (fun ab : (ℝ × ℝ) × (ℝ × ℝ) => ab.1.1) (q.1, q.1)).prodMk (continuousAt_const.prodMk hl1)))
  have hEx : ContinuousAt (fun ab : (ℝ × ℝ) × (ℝ × ℝ) =>
      W.addX j.1.1 ab.1.1 ((j.1.2 - ab.1.2) / (j.1.1 - ab.1.1))) (q.1, q.1) :=
    continuousAt_fst.comp hE
  have hEy : ContinuousAt (fun ab : (ℝ × ℝ) × (ℝ × ℝ) =>
      W.addY j.1.1 ab.1.1 j.1.2 ((j.1.2 - ab.1.2) / (j.1.1 - ab.1.1))) (q.1, q.1) :=
    continuousAt_snd.comp hE
  have hnegY : ContinuousAt (fun ab : (ℝ × ℝ) × (ℝ × ℝ) => W.negY ab.2.1 ab.2.2) (q.1, q.1) := by
    simp only [negY]
    fun_prop
  have hb1 : ContinuousAt (fun ab : (ℝ × ℝ) × (ℝ × ℝ) => ab.2.1) (q.1, q.1) := by fun_prop
  have hden : q.1.1 - W.addX j.1.1 q.1.1 ((j.1.2 - q.1.2) / (j.1.1 - q.1.1)) ≠ 0 := by
    have := q.2.2
    have := hR.h23
    intro h
    linarith
  have hl2 : ContinuousAt (fun ab : (ℝ × ℝ) × (ℝ × ℝ) =>
      (W.negY ab.2.1 ab.2.2 - W.addY j.1.1 ab.1.1 j.1.2 ((j.1.2 - ab.1.2) / (j.1.1 - ab.1.1))) /
        (ab.2.1 - W.addX j.1.1 ab.1.1 ((j.1.2 - ab.1.2) / (j.1.1 - ab.1.1)))) (q.1, q.1) :=
    ContinuousAt.div (hnegY.sub hEy) (hb1.sub hEx) hden
  exact hG.continuousAt.comp (f := fun ab : (ℝ × ℝ) × (ℝ × ℝ) =>
      (ab.2.1, W.addX j.1.1 ab.1.1 ((j.1.2 - ab.1.2) / (j.1.1 - ab.1.1)), W.negY ab.2.1 ab.2.2,
        (W.negY ab.2.1 ab.2.2 - W.addY j.1.1 ab.1.1 j.1.2 ((j.1.2 - ab.1.2) / (j.1.1 - ab.1.1))) /
        (ab.2.1 - W.addX j.1.1 ab.1.1 ((j.1.2 - ab.1.2) / (j.1.1 - ab.1.1)))))
      (hb1.prodMk (hEx.prodMk (hnegY.prodMk hl2)))

lemma three_pm {G : Type*} [AddGroup G] (a b c Q : G) (ha : a = Q ∨ a = -Q) (hb : b = Q ∨ b = -Q)
    (hc : c = Q ∨ c = -Q) : a = b ∨ a = c ∨ b = c := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp

/-- odd multiples of an oval point of infinite order are dense in the oval -/
theorem density (hR : Roots W e1 e2 e3) (P0 : Oval W e2)
    (hinf : ∀ m : ℤ, m ≠ 0 → m • toPt hR P0 ≠ 0)
    (U : Set (Oval W e2)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ k : ℤ, ∃ u ∈ U, toPt hR u = (2 * k + 1) • toPt hR P0 := by
  classical
  by_contra hcon
  have hcon' : ∀ k : ℤ, ∀ u ∈ U, toPt hR u ≠ (2 * k + 1) • toPt hR P0 := by
    intro k u hu h
    exact hcon ⟨k, u, hu, h⟩
  have h0 : W.Equation P0.1.1 P0.1.2 := P0.2.1
  have hy : P0.1.2 ≠ W.negY P0.1.1 P0.1.2 := by
    intro h
    have h2 : toPt hR P0 + toPt hR P0 = 0 := by
      rw [toPt]
      exact Point.add_self_of_Y_eq h
    apply hinf 2 (by norm_num)
    rw [two_zsmul]
    exact h2
  have hxy : ¬(P0.1.1 = P0.1.1 ∧ P0.1.2 = W.negY P0.1.1 P0.1.2) := fun h => hy h.2
  have hD : W.Equation (W.addX P0.1.1 P0.1.1 (W.slope P0.1.1 P0.1.1 P0.1.2 P0.1.2))
      (W.addY P0.1.1 P0.1.1 P0.1.2 (W.slope P0.1.1 P0.1.1 P0.1.2 P0.1.2)) :=
    equation_add h0 h0 hxy
  have hxD : e3 ≤ W.addX P0.1.1 P0.1.1 (W.slope P0.1.1 P0.1.1 P0.1.2 P0.1.2) :=
    addX_oval_oval hR h0 h0 P0.2.2 P0.2.2 hxy
  have hDeq : Point.some _ _ (nonsing hR hD) = (2 : ℤ) • toPt hR P0 := by
    rw [two_zsmul, toPt, Point.add_self_of_Y_ne hy]
  set τ := trH hR hD hxD with hτ
  have hτk : ∀ (k : ℤ) (p : Oval W e2), toPt hR ((τ ^ k) p) = toPt hR p + (2 * k) • toPt hR P0 := by
    intro k p
    rw [hτ, toPt_zpow, hDeq, ← mul_zsmul, mul_comm]
  have hfree : ∀ (k : ℤ) (p : Oval W e2), k ≠ 0 → (τ ^ k) p ≠ p := by
    intro k p hk h
    have h1 := hτk k p
    rw [h] at h1
    have h2 : (2 * k) • toPt hR P0 = 0 := by
      have := h1.symm
      rwa [add_eq_left] at this
    exact hinf (2 * k) (by omega) h2
  -- the invariant open set
  set V : Set (Oval W e2) := ⋃ k : ℤ, (τ ^ k) '' U with hVdef
  have hVopen : IsOpen V := isOpen_iUnion fun k => (τ ^ k).isOpen_image.mpr hU
  have hV1 : ∀ (m : ℤ) (x : Oval W e2), x ∈ V → (τ ^ m) x ∈ V := by
    intro m x hx
    rw [hVdef, mem_iUnion] at hx ⊢
    obtain ⟨k, u, hu, rfl⟩ := hx
    refine ⟨m + k, u, hu, ?_⟩
    rw [zpow_add, Homeomorph.mul_apply]
  have hσV : ∀ (m : ℤ) (x : Oval W e2), (τ ^ m) x ∈ V ↔ x ∈ V := by
    intro m x
    refine ⟨fun h => ?_, hV1 m x⟩
    have := hV1 (-m) _ h
    rwa [← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Homeomorph.one_apply] at this
  have hP0V : P0 ∉ V := by
    intro h
    rw [hVdef, mem_iUnion] at h
    obtain ⟨k, u, hu, hk⟩ := h
    have h1 := hτk k u
    rw [hk] at h1
    apply hcon' (-k) u hu
    have : toPt hR u = toPt hR P0 - (2 * k) • toPt hR P0 := eq_sub_of_add_eq h1.symm
    rw [this, add_zsmul, one_zsmul]
    have : (2 * -k) • toPt hR P0 = -((2 * k) • toPt hR P0) := by
      rw [← neg_zsmul]; congr 1; ring
    rw [this]; abel
  obtain ⟨v, hv⟩ := hne
  have hvV : v ∈ V := by
    rw [hVdef, mem_iUnion]
    exact ⟨0, v, hv, by simp⟩
  -- compactness
  have hcompact := ovalCompact hR
  obtain ⟨q, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq (fun i : ℕ => (τ ^ (i : ℤ)) P0)
  -- a point j of V with x-coordinate different from that of q
  have hj : ∃ j : Oval W e2, j ∈ V ∧ j.1.1 ≠ q.1.1 := by
    by_contra hno
    have hall : ∀ r : ℤ, toPt hR ((τ ^ r) v) = toPt hR q ∨ toPt hR ((τ ^ r) v) = -toPt hR q := by
      intro r
      have hx : ((τ ^ r) v).1.1 = q.1.1 := by
        by_contra hx
        exact hno ⟨_, hV1 r v hvV, hx⟩
      exact Point.X_eq_iff.mp hx
    have key := three_pm _ _ _ _ (hall 0) (hall 1) (hall 2)
    rcases key with h | h | h
    · have := toPt_inj hR h
      rw [zpow_zero, Homeomorph.one_apply] at this
      exact hfree 1 v (by norm_num) this.symm
    · have := toPt_inj hR h
      rw [zpow_zero, Homeomorph.one_apply] at this
      exact hfree 2 v (by norm_num) this.symm
    · have := toPt_inj hR h
      have h2 : (τ ^ (2 : ℤ)) v = (τ ^ (1 : ℤ)) ((τ ^ (1 : ℤ)) v) := by
        rw [← Homeomorph.mul_apply, ← zpow_add]; norm_num
      rw [h2] at this
      exact hfree 1 _ (by norm_num) this.symm
  obtain ⟨j, hjV, hjq⟩ := hj
  obtain ⟨J, a, b, hJo, hJc, hjJ, hJV, haV, hbV, hac, hbc, hcl⟩ :=
    exists_arc (par hR) (2 * Real.pi) (by positivity) (continuous_par hR)
      (fun p => by obtain ⟨θ, -, h⟩ := par_surj hR p; exact ⟨θ, h⟩) (par_periodic hR)
      (par_inj hR) V hVopen j hjV P0 hP0V
  -- small translations
  have hsmall : ∃ m : ℤ, m ≠ 0 ∧ (τ ^ m) j ∈ J := by
    have hlimv : Filter.Tendsto (fun i : ℕ => ((τ ^ ((φ i : ℕ) : ℤ)) P0).1) Filter.atTop (𝓝 q.1) :=
      (continuous_subtype_val.tendsto q).comp hlim
    have hlimv1 : Filter.Tendsto (fun i : ℕ => ((τ ^ ((φ (i + 1) : ℕ) : ℤ)) P0).1) Filter.atTop
        (𝓝 q.1) := hlimv.comp (Filter.tendsto_add_atTop_nat 1)
    have hpair := hlimv.prodMk_nhds hlimv1
    have hF := (Ffun_continuousAt hR j q hjq).tendsto.comp hpair
    have hFq : Ffun W j.1.1 j.1.2 (q.1, q.1) = j.1 := by
      refine (Ffun_spec hR j q q j hjq ?_).symm
      abel
    rw [hFq] at hF
    have hne : ∀ᶠ i : ℕ in Filter.atTop, ((τ ^ ((φ i : ℕ) : ℤ)) P0).1.1 ≠ j.1.1 :=
      ((continuous_fst.tendsto q.1).comp hlimv).eventually_ne (Ne.symm hjq)
    have hg : ∀ᶠ i : ℕ in Filter.atTop,
        ((τ ^ (((φ i : ℕ) : ℤ) - ((φ (i + 1) : ℕ) : ℤ))) j).1 =
          Ffun W j.1.1 j.1.2 (((τ ^ ((φ i : ℕ) : ℤ)) P0).1, ((τ ^ ((φ (i + 1) : ℕ) : ℤ)) P0).1) := by
      filter_upwards [hne] with i hi
      apply Ffun_spec hR j _ _ _ (Ne.symm hi)
      rw [hτk, hτk, hτk]
      rw [show (2 * (((φ i : ℕ) : ℤ) - ((φ (i + 1) : ℕ) : ℤ))) =
        2 * ((φ i : ℕ) : ℤ) - 2 * ((φ (i + 1) : ℕ) : ℤ) by ring, sub_zsmul]
      abel
    have hlimg : Filter.Tendsto (fun i : ℕ => (τ ^ (((φ i : ℕ) : ℤ) - ((φ (i + 1) : ℕ) : ℤ))) j)
        Filter.atTop (𝓝 j) := by
      rw [tendsto_subtype_rng]
      refine Filter.Tendsto.congr' ?_ hF
      filter_upwards [hg] with i hi
      exact hi.symm
    have hev := hlimg.eventually (hJo.mem_nhds hjJ)
    obtain ⟨i, hi⟩ := hev.exists
    refine ⟨((φ i : ℕ) : ℤ) - ((φ (i + 1) : ℕ) : ℤ), ?_, hi⟩
    have := hφ (Nat.lt_add_one i)
    omega
  obtain ⟨m, hm, hmJ⟩ := hsmall
  have hfix := arc_fixed (τ ^ m) V J a b (hσV m) hJo hJc hJV haV hbV hac hbc hcl j hjJ hmJ
  rcases hfix with h | h | h
  · exact hfree m a hm h
  · exact hfree m b hm h
  · have h2 : (τ ^ m) ((τ ^ m) a) = (τ ^ (m + m)) a := by
      rw [zpow_add, Homeomorph.mul_apply]
    rw [h2] at h
    exact hfree (m + m) a (by omega) h





/-- the cleared-denominator form of the equation -/
def Phi {K : Type*} [Field K] (n a b c : K) : K :=
  a * (2 * c + 3 * a) * (2 * a + 3 * b) + b * (2 * b + 3 * c) * (2 * a + 3 * b)
    + c * (2 * b + 3 * c) * (2 * c + 3 * a) - n * (2 * b + 3 * c) * (2 * c + 3 * a) * (2 * a + 3 * b)

def Nx {K : Type*} [Field K] (n z w : K) : K :=
  105 * z ^ 3 - 24 * w ^ 2 - (840 * n + 918) * w * z - (5040 * n + 5764) * z ^ 2

def Nb {K : Type*} [Field K] (n z w : K) : K :=
  -(70 * z ^ 3 - 16 * w ^ 2 - (560 * n + 192) * w * z + (11340 * n + 12969) * z ^ 2)

def Nc {K : Type*} [Field K] (n z w : K) : K :=
  (w + 6 * z) * ((1260 * n + 1441) * z + 36 * w)

def Mf {K : Type*} [Field K] (n x y : K) : K :=
  1260 * n * (2 * x + 3 * y) * x + 840 * n * (2 * x + 3 * y) - 32 * (2 * x + 3 * y) ^ 2
    + 1225 * (2 * x + 3 * y) * x + 630 * (2 * x + 3 * y) - 1260 * x - 840

def zf {K : Type*} [Field K] (n x y : K) : K := -(Mf n x y) / (3 * (2 * x + 3 * y) ^ 2)

def wf {K : Type*} [Field K] (n x y : K) : K :=
  (6 * (2 * x + 3 * y) + 35) * Mf n x y / (3 * (2 * x + 3 * y) ^ 3)

lemma Phi_Ninv {K : Type*} [Field K] (n z w : K) :
    Phi n (Nx n z w) (Nb n z w) (Nc n z w) =
      1225 * z ^ 3 * ((1260 * n + 1441) * z + 36 * w) ^ 2 *
        (w ^ 2 + (35 * n + 18) * z * w + (1260 * n + 1441) * w - z ^ 3) := by
  simp only [Phi, Nx, Nb, Nc]
  ring

lemma wf_eq (n x y : ℝ) (hs : 2 * x + 3 * y ≠ 0) :
    wf n x y = -((6 * (2 * x + 3 * y) + 35) / (2 * x + 3 * y)) * zf n x y := by
  simp only [wf, zf]
  field_simp

lemma quad_id (n x y : ℝ) (hs : 2 * x + 3 * y ≠ 0) :
    (zf n x y) ^ 2 - (((6 * (2 * x + 3 * y) + 35) / (2 * x + 3 * y)) ^ 2
        - (35 * n + 18) * ((6 * (2 * x + 3 * y) + 35) / (2 * x + 3 * y))) * zf n x y
      + (1260 * n + 1441) * ((6 * (2 * x + 3 * y) + 35) / (2 * x + 3 * y)) =
    1225 * (36 * n * (2 * x + 3 * y) + 35 * (2 * x + 3 * y) - 36) * Phi n x y 1
      / (2 * x + 3 * y) ^ 4 := by
  simp only [zf, Mf, Phi]
  field_simp
  ring

lemma Nx_fwd (n x y : ℝ) (hs : 2 * x + 3 * y ≠ 0) :
    Nx n (zf n x y) (wf n x y) = x * Nc n (zf n x y) (wf n x y) := by
  simp only [Nx, Nc, zf, wf, Mf]
  field_simp
  ring

lemma Nb_fwd (n x y : ℝ) (hs : 2 * x + 3 * y ≠ 0) :
    Nb n (zf n x y) (wf n x y) = y * Nc n (zf n x y) (wf n x y) := by
  simp only [Nb, Nc, zf, wf, Mf]
  field_simp
  ring

lemma Nc_fwd (n x y : ℝ) (hs : 2 * x + 3 * y ≠ 0) :
    Nc n (zf n x y) (wf n x y) =
      -1225 * (zf n x y) ^ 2 * (36 * n * (2 * x + 3 * y) + 35 * (2 * x + 3 * y) - 36)
        / (2 * x + 3 * y) ^ 2 := by
  simp only [Nc, zf, wf, Mf]
  field_simp
  ring

/-- forward map: a positive real solution gives a point of the reduced curve -/
lemma fwd (n : ℕ) (hn : 0 < n) (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hΦ : Phi (n : ℝ) x y 1 = 0) :
    (wf (n : ℝ) x y) ^ 2 + (35 * n + 18) * zf (n : ℝ) x y * wf (n : ℝ) x y
        + (1260 * n + 1441) * wf (n : ℝ) x y = (zf (n : ℝ) x y) ^ 3 ∧
      (35 * (n : ℝ) + 18) * zf (n : ℝ) x y + (1260 * n + 1441) < 0 ∧
      Nc (n : ℝ) (zf (n : ℝ) x y) (wf (n : ℝ) x y) < 0 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hspos : 0 < 2 * x + 3 * y := by positivity
  have hsne : 2 * x + 3 * y ≠ 0 := hspos.ne'
  have hns : 1 < n * (2 * x + 3 * y) := by
    by_contra hcon
    rw [not_lt] at hcon
    have h1 : 0 < (2 * x + 3 * y) * (x * (2 + 3 * x) + y * (2 * y + 3)) := by positivity
    have h2 : (2 * y + 3) * (2 + 3 * x) * (n * (2 * x + 3 * y) - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have h3 : (2 * x + 3 * y) * (x * (2 + 3 * x) + y * (2 * y + 3)) =
        (2 * y + 3) * (2 + 3 * x) * (n * (2 * x + 3 * y) - 1) := by
      simp only [Phi] at hΦ
      linear_combination hΦ
    linarith
  have hT : 0 < 36 * n * (2 * x + 3 * y) + 35 * (2 * x + 3 * y) - 36 := by nlinarith
  set u := (6 * (2 * x + 3 * y) + 35) / (2 * x + 3 * y) with hu
  have hu0 : 0 < u := by positivity
  have huA : u < 35 * n + 18 := by
    rw [hu, div_lt_iff₀ hspos]
    nlinarith
  have hq := quad_id n x y hsne
  rw [hΦ, mul_zero, zero_div] at hq
  have hw := wf_eq n x y hsne
  set z := zf (n : ℝ) x y with hz
  rw [hw]
  have hzneg : z < 0 := by
    by_contra hcon
    rw [not_lt] at hcon
    have h1 : 0 < (1260 * (n : ℝ) + 1441) * u := by positivity
    have h2 : 0 ≤ (35 * n + 18 - u) * u * z := mul_nonneg (mul_nonneg (by linarith) hu0.le) hcon
    nlinarith [sq_nonneg z]
  refine ⟨by linear_combination (-z) * hq, ?_, ?_⟩
  · have h1 : ((35 * (n : ℝ) + 18) * z + (1260 * n + 1441)) * u = z * (u ^ 2 - z) := by
      linear_combination hq
    have h2 : z * (u ^ 2 - z) < 0 := mul_neg_of_neg_of_pos hzneg (by nlinarith [sq_nonneg u])
    by_contra hcon
    rw [not_lt] at hcon
    have := mul_nonneg hcon hu0.le
    linarith
  · have := Nc_fwd n x y hsne
    rw [hw] at this
    rw [this]
    apply div_neg_of_neg_of_pos
    · have hz2 : 0 < z ^ 2 := by nlinarith
      nlinarith
    · positivity

lemma no_int_root (A : ℤ) (hA : 53 ≤ A) (m : ℤ) : m ^ 3 + A * m ^ 2 - 4 * (36 * A + 793) ≠ 0 := by
  intro h
  rcases le_or_gt 13 m with h13 | h13
  · have h1 : 0 ≤ (A - 53) * (m ^ 2 - 144) := mul_nonneg (by linarith) (by nlinarith)
    have h3 : 169 ≤ m ^ 2 := by nlinarith
    have h2 : 2197 ≤ m ^ 3 := by nlinarith
    nlinarith
  rcases le_or_gt m (-165) with h165 | h165
  · rcases le_or_gt (m + A) 0 with hmA | hmA
    · have : m ^ 2 * (m + A) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg m) hmA
      nlinarith
    · have h1 : 0 ≤ (m ^ 2 - 144) * (m + A - 1) := mul_nonneg (by nlinarith) (by linarith)
      have h2 : 0 ≤ (m + 165) * (m - 21) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      nlinarith
  · interval_cases m <;> omega

lemma no_rat_root (n : ℕ) (hn : 0 < n) (z : ℚ) :
    4 * z ^ 3 + ((35 * n + 18) * z + (1260 * n + 1441)) ^ 2 ≠ 0 := by
  intro h
  have hz : z ≠ 0 := by
    rintro rfl
    have : (0 : ℚ) < 1260 * n + 1441 := by positivity
    nlinarith
  set r : ℚ := -((35 * n + 18) * z + (1260 * n + 1441)) / z with hr
  have hr3 : r ^ 3 + (35 * n + 18) * r ^ 2 - 4 * (1260 * n + 1441) = 0 := by
    rw [hr]
    field_simp
    linear_combination (-(1260 * (n : ℚ) + 1441)) * h
  let p : Polynomial ℤ := Polynomial.X ^ 3 + Polynomial.C (35 * (n : ℤ) + 18) * Polynomial.X ^ 2
    - Polynomial.C (4 * (1260 * (n : ℤ) + 1441))
  have hp : p.Monic := by
    simp only [p]
    monicity!
  have hpr : Polynomial.aeval r p = 0 := by
    simp only [p, map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    simp only [eq_intCast, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    linear_combination hr3
  obtain ⟨m, hm⟩ := isInteger_of_is_root_of_monic hp hpr
  rw [eq_intCast] at hm
  rw [← hm] at hr3
  have hint : m ^ 3 + (35 * (n : ℤ) + 18) * m ^ 2 - 4 * (36 * (35 * (n : ℤ) + 18) + 793) = 0 := by
    have : ((m ^ 3 + (35 * (n : ℤ) + 18) * m ^ 2 - 4 * (36 * (35 * (n : ℤ) + 18) + 793) : ℤ) : ℚ)
        = 0 := by
      push_cast
      linear_combination hr3
    exact_mod_cast this
  exact no_int_root (35 * n + 18) (by omega) m hint

lemma vieta3 (p q r z1 z2 z3 : ℝ) (h12 : z1 < z2) (h23 : z2 < z3)
    (h1 : 4 * z1 ^ 3 + p * z1 ^ 2 + q * z1 + r = 0)
    (h2 : 4 * z2 ^ 3 + p * z2 ^ 2 + q * z2 + r = 0)
    (h3 : 4 * z3 ^ 3 + p * z3 ^ 2 + q * z3 + r = 0) :
    p = -4 * (z1 + z2 + z3) ∧ q = 4 * (z1 * z2 + z1 * z3 + z2 * z3) ∧ r = -4 * z1 * z2 * z3 := by
  have e12 : 4 * (z1 ^ 2 + z1 * z2 + z2 ^ 2) + p * (z1 + z2) + q = 0 := by
    have : (z1 - z2) * (4 * (z1 ^ 2 + z1 * z2 + z2 ^ 2) + p * (z1 + z2) + q) = 0 := by
      linear_combination h1 - h2
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  have e23 : 4 * (z2 ^ 2 + z2 * z3 + z3 ^ 2) + p * (z2 + z3) + q = 0 := by
    have : (z2 - z3) * (4 * (z2 ^ 2 + z2 * z3 + z3 ^ 2) + p * (z2 + z3) + q) = 0 := by
      linear_combination h2 - h3
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  have ep : p = -4 * (z1 + z2 + z3) := by
    have : (z1 - z3) * (4 * (z1 + z2 + z3) + p) = 0 := by
      linear_combination e12 - e23
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have eq : q = 4 * (z1 * z2 + z1 * z3 + z2 * z3) := by
    linear_combination e12 - (z1 + z2) * ep
  refine ⟨ep, eq, ?_⟩
  linear_combination h1 - z1 ^ 2 * ep - z1 * eq

lemma exists_roots_aux (a : ℝ) (ha : 53 ≤ a) :
    ∃ z1 z2 z3 : ℝ, z1 < z2 ∧ z2 < z3 ∧ 4 * z1 ^ 3 + (a * z1 + (36 * a + 793)) ^ 2 = 0 ∧
      4 * z2 ^ 3 + (a * z2 + (36 * a + 793)) ^ 2 = 0 ∧
      4 * z3 ^ 3 + (a * z3 + (36 * a + 793)) ^ 2 = 0 := by
  have ha0 : 0 < a := by linarith
  have ha2 : 2809 ≤ a ^ 2 := by nlinarith
  have ha3 : 2809 * a ≤ a ^ 3 := by nlinarith
  have hc0 : 0 < 36 * a + 793 := by linarith
  have hc3 : 32 * (36 * a + 793) < a ^ 3 := by nlinarith
  have hG : Continuous fun z : ℝ => 4 * z ^ 3 + (a * z + (36 * a + 793)) ^ 2 := by fun_prop
  have h0 : 4 * (-a ^ 2) ^ 3 + (a * (-a ^ 2) + (36 * a + 793)) ^ 2 < 0 := by
    have e : 4 * (-a ^ 2) ^ 3 + (a * (-a ^ 2) + (36 * a + 793)) ^ 2 =
        -3 * (a ^ 3) ^ 2 - a ^ 3 * (36 * a + 793) - (36 * a + 793) * (a ^ 3 - (36 * a + 793)) := by
      ring
    rw [e]
    have h1 : 0 < a ^ 3 := by positivity
    have h2 : 0 < a ^ 3 * (36 * a + 793) := by positivity
    have h3 : 0 < (36 * a + 793) * (a ^ 3 - (36 * a + 793)) := mul_pos hc0 (by linarith)
    nlinarith [sq_nonneg (a ^ 3)]
  have h1 : 0 < 4 * (-a ^ 2 / 8) ^ 3 + (a * (-a ^ 2 / 8) + (36 * a + 793)) ^ 2 := by
    have e : 4 * (-a ^ 2 / 8) ^ 3 + (a * (-a ^ 2 / 8) + (36 * a + 793)) ^ 2 =
        a ^ 3 * (a ^ 3 - 32 * (36 * a + 793)) / 128 + (36 * a + 793) ^ 2 := by
      ring
    rw [e]
    have h1 : 0 < a ^ 3 * (a ^ 3 - 32 * (36 * a + 793)) := mul_pos (by positivity) (by linarith)
    positivity
  have h2 : 4 * (-(36 * a + 793) / a) ^ 3 + (a * (-(36 * a + 793) / a) + (36 * a + 793)) ^ 2 < 0 := by
    have e : 4 * (-(36 * a + 793) / a) ^ 3 + (a * (-(36 * a + 793) / a) + (36 * a + 793)) ^ 2 =
        -(4 * ((36 * a + 793) / a) ^ 3) := by
      field_simp
      ring
    rw [e]
    have : 0 < ((36 * a + 793) / a) ^ 3 := by positivity
    linarith
  have h3 : 0 < 4 * (0 : ℝ) ^ 3 + (a * 0 + (36 * a + 793)) ^ 2 := by positivity
  have o1 : -a ^ 2 ≤ -a ^ 2 / 8 := by nlinarith
  have o2 : -a ^ 2 / 8 ≤ -(36 * a + 793) / a := by
    rw [le_div_iff₀ ha0]
    nlinarith
  have o3 : -(36 * a + 793) / a ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg <;> linarith
  obtain ⟨z1, hz1, e1⟩ := intermediate_value_Icc o1 hG.continuousOn ⟨h0.le, h1.le⟩
  obtain ⟨z2, hz2, e2⟩ := intermediate_value_Icc' o2 hG.continuousOn ⟨h2.le, h1.le⟩
  obtain ⟨z3, hz3, e3⟩ := intermediate_value_Icc o3 hG.continuousOn ⟨h2.le, h3.le⟩
  simp only at e1 e2 e3
  refine ⟨z1, z2, z3, ?_, ?_, e1, e2, e3⟩
  · have a1 : z1 ≠ -a ^ 2 / 8 := by
      rintro rfl
      linarith
    exact lt_of_lt_of_le (lt_of_le_of_ne hz1.2 a1) hz2.1
  · have a1 : z2 ≠ -(36 * a + 793) / a := by
      rintro rfl
      linarith
    exact lt_of_lt_of_le (lt_of_le_of_ne hz2.2 a1) hz3.1





open OMA.S_mo_485143

/-- the curve over the reals -/
noncomputable abbrev WR (n : ℕ) : WeierstrassCurve.Affine ℝ := (curve n)⁄ℝ

lemma WR_a1 (n : ℕ) : (WR n).a₁ = -70 * (n : ℝ) - 12 := by
  simp [WR, curve, WeierstrassCurve.baseChange]

lemma WR_a2 (n : ℕ) : (WR n).a₂ = -144 - 420 * (n : ℝ) := by
  simp [WR, curve, WeierstrassCurve.baseChange]

lemma WR_a3 (n : ℕ) : (WR n).a₃ = 29400 * (n : ℝ) ^ 2 + 5040 * (n : ℝ) - 9800 := by
  simp [WR, curve, WeierstrassCurve.baseChange]

lemma WR_a4 (n : ℕ) : (WR n).a₄ = 117600 - 176400 * (n : ℝ) ^ 2 := by
  simp [WR, curve, WeierstrassCurve.baseChange]

lemma WR_a6 (n : ℕ) : (WR n).a₆ =
    -16934400 + 25401600 * (n : ℝ) ^ 2 - 49392000 * (n : ℝ) + 74088000 * (n : ℝ) ^ 3 := by
  simp [WR, curve, WeierstrassCurve.baseChange]

lemma WR_cubic (n : ℕ) (z : ℝ) :
    ((WR n).a₁ * (420 * n + 144 + 4 * z) + (WR n).a₃) ^ 2 + 4 * ((420 * n + 144 + 4 * z) ^ 3
      + (WR n).a₂ * (420 * n + 144 + 4 * z) ^ 2 + (WR n).a₄ * (420 * n + 144 + 4 * z) + (WR n).a₆)
      = 64 * (4 * z ^ 3 + ((35 * n + 18) * z + (1260 * n + 1441)) ^ 2) := by
  rw [WR_a1, WR_a2, WR_a3, WR_a4, WR_a6]
  ring

lemma WR_equation (n : ℕ) (z w : ℝ) :
    (WR n).Equation (420 * n + 144 + 4 * z) (-8 * w - 48 * z) ↔
      w ^ 2 + (35 * n + 18) * z * w + (1260 * n + 1441) * w = z ^ 3 := by
  rw [equation_iff, WR_a1, WR_a2, WR_a3, WR_a4, WR_a6]
  constructor
  · intro h
    linear_combination (1 / 64 : ℝ) * h
  · intro h
    linear_combination (64 : ℝ) * h

lemma csc_eq (n : ℕ) (t : ℝ) : completedSquareCubic (curve n) t =
    ((WR n).a₁ * t + (WR n).a₃) ^ 2 +
      4 * (t ^ 3 + (WR n).a₂ * t ^ 2 + (WR n).a₄ * t + (WR n).a₆) := by
  rw [WR_a1, WR_a2, WR_a3, WR_a4, WR_a6]
  simp only [completedSquareCubic, curve]
  push_cast
  ring

lemma eq_cast (n : ℕ) (x y : ℚ) :
    (WR n).Equation (x : ℝ) (y : ℝ) ↔ (curve n).toAffine.Equation x y := by
  rw [equation_iff, equation_iff, WR_a1, WR_a2, WR_a3, WR_a4, WR_a6]
  simp only [curve]
  constructor
  · intro h
    exact_mod_cast h
  · intro h
    exact_mod_cast h

lemma roots_of (n : ℕ) {r1 r2 r3 : ℝ} (h12 : r1 < r2) (h23 : r2 < r3)
    (h1 : completedSquareCubic (curve n) r1 = 0) (h2 : completedSquareCubic (curve n) r2 = 0)
    (h3 : completedSquareCubic (curve n) r3 = 0) : Roots (WR n) r1 r2 r3 := by
  rw [csc_eq] at h1 h2 h3
  obtain ⟨hp, hq, hr⟩ := vieta3 ((WR n).a₁ ^ 2 + 4 * (WR n).a₂)
    (2 * (WR n).a₁ * (WR n).a₃ + 4 * (WR n).a₄) ((WR n).a₃ ^ 2 + 4 * (WR n).a₆) r1 r2 r3 h12 h23
    (by linear_combination h1) (by linear_combination h2) (by linear_combination h3)
  exact ⟨h12, h23, hp, hq, hr⟩

lemma G_pos (a : ℝ) (ha : 53 ≤ a) :
    0 < 4 * (-a ^ 2 / 8) ^ 3 + (a * (-a ^ 2 / 8) + (36 * a + 793)) ^ 2 := by
  have ha0 : 0 < a := by linarith
  have ha2 : 2809 ≤ a ^ 2 := by nlinarith
  have ha3 : 2809 * a ≤ a ^ 3 := by nlinarith
  have hc3 : 32 * (36 * a + 793) < a ^ 3 := by nlinarith
  have e : 4 * (-a ^ 2 / 8) ^ 3 + (a * (-a ^ 2 / 8) + (36 * a + 793)) ^ 2 =
      a ^ 3 * (a ^ 3 - 32 * (36 * a + 793)) / 128 + (36 * a + 793) ^ 2 := by
    ring
  rw [e]
  have h1 : 0 < a ^ 3 * (a ^ 3 - 32 * (36 * a + 793)) := mul_pos (by positivity) (by linarith)
  positivity

lemma G_neg (a : ℝ) (ha : 53 ≤ a) :
    4 * (-(36 * a + 793) / a) ^ 3 + (a * (-(36 * a + 793) / a) + (36 * a + 793)) ^ 2 < 0 := by
  have ha0 : 0 < a := by linarith
  have e : 4 * (-(36 * a + 793) / a) ^ 3 + (a * (-(36 * a + 793) / a) + (36 * a + 793)) ^ 2 =
      -(4 * ((36 * a + 793) / a) ^ 3) := by
    field_simp
    ring
  rw [e]
  have : 0 < ((36 * a + 793) / a) ^ 3 := by positivity
  linarith

lemma G_ord (a : ℝ) (ha : 53 ≤ a) : -a ^ 2 / 8 < -(36 * a + 793) / a := by
  have ha0 : 0 < a := by linarith
  have ha2 : 2809 ≤ a ^ 2 := by nlinarith
  have ha3 : 2809 * a ≤ a ^ 3 := by nlinarith
  rw [lt_div_iff₀ ha0]
  nlinarith

/-- a point with `A z + C < 0` lies to the left of the largest root -/
lemma below_r3 (n : ℕ) (hn : 0 < n) {r1 r2 r3 : ℝ} (hR : Roots (WR n) r1 r2 r3) (z : ℝ)
    (hz : (35 * (n : ℝ) + 18) * z + (1260 * n + 1441) < 0) : 420 * (n : ℝ) + 144 + 4 * z < r3 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : (53 : ℝ) ≤ 35 * n + 18 := by linarith
  have ha0 : (0 : ℝ) < 35 * n + 18 := by linarith
  have h12 := hR.h12
  have h23 := hR.h23
  have hc := hR.cubic (420 * n + 144 + 4 * (-(36 * (35 * (n : ℝ) + 18) + 793) / (35 * n + 18)))
  have hd := hR.cubic (420 * n + 144 + 4 * (-(35 * (n : ℝ) + 18) ^ 2 / 8))
  rw [WR_cubic] at hc hd
  have e : (1260 * (n : ℝ) + 1441) = 36 * (35 * n + 18) + 793 := by ring
  rw [e] at hc hd hz
  have gn := G_neg _ ha
  have gp := G_pos _ ha
  have go := G_ord _ ha
  set tc := 420 * (n : ℝ) + 144 + 4 * (-(36 * (35 * (n : ℝ) + 18) + 793) / (35 * n + 18)) with htc
  set td := 420 * (n : ℝ) + 144 + 4 * (-(35 * (n : ℝ) + 18) ^ 2 / 8) with htd
  have htdc : td < tc := by rw [htd, htc]; linarith
  have hcn : (tc - r1) * (tc - r2) * (tc - r3) < 0 := by linarith
  have hdp : 0 < (td - r1) * (td - r2) * (td - r3) := by linarith
  have h2 : r2 < tc := by
    by_contra hcon
    rw [not_lt] at hcon
    have hA : tc < r1 := by
      by_contra h
      rw [not_lt] at h
      have : 0 ≤ (tc - r1) * ((tc - r2) * (tc - r3)) :=
        mul_nonneg (by linarith) (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
      nlinarith
    have : (td - r1) * (td - r2) * (td - r3) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)
    linarith
  have h3 : tc < r3 := by
    by_contra hcon
    rw [not_lt] at hcon
    have : 0 ≤ (tc - r1) * (tc - r2) * (tc - r3) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  have hzc : z < -(36 * (35 * (n : ℝ) + 18) + 793) / (35 * n + 18) := by
    rw [lt_div_iff₀ ha0]
    linarith
  rw [htc] at h3
  linarith

lemma exists_real_sol (n : ℕ) (hn : 0 < n) : ∃ t : ℝ, 0 < t ∧ Phi (n : ℝ) t 1 1 = 0 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcont : Continuous fun t : ℝ => Phi (n : ℝ) t 1 1 := by
    simp only [Phi]
    fun_prop
  have h1 : Phi (n : ℝ) 1 1 1 ≤ 0 := by
    simp only [Phi]
    linarith
  have h2 : 0 ≤ Phi (n : ℝ) (5 * n) 1 1 := by
    have e : Phi (n : ℝ) (5 * n) 1 1 = 25 * (5 * n + 1) := by
      simp only [Phi]
      ring
    rw [e]
    positivity
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc (by linarith : (1 : ℝ) ≤ 5 * n) hcont.continuousOn
    ⟨h1, h2⟩
  exact ⟨t, by linarith [ht.1], e⟩

/-- odd multiples of an oval point without 2-torsion stay on the oval -/
lemma odd_multiple {W : WeierstrassCurve.Affine ℝ} {e1 e2 e3 : ℝ} (hR : Roots W e1 e2 e3)
    (P0 : Oval W e2) (h2 : toPt hR P0 + toPt hR P0 ≠ 0) (k : ℤ) :
    ∃ u : Oval W e2, toPt hR u = (2 * k + 1) • toPt hR P0 := by
  have h0 : W.Equation P0.1.1 P0.1.2 := P0.2.1
  have hy : P0.1.2 ≠ W.negY P0.1.1 P0.1.2 := by
    intro h
    apply h2
    rw [toPt]
    exact Point.add_self_of_Y_eq h
  have hxy : ¬(P0.1.1 = P0.1.1 ∧ P0.1.2 = W.negY P0.1.1 P0.1.2) := fun h => hy h.2
  have hD : W.Equation (W.addX P0.1.1 P0.1.1 (W.slope P0.1.1 P0.1.1 P0.1.2 P0.1.2))
      (W.addY P0.1.1 P0.1.1 P0.1.2 (W.slope P0.1.1 P0.1.1 P0.1.2 P0.1.2)) :=
    equation_add h0 h0 hxy
  have hxD : e3 ≤ W.addX P0.1.1 P0.1.1 (W.slope P0.1.1 P0.1.1 P0.1.2 P0.1.2) :=
    addX_oval_oval hR h0 h0 P0.2.2 P0.2.2 hxy
  have hDeq : Point.some _ _ (nonsing hR hD) = (2 : ℤ) • toPt hR P0 := by
    rw [two_zsmul, toPt, Point.add_self_of_Y_ne hy]
  refine ⟨(trH hR hD hxD ^ k) P0, ?_⟩
  rw [toPt_zpow, hDeq, ← mul_zsmul, add_zsmul, one_zsmul, mul_comm, add_comm]

lemma no_two_torsion (n : ℕ) (hn : 0 < n) (R : ((curve n)⁄ℚ).Point) (hR0 : R ≠ 0) :
    R + R ≠ 0 := by
  rcases R with _ | ⟨x, y, h⟩
  · exact absurd rfl hR0
  · intro h2
    by_cases hy : y = ((curve n)⁄ℚ).negY x y
    · have heq := h.1
      rw [equation_iff] at heq
      simp only [negY] at hy
      simp only [curve, WeierstrassCurve.baseChange, WeierstrassCurve.map, Algebra.algebraMap_self,
        RingHom.id_apply] at heq hy
      have hy' : 2 * y + (-70 * (n : ℚ) - 12) * x + (29400 * (n : ℚ) ^ 2 + 5040 * n - 9800) = 0 := by
        linarith
      have key : 4 * ((x - 420 * n - 144) / 4) ^ 3 +
          ((35 * n + 18) * ((x - 420 * n - 144) / 4) + (1260 * n + 1441)) ^ 2 = 0 := by
        linear_combination (1 / 64 : ℚ) *
          (2 * y + (-70 * (n : ℚ) - 12) * x + (29400 * (n : ℚ) ^ 2 + 5040 * n - 9800)) * hy'
          - (1 / 16 : ℚ) * heq
      exact no_rat_root n hn _ key
    · rw [Point.add_self_of_Y_ne hy] at h2
      exact Point.some_ne_zero _ h2

lemma oval_no_torsion (n : ℕ) (hn : 0 < n) {r1 r2 r3 : ℝ} (hR : Roots (WR n) r1 r2 r3)
    (Pq : ((curve n)⁄ℚ).Point) (hPq : Pq ≠ 0) (P0 : Oval (WR n) r2)
    (hP : toPt hR P0 = Point.baseChange ℚ ℝ Pq) (m : ℤ) (hm : m ≠ 0) :
    m • toPt hR P0 ≠ 0 := by
  intro h
  have hinj : Function.Injective (Point.baseChange (W' := curve n) ℚ ℝ) := Point.map_injective _
  have h1 : m • Pq = 0 := by
    apply hinj
    rw [map_zsmul, ← hP, h, map_zero]
  have h2 : Pq + Pq ≠ 0 := no_two_torsion n hn Pq hPq
  have h2' : toPt hR P0 + toPt hR P0 ≠ 0 := by
    rw [hP, ← map_add]
    intro h3
    exact h2 (hinj (by rw [h3, map_zero]))
  have hfin : IsOfFinAddOrder Pq := isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨m, hm, h1⟩
  have hd : 0 < addOrderOf Pq := hfin.addOrderOf_pos
  have hdP : addOrderOf Pq • Pq = 0 := addOrderOf_nsmul_eq_zero Pq
  rcases Nat.even_or_odd' (addOrderOf Pq) with ⟨e, he | he⟩
  · have he0 : 0 < e := by omega
    have hne : e • Pq ≠ 0 := by
      intro h3
      have h4 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h3
      have h5 := Nat.le_of_dvd he0 h4
      omega
    apply no_two_torsion n hn (e • Pq) hne
    rw [← add_nsmul, ← two_mul, ← he]
    exact hdP
  · obtain ⟨u, hu⟩ := odd_multiple hR P0 h2' (e : ℤ)
    have h3 : (2 * (e : ℤ) + 1) • Pq = 0 := by
      have h4 : ((addOrderOf Pq : ℕ) : ℤ) • Pq = 0 := by
        rw [natCast_zsmul]
        exact hdP
      rw [he] at h4
      push_cast at h4
      exact h4
    have h5 : (2 * (e : ℤ) + 1) • toPt hR P0 = 0 := by
      rw [hP, ← map_zsmul, h3, map_zero]
    rw [h5] at hu
    exact Point.some_ne_zero _ hu

lemma zf_cast (n x y : ℚ) : ((zf n x y : ℚ) : ℝ) = zf (n : ℝ) (x : ℝ) (y : ℝ) := by
  simp only [zf, Mf]
  push_cast
  ring

lemma wf_cast (n x y : ℚ) : ((wf n x y : ℚ) : ℝ) = wf (n : ℝ) (x : ℝ) (y : ℝ) := by
  simp only [wf, Mf]
  push_cast
  ring

lemma Phi_hom (n a b c : ℚ) (hc : c ≠ 0) : Phi n (a / c) (b / c) 1 = Phi n a b c / c ^ 3 := by
  simp only [Phi]
  field_simp

lemma Phi_of_E (n a b c : ℚ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a / (2 * b + 3 * c) + b / (2 * c + 3 * a) + c / (2 * a + 3 * b) = n) :
    Phi n a b c = 0 := by
  have h1 : 0 < 2 * b + 3 * c := by positivity
  have h2 : 0 < 2 * c + 3 * a := by positivity
  have h3 : 0 < 2 * a + 3 * b := by positivity
  rw [div_add_div _ _ h1.ne' h2.ne', div_add_div _ _ (mul_pos h1 h2).ne' h3.ne',
    div_eq_iff (mul_pos (mul_pos h1 h2) h3).ne'] at h
  simp only [Phi]
  linear_combination h

lemma E_of_Phi (n a b c : ℚ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : Phi n a b c = 0) :
    a / (2 * b + 3 * c) + b / (2 * c + 3 * a) + c / (2 * a + 3 * b) = n := by
  have h1 : 0 < 2 * b + 3 * c := by positivity
  have h2 : 0 < 2 * c + 3 * a := by positivity
  have h3 : 0 < 2 * a + 3 * b := by positivity
  rw [div_add_div _ _ h1.ne' h2.ne', div_add_div _ _ (mul_pos h1 h2).ne' h3.ne',
    div_eq_iff (mul_pos (mul_pos h1 h2) h3).ne']
  simp only [Phi] at h
  linear_combination h

lemma rep_of_rat (n : ℕ) (a b c : ℚ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : Phi (n : ℚ) a b c = 0) : HasPositiveRepresentation n := by
  have han : 0 < a.num := Rat.num_pos.mpr ha
  have hbn : 0 < b.num := Rat.num_pos.mpr hb
  have hcn : 0 < c.num := Rat.num_pos.mpr hc
  have had : 0 < a.den := a.den_pos
  have hbd : 0 < b.den := b.den_pos
  have hcd : 0 < c.den := c.den_pos
  have ea : ((a.num.natAbs : ℕ) : ℚ) = a * a.den := by
    rw [Rat.mul_den_eq_num, Nat.cast_natAbs, abs_of_pos han]
  have eb : ((b.num.natAbs : ℕ) : ℚ) = b * b.den := by
    rw [Rat.mul_den_eq_num, Nat.cast_natAbs, abs_of_pos hbn]
  have ec : ((c.num.natAbs : ℕ) : ℚ) = c * c.den := by
    rw [Rat.mul_den_eq_num, Nat.cast_natAbs, abs_of_pos hcn]
  have hD : (0 : ℚ) < (a.den : ℚ) * b.den * c.den := by positivity
  refine ⟨a.num.natAbs * b.den * c.den, b.num.natAbs * a.den * c.den,
    c.num.natAbs * a.den * b.den, ?_, ?_, ?_, ?_⟩
  · have := Int.natAbs_pos.mpr han.ne'
    positivity
  · have := Int.natAbs_pos.mpr hbn.ne'
    positivity
  · have := Int.natAbs_pos.mpr hcn.ne'
    positivity
  · push_cast
    rw [ea, eb, ec]
    have e1 : a * (a.den : ℚ) * b.den * c.den = a * ((a.den : ℚ) * b.den * c.den) := by ring
    have e2 : b * (b.den : ℚ) * a.den * c.den = b * ((a.den : ℚ) * b.den * c.den) := by ring
    have e3 : c * (c.den : ℚ) * a.den * b.den = c * ((a.den : ℚ) * b.den * c.den) := by ring
    rw [e1, e2, e3]
    apply E_of_Phi _ _ _ _ (mul_pos ha hD) (mul_pos hb hD) (mul_pos hc hD)
    have : Phi (n : ℚ) (a * ((a.den : ℚ) * b.den * c.den)) (b * ((a.den : ℚ) * b.den * c.den))
        (c * ((a.den : ℚ) * b.den * c.den)) = ((a.den : ℚ) * b.den * c.den) ^ 3 * Phi (n : ℚ) a b c := by
      simp only [Phi]
      ring
    rw [this, h, mul_zero]

lemma Phi_cast (n a b c : ℚ) :
    ((Phi n a b c : ℚ) : ℝ) = Phi (n : ℝ) (a : ℝ) (b : ℝ) (c : ℝ) := by
  simp only [Phi]
  push_cast
  ring

lemma Nx_cast (n z w : ℚ) : ((Nx n z w : ℚ) : ℝ) = Nx (n : ℝ) (z : ℝ) (w : ℝ) := by
  simp only [Nx]
  push_cast
  ring

lemma Nb_cast (n z w : ℚ) : ((Nb n z w : ℚ) : ℝ) = Nb (n : ℝ) (z : ℝ) (w : ℝ) := by
  simp only [Nb]
  push_cast
  ring

lemma Nc_cast (n z w : ℚ) : ((Nc n z w : ℚ) : ℝ) = Nc (n : ℝ) (z : ℝ) (w : ℝ) := by
  simp only [Nc]
  push_cast
  ring

/-- a positive real solution gives a point of the oval -/
lemma fwd_oval (n : ℕ) (hn : 0 < n) {r1 r2 r3 : ℝ} (hR : Roots (WR n) r1 r2 r3) (x y : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hΦ : Phi (n : ℝ) x y 1 = 0) :
    (WR n).Equation (420 * n + 144 + 4 * zf (n : ℝ) x y)
        (-8 * wf (n : ℝ) x y - 48 * zf (n : ℝ) x y) ∧
      r1 ≤ 420 * n + 144 + 4 * zf (n : ℝ) x y ∧ 420 * n + 144 + 4 * zf (n : ℝ) x y ≤ r2 := by
  obtain ⟨hred, hneg, -⟩ := fwd n hn x y hx hy hΦ
  have heq := (WR_equation n _ _).mpr hred
  refine ⟨heq, ?_⟩
  rcases oval_or_branch hR heq with h | h
  · exact h
  · exfalso
    have := below_r3 n hn hR _ hneg
    linarith

theorem forward (n : ℕ) (hn : 0 < n) : HasPositiveRepresentation n → HasRationalOvalPoint n := by
  rintro ⟨a, b, c, ha, hb, hc, hE⟩
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hc' : (0 : ℚ) < c := by exact_mod_cast hc
  have hΦ := Phi_of_E (n : ℚ) a b c ha' hb' hc' hE
  have hΦ1 : Phi (n : ℚ) ((a : ℚ) / c) ((b : ℚ) / c) 1 = 0 := by
    rw [Phi_hom _ _ _ _ hc'.ne', hΦ, zero_div]
  have hΦr : Phi (n : ℝ) (((a : ℚ) / c : ℚ) : ℝ) (((b : ℚ) / c : ℚ) : ℝ) 1 = 0 := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hΦ1
    simp only [Phi_cast] at this
    simpa using this
  have hx : (0 : ℝ) < (((a : ℚ) / c : ℚ) : ℝ) := by
    have : (0 : ℚ) < (a : ℚ) / c := div_pos ha' hc'
    exact_mod_cast this
  have hy : (0 : ℝ) < (((b : ℚ) / c : ℚ) : ℝ) := by
    have : (0 : ℚ) < (b : ℚ) / c := div_pos hb' hc'
    exact_mod_cast this
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨z1, z2, z3, h12, h23, e1, e2, e3⟩ :=
    exists_roots_aux (35 * (n : ℝ) + 18) (by linarith)
  have c1 : completedSquareCubic (curve n) (420 * n + 144 + 4 * z1) = 0 := by
    rw [csc_eq, WR_cubic]
    linear_combination 64 * e1
  have c2 : completedSquareCubic (curve n) (420 * n + 144 + 4 * z2) = 0 := by
    rw [csc_eq, WR_cubic]
    linear_combination 64 * e2
  have c3 : completedSquareCubic (curve n) (420 * n + 144 + 4 * z3) = 0 := by
    rw [csc_eq, WR_cubic]
    linear_combination 64 * e3
  have hR := roots_of n (by linarith : 420 * (n : ℝ) + 144 + 4 * z1 < 420 * n + 144 + 4 * z2)
    (by linarith : 420 * (n : ℝ) + 144 + 4 * z2 < 420 * n + 144 + 4 * z3) c1 c2 c3
  obtain ⟨heq, hle1, hle2⟩ := fwd_oval n hn hR _ _ hx hy hΦr
  have hX : ((420 * (n : ℚ) + 144 + 4 * zf (n : ℚ) ((a : ℚ) / c) ((b : ℚ) / c) : ℚ) : ℝ) =
      420 * n + 144 + 4 * zf (n : ℝ) (((a : ℚ) / c : ℚ) : ℝ) (((b : ℚ) / c : ℚ) : ℝ) := by
    push_cast [zf_cast]
    simp
  have hY : ((-8 * wf (n : ℚ) ((a : ℚ) / c) ((b : ℚ) / c) -
      48 * zf (n : ℚ) ((a : ℚ) / c) ((b : ℚ) / c) : ℚ) : ℝ) =
      -8 * wf (n : ℝ) (((a : ℚ) / c : ℚ) : ℝ) (((b : ℚ) / c : ℚ) : ℝ)
        - 48 * zf (n : ℝ) (((a : ℚ) / c : ℚ) : ℝ) (((b : ℚ) / c : ℚ) : ℝ) := by
    push_cast [zf_cast, wf_cast]
    simp
  refine ⟨420 * (n : ℚ) + 144 + 4 * zf (n : ℚ) ((a : ℚ) / c) ((b : ℚ) / c),
    -8 * wf (n : ℚ) ((a : ℚ) / c) ((b : ℚ) / c) - 48 * zf (n : ℚ) ((a : ℚ) / c) ((b : ℚ) / c),
    ?_, 420 * n + 144 + 4 * z1, 420 * n + 144 + 4 * z2, 420 * n + 144 + 4 * z3,
    by linarith, by linarith, c1, c2, c3, ?_, ?_⟩
  · rw [← eq_cast, hX, hY]
    exact heq
  · rw [hX]
    exact hle1
  · rw [hX]
    exact hle2

theorem backward (n : ℕ) (hn : 0 < n) : HasRationalOvalPoint n → HasPositiveRepresentation n := by
  rintro ⟨x, y, hEq, r1, r2, r3, h12, h23, c1, c2, c3, hx1, hx2⟩
  have hR := roots_of n h12 h23 c1 c2 c3
  have hEqR : (WR n).Equation (x : ℝ) (y : ℝ) := (eq_cast n x y).mpr hEq
  have hnsR : (WR n).Nonsingular (x : ℝ) (y : ℝ) := nonsing hR hEqR
  have hnsQ : ((curve n)⁄ℚ).Nonsingular x y :=
    (baseChange_nonsingular (W := curve n) (A := ℚ) (B := ℝ) (f := Algebra.ofId ℚ ℝ)
      (Algebra.ofId ℚ ℝ).injective x y).mp (by simpa using hnsR)
  set Pq : ((curve n)⁄ℚ).Point := Point.some x y hnsQ with hPq
  set P0 : Oval (WR n) r2 := ⟨((x : ℝ), (y : ℝ)), hEqR, hx2⟩ with hP0
  have hP : toPt hR P0 = Point.baseChange ℚ ℝ Pq := by
    rw [hPq, Point.map_some]
    simp [toPt, hP0]
  have hinf := oval_no_torsion n hn hR Pq (Point.some_ne_zero _) P0 hP
  -- the positive region
  set U : Set (Oval (WR n) r2) := {p |
    Nx (n : ℝ) ((p.1.1 - 420 * n - 144) / 4) (-p.1.2 / 8 - 6 * ((p.1.1 - 420 * n - 144) / 4)) < 0 ∧
    Nb (n : ℝ) ((p.1.1 - 420 * n - 144) / 4) (-p.1.2 / 8 - 6 * ((p.1.1 - 420 * n - 144) / 4)) < 0 ∧
    Nc (n : ℝ) ((p.1.1 - 420 * n - 144) / 4) (-p.1.2 / 8 - 6 * ((p.1.1 - 420 * n - 144) / 4)) < 0}
    with hU
  have hUopen : IsOpen U := by
    have o1 : IsOpen {p : Oval (WR n) r2 | Nx (n : ℝ) ((p.1.1 - 420 * n - 144) / 4)
        (-p.1.2 / 8 - 6 * ((p.1.1 - 420 * n - 144) / 4)) < 0} := by
      apply isOpen_lt _ continuous_const
      simp only [Nx]
      fun_prop
    have o2 : IsOpen {p : Oval (WR n) r2 | Nb (n : ℝ) ((p.1.1 - 420 * n - 144) / 4)
        (-p.1.2 / 8 - 6 * ((p.1.1 - 420 * n - 144) / 4)) < 0} := by
      apply isOpen_lt _ continuous_const
      simp only [Nb]
      fun_prop
    have o3 : IsOpen {p : Oval (WR n) r2 | Nc (n : ℝ) ((p.1.1 - 420 * n - 144) / 4)
        (-p.1.2 / 8 - 6 * ((p.1.1 - 420 * n - 144) / 4)) < 0} := by
      apply isOpen_lt _ continuous_const
      simp only [Nc]
      fun_prop
    exact o1.inter (o2.inter o3)
  have hUne : U.Nonempty := by
    obtain ⟨t, ht, hΦt⟩ := exists_real_sol n hn
    obtain ⟨heq, hle1, hle2⟩ := fwd_oval n hn hR t 1 ht one_pos hΦt
    obtain ⟨-, -, hNc⟩ := fwd n hn t 1 ht one_pos hΦt
    have hsne : 2 * t + 3 * 1 ≠ 0 := by positivity
    have hNx := Nx_fwd (n : ℝ) t 1 hsne
    have hNb := Nb_fwd (n : ℝ) t 1 hsne
    refine ⟨⟨(420 * n + 144 + 4 * zf (n : ℝ) t 1, -8 * wf (n : ℝ) t 1 - 48 * zf (n : ℝ) t 1),
      heq, hle2⟩, ?_⟩
    have ez : (420 * (n : ℝ) + 144 + 4 * zf (n : ℝ) t 1 - 420 * n - 144) / 4 = zf (n : ℝ) t 1 := by
      ring
    have ew : -(-8 * wf (n : ℝ) t 1 - 48 * zf (n : ℝ) t 1) / 8 - 6 * zf (n : ℝ) t 1 =
        wf (n : ℝ) t 1 := by ring
    rw [hU]
    show Nx (n : ℝ) ((420 * (n : ℝ) + 144 + 4 * zf (n : ℝ) t 1 - 420 * n - 144) / 4)
        (-(-8 * wf (n : ℝ) t 1 - 48 * zf (n : ℝ) t 1) / 8 -
          6 * ((420 * (n : ℝ) + 144 + 4 * zf (n : ℝ) t 1 - 420 * n - 144) / 4)) < 0 ∧
      Nb (n : ℝ) ((420 * (n : ℝ) + 144 + 4 * zf (n : ℝ) t 1 - 420 * n - 144) / 4)
        (-(-8 * wf (n : ℝ) t 1 - 48 * zf (n : ℝ) t 1) / 8 -
          6 * ((420 * (n : ℝ) + 144 + 4 * zf (n : ℝ) t 1 - 420 * n - 144) / 4)) < 0 ∧
      Nc (n : ℝ) ((420 * (n : ℝ) + 144 + 4 * zf (n : ℝ) t 1 - 420 * n - 144) / 4)
        (-(-8 * wf (n : ℝ) t 1 - 48 * zf (n : ℝ) t 1) / 8 -
          6 * ((420 * (n : ℝ) + 144 + 4 * zf (n : ℝ) t 1 - 420 * n - 144) / 4)) < 0
    rw [ez, ew, hNx, hNb, one_mul]
    exact ⟨mul_neg_of_pos_of_neg ht hNc, hNc, hNc⟩
  obtain ⟨k, u, hu, huk⟩ := density hR P0 hinf U hUopen hUne
  have hmap : toPt hR u = Point.baseChange ℚ ℝ ((2 * k + 1) • Pq) := by
    rw [huk, hP, map_zsmul]
  rcases hQ : (2 * k + 1) • Pq with _ | ⟨x', y', h'⟩
  · rw [hQ] at hmap
    exact absurd hmap (Point.some_ne_zero _)
  · rw [hQ, Point.map_some] at hmap
    simp only [toPt, Point.some.injEq] at hmap
    obtain ⟨hux, huy⟩ := hmap
    have hux' : u.1.1 = (x' : ℝ) := by simpa using hux
    have huy' : u.1.2 = (y' : ℝ) := by simpa using huy
    -- the reduced coordinates
    have heq' := h'.1
    rw [equation_iff] at heq'
    simp only [curve, WeierstrassCurve.baseChange, WeierstrassCurve.map, Algebra.algebraMap_self,
      RingHom.id_apply] at heq'
    have hred : (-y' / 8 - 6 * ((x' - 420 * n - 144) / 4)) ^ 2 +
        (35 * (n : ℚ) + 18) * ((x' - 420 * n - 144) / 4) * (-y' / 8 - 6 * ((x' - 420 * n - 144) / 4))
        + (1260 * (n : ℚ) + 1441) * (-y' / 8 - 6 * ((x' - 420 * n - 144) / 4))
        - ((x' - 420 * n - 144) / 4) ^ 3 = 0 := by
      linear_combination (1 / 64 : ℚ) * heq'
    rw [hU] at hu
    obtain ⟨hNx, hNb, hNc⟩ := hu
    rw [hux', huy'] at hNx hNb hNc
    have qNx : Nx (n : ℚ) ((x' - 420 * n - 144) / 4) (-y' / 8 - 6 * ((x' - 420 * n - 144) / 4)) < 0 := by
      have : ((Nx (n : ℚ) ((x' - 420 * n - 144) / 4)
          (-y' / 8 - 6 * ((x' - 420 * n - 144) / 4)) : ℚ) : ℝ) < 0 := by
        rw [Nx_cast]
        push_cast
        exact hNx
      exact_mod_cast this
    have qNb : Nb (n : ℚ) ((x' - 420 * n - 144) / 4) (-y' / 8 - 6 * ((x' - 420 * n - 144) / 4)) < 0 := by
      have : ((Nb (n : ℚ) ((x' - 420 * n - 144) / 4)
          (-y' / 8 - 6 * ((x' - 420 * n - 144) / 4)) : ℚ) : ℝ) < 0 := by
        rw [Nb_cast]
        push_cast
        exact hNb
      exact_mod_cast this
    have qNc : Nc (n : ℚ) ((x' - 420 * n - 144) / 4) (-y' / 8 - 6 * ((x' - 420 * n - 144) / 4)) < 0 := by
      have : ((Nc (n : ℚ) ((x' - 420 * n - 144) / 4)
          (-y' / 8 - 6 * ((x' - 420 * n - 144) / 4)) : ℚ) : ℝ) < 0 := by
        rw [Nc_cast]
        push_cast
        exact hNc
      exact_mod_cast this
    set z : ℚ := (x' - 420 * n - 144) / 4 with hz
    set w : ℚ := -y' / 8 - 6 * z with hw
    apply rep_of_rat n (-Nx (n : ℚ) z w) (-Nb (n : ℚ) z w) (-Nc (n : ℚ) z w)
      (by linarith) (by linarith) (by linarith)
    have e : Phi (n : ℚ) (-Nx (n : ℚ) z w) (-Nb (n : ℚ) z w) (-Nc (n : ℚ) z w) =
        -Phi (n : ℚ) (Nx (n : ℚ) z w) (Nb (n : ℚ) z w) (Nc (n : ℚ) z w) := by
      simp only [Phi]
      ring
    rw [e, Phi_Ninv]
    have hred' : w ^ 2 + (35 * (n : ℚ) + 18) * z * w + (1260 * (n : ℚ) + 1441) * w - z ^ 3 = 0 := hred
    rw [hred', mul_zero, neg_zero]



end OMA485143

theorem OMA.solution : type_of% @OMA.S_mo_485143.main := by
  intro n hn
  exact ⟨OMA485143.forward n hn, OMA485143.backward n hn⟩

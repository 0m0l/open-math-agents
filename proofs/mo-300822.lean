import OMAStatements.S_mo_300822

open OMA.S_mo_300822
open Module
open scoped RealInnerProductSpace

namespace OMA.P_mo_300822

section LinearAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def minus (A : E →ₗ[ℝ] E) : Submodule ℝ E :=
  Module.End.eigenspace A (-1)

private lemma mem_minus {A : E →ₗ[ℝ] E} {x : E} :
    x ∈ minus A ↔ A x = -x := by
  simp [minus]

private lemma sub_mem_minus (A : E →ₗ[ℝ] E) (hA : ∀ x, A (A x) = x) (x : E) :
    x - A x ∈ minus A := by
  rw [mem_minus, map_sub, hA, neg_sub]

private lemma inner_minus (A : E →ₗ[ℝ] E)
    (hA : ∀ x y, ⟪A x, A y⟫ = ⟪x, y⟫)
    {y : E} (hy : y ∈ minus A) (x : E) :
    ⟪A x, y⟫ = -⟪x, y⟫ := by
  have h := hA x y
  rw [mem_minus] at hy
  rw [hy, inner_neg_right] at h
  linarith

private lemma inner_le_of_minus_le (A B : E →ₗ[ℝ] E)
    (hA : ∀ x y, ⟪A x, A y⟫ = ⟪x, y⟫)
    (hB : ∀ x y, ⟪B x, B y⟫ = ⟪x, y⟫)
    (hAi : ∀ x, A (A x) = x) (hBi : ∀ x, B (B x) = x)
    (hle : minus A ≤ minus B) (x : E) :
    ⟪B x, x⟫ ≤ ⟪A x, x⟫ := by
  let d := A x - B x
  have hd : d ∈ minus B := by
    have h := (minus B).sub_mem (sub_mem_minus B hBi x) (hle (sub_mem_minus A hAi x))
    convert h using 1
    dsimp [d]
    abel
  have hdB := inner_minus B hB hd x
  have hAx := inner_minus A hA (sub_mem_minus A hAi x) x
  have hBx := inner_minus B hB (hle (sub_mem_minus A hAi x)) x
  have horth : ⟪d, x - A x⟫ = 0 := by
    dsimp only [d]
    rw [inner_sub_left, hAx, hBx, sub_self]
  have hsq := real_inner_self_nonneg (x := d)
  have heq : ⟪d, d⟫ = 2 * ⟪d, x⟫ := by
    have hm : d = (x - B x) - (x - A x) := by dsimp [d]; abel
    calc
      ⟪d, d⟫ = ⟪d, (x - B x) - (x - A x)⟫ := congrArg (fun z => ⟪d, z⟫) hm
      _ = 2 * ⟪d, x⟫ := by
        rw [inner_sub_right, horth, sub_zero, inner_sub_right,
          real_inner_comm (B x) d, hdB, real_inner_comm d x]
        ring
  rw [heq] at hsq
  dsimp only [d] at hsq
  rw [inner_sub_left] at hsq
  linarith

variable [FiniteDimensional ℝ E]

private lemma rank_add_le (A B : E →ₗ[ℝ] E) :
    finrank ℝ (A + B).range ≤ finrank ℝ A.range + finrank ℝ B.range := by
  have h₁ := Submodule.finrank_mono (LinearMap.range_add_le A B)
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq A.range B.range
  omega

/-- On the sum of the two negative eigenspaces, the kernel of the difference is
their intersection. The rank-nullity formula then bounds the sum of the two
quotient dimensions by the rank of the difference on the whole space. -/
private lemma minus_dim_bound (A B : E →ₗ[ℝ] E)
    (hA : ∀ x y, ⟪A x, A y⟫ = ⟪x, y⟫)
    (hB : ∀ x y, ⟪B x, B y⟫ = ⟪x, y⟫)
    (hAi : ∀ x, A (A x) = x) :
    finrank ℝ (minus A) + finrank ℝ (minus B) ≤
      finrank ℝ (A - B).range + 2 * finrank ℝ (↑(minus A ⊓ minus B) : Type _) := by
  let U := minus A ⊔ minus B
  let D := (A - B).comp U.subtype
  have hker : D.ker = (minus A ⊓ minus B).comap U.subtype := by
    ext x
    change A (x : E) - B (x : E) = 0 ↔ (x : E) ∈ minus A ⊓ minus B
    rw [sub_eq_zero]
    constructor
    · intro he
      let y := (x : E) + A x
      have hy : y ∈ U := by
        have hx : (x : E) ∈ U := x.property
        have hz : (x : E) - A x ∈ U :=
          (show minus A ≤ U from le_sup_left) (sub_mem_minus A hAi x)
        have ht := U.sub_mem (U.add_mem hx hx) hz
        convert ht using 1
        dsimp [y]
        abel
      obtain ⟨u, hu, z, hz, huz⟩ := Submodule.mem_sup.mp hy
      have huy : ⟪y, u⟫ = 0 := by
        simp only [y, inner_add_left, inner_minus A hA hu, add_neg_cancel]
      have hzy : ⟪y, z⟫ = 0 := by
        simp only [y, he, inner_add_left, inner_minus B hB hz, add_neg_cancel]
      have hyy : ⟪y, y⟫ = 0 := by
        calc
          ⟪y, y⟫ = ⟪y, u + z⟫ := congrArg (fun t => ⟪y, t⟫) huz.symm
          _ = 0 := by rw [inner_add_right, huy, hzy, add_zero]
      have hy0 : y = 0 := inner_self_eq_zero.mp hyy
      have ha : A (x : E) = -(x : E) := eq_neg_of_add_eq_zero_left (by simpa only [y, add_comm] using hy0)
      exact ⟨mem_minus.mpr ha, mem_minus.mpr (he.symm.trans ha)⟩
    · rintro ⟨hxA, hxB⟩
      exact (mem_minus.mp hxA).trans (mem_minus.mp hxB).symm
  have hkerDim := (Submodule.comapSubtypeEquivOfLe
    (show minus A ⊓ minus B ≤ U from inf_le_left.trans le_sup_left)).finrank_eq
  have hrange := Submodule.finrank_mono (LinearMap.range_comp_le_range U.subtype (A - B))
  have hrank := D.finrank_range_add_finrank_ker
  change finrank ℝ D.range ≤ _ at hrange
  rw [hker, hkerDim] at hrank
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (minus A) (minus B)
  change finrank ℝ U + _ = _ at hsup
  omega

end LinearAlgebra

section WeylGroup

variable {n r : ℕ} (P : Roots n r)

private lemma act_mul (a b : RootPairing.Aut P) (x : Space n) :
    act P (a * b) x = act P a (act P b x) := by
  simp [act]

private lemma act_one (x : Space n) : act P 1 x = x := by
  simp [act]

private lemma act_reflection (i : Fin r) (x : Space n) :
    act P (RootPairing.Equiv.reflection P i) x = P.reflection i x := by
  simp [act, RootPairing.Equiv.weightHom_apply]

variable (hMetric : ∀ (i : Fin r) (x : Space n),
    P.coroot' i x * ⟪P.root i, P.root i⟫ = 2 * ⟪P.root i, x⟫)

include hMetric in
private lemma reflection_inner (i : Fin r) (x y : Space n) :
    ⟪P.reflection i x, P.reflection i y⟫ = ⟪x, y⟫ := by
  rw [P.reflection_apply, P.reflection_apply]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (P.root i) x]
  linear_combination (P.coroot' i y / 2) * hMetric i x +
    (P.coroot' i x / 2) * hMetric i y

include hMetric in
private lemma weyl_inner (w : P.weylGroup) (x y : Space n) :
    ⟪act P w.val x, act P w.val y⟫ = ⟪x, y⟫ := by
  have h : ∀ (a : RootPairing.Aut P) (ha : a ∈ P.weylGroup),
      ∀ x y, ⟪act P a x, act P a y⟫ = ⟪x, y⟫ := by
    intro a ha
    induction ha using RootPairing.weylGroup.induction P with
    | mem i =>
      intro x y
      simpa only [act_reflection] using reflection_inner P hMetric i x y
    | one =>
      intro x y
      simp only [act_one]
    | mul a b ha hb iha ihb =>
      intro x y
      simp only [act_mul, iha, ihb]
  exact h w.val w.property x y

private lemma step_rank {q : Space n} {a b : P.weylGroup} (h : BruhatStep P q a b) :
    finrank ℝ (act P b.val - act P a.val).range ≤ 1 := by
  obtain ⟨i, rfl, _, _⟩ := h
  have hrange : (act P (RootPairing.weylGroup.ofIdx P i * a).val - act P a.val).range ≤
      ℝ ∙ (P.root i : Space n) := by
    rintro y ⟨x, rfl⟩
    change act P (RootPairing.Equiv.reflection P i * a.val) x - act P a.val x ∈
      ℝ ∙ (P.root i : Space n)
    rw [act_mul, act_reflection, P.reflection_apply]
    rw [sub_sub_cancel_left]
    exact (ℝ ∙ (P.root i : Space n)).neg_mem (Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _))
  exact (Submodule.finrank_mono hrange).trans (finrank_span_singleton (P.ne_zero i)).le

include hMetric in
private lemma step_score {q : Space n} {a b : P.weylGroup} (h : BruhatStep P q a b) :
    ⟪act P b.val q, q⟫ < ⟪act P a.val q, q⟫ := by
  obtain ⟨i, rfl, hs, _⟩ := h
  change ⟪act P (RootPairing.Equiv.reflection P i * a.val) q, q⟫ < _
  rw [act_mul, act_reflection, P.reflection_apply, inner_sub_left, real_inner_smul_left]
  have hk : 0 < ⟪(P.root i : Space n), P.root i⟫ := real_inner_self_pos.mpr (P.ne_zero i)
  have hprod : 0 < (P.coroot' i (act P a.val q) * ⟪P.root i, q⟫) *
      ⟪P.root i, P.root i⟫ := by
    rw [mul_right_comm, hMetric, mul_assoc, mul_comm ⟪P.root i, act P a.val q⟫]
    exact mul_pos (by norm_num) hs
  have hp := (mul_pos_iff_of_pos_right hk).mp hprod
  linarith

include hMetric in
private lemma chain_bounds {q : Space n} {a b : P.weylGroup}
    (h : Relation.TransGen (BruhatStep P q) a b) :
    (finrank ℝ (act P b.val - act P a.val).range + coxeterLength P q a ≤
      coxeterLength P q b) ∧ ⟪act P b.val q, q⟫ < ⟪act P a.val q, q⟫ := by
  induction h with
  | single h =>
    have hr := step_rank P h
    have hl := h.choose_spec.2.2
    exact ⟨by omega, step_score P hMetric h⟩
  | @tail b c _ hbc ih =>
    have hr := step_rank P hbc
    have hl := hbc.choose_spec.2.2
    have he : act P c.val - act P a.val =
        (act P c.val - act P b.val) + (act P b.val - act P a.val) := by abel
    have hsum := rank_add_le (act P c.val - act P b.val) (act P b.val - act P a.val)
    rw [← he] at hsum
    exact ⟨by have := ih.1; omega, (step_score P hMetric hbc).trans ih.2⟩

end WeylGroup

end OMA.P_mo_300822

open OMA.P_mo_300822 in
theorem OMA.solution : type_of% @OMA.S_mo_300822.main := by
  intro n r P _ _ _ θ _ hθMetric hMetric q _ hθq v w hv hw hCover
  let A := act P (w.val * θ)
  let B := act P (v.val * θ)
  unfold Twisted at hv hw
  have hAi (x : Space n) : A (A x) = x := by
    simp only [A, ← act_mul, hw, act_one]
  have hBi (x : Space n) : B (B x) = x := by
    simp only [B, ← act_mul, hv, act_one]
  have hA (x y : Space n) : ⟪A x, A y⟫ = ⟪x, y⟫ := by
    simp only [A, act_mul, weyl_inner P hMetric, hθMetric]
  have hB (x y : Space n) : ⟪B x, B y⟫ = ⟪x, y⟫ := by
    simp only [B, act_mul, weyl_inner P hMetric, hθMetric]
  obtain ⟨hchain, hcoverDim⟩ := hCover
  obtain ⟨hrank, hscore⟩ := chain_bounds P hMetric hchain
  have hEqRange : (A - B).range = (act P w.val - act P v.val).range := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨act P θ y, by simp only [A, B, LinearMap.sub_apply, act_mul]⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨z, hz⟩ := (RootPairing.Equiv.weightHom P θ).surjective y
      change act P θ z = y at hz
      exact ⟨z, by simp only [A, B, LinearMap.sub_apply, act_mul, hz]⟩
  rw [← hEqRange] at hrank
  have hdim := minus_dim_bound A B hA hB hAi
  change coxeterLength P q w + finrank ℝ (minus A) =
    coxeterLength P q v + finrank ℝ (minus B) + 2 at hcoverDim
  have hneq : ¬ minus A ≤ minus B := by
    intro h
    have hn := inner_le_of_minus_le A B hA hB hAi hBi h q
    simp only [A, B, act_mul, hθq] at hn
    exact (not_le_of_gt hscore) hn
  let I := minus A ⊓ minus B
  have hlt : I < minus A := lt_of_le_of_ne inf_le_left (fun he => hneq (he ▸ inf_le_right))
  have hltDim := Submodule.finrank_lt_finrank_of_lt hlt
  let J := (minus B).comap (minus A).subtype
  have hJ : J = I.comap (minus A).subtype := by
    ext x
    exact ⟨fun h => ⟨x.property, h⟩, fun h => h.2⟩
  have hJDim : finrank ℝ J = finrank ℝ I := by
    rw [hJ]
    exact (Submodule.comapSubtypeEquivOfLe (show I ≤ minus A from inf_le_left)).finrank_eq
  change finrank ℝ (minus A ⧸ J) = 1
  have hquot := J.finrank_quotient_add_finrank
  rw [hJDim] at hquot
  change finrank ℝ (minus A) + finrank ℝ (minus B) ≤
    finrank ℝ (A - B).range + 2 * finrank ℝ I at hdim
  omega

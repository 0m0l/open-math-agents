import OMAStatements.S_mo_88698

open OMA.S_mo_88698
open scoped BigOperators NNReal

namespace OMA.P_mo_88698

variable {J V X : Type*} [AddCommGroup V] [Module ℝ V]

private theorem extreme_iff_rigid
    (row : J → V →ₗ[ℝ] ℝ) (bound : J → ℝ) (u : V)
    (hu : u ∈ feasible row bound) :
    u ∈ Set.extremePoints ℝ (feasible row bound) ↔
      ∀ w : V, (∀ j, |row j w| ≤ bound j - row j u) → w = 0 := by
  constructor
  · intro he w hw
    have hp : u + w ∈ feasible row bound := by
      intro j
      rw [map_add]
      linarith [(abs_le.mp (hw j)).2]
    have hm : u - w ∈ feasible row bound := by
      intro j
      rw [map_sub]
      linarith [(abs_le.mp (hw j)).1]
    have hs : u ∈ openSegment ℝ (u + w) (u - w) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      module
    have heq := (mem_extremePoints_iff_left.mp he).2 (u + w) hp (u - w) hm hs
    exact add_left_cancel (show u + w = u + 0 by simpa using heq)
  · intro hrigid
    refine mem_extremePoints_iff_left.mpr ⟨hu, ?_⟩
    rintro v hv w hw ⟨a, b, ha, hb, hab, heq⟩
    let t := min a b
    have ht : 0 < t := lt_min ha hb
    have hta : t ≤ a := min_le_left _ _
    have htb : t ≤ b := min_le_right _ _
    have hzero : t • (v - w) = 0 := by
      apply hrigid
      intro j
      have hV : row j v ≤ bound j := hv j
      have hW : row j w ≤ bound j := hw j
      have hmap : row j u = a * row j v + b * row j w := by
        rw [← heq, map_add, map_smul, map_smul]
        rfl
      have hsum := congrArg (fun x : ℝ => x * bound j) hab
      rw [map_smul, map_sub, smul_eq_mul, abs_le]
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr hta) (sub_nonneg.mpr hV),
          mul_nonneg (add_nonneg hb.le ht.le) (sub_nonneg.mpr hW), hsum]
      · nlinarith [mul_nonneg (add_nonneg ha.le ht.le) (sub_nonneg.mpr hV),
          mul_nonneg (sub_nonneg.mpr htb) (sub_nonneg.mpr hW), hsum]
    have hvw : v = w := sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left ht.ne')
    calc
      v = (a + b) • v := by rw [hab, one_smul]
      _ = a • v + b • w := by rw [← hvw, add_smul]
      _ = u := heq

private theorem closure_nonneg {n : ℕ} {S : Set (Record n)}
    (f : Record n →L[ℝ] ℝ) (hf : ∀ p ∈ S, 0 ≤ f p)
    (p : Record n) (hp : p ∈ closure (PointedCone.hull ℝ S : Set (Record n))) :
    0 ≤ f p := by
  refine (closure_minimal ?_ (isClosed_le continuous_const f.continuous)) hp
  intro q hq
  change q ∈ Submodule.span ℝ≥0 S at hq
  change 0 ≤ f q
  induction hq using Submodule.span_induction with
  | mem x hx => exact hf x hx
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using add_nonneg hx hy
  | smul a x _ hx =>
    change 0 ≤ f ((a : ℝ) • x)
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg a.property hx

private theorem separating_nonneg {n : ℕ} {S : Set (Record n)} {p : Record n}
    (hp : p ∉ closure (PointedCone.hull ℝ S : Set (Record n))) :
    ∃ f : Record n →L[ℝ] ℝ, f p < 0 ∧ ∀ q ∈ S, 0 ≤ f q := by
  let K := PointedCone.hull ℝ S
  obtain ⟨f, α, hfp, hsep⟩ :=
    geometric_hahn_banach_point_closed K.convex.closure isClosed_closure hp
  have hα : α < 0 := by simpa using hsep 0 (subset_closure (zero_mem K))
  refine ⟨f, hfp.trans hα, fun q hq => ?_⟩
  by_contra! hneg
  let r : ℝ≥0 := ⟨(α - 1) / f q, div_nonneg_of_nonpos (by linarith) hneg.le⟩
  have hqK : q ∈ K := Submodule.subset_span hq
  have hbound := hsep (r • q) (subset_closure (Submodule.smul_mem K r hqK))
  have hvalue : f (r • q) = α - 1 := by
    change f ((r : ℝ) • q) = _
    rw [map_smul, smul_eq_mul]
    exact div_mul_cancel₀ _ hneg.ne
  linarith

private theorem record_linear {n : ℕ} (f : Record n →L[ℝ] ℝ) (p : Record n) :
    f p = (∑ i, f (Pi.single i 1, 0) * p.1 i) + p.2 * f (0, 1) := by
  classical
  have heq : p = (∑ i, p.1 i • (Pi.single i (1 : ℝ), (0 : ℝ))) + p.2 • (0, 1) := by
    apply Prod.ext
    · ext j
      simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  conv_lhs => rw [heq]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]
  simp only [mul_comm]

private theorem certificates_iff_rigid (row : J → V →ₗ[ℝ] ℝ)
    (slack : J → ℝ) (hs : ∀ j, 0 ≤ slack j) (ev : X → V →ₗ[ℝ] ℝ)
    (hsep : ∀ w, (∀ x, ev x w = 0) → w = 0) :
    (∀ (x : X) (n : ℕ) (tests : Fin n → V),
      ((fun i => ev x (tests i)), 0) ∈
        closure (PointedCone.hull ℝ (records row slack tests) : Set (Record n))) ↔
      ∀ w : V, (∀ j, |row j w| ≤ slack j) → w = 0 := by
  classical
  constructor
  · intro hc w hw
    apply hsep
    intro x
    have hsign (s : ℝ) (hsign : s = 1 ∨ s = -1) : 0 ≤ -(s * ev x w) := by
      let f : Record 1 →L[ℝ] ℝ :=
        { toFun := fun p => p.2 - s * p.1 0
          map_add' := by
            intro p q
            change p.2 + q.2 - s * (p.1 0 + q.1 0) = _
            change _ = (p.2 - s * p.1 0) + (q.2 - s * q.1 0)
            ring
          map_smul' := by
            intro c p
            change c * p.2 - s * (c * p.1 0) = c * (p.2 - s * p.1 0)
            ring
          cont := continuous_snd.sub (continuous_const.mul ((continuous_apply 0).comp continuous_fst)) }
      have hp : ∀ p ∈ records row slack (fun _ : Fin 1 => w), 0 ≤ f p := by
        intro p hp
        rcases Set.mem_insert_iff.mp hp with rfl | ⟨j, heq | heq⟩
        · change 0 ≤ 1 - s * 0
          simp
        · subst p
          change 0 ≤ slack j - s * row j w
          rcases hsign with rfl | rfl <;>
            linarith [(abs_le.mp (hw j)).1, (abs_le.mp (hw j)).2]
        · subst p
          change 0 ≤ slack j - s * (-row j w)
          rcases hsign with rfl | rfl <;>
            linarith [(abs_le.mp (hw j)).1, (abs_le.mp (hw j)).2]
      simpa only [f, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        zero_sub] using closure_nonneg f hp _ (hc x 1 (fun _ => w))
    linarith [hsign 1 (Or.inl rfl), hsign (-1) (Or.inr rfl)]
  · intro hrigid x n tests
    by_contra hfail
    obtain ⟨f, hf, hn⟩ := separating_nonneg hfail
    let cost : ℝ := f (0, 1)
    let w : V := ∑ i, f (Pi.single i 1, 0) • tests i
    have hcost : 0 ≤ cost := hn _ (Set.mem_insert _ _)
    have hrow (j : J) : row j w = ∑ i, f (Pi.single i 1, 0) * row j (tests i) := by
      simp [w, map_sum, map_smul, smul_eq_mul]
    have hev : f ((fun i => ev x (tests i)), 0) = ev x w := by
      rw [record_linear]
      simp [w, map_sum, map_smul, smul_eq_mul]
    have hbound (j : J) : |row j w| ≤ cost * slack j := by
      have hpos := hn ((fun i => row j (tests i)), slack j)
        (Set.mem_insert_of_mem _ ⟨j, Or.inl rfl⟩)
      have hneg := hn ((fun i => -row j (tests i)), slack j)
        (Set.mem_insert_of_mem _ ⟨j, Or.inr rfl⟩)
      rw [record_linear] at hpos hneg
      change 0 ≤ (∑ i, f (Pi.single i 1, 0) * row j (tests i)) + slack j * cost at hpos
      change 0 ≤ (∑ i, f (Pi.single i 1, 0) * -row j (tests i)) + slack j * cost at hneg
      simp only [mul_neg, Finset.sum_neg_distrib, ← hrow j] at hpos hneg
      rw [abs_le]
      constructor <;> linarith [mul_comm (slack j) cost]
    have hcostAdd : 0 < cost + 1 := by linarith
    let c : ℝ := (cost + 1)⁻¹
    have hc : 0 < c := inv_pos.mpr hcostAdd
    have hzero : c • w = 0 := by
      apply hrigid
      intro j
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos hc]
      calc
        c * |row j w| ≤ c * (cost * slack j) := mul_le_mul_of_nonneg_left (hbound j) hc.le
        _ ≤ c * ((cost + 1) * slack j) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith) (hs j)) hc.le
        _ = slack j := by
          rw [← mul_assoc, show c * (cost + 1) = 1 from inv_mul_cancel₀ hcostAdd.ne', one_mul]
    have hw : w = 0 := (smul_eq_zero.mp hzero).resolve_left hc.ne'
    rw [hev, hw, map_zero] at hf
    exact (lt_irrefl _ hf)

end OMA.P_mo_88698

theorem OMA.solution : type_of% @OMA.S_mo_88698.main := by
  intro d m Ω hopen horigin a b u row bound hu
  rw [OMA.P_mo_88698.extreme_iff_rigid row bound u hu]
  symm
  apply OMA.P_mo_88698.certificates_iff_rigid row (fun j => bound j - row j u)
  · exact fun j => sub_nonneg.mpr (hu j)
  · intro w hw
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ Ω
    · exact hw ⟨x, hx⟩
    · exact w.property.2.1 x hx

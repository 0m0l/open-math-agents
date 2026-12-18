import OMAStatements.S_mo_510489
import Mathlib

-- Credit: @bigdegenenergy

open Set
open scoped BigOperators

namespace OMA.R_mo_510489_R2

open OMA.S_mo_510489 (Plane Curve IsPath IsCrosscut remainder LengthLE ComponentsQuasiconvex)

/-- The L-shaped case has a single straight cut and constant one. -/
def H1 : Prop :=
  ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d →
    let U : Set Plane := {p | -a < p 0 ∧ p 0 < b ∧ -c < p 1 ∧ p 1 < d ∧
      (p 0 < 0 ∨ p 1 < 0)}
    ∃ γ : Curve, IsCrosscut U γ ∧
      γ '' Ioo 0 1 = {p | p 0 = 0 ∧ -c < p 1 ∧ p 1 < 0} ∧
      IsOpen (remainder U {γ}) ∧ ComponentsQuasiconvex (remainder U {γ}) 1

/-- A uniform constant on simply connected open domains outside the L-shaped family. -/
def H2 : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ U : Set Plane, IsOpen U → OMA.S_mo_510489.IsSimplyConnected U →
    (¬ ∃ a b c d : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      U = {p | -a < p 0 ∧ p 0 < b ∧ -c < p 1 ∧ p 1 < d ∧
        (p 0 < 0 ∨ p 1 < 0)}) →
    ∃ cuts : Set Curve, cuts.Countable ∧
      (∀ γ ∈ cuts, IsCrosscut U γ) ∧
      (∀ γ ∈ cuts, ∀ η ∈ cuts, γ ≠ η →
        Disjoint (γ '' Ioo 0 1) (η '' Ioo 0 1)) ∧
      IsOpen (remainder U cuts) ∧ ComponentsQuasiconvex (remainder U cuts) C

theorem enlarge {V : Set Plane} {A B : ℝ} (hAB : A ≤ B)
    (h : ComponentsQuasiconvex V A) : ComponentsQuasiconvex V B := by
  intro x hx y hy hxy ε hε
  obtain ⟨γ, hp, hl⟩ := h x hx y hy hxy ε hε
  refine ⟨γ, hp, ?_⟩
  intro n t ht h₀ h₁
  exact (hl n t ht h₀ h₁).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right hAB dist_nonneg) ε)

private theorem affine_length (x y : Plane) :
    LengthLE (fun t : ℝ => x + t • (y - x)) (dist x y) := by
  intro n t ht h₀ h₁
  have step (i : Fin n) :
      dist (x + t i.castSucc • (y - x)) (x + t i.succ • (y - x)) =
        (t i.succ - t i.castSucc) * dist x y := by
    rw [dist_comm, dist_eq_norm]
    rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (ht.monotone (Fin.castSucc_le_succ i))), dist_comm,
      dist_eq_norm]
  simp only [step, ← Finset.sum_mul]
  have telescoping (m : ℕ) (f : Fin (m+1) → ℝ) :
      (∑ i : Fin m, (f i.succ - f i.castSucc)) = f (Fin.last m) - f 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      trans (f (Fin.last m).castSucc - f (0 : Fin (m+1)).castSucc) +
        (f (Fin.last m).succ - f (Fin.last m).castSucc)
      · congr 1
        simpa only [Function.comp_apply, Fin.succ_castSucc] using ih (f ∘ Fin.castSucc)
      · simp only [Fin.castSucc_zero, Fin.succ_last, sub_add_sub_cancel']
  rw [telescoping, h₀, h₁, sub_zero, one_mul]

/-- The split is witnessed by the vertical segment from `(0,-c)` to `(0,0)`. -/
theorem l_shape : H1 := by
  intro a b c d ha hb hc hd U
  let v : Plane := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (0 : ℝ) else 1)
  let γ : Curve := fun t => (c * t - c) • v
  have g0 (t : ℝ) : γ t 0 = 0 := by simp [γ, v]
  have g1 (t : ℝ) : γ t 1 = c * t - c := by simp [γ, v]
  have gc : Continuous γ := (continuous_const.mul continuous_id |>.sub continuous_const).smul
    continuous_const
  have gU : MapsTo γ (Ioo 0 1) U := by
    intro t ht
    change 0 < t ∧ t < 1 at ht
    change -a < γ t 0 ∧ γ t 0 < b ∧ -c < γ t 1 ∧ γ t 1 < d ∧
      (γ t 0 < 0 ∨ γ t 1 < 0)
    rw [g0, g1]
    have ht₀ := mul_pos hc ht.1
    have ht₁ := mul_lt_mul_of_pos_left ht.2 hc
    exact ⟨by linarith, hb, by linarith, by linarith, Or.inr (by linarith)⟩
  have gCl : MapsTo γ (Icc 0 1) (closure U) := by
    rw [← closure_Ioo (show (0 : ℝ) ≠ 1 by norm_num)]
    exact gU.closure gc
  have gimage : γ '' Ioo 0 1 = {p | p 0 = 0 ∧ -c < p 1 ∧ p 1 < 0} := by
    ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨g0 t, (gU ht).2.2.1, ((gU ht).2.2.2.2).resolve_left
        (by rw [g0]; exact lt_irrefl _)⟩
    · rintro ⟨h₀, hlo, hhi⟩
      let t : ℝ := (p 1 + c) / c
      refine ⟨t, ⟨div_pos (by linarith) hc, (div_lt_one hc).mpr (by linarith)⟩, ?_⟩
      apply PiLp.ext
      intro i
      fin_cases i
      · exact (g0 t).trans h₀.symm
      · change γ t 1 = p 1
        rw [g1]
        have he : t * c = p 1 + c := div_mul_cancel₀ _ hc.ne'
        linarith
  have gcut : IsCrosscut U γ := by
    refine ⟨gc.continuousOn, ?_, ?_, ?_, gU⟩
    · intro s _ t _ h
      have he := congrArg (fun p : Plane => p 1) h
      change γ s 1 = γ t 1 at he
      rw [g1, g1] at he
      exact mul_left_cancel₀ hc.ne' (by linarith)
    · refine ⟨gCl (by simp), ?_⟩
      intro h
      have hh := interior_subset h
      have hh' : -c < γ 0 1 := hh.2.2.1
      rw [g1, mul_zero, zero_sub] at hh'
      exact (lt_irrefl _) hh'
    · refine ⟨gCl (by simp), ?_⟩
      intro h
      have hh : γ 1 0 < 0 ∨ γ 1 1 < 0 := (interior_subset h).2.2.2.2
      simpa [g0, g1] using hh
  let L : Set Plane := {p | -a < p 0 ∧ p 0 < 0 ∧ -c < p 1 ∧ p 1 < d}
  let R : Set Plane := {p | 0 < p 0 ∧ p 0 < b ∧ -c < p 1 ∧ p 1 < 0}
  have split : remainder U {γ} = L ∪ R := by
    have hrem : remainder U {γ} = U \ γ '' Ioo 0 1 := by simp [remainder]
    rw [hrem, gimage]
    ext p
    change ((-a < p 0 ∧ p 0 < b ∧ -c < p 1 ∧ p 1 < d ∧
      (p 0 < 0 ∨ p 1 < 0)) ∧ ¬ (p 0 = 0 ∧ -c < p 1 ∧ p 1 < 0)) ↔
      (-a < p 0 ∧ p 0 < 0 ∧ -c < p 1 ∧ p 1 < d) ∨
      (0 < p 0 ∧ p 0 < b ∧ -c < p 1 ∧ p 1 < 0)
    constructor
    · rintro ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, h₆⟩
      rcases lt_trichotomy (p 0) 0 with h | h | h
      · exact Or.inl ⟨h₁, h, h₃, h₄⟩
      · have hneg : p 1 < 0 := h₅.resolve_left (by rw [h]; exact lt_irrefl _)
        exact (h₆ ⟨h, h₃, hneg⟩).elim
      · exact Or.inr ⟨h, h₂, h₃, h₅.resolve_left (not_lt_of_ge h.le)⟩
    · rintro (⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩)
      · exact ⟨⟨h₁, h₂.trans hb, h₃, h₄, Or.inl h₂⟩, fun he => h₂.ne he.1⟩
      · exact ⟨⟨(neg_neg_of_pos ha).trans h₁, h₂, h₃, h₄.trans hd, Or.inr h₄⟩,
          fun he => h₁.ne' he.1⟩
  have coord (i : Fin 2) : Continuous (fun p : Plane => p i) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i
  have boxOpen (l r s u : ℝ) :
      IsOpen {p : Plane | l < p 0 ∧ p 0 < r ∧ s < p 1 ∧ p 1 < u} :=
    (isOpen_lt continuous_const (coord 0)).inter ((isOpen_lt (coord 0) continuous_const).inter
      ((isOpen_lt continuous_const (coord 1)).inter (isOpen_lt (coord 1) continuous_const)))
  refine ⟨γ, gcut, gimage, ?_, ?_⟩
  · rw [split]
    exact (boxOpen _ _ _ _).union (boxOpen _ _ _ _)
  · rw [split]
    intro x hx y hy hxy ε hε
    have noZero {p : Plane} (hp : p ∈ L ∪ R) : p 0 ≠ 0 := by
      rcases hp with hp | hp
      · exact ne_of_lt hp.2.1
      · exact ne_of_gt hp.1
    have noCross {x y : Plane} (hx : x 0 < 0) (hy : 0 < y 0)
        (hp : ∃ f : Curve, IsPath (L ∪ R) x y f) : False := by
      obtain ⟨f, hf, hm, hfx, hfy⟩ := hp
      have hcont : ContinuousOn (fun t => f t 0) (Icc 0 1) := (coord 0).comp_continuousOn hf
      obtain ⟨t, ht, hz⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont
        (show (0 : ℝ) ∈ Icc (f 0 0) (f 1 0) by rw [hfx, hfy]; exact ⟨hx.le, hy.le⟩)
      exact noZero (hm ht) hz
    have inBox (l r s u : ℝ) {x y : Plane}
        (hx : l < x 0 ∧ x 0 < r ∧ s < x 1 ∧ x 1 < u)
        (hy : l < y 0 ∧ y 0 < r ∧ s < y 1 ∧ y 1 < u)
        {t : ℝ} (ht : t ∈ Icc 0 1) :
        let p := x + t • (y - x)
        l < p 0 ∧ p 0 < r ∧ s < p 1 ∧ p 1 < u := by
      have blend {l r x y : ℝ} (hx₁ : l < x) (hx₂ : x < r)
          (hy₁ : l < y) (hy₂ : y < r) : l < x + t * (y - x) ∧ x + t * (y - x) < r := by
        rcases eq_or_lt_of_le ht.1 with h | h
        · simpa [← h] using And.intro hx₁ hx₂
        · have hnn : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
          have h₁ := mul_nonneg hnn (sub_nonneg.mpr hx₁.le)
          have h₂ := mul_nonneg hnn (sub_nonneg.mpr hx₂.le)
          have h₃ := mul_pos h (sub_pos.mpr hy₁)
          have h₄ := mul_pos h (sub_pos.mpr hy₂)
          constructor <;> nlinarith only [h₁, h₂, h₃, h₄]
      have h₀ := blend hx.1 hx.2.1 hy.1 hy.2.1
      have h₁ := blend hx.2.2.1 hx.2.2.2 hy.2.2.1 hy.2.2.2
      exact ⟨h₀.1, h₀.2, h₁.1, h₁.2⟩
    have hs : MapsTo (fun t : ℝ => x + t • (y - x)) (Icc 0 1) (L ∪ R) := by
      intro t ht
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact Or.inl (inBox _ _ _ _ hx hy ht)
      · exact (noCross hx.2.1 hy.1 hxy).elim
      · exfalso
        apply noCross hy.2.1 hx.1
        obtain ⟨f, hf, hm, hfx, hfy⟩ := hxy
        have ht' : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := by
          intro t ht
          exact ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
        exact ⟨fun t => f (1 - t), hf.comp (continuous_const.sub continuous_id).continuousOn ht',
          hm.comp ht', by simpa using hfy, by simpa using hfx⟩
      · exact Or.inr (inBox _ _ _ _ hx hy ht)
    refine ⟨fun t => x + t • (y - x), ⟨?_, hs, by simp, by simp⟩, ?_⟩
    · exact (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    · intro n t ht h₀ h₁
      apply (affine_length x y n t ht h₀ h₁).trans
      rw [one_mul]
      exact le_add_of_nonneg_right hε.le

theorem main : H1 → H2 → type_of% @OMA.S_mo_510489.main := by
  intro hL hOther
  obtain ⟨C, hC, hOther⟩ := hOther
  refine ⟨C, hC, ?_⟩
  intro U hU hsc
  by_cases h : ∃ a b c d : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      U = {p | -a < p 0 ∧ p 0 < b ∧ -c < p 1 ∧ p 1 < d ∧
        (p 0 < 0 ∨ p 1 < 0)}
  · obtain ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩ := h
    obtain ⟨γ, hγ, _, ho, hq⟩ := hL a b c d ha hb hc hd
    refine ⟨{γ}, countable_singleton γ, ?_, ?_, ho, enlarge hC hq⟩
    · simpa using hγ
    · intro f hf g hg hfg
      rw [mem_singleton_iff] at hf hg
      exact (hfg (hf.trans hg.symm)).elim
  · exact hOther U hU hsc h

end OMA.R_mo_510489_R2

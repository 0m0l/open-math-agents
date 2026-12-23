import OMAStatements.S_mo_339252

open OMA.S_mo_339252

namespace OMA.P_mo_339252

open AlgebraicTopology CategoryTheory Limits Topology Metric Set Function MeasureTheory

universe u

-- ============================================================
-- Part 1: The square X = ULift (closedBall (0 : Fin 2 → ℝ) 1)
-- ============================================================

abbrev Sq : Type := Metric.closedBall (0 : Fin 2 → ℝ) 1

abbrev XSp : Type u := ULift.{u} Sq

lemma mem_sq_iff {x : Fin 2 → ℝ} :
    x ∈ Metric.closedBall (0 : Fin 2 → ℝ) 1 ↔ |x 0| ≤ 1 ∧ |x 1| ≤ 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
  simp [Fin.forall_fin_two, Real.norm_eq_abs]

lemma mem_ball_fin2_iff {x : Fin 2 → ℝ} :
    x ∈ Metric.ball (0 : Fin 2 → ℝ) 1 ↔ |x 0| < 1 ∧ |x 1| < 1 := by
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by norm_num)]
  simp [Fin.forall_fin_two, Real.norm_eq_abs]

lemma mem_sphere_fin2_iff {x : Fin 2 → ℝ} :
    x ∈ Metric.sphere (0 : Fin 2 → ℝ) 1 ↔
      (|x 0| ≤ 1 ∧ |x 1| ≤ 1) ∧ (|x 0| = 1 ∨ |x 1| = 1) := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hnorm : ‖x‖ = max |x 0| |x 1| := by
    rw [Pi.norm_def]
    simp [Fin.univ_succ, Real.norm_eq_abs]
  rw [hnorm]
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · linarith [le_max_left |x 0| |x 1|]
    · linarith [le_max_right |x 0| |x 1|]
    · rcases max_choice |x 0| |x 1| with h0 | h1
      · left; linarith
      · right; linarith
  · rintro ⟨⟨h0, h1⟩, h0' | h1'⟩
    · exact max_eq_left (h1.trans h0'.symm.le) |>.trans h0'
    · exact max_eq_right (h0.trans h1'.symm.le) |>.trans h1'

lemma mem_ball_fin1_iff {x : Fin 1 → ℝ} :
    x ∈ Metric.ball (0 : Fin 1 → ℝ) 1 ↔ |x 0| < 1 := by
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by norm_num)]
  simp [Real.norm_eq_abs]

lemma mem_closedBall_fin1_iff {x : Fin 1 → ℝ} :
    x ∈ Metric.closedBall (0 : Fin 1 → ℝ) 1 ↔ |x 0| ≤ 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
  simp [Real.norm_eq_abs]

lemma mem_sphere_fin1_iff {x : Fin 1 → ℝ} :
    x ∈ Metric.sphere (0 : Fin 1 → ℝ) 1 ↔ |x 0| = 1 := by
  rw [Metric.mem_sphere, dist_zero_right, Pi.norm_def]
  simp [Real.norm_eq_abs]

def clamp1 (t : ℝ) : ℝ := max (-1) (min 1 t)

lemma abs_clamp1_le_one (t : ℝ) : |clamp1 t| ≤ 1 := by
  rw [clamp1, abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

lemma clamp1_eq_self {t : ℝ} (ht : |t| ≤ 1) : clamp1 t = t := by
  rw [abs_le] at ht
  rw [clamp1, min_eq_right ht.2, max_eq_right ht.1]

lemma clamp1_sign (b : Bool) : clamp1 (if b then 1 else -1) = if b then 1 else -1 := by
  apply clamp1_eq_self
  cases b <;> norm_num

lemma sign_abs (b : Bool) : |(if b then (1 : ℝ) else -1)| = 1 := by
  cases b <;> norm_num

lemma sign_inj (a b : Bool) (h : (if a then (1 : ℝ) else -1) = if b then 1 else -1) : a = b := by
  cases a <;> cases b <;> first | rfl | (exfalso; norm_num at h)

lemma continuous_clamp1 : Continuous clamp1 :=
  continuous_const.max (continuous_const.min continuous_id)

def mkSq (u v : ℝ) : Sq :=
  ⟨![clamp1 u, clamp1 v], mem_sq_iff.mpr ⟨abs_clamp1_le_one u, abs_clamp1_le_one v⟩⟩

lemma continuous_mkSq : Continuous (fun p : ℝ × ℝ => mkSq p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_clamp1.comp continuous_fst
  · exact continuous_clamp1.comp continuous_snd

def cornerVal (a b : Bool) : XSp.{u} :=
  ULift.up (mkSq (if a then 1 else -1) (if b then 1 else -1))

def cell0Map (a b : Bool) : PartialEquiv (Fin 0 → ℝ) XSp.{u} where
  toFun _ := cornerVal a b
  invFun _ := Fin.elim0
  source := Metric.ball 0 1
  target := {cornerVal a b}
  map_source' _ _ := rfl
  map_target' _ _ := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by norm_num)]
    intro i; exact i.elim0
  left_inv' x _ := by ext i; exact i.elim0
  right_inv' _ hx := hx.symm

def edgeToFun (axis side : Bool) (t : Fin 1 → ℝ) : XSp.{u} :=
  if axis then
    ULift.up (mkSq (if side then 1 else -1) (t 0))
  else
    ULift.up (mkSq (t 0) (if side then 1 else -1))

def edgeInvFun (axis : Bool) (x : XSp.{u}) : Fin 1 → ℝ :=
  fun _ => if axis then x.down.1 1 else x.down.1 0

def edgeTarget (axis side : Bool) : Set XSp.{u} :=
  if axis then
    {x | x.down.1 0 = (if side then 1 else -1) ∧ |x.down.1 1| < 1}
  else
    {x | x.down.1 1 = (if side then 1 else -1) ∧ |x.down.1 0| < 1}

def cell1Map (axis side : Bool) : PartialEquiv (Fin 1 → ℝ) XSp.{u} where
  toFun := edgeToFun axis side
  invFun := edgeInvFun axis
  source := Metric.ball 0 1
  target := edgeTarget axis side
  map_source' t ht := by
    rw [mem_ball_fin1_iff] at ht
    have hc : clamp1 (t 0) = t 0 := clamp1_eq_self ht.le
    have h : clamp1 (if side then (1 : ℝ) else -1) = (if side then 1 else -1) ∧
        |clamp1 (t 0)| < 1 := ⟨clamp1_sign side, by rw [hc]; exact ht⟩
    cases axis
    · exact h
    · exact h
  map_target' x hx := by
    rw [mem_ball_fin1_iff]
    cases axis
    · have h : x.down.1 1 = (if side then 1 else -1) ∧ |x.down.1 0| < 1 := hx
      exact h.2
    · have h : x.down.1 0 = (if side then 1 else -1) ∧ |x.down.1 1| < 1 := hx
      exact h.2
  left_inv' t ht := by
    rw [mem_ball_fin1_iff] at ht
    have hc : clamp1 (t 0) = t 0 := clamp1_eq_self ht.le
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    cases axis
    · exact hc
    · exact hc
  right_inv' x hx := by
    rcases x with ⟨⟨x, hxm⟩⟩
    have hxm' := mem_sq_iff.mp hxm
    apply ULift.ext
    apply Subtype.ext
    funext i
    cases axis
    · have h : x 1 = (if side then 1 else -1) ∧ |x 0| < 1 := hx
      fin_cases i
      · exact clamp1_eq_self hxm'.1
      · exact (clamp1_sign side).trans h.1.symm
    · have h : x 0 = (if side then 1 else -1) ∧ |x 1| < 1 := hx
      fin_cases i
      · exact (clamp1_sign side).trans h.1.symm
      · exact clamp1_eq_self hxm'.2

def cell2Map : PartialEquiv (Fin 2 → ℝ) XSp.{u} where
  toFun x := ULift.up (mkSq (x 0) (x 1))
  invFun x := x.down.1
  source := Metric.ball 0 1
  target := {x | x.down.1 ∈ Metric.ball (0 : Fin 2 → ℝ) 1}
  map_source' x hx := by
    have hx' := mem_ball_fin2_iff.mp hx
    have e0 : clamp1 (x 0) = x 0 := clamp1_eq_self hx'.1.le
    have e1 : clamp1 (x 1) = x 1 := clamp1_eq_self hx'.2.le
    have h : |clamp1 (x 0)| < 1 ∧ |clamp1 (x 1)| < 1 := by rw [e0, e1]; exact hx'
    exact mem_ball_fin2_iff.mpr h
  map_target' _ hx := hx
  left_inv' x hx := by
    have hx' := mem_ball_fin2_iff.mp hx
    funext i
    fin_cases i
    · exact clamp1_eq_self hx'.1.le
    · exact clamp1_eq_self hx'.2.le
  right_inv' x hx := by
    rcases x with ⟨⟨x, hxm⟩⟩
    have hxm' := mem_sq_iff.mp hxm
    apply ULift.ext
    apply Subtype.ext
    funext i
    fin_cases i
    · exact clamp1_eq_self hxm'.1
    · exact clamp1_eq_self hxm'.2

lemma corner_coords (a b : Bool) (x : Fin 2 → ℝ) (hxm : x ∈ Metric.closedBall (0 : Fin 2 → ℝ) 1)
    (h : (ULift.up ⟨x, hxm⟩ : XSp.{u}) = cornerVal a b) :
    x 0 = (if a then 1 else -1) ∧ x 1 = (if b then 1 else -1) := by
  have h0 := congrArg (fun z : XSp.{u} => z.down.1 0) h
  have h1 := congrArg (fun z : XSp.{u} => z.down.1 1) h
  exact ⟨h0.trans (clamp1_sign a), h1.trans (clamp1_sign b)⟩

lemma edgeToFun_true (side b : Bool) (t : Fin 1 → ℝ) (h : t 0 = if b then 1 else -1) :
    edgeToFun.{u} true side t = cornerVal side b :=
  congrArg (fun r : ℝ => (ULift.up (mkSq (if side then 1 else -1) r) : XSp.{u})) h

lemma edgeToFun_false (side b : Bool) (t : Fin 1 → ℝ) (h : t 0 = if b then 1 else -1) :
    edgeToFun.{u} false side t = cornerVal b side :=
  congrArg (fun r : ℝ => (ULift.up (mkSq r (if side then 1 else -1)) : XSp.{u})) h

lemma exists_sign (r : ℝ) (h : r = 1 ∨ r = -1) : ∃ b : Bool, r = if b then 1 else -1 := by
  rcases h with h | h
  · exact ⟨true, h.trans (if_pos rfl).symm⟩
  · exact ⟨false, h.trans (if_neg Bool.false_ne_true).symm⟩

def sqCell : ℕ → Type u
  | 0 => ULift.{u} (Bool × Bool)
  | 1 => ULift.{u} (Bool × Bool)
  | 2 => ULift.{u} Unit
  | _ + 3 => PEmpty.{u + 1}

instance sqCellFintype : (n : ℕ) → Fintype (sqCell.{u} n)
  | 0 => inferInstanceAs (Fintype (ULift.{u} (Bool × Bool)))
  | 1 => inferInstanceAs (Fintype (ULift.{u} (Bool × Bool)))
  | 2 => inferInstanceAs (Fintype (ULift.{u} Unit))
  | _ + 3 => inferInstanceAs (Fintype PEmpty.{u + 1})

def sqMap : (n : ℕ) → sqCell.{u} n → PartialEquiv (Fin n → ℝ) XSp.{u}
  | 0, ⟨(a, b)⟩ => cell0Map a b
  | 1, ⟨(axis, side)⟩ => cell1Map axis side
  | 2, _ => cell2Map
  | _ + 3, i => PEmpty.elim i

lemma cell2Map_image_closedBall :
    cell2Map.{u} '' Metric.closedBall 0 1 = Set.univ := by
  apply Set.eq_univ_of_forall
  rintro ⟨⟨x, hx⟩⟩
  refine ⟨x, hx, ?_⟩
  have hx' := mem_sq_iff.mp hx
  apply ULift.ext
  apply Subtype.ext
  funext i
  fin_cases i
  · exact clamp1_eq_self hx'.1
  · exact clamp1_eq_self hx'.2

def sqCWComplex : CWComplex (Set.univ : Set XSp.{u}) where
  cell := sqCell.{u}
  map := sqMap.{u}
  source_eq n i := by
    match n, i with
    | 0, ⟨(_, _)⟩ => rfl
    | 1, ⟨(_, _)⟩ => rfl
    | 2, _ => rfl
    | _ + 3, i => exact PEmpty.elim i
  continuousOn n i := by
    match n, i with
    | 0, ⟨(_, _)⟩ => exact continuous_const.continuousOn
    | 1, ⟨(axis, side)⟩ =>
      have h0 : Continuous (fun t : Fin 1 → ℝ => t 0) := continuous_apply 0
      have hc : Continuous (fun _ : Fin 1 → ℝ => (if side then (1 : ℝ) else -1)) :=
        continuous_const
      cases axis
      · have hm := continuous_mkSq.comp (h0.prodMk hc)
        exact (continuous_uliftUp.comp hm).continuousOn
      · have hm := continuous_mkSq.comp (hc.prodMk h0)
        exact (continuous_uliftUp.comp hm).continuousOn
    | 2, _ =>
      have h0 : Continuous (fun t : Fin 2 → ℝ => t 0) := continuous_apply 0
      have h1 : Continuous (fun t : Fin 2 → ℝ => t 1) := continuous_apply 1
      have hm := continuous_mkSq.comp (h0.prodMk h1)
      exact (continuous_uliftUp.comp hm).continuousOn
    | _ + 3, i => exact PEmpty.elim i
  continuousOn_symm n i := by
    match n, i with
    | 0, ⟨(_, _)⟩ => exact continuous_const.continuousOn
    | 1, ⟨(axis, _)⟩ =>
      have hd0 : Continuous (fun x : XSp.{u} => x.down.1 0) :=
        (continuous_apply 0).comp (continuous_subtype_val.comp continuous_uliftDown)
      have hd1 : Continuous (fun x : XSp.{u} => x.down.1 1) :=
        (continuous_apply 1).comp (continuous_subtype_val.comp continuous_uliftDown)
      have e0 : Continuous (fun x : XSp.{u} => fun _ : Fin 1 => x.down.1 0) :=
        continuous_pi fun _ => hd0
      have e1 : Continuous (fun x : XSp.{u} => fun _ : Fin 1 => x.down.1 1) :=
        continuous_pi fun _ => hd1
      cases axis
      · exact e0.continuousOn
      · exact e1.continuousOn
    | 2, _ =>
      exact (continuous_subtype_val.comp continuous_uliftDown).continuousOn
    | _ + 3, i => exact PEmpty.elim i
  pairwiseDisjoint' := by
    rintro ⟨n₁, i₁⟩ _ ⟨n₂, i₂⟩ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨⟨x, hxm⟩⟩ hx₁ hx₂
    have hmem : ∀ (n : ℕ) (i : sqCell.{u} n),
        ULift.up ⟨x, hxm⟩ ∈ sqMap n i '' Metric.ball 0 1 →
        ULift.up ⟨x, hxm⟩ ∈ (sqMap n i).target := by
      intro n i ⟨t, ht, htx⟩
      rw [← htx]
      refine (sqMap n i).map_source ?_
      match n, i with
      | 0, ⟨(_, _)⟩ => exact ht
      | 1, ⟨(_, _)⟩ => exact ht
      | 2, _ => exact ht
      | _ + 3, i => exact PEmpty.elim i
    have ht₁ := hmem n₁ i₁ hx₁
    have ht₂ := hmem n₂ i₂ hx₂
    match n₁, i₁, n₂, i₂ with
    | 0, ⟨(a₁, b₁)⟩, 0, ⟨(a₂, b₂)⟩ =>
      have e₁ : (ULift.up ⟨x, hxm⟩ : XSp.{u}) = cornerVal a₁ b₁ := ht₁
      have e₂ : (ULift.up ⟨x, hxm⟩ : XSp.{u}) = cornerVal a₂ b₂ := ht₂
      obtain ⟨c0, c1⟩ := corner_coords _ _ _ _ e₁
      obtain ⟨d0, d1⟩ := corner_coords _ _ _ _ e₂
      have ha : a₁ = a₂ := sign_inj _ _ (c0.symm.trans d0)
      have hb : b₁ = b₂ := sign_inj _ _ (c1.symm.trans d1)
      subst ha
      subst hb
      exact hne rfl
    | 0, ⟨(a₁, b₁)⟩, 1, ⟨(ax, sd)⟩ =>
      have e₁ : (ULift.up ⟨x, hxm⟩ : XSp.{u}) = cornerVal a₁ b₁ := ht₁
      obtain ⟨c0, c1⟩ := corner_coords _ _ _ _ e₁
      cases ax
      · have h : x 1 = (if sd then 1 else -1) ∧ |x 0| < 1 := ht₂
        exact absurd h.2 (by rw [c0, sign_abs]; exact lt_irrefl 1)
      · have h : x 0 = (if sd then 1 else -1) ∧ |x 1| < 1 := ht₂
        exact absurd h.2 (by rw [c1, sign_abs]; exact lt_irrefl 1)
    | 1, ⟨(ax, sd)⟩, 0, ⟨(a₁, b₁)⟩ =>
      have e₂ : (ULift.up ⟨x, hxm⟩ : XSp.{u}) = cornerVal a₁ b₁ := ht₂
      obtain ⟨c0, c1⟩ := corner_coords _ _ _ _ e₂
      cases ax
      · have h : x 1 = (if sd then 1 else -1) ∧ |x 0| < 1 := ht₁
        exact absurd h.2 (by rw [c0, sign_abs]; exact lt_irrefl 1)
      · have h : x 0 = (if sd then 1 else -1) ∧ |x 1| < 1 := ht₁
        exact absurd h.2 (by rw [c1, sign_abs]; exact lt_irrefl 1)
    | 0, ⟨(a₁, b₁)⟩, 2, _ =>
      have e₁ : (ULift.up ⟨x, hxm⟩ : XSp.{u}) = cornerVal a₁ b₁ := ht₁
      obtain ⟨c0, c1⟩ := corner_coords _ _ _ _ e₁
      have h2 : x ∈ Metric.ball (0 : Fin 2 → ℝ) 1 := ht₂
      have h3 := mem_ball_fin2_iff.mp h2
      exact absurd h3.1 (by rw [c0, sign_abs]; exact lt_irrefl 1)
    | 2, _, 0, ⟨(a₁, b₁)⟩ =>
      have e₂ : (ULift.up ⟨x, hxm⟩ : XSp.{u}) = cornerVal a₁ b₁ := ht₂
      obtain ⟨c0, c1⟩ := corner_coords _ _ _ _ e₂
      have h2 : x ∈ Metric.ball (0 : Fin 2 → ℝ) 1 := ht₁
      have h3 := mem_ball_fin2_iff.mp h2
      exact absurd h3.1 (by rw [c0, sign_abs]; exact lt_irrefl 1)
    | 1, ⟨(ax₁, sd₁)⟩, 1, ⟨(ax₂, sd₂)⟩ =>
      cases ax₁ <;> cases ax₂
      · have h1 : x 1 = (if sd₁ then 1 else -1) ∧ |x 0| < 1 := ht₁
        have h2 : x 1 = (if sd₂ then 1 else -1) ∧ |x 0| < 1 := ht₂
        have hs : sd₁ = sd₂ := sign_inj _ _ (h1.1.symm.trans h2.1)
        subst hs
        exact hne rfl
      · have h1 : x 1 = (if sd₁ then 1 else -1) ∧ |x 0| < 1 := ht₁
        have h2 : x 0 = (if sd₂ then 1 else -1) ∧ |x 1| < 1 := ht₂
        exact absurd h1.2 (by rw [h2.1, sign_abs]; exact lt_irrefl 1)
      · have h1 : x 0 = (if sd₁ then 1 else -1) ∧ |x 1| < 1 := ht₁
        have h2 : x 1 = (if sd₂ then 1 else -1) ∧ |x 0| < 1 := ht₂
        exact absurd h2.2 (by rw [h1.1, sign_abs]; exact lt_irrefl 1)
      · have h1 : x 0 = (if sd₁ then 1 else -1) ∧ |x 1| < 1 := ht₁
        have h2 : x 0 = (if sd₂ then 1 else -1) ∧ |x 1| < 1 := ht₂
        have hs : sd₁ = sd₂ := sign_inj _ _ (h1.1.symm.trans h2.1)
        subst hs
        exact hne rfl
    | 1, ⟨(ax, sd)⟩, 2, _ =>
      have h2 : x ∈ Metric.ball (0 : Fin 2 → ℝ) 1 := ht₂
      have h3 := mem_ball_fin2_iff.mp h2
      cases ax
      · have h1 : x 1 = (if sd then 1 else -1) ∧ |x 0| < 1 := ht₁
        exact absurd h3.2 (by rw [h1.1, sign_abs]; exact lt_irrefl 1)
      · have h1 : x 0 = (if sd then 1 else -1) ∧ |x 1| < 1 := ht₁
        exact absurd h3.1 (by rw [h1.1, sign_abs]; exact lt_irrefl 1)
    | 2, _, 1, ⟨(ax, sd)⟩ =>
      have h2 : x ∈ Metric.ball (0 : Fin 2 → ℝ) 1 := ht₁
      have h3 := mem_ball_fin2_iff.mp h2
      cases ax
      · have h1 : x 1 = (if sd then 1 else -1) ∧ |x 0| < 1 := ht₂
        exact absurd h3.2 (by rw [h1.1, sign_abs]; exact lt_irrefl 1)
      · have h1 : x 0 = (if sd then 1 else -1) ∧ |x 1| < 1 := ht₂
        exact absurd h3.1 (by rw [h1.1, sign_abs]; exact lt_irrefl 1)
    | 2, ⟨()⟩, 2, ⟨()⟩ => exact hne rfl
    | _ + 3, i, _, _ => exact PEmpty.elim i
    | _, _, _ + 3, i => exact PEmpty.elim i
  mapsTo' n i := by
    refine ⟨fun m => Finset.univ, ?_⟩
    match n, i with
    | 0, _ =>
      intro x hx
      exfalso
      have hx0 : x = 0 := Subsingleton.elim _ _
      rw [Metric.mem_sphere, dist_zero_right, hx0, norm_zero] at hx
      exact zero_ne_one hx
    | 1, ⟨(axis, side)⟩ =>
      intro t ht
      rw [mem_sphere_fin1_iff, abs_eq (by norm_num)] at ht
      obtain ⟨b, hb⟩ := exists_sign _ ht
      cases axis
      · exact Set.mem_iUnion₂.2 ⟨0, Nat.zero_lt_one, Set.mem_iUnion₂.2
          ⟨ULift.up (b, side), Finset.mem_univ _,
            ⟨0, Metric.mem_closedBall_self zero_le_one, (edgeToFun_false side b t hb).symm⟩⟩⟩
      · exact Set.mem_iUnion₂.2 ⟨0, Nat.zero_lt_one, Set.mem_iUnion₂.2
          ⟨ULift.up (side, b), Finset.mem_univ _,
            ⟨0, Metric.mem_closedBall_self zero_le_one, (edgeToFun_true side b t hb).symm⟩⟩⟩
    | 2, _ =>
      intro x hx
      rw [mem_sphere_fin2_iff] at hx
      rcases hx with ⟨⟨h0, h1⟩, h0eq | h1eq⟩
      · rw [abs_eq (by norm_num)] at h0eq
        obtain ⟨b, hb⟩ := exists_sign _ h0eq
        exact Set.mem_iUnion₂.2 ⟨1, Nat.one_lt_two, Set.mem_iUnion₂.2
          ⟨ULift.up (true, b), Finset.mem_univ _,
            ⟨fun _ => x 1, mem_closedBall_fin1_iff.mpr h1,
              congrArg (fun r : ℝ => (ULift.up (mkSq r (x 1)) : XSp.{u})) hb.symm⟩⟩⟩
      · rw [abs_eq (by norm_num)] at h1eq
        obtain ⟨b, hb⟩ := exists_sign _ h1eq
        exact Set.mem_iUnion₂.2 ⟨1, Nat.one_lt_two, Set.mem_iUnion₂.2
          ⟨ULift.up (false, b), Finset.mem_univ _,
            ⟨fun _ => x 0, mem_closedBall_fin1_iff.mpr h0,
              congrArg (fun r : ℝ => (ULift.up (mkSq (x 0) r) : XSp.{u})) hb.symm⟩⟩⟩
    | _ + 3, i => exact PEmpty.elim i
  closed' A _ hA := by
    have h := hA 2 (ULift.up ())
    simpa [sqMap, cell2Map_image_closedBall] using h
  union' := by
    apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ cell2Map.{u} '' Metric.closedBall 0 1 := by
      rw [cell2Map_image_closedBall]; exact Set.mem_univ x
    exact Set.mem_iUnion.2 ⟨2, Set.mem_iUnion.2 ⟨ULift.up (), hx⟩⟩

instance : ConnectedSpace Sq := by
  have hconv : Convex ℝ (Metric.closedBall (0 : Fin 2 → ℝ) 1) := convex_closedBall 0 1
  have hne : (Metric.closedBall (0 : Fin 2 → ℝ) 1).Nonempty := ⟨0, by simp⟩
  exact isConnected_iff_connectedSpace.mp (hconv.isConnected hne)

instance : ConnectedSpace XSp.{u} :=
  ULift.up_surjective.connectedSpace continuous_uliftUp

def x₀Pt : XSp.{u} := ULift.up (mkSq (-1) (-1))

-- Rational integral homology of XSp (since XSp is contractible, H_i(XSp, ℤ) = 0 for i > 0)
lemma hasRationalIntegralHomology_XSp : HasRationalIntegralHomology XSp.{u} := by
  intro i hi
  let R := AddCommGrpCat.of (ULift.{u} ℤ)
  let P := TopCat.of (ULift.{u} PUnit.{1})
  let X := TopCat.of XSp.{u}
  let p : X ⟶ P := TopCat.ofHom (ContinuousMap.const _ (ULift.up PUnit.unit))
  let s : P ⟶ X := TopCat.ofHom (ContinuousMap.const _ x₀Pt.{u})
  have hps : TopCat.Homotopy (p ≫ s) (𝟙 X) :=
    { toFun := fun ⟨t, x⟩ => ULift.up ⟨(1 - (t : ℝ)) • (x₀Pt.{u}).down.1 + (t : ℝ) • x.down.1, by
        exact convex_closedBall (0 : Fin 2 → ℝ) 1 (x₀Pt.{u}).down.2 x.down.2
          (sub_nonneg.mpr t.2.2) t.2.1 (by ring)⟩
      continuous_toFun := by
        refine continuous_uliftUp.comp (Continuous.subtype_mk ?_ _)
        exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          continuous_const).add
          ((continuous_subtype_val.comp continuous_fst).smul
            (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd)))
      map_zero_left := fun x => by
        ext j; simp [p, s, x₀Pt]; rfl
      map_one_left := fun x => by
        ext j; simp }
  have hzero : IsZero (((singularHomologyFunctor AddCommGrpCat.{u} i).obj R).obj P) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace AddCommGrpCat.{u} i R P (by omega)
  have hcomp :
      ((singularHomologyFunctor AddCommGrpCat.{u} i).obj R).map p ≫
        ((singularHomologyFunctor AddCommGrpCat.{u} i).obj R).map s = 𝟙 _ := by
    rw [← Functor.map_comp]
    have h1 := hps.congr_homologyMap_singularChainComplexFunctor R i
    have h2 : (((singularHomologyFunctor AddCommGrpCat.{u} i).obj R).map (p ≫ s)) =
        (((singularHomologyFunctor AddCommGrpCat.{u} i).obj R).map (𝟙 X)) := h1
    simpa using h2
  have hzeroX : IsZero (((singularHomologyFunctor AddCommGrpCat.{u} i).obj R).obj X) := by
    rw [IsZero.iff_id_eq_zero]
    rw [← hcomp]
    have hp0 : ((singularHomologyFunctor AddCommGrpCat.{u} i).obj R).map p = 0 :=
      hzero.eq_of_tgt _ _
    simp [hp0]
  have : Subsingleton (((singularHomologyFunctor AddCommGrpCat.{u} i).obj R).obj X) :=
    AddCommGrpCat.subsingleton_of_isZero hzeroX
  exact ⟨{
    smul := fun _ _ => 0
    one_smul := fun x => Subsingleton.elim _ _
    mul_smul := fun _ _ _ => Subsingleton.elim _ _
    smul_zero := fun _ => rfl
    smul_add := fun _ _ _ => Subsingleton.elim _ _
    add_smul := fun _ _ _ => Subsingleton.elim _ _
    zero_smul := fun _ => rfl }⟩

-- ============================================================
-- Part 2: The reduced free topological group G = F_*(XSp, x₀Pt)
-- ============================================================

abbrev GFree : Type u := FreeGroup {x : XSp.{u} // x ≠ x₀Pt}

noncomputable def ιFun (x : XSp.{u}) : GFree.{u} :=
  if h : x = x₀Pt then 1 else FreeGroup.of ⟨x, h⟩

def topGFree : TopologicalSpace GFree.{u} :=
  sInf {t : TopologicalSpace GFree.{u} |
    @IsTopologicalGroup GFree.{u} t _ ∧ @Continuous XSp.{u} GFree.{u} _ t ιFun}

instance : TopologicalSpace GFree.{u} := topGFree.{u}

lemma topGFree_le {t : TopologicalSpace GFree.{u}}
    (htg : @IsTopologicalGroup GFree.{u} t _)
    (hc : @Continuous XSp.{u} GFree.{u} _ t ιFun) :
    topGFree.{u} ≤ t :=
  sInf_le ⟨htg, hc⟩

instance : IsTopologicalGroup GFree.{u} where
  continuous_mul := by
    refine continuous_sInf_rng.2 ?_
    rintro t ⟨htg, hc⟩
    have hle : topGFree.{u} ≤ t := sInf_le ⟨htg, hc⟩
    have hprod : @instTopologicalSpaceProd GFree.{u} GFree.{u} topGFree.{u} topGFree.{u} ≤
        @instTopologicalSpaceProd GFree.{u} GFree.{u} t t :=
      inf_le_inf (induced_mono hle) (induced_mono hle)
    exact continuous_le_dom hprod
      (@ContinuousMul.continuous_mul GFree.{u} t _ htg.toContinuousMul)
  continuous_inv := by
    refine continuous_sInf_rng.2 ?_
    rintro t ⟨htg, hc⟩
    have hle : topGFree.{u} ≤ t := sInf_le ⟨htg, hc⟩
    exact continuous_le_dom hle
      (@ContinuousInv.continuous_inv GFree.{u} t _ htg.toContinuousInv)

lemma continuous_ιFun : Continuous (ιFun : XSp.{u} → GFree.{u}) := by
  refine continuous_sInf_rng.2 ?_
  rintro t ⟨_, hc⟩
  exact hc

lemma ιFun_x₀ : ιFun x₀Pt.{u} = 1 := dif_pos rfl

lemma ιFun_of_ne {x : XSp.{u}} (h : x ≠ x₀Pt) : ιFun x = FreeGroup.of ⟨x, h⟩ := dif_neg h

noncomputable def ιMap : C(XSp.{u}, GFree.{u}) := ⟨ιFun, continuous_ιFun⟩

lemma isReducedFree_GFree : IsReducedFreeTopologicalGroup x₀Pt.{u} ιMap.{u} := by
  refine ⟨by simp [ιMap, ιFun], ?_⟩
  intro H _ _ _ f hf
  let g_hom : GFree.{u} →* H := FreeGroup.lift (fun ⟨x, _⟩ => f x)
  have hg_eval : ∀ x : XSp.{u}, g_hom (ιMap x) = f x := by
    intro x
    by_cases hx : x = x₀Pt
    · subst hx
      change g_hom (ιFun x₀Pt) = f x₀Pt
      rw [ιFun_x₀, map_one, hf]
    · change g_hom (ιFun x) = f x
      rw [ιFun_of_ne hx]
      exact FreeGroup.lift_apply_of
  have hg_cont : Continuous g_hom := by
    rw [continuous_iff_le_induced]
    apply topGFree_le
    · letI : TopologicalSpace GFree.{u} := TopologicalSpace.induced g_hom inferInstance
      have hmul : Continuous (fun p : GFree.{u} × GFree.{u} => p.1 * p.2) := by
        rw [continuous_induced_rng]
        have h2 : Continuous (fun p : GFree.{u} × GFree.{u} => g_hom p.1 * g_hom p.2) :=
          (continuous_induced_dom.comp continuous_fst).mul
            (continuous_induced_dom.comp continuous_snd)
        exact h2.congr (fun p => (map_mul g_hom p.1 p.2).symm)
      have hinv : Continuous (fun x : GFree.{u} => x⁻¹) := by
        rw [continuous_induced_rng]
        have h2 : Continuous (fun x : GFree.{u} => (g_hom x)⁻¹) := continuous_induced_dom.inv
        exact h2.congr (fun x => (map_inv g_hom x).symm)
      exact { continuous_mul := hmul, continuous_inv := hinv }
    · rw [continuous_induced_rng]
      have : g_hom ∘ ιFun = f := by ext x; exact hg_eval x
      rw [this]
      exact f.continuous
  refine ⟨⟨g_hom, hg_cont⟩, hg_eval, ?_⟩
  intro g' hg'
  ext x
  change g'.toMonoidHom x = g_hom x
  congr 1
  apply FreeGroup.ext_hom
  rintro ⟨y, hy⟩
  have h1 := hg' y
  have h2 := hg_eval y
  simp [ιMap, ιFun, hy] at h1 h2
  exact h1.trans h2.symm

instance : ConnectedSpace GFree.{u} := by
  have hrange : Set.range ιMap.{u} ⊆ connectedComponent (1 : GFree.{u}) :=
    (isConnected_range ιMap.{u}.continuous).subset_connectedComponent ⟨x₀Pt, ιFun_x₀⟩
  have hall : ∀ g : GFree.{u}, g ∈ Subgroup.connectedComponentOfOne GFree.{u} := by
    intro g
    induction g using FreeGroup.induction_on with
    | C1 => exact Subgroup.one_mem _
    | of x =>
      have hmem : FreeGroup.of x ∈ Set.range ιMap.{u} := ⟨x.1, ιFun_of_ne x.2⟩
      exact hrange hmem
    | inv_of x hx => exact Subgroup.inv_mem _ hx
    | mul a b ha hb => exact Subgroup.mul_mem _ ha hb
  rw [connectedSpace_iff_connectedComponent]
  exact ⟨1, Set.eq_univ_of_forall hall⟩

-- ============================================================
-- Part 3: Target abelian group E, closed subgroup K, quotient Q
-- ============================================================

abbrev T1 : Type := AddCircle (1 : ℝ)

def ERaw : Type := { f : ℝ → T1 // Measurable f }

instance : Zero ERaw := ⟨⟨0, measurable_const⟩⟩
instance : Add ERaw := ⟨fun f g => ⟨f.1 + g.1, f.2.add g.2⟩⟩
instance : Neg ERaw := ⟨fun f => ⟨-f.1, f.2.neg⟩⟩
instance : Sub ERaw := ⟨fun f g => ⟨f.1 - g.1, f.2.sub g.2⟩⟩

instance : AddCommGroup ERaw where
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  zero_add a := Subtype.ext (zero_add a.1)
  add_zero a := Subtype.ext (add_zero a.1)
  add_comm a b := Subtype.ext (add_comm a.1 b.1)
  neg_add_cancel a := Subtype.ext (neg_add_cancel a.1)
  sub_eq_add_neg a b := Subtype.ext (sub_eq_add_neg a.1 b.1)
  nsmul := nsmulRec
  zsmul := zsmulRec

lemma integrable_norm_ERaw (f : ERaw) :
    Integrable (fun t : ℝ => ‖f.1 t‖) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  refine Integrable.mono' (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (1 : ℝ))) ?_ ?_
  · exact (continuous_norm.measurable.comp f.2).aestronglyMeasurable
  · filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have h := AddCircle.norm_le_half_period (p := (1 : ℝ)) (x := f.1 t) one_ne_zero
    norm_num at h
    linarith

noncomputable def normERaw (f : ERaw) : ℝ :=
  ∫ t in Set.Icc (0 : ℝ) 1, ‖f.1 t‖

lemma normERaw_nonneg (f : ERaw) : 0 ≤ normERaw f :=
  integral_nonneg fun _ => norm_nonneg _

lemma normERaw_zero : normERaw 0 = 0 := by
  simp [normERaw, show (0 : ERaw).1 = 0 from rfl]

lemma normERaw_neg (f : ERaw) : normERaw (-f) = normERaw f := by
  simp [normERaw, show (-f).1 = -f.1 from rfl]

lemma normERaw_add_le (f g : ERaw) : normERaw (f + g) ≤ normERaw f + normERaw g := by
  unfold normERaw
  rw [← integral_add (integrable_norm_ERaw f) (integrable_norm_ERaw g)]
  exact integral_mono (integrable_norm_ERaw (f + g))
    ((integrable_norm_ERaw f).add (integrable_norm_ERaw g))
    (fun t => norm_add_le (f.1 t) (g.1 t))

noncomputable instance : SeminormedAddCommGroup ERaw :=
  AddGroupSeminorm.toSeminormedAddCommGroup
    { toFun := normERaw
      map_zero' := normERaw_zero
      add_le' := normERaw_add_le
      neg' := normERaw_neg }

def constERaw (c : T1) : ERaw := ⟨fun _ => c, measurable_const⟩

lemma constERaw_add (a b : T1) : constERaw (a + b) = constERaw a + constERaw b := rfl
lemma constERaw_zero : constERaw 0 = 0 := rfl
lemma constERaw_neg (a : T1) : constERaw (-a) = -constERaw a := rfl

lemma constERaw_sub (a b : T1) : constERaw (a - b) = constERaw a - constERaw b := rfl

lemma norm_constERaw (c : T1) : ‖constERaw c‖ = ‖c‖ := by
  change ∫ _ in Set.Icc (0 : ℝ) 1, ‖c‖ = ‖c‖
  simp

def KSub : AddSubgroup ERaw where
  carrier := { f : ERaw | ∃ c : T1, ‖f - constERaw c‖ = 0 }
  zero_mem' := ⟨0, by simp [constERaw_zero]⟩
  add_mem' := by
    rintro f g ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, le_antisymm ?_ (norm_nonneg _)⟩
    have h1 : f + g - constERaw (a + b) = (f - constERaw a) + (g - constERaw b) := by
      rw [constERaw_add]; abel
    rw [h1]
    calc ‖(f - constERaw a) + (g - constERaw b)‖
        ≤ ‖f - constERaw a‖ + ‖g - constERaw b‖ := norm_add_le _ _
      _ = 0 := by rw [ha, hb, add_zero]
  neg_mem' := by
    rintro f ⟨a, ha⟩
    refine ⟨-a, ?_⟩
    have h1 : -f - constERaw (-a) = -(f - constERaw a) := by
      rw [constERaw_neg]; abel
    rw [h1, norm_neg, ha]

lemma isClosed_KSub : IsClosed (KSub : Set ERaw) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u f hu hlim
  choose c hc using hu
  obtain ⟨c₀, _, φ, hφ_mono, hφ_lim⟩ := isCompact_univ.tendsto_subseq (fun n => mem_univ (c n))
  refine ⟨c₀, le_antisymm ?_ (norm_nonneg _)⟩
  have h1 : Filter.Tendsto (fun n => ‖f - u (φ n)‖ + ‖c (φ n) - c₀‖) Filter.atTop (nhds 0) := by
    have ha : Filter.Tendsto (fun n => ‖f - u (φ n)‖) Filter.atTop (nhds 0) := by
      have hsub := hlim.comp hφ_mono.tendsto_atTop
      have h0 := tendsto_iff_norm_sub_tendsto_zero.mp hsub
      refine h0.congr (fun n => ?_)
      exact norm_sub_rev _ _
    have hb : Filter.Tendsto (fun n => ‖c (φ n) - c₀‖) Filter.atTop (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hφ_lim
    simpa using ha.add hb
  refine ge_of_tendsto' h1 fun n => ?_
  calc ‖f - constERaw c₀‖
      = ‖(f - u (φ n)) + (u (φ n) - constERaw (c (φ n))) + (constERaw (c (φ n)) - constERaw c₀)‖ := by
        congr 1; abel
    _ ≤ ‖(f - u (φ n)) + (u (φ n) - constERaw (c (φ n)))‖ + ‖constERaw (c (φ n)) - constERaw c₀‖ :=
        norm_add_le _ _
    _ ≤ ‖f - u (φ n)‖ + ‖u (φ n) - constERaw (c (φ n))‖ + ‖constERaw (c (φ n) - c₀)‖ := by
        gcongr
        · exact norm_add_le _ _
        · have : constERaw (c (φ n)) - constERaw c₀ = constERaw (c (φ n) - c₀) :=
            (constERaw_sub _ _).symm
          rw [this]
    _ = ‖f - u (φ n)‖ + ‖c (φ n) - c₀‖ := by
        rw [hc (φ n), norm_constERaw, add_zero]

noncomputable def evKFun (f : KSub) : T1 := Classical.choose f.2

lemma evKFun_spec (f : KSub) : ‖f.1 - constERaw (evKFun f)‖ = 0 :=
  Classical.choose_spec f.2

lemma evKFun_eq_of_norm_zero {f : KSub} {c : T1} (h : ‖f.1 - constERaw c‖ = 0) :
    evKFun f = c := by
  have h0 : ‖evKFun f - c‖ = 0 := by
    apply le_antisymm _ (norm_nonneg _)
    calc ‖evKFun f - c‖
        = ‖constERaw (evKFun f - c)‖ := (norm_constERaw _).symm
      _ = ‖(constERaw (evKFun f) - f.1) + (f.1 - constERaw c)‖ := by
          rw [constERaw_sub]; congr 1; abel
      _ ≤ ‖constERaw (evKFun f) - f.1‖ + ‖f.1 - constERaw c‖ := norm_add_le _ _
      _ = ‖f.1 - constERaw (evKFun f)‖ + ‖f.1 - constERaw c‖ := by rw [norm_sub_rev]
      _ = 0 := by rw [evKFun_spec f, h, add_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

lemma evKFun_isometry : Isometry evKFun := by
  rw [isometry_iff_dist_eq]
  intro f g
  rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
  have hle1 : ‖evKFun f - evKFun g‖ ≤ ‖f.1 - g.1‖ := by
    calc ‖evKFun f - evKFun g‖
        = ‖constERaw (evKFun f - evKFun g)‖ := (norm_constERaw _).symm
      _ = ‖(constERaw (evKFun f) - f.1) + (f.1 - g.1) + (g.1 - constERaw (evKFun g))‖ := by
          rw [constERaw_sub]; congr 1; abel
      _ ≤ ‖(constERaw (evKFun f) - f.1) + (f.1 - g.1)‖ + ‖g.1 - constERaw (evKFun g)‖ :=
          norm_add_le _ _
      _ ≤ ‖constERaw (evKFun f) - f.1‖ + ‖f.1 - g.1‖ + ‖g.1 - constERaw (evKFun g)‖ := by
          gcongr; exact norm_add_le _ _
      _ = ‖f.1 - g.1‖ := by
          rw [norm_sub_rev (constERaw (evKFun f)), evKFun_spec f, evKFun_spec g]; ring
  have hle2 : ‖f.1 - g.1‖ ≤ ‖evKFun f - evKFun g‖ := by
    calc ‖f.1 - g.1‖
        = ‖(f.1 - constERaw (evKFun f)) + constERaw (evKFun f - evKFun g) +
            (constERaw (evKFun g) - g.1)‖ := by
          rw [constERaw_sub]; congr 1; abel
      _ ≤ ‖(f.1 - constERaw (evKFun f)) + constERaw (evKFun f - evKFun g)‖ +
            ‖constERaw (evKFun g) - g.1‖ := norm_add_le _ _
      _ ≤ ‖f.1 - constERaw (evKFun f)‖ + ‖constERaw (evKFun f - evKFun g)‖ +
            ‖constERaw (evKFun g) - g.1‖ := by
          gcongr; exact norm_add_le _ _
      _ = ‖evKFun f - evKFun g‖ := by
          rw [norm_sub_rev (constERaw (evKFun g)), evKFun_spec f, evKFun_spec g, norm_constERaw]
          ring
  exact le_antisymm hle1 hle2

abbrev QRaw : Type := ERaw ⧸ KSub

lemma isClosed_zero_QRaw : IsClosed ({0} : Set QRaw) := by
  have hq := QuotientAddGroup.isQuotientMap_mk KSub
  have hpre : (QuotientAddGroup.mk : ERaw → QRaw) ⁻¹' {0} = (KSub : Set ERaw) := by
    ext f
    exact QuotientAddGroup.eq_zero_iff f
  have h2 : IsClosed ((QuotientAddGroup.mk : ERaw → QRaw) ⁻¹' {0}) := by
    rw [hpre]; exact isClosed_KSub
  exact hq.isClosed_preimage.mp h2

-- Lift ERaw and QRaw to Multiplicative (ULift.{u} ...)
abbrev EGrp : Type u := Multiplicative (ULift.{u} ERaw)
abbrev QGrp : Type u := Multiplicative (ULift.{u} QRaw)

def πGrp : ContinuousMonoidHom EGrp.{u} QGrp.{u} where
  toFun x := Multiplicative.ofAdd (ULift.up (QuotientAddGroup.mk (Multiplicative.toAdd x).down))
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun :=
    continuous_uliftUp.comp (QuotientAddGroup.continuous_mk.comp continuous_uliftDown)

-- The map f̃ : Sq → ERaw
noncomputable def fTildeRaw (x : Sq) : ERaw :=
  ⟨fun t => if 0 ≤ t ∧ t < max 0 (x.1 0) then (((x.1 1 + 1) / 2 : ℝ) : T1) else 0, by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_Ici.inter measurableSet_Iio)⟩

lemma fTildeRaw_of_x0_nonpos {x : Sq} (hx : x.1 0 ≤ 0) : fTildeRaw x = 0 := by
  apply Subtype.ext
  funext t
  have hfalse : ¬ (0 ≤ t ∧ t < max 0 (x.1 0)) := by
    rw [max_eq_left hx]
    exact fun ⟨h1, h2⟩ => not_lt_of_ge h1 h2
  exact if_neg hfalse

lemma fTildeRaw_of_x1_eq_neg_one {x : Sq} (hx : x.1 1 = -1) : fTildeRaw x = 0 := by
  apply Subtype.ext
  funext t
  change (if 0 ≤ t ∧ t < max 0 (x.1 0) then (((x.1 1 + 1) / 2 : ℝ) : T1) else 0) = 0
  have e : (x.1 1 + 1) / 2 = 0 := by rw [hx]; norm_num
  have h0 : (((x.1 1 + 1) / 2 : ℝ) : T1) = 0 := by rw [e]; rfl
  rw [h0, ite_self]

lemma fTildeRaw_of_x1_eq_one {x : Sq} (hx : x.1 1 = 1) : fTildeRaw x = 0 := by
  apply Subtype.ext
  funext t
  change (if 0 ≤ t ∧ t < max 0 (x.1 0) then (((x.1 1 + 1) / 2 : ℝ) : T1) else 0) = 0
  have e : (x.1 1 + 1) / 2 = 1 := by rw [hx]; norm_num
  have h0 : (((x.1 1 + 1) / 2 : ℝ) : T1) = 0 := by
    rw [e]; exact AddCircle.coe_period (1 : ℝ)
  rw [h0, ite_self]

lemma fTildeRaw_of_x0_eq_one {x : Sq} (hx : x.1 0 = 1) :
    ‖fTildeRaw x - constERaw (((x.1 1 + 1) / 2 : ℝ) : T1)‖ = 0 := by
  change ∫ t in Set.Icc (0 : ℝ) 1, ‖(fTildeRaw x).1 t - (((x.1 1 + 1) / 2 : ℝ) : T1)‖ = 0
  refine integral_eq_zero_of_ae ?_
  have hne : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), t ∈ Set.Icc (0 : ℝ) 1 ∧ t ≠ 1 := by
    have h1 : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), t ∈ Set.Icc (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Icc
    have h2' : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 1 := by
      have hc : ({1}ᶜ : Set ℝ) ∈ ae (volume : Measure ℝ) :=
        compl_mem_ae_iff.mpr Real.volume_singleton
      filter_upwards [hc] with t ht
      exact ht
    have h2 : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), t ≠ 1 :=
      ae_restrict_of_ae h2'
    exact h1.and h2
  filter_upwards [hne] with t ⟨⟨ht0, ht1⟩, hne1⟩
  have hlt : t < 1 := lt_of_le_of_ne ht1 hne1
  have hm : max 0 (x.1 0) = 1 := by rw [hx]; norm_num
  simp [fTildeRaw, hm, ht0, hlt]

lemma continuous_fTildeRaw : Continuous fTildeRaw := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / 2, by linarith, fun y hy => ?_⟩
  rw [dist_eq_norm]
  have hxy0 : |y.1 0 - x.1 0| < ε / 2 := by
    have h1 : ‖y.1 - x.1‖ < ε / 2 := by simpa [Subtype.dist_eq, dist_eq_norm] using hy
    exact (norm_le_pi_norm (y.1 - x.1) 0).trans_lt h1
  have hxy1 : |y.1 1 - x.1 1| < ε / 2 := by
    have h1 : ‖y.1 - x.1‖ < ε / 2 := by simpa [Subtype.dist_eq, dist_eq_norm] using hy
    exact (norm_le_pi_norm (y.1 - x.1) 1).trans_lt h1
  set s₁ := max 0 (y.1 0)
  set s₂ := max 0 (x.1 0)
  set θ₁ : T1 := (((y.1 1 + 1) / 2 : ℝ) : T1)
  set θ₂ : T1 := (((x.1 1 + 1) / 2 : ℝ) : T1)
  have hs_le : |s₁ - s₂| ≤ |y.1 0 - x.1 0| := by
    have h := abs_max_sub_max_le_abs (y.1 0) (x.1 0) 0
    rw [max_comm (y.1 0) 0, max_comm (x.1 0) 0] at h
    exact h
  have hθ_le : ‖θ₁ - θ₂‖ ≤ |y.1 1 - x.1 1| / 2 := by
    have hsub : θ₁ - θ₂ = (((y.1 1 - x.1 1) / 2 : ℝ) : T1) := by
      simp only [θ₁, θ₂, ← QuotientAddGroup.mk_sub]; ring_nf
    rw [hsub]
    calc ‖(((y.1 1 - x.1 1) / 2 : ℝ) : T1)‖
        ≤ ‖(y.1 1 - x.1 1) / 2‖ := QuotientAddGroup.norm_mk_le_norm
      _ = |y.1 1 - x.1 1| / 2 := by rw [Real.norm_eq_abs, abs_div, abs_two]
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(fTildeRaw y - fTildeRaw x).1 t‖ ≤
        ‖θ₁ - θ₂‖ + (Set.Ico (min s₁ s₂) (max s₁ s₂)).indicator (fun _ => (1 : ℝ)) t := by
    intro t ⟨ht0, _⟩
    change ‖(fTildeRaw y).1 t - (fTildeRaw x).1 t‖ ≤ _
    by_cases h1 : t < s₁ <;> by_cases h2 : t < s₂
    · have ey : (fTildeRaw y).1 t = θ₁ := if_pos ⟨ht0, h1⟩
      have ex : (fTildeRaw x).1 t = θ₂ := if_pos ⟨ht0, h2⟩
      rw [ey, ex]
      exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => by norm_num) _)
    · have hmem : t ∈ Set.Ico (min s₁ s₂) (max s₁ s₂) := by
        refine ⟨le_trans (min_le_right _ _) (not_lt.mp h2), lt_of_lt_of_le h1 (le_max_left _ _)⟩
      have hind : (Set.Ico (min s₁ s₂) (max s₁ s₂)).indicator (fun _ => (1 : ℝ)) t = 1 :=
        Set.indicator_of_mem hmem _
      have ey : (fTildeRaw y).1 t = θ₁ := if_pos ⟨ht0, h1⟩
      have ex : (fTildeRaw x).1 t = 0 := if_neg (fun h => h2 h.2)
      rw [ey, ex, sub_zero, hind]
      have hnb := AddCircle.norm_le_half_period (p := (1 : ℝ)) (x := θ₁) one_ne_zero
      norm_num at hnb
      linarith [norm_nonneg (θ₁ - θ₂)]
    · have hmem : t ∈ Set.Ico (min s₁ s₂) (max s₁ s₂) := by
        refine ⟨le_trans (min_le_left _ _) (not_lt.mp h1), lt_of_lt_of_le h2 (le_max_right _ _)⟩
      have hind : (Set.Ico (min s₁ s₂) (max s₁ s₂)).indicator (fun _ => (1 : ℝ)) t = 1 :=
        Set.indicator_of_mem hmem _
      have ey : (fTildeRaw y).1 t = 0 := if_neg (fun h => h1 h.2)
      have ex : (fTildeRaw x).1 t = θ₂ := if_pos ⟨ht0, h2⟩
      rw [ey, ex, zero_sub, norm_neg, hind]
      have hnb := AddCircle.norm_le_half_period (p := (1 : ℝ)) (x := θ₂) one_ne_zero
      norm_num at hnb
      linarith [norm_nonneg (θ₁ - θ₂)]
    · have ey : (fTildeRaw y).1 t = 0 := if_neg (fun h => h1 h.2)
      have ex : (fTildeRaw x).1 t = 0 := if_neg (fun h => h2 h.2)
      rw [ey, ex, sub_self, norm_zero]
      exact add_nonneg (norm_nonneg _) (Set.indicator_nonneg (fun _ _ => by norm_num) _)
  have hint_ind : Integrable ((Set.Ico (min s₁ s₂) (max s₁ s₂)).indicator (fun _ => (1 : ℝ)))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (1 : ℝ))).indicator measurableSet_Ico
  have hint_rhs : Integrable (fun t => ‖θ₁ - θ₂‖ +
      (Set.Ico (min s₁ s₂) (max s₁ s₂)).indicator (fun _ => (1 : ℝ)) t)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).add hint_ind
  have hle_int : ‖fTildeRaw y - fTildeRaw x‖ ≤
      ‖θ₁ - θ₂‖ + (volume (Set.Ico (min s₁ s₂) (max s₁ s₂))).toReal := by
    calc ‖fTildeRaw y - fTildeRaw x‖
        ≤ ∫ t in Set.Icc (0 : ℝ) 1,
            (‖θ₁ - θ₂‖ + (Set.Ico (min s₁ s₂) (max s₁ s₂)).indicator (fun _ => (1 : ℝ)) t) := by
          refine integral_mono_ae (integrable_norm_ERaw _) hint_rhs ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          exact hpt t ht
      _ = (∫ _ in Set.Icc (0 : ℝ) 1, ‖θ₁ - θ₂‖) +
            ∫ t in Set.Icc (0 : ℝ) 1,
              (Set.Ico (min s₁ s₂) (max s₁ s₂)).indicator (fun _ => (1 : ℝ)) t :=
          integral_add (integrableOn_const (hs := measure_Icc_lt_top.ne)) hint_ind
      _ ≤ ‖θ₁ - θ₂‖ + (volume (Set.Ico (min s₁ s₂) (max s₁ s₂))).toReal := by
          have hconst : (∫ _ in Set.Icc (0 : ℝ) 1, ‖θ₁ - θ₂‖) = ‖θ₁ - θ₂‖ := by
            simp
          rw [hconst]
          gcongr
          rw [integral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico]
          simp only [integral_const, smul_eq_mul, mul_one]
          refine ENNReal.toReal_mono measure_Ico_lt_top.ne ?_
          rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
          exact measure_mono Set.inter_subset_left
  have hvol : (volume (Set.Ico (min s₁ s₂) (max s₁ s₂))).toReal = |s₁ - s₂| := by
    rw [Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr (min_le_max))]
    rw [max_sub_min_eq_abs]
    exact abs_sub_comm _ _
  rw [hvol] at hle_int
  linarith

noncomputable def fTildeMap : C(XSp.{u}, EGrp.{u}) where
  toFun x := Multiplicative.ofAdd (ULift.up (fTildeRaw x.down))
  continuous_toFun := continuous_uliftUp.comp (continuous_fTildeRaw.comp continuous_uliftDown)

lemma fTildeMap_x₀ : fTildeMap.{u} x₀Pt.{u} = 1 := by
  change Multiplicative.ofAdd (ULift.up (fTildeRaw x₀Pt.down)) = Multiplicative.ofAdd (ULift.up 0)
  congr 2
  exact fTildeRaw_of_x0_nonpos (by simp [x₀Pt, mkSq, clamp1])

-- ============================================================
-- Part 4: φ̃, φ, N₁ = ker φ, N = connectedComponentOfOne N₁,
--         and the embedding h : GFree → N
-- ============================================================

noncomputable def φTilde : ContinuousMonoidHom GFree.{u} EGrp.{u} :=
  Classical.choose ((isReducedFree_GFree.{u}.2 EGrp.{u} fTildeMap.{u} fTildeMap_x₀.{u}).exists)

lemma φTilde_ι (x : XSp.{u}) : φTilde.{u} (ιMap.{u} x) = fTildeMap.{u} x :=
  Classical.choose_spec
    ((isReducedFree_GFree.{u}.2 EGrp.{u} fTildeMap.{u} fTildeMap_x₀.{u}).exists) x

noncomputable def φMap : ContinuousMonoidHom GFree.{u} QGrp.{u} :=
  πGrp.{u}.comp φTilde.{u}

noncomputable def N1Sub : Subgroup GFree.{u} := φMap.{u}.toMonoidHom.ker

instance : N1Sub.{u}.Normal := MonoidHom.normal_ker _

lemma isClosed_N1Sub : IsClosed (N1Sub.{u} : Set GFree.{u}) := by
  have h1 : IsClosed ({1} : Set QGrp.{u}) := by
    have hpre : (fun q : QGrp.{u} => (Multiplicative.toAdd q).down) ⁻¹' ({0} : Set QRaw) =
        ({1} : Set QGrp.{u}) := by
      ext q
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h
        exact Multiplicative.toAdd.injective (ULift.ext _ _ h)
      · intro h
        rw [h]; rfl
    rw [← hpre]
    exact isClosed_zero_QRaw.preimage continuous_uliftDown
  have hker : (N1Sub.{u} : Set GFree.{u}) = φMap.{u} ⁻¹' {1} := rfl
  rw [hker]
  exact h1.preimage φMap.continuous

noncomputable def NSub : Subgroup GFree.{u} :=
  (Subgroup.connectedComponentOfOne N1Sub.{u}).map N1Sub.{u}.subtype

lemma isConnected_NSub : IsConnected (NSub.{u} : Set GFree.{u}) := by
  change IsConnected (N1Sub.{u}.subtype '' (connectedComponent (1 : N1Sub.{u})))
  exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn

lemma normal_NSub : NSub.{u}.Normal := by
  constructor
  rintro n ⟨⟨n₁, hn₁⟩, hn₁c, rfl⟩ g
  have hN : N1Sub.{u}.Normal := inferInstance
  have hconj_mem : g * n₁ * g⁻¹ ∈ N1Sub.{u} := hN.conj_mem _ hn₁ g
  refine ⟨⟨g * n₁ * g⁻¹, hconj_mem⟩, ?_, rfl⟩
  let c : N1Sub.{u} → N1Sub.{u} := fun x => ⟨g * x.1 * g⁻¹, hN.conj_mem _ x.2 g⟩
  have hc_cont : Continuous c :=
    Continuous.subtype_mk
      ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
  have hc1 : c 1 = 1 := by ext; simp [c]
  have himg : c '' connectedComponent (1 : N1Sub.{u}) ⊆ connectedComponent (1 : N1Sub.{u}) := by
    refine (isConnected_connectedComponent.image c hc_cont.continuousOn).subset_connectedComponent ?_
    exact ⟨1, mem_connectedComponent, hc1⟩
  exact himg ⟨⟨n₁, hn₁⟩, hn₁c, rfl⟩

lemma isClosed_NSub : IsClosed (NSub.{u} : Set GFree.{u}) := by
  have hclosed_in : IsClosed (connectedComponent (1 : N1Sub.{u})) := isClosed_connectedComponent
  change IsClosed (N1Sub.{u}.subtype '' (connectedComponent (1 : N1Sub.{u})))
  exact (isClosed_N1Sub.{u}.isClosedEmbedding_subtypeVal).isClosedMap _ hclosed_in

-- Embedding GFree ↪ NSub via j(u, v) = ((u - 1) / 2, v) and r(u, v) = (min 1 (2 * u + 1), v)
noncomputable def jMap : C(XSp.{u}, XSp.{u}) where
  toFun x := ULift.up (mkSq ((x.down.1 0 - 1) / 2) (x.down.1 1))
  continuous_toFun := by
    have hd0 : Continuous (fun x : XSp.{u} => x.down.1 0) :=
      (continuous_apply 0).comp (continuous_subtype_val.comp continuous_uliftDown)
    have hd1 : Continuous (fun x : XSp.{u} => x.down.1 1) :=
      (continuous_apply 1).comp (continuous_subtype_val.comp continuous_uliftDown)
    have h : Continuous (fun x : XSp.{u} => (((x.down.1 0 - 1) / 2 : ℝ), (x.down.1 1 : ℝ))) :=
      ((hd0.sub continuous_const).div_const 2).prodMk hd1
    have hm := continuous_mkSq.comp h
    exact continuous_uliftUp.comp hm

noncomputable def rMap : C(XSp.{u}, XSp.{u}) where
  toFun x := ULift.up (mkSq (min 1 (2 * x.down.1 0 + 1)) (x.down.1 1))
  continuous_toFun := by
    have hd0 : Continuous (fun x : XSp.{u} => x.down.1 0) :=
      (continuous_apply 0).comp (continuous_subtype_val.comp continuous_uliftDown)
    have hd1 : Continuous (fun x : XSp.{u} => x.down.1 1) :=
      (continuous_apply 1).comp (continuous_subtype_val.comp continuous_uliftDown)
    have h : Continuous (fun x : XSp.{u} =>
        ((min 1 (2 * x.down.1 0 + 1) : ℝ), (x.down.1 1 : ℝ))) :=
      (continuous_const.min ((continuous_const.mul hd0).add continuous_const)).prodMk hd1
    have hm := continuous_mkSq.comp h
    exact continuous_uliftUp.comp hm

lemma clamp1_neg_one : clamp1 (-1) = -1 := clamp1_eq_self (by norm_num)

lemma jMap_x₀ : jMap.{u} x₀Pt.{u} = x₀Pt.{u} := by
  have h0 : (x₀Pt.{u}).down.1 0 = -1 := clamp1_neg_one
  have h1 : (x₀Pt.{u}).down.1 1 = -1 := clamp1_neg_one
  have e : ((-1 : ℝ) - 1) / 2 = -1 := by norm_num
  change ULift.up (mkSq (((x₀Pt.{u}).down.1 0 - 1) / 2) ((x₀Pt.{u}).down.1 1)) =
    ULift.up (mkSq (-1) (-1))
  rw [h0, h1, e]

lemma rMap_x₀ : rMap.{u} x₀Pt.{u} = x₀Pt.{u} := by
  have h0 : (x₀Pt.{u}).down.1 0 = -1 := clamp1_neg_one
  have h1 : (x₀Pt.{u}).down.1 1 = -1 := clamp1_neg_one
  have e : min (1 : ℝ) (2 * (-1) + 1) = -1 := by
    rw [min_eq_right (by norm_num)]; norm_num
  change ULift.up (mkSq (min 1 (2 * (x₀Pt.{u}).down.1 0 + 1)) ((x₀Pt.{u}).down.1 1)) =
    ULift.up (mkSq (-1) (-1))
  rw [h0, h1, e]

lemma rMap_jMap (x : XSp.{u}) : rMap.{u} (jMap.{u} x) = x := by
  rcases x with ⟨⟨x, hx⟩⟩
  have hx' := hx
  rw [mem_sq_iff, abs_le, abs_le] at hx'
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hx'
  have h1 : |(x 0 - 1) / 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hb : |x 1| ≤ 1 := abs_le.mpr ⟨b1, b2⟩
  have ha : |x 0| ≤ 1 := abs_le.mpr ⟨a1, a2⟩
  have j0 : (jMap.{u} ⟨⟨x, hx⟩⟩).down.1 0 = (x 0 - 1) / 2 := clamp1_eq_self h1
  have j1 : (jMap.{u} ⟨⟨x, hx⟩⟩).down.1 1 = x 1 := clamp1_eq_self hb
  have h2 : min 1 (2 * ((x 0 - 1) / 2) + 1) = x 0 := by
    have : 2 * ((x 0 - 1) / 2) + 1 = x 0 := by ring
    rw [this, min_eq_right a2]
  apply ULift.ext
  apply Subtype.ext
  funext i
  fin_cases i
  · change clamp1 (min 1 (2 * (jMap.{u} ⟨⟨x, hx⟩⟩).down.1 0 + 1)) = x 0
    rw [j0, h2, clamp1_eq_self ha]
  · change clamp1 ((jMap.{u} ⟨⟨x, hx⟩⟩).down.1 1) = x 1
    rw [j1, clamp1_eq_self hb]

lemma exists_embedding_GFree_NSub :
    ∃ h : ContinuousMonoidHom GFree.{u} NSub.{u}, Topology.IsEmbedding h := by
  have hj_ex := isReducedFree_GFree.{u}.2 GFree.{u} (ιMap.{u}.comp jMap.{u})
    (by simp [jMap_x₀, ιMap, ιFun])
  have hr_ex := isReducedFree_GFree.{u}.2 GFree.{u} (ιMap.{u}.comp rMap.{u})
    (by simp [rMap_x₀, ιMap, ιFun])
  obtain ⟨jG, hjG, _⟩ := hj_ex
  obtain ⟨rG, hrG, _⟩ := hr_ex
  have hrj : rG.comp jG = ContinuousMonoidHom.id GFree.{u} := by
    have huniq := isReducedFree_GFree.{u}.2 GFree.{u} ιMap.{u} (by simp [ιMap, ιFun])
    have h1 : ∀ x : XSp.{u}, (rG.comp jG) (ιMap x) = ιMap x := by
      intro x
      change rG (jG (ιMap x)) = ιMap x
      rw [hjG x, ContinuousMap.comp_apply, hrG (jMap x), ContinuousMap.comp_apply, rMap_jMap]
    exact huniq.unique h1 (fun _ => rfl)
  have hj_ker : ∀ g : GFree.{u}, g ∈ (φMap.{u}.comp jG).toMonoidHom.ker := by
    have htriv : φMap.{u}.comp jG = (1 : ContinuousMonoidHom GFree.{u} QGrp.{u}) := by
      have huniq := isReducedFree_GFree.{u}.2 QGrp.{u} (ContinuousMap.const _ 1) rfl
      refine huniq.unique (fun x => ?_) (fun _ => rfl)
      change φMap (jG (ιMap x)) = 1
      rw [hjG x, ContinuousMap.comp_apply]
      change πGrp (φTilde (ιMap (jMap x))) = 1
      rw [φTilde_ι]
      have hx0 : (jMap x).down.1 0 ≤ 0 := by
        have hx := mem_sq_iff.mp x.down.2
        rw [abs_le] at hx
        obtain ⟨⟨hxa, hxb⟩, _⟩ := hx
        have h1 : |(x.down.1 0 - 1) / 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        have hval : (jMap x).down.1 0 = (x.down.1 0 - 1) / 2 := by
          change clamp1 ((x.down.1 0 - 1) / 2) = _
          exact clamp1_eq_self h1
        rw [hval]; linarith
      have hf0 : fTildeRaw (jMap x).down = 0 := fTildeRaw_of_x0_nonpos hx0
      change Multiplicative.ofAdd (ULift.up (QuotientAddGroup.mk (fTildeRaw (jMap x).down))) = 1
      rw [hf0]; rfl
    intro g
    change (φMap.comp jG) g = 1
    rw [htriv]; rfl
  let jN1 : ContinuousMonoidHom GFree.{u} N1Sub.{u} :=
    { toFun := fun g => ⟨jG g, hj_ker g⟩
      map_one' := by ext; exact map_one jG
      map_mul' := fun a b => by ext; exact map_mul jG a b
      continuous_toFun := jG.continuous.subtype_mk _ }
  have hjN : ∀ g : GFree.{u}, jG g ∈ NSub.{u} := by
    intro g
    refine ⟨jN1 g, ?_, rfl⟩
    have hconn : IsConnected (Set.range jN1) := isConnected_range jN1.continuous
    have h1 : (1 : N1Sub.{u}) ∈ Set.range jN1 := ⟨1, map_one jN1⟩
    exact hconn.subset_connectedComponent h1 ⟨g, rfl⟩
  let h : ContinuousMonoidHom GFree.{u} NSub.{u} :=
    { toFun := fun g => ⟨jG g, hjN g⟩
      map_one' := by ext; exact map_one jG
      map_mul' := fun a b => by ext; exact map_mul jG a b
      continuous_toFun := jG.continuous.subtype_mk _ }
  refine ⟨h, ?_⟩
  have hli : Function.LeftInverse (fun x : NSub.{u} => rG x.1) h := by
    intro g
    exact congrArg (fun f : ContinuousMonoidHom GFree.{u} GFree.{u} => f g) hrj
  exact hli.isEmbedding (rG.continuous.comp continuous_subtype_val) h.continuous

-- ============================================================
-- Part 5: Map ψ : NSub → T1, loop γ : Δ¹ → NSub, and 1-cocycle
-- ============================================================

noncomputable def ψMap : C(NSub.{u}, ULift.{u} T1) where
  toFun x := ULift.up (evKFun ⟨(Multiplicative.toAdd (φTilde.{u} x.1)).down, by
    rcases x.2 with ⟨⟨n₁, hn₁⟩, _, hxeq⟩
    have hq : φMap.{u} x.1 = 1 := by rw [← hxeq]; exact hn₁
    have hq' : (QuotientAddGroup.mk ((Multiplicative.toAdd (φTilde.{u} x.1)).down) : QRaw) = 0 := by
      have := congrArg (fun q : QGrp.{u} => (Multiplicative.toAdd q).down) hq
      exact this
    exact (QuotientAddGroup.eq_zero_iff _).mp hq'⟩)
  continuous_toFun := by
    have hsub : Continuous (fun x : NSub.{u} =>
        (⟨(Multiplicative.toAdd (φTilde.{u} x.1)).down, by
          rcases x.2 with ⟨⟨n₁, hn₁⟩, _, hxeq⟩
          have hq : φMap.{u} x.1 = 1 := by rw [← hxeq]; exact hn₁
          have hq' : (QuotientAddGroup.mk ((Multiplicative.toAdd (φTilde.{u} x.1)).down) : QRaw) = 0 := by
            have := congrArg (fun q : QGrp.{u} => (Multiplicative.toAdd q).down) hq
            exact this
          exact (QuotientAddGroup.eq_zero_iff _).mp hq'⟩ : KSub)) :=
      (continuous_uliftDown.comp (φTilde.continuous.comp continuous_subtype_val)).subtype_mk _
    exact continuous_uliftUp.comp (evKFun_isometry.continuous.comp hsub)

-- Piecewise linear loop around [0, 1] × [-1, 1] parameterized by t ∈ [0, 1]
noncomputable def loopU (t : ℝ) : ℝ :=
  if t ≤ 1 / 4 then 4 * t
  else if t ≤ 1 / 2 then 1
  else if t ≤ 3 / 4 then 3 - 4 * t
  else 0

noncomputable def loopV (t : ℝ) : ℝ :=
  if t ≤ 1 / 4 then -1
  else if t ≤ 1 / 2 then 8 * t - 3
  else if t ≤ 3 / 4 then 1
  else 7 - 8 * t

lemma continuous_loopU : Continuous loopU := by
  unfold loopU
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const (by intro t ht; subst ht; norm_num)
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const (by intro t ht; subst ht; norm_num)
  exact Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
    (by intro t ht; subst ht; norm_num)

lemma continuous_loopV : Continuous loopV := by
  unfold loopV
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const (by intro t ht; subst ht; norm_num)
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const (by intro t ht; subst ht; norm_num)
  exact Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
    (by intro t ht; subst ht; norm_num)

noncomputable def loopX (t : ℝ) : XSp.{u} := ULift.up (mkSq (loopU t) (loopV t))

lemma continuous_loopX : Continuous (loopX : ℝ → XSp.{u}) :=
  continuous_uliftUp.comp (continuous_mkSq.comp (continuous_loopU.prodMk continuous_loopV))

lemma loopX_mem_N1 (t : ℝ) (_ht0 : 0 ≤ t) (_ht1 : t ≤ 1) :
    ιMap.{u} (loopX.{u} t) ∈ N1Sub.{u} := by
  change φMap.{u} (ιMap.{u} (loopX.{u} t)) = 1
  change πGrp.{u} (φTilde.{u} (ιMap.{u} (loopX.{u} t))) = 1
  rw [φTilde_ι]
  change Multiplicative.ofAdd (ULift.up (QuotientAddGroup.mk (fTildeRaw (loopX.{u} t).down))) = 1
  suffices h : fTildeRaw (loopX.{u} t).down ∈ KSub by
    have h0 : (QuotientAddGroup.mk (fTildeRaw (loopX.{u} t).down) : QRaw) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr h
    rw [h0]; rfl
  by_cases h1 : t ≤ 1 / 4
  · have hv : (loopX.{u} t).down.1 1 = -1 := by
      simp only [loopX, mkSq, Matrix.cons_val_one, Matrix.cons_val_zero, loopV, if_pos h1, clamp1]
      norm_num
    rw [fTildeRaw_of_x1_eq_neg_one hv]; exact KSub.zero_mem
  · by_cases h2 : t ≤ 1 / 2
    · have hu : (loopX.{u} t).down.1 0 = 1 := by
        simp only [loopX, mkSq, Matrix.cons_val_zero, loopU, if_neg h1, if_pos h2, clamp1]
        norm_num
      exact ⟨(((loopX.{u} t).down.1 1 + 1) / 2 : ℝ), fTildeRaw_of_x0_eq_one hu⟩
    · by_cases h3 : t ≤ 3 / 4
      · have hv : (loopX.{u} t).down.1 1 = 1 := by
          simp only [loopX, mkSq, Matrix.cons_val_one, Matrix.cons_val_zero, loopV,
            if_neg h1, if_neg h2, if_pos h3, clamp1]
          norm_num
        rw [fTildeRaw_of_x1_eq_one hv]; exact KSub.zero_mem
      · have hu : (loopX.{u} t).down.1 0 = 0 := by
          simp only [loopX, mkSq, Matrix.cons_val_zero, loopU,
            if_neg h1, if_neg h2, if_neg h3, clamp1]
          norm_num
        rw [fTildeRaw_of_x0_nonpos (by linarith)]; exact KSub.zero_mem

lemma loopX_zero_mem_NSub : ιMap.{u} (loopX.{u} 0) ∈ NSub.{u} := by
  have hpath : ∀ s : Set.Icc (0 : ℝ) 1,
      ιMap.{u} (ULift.up (mkSq (s.1 - 1) (-1))) ∈ N1Sub.{u} := by
    intro s
    change πGrp (φTilde (ιMap _)) = 1
    rw [φTilde_ι]
    have hv : (mkSq (s.1 - 1) (-1)).1 1 = -1 := by simp [mkSq, clamp1]
    have hf0 := fTildeRaw_of_x1_eq_neg_one hv
    change Multiplicative.ofAdd (ULift.up (QuotientAddGroup.mk (fTildeRaw _))) = 1
    rw [hf0]; rfl
  let p : Set.Icc (0 : ℝ) 1 → N1Sub.{u} :=
    fun s => ⟨ιMap.{u} (ULift.up (mkSq (s.1 - 1) (-1))), hpath s⟩
  have hp_cont : Continuous p := by
    refine (ιMap.continuous.comp (continuous_uliftUp.comp (continuous_mkSq.comp
      (((continuous_subtype_val.sub continuous_const)).prodMk continuous_const)))).subtype_mk _
  have hp0 : p ⟨0, by norm_num, by norm_num⟩ = 1 := by
    ext
    have h0 : ULift.up (mkSq ((0 : ℝ) - 1) (-1)) = x₀Pt.{u} := by
      ext i; fin_cases i <;> simp [x₀Pt, mkSq, clamp1]
    change ιMap.{u} (ULift.up (mkSq ((0 : ℝ) - 1) (-1))) = 1
    rw [h0]; simp [ιMap, ιFun]
  have hp1 : (p ⟨1, by norm_num, by norm_num⟩).1 = ιMap.{u} (loopX.{u} 0) := by
    have h1 : ULift.up (mkSq ((1 : ℝ) - 1) (-1)) = loopX.{u} 0 := by
      ext i; fin_cases i <;> simp [loopX, loopU, loopV, mkSq, clamp1]
    change ιMap.{u} (ULift.up (mkSq ((1 : ℝ) - 1) (-1))) = ιMap.{u} (loopX.{u} 0)
    rw [h1]
  refine ⟨p ⟨1, by norm_num, by norm_num⟩, ?_, hp1⟩
  have hconn : IsConnected (Set.range p) := isConnected_range hp_cont
  have h1 : (1 : N1Sub.{u}) ∈ Set.range p := ⟨⟨0, by norm_num, by norm_num⟩, hp0⟩
  exact hconn.subset_connectedComponent h1 ⟨⟨1, by norm_num, by norm_num⟩, rfl⟩

lemma loopX_mem_NSub (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ιMap.{u} (loopX.{u} t) ∈ NSub.{u} := by
  let q : Set.Icc (0 : ℝ) 1 → N1Sub.{u} := fun s => ⟨ιMap.{u} (loopX.{u} s.1), loopX_mem_N1 s.1 s.2.1 s.2.2⟩
  have hq_cont : Continuous q := (ιMap.continuous.comp (continuous_loopX.comp continuous_subtype_val)).subtype_mk _
  have h0 : q ⟨0, by norm_num, by norm_num⟩ ∈ connectedComponent (1 : N1Sub.{u}) := by
    rcases loopX_zero_mem_NSub.{u} with ⟨y, hy, hy0⟩
    have : q ⟨0, by norm_num, by norm_num⟩ = y := Subtype.ext hy0.symm
    rwa [this]
  have hsub : Set.range q ⊆ connectedComponent (1 : N1Sub.{u}) := by
    have hconn := isConnected_range hq_cont
    rw [connectedComponent_eq h0]
    exact hconn.subset_connectedComponent ⟨⟨0, by norm_num, by norm_num⟩, rfl⟩
  exact ⟨q ⟨t, ht0, ht1⟩, hsub ⟨⟨t, ht0, ht1⟩, rfl⟩, rfl⟩

lemma ψMap_loopX (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (ψMap.{u} ⟨ιMap.{u} (loopX.{u} t), loopX_mem_NSub t ht0 ht1⟩).down =
      ((max 0 (min 1 (4 * t - 1)) : ℝ) : T1) := by
  apply evKFun_eq_of_norm_zero
  change ‖(Multiplicative.toAdd (φTilde.{u} (ιMap.{u} (loopX.{u} t)))).down -
      constERaw ((max 0 (min 1 (4 * t - 1)) : ℝ) : T1)‖ = 0
  rw [φTilde_ι]
  change ‖fTildeRaw (loopX.{u} t).down - constERaw ((max 0 (min 1 (4 * t - 1)) : ℝ) : T1)‖ = 0
  by_cases h1 : t ≤ 1 / 4
  · have hmax : max (0 : ℝ) (min 1 (4 * t - 1)) = 0 := by
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    have hv : (loopX.{u} t).down.1 1 = -1 := by
      simp only [loopX, mkSq, Matrix.cons_val_one, Matrix.cons_val_zero, loopV, if_pos h1, clamp1]
      norm_num
    rw [hmax, fTildeRaw_of_x1_eq_neg_one hv]
    simp only [QuotientAddGroup.mk_zero, constERaw_zero, sub_self, norm_zero]
  · by_cases h2 : t ≤ 1 / 2
    · have hmax : max (0 : ℝ) (min 1 (4 * t - 1)) = 4 * t - 1 := by
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      have hu : (loopX.{u} t).down.1 0 = 1 := by
        simp only [loopX, mkSq, Matrix.cons_val_zero, loopU, if_neg h1, if_pos h2, clamp1]
        norm_num
      have hv : (loopX.{u} t).down.1 1 = 8 * t - 3 := by
        have hbd : |8 * t - 3| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        simp only [loopX, mkSq, Matrix.cons_val_one, Matrix.cons_val_zero, loopV,
          if_neg h1, if_pos h2, clamp1_eq_self hbd]
      have harg : ((loopX.{u} t).down.1 1 + 1) / 2 = 4 * t - 1 := by rw [hv]; ring
      rw [hmax, ← harg]
      exact fTildeRaw_of_x0_eq_one hu
    · have hmax : max (0 : ℝ) (min 1 (4 * t - 1)) = 1 := by
        rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
      have h0 : ((1 : ℝ) : T1) = 0 := AddCircle.coe_period (1 : ℝ)
      rw [hmax, h0, constERaw_zero]
      by_cases h3 : t ≤ 3 / 4
      · have hv : (loopX.{u} t).down.1 1 = 1 := by
          simp only [loopX, mkSq, Matrix.cons_val_one, Matrix.cons_val_zero, loopV,
            if_neg h1, if_neg h2, if_pos h3, clamp1]
          norm_num
        rw [fTildeRaw_of_x1_eq_one hv, sub_self, norm_zero]
      · have hu : (loopX.{u} t).down.1 0 = 0 := by
          simp only [loopX, mkSq, Matrix.cons_val_zero, loopU,
            if_neg h1, if_neg h2, if_neg h3, clamp1]
          norm_num
        rw [fTildeRaw_of_x0_nonpos (by linarith), sub_self, norm_zero]

section Homology
open scoped Simplicial

noncomputable def γSimplex : (TopCat.toSSet.obj (TopCat.of NSub.{u})) _⦋1⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of NSub.{u}) (Opposite.op ⦋1⦌)).symm
    { toFun := fun w => ⟨ιMap.{u} (loopX.{u} (w.1 1)),
        loopX_mem_NSub (w.1 1) (w.2.1 1) (by
          have hsum := w.2.2
          rw [Fin.sum_univ_two] at hsum
          linarith [w.2.1 0])⟩
      continuous_toFun :=
        (ιMap.continuous.comp (continuous_loopX.comp
          ((continuous_apply 1).comp continuous_subtype_val))).subtype_mk _ }

-- ============================================================
-- Part 6: The 1-cocycle on Y = ULift T1 and contradiction
-- ============================================================

abbrev YTop : TopCat.{u} := TopCat.of (ULift.{u} T1)
abbrev RCoeff : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} ℤ)

noncomputable def secT1 (y : T1) : ℝ :=
  Classical.choose (QuotientAddGroup.mk_surjective y)

lemma coe_secT1 (y : T1) : ((secT1 y : ℝ) : T1) = y :=
  Classical.choose_spec (QuotientAddGroup.mk_surjective y)

def v1_0 : stdSimplex ℝ (Fin 2) :=
  ⟨![1, 0], by intro i; fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]⟩

def v1_1 : stdSimplex ℝ (Fin 2) :=
  ⟨![0, 1], by intro i; fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]⟩

def v2_0 : stdSimplex ℝ (Fin 3) :=
  ⟨![1, 0, 0], by intro i; fin_cases i <;> norm_num, by simp [Fin.sum_univ_three]⟩

lemma v1_0_eq : v1_0 = stdSimplex.vertex (S := ℝ) (0 : Fin 2) := by
  apply Subtype.ext
  change (![1, 0] : Fin 2 → ℝ) = Pi.single 0 1
  ext j; fin_cases j <;> rfl

lemma v1_1_eq : v1_1 = stdSimplex.vertex (S := ℝ) (1 : Fin 2) := by
  apply Subtype.ext
  change (![0, 1] : Fin 2 → ℝ) = Pi.single 1 1
  ext j; fin_cases j <;> rfl

lemma map_vertex_eq (f f' : Fin 2 → Fin 3) (a b : Fin 2) (h : f a = f' b) :
    stdSimplex.map (S := ℝ) f (stdSimplex.vertex a) =
      stdSimplex.map (S := ℝ) f' (stdSimplex.vertex b) := by
  rw [stdSimplex.map_vertex, stdSimplex.map_vertex, h]

lemma simplex_simplyConnected (n : ℕ) : SimplyConnectedSpace (stdSimplex ℝ (Fin (n + 1))) := by
  have hconv : Convex ℝ (stdSimplex ℝ (Fin (n + 1))) := convex_stdSimplex ℝ (Fin (n + 1))
  have hne : (stdSimplex ℝ (Fin (n + 1))).Nonempty :=
    ⟨Pi.single 0 1, fun i => by by_cases h : i = 0 <;> simp [h], by simp⟩
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) := hconv.contractibleSpace hne
  infer_instance

lemma simplex_locallyPathConnected (n : ℕ) :
    LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n + 1))) := by
  have hconv : Convex ℝ (stdSimplex ℝ (Fin (n + 1))) := convex_stdSimplex ℝ (Fin (n + 1))
  exact hconv.locallyPathConnectedSpace

noncomputable def liftSimplex {n : ℕ} (v₀ : stdSimplex ℝ (Fin (n + 1)))
    (f : C(stdSimplex ℝ (Fin (n + 1)), T1)) :
    C(stdSimplex ℝ (Fin (n + 1)), ℝ) :=
  have := simplex_simplyConnected n
  have := simplex_locallyPathConnected n
  Classical.choose
    ((AddCircle.isCoveringMap_coe (p := (1 : ℝ))).existsUnique_continuousMap_lifts
      f v₀ (secT1 (f v₀)) (coe_secT1 (f v₀))).exists

lemma liftSimplex_spec {n : ℕ} (v₀ : stdSimplex ℝ (Fin (n + 1)))
    (f : C(stdSimplex ℝ (Fin (n + 1)), T1)) :
    liftSimplex v₀ f v₀ = secT1 (f v₀) ∧
      (fun r : ℝ => (r : T1)) ∘ liftSimplex v₀ f = f :=
  have := simplex_simplyConnected n
  have := simplex_locallyPathConnected n
  Classical.choose_spec
    ((AddCircle.isCoveringMap_coe (p := (1 : ℝ))).existsUnique_continuousMap_lifts
      f v₀ (secT1 (f v₀)) (coe_secT1 (f v₀))).exists

lemma liftSimplex_eq_of_lift {n : ℕ} (v₀ : stdSimplex ℝ (Fin (n + 1)))
    (f : C(stdSimplex ℝ (Fin (n + 1)), T1))
    (g : C(stdSimplex ℝ (Fin (n + 1)), ℝ))
    (hg : (fun r : ℝ => (r : T1)) ∘ g = f) :
    ∀ x, liftSimplex v₀ f x - g x = secT1 (f v₀) - g v₀ := by
  have := simplex_simplyConnected n
  have := simplex_locallyPathConnected n
  let g' : C(stdSimplex ℝ (Fin (n + 1)), ℝ) :=
    ⟨fun x => g x + (secT1 (f v₀) - g v₀), g.continuous.add continuous_const⟩
  have hdiff0 : ((secT1 (f v₀) - g v₀ : ℝ) : T1) = 0 := by
    rw [QuotientAddGroup.mk_sub, coe_secT1]
    have hgv : ((g v₀ : ℝ) : T1) = f v₀ := congrFun hg v₀
    rw [hgv, sub_self]
  have hg' : (fun r : ℝ => (r : T1)) ∘ g' = f := by
    ext x
    change ((g x + (secT1 (f v₀) - g v₀) : ℝ) : T1) = f x
    rw [QuotientAddGroup.mk_add, hdiff0, add_zero]
    exact congrFun hg x
  have hg'0 : g' v₀ = secT1 (f v₀) := by simp [g']
  have huniq := (AddCircle.isCoveringMap_coe (p := (1 : ℝ))).existsUnique_continuousMap_lifts
    f v₀ (secT1 (f v₀)) (coe_secT1 (f v₀))
  have heq : liftSimplex v₀ f = g' := huniq.unique (liftSimplex_spec v₀ f) ⟨hg'0, hg'⟩
  intro x
  have := congrArg (fun k : C(_, ℝ) => k x) heq
  simp [g'] at this
  linarith

noncomputable def simplexToC1 (σ : (TopCat.toSSet.obj YTop.{u}) _⦋1⦌) :
    C(stdSimplex ℝ (Fin 2), T1) :=
  ⟨fun x => ((TopCat.toSSetObjEquiv YTop.{u} (Opposite.op ⦋1⦌) σ) x).down,
    continuous_uliftDown.comp (TopCat.toSSetObjEquiv YTop.{u} (Opposite.op ⦋1⦌) σ).continuous⟩

noncomputable def simplexToC2 (τ : (TopCat.toSSet.obj YTop.{u}) _⦋2⦌) :
    C(stdSimplex ℝ (Fin 3), T1) :=
  ⟨fun x => ((TopCat.toSSetObjEquiv YTop.{u} (Opposite.op ⦋2⦌) τ) x).down,
    continuous_uliftDown.comp (TopCat.toSSetObjEquiv YTop.{u} (Opposite.op ⦋2⦌) τ).continuous⟩

lemma cocycle_int_exists (σ : (TopCat.toSSet.obj YTop.{u}) _⦋1⦌) :
    ∃ k : ℤ, (k : ℝ) = liftSimplex v1_0 (simplexToC1 σ) v1_1 - secT1 (simplexToC1 σ v1_1) := by
  have h0 : ((liftSimplex v1_0 (simplexToC1 σ) v1_1 - secT1 (simplexToC1 σ v1_1) : ℝ) : T1) = 0 := by
    rw [QuotientAddGroup.mk_sub, coe_secT1]
    have h1 := congrFun (liftSimplex_spec v1_0 (simplexToC1 σ)).2 v1_1
    change ((liftSimplex v1_0 (simplexToC1 σ) v1_1 : ℝ) : T1) = simplexToC1 σ v1_1 at h1
    rw [h1, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at h0
  rcases h0 with ⟨k, hk⟩
  exact ⟨k, by simpa using hk⟩

noncomputable def cVal (σ : (TopCat.toSSet.obj YTop.{u}) _⦋1⦌) : ℤ :=
  Classical.choose (cocycle_int_exists σ)

lemma cVal_spec (σ : (TopCat.toSSet.obj YTop.{u}) _⦋1⦌) :
    (cVal σ : ℝ) = liftSimplex v1_0 (simplexToC1 σ) v1_1 - secT1 (simplexToC1 σ v1_1) :=
  Classical.choose_spec (cocycle_int_exists σ)

lemma cVal_of_lift (σ : (TopCat.toSSet.obj YTop.{u}) _⦋1⦌)
    (g : C(stdSimplex ℝ (Fin 2), ℝ))
    (hg : (fun r : ℝ => (r : T1)) ∘ g = simplexToC1 σ) :
    (cVal σ : ℝ) = (g v1_1 - g v1_0) + (secT1 (simplexToC1 σ v1_0) - secT1 (simplexToC1 σ v1_1)) := by
  rw [cVal_spec]
  have h := liftSimplex_eq_of_lift v1_0 (simplexToC1 σ) g hg v1_1
  linarith

noncomputable def cocycleHom :
    ((TopCat.toSSet.obj YTop.{u}).chainComplex RCoeff.{u}).X 1 ⟶ RCoeff.{u} :=
  Sigma.desc fun σ => cVal σ • 𝟙 RCoeff.{u}

lemma ι_cocycleHom (σ : (TopCat.toSSet.obj YTop.{u}) _⦋1⦌) :
    (TopCat.toSSet.obj YTop.{u}).ιChainComplex σ ≫ cocycleHom.{u} = cVal σ • 𝟙 RCoeff.{u} := by
  exact Sigma.ι_desc (fun σ => cVal σ • 𝟙 RCoeff.{u}) _

lemma altSum_zero (a b c : ℤ) (h : a - b + c = 0) :
    ((-1 : ℤ) ^ ((0 : Fin 3) : ℕ)) • (a • 𝟙 RCoeff.{u}) +
      ((-1 : ℤ) ^ ((1 : Fin 3) : ℕ)) • (b • 𝟙 RCoeff.{u}) +
      ((-1 : ℤ) ^ ((2 : Fin 3) : ℕ)) • (c • 𝟙 RCoeff.{u}) = 0 := by
  have hc : c = b - a := by linarith
  subst hc
  have e0 : ((0 : Fin 3) : ℕ) = 0 := rfl
  have e1 : ((1 : Fin 3) : ℕ) = 1 := rfl
  have e2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  rw [e0, e1, e2]
  module

lemma cocycleHom_d :
    ((TopCat.toSSet.obj YTop.{u}).chainComplex RCoeff.{u}).d 2 1 ≫ cocycleHom.{u} = 0 := by
  apply SSet.chainComplex_hom_ext
  intro τ
  rw [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp, comp_zero]
  simp only [Preadditive.zsmul_comp, ι_cocycleHom]
  rw [Fin.sum_univ_three]
  have hsum_z : cVal ((TopCat.toSSet.obj YTop.{u}).δ 0 τ) -
      cVal ((TopCat.toSSet.obj YTop.{u}).δ 1 τ) +
      cVal ((TopCat.toSSet.obj YTop.{u}).δ 2 τ) = 0 := by
    have hreal : ((cVal ((TopCat.toSSet.obj YTop.{u}).δ 0 τ) -
        cVal ((TopCat.toSSet.obj YTop.{u}).δ 1 τ) +
        cVal ((TopCat.toSSet.obj YTop.{u}).δ 2 τ) : ℤ) : ℝ) = 0 := by
      push_cast
      let g := liftSimplex v2_0 (simplexToC2 τ)
      have hs : ∀ (i : Fin 3) (v : stdSimplex ℝ (Fin 2)),
          simplexToC1 ((TopCat.toSSet.obj YTop.{u}).δ i τ) v =
          simplexToC2 τ (stdSimplex.map (SimplexCategory.δ i) v) := fun _ _ => rfl
      have hface : ∀ i : Fin 3,
          (fun r : ℝ => (r : T1)) ∘
            (g.comp ⟨stdSimplex.map (SimplexCategory.δ i), stdSimplex.continuous_map _⟩) =
            simplexToC1 ((TopCat.toSSet.obj YTop.{u}).δ i τ) := by
        intro i
        ext x
        have h1 := congrFun (liftSimplex_spec v2_0 (simplexToC2 τ)).2
          (stdSimplex.map (SimplexCategory.δ i) x)
        exact h1
      rw [cVal_of_lift _ _ (hface 0), cVal_of_lift _ _ (hface 1), cVal_of_lift _ _ (hface 2)]
      have hv00 : stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) v1_0 =
          stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) v1_1 := by
        rw [v1_0_eq, v1_1_eq]
        exact map_vertex_eq _ _ _ _ rfl
      have hv01 : stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) v1_1 =
          stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) v1_1 := by
        rw [v1_1_eq]
        exact map_vertex_eq _ _ _ _ rfl
      have hv10 : stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) v1_0 =
          stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) v1_0 := by
        rw [v1_0_eq]
        exact map_vertex_eq _ _ _ _ rfl
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hs, hv00, hv01, hv10]
      ring
    exact_mod_cast hreal
  exact altSum_zero _ _ _ hsum_z

lemma not_hasRationalIntegralHomology_NSub : ¬ HasRationalIntegralHomology NSub.{u} := by
  intro hrat
  obtain ⟨hmod⟩ := hrat 1 one_pos
  let KN := (TopCat.toSSet.obj (TopCat.of NSub.{u})).chainComplex RCoeff.{u}
  let KY := (TopCat.toSSet.obj YTop.{u}).chainComplex RCoeff.{u}
  let ψTop : TopCat.of NSub.{u} ⟶ YTop.{u} := TopCat.ofHom ψMap.{u}
  let ψSSet : TopCat.toSSet.obj (TopCat.of NSub.{u}) ⟶ TopCat.toSSet.obj YTop.{u} :=
    TopCat.toSSet.map ψTop
  let c : (KY.sc 1).X₂ ⟶ RCoeff.{u} := cocycleHom.{u}
  -- cocycle descends to H₁(Y, R) ⟶ R
  let cBar : KY.homology 1 ⟶ RCoeff.{u} :=
    (KY.sc 1).descHomology ((KY.sc 1).iCycles ≫ c) (by
      rw [← Category.assoc, ShortComplex.toCycles_i]
      have hprev : (ComplexShape.down ℕ).prev 1 = 2 :=
        ComplexShape.prev_eq' _ (by simp)
      have h : ∀ (m : ℕ) (hm : m = 2), KY.d m 1 ≫ cocycleHom.{u} = 0 := by
        rintro _ rfl; exact cocycleHom_d.{u}
      exact h _ hprev)
  -- γSimplex is a 1-cycle in KN
  have hγ_cycle : (TopCat.toSSet.obj (TopCat.of NSub.{u})).ιChainComplex γSimplex.{u} ≫
      KN.d 1 0 = 0 := by
    rw [SSet.ιChainComplex_d]
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul, one_zsmul]
    have hδeq : (TopCat.toSSet.obj (TopCat.of NSub.{u})).δ 0 γSimplex.{u} =
        (TopCat.toSSet.obj (TopCat.of NSub.{u})).δ 1 γSimplex.{u} := by
      apply (TopCat.toSSetObjEquiv (TopCat.of NSub.{u}) (Opposite.op ⦋0⦌)).injective
      apply ContinuousMap.ext
      intro x
      have hv0 : (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) x).1 1 = 1 := by
        have hx0 : x.1 0 = 1 := by
          have := x.2.2; simpa using this
        change FunOnFinite.linearMap ℝ ℝ (SimplexCategory.δ (0 : Fin 2)) x.1 1 = 1
        rw [FunOnFinite.linearMap_apply_apply]
        simp [Finset.sum_filter, SimplexCategory.δ, hx0]
        change (0 : Fin 2).succAbove 0 = 1
        decide
      have hv1 : (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) x).1 1 = 0 := by
        change FunOnFinite.linearMap ℝ ℝ (SimplexCategory.δ (1 : Fin 2)) x.1 1 = 0
        rw [FunOnFinite.linearMap_apply_apply]
        simp [Finset.sum_filter, SimplexCategory.δ]
        intro h
        exfalso
        revert h
        change (1 : Fin 2).succAbove 0 ≠ 1
        decide
      have hloop : loopX.{u} 1 = loopX.{u} 0 := by
        ext i; fin_cases i <;> simp [loopX, loopU, loopV, mkSq, clamp1] <;> norm_num
      apply Subtype.ext
      change ιMap.{u} (loopX.{u} ((stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) x).1 1)) =
        ιMap.{u} (loopX.{u} ((stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) x).1 1))
      rw [hv0, hv1, hloop]
    rw [hδeq, add_neg_cancel]
  let ιγ : RCoeff.{u} ⟶ (KN.sc 1).X₂ :=
    (TopCat.toSSet.obj (TopCat.of NSub.{u})).ιChainComplex γSimplex.{u}
  have hγ_cycle' : ιγ ≫ (KN.sc 1).g = 0 := by
    have hnext : (ComplexShape.down ℕ).next 1 = 0 :=
      ComplexShape.next_eq' _ (by simp)
    have h : ∀ (m : ℕ) (hm : m = 0),
        (TopCat.toSSet.obj (TopCat.of NSub.{u})).ιChainComplex γSimplex.{u} ≫ KN.d 1 m = 0 := by
      rintro _ rfl; exact hγ_cycle
    exact h _ hnext
  let zγ : RCoeff.{u} ⟶ (KN.sc 1).cycles :=
    (KN.sc 1).liftCycles ιγ hγ_cycle'
  let hγ : RCoeff.{u} ⟶ KN.homology 1 := zγ ≫ (KN.sc 1).homologyπ
  let ψSC : KN.sc 1 ⟶ KY.sc 1 :=
    (HomologicalComplex.shortComplexFunctor AddCommGrpCat.{u} (ComplexShape.down ℕ) 1).map
      (SSet.chainComplexMap ψSSet RCoeff.{u})
  let Φ : KN.homology 1 ⟶ RCoeff.{u} :=
    ShortComplex.homologyMap ψSC ≫ cBar
  -- Compute hγ ≫ Φ = 𝟙 RCoeff
  have hcomp : hγ ≫ Φ = 𝟙 RCoeff.{u} := by
    calc hγ ≫ Φ
        = zγ ≫ (KN.sc 1).homologyπ ≫ ShortComplex.homologyMap ψSC ≫ cBar := by
          simp only [hγ, Φ]; exact Category.assoc _ _ _
      _ = zγ ≫ ShortComplex.cyclesMap ψSC ≫ (KY.sc 1).homologyπ ≫ cBar := by
          rw [ShortComplex.homologyπ_naturality_assoc]
      _ = zγ ≫ ShortComplex.cyclesMap ψSC ≫ (KY.sc 1).iCycles ≫ c := by
          dsimp only [cBar]
          rw [ShortComplex.π_descHomology]
      _ = zγ ≫ (KN.sc 1).iCycles ≫ ψSC.τ₂ ≫ c := by
          rw [ShortComplex.cyclesMap_i_assoc]
      _ = ιγ ≫ ψSC.τ₂ ≫ c := by
          dsimp only [zγ]
          rw [ShortComplex.liftCycles_i_assoc]
      _ = (TopCat.toSSet.obj (TopCat.of NSub.{u})).ιChainComplex γSimplex.{u} ≫
            (SSet.chainComplexMap ψSSet RCoeff.{u}).f 1 ≫ cocycleHom.{u} := rfl
      _ = (TopCat.toSSet.obj YTop.{u}).ιChainComplex (ψSSet.app (Opposite.op ⦋1⦌) γSimplex.{u}) ≫
            cocycleHom.{u} := by
          rw [SSet.ι_chainComplexMap_f_assoc]
      _ = cVal (ψSSet.app (Opposite.op ⦋1⦌) γSimplex.{u}) • 𝟙 RCoeff.{u} := by
          exact Sigma.ι_desc (fun σ => cVal σ • 𝟙 RCoeff.{u}) _
      _ = 𝟙 RCoeff.{u} := by
          have hc1 : cVal (ψSSet.app (Opposite.op ⦋1⦌) γSimplex.{u}) = 1 := by
            let g : C(stdSimplex ℝ (Fin 2), ℝ) :=
              ⟨fun w => max 0 (min 1 (4 * w.1 1 - 1)),
                continuous_const.max (continuous_const.min
                  ((continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)).sub
                    continuous_const))⟩
            have hg : (fun r : ℝ => (r : T1)) ∘ g =
                simplexToC1 (ψSSet.app (Opposite.op ⦋1⦌) γSimplex.{u}) := by
              ext w
              have hw0 : 0 ≤ w.1 1 := w.2.1 1
              have hw1 : w.1 1 ≤ 1 := by
                have hsum := w.2.2; rw [Fin.sum_univ_two] at hsum; linarith [w.2.1 0]
              exact (ψMap_loopX (w.1 1) hw0 hw1).symm
            have hr := cVal_of_lift (ψSSet.app (Opposite.op ⦋1⦌) γSimplex.{u}) g hg
            have heq01 : simplexToC1 (ψSSet.app (Opposite.op ⦋1⦌) γSimplex.{u}) v1_0 =
                simplexToC1 (ψSSet.app (Opposite.op ⦋1⦌) γSimplex.{u}) v1_1 := by
              have h0 := congrFun hg v1_0
              have h1 := congrFun hg v1_1
              rw [← h0, ← h1]
              have hg0 : g v1_0 = 0 := by simp [g, v1_0]
              have hg1 : g v1_1 = 1 := by simp [g, v1_1]; norm_num
              change ((g v1_0 : ℝ) : T1) = ((g v1_1 : ℝ) : T1)
              rw [hg0, hg1]
              exact (AddCircle.coe_period (1 : ℝ)).symm
            rw [heq01, sub_self, add_zero] at hr
            have hg0 : g v1_0 = 0 := by simp [g, v1_0]
            have hg1 : g v1_1 = 1 := by simp [g, v1_1]; norm_num
            rw [hg0, hg1, sub_zero] at hr
            exact_mod_cast hr
          rw [hc1, one_zsmul]
  -- Now contradict Module ℚ on KN.homology 1
  let : Module ℚ (KN.homology 1) := hmod
  let x : KN.homology 1 := hγ (ULift.up (1 : ℤ))
  have hΦx : Φ x = ULift.up (1 : ℤ) := by
    have := congrArg (fun f : RCoeff.{u} ⟶ RCoeff.{u} => f (ULift.up (1 : ℤ))) hcomp
    simpa [x] using this
  let y : KN.homology 1 := ((2 : ℚ)⁻¹ : ℚ) • x
  have h2y : (2 : ℕ) • y = x := by
    change (2 : ℕ) • (((2 : ℚ)⁻¹ : ℚ) • x) = x
    rw [← Nat.cast_smul_eq_nsmul ℚ 2, smul_smul]
    norm_num
  have hΦ2y : Φ ((2 : ℕ) • y) = (2 : ℕ) • Φ y := map_nsmul Φ.hom 2 y
  rw [h2y, hΦx] at hΦ2y
  have h12 : (1 : ℤ) = 2 * (Φ y).down := by
    have := congrArg ULift.down hΦ2y
    simpa [two_nsmul, two_mul] using this
  omega

end Homology

end OMA.P_mo_339252

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_339252.main) := by
  intro hmain
  have h := hmain OMA.P_mo_339252.XSp ⟨OMA.P_mo_339252.sqCWComplex⟩ OMA.P_mo_339252.x₀Pt
    OMA.P_mo_339252.GFree OMA.P_mo_339252.ιMap OMA.P_mo_339252.isReducedFree_GFree
    OMA.P_mo_339252.NSub OMA.P_mo_339252.isConnected_NSub OMA.P_mo_339252.normal_NSub
    OMA.P_mo_339252.isClosed_NSub OMA.P_mo_339252.exists_embedding_GFree_NSub
    OMA.P_mo_339252.hasRationalIntegralHomology_XSp
  exact OMA.P_mo_339252.not_hasRationalIntegralHomology_NSub h

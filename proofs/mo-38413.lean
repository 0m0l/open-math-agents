import OMAStatements.S_mo_38413

namespace MO38413

noncomputable section

section -- TorusEmbedding.lean


open Set Filter Topology

/-! ### Part 1: Piecewise-linear rescalings `[0, 9] ≃ [-2, 2]` and `[0, 4] ≃ [-2, 2]` -/

/-- Piecewise-linear strictly increasing bijection sending `[0, 9]` to `[-2, 2]`
and `(1, 2)` to `(-1, 1)`. -/
def uMap (x : ℝ) : ℝ :=
  if x ≤ 1 then x - 2
  else if x ≤ 2 then 2 * x - 3
  else (x - 2) / 7 + 1

/-- Inverse of `uMap`. -/
def uMapInv (u : ℝ) : ℝ :=
  if u ≤ -1 then u + 2
  else if u ≤ 1 then (u + 3) / 2
  else 7 * (u - 1) + 2

/-- Piecewise-linear strictly increasing bijection sending `[0, 4]` to `[-2, 2]`
and `(1, 2)` to `(-1, 1)`. -/
def vMap (y : ℝ) : ℝ :=
  if y ≤ 1 then y - 2
  else if y ≤ 2 then 2 * y - 3
  else (y - 2) / 2 + 1

/-- Inverse of `vMap`. -/
def vMapInv (v : ℝ) : ℝ :=
  if v ≤ -1 then v + 2
  else if v ≤ 1 then (v + 3) / 2
  else 2 * (v - 1) + 2

lemma uMapInv_uMap (x : ℝ) : uMapInv (uMap x) = x := by
  unfold uMap uMapInv
  split_ifs <;> linarith

lemma uMap_uMapInv (u : ℝ) : uMap (uMapInv u) = u := by
  unfold uMap uMapInv
  split_ifs <;> linarith

lemma vMapInv_vMap (y : ℝ) : vMapInv (vMap y) = y := by
  unfold vMap vMapInv
  split_ifs <;> linarith

lemma vMap_vMapInv (v : ℝ) : vMap (vMapInv v) = v := by
  unfold vMap vMapInv
  split_ifs <;> linarith

lemma uMap_injective : Function.Injective uMap :=
  Function.LeftInverse.injective uMapInv_uMap

lemma vMap_injective : Function.Injective vMap :=
  Function.LeftInverse.injective vMapInv_vMap

private lemma continuous_piecewise3 {a b : ℝ} (hab : a ≤ b) {f₁ f₂ f₃ : ℝ → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hf₃ : Continuous f₃)
    (h12 : f₁ a = f₂ a) (h23 : f₂ b = f₃ b) :
    Continuous (fun x => if x ≤ a then f₁ x else if x ≤ b then f₂ x else f₃ x) := by
  let g : ℝ → ℝ := fun x => if x ≤ a then f₁ x else if x ≤ b then f₂ x else f₃ x
  have h1 : ContinuousOn g (Iic a) :=
    hf₁.continuousOn.congr fun x hx => by simp only [g, mem_Iic.mp hx, ↓reduceIte]
  have h2 : ContinuousOn g (Icc a b) :=
    hf₂.continuousOn.congr fun x hx => by
      dsimp only [g]
      split_ifs with hxa hxb
      · have : x = a := le_antisymm hxa hx.1
        rw [this, h12]
      · rfl
      · exact absurd hx.2 hxb
  have h3 : ContinuousOn g (Ici b) :=
    hf₃.continuousOn.congr fun x hx => by
      dsimp only [g]
      split_ifs with hxa hxb
      · have hxb' : x = b := le_antisymm (hxa.trans hab) hx
        have hxa' : x = a := le_antisymm hxa (by linarith)
        rw [hxa', h12, ← hxa', hxb', h23]
      · have : x = b := le_antisymm hxb hx
        rw [this, h23]
      · rfl
  have h12_on : ContinuousOn g (Iic a ∪ Icc a b) := h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc
  have h123_on : ContinuousOn g ((Iic a ∪ Icc a b) ∪ Ici b) :=
    h12_on.union_of_isClosed h3 (isClosed_Iic.union isClosed_Icc) isClosed_Ici
  have huniv : (Iic a ∪ Icc a b) ∪ Ici b = univ := by
    ext x; simp only [mem_union, mem_Iic, mem_Icc, mem_Ici, mem_univ, iff_true]
    by_cases hxa : x ≤ a
    · exact Or.inl (Or.inl hxa)
    · by_cases hxb : x ≤ b
      · exact Or.inl (Or.inr ⟨le_of_not_ge hxa, hxb⟩)
      · exact Or.inr (le_of_not_ge hxb)
  rw [huniv] at h123_on
  exact continuousOn_univ.mp h123_on

lemma continuous_uMap : Continuous uMap :=
  continuous_piecewise3 (by norm_num) (by fun_prop) (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)

lemma continuous_uMapInv : Continuous uMapInv :=
  continuous_piecewise3 (by norm_num) (by fun_prop) (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)

lemma continuous_vMap : Continuous vMap :=
  continuous_piecewise3 (by norm_num) (by fun_prop) (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)

lemma continuous_vMapInv : Continuous vMapInv :=
  continuous_piecewise3 (by norm_num) (by fun_prop) (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)

/-! ### Part 2: Piecewise-linear unit-square perimeter `∂([-1, 1]²) ≃ AddCircle (1 : ℝ)` -/

/-- The boundary `∂([-1, 1]²)` of the unit `L∞` square. -/
def sqBdy : Set (ℝ × ℝ) := {w | max |w.1| |w.2| = 1}

/-- Real perimeter coordinate in `[0, 1)` on `sqBdy`. -/
def sqPerimReal (w : ℝ × ℝ) : ℝ :=
  if w.2 = -1 then (w.1 + 1) / 8
  else if w.1 = 1 then 1 / 4 + (w.2 + 1) / 8
  else if w.2 = 1 then 1 / 2 + (1 - w.1) / 8
  else 3 / 4 + (1 - w.2) / 8

/-- Perimeter coordinate in `AddCircle (1 : ℝ)`. -/
def sqPerim (w : ℝ × ℝ) : AddCircle (1 : ℝ) :=
  (sqPerimReal w : AddCircle (1 : ℝ))

/-- Inverse parametrization `[0, 1] → sqBdy`, extended `1`-periodically to `ℝ`. -/
def sqPerimInv01 (s : ℝ) : ℝ × ℝ :=
  if s ≤ 1 / 4 then (8 * s - 1, -1)
  else if s ≤ 1 / 2 then (1, 8 * s - 3)
  else if s ≤ 3 / 4 then (5 - 8 * s, 1)
  else (-1, 7 - 8 * s)

def sqPerimInv (t : ℝ) : ℝ × ℝ :=
  sqPerimInv01 (Int.fract t)

lemma mem_sqBdy_iff {w : ℝ × ℝ} :
    w ∈ sqBdy ↔ (-1 ≤ w.1 ∧ w.1 ≤ 1 ∧ -1 ≤ w.2 ∧ w.2 ≤ 1) ∧
      (w.2 = -1 ∨ w.1 = 1 ∨ w.2 = 1 ∨ w.1 = -1) := by
  simp only [sqBdy, mem_ofPred_eq]
  constructor
  · intro h
    have h1 : |w.1| ≤ 1 := h ▸ le_max_left _ _
    have h2 : |w.2| ≤ 1 := h ▸ le_max_right _ _
    rw [abs_le] at h1 h2
    refine ⟨⟨h1.1, h1.2, h2.1, h2.2⟩, ?_⟩
    rcases max_choice |w.1| |w.2| with hm | hm
    · rw [hm] at h
      rcases eq_or_eq_neg_of_abs_eq h with ha | ha
      · exact Or.inr (Or.inl ha)
      · exact Or.inr (Or.inr (Or.inr ha))
    · rw [hm] at h
      rcases eq_or_eq_neg_of_abs_eq h with hb | hb
      · exact Or.inr (Or.inr (Or.inl hb))
      · exact Or.inl hb
  · rintro ⟨⟨ha1, ha2, hb1, hb2⟩, hc⟩
    have h1 : |w.1| ≤ 1 := abs_le.mpr ⟨ha1, ha2⟩
    have h2 : |w.2| ≤ 1 := abs_le.mpr ⟨hb1, hb2⟩
    refine le_antisymm (max_le h1 h2) ?_
    rcases hc with hb | ha | hb | ha
    · rw [hb]; exact le_max_of_le_right (by norm_num)
    · rw [ha]; exact le_max_of_le_left (by norm_num)
    · rw [hb]; exact le_max_of_le_right (by norm_num)
    · rw [ha]; exact le_max_of_le_left (by norm_num)

lemma sqPerimReal_mem_Ico {w : ℝ × ℝ} (hw : w ∈ sqBdy) :
    sqPerimReal w ∈ Ico (0 : ℝ) 1 := by
  obtain ⟨⟨ha1, ha2, hb1, hb2⟩, _⟩ := mem_sqBdy_iff.mp hw
  unfold sqPerimReal
  split_ifs with h1 h2 h3
  · constructor <;> linarith
  · constructor <;> linarith
  · constructor <;> linarith
  · have hb1' : -1 < w.2 := lt_of_le_of_ne hb1 (Ne.symm h1)
    have hb2' : w.2 < 1 := lt_of_le_of_ne hb2 h3
    constructor <;> linarith

lemma sqPerimInv01_sqPerimReal {w : ℝ × ℝ} (hw : w ∈ sqBdy) :
    sqPerimInv01 (sqPerimReal w) = w := by
  obtain ⟨⟨ha1, ha2, hb1, hb2⟩, hc⟩ := mem_sqBdy_iff.mp hw
  by_cases h1 : w.2 = -1
  · have hr : sqPerimReal w = (w.1 + 1) / 8 := by simp [sqPerimReal, h1]
    rw [hr]; unfold sqPerimInv01
    rw [if_pos (by linarith)]
    exact Prod.ext (by ring) h1.symm
  · by_cases h2 : w.1 = 1
    · have hb1' : -1 < w.2 := lt_of_le_of_ne hb1 (Ne.symm h1)
      have hr : sqPerimReal w = 1 / 4 + (w.2 + 1) / 8 := by simp [sqPerimReal, h1, h2]
      rw [hr]; unfold sqPerimInv01
      rw [if_neg (by linarith), if_pos (by linarith)]
      exact Prod.ext h2.symm (by ring)
    · by_cases h3 : w.2 = 1
      · have ha2' : w.1 < 1 := lt_of_le_of_ne ha2 h2
        have hr : sqPerimReal w = 1 / 2 + (1 - w.1) / 8 := by
          unfold sqPerimReal; rw [if_neg h1, if_neg h2, if_pos h3]
        rw [hr]; unfold sqPerimInv01
        rw [if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]
        exact Prod.ext (by ring) h3.symm
      · have h4 : w.1 = -1 := by
          rcases hc with h | h | h | h
          · exact absurd h h1
          · exact absurd h h2
          · exact absurd h h3
          · exact h
        have hb2' : w.2 < 1 := lt_of_le_of_ne hb2 h3
        have hr : sqPerimReal w = 3 / 4 + (1 - w.2) / 8 := by simp [sqPerimReal, h1, h2, h3]
        rw [hr]; unfold sqPerimInv01
        rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
        exact Prod.ext h4.symm (by ring)

lemma sqPerim_injOn : InjOn sqPerim sqBdy := by
  intro w₁ hw₁ w₂ hw₂ heq
  have h1 := sqPerimReal_mem_Ico hw₁
  have h2 := sqPerimReal_mem_Ico hw₂
  have hq : (sqPerimReal w₁ : AddCircle (1 : ℝ)) = (sqPerimReal w₂ : AddCircle (1 : ℝ)) := heq
  rw [QuotientAddGroup.eq] at hq
  obtain ⟨k, hk⟩ := hq
  simp only [zsmul_eq_mul, mul_one] at hk
  have hk0 : k = 0 := by
    have hlt1 : (k : ℝ) < 1 := by linarith [h1.1, h1.2, h2.1, h2.2]
    have hgt1 : (-1 : ℝ) < (k : ℝ) := by linarith [h1.1, h1.2, h2.1, h2.2]
    have hk_lt : k < 1 := by exact_mod_cast hlt1
    have hk_gt : -1 < k := by exact_mod_cast hgt1
    omega
  have hreal : sqPerimReal w₁ = sqPerimReal w₂ := by rw [hk0] at hk; simp at hk; linarith
  rw [← sqPerimInv01_sqPerimReal hw₁, hreal, sqPerimInv01_sqPerimReal hw₂]

lemma continuousOn_sqPerim : ContinuousOn sqPerim sqBdy := by
  let E1 : Set (ℝ × ℝ) := sqBdy ∩ {w | w.2 = -1}
  let E2 : Set (ℝ × ℝ) := sqBdy ∩ {w | w.1 = 1}
  let E3 : Set (ℝ × ℝ) := sqBdy ∩ {w | w.2 = 1}
  let E4 : Set (ℝ × ℝ) := sqBdy ∩ {w | w.1 = -1}
  have hsq_cl : IsClosed sqBdy :=
    isClosed_eq (continuous_fst.abs.max continuous_snd.abs) continuous_const
  have hE1_cl : IsClosed E1 := hsq_cl.inter (isClosed_eq continuous_snd continuous_const)
  have hE2_cl : IsClosed E2 := hsq_cl.inter (isClosed_eq continuous_fst continuous_const)
  have hE3_cl : IsClosed E3 := hsq_cl.inter (isClosed_eq continuous_snd continuous_const)
  have hE4_cl : IsClosed E4 := hsq_cl.inter (isClosed_eq continuous_fst continuous_const)
  have hcoe : Continuous (fun r : ℝ => (r : AddCircle (1 : ℝ))) := continuous_quotient_mk'
  have hE1 : ContinuousOn sqPerim E1 := by
    refine (hcoe.comp (by fun_prop : Continuous fun w : ℝ × ℝ => (w.1 + 1) / 8)).continuousOn.congr ?_
    intro w ⟨_, hw⟩
    change w.2 = -1 at hw
    simp only [sqPerim, sqPerimReal, hw, ↓reduceIte, Function.comp_apply]
  have hE2 : ContinuousOn sqPerim E2 := by
    refine (hcoe.comp (by fun_prop : Continuous fun w : ℝ × ℝ => 1 / 4 + (w.2 + 1) / 8)).continuousOn.congr ?_
    intro w ⟨_, hw⟩
    change w.1 = 1 at hw
    simp only [sqPerim, sqPerimReal, hw, ↓reduceIte, Function.comp_apply]
    split_ifs with hb
    · rw [hb]; norm_num
    · rfl
  have hE3 : ContinuousOn sqPerim E3 := by
    refine (hcoe.comp (by fun_prop : Continuous fun w : ℝ × ℝ => 1 / 2 + (1 - w.1) / 8)).continuousOn.congr ?_
    intro w ⟨_, hw⟩
    change w.2 = 1 at hw
    simp only [sqPerim, sqPerimReal, hw, ↓reduceIte, Function.comp_apply]
    split_ifs with hb ha
    · norm_num at hb
    · rw [ha]; norm_num
    · rfl
  have hE4 : ContinuousOn sqPerim E4 := by
    refine (hcoe.comp (by fun_prop : Continuous fun w : ℝ × ℝ => 3 / 4 + (1 - w.2) / 8)).continuousOn.congr ?_
    intro w ⟨_, hw⟩
    change w.1 = -1 at hw
    simp only [sqPerim, sqPerimReal, hw, Function.comp_apply]
    split_ifs with hb ha hb'
    · rw [hb]
      rw [show ((-1 + 1 : ℝ) / 8 : ℝ) = 0 by norm_num,
          show (3 / 4 + (1 - (-1 : ℝ)) / 8 : ℝ) = 1 by norm_num]
      exact (AddCircle.coe_period (1 : ℝ)).symm
    · norm_num at ha
    · rw [hb']; norm_num
    · rfl
  have hunion : sqBdy = (E1 ∪ E2) ∪ (E3 ∪ E4) := by
    ext w
    constructor
    · intro hw
      rcases (mem_sqBdy_iff.mp hw).2 with h | h | h | h
      · exact Or.inl (Or.inl ⟨hw, h⟩)
      · exact Or.inl (Or.inr ⟨hw, h⟩)
      · exact Or.inr (Or.inl ⟨hw, h⟩)
      · exact Or.inr (Or.inr ⟨hw, h⟩)
    · rintro ((⟨hw, _⟩ | ⟨hw, _⟩) | (⟨hw, _⟩ | ⟨hw, _⟩)) <;> exact hw
  rw [hunion]
  exact (hE1.union_of_isClosed hE2 hE1_cl hE2_cl).union_of_isClosed
    (hE3.union_of_isClosed hE4 hE3_cl hE4_cl) (hE1_cl.union hE2_cl) (hE3_cl.union hE4_cl)

lemma continuousOn_sqPerimInv01 : ContinuousOn sqPerimInv01 (Icc 0 1) := by
  have h1 : ContinuousOn sqPerimInv01 (Icc 0 (1 / 4)) :=
    (by fun_prop : Continuous fun s : ℝ => (8 * s - 1, (-1 : ℝ))).continuousOn.congr fun s hs => by
      simp only [sqPerimInv01, hs.2, ↓reduceIte]
  have h2 : ContinuousOn sqPerimInv01 (Icc (1 / 4) (1 / 2)) :=
    (by fun_prop : Continuous fun s : ℝ => ((1 : ℝ), 8 * s - 3)).continuousOn.congr fun s hs => by
      unfold sqPerimInv01
      by_cases h1' : s ≤ 1 / 4
      · rw [if_pos h1']
        have : s = 1 / 4 := le_antisymm h1' hs.1
        rw [this]; norm_num
      · rw [if_neg h1', if_pos hs.2]
  have h3 : ContinuousOn sqPerimInv01 (Icc (1 / 2) (3 / 4)) :=
    (by fun_prop : Continuous fun s : ℝ => (5 - 8 * s, (1 : ℝ))).continuousOn.congr fun s hs => by
      unfold sqPerimInv01
      rw [if_neg (by linarith [hs.1])]
      by_cases h2' : s ≤ 1 / 2
      · rw [if_pos h2']
        have : s = 1 / 2 := le_antisymm h2' hs.1
        rw [this]; norm_num
      · rw [if_neg h2', if_pos hs.2]
  have h4 : ContinuousOn sqPerimInv01 (Icc (3 / 4) 1) :=
    (by fun_prop : Continuous fun s : ℝ => ((-1 : ℝ), 7 - 8 * s)).continuousOn.congr fun s hs => by
      unfold sqPerimInv01
      rw [if_neg (by linarith [hs.1]), if_neg (by linarith [hs.1])]
      by_cases h3' : s ≤ 3 / 4
      · rw [if_pos h3']
        have : s = 3 / 4 := le_antisymm h3' hs.1
        rw [this]; norm_num
      · rw [if_neg h3']
  have h12 := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  have h34 := h3.union_of_isClosed h4 isClosed_Icc isClosed_Icc
  have hall := h12.union_of_isClosed h34 (isClosed_Icc.union isClosed_Icc) (isClosed_Icc.union isClosed_Icc)
  refine hall.mono fun s hs => ?_
  by_cases hs1 : s ≤ 1 / 4
  · exact Or.inl (Or.inl ⟨hs.1, hs1⟩)
  · by_cases hs2 : s ≤ 1 / 2
    · exact Or.inl (Or.inr ⟨le_of_not_ge hs1, hs2⟩)
    · by_cases hs3 : s ≤ 3 / 4
      · exact Or.inr (Or.inl ⟨le_of_not_ge hs2, hs3⟩)
      · exact Or.inr (Or.inr ⟨le_of_not_ge hs3, hs.2⟩)

lemma sqPerimInv_add_int (t : ℝ) (k : ℤ) : sqPerimInv (t + k) = sqPerimInv t := by
  simp only [sqPerimInv, Int.fract_add_intCast]

lemma continuous_sqPerimInv : Continuous sqPerimInv := by
  rw [continuous_iff_continuousAt]
  intro t
  let k : ℤ := ⌊t⌋
  have h_Icc : ∀ m : ℤ, ContinuousOn sqPerimInv (Icc (m : ℝ) (m + 1 : ℝ)) := by
    intro m
    have hcomp : ContinuousOn (fun x : ℝ => sqPerimInv01 (x - m)) (Icc (m : ℝ) (m + 1 : ℝ)) :=
      continuousOn_sqPerimInv01.comp (continuous_id.sub continuous_const).continuousOn
        fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine hcomp.congr fun x hx => ?_
    by_cases htop : x = (m : ℝ) + 1
    · rw [htop]
      have hf : Int.fract ((m : ℝ) + 1) = 0 := by
        rw [show (m : ℝ) + 1 = ((m + 1 : ℤ) : ℝ) by push_cast; ring, Int.fract_intCast]
      simp only [sqPerimInv, hf]
      have hsub : (m : ℝ) + 1 - (m : ℝ) = 1 := by ring
      rw [hsub]
      norm_num [sqPerimInv01]
    · have hlt : x < (m : ℝ) + 1 := lt_of_le_of_ne hx.2 htop
      have hfl : ⌊x⌋ = m := Int.floor_eq_iff.mpr ⟨hx.1, hlt⟩
      simp only [sqPerimInv, Int.fract, hfl]
  have hpair : ContinuousOn sqPerimInv (Icc ((k - 1 : ℤ) : ℝ) (k : ℝ) ∪ Icc (k : ℝ) ((k + 1 : ℤ) : ℝ)) := by
    have hL := h_Icc (k - 1)
    have hR := h_Icc k
    have heqL : ((k - 1 : ℤ) : ℝ) + 1 = (k : ℝ) := by push_cast; ring
    have heqR : (k : ℝ) + 1 = ((k + 1 : ℤ) : ℝ) := by push_cast; ring
    rw [heqL] at hL; rw [heqR] at hR
    exact hL.union_of_isClosed hR isClosed_Icc isClosed_Icc
  have hnhds : (Icc ((k - 1 : ℤ) : ℝ) (k : ℝ) ∪ Icc (k : ℝ) ((k + 1 : ℤ) : ℝ)) ∈ 𝓝 t := by
    have hsub : Ioo ((k - 1 : ℤ) : ℝ) ((k + 1 : ℤ) : ℝ) ⊆
        Icc ((k - 1 : ℤ) : ℝ) (k : ℝ) ∪ Icc (k : ℝ) ((k + 1 : ℤ) : ℝ) := by
      intro x hx
      by_cases hxk : x ≤ (k : ℝ)
      · exact Or.inl ⟨hx.1.le, hxk⟩
      · exact Or.inr ⟨le_of_not_ge hxk, hx.2.le⟩
    refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds ?_) hsub
    have hlo : (k : ℝ) ≤ t := Int.floor_le t
    have hhi : t < (k : ℝ) + 1 := Int.lt_floor_add_one t
    exact ⟨by push_cast; linarith, by push_cast; linarith⟩
  exact hpair.continuousAt hnhds

lemma sqPerimInv_mem_sqBdy (t : ℝ) : sqPerimInv t ∈ sqBdy := by
  rw [mem_sqBdy_iff]
  have h0 : 0 ≤ Int.fract t := Int.fract_nonneg t
  have h1 : Int.fract t < 1 := Int.fract_lt_one t
  unfold sqPerimInv sqPerimInv01
  split_ifs with ha hb hc
  · exact ⟨⟨by linarith, by linarith, by norm_num, by norm_num⟩, Or.inl rfl⟩
  · exact ⟨⟨by norm_num, by norm_num, by linarith, by linarith⟩, Or.inr (Or.inl rfl)⟩
  · exact ⟨⟨by linarith, by linarith, by norm_num, by norm_num⟩, Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨⟨by norm_num, by norm_num, by linarith, by linarith⟩, Or.inr (Or.inr (Or.inr rfl))⟩

lemma sqPerim_sqPerimInv (t : ℝ) : sqPerim (sqPerimInv t) = (t : AddCircle (1 : ℝ)) := by
  set s := Int.fract t
  have h0 : 0 ≤ s := Int.fract_nonneg t
  have h1 : s < 1 := Int.fract_lt_one t
  have hreal : sqPerimReal (sqPerimInv t) = s := by
    change sqPerimReal (sqPerimInv01 s) = s
    unfold sqPerimInv01
    by_cases hs1 : s ≤ 1 / 4
    · rw [if_pos hs1]; simp [sqPerimReal]
    · by_cases hs2 : s ≤ 1 / 2
      · rw [if_neg hs1, if_pos hs2]
        unfold sqPerimReal; dsimp only
        rw [if_neg (by linarith), if_pos rfl]; ring
      · by_cases hs3 : s ≤ 3 / 4
        · rw [if_neg hs1, if_neg hs2, if_pos hs3]
          unfold sqPerimReal; dsimp only
          rw [if_neg (by norm_num), if_neg (by linarith), if_pos rfl]; ring
        · rw [if_neg hs1, if_neg hs2, if_neg hs3]
          unfold sqPerimReal; dsimp only
          rw [if_neg (by linarith), if_neg (by norm_num), if_neg (by linarith)]; ring
  simp only [sqPerim, hreal]
  rw [QuotientAddGroup.eq]
  refine ⟨⌊t⌋, ?_⟩
  simp only [s, Int.fract, zsmul_eq_mul, mul_one]
  ring

/-! ### Part 3: Closed prism torus `inClosedBox` and explicit torus embedding `torusMap` / `torusInv` -/

/-- The closed genus-1 prism boundary of width `9` (without the top puncture removed). -/
def inClosedBox (q : (ℝ × ℝ) × ℝ) : Prop :=
  let x := q.1.1; let y := q.1.2; let z := q.2
  (0 ≤ x ∧ x ≤ 9 ∧ 0 ≤ y ∧ y ≤ 4 ∧ 0 ≤ z ∧ z ≤ 1) ∧
    ¬ OMA.S_mo_38413.inOpenSquare 0 q.1 ∧
    (z = 0 ∨ z = 1 ∨ x = 0 ∨ x = 9 ∨ y = 0 ∨ y = 4 ∨ OMA.S_mo_38413.onSquareRim 0 q.1)

lemma surface11_inClosedBox (q : OMA.S_mo_38413.Surface 1 1) : inClosedBox q.1 := by
  rcases q.2 with ⟨hb, hhole, hbdy, _⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa using hb
  · exact hhole ⟨0, by omega⟩
  · rcases hbdy with h | h | h | h | h | h | ⟨⟨i, hi⟩, hrim⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa using h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · have hi0 : i = 0 := by omega
      subst hi0
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hrim)))))

/-- Explicit continuous injective map from `inClosedBox` onto `AddCircle 1 × AddCircle 1`. -/
def torusMap (q : (ℝ × ℝ) × ℝ) : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) :=
  let u := uMap q.1.1
  let v := vMap q.1.2
  let r := max |u| |v|
  let z := q.2
  (sqPerim (u / r, v / r), sqPerim (2 * r - 3, 2 * z - 1))

/-- Explicit continuous inverse `ℝ × ℝ → (ℝ × ℝ) × ℝ` covering `inClosedBox`. -/
def torusInv (ab : ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  let p1 := sqPerimInv ab.1
  let p2 := sqPerimInv ab.2
  let r := (p2.1 + 3) / 2
  let z := (p2.2 + 1) / 2
  ((uMapInv (r * p1.1), vMapInv (r * p1.2)), z)

lemma inClosedBox_coords {q : (ℝ × ℝ) × ℝ} (hq : inClosedBox q) :
    let u := uMap q.1.1
    let v := vMap q.1.2
    let r := max |u| |v|
    1 ≤ r ∧ r ≤ 2 ∧ (u / r, v / r) ∈ sqBdy ∧ (2 * r - 3, 2 * q.2 - 1) ∈ sqBdy := by
  rcases hq with ⟨⟨hx0, hx9, hy0, hy4, hz0, hz1⟩, hhole, hbdy⟩
  dsimp only
  set u := uMap q.1.1
  set v := vMap q.1.2
  set r := max |u| |v|
  have hu_le : |u| ≤ 2 := by
    rw [abs_le]; dsimp only [u, uMap]; split_ifs <;> constructor <;> linarith
  have hv_le : |v| ≤ 2 := by
    rw [abs_le]; dsimp only [v, vMap]; split_ifs <;> constructor <;> linarith
  have hr_le : r ≤ 2 := max_le hu_le hv_le
  have hr_ge : 1 ≤ r := by
    by_contra hlt; push Not at hlt
    have hu1 : |u| < 1 := lt_of_le_of_lt (le_max_left _ _) hlt
    have hv1 : |v| < 1 := lt_of_le_of_lt (le_max_right _ _) hlt
    rw [abs_lt] at hu1 hv1
    have hx_in : 1 < q.1.1 ∧ q.1.1 < 2 := by
      dsimp only [u, uMap] at hu1; split_ifs at hu1 <;> constructor <;> linarith
    have hy_in : 1 < q.1.2 ∧ q.1.2 < 2 := by
      dsimp only [v, vMap] at hv1; split_ifs at hv1 <;> constructor <;> linarith
    exact hhole ⟨by simpa using hx_in.1, by simpa using hx_in.2, hy_in.1, hy_in.2⟩
  have h1_bdy : (u / r, v / r) ∈ sqBdy := by
    have hrpos : 0 < r := by linarith
    simp only [sqBdy, mem_ofPred_eq, abs_div, abs_of_pos hrpos]
    rcases max_choice |u| |v| with hm | hm
    · have hr_eq : r = |u| := hm
      have hle : |v| / r ≤ |u| / r := div_le_div_of_nonneg_right (hm ▸ le_max_right |u| |v|) hrpos.le
      rw [max_eq_left hle, ← hr_eq, div_self hrpos.ne']
    · have hr_eq : r = |v| := hm
      have hle : |u| / r ≤ |v| / r := div_le_div_of_nonneg_right (hm ▸ le_max_left |u| |v|) hrpos.le
      rw [max_eq_right hle, ← hr_eq, div_self hrpos.ne']
  have h2_bdy : (2 * r - 3, 2 * q.2 - 1) ∈ sqBdy := by
    rw [mem_sqBdy_iff]
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
    rcases hbdy with hz | hz | hx | hx | hy | hy | hrim
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · have hu2 : u = -2 := by simp [u, uMap, hx]
      have hr2 : r = 2 := le_antisymm hr_le (le_max_of_le_left (by rw [hu2]; norm_num))
      exact Or.inr (Or.inl (by linarith))
    · have hu2 : u = 2 := by dsimp only [u, uMap]; rw [hx]; norm_num
      have hr2 : r = 2 := le_antisymm hr_le (le_max_of_le_left (by rw [hu2]; norm_num))
      exact Or.inr (Or.inl (by linarith))
    · have hv2 : v = -2 := by simp [v, vMap, hy]
      have hr2 : r = 2 := le_antisymm hr_le (le_max_of_le_right (by rw [hv2]; norm_num))
      exact Or.inr (Or.inl (by linarith))
    · have hv2 : v = 2 := by dsimp only [v, vMap]; rw [hy]; norm_num
      have hr2 : r = 2 := le_antisymm hr_le (le_max_of_le_right (by rw [hv2]; norm_num))
      exact Or.inr (Or.inl (by linarith))
    · rcases hrim with ⟨hx1, hx2, hy1, hy2, _⟩
      norm_num at hx1 hx2
      have hu1 : |u| ≤ 1 := by
        rw [abs_le]; dsimp only [u, uMap]; split_ifs <;> constructor <;> linarith
      have hv1 : |v| ≤ 1 := by
        rw [abs_le]; dsimp only [v, vMap]; split_ifs <;> constructor <;> linarith
      have hr1 : r = 1 := le_antisymm (max_le hu1 hv1) hr_ge
      exact Or.inr (Or.inr (Or.inr (by linarith)))
  exact ⟨hr_ge, hr_le, h1_bdy, h2_bdy⟩

lemma torusMap_injOn : InjOn torusMap {q | inClosedBox q} := by
  intro q₁ hq₁ q₂ hq₂ heq
  obtain ⟨hr1_ge, _, hb1_1, hb1_2⟩ := inClosedBox_coords hq₁
  obtain ⟨hr2_ge, _, hb2_1, hb2_2⟩ := inClosedBox_coords hq₂
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  have hp2 := sqPerim_injOn hb1_2 hb2_2 h2
  have hr_eq : max |uMap q₁.1.1| |vMap q₁.1.2| = max |uMap q₂.1.1| |vMap q₂.1.2| := by
    have := congrArg Prod.fst hp2; linarith
  have hz_eq : q₁.2 = q₂.2 := by
    have := congrArg Prod.snd hp2; linarith
  have hp1 := sqPerim_injOn hb1_1 hb2_1 h1
  have hr_ne : max |uMap q₁.1.1| |vMap q₁.1.2| ≠ 0 := by linarith
  have hu_eq : uMap q₁.1.1 = uMap q₂.1.1 := by
    have hfst := congrArg Prod.fst hp1
    dsimp only at hfst
    rw [← hr_eq] at hfst
    exact (div_left_inj' hr_ne).mp hfst
  have hv_eq : vMap q₁.1.2 = vMap q₂.1.2 := by
    have hsnd := congrArg Prod.snd hp1
    dsimp only at hsnd
    rw [← hr_eq] at hsnd
    exact (div_left_inj' hr_ne).mp hsnd
  exact Prod.ext (Prod.ext (uMap_injective hu_eq) (vMap_injective hv_eq)) hz_eq

lemma continuousOn_torusMap : ContinuousOn torusMap {q | inClosedBox q} := by
  let uF : ((ℝ × ℝ) × ℝ) → ℝ := fun q => uMap q.1.1
  let vF : ((ℝ × ℝ) × ℝ) → ℝ := fun q => vMap q.1.2
  let rF : ((ℝ × ℝ) × ℝ) → ℝ := fun q => max |uF q| |vF q|
  have huC : Continuous uF := continuous_uMap.comp (continuous_fst.comp continuous_fst)
  have hvC : Continuous vF := continuous_vMap.comp (continuous_snd.comp continuous_fst)
  have hrC : Continuous rF := huC.abs.max hvC.abs
  have hr_ne : ∀ q ∈ {q | inClosedBox q}, rF q ≠ 0 := fun q hq => by
    linarith [(inClosedBox_coords hq).1]
  have hpair1 : ContinuousOn (fun q => (uF q / rF q, vF q / rF q)) {q | inClosedBox q} :=
    (huC.continuousOn.div hrC.continuousOn hr_ne).prodMk (hvC.continuousOn.div hrC.continuousOn hr_ne)
  have hpair2 : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => (2 * rF q - 3, 2 * q.2 - 1)) {q | inClosedBox q} :=
    ((continuous_const.mul hrC).sub continuous_const).continuousOn.prodMk
      ((continuous_const.mul continuous_snd).sub continuous_const).continuousOn
  have hc1 : ContinuousOn (fun q => sqPerim (uF q / rF q, vF q / rF q)) {q | inClosedBox q} :=
    continuousOn_sqPerim.comp hpair1 fun q hq => (inClosedBox_coords hq).2.2.1
  have hc2 : ContinuousOn (fun q => sqPerim (2 * rF q - 3, 2 * q.2 - 1)) {q | inClosedBox q} :=
    continuousOn_sqPerim.comp hpair2 fun q hq => (inClosedBox_coords hq).2.2.2
  exact hc1.prodMk hc2

lemma continuous_torusInv : Continuous torusInv := by
  unfold torusInv
  have h1 : Continuous fun ab : ℝ × ℝ => sqPerimInv ab.1 := continuous_sqPerimInv.comp continuous_fst
  have h2 : Continuous fun ab : ℝ × ℝ => sqPerimInv ab.2 := continuous_sqPerimInv.comp continuous_snd
  have hr : Continuous fun ab : ℝ × ℝ => ((sqPerimInv ab.2).1 + 3) / 2 := by fun_prop
  have hz : Continuous fun ab : ℝ × ℝ => ((sqPerimInv ab.2).2 + 1) / 2 := by fun_prop
  exact ((continuous_uMapInv.comp (hr.mul (continuous_fst.comp h1))).prodMk
    (continuous_vMapInv.comp (hr.mul (continuous_snd.comp h1)))).prodMk hz

lemma torusInv_inClosedBox (ab : ℝ × ℝ) : inClosedBox (torusInv ab) := by
  have hp1 := mem_sqBdy_iff.mp (sqPerimInv_mem_sqBdy ab.1)
  have hp2 := mem_sqBdy_iff.mp (sqPerimInv_mem_sqBdy ab.2)
  set p1 := sqPerimInv ab.1
  set p2 := sqPerimInv ab.2
  let r := (p2.1 + 3) / 2
  let z := (p2.2 + 1) / 2
  have hr1 : 1 ≤ r := by dsimp only [r]; linarith [hp2.1.1]
  have hr2 : r ≤ 2 := by dsimp only [r]; linarith [hp2.1.2.1]
  have hz0 : 0 ≤ z := by dsimp only [z]; linarith [hp2.1.2.2.1]
  have hz1 : z ≤ 1 := by dsimp only [z]; linarith [hp2.1.2.2.2]
  have hu_le : |r * p1.1| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    have h1 : |p1.1| ≤ 1 := abs_le.mpr ⟨hp1.1.1, hp1.1.2.1⟩
    nlinarith
  have hv_le : |r * p1.2| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    have h1 : |p1.2| ≤ 1 := abs_le.mpr ⟨hp1.1.2.2.1, hp1.1.2.2.2⟩
    nlinarith
  have hrmax : max |r * p1.1| |r * p1.2| = r := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), ← mul_max_of_nonneg _ _ (by linarith)]
    have hsq : max |p1.1| |p1.2| = 1 := sqPerimInv_mem_sqBdy ab.1
    rw [hsq, mul_one]
  let x := uMapInv (r * p1.1)
  let y := vMapInv (r * p1.2)
  have hx09 : 0 ≤ x ∧ x ≤ 9 := by
    rw [abs_le] at hu_le; dsimp only [x, uMapInv]; split_ifs <;> constructor <;> linarith
  have hy04 : 0 ≤ y ∧ y ≤ 4 := by
    rw [abs_le] at hv_le; dsimp only [y, vMapInv]; split_ifs <;> constructor <;> linarith
  have hhole : ¬ OMA.S_mo_38413.inOpenSquare 0 (x, y) := by
    rintro ⟨hx1, hx2, hy1, hy2⟩
    simp only [Nat.mul_zero, zero_add, Nat.cast_one, Nat.cast_ofNat] at hx1 hx2
    have hu_lt : |r * p1.1| < 1 := by
      have : r * p1.1 = uMap x := (uMap_uMapInv _).symm
      rw [this, abs_lt]; unfold uMap; split_ifs <;> constructor <;> linarith
    have hv_lt : |r * p1.2| < 1 := by
      have : r * p1.2 = vMap y := (vMap_vMapInv _).symm
      rw [this, abs_lt]; unfold vMap; split_ifs <;> constructor <;> linarith
    have : r < 1 := by rw [← hrmax]; exact max_lt hu_lt hv_lt
    linarith
  change ((0 ≤ x ∧ x ≤ 9 ∧ 0 ≤ y ∧ y ≤ 4 ∧ 0 ≤ z ∧ z ≤ 1) ∧
    ¬ OMA.S_mo_38413.inOpenSquare 0 (x, y) ∧
    (z = 0 ∨ z = 1 ∨ x = 0 ∨ x = 9 ∨ y = 0 ∨ y = 4 ∨ OMA.S_mo_38413.onSquareRim 0 (x, y)))
  refine ⟨⟨hx09.1, hx09.2, hy04.1, hy04.2, hz0, hz1⟩, hhole, ?_⟩
  rcases hp2.2 with h | h | h | h
  · exact Or.inl (by dsimp only [z]; linarith)
  · have hr_eq2 : r = 2 := by dsimp only [r]; linarith
    rcases hp1.2 with h1 | h1 | h1 | h1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
        dsimp only [y, vMapInv]; rw [hr_eq2, h1]; norm_num)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by
        dsimp only [x, uMapInv]; rw [hr_eq2, h1]; norm_num))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
        dsimp only [y, vMapInv]; rw [hr_eq2, h1]; norm_num))))))
    · exact Or.inr (Or.inr (Or.inl (by
        dsimp only [x, uMapInv]; rw [hr_eq2, h1]; norm_num)))
  · exact Or.inr (Or.inl (by dsimp only [z]; linarith))
  · have hr_eq1 : r = 1 := by dsimp only [r]; linarith
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))
    refine ⟨?_, ?_, ?_, ?_, hhole⟩
    · simp only [Nat.mul_zero, zero_add, Nat.cast_one]
      dsimp only [x, uMapInv]; rw [hr_eq1, one_mul]; split_ifs <;> linarith [hp1.1.1, hp1.1.2.1]
    · simp only [Nat.mul_zero, zero_add, Nat.cast_ofNat]
      dsimp only [x, uMapInv]; rw [hr_eq1, one_mul]; split_ifs <;> linarith [hp1.1.1, hp1.1.2.1]
    · dsimp only [y, vMapInv]; rw [hr_eq1, one_mul]; split_ifs <;> linarith [hp1.1.2.2.1, hp1.1.2.2.2]
    · dsimp only [y, vMapInv]; rw [hr_eq1, one_mul]; split_ifs <;> linarith [hp1.1.2.2.1, hp1.1.2.2.2]

lemma torusMap_torusInv (ab : ℝ × ℝ) :
    torusMap (torusInv ab) = ((ab.1 : AddCircle (1 : ℝ)), (ab.2 : AddCircle (1 : ℝ))) := by
  unfold torusMap torusInv
  dsimp only
  rw [uMap_uMapInv, vMap_vMapInv]
  set p1 := sqPerimInv ab.1
  set p2 := sqPerimInv ab.2
  have hp2 := mem_sqBdy_iff.mp (sqPerimInv_mem_sqBdy ab.2)
  have hrpos : 0 < (p2.1 + 3) / 2 := by linarith [hp2.1.1]
  have hrmax : max |((p2.1 + 3) / 2) * p1.1| |((p2.1 + 3) / 2) * p1.2| = (p2.1 + 3) / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos hrpos, ← mul_max_of_nonneg _ _ hrpos.le]
    have hsq : max |p1.1| |p1.2| = 1 := sqPerimInv_mem_sqBdy ab.1
    rw [hsq, mul_one]
  rw [hrmax, mul_div_cancel_left₀ _ hrpos.ne', mul_div_cancel_left₀ _ hrpos.ne']
  have h2r : 2 * ((p2.1 + 3) / 2) - 3 = p2.1 := by ring
  have h2z : 2 * ((p2.2 + 1) / 2) - 1 = p2.2 := by ring
  rw [h2r, h2z]
  exact Prod.ext (sqPerim_sqPerimInv ab.1) (sqPerim_sqPerimInv ab.2)

/-! ### Part 4: Basepoint `p₀`, puncture center `q_*`, puncture segment, and witness loops `α_A, α_B` -/

/-- Lifted basepoint `p̃₀ = (3/8, 19/28)` in `ℝ²`. -/
def p0Lift : ℝ × ℝ := (3 / 8, 19 / 28)

/-- Lifted puncture center `q̃_* = (3/8, 37/56)` in `ℝ²`. -/
def qStarLift : ℝ × ℝ := (3 / 8, 37 / 56)

/-- Basepoint `p₀ = ((4, 3/2), 1)` on the boundary of `Surface 1 1`. -/
def basepointRaw : (ℝ × ℝ) × ℝ := ((4, 3 / 2), 1)

lemma basepointRaw_mem_surface : OMA.S_mo_38413.surfacePoint 1 1 basepointRaw := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [basepointRaw]; norm_num
  · intro i
    fin_cases i
    rintro ⟨_, h2, _, _⟩
    dsimp only [basepointRaw] at h2; norm_num at h2
  · exact Or.inr (Or.inl rfl)
  · intro _ j
    fin_cases j
    rintro ⟨h1, _, _, _⟩
    dsimp only [basepointRaw] at h1; norm_num at h1

def basepoint : OMA.S_mo_38413.Surface 1 1 := ⟨basepointRaw, basepointRaw_mem_surface⟩

lemma basepoint_mem_boundary : basepoint ∈ OMA.S_mo_38413.surfaceBoundary 1 1 := by
  refine ⟨rfl, ⟨0, by omega⟩, ?_⟩
  refine ⟨by norm_num [basepoint, basepointRaw], by norm_num [basepoint, basepointRaw],
    by norm_num [basepoint, basepointRaw], by norm_num [basepoint, basepointRaw], ?_⟩
  rintro ⟨h1, _, _, _⟩
  dsimp only [basepoint, basepointRaw] at h1; norm_num at h1

lemma sqPerimInv_three_eighths : sqPerimInv (3 / 8 : ℝ) = (1, 0) := by
  have hf : Int.fract (3 / 8 : ℝ) = 3 / 8 := Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  simp only [sqPerimInv, hf, sqPerimInv01]
  norm_num

lemma sqPerimInv_seven_eighths : sqPerimInv (7 / 8 : ℝ) = (-1, 0) := by
  have hf : Int.fract (7 / 8 : ℝ) = 7 / 8 := Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  simp only [sqPerimInv, hf, sqPerimInv01]
  norm_num

lemma sqPerimInv_19_28 : sqPerimInv (19 / 28 : ℝ) = (-3 / 7, 1) := by
  have hf : Int.fract (19 / 28 : ℝ) = 19 / 28 := Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  simp only [sqPerimInv, hf, sqPerimInv01]
  norm_num

lemma torusInv_p0Lift : torusInv p0Lift = basepointRaw := by
  unfold torusInv p0Lift basepointRaw
  rw [sqPerimInv_three_eighths, sqPerimInv_19_28]
  dsimp only
  unfold uMapInv vMapInv
  norm_num

lemma torusMap_basepoint :
    torusMap basepoint.1 = ((p0Lift.1 : AddCircle (1 : ℝ)), (p0Lift.2 : AddCircle (1 : ℝ))) := by
  change torusMap basepointRaw = _
  rw [← torusInv_p0Lift]
  exact torusMap_torusInv p0Lift

/-- Any point `torusInv (3/8, b)` with `b ∈ [37/56, 38/56)` lies strictly inside the open puncture
and therefore is NOT in the image of `Surface 1 1` under `torusMap`! -/
lemma puncture_seg_not_mem_torusMap_surface (b : ℝ) (hb1 : 37 / 56 ≤ b) (hb2 : b < 19 / 28) :
    ∀ q : OMA.S_mo_38413.Surface 1 1,
      torusMap q.1 ≠ (((3 / 8 : ℝ) : AddCircle (1 : ℝ)), (b : AddCircle (1 : ℝ))) := by
  intro q heq
  have hinv := torusMap_torusInv (3 / 8, b)
  rw [← hinv] at heq
  have hq_eq : q.1 = torusInv (3 / 8, b) :=
    torusMap_injOn (surface11_inClosedBox q) (torusInv_inClosedBox (3 / 8, b)) heq
  have hf : Int.fract b = b := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  have hp2 : sqPerimInv b = (5 - 8 * b, 1) := by
    unfold sqPerimInv sqPerimInv01
    rw [hf, if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]
  have hcoords : torusInv (3 / 8, b) = ((7 * ((5 - 8 * b + 3) / 2 - 1) + 2, 3 / 2), 1) := by
    unfold torusInv
    rw [sqPerimInv_three_eighths, hp2]
    dsimp only
    unfold uMapInv vMapInv
    rw [if_neg (by linarith), if_neg (by linarith), if_neg (by norm_num), if_pos (by norm_num)]
    ext <;> dsimp only <;> ring
  rw [hcoords] at hq_eq
  have hpunc := q.2.2.2.2 (by rw [hq_eq]) ⟨0, by omega⟩
  apply hpunc
  rw [hq_eq]
  refine ⟨by norm_num; linarith, by norm_num; linarith, by norm_num, by norm_num⟩

/-- Helper: whenever `inClosedBox q` and `q.1.1 ≤ 4`, `q` satisfies `surfacePoint 1 1`. -/
lemma surfacePoint_of_inClosedBox_x_le_four {q : (ℝ × ℝ) × ℝ} (hq : inClosedBox q) (hx : q.1.1 ≤ 4) :
    OMA.S_mo_38413.surfacePoint 1 1 q := by
  rcases hq with ⟨hb, hhole, hbdy⟩
  refine ⟨by simpa using hb, fun i => by fin_cases i; exact hhole, ?_, ?_⟩
  · rcases hbdy with h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa using h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨0, by omega⟩, h⟩)))))
  · intro _ j; fin_cases j
    rintro ⟨h1, _, _, _⟩
    norm_num at h1
    linarith

lemma torusInv_mem_surface_of_b_eq_19_28 (a : ℝ) :
    OMA.S_mo_38413.surfacePoint 1 1 (torusInv (a, 19 / 28)) := by
  refine surfacePoint_of_inClosedBox_x_le_four (torusInv_inClosedBox _) ?_
  unfold torusInv
  rw [sqPerimInv_19_28]
  dsimp only
  have hp1 := mem_sqBdy_iff.mp (sqPerimInv_mem_sqBdy a)
  have hu_le : ((-3 / 7 + 3) / 2) * (sqPerimInv a).1 ≤ 9 / 7 := by linarith [hp1.1.2.1]
  unfold uMapInv
  split_ifs <;> linarith

lemma torusInv_mem_surface_of_a_eq_7_8 (b : ℝ) :
    OMA.S_mo_38413.surfacePoint 1 1 (torusInv (7 / 8, b)) := by
  refine surfacePoint_of_inClosedBox_x_le_four (torusInv_inClosedBox _) ?_
  unfold torusInv
  rw [sqPerimInv_seven_eighths]
  dsimp only
  have hp2 := mem_sqBdy_iff.mp (sqPerimInv_mem_sqBdy b)
  have hu_le : ((sqPerimInv b).1 + 3) / 2 * (-1) ≤ -1 := by linarith [hp2.1.1]
  unfold uMapInv
  split_ifs <;> linarith

/-- Lifted loop `A`: straight segment `(3/8 + t, 19/28)` for `t ∈ [0, 1]`. -/
def liftA (t : unitInterval) : ℝ × ℝ := (3 / 8 + (t : ℝ), 19 / 28)

/-- Lifted loop `B`: 3-segment piecewise-linear path `(3/8, 19/28) → (7/8, 19/28) → (7/8, 47/28) → (3/8, 47/28)`. -/
def liftB (t : unitInterval) : ℝ × ℝ :=
  if (t : ℝ) ≤ 1 / 3 then (3 / 8 + (3 / 2) * (t : ℝ), 19 / 28)
  else if (t : ℝ) ≤ 2 / 3 then (7 / 8, 19 / 28 + 3 * ((t : ℝ) - 1 / 3))
  else (7 / 8 - (3 / 2) * ((t : ℝ) - 2 / 3), 47 / 28)

lemma continuous_liftA : Continuous liftA := by
  unfold liftA; fun_prop

lemma continuous_liftB : Continuous liftB := by
  have h1 : Continuous fun x : ℝ =>
      if x ≤ 1 / 3 then (3 / 8 + (3 / 2) * x : ℝ)
      else if x ≤ 2 / 3 then 7 / 8
      else 7 / 8 - (3 / 2) * (x - 2 / 3) :=
    continuous_piecewise3 (by norm_num) (by fun_prop) (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
  have h2 : Continuous fun x : ℝ =>
      if x ≤ 1 / 3 then (19 / 28 : ℝ)
      else if x ≤ 2 / 3 then 19 / 28 + 3 * (x - 1 / 3)
      else 47 / 28 :=
    continuous_piecewise3 (by norm_num) (by fun_prop) (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
  have heq : liftB = fun t : unitInterval =>
      ((if (t : ℝ) ≤ 1 / 3 then 3 / 8 + (3 / 2) * (t : ℝ)
        else if (t : ℝ) ≤ 2 / 3 then 7 / 8
        else 7 / 8 - (3 / 2) * ((t : ℝ) - 2 / 3)),
       (if (t : ℝ) ≤ 1 / 3 then (19 / 28 : ℝ)
        else if (t : ℝ) ≤ 2 / 3 then 19 / 28 + 3 * ((t : ℝ) - 1 / 3)
        else 47 / 28)) := by
    ext t <;> unfold liftB <;> split_ifs <;> rfl
  rw [heq]
  exact (h1.comp continuous_subtype_val).prodMk (h2.comp continuous_subtype_val)

lemma torusInv_liftA_mem (t : unitInterval) :
    OMA.S_mo_38413.surfacePoint 1 1 (torusInv (liftA t)) :=
  torusInv_mem_surface_of_b_eq_19_28 _

lemma torusInv_liftB_mem (t : unitInterval) :
    OMA.S_mo_38413.surfacePoint 1 1 (torusInv (liftB t)) := by
  unfold liftB
  split_ifs with h1 h2
  · exact torusInv_mem_surface_of_b_eq_19_28 _
  · exact torusInv_mem_surface_of_a_eq_7_8 _
  · have h47 : (47 / 28 : ℝ) = 19 / 28 + (1 : ℤ) := by norm_num
    have hinv : torusInv (7 / 8 - 3 / 2 * ((t : ℝ) - 2 / 3), 47 / 28) =
        torusInv (7 / 8 - 3 / 2 * ((t : ℝ) - 2 / 3), 19 / 28) := by
      unfold torusInv
      rw [h47, sqPerimInv_add_int]
    rw [hinv]
    exact torusInv_mem_surface_of_b_eq_19_28 _

/-- Witness loop `α_A : Path basepoint basepoint` in `Surface 1 1`. -/
def loopA : Path basepoint basepoint where
  toFun t := ⟨torusInv (liftA t), torusInv_liftA_mem t⟩
  continuous_toFun := (continuous_torusInv.comp continuous_liftA).subtype_mk _
  source' := by
    apply Subtype.ext
    change torusInv (3 / 8 + (0 : ℝ), 19 / 28) = basepointRaw
    rw [add_zero]; exact torusInv_p0Lift
  target' := by
    apply Subtype.ext
    change torusInv (3 / 8 + (1 : ℝ), 19 / 28) = basepointRaw
    have : torusInv (3 / 8 + (1 : ℝ), 19 / 28) = torusInv p0Lift := by
      unfold torusInv p0Lift
      have h1 : (3 / 8 + (1 : ℝ)) = 3 / 8 + (1 : ℤ) := by norm_num
      rw [h1, sqPerimInv_add_int]
    rw [this, torusInv_p0Lift]

/-- Witness loop `α_B : Path basepoint basepoint` in `Surface 1 1`. -/
def loopB : Path basepoint basepoint where
  toFun t := ⟨torusInv (liftB t), torusInv_liftB_mem t⟩
  continuous_toFun := (continuous_torusInv.comp continuous_liftB).subtype_mk _
  source' := by
    apply Subtype.ext
    change torusInv (liftB 0) = basepointRaw
    have h0 : liftB 0 = p0Lift := by unfold liftB p0Lift; norm_num
    rw [h0, torusInv_p0Lift]
  target' := by
    apply Subtype.ext
    change torusInv (liftB 1) = basepointRaw
    have h1 : liftB 1 = (3 / 8, 47 / 28) := by unfold liftB; norm_num
    rw [h1]
    have h47 : (47 / 28 : ℝ) = 19 / 28 + (1 : ℤ) := by norm_num
    have hinv : torusInv (3 / 8, 47 / 28) = torusInv p0Lift := by
      unfold torusInv p0Lift; rw [h47, sqPerimInv_add_int]
    rw [hinv, torusInv_p0Lift]


end -- TorusEmbedding.lean

section -- WindingHom.lean


open Set Filter Topology

/-! ### Part 0: Small helpers (`clamp01`, `toC`, `FG`) -/

/-- Clamp a real number into `unitInterval = [0, 1]`. -/
def clamp01 (x : ℝ) : unitInterval :=
  ⟨max 0 (min 1 x), ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

lemma continuous_clamp01 : Continuous clamp01 :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

lemma clamp01_val {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (clamp01 x : ℝ) = x := by
  change max 0 (min 1 x) = x
  rw [min_eq_right h1, max_eq_right h0]

lemma clamp01_eq_zero {x : ℝ} (hx : x ≤ 0) : clamp01 x = 0 := by
  apply Subtype.ext; change max 0 (min 1 x) = 0
  rw [min_eq_right (by linarith), max_eq_left hx]

lemma clamp01_eq_one {x : ℝ} (hx : 1 ≤ x) : clamp01 x = 1 := by
  apply Subtype.ext; change max 0 (min 1 x) = 1
  rw [min_eq_left hx, max_eq_right (by norm_num)]

/-- Identification `ℝ × ℝ → ℂ`. -/
def toC (ab : ℝ × ℝ) : ℂ := (ab.1 : ℂ) + (ab.2 : ℂ) * Complex.I

lemma continuous_toC : Continuous toC := by
  unfold toC; fun_prop

@[simp] lemma toC_re (ab : ℝ × ℝ) : (toC ab).re = ab.1 := by simp [toC]
@[simp] lemma toC_im (ab : ℝ × ℝ) : (toC ab).im = ab.2 := by simp [toC]

/-- The fundamental group of `Surface 1 1` at `basepoint`. -/
abbrev FG := FundamentalGroup (OMA.S_mo_38413.Surface 1 1) basepoint

/-- Wrap a loop as an element of `FG` without unfolding `FundamentalGroup`. -/
def mkFG (γ : Path basepoint basepoint) : FG :=
  Path.Homotopic.Quotient.mk γ

lemma fg_mul_mk (γ₁ γ₂ : Path basepoint basepoint) :
    mkFG γ₁ * mkFG γ₂ = mkFG (γ₂.trans γ₁) := rfl

lemma fg_inv_mk (γ : Path basepoint basepoint) :
    (mkFG γ)⁻¹ = mkFG γ.symm := rfl

lemma fg_one : (1 : FG) = mkFG (Path.refl basepoint) := rfl

/-! ### Part 1: Covering maps and abelian-cover path/homotopy lifting for `Surface 1 1` -/

lemma cov1 : IsCoveringMap (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) :=
  AddCircle.isCoveringMap_coe (1 : ℝ)

lemma cov2pi : IsCoveringMap (QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi)) :=
  AddCircle.isCoveringMap_coe (2 * Real.pi)

/-- Push a path in `Surface 1 1` into `AddCircle 1 × AddCircle 1` via `torusMap`. -/
def torusPath (γ : Path basepoint basepoint) : C(unitInterval, AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) where
  toFun t := torusMap (γ t).1
  continuous_toFun :=
    continuousOn_torusMap.comp_continuous (continuous_subtype_val.comp γ.continuous)
      fun t => surface11_inClosedBox (γ t)

/-- Unique lift of `torusPath γ` to `ℝ × ℝ` starting at `p0Lift = (3/8, 19/28)`. -/
def liftLoop (γ : Path basepoint basepoint) : C(unitInterval, ℝ × ℝ) :=
  let lx := cov1.liftPath (ContinuousMap.fst.comp (torusPath γ)) p0Lift.1 (by
    change (torusMap (γ 0).1).1 = (p0Lift.1 : AddCircle (1 : ℝ))
    rw [γ.source, torusMap_basepoint])
  let ly := cov1.liftPath (ContinuousMap.snd.comp (torusPath γ)) p0Lift.2 (by
    change (torusMap (γ 0).1).2 = (p0Lift.2 : AddCircle (1 : ℝ))
    rw [γ.source, torusMap_basepoint])
  lx.prodMk ly

lemma liftLoop_zero (γ : Path basepoint basepoint) : liftLoop γ 0 = p0Lift := by
  apply Prod.ext
  · exact cov1.liftPath_zero _ _ _
  · exact cov1.liftPath_zero _ _ _

lemma liftLoop_lifts (γ : Path basepoint basepoint) (t : unitInterval) :
    (((liftLoop γ t).1 : AddCircle (1 : ℝ)), ((liftLoop γ t).2 : AddCircle (1 : ℝ))) =
      torusMap (γ t).1 := by
  apply Prod.ext
  · exact congr_fun (cov1.liftPath_lifts _ _ _) t
  · exact congr_fun (cov1.liftPath_lifts _ _ _) t

lemma liftLoop_lifts_fst (γ : Path basepoint basepoint) (t : unitInterval) :
    ((liftLoop γ t).1 : AddCircle (1 : ℝ)) = (torusMap (γ t).1).1 :=
  congrArg Prod.fst (liftLoop_lifts γ t)

lemma liftLoop_lifts_snd (γ : Path basepoint basepoint) (t : unitInterval) :
    ((liftLoop γ t).2 : AddCircle (1 : ℝ)) = (torusMap (γ t).1).2 :=
  congrArg Prod.snd (liftLoop_lifts γ t)

lemma liftLoop_eq_of_lifts (γ : Path basepoint basepoint) (Γ : C(unitInterval, ℝ × ℝ))
    (h0 : Γ 0 = p0Lift)
    (hlifts : ∀ t, (((Γ t).1 : AddCircle (1 : ℝ)), ((Γ t).2 : AddCircle (1 : ℝ))) = torusMap (γ t).1) :
    Γ = liftLoop γ := by
  ext t
  · have hx := cov1.eq_of_comp_eq (g₁ := fun s => (Γ s).1) (g₂ := fun s => (liftLoop γ s).1)
      (continuous_fst.comp Γ.continuous) (continuous_fst.comp (liftLoop γ).continuous)
      (funext fun s => (congrArg Prod.fst (hlifts s)).trans (liftLoop_lifts_fst γ s).symm)
      0 (by rw [h0, liftLoop_zero])
    exact congr_fun hx t
  · have hy := cov1.eq_of_comp_eq (g₁ := fun s => (Γ s).2) (g₂ := fun s => (liftLoop γ s).2)
      (continuous_snd.comp Γ.continuous) (continuous_snd.comp (liftLoop γ).continuous)
      (funext fun s => (congrArg Prod.snd (hlifts s)).trans (liftLoop_lifts_snd γ s).symm)
      0 (by rw [h0, liftLoop_zero])
    exact congr_fun hy t

lemma addCircle_eq_iff_exists_int (x y : ℝ) :
    (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) ↔ ∃ k : ℤ, y = x + k := by
  rw [QuotientAddGroup.eq]
  constructor
  · rintro ⟨k, hk⟩
    simp only [zsmul_eq_mul, mul_one] at hk
    exact ⟨k, by linarith⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by simp only [zsmul_eq_mul, mul_one]; linarith⟩

lemma addCircle_add_int (x : ℝ) (k : ℤ) :
    ((x + (k : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) :=
  ((addCircle_eq_iff_exists_int x (x + k)).mpr ⟨k, rfl⟩).symm

lemma liftLoop_one_exists_int (γ : Path basepoint basepoint) :
    ∃ dx dy : ℤ, (liftLoop γ 1).1 = p0Lift.1 + dx ∧ (liftLoop γ 1).2 = p0Lift.2 + dy := by
  have h1 := liftLoop_lifts γ 1
  rw [γ.target, torusMap_basepoint] at h1
  obtain ⟨dx, hdx⟩ := (addCircle_eq_iff_exists_int p0Lift.1 (liftLoop γ 1).1).mp (congrArg Prod.fst h1).symm
  obtain ⟨dy, hdy⟩ := (addCircle_eq_iff_exists_int p0Lift.2 (liftLoop γ 1).2).mp (congrArg Prod.snd h1).symm
  exact ⟨dx, dy, hdx, hdy⟩

/-- Net integer lattice displacement `(dx, dy) ∈ ℤ × ℤ` of `liftLoop γ`. -/
def netShift (γ : Path basepoint basepoint) : ℤ × ℤ :=
  ((liftLoop_one_exists_int γ).choose, (liftLoop_one_exists_int γ).choose_spec.choose)

lemma liftLoop_one_eq (γ : Path basepoint basepoint) :
    liftLoop γ 1 = (p0Lift.1 + ((netShift γ).1 : ℝ), p0Lift.2 + ((netShift γ).2 : ℝ)) := by
  have h := (liftLoop_one_exists_int γ).choose_spec.choose_spec
  exact Prod.ext h.1 h.2

/-- Lift a path homotopy `H : Path.Homotopy γ₁ γ₂` in `Surface 1 1` to `ℝ × ℝ`, avoiding all punctures. -/
def liftHomotopySurf {γ₁ γ₂ : Path basepoint basepoint} (H : Path.Homotopy γ₁ γ₂) :
    C(unitInterval × unitInterval, ℝ × ℝ) :=
  let Htor : C(unitInterval × unitInterval, AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
    ⟨fun st => torusMap (H st).1,
      continuousOn_torusMap.comp_continuous (continuous_subtype_val.comp H.continuous)
        fun st => surface11_inClosedBox (H st)⟩
  let Hx := cov1.liftHomotopy (ContinuousMap.fst.comp Htor) (ContinuousMap.fst.comp (liftLoop γ₁))
    fun t => by
      have h0 : H (0, t) = γ₁ t := H.apply_zero t
      change (torusMap (H (0, t)).1).1 = ((liftLoop γ₁ t).1 : AddCircle (1 : ℝ))
      rw [h0, liftLoop_lifts_fst γ₁ t]
  let Hy := cov1.liftHomotopy (ContinuousMap.snd.comp Htor) (ContinuousMap.snd.comp (liftLoop γ₁))
    fun t => by
      have h0 : H (0, t) = γ₁ t := H.apply_zero t
      change (torusMap (H (0, t)).1).2 = ((liftLoop γ₁ t).2 : AddCircle (1 : ℝ))
      rw [h0, liftLoop_lifts_snd γ₁ t]
  Hx.prodMk Hy

lemma liftHomotopySurf_lifts {γ₁ γ₂ : Path basepoint basepoint} (H : Path.Homotopy γ₁ γ₂)
    (s t : unitInterval) :
    (((liftHomotopySurf H (s, t)).1 : AddCircle (1 : ℝ)),
      ((liftHomotopySurf H (s, t)).2 : AddCircle (1 : ℝ))) = torusMap (H (s, t)).1 := by
  apply Prod.ext
  · exact congr_fun (cov1.liftHomotopy_lifts _ _ _) (s, t)
  · exact congr_fun (cov1.liftHomotopy_lifts _ _ _) (s, t)

lemma liftHomotopySurf_lifts_fst {γ₁ γ₂ : Path basepoint basepoint} (H : Path.Homotopy γ₁ γ₂)
    (s t : unitInterval) :
    ((liftHomotopySurf H (s, t)).1 : AddCircle (1 : ℝ)) = (torusMap (H (s, t)).1).1 :=
  congrArg Prod.fst (liftHomotopySurf_lifts H s t)

lemma liftHomotopySurf_lifts_snd {γ₁ γ₂ : Path basepoint basepoint} (H : Path.Homotopy γ₁ γ₂)
    (s t : unitInterval) :
    ((liftHomotopySurf H (s, t)).2 : AddCircle (1 : ℝ)) = (torusMap (H (s, t)).1).2 :=
  congrArg Prod.snd (liftHomotopySurf_lifts H s t)

lemma liftHomotopySurf_zero_left {γ₁ γ₂ : Path basepoint basepoint} (H : Path.Homotopy γ₁ γ₂)
    (t : unitInterval) : liftHomotopySurf H (0, t) = liftLoop γ₁ t := by
  apply Prod.ext
  · exact cov1.liftHomotopy_zero _ _ _ t
  · exact cov1.liftHomotopy_zero _ _ _ t

lemma liftHomotopySurf_zero_right {γ₁ γ₂ : Path basepoint basepoint} (H : Path.Homotopy γ₁ γ₂)
    (s : unitInterval) : liftHomotopySurf H (s, 0) = p0Lift := by
  apply Prod.ext
  · have h := cov1.eq_of_comp_eq (g₁ := fun u : unitInterval => (liftHomotopySurf H (u, 0)).1)
      (g₂ := fun _ : unitInterval => p0Lift.1)
      (continuous_fst.comp ((liftHomotopySurf H).continuous.comp (continuous_id.prodMk continuous_const)))
      continuous_const
      (funext fun u => by
        change ((liftHomotopySurf H (u, 0)).1 : AddCircle (1 : ℝ)) = (p0Lift.1 : AddCircle (1 : ℝ))
        have hu : H (u, 0) = γ₁ 0 := H.prop' u 0 (Or.inl rfl)
        rw [liftHomotopySurf_lifts_fst H u 0, hu, γ₁.source, torusMap_basepoint])
      0 (by rw [liftHomotopySurf_zero_left, liftLoop_zero])
    exact congr_fun h s
  · have h := cov1.eq_of_comp_eq (g₁ := fun u : unitInterval => (liftHomotopySurf H (u, 0)).2)
      (g₂ := fun _ : unitInterval => p0Lift.2)
      (continuous_snd.comp ((liftHomotopySurf H).continuous.comp (continuous_id.prodMk continuous_const)))
      continuous_const
      (funext fun u => by
        change ((liftHomotopySurf H (u, 0)).2 : AddCircle (1 : ℝ)) = (p0Lift.2 : AddCircle (1 : ℝ))
        have hu : H (u, 0) = γ₁ 0 := H.prop' u 0 (Or.inl rfl)
        rw [liftHomotopySurf_lifts_snd H u 0, hu, γ₁.source, torusMap_basepoint])
      0 (by rw [liftHomotopySurf_zero_left, liftLoop_zero])
    exact congr_fun h s

lemma liftHomotopySurf_one_right {γ₁ γ₂ : Path basepoint basepoint} (H : Path.Homotopy γ₁ γ₂)
    (s : unitInterval) : liftHomotopySurf H (s, 1) = liftLoop γ₁ 1 := by
  apply Prod.ext
  · have h := cov1.eq_of_comp_eq (g₁ := fun u : unitInterval => (liftHomotopySurf H (u, 1)).1)
      (g₂ := fun _ : unitInterval => (liftLoop γ₁ 1).1)
      (continuous_fst.comp ((liftHomotopySurf H).continuous.comp (continuous_id.prodMk continuous_const)))
      continuous_const
      (funext fun u => by
        change ((liftHomotopySurf H (u, 1)).1 : AddCircle (1 : ℝ)) = ((liftLoop γ₁ 1).1 : AddCircle (1 : ℝ))
        have hu : H (u, 1) = γ₁ 1 := H.prop' u 1 (Or.inr rfl)
        rw [liftHomotopySurf_lifts_fst H u 1, hu, liftLoop_lifts_fst γ₁ 1])
      0 (by rw [liftHomotopySurf_zero_left])
    exact congr_fun h s
  · have h := cov1.eq_of_comp_eq (g₁ := fun u : unitInterval => (liftHomotopySurf H (u, 1)).2)
      (g₂ := fun _ : unitInterval => (liftLoop γ₁ 1).2)
      (continuous_snd.comp ((liftHomotopySurf H).continuous.comp (continuous_id.prodMk continuous_const)))
      continuous_const
      (funext fun u => by
        change ((liftHomotopySurf H (u, 1)).2 : AddCircle (1 : ℝ)) = ((liftLoop γ₁ 1).2 : AddCircle (1 : ℝ))
        have hu : H (u, 1) = γ₁ 1 := H.prop' u 1 (Or.inr rfl)
        rw [liftHomotopySurf_lifts_snd H u 1, hu, liftLoop_lifts_snd γ₁ 1])
      0 (by rw [liftHomotopySurf_zero_left])
    exact congr_fun h s

lemma liftHomotopySurf_one_left {γ₁ γ₂ : Path basepoint basepoint} (H : Path.Homotopy γ₁ γ₂)
    (t : unitInterval) : liftHomotopySurf H (1, t) = liftLoop γ₂ t := by
  let Γ : C(unitInterval, ℝ × ℝ) :=
    ⟨fun u => liftHomotopySurf H (1, u),
      (liftHomotopySurf H).continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hEq := liftLoop_eq_of_lifts γ₂ Γ (liftHomotopySurf_zero_right H 1) fun u => by
    have h1 : H (1, u) = γ₂ u := H.apply_one u
    change (((liftHomotopySurf H (1, u)).1 : AddCircle (1 : ℝ)),
      ((liftHomotopySurf H (1, u)).2 : AddCircle (1 : ℝ))) = torusMap (γ₂ u).1
    rw [liftHomotopySurf_lifts, h1]
  exact congr_fun (congrArg DFunLike.coe hEq) t

lemma netShift_eq_of_homotopic {γ₁ γ₂ : Path basepoint basepoint} (h : γ₁.Homotopic γ₂) :
    netShift γ₁ = netShift γ₂ := by
  obtain ⟨H⟩ := h
  have h1 : liftLoop γ₂ 1 = liftLoop γ₁ 1 := by
    rw [← liftHomotopySurf_one_left H 1, liftHomotopySurf_one_right H 1]
  rw [liftLoop_one_eq γ₁, liftLoop_one_eq γ₂] at h1
  have hx : ((netShift γ₂).1 : ℝ) = ((netShift γ₁).1 : ℝ) := by
    have := congrArg Prod.fst h1; dsimp only at this; linarith
  have hy : ((netShift γ₂).2 : ℝ) = ((netShift γ₁).2 : ℝ) := by
    have := congrArg Prod.snd h1; dsimp only at this; linarith
  exact Prod.ext (by exact_mod_cast hx.symm) (by exact_mod_cast hy.symm)

/-- Explicit formula for `liftLoop (γ₁.trans γ₂)` on the two halves `[0, 1/2]` and `[1/2, 1]`. -/
lemma liftLoop_trans_eval (γ₁ γ₂ : Path basepoint basepoint) (t : unitInterval) :
    liftLoop (γ₁.trans γ₂) t =
      if (t : ℝ) ≤ 1 / 2 then
        liftLoop γ₁ (clamp01 (2 * (t : ℝ)))
      else
        ((liftLoop γ₂ (clamp01 (2 * (t : ℝ) - 1))).1 + ((netShift γ₁).1 : ℝ),
         (liftLoop γ₂ (clamp01 (2 * (t : ℝ) - 1))).2 + ((netShift γ₁).2 : ℝ)) := by
  let g1 : unitInterval → ℝ × ℝ := fun t => liftLoop γ₁ (clamp01 (2 * (t : ℝ)))
  let g2 : unitInterval → ℝ × ℝ := fun t =>
    let p := liftLoop γ₂ (clamp01 (2 * (t : ℝ) - 1))
    (p.1 + ((netShift γ₁).1 : ℝ), p.2 + ((netShift γ₁).2 : ℝ))
  let g : unitInterval → ℝ × ℝ := fun t => if (t : ℝ) ≤ 1 / 2 then g1 t else g2 t
  have hg1_cont : Continuous g1 :=
    (liftLoop γ₁).continuous.comp (continuous_clamp01.comp (continuous_const.mul continuous_subtype_val))
  have hg2_cont : Continuous g2 := by
    have hb : Continuous fun u : unitInterval => liftLoop γ₂ (clamp01 (2 * (u : ℝ) - 1)) :=
      (liftLoop γ₂).continuous.comp (continuous_clamp01.comp
        ((continuous_const.mul continuous_subtype_val).sub continuous_const))
    exact ((continuous_fst.comp hb).add continuous_const).prodMk ((continuous_snd.comp hb).add continuous_const)
  have hmid : ∀ u : unitInterval, (u : ℝ) = 1 / 2 → g1 u = g2 u := by
    intro u hu
    have hc1 : clamp01 (2 * (u : ℝ)) = 1 := clamp01_eq_one (by linarith)
    have hc2 : clamp01 (2 * (u : ℝ) - 1) = 0 := clamp01_eq_zero (by linarith)
    dsimp only [g1, g2]
    rw [hc1, hc2, liftLoop_zero, liftLoop_one_eq]
  have hg_cont : Continuous g := by
    let S1 : Set unitInterval := {u | (u : ℝ) ≤ 1 / 2}
    let S2 : Set unitInterval := {u | (1 / 2 : ℝ) ≤ (u : ℝ)}
    have hc1 : ContinuousOn g S1 := hg1_cont.continuousOn.congr fun u hu => by
      change (u : ℝ) ≤ 1 / 2 at hu; simp only [g, hu, ↓reduceIte]
    have hc2 : ContinuousOn g S2 := hg2_cont.continuousOn.congr fun u hu => by
      change (1 / 2 : ℝ) ≤ (u : ℝ) at hu
      dsimp only [g]; split_ifs with hle
      · exact hmid u (le_antisymm hle hu)
      · rfl
    have hun : S1 ∪ S2 = univ := by ext u; simp only [S1, S2, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _
    have hall := hc1.union_of_isClosed hc2 (isClosed_le continuous_subtype_val continuous_const)
      (isClosed_le continuous_const continuous_subtype_val)
    rw [hun] at hall
    exact continuousOn_univ.mp hall
  let Γ : C(unitInterval, ℝ × ℝ) := ⟨g, hg_cont⟩
  have hΓ0 : Γ 0 = p0Lift := by
    change g 0 = p0Lift
    dsimp only [g, g1]; rw [if_pos (by norm_num), clamp01_eq_zero (by norm_num), liftLoop_zero]
  have hΓ_lifts : ∀ u, (((Γ u).1 : AddCircle (1 : ℝ)), ((Γ u).2 : AddCircle (1 : ℝ))) =
      torusMap ((γ₁.trans γ₂) u).1 := by
    intro u
    change (((g u).1 : AddCircle (1 : ℝ)), ((g u).2 : AddCircle (1 : ℝ))) = torusMap ((γ₁.trans γ₂) u).1
    dsimp only [g]
    rw [Path.trans_apply]
    by_cases hu : (u : ℝ) ≤ 1 / 2
    · rw [if_pos hu, dif_pos hu]
      have harg : clamp01 (2 * (u : ℝ)) = ⟨2 * (u : ℝ), ⟨by linarith [u.2.1], by linarith⟩⟩ :=
        Subtype.ext (clamp01_val (by linarith [u.2.1]) (by linarith))
      dsimp only [g1]; rw [harg]; exact liftLoop_lifts γ₁ _
    · rw [if_neg hu, dif_neg hu]
      have harg : clamp01 (2 * (u : ℝ) - 1) = ⟨2 * (u : ℝ) - 1, ⟨by linarith, by linarith [u.2.2]⟩⟩ :=
        Subtype.ext (clamp01_val (by linarith) (by linarith [u.2.2]))
      dsimp only [g2]; rw [harg, addCircle_add_int, addCircle_add_int]
      exact liftLoop_lifts γ₂ _
  have heq := (liftLoop_eq_of_lifts (γ₁.trans γ₂) Γ hΓ0 hΓ_lifts).symm
  exact congr_fun (congrArg DFunLike.coe heq) t

lemma netShift_trans (γ₁ γ₂ : Path basepoint basepoint) :
    netShift (γ₁.trans γ₂) = netShift γ₁ + netShift γ₂ := by
  have h1 := liftLoop_trans_eval γ₁ γ₂ 1
  rw [if_neg (by norm_num), clamp01_eq_one (by norm_num), liftLoop_one_eq (γ₁.trans γ₂), liftLoop_one_eq γ₂] at h1
  have hx : ((netShift (γ₁.trans γ₂)).1 : ℝ) = ((netShift γ₁).1 : ℝ) + ((netShift γ₂).1 : ℝ) := by
    have := congrArg Prod.fst h1; dsimp only at this; linarith
  have hy : ((netShift (γ₁.trans γ₂)).2 : ℝ) = ((netShift γ₁).2 : ℝ) + ((netShift γ₂).2 : ℝ) := by
    have := congrArg Prod.snd h1; dsimp only at this; linarith
  exact Prod.ext (by exact_mod_cast hx) (by exact_mod_cast hy)

/-- Abelianization homomorphism `π₁(Surface 1 1, basepoint) → Multiplicative (ℤ × ℤ)`. -/
def abelianizeHom : FG →* Multiplicative (ℤ × ℤ) where
  toFun a := Quotient.liftOn a (fun γ => Multiplicative.ofAdd (netShift γ)) fun _ _ h =>
    congrArg Multiplicative.ofAdd (netShift_eq_of_homotopic h)
  map_one' := by
    change Multiplicative.ofAdd (netShift (Path.refl basepoint)) = 1
    have h0 : liftLoop (Path.refl basepoint) = ContinuousMap.const unitInterval p0Lift :=
      (liftLoop_eq_of_lifts (Path.refl basepoint) (ContinuousMap.const _ p0Lift) rfl fun _ =>
        torusMap_basepoint.symm).symm
    have h1 := liftLoop_one_eq (Path.refl basepoint)
    rw [h0] at h1
    have hx : ((netShift (Path.refl basepoint)).1 : ℝ) = 0 := by
      have := congrArg Prod.fst h1; simp only [ContinuousMap.const_apply] at this; linarith
    have hy : ((netShift (Path.refl basepoint)).2 : ℝ) = 0 := by
      have := congrArg Prod.snd h1; simp only [ContinuousMap.const_apply] at this; linarith
    have hns : netShift (Path.refl basepoint) = (0, 0) :=
      Prod.ext (by exact_mod_cast hx) (by exact_mod_cast hy)
    rw [hns]; rfl
  map_mul' a b := by
    refine Quotient.inductionOn₂ a b fun γ₁ γ₂ => ?_
    change Quotient.liftOn (mkFG γ₁ * mkFG γ₂) _ _ =
      Multiplicative.ofAdd (netShift γ₁) * Multiplicative.ofAdd (netShift γ₂)
    rw [fg_mul_mk]
    change Multiplicative.ofAdd (netShift (γ₂.trans γ₁)) =
      Multiplicative.ofAdd (netShift γ₁) * Multiplicative.ofAdd (netShift γ₂)
    rw [netShift_trans, add_comm]; rfl

lemma netShift_eq_zero_of_mem_commutator (γ : Path basepoint basepoint)
    (hmem : (Path.Homotopic.Quotient.mk γ : FG) ∈ commutator FG) :
    netShift γ = (0, 0) := by
  have hker : commutator FG ≤ abelianizeHom.ker := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, y, rfl⟩
    change abelianizeHom (x * y * x⁻¹ * y⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_comm (abelianizeHom x) (abelianizeHom y), mul_assoc (abelianizeHom y),
      mul_inv_cancel, mul_one, mul_inv_cancel]
  have h1 : abelianizeHom (Path.Homotopic.Quotient.mk γ) = 1 := hker hmem
  exact Multiplicative.ofAdd.injective h1

lemma liftLoop_one_eq_p0Lift_of_mem_commutator (γ : Path basepoint basepoint)
    (hmem : (Path.Homotopic.Quotient.mk γ : FG) ∈ commutator FG) :
    liftLoop γ 1 = p0Lift := by
  rw [liftLoop_one_eq, netShift_eq_zero_of_mem_commutator γ hmem]
  simp [p0Lift]

/-! ### Part 2: Covering-map winding number `wind` on `ℂ` -/

/-- Safe map from nonzero complex numbers `w ≠ 0` into `Circle`. -/
def unitDir (w : ℂ) (hw : w ≠ 0) : Circle :=
  ⟨w / (‖w‖ : ℂ), by
    change w / (‖w‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg w), div_self (norm_ne_zero_iff.mpr hw)]⟩

lemma angCircle_eq_mk_arg (w : ℂ) (hw : w ≠ 0) :
    AddCircle.homeomorphCircle'.symm (unitDir w hw) = (w.arg : AddCircle (2 * Real.pi)) := by
  change (((w / (‖w‖ : ℂ)).arg : ℝ) : AddCircle (2 * Real.pi)) = (w.arg : AddCircle (2 * Real.pi))
  have hpos : (0 : ℝ) < ‖w‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hw)
  have heq : w / (‖w‖ : ℂ) = ((‖w‖⁻¹ : ℝ) : ℂ) * w := by
    rw [div_eq_mul_inv, mul_comm]; push_cast; rfl
  rw [heq, Complex.arg_real_mul w hpos]

/-- Angle path `I → AddCircle (2 * π)` of a loop `γ` avoiding `z`. -/
def angPath (γ : C(unitInterval, ℂ)) (z : ℂ) (hz : ∀ t, γ t ≠ z) :
    C(unitInterval, AddCircle (2 * Real.pi)) where
  toFun t := AddCircle.homeomorphCircle'.symm (unitDir (γ t - z) (sub_ne_zero.mpr (hz t)))
  continuous_toFun := by
    refine AddCircle.homeomorphCircle'.symm.continuous.comp ?_
    refine Continuous.subtype_mk ?_ _
    refine (γ.continuous.sub continuous_const).div
      (Complex.continuous_ofReal.comp (γ.continuous.sub continuous_const).norm) fun t => ?_
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hz t)))

lemma angPath_apply (γ : C(unitInterval, ℂ)) (z : ℂ) (hz : ∀ t, γ t ≠ z) (t : unitInterval) :
    angPath γ z hz t = ((γ t - z).arg : AddCircle (2 * Real.pi)) :=
  angCircle_eq_mk_arg (γ t - z) (sub_ne_zero.mpr (hz t))

/-- Canonical continuous lift `I → ℝ` of `angPath γ z hz`. -/
def windLift (γ : C(unitInterval, ℂ)) (z : ℂ) (hz : ∀ t, γ t ≠ z) : C(unitInterval, ℝ) :=
  cov2pi.liftPath (angPath γ z hz) (γ 0 - z).arg (angPath_apply γ z hz 0)

lemma windLift_lifts (γ : C(unitInterval, ℂ)) (z : ℂ) (hz : ∀ t, γ t ≠ z) (t : unitInterval) :
    ((windLift γ z hz t : ℝ) : AddCircle (2 * Real.pi)) = angPath γ z hz t :=
  congr_fun (cov2pi.liftPath_lifts (angPath γ z hz) (γ 0 - z).arg (angPath_apply γ z hz 0)) t

lemma addCircle2pi_eq_iff (x y : ℝ) :
    (x : AddCircle (2 * Real.pi)) = (y : AddCircle (2 * Real.pi)) ↔
      ∃ n : ℤ, y - x = (n : ℝ) * (2 * Real.pi) := by
  rw [QuotientAddGroup.eq]
  constructor
  · rintro ⟨n, hn⟩
    simp only [zsmul_eq_mul] at hn
    exact ⟨n, by linarith⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by simp only [zsmul_eq_mul]; linarith⟩

lemma windLift_closed_exists_int (γ : C(unitInterval, ℂ)) (z : ℂ) (hz : ∀ t, γ t ≠ z)
    (hclosed : γ 0 = γ 1) :
    ∃ n : ℤ, windLift γ z hz 1 - windLift γ z hz 0 = (n : ℝ) * (2 * Real.pi) := by
  rw [← addCircle2pi_eq_iff, windLift_lifts, windLift_lifts, angPath_apply, angPath_apply, hclosed]

/-- Integer winding number of a closed continuous loop `γ : C(I, ℂ)` around `z`. -/
def wind (γ : C(unitInterval, ℂ)) (z : ℂ) (hz : ∀ t, γ t ≠ z) (hclosed : γ 0 = γ 1) : ℤ :=
  (windLift_closed_exists_int γ z hz hclosed).choose

lemma wind_spec (γ : C(unitInterval, ℂ)) (z : ℂ) (hz : ∀ t, γ t ≠ z) (hclosed : γ 0 = γ 1) :
    windLift γ z hz 1 - windLift γ z hz 0 = (wind γ z hz hclosed : ℝ) * (2 * Real.pi) :=
  (windLift_closed_exists_int γ z hz hclosed).choose_spec

lemma wind_eq_of_lift (γ : C(unitInterval, ℂ)) (z : ℂ) (hz : ∀ t, γ t ≠ z) (hclosed : γ 0 = γ 1)
    (Θ : C(unitInterval, ℝ)) (hΘ : ∀ t, (Θ t : AddCircle (2 * Real.pi)) = angPath γ z hz t) :
    Θ 1 - Θ 0 = (wind γ z hz hclosed : ℝ) * (2 * Real.pi) := by
  have h0eq : (Θ 0 : AddCircle (2 * Real.pi)) = (windLift γ z hz 0 : AddCircle (2 * Real.pi)) :=
    (hΘ 0).trans (windLift_lifts γ z hz 0).symm
  obtain ⟨k, hk⟩ := (addCircle2pi_eq_iff (Θ 0) (windLift γ z hz 0)).mp h0eq
  let c : ℝ := (k : ℝ) * (2 * Real.pi)
  have hshift : (fun t => Θ t + c) = fun t => windLift γ z hz t := by
    refine cov2pi.eq_of_comp_eq (Θ.continuous.add continuous_const) (windLift γ z hz).continuous ?_ 0 (by linarith)
    ext t
    change ((Θ t + c : ℝ) : AddCircle (2 * Real.pi)) = ((windLift γ z hz t : ℝ) : AddCircle (2 * Real.pi))
    have hc : ((Θ t + c : ℝ) : AddCircle (2 * Real.pi)) = (Θ t : AddCircle (2 * Real.pi)) :=
      ((addCircle2pi_eq_iff (Θ t) (Θ t + c)).mpr ⟨k, by dsimp only [c]; ring⟩).symm
    rw [hc, hΘ t, windLift_lifts]
  have h1 := congr_fun hshift 1
  have h0 := congr_fun hshift 0
  linarith [wind_spec γ z hz hclosed]

lemma wind_eq_of_lift_int (γ : C(unitInterval, ℂ)) (z : ℂ) (hz : ∀ t, γ t ≠ z) (hclosed : γ 0 = γ 1)
    (Θ : C(unitInterval, ℝ)) (hΘ : ∀ t, (Θ t : AddCircle (2 * Real.pi)) = angPath γ z hz t)
    (n : ℤ) (hn : Θ 1 - Θ 0 = (n : ℝ) * (2 * Real.pi)) :
    wind γ z hz hclosed = n := by
  have h := (wind_eq_of_lift γ z hz hclosed Θ hΘ).symm.trans hn
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hreal : (wind γ z hz hclosed : ℝ) = (n : ℝ) := mul_right_cancel₀ hpi h
  exact_mod_cast hreal

lemma wind_homotopy_invariant (H : C(unitInterval × unitInterval, ℂ)) (z : ℂ)
    (hz : ∀ s t, H (s, t) ≠ z) (hclosed : ∀ s, H (s, 0) = H (s, 1)) :
    let γ₀ : C(unitInterval, ℂ) := ⟨fun t => H (0, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
    let γ₁ : C(unitInterval, ℂ) := ⟨fun t => H (1, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
    wind γ₀ z (hz 0) (hclosed 0) = wind γ₁ z (hz 1) (hclosed 1) := by
  intro γ₀ γ₁
  let Hang : C(unitInterval × unitInterval, AddCircle (2 * Real.pi)) :=
    ⟨fun st => AddCircle.homeomorphCircle'.symm (unitDir (H st - z) (sub_ne_zero.mpr (hz st.1 st.2))),
      AddCircle.homeomorphCircle'.symm.continuous.comp
        (Continuous.subtype_mk
          ((H.continuous.sub continuous_const).div
            (Complex.continuous_ofReal.comp (H.continuous.sub continuous_const).norm)
            fun st => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hz st.1 st.2)))) _)⟩
  have hH0 : ∀ t, Hang (0, t) = ((windLift γ₀ z (hz 0) t : ℝ) : AddCircle (2 * Real.pi)) := fun t => by
    rw [windLift_lifts]; rfl
  let ΘH : C(unitInterval × unitInterval, ℝ) := cov2pi.liftHomotopy Hang (windLift γ₀ z (hz 0)) hH0
  have hΘH_lifts : ∀ s t, ((ΘH (s, t) : ℝ) : AddCircle (2 * Real.pi)) = Hang (s, t) :=
    fun s t => congr_fun (cov2pi.liftHomotopy_lifts Hang (windLift γ₀ z (hz 0)) hH0) (s, t)
  let φ : unitInterval → ℝ := fun s => (ΘH (s, 1) - ΘH (s, 0)) / (2 * Real.pi)
  have hφ_cont : Continuous φ := by
    have h1 : Continuous fun s : unitInterval => ΘH (s, 1) :=
      ΘH.continuous.comp (continuous_id.prodMk continuous_const)
    have h0 : Continuous fun s : unitInterval => ΘH (s, 0) :=
      ΘH.continuous.comp (continuous_id.prodMk continuous_const)
    exact (h1.sub h0).div_const (2 * Real.pi)
  have hφ_eq : ∀ s : unitInterval,
      let γs : C(unitInterval, ℂ) := ⟨fun t => H (s, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
      φ s = (wind γs z (hz s) (hclosed s) : ℝ) := by
    intro s γs
    let Θs : C(unitInterval, ℝ) := ⟨fun t => ΘH (s, t), ΘH.continuous.comp (continuous_const.prodMk continuous_id)⟩
    have hΘs : ∀ t, (Θs t : AddCircle (2 * Real.pi)) = angPath γs z (hz s) t :=
      fun t => hΘH_lifts s t
    have hw := wind_eq_of_lift γs z (hz s) (hclosed s) Θs hΘs
    dsimp only [φ, Θs, ContinuousMap.coe_mk] at hw ⊢
    rw [hw, mul_div_cancel_right₀ _ (by positivity)]
  have hφ_const : φ 0 = φ 1 := by
    let n₀ : ℤ := wind γ₀ z (hz 0) (hclosed 0)
    have hn₀ : φ 0 = (n₀ : ℝ) := hφ_eq 0
    have hclopen : IsClopen {s : unitInterval | φ s = (n₀ : ℝ)} := by
      refine ⟨isClosed_eq hφ_cont continuous_const, ?_⟩
      have heq : {s : unitInterval | φ s = (n₀ : ℝ)} = φ ⁻¹' Ioo ((n₀ : ℝ) - 1 / 2) ((n₀ : ℝ) + 1 / 2) := by
        ext s; simp only [mem_ofPred_eq, mem_preimage, mem_Ioo]
        constructor
        · intro hs; rw [hs]; constructor <;> linarith
        · rintro ⟨hlo, hhi⟩
          have hm := hφ_eq s
          dsimp only at hm
          rw [hm] at hlo hhi ⊢
          set m := wind ⟨fun t => H (s, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩ z (hz s) (hclosed s)
          have h1 : n₀ - 1 < m := by
            have : ((n₀ - 1 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
            exact_mod_cast this
          have h2 : m < n₀ + 1 := by
            have : (m : ℝ) < ((n₀ + 1 : ℤ) : ℝ) := by push_cast; linarith
            exact_mod_cast this
          have hmn : m = n₀ := by omega
          exact_mod_cast hmn
      rw [heq]
      exact isOpen_Ioo.preimage hφ_cont
    have hsub : (univ : Set unitInterval) ⊆ {s | φ s = (n₀ : ℝ)} :=
      isPreconnected_univ.subset_left_of_subset_union hclopen.isOpen hclopen.isClosed.isOpen_compl
        disjoint_compl_right (fun s _ => em _) ⟨0, mem_univ _, hn₀⟩
    rw [hn₀, hsub (mem_univ 1)]
  rw [hφ_eq 0, hφ_eq 1] at hφ_const
  exact_mod_cast hφ_const

lemma wind_eq_zero_of_re_pos (γ : C(unitInterval, ℂ)) (z : ℂ) (hz : ∀ t, γ t ≠ z)
    (hclosed : γ 0 = γ 1) (hre : ∀ t, 0 < (γ t - z).re) :
    wind γ z hz hclosed = 0 := by
  let Θ : C(unitInterval, ℝ) :=
    ⟨fun t => (γ t - z).arg, by
      rw [continuous_iff_continuousAt]
      intro t
      exact (Complex.continuousAt_arg (Or.inl (hre t))).comp (f := fun u => γ u - z)
        (by fun_prop : Continuous fun u => γ u - z).continuousAt⟩
  have hΘ : ∀ t, (Θ t : AddCircle (2 * Real.pi)) = angPath γ z hz t :=
    fun t => (angPath_apply γ z hz t).symm
  refine wind_eq_of_lift_int γ z hz hclosed Θ hΘ 0 ?_
  dsimp only [Θ, ContinuousMap.coe_mk]; rw [hclosed]; simp

lemma wind_const_on_connectedComponentIn (γ : C(unitInterval, ℂ)) (hclosed : γ 0 = γ 1)
    {z₁ z₂ : ℂ} (hz₁ : ∀ t, γ t ≠ z₁) (hz₂ : ∀ t, γ t ≠ z₂)
    (hcc : z₂ ∈ connectedComponentIn (range γ)ᶜ z₁) :
    wind γ z₁ hz₁ hclosed = wind γ z₂ hz₂ hclosed := by
  have hz1_mem : z₁ ∈ (range γ)ᶜ := fun ⟨t, ht⟩ => hz₁ t ht
  let U : Set ℂ := (range γ)ᶜ
  let w0 : ℤ := wind γ z₁ hz₁ hclosed
  let S : Set ℂ := {z ∈ U | ∀ hz : ∀ t, γ t ≠ z, wind γ z hz hclosed = w0}
  have hloc : ∀ z ∈ U, ∃ r > 0, Metric.ball z r ⊆ U ∧
      ∀ z' ∈ Metric.ball z r, ∀ (hz : ∀ t, γ t ≠ z) (hz' : ∀ t, γ t ≠ z'),
        wind γ z hz hclosed = wind γ z' hz' hclosed := by
    intro z hzU
    have hUopen : IsOpen U := (isCompact_range γ.continuous).isClosed.isOpen_compl
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUopen z hzU
    refine ⟨r, hr, hball, fun z' hz' hz_ne hz'_ne => ?_⟩
    let H : C(unitInterval × unitInterval, ℂ) :=
      ⟨fun st => γ st.2 - (((1 - (st.1 : ℝ) : ℝ) : ℂ) * z + ((st.1 : ℝ) : ℂ) * z') + z, by fun_prop⟩
    have hH_ne : ∀ s t, H (s, t) ≠ z := by
      intro s t heq
      have hmid : (1 - (s : ℝ)) • z + (s : ℝ) • z' ∈ Metric.ball z r :=
        (convex_ball z r) (Metric.mem_ball_self hr) hz' (by linarith [s.2.2]) s.2.1 (by ring)
      have hγ_eq : γ t = (1 - (s : ℝ)) • z + (s : ℝ) • z' := by
        dsimp only [H, ContinuousMap.coe_mk] at heq
        rw [Complex.real_smul, Complex.real_smul]
        linear_combination heq
      exact hball hmid ⟨t, hγ_eq⟩
    have hH_cl : ∀ s, H (s, 0) = H (s, 1) := fun s => by dsimp only [H, ContinuousMap.coe_mk]; rw [hclosed]
    have hinv := wind_homotopy_invariant H z hH_ne hH_cl
    let γH0 : C(unitInterval, ℂ) := ⟨fun t => H (0, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
    let γH1 : C(unitInterval, ℂ) := ⟨fun t => H (1, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
    have hleft : wind γ z hz_ne hclosed = wind γH0 z (hH_ne 0) (hH_cl 0) := by
      refine wind_eq_of_lift_int γ z hz_ne hclosed (windLift γH0 z (hH_ne 0)) (fun t => ?_) _ (wind_spec γH0 z (hH_ne 0) (hH_cl 0))
      rw [windLift_lifts, angPath_apply, angPath_apply]
      have hev : γH0 t = γ t := by simp [γH0, H]
      rw [hev]
    have hright : wind γ z' hz'_ne hclosed = wind γH1 z (hH_ne 1) (hH_cl 1) := by
      refine wind_eq_of_lift_int γ z' hz'_ne hclosed (windLift γH1 z (hH_ne 1)) (fun t => ?_) _ (wind_spec γH1 z (hH_ne 1) (hH_cl 1))
      rw [windLift_lifts, angPath_apply, angPath_apply]
      have hev : γH1 t - z = γ t - z' := by simp [γH1, H]
      rw [hev]
    rw [hleft, hright, hinv]
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro z hzS
    obtain ⟨r, hr, hball, hconst⟩ := hloc z hzS.1
    refine ⟨Metric.ball z r, fun z' hz' => ⟨hball hz', fun hz'_ne => ?_⟩, Metric.isOpen_ball, Metric.mem_ball_self hr⟩
    have hz_ne : ∀ t, γ t ≠ z := fun t ht => hzS.1 ⟨t, ht⟩
    rw [← hconst z' hz' hz_ne hz'_ne, hzS.2 hz_ne]
  have hUS_open : IsOpen (U \ S) := by
    rw [isOpen_iff_forall_mem_open]
    intro z ⟨hzU, hzNS⟩
    obtain ⟨r, hr, hball, hconst⟩ := hloc z hzU
    refine ⟨Metric.ball z r, fun z' hz' => ⟨hball hz', fun hz'S => hzNS ⟨hzU, fun hz_ne => ?_⟩⟩,
      Metric.isOpen_ball, Metric.mem_ball_self hr⟩
    have hz'_ne : ∀ t, γ t ≠ z' := fun t ht => hball hz' ⟨t, ht⟩
    rw [hconst z' hz' hz_ne hz'_ne, hz'S.2 hz'_ne]
  have hsub : connectedComponentIn U z₁ ⊆ S :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union hS_open hUS_open
      (Set.disjoint_iff.mpr fun z ⟨h1, h2⟩ => h2.2 h1)
      (fun z hz => by
        by_cases h : z ∈ S
        · exact Or.inl h
        · exact Or.inr ⟨connectedComponentIn_subset U z₁ hz, h⟩)
      ⟨z₁, mem_connectedComponentIn hz1_mem, hz1_mem, fun _ => rfl⟩
  exact ((hsub hcc).2 hz₂).symm

lemma wind_trans (γ₁ γ₂ : C(unitInterval, ℂ)) (z : ℂ)
    (hz₁ : ∀ t, γ₁ t ≠ z) (hz₂ : ∀ t, γ₂ t ≠ z)
    (h01 : γ₁ 0 = γ₁ 1) (h02 : γ₂ 0 = γ₂ 1) (hjoin : γ₁ 1 = γ₂ 0)
    (γ₁₂ : C(unitInterval, ℂ)) (hz₁₂ : ∀ t, γ₁₂ t ≠ z) (h012 : γ₁₂ 0 = γ₁₂ 1)
    (heval : ∀ t : unitInterval, γ₁₂ t =
      if (t : ℝ) ≤ 1 / 2 then γ₁ (clamp01 (2 * (t : ℝ)))
      else γ₂ (clamp01 (2 * (t : ℝ) - 1))) :
    wind γ₁₂ z hz₁₂ h012 = wind γ₁ z hz₁ h01 + wind γ₂ z hz₂ h02 := by
  let Θ₁ := windLift γ₁ z hz₁
  let Θ₂ := windLift γ₂ z hz₂
  have hjoin_ang : (Θ₁ 1 : AddCircle (2 * Real.pi)) = (Θ₂ 0 : AddCircle (2 * Real.pi)) := by
    rw [windLift_lifts, windLift_lifts, angPath_apply, angPath_apply, hjoin]
  let c : ℝ := Θ₁ 1 - Θ₂ 0
  obtain ⟨k, hk⟩ := (addCircle2pi_eq_iff (Θ₂ 0) (Θ₁ 1)).mp hjoin_ang.symm
  let g1 : unitInterval → ℝ := fun t => Θ₁ (clamp01 (2 * (t : ℝ)))
  let g2 : unitInterval → ℝ := fun t => Θ₂ (clamp01 (2 * (t : ℝ) - 1)) + c
  let g : unitInterval → ℝ := fun t => if (t : ℝ) ≤ 1 / 2 then g1 t else g2 t
  have hg_cont : Continuous g := by
    let S1 : Set unitInterval := {u | (u : ℝ) ≤ 1 / 2}
    let S2 : Set unitInterval := {u | (1 / 2 : ℝ) ≤ (u : ℝ)}
    have hg1c : Continuous g1 :=
      Θ₁.continuous.comp (continuous_clamp01.comp (continuous_const.mul continuous_subtype_val))
    have hg2c : Continuous g2 :=
      (Θ₂.continuous.comp (continuous_clamp01.comp
        ((continuous_const.mul continuous_subtype_val).sub continuous_const))).add continuous_const
    have hc1 : ContinuousOn g S1 := hg1c.continuousOn.congr fun u hu => by
      change (u : ℝ) ≤ 1 / 2 at hu; simp only [g, hu, ↓reduceIte]
    have hc2 : ContinuousOn g S2 := hg2c.continuousOn.congr fun u hu => by
      change (1 / 2 : ℝ) ≤ (u : ℝ) at hu
      dsimp only [g]; split_ifs with hle
      · have hm : (u : ℝ) = 1 / 2 := le_antisymm hle hu
        dsimp only [g1, g2, c]
        rw [clamp01_eq_one (by linarith), clamp01_eq_zero (by linarith)]; ring
      · rfl
    have hun : S1 ∪ S2 = univ := by ext u; simp only [S1, S2, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _
    have hall := hc1.union_of_isClosed hc2 (isClosed_le continuous_subtype_val continuous_const)
      (isClosed_le continuous_const continuous_subtype_val)
    rw [hun] at hall
    exact continuousOn_univ.mp hall
  let Θ : C(unitInterval, ℝ) := ⟨g, hg_cont⟩
  have hΘ : ∀ t, (Θ t : AddCircle (2 * Real.pi)) = angPath γ₁₂ z hz₁₂ t := by
    intro t
    change (g t : AddCircle (2 * Real.pi)) = angPath γ₁₂ z hz₁₂ t
    dsimp only [g]
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [if_pos ht]
      dsimp only [g1]
      rw [windLift_lifts, angPath_apply, angPath_apply, heval t, if_pos ht]
    · rw [if_neg ht]
      dsimp only [g2]
      have hadd : ((Θ₂ (clamp01 (2 * (t : ℝ) - 1)) + c : ℝ) : AddCircle (2 * Real.pi)) =
          (Θ₂ (clamp01 (2 * (t : ℝ) - 1)) : AddCircle (2 * Real.pi)) :=
        ((addCircle2pi_eq_iff _ _).mpr ⟨k, by dsimp only [c]; linarith⟩).symm
      rw [hadd, windLift_lifts, angPath_apply, angPath_apply, heval t, if_neg ht]
  refine wind_eq_of_lift_int γ₁₂ z hz₁₂ h012 Θ hΘ (wind γ₁ z hz₁ h01 + wind γ₂ z hz₂ h02) ?_
  have hΘ0 : Θ 0 = Θ₁ 0 := by
    change g 0 = Θ₁ 0; dsimp only [g, g1]; rw [if_pos (by norm_num), clamp01_eq_zero (by norm_num)]
  have hΘ1 : Θ 1 = Θ₂ 1 + c := by
    change g 1 = Θ₂ 1 + c; dsimp only [g, g2]; rw [if_neg (by norm_num), clamp01_eq_one (by norm_num)]
  rw [hΘ0, hΘ1]
  have hs1 := wind_spec γ₁ z hz₁ h01
  have hs2 := wind_spec γ₂ z hz₂ h02
  dsimp only [c, Θ₁, Θ₂] at hs1 hs2 ⊢
  push_cast; linarith

/-! ### Part 3: Winding homomorphism `windHom` around `(1, 1) + qStarLift = (11/8, 93/56)` -/

/-- Target puncture center `c_* = (11/8, 93/56) = (1, 1) + qStarLift` in `ℂ`. -/
def cTarget : ℂ := toC (11 / 8, 93 / 56)

lemma liftLoop_ne_cTarget (γ : Path basepoint basepoint) (t : unitInterval) :
    toC (liftLoop γ t) ≠ cTarget := by
  intro heq
  have hx : (liftLoop γ t).1 = 11 / 8 := by simpa [cTarget] using congrArg Complex.re heq
  have hy : (liftLoop γ t).2 = 93 / 56 := by simpa [cTarget] using congrArg Complex.im heq
  have hl := liftLoop_lifts γ t
  rw [hx, hy] at hl
  have h11 : ((11 / 8 : ℝ) : AddCircle (1 : ℝ)) = ((3 / 8 : ℝ) : AddCircle (1 : ℝ)) :=
    ((addCircle_eq_iff_exists_int (3 / 8) (11 / 8)).mpr ⟨1, by norm_num⟩).symm
  have h93 : ((93 / 56 : ℝ) : AddCircle (1 : ℝ)) = ((37 / 56 : ℝ) : AddCircle (1 : ℝ)) :=
    ((addCircle_eq_iff_exists_int (37 / 56) (93 / 56)).mpr ⟨1, by norm_num⟩).symm
  rw [h11, h93] at hl
  exact puncture_seg_not_mem_torusMap_surface (37 / 56) le_rfl (by norm_num) (γ t) hl.symm

/-- Lifted loop in `ℂ`. -/
def liftLoopC (γ : Path basepoint basepoint) : C(unitInterval, ℂ) :=
  ⟨fun t => toC (liftLoop γ t), continuous_toC.comp (liftLoop γ).continuous⟩

lemma liftLoopC_ne_cTarget (γ : Path basepoint basepoint) (t : unitInterval) :
    liftLoopC γ t ≠ cTarget :=
  liftLoop_ne_cTarget γ t

/-- Winding number around `cTarget` of a loop in the commutator subgroup. -/
def windLoop (γ : Path basepoint basepoint) (hclosed : liftLoop γ 1 = p0Lift) : ℤ :=
  wind (liftLoopC γ) cTarget (liftLoopC_ne_cTarget γ) (by
    change toC (liftLoop γ 0) = toC (liftLoop γ 1); rw [liftLoop_zero, hclosed])

lemma windLoop_eq_of_homotopic {γ₁ γ₂ : Path basepoint basepoint}
    (h1 : liftLoop γ₁ 1 = p0Lift) (h2 : liftLoop γ₂ 1 = p0Lift) (h : γ₁.Homotopic γ₂) :
    windLoop γ₁ h1 = windLoop γ₂ h2 := by
  obtain ⟨H⟩ := h
  let HC : C(unitInterval × unitInterval, ℂ) :=
    ⟨fun st => toC (liftHomotopySurf H st), continuous_toC.comp (liftHomotopySurf H).continuous⟩
  have hne : ∀ s t, HC (s, t) ≠ cTarget := by
    intro s t heq
    have hx : (liftHomotopySurf H (s, t)).1 = 11 / 8 := by simpa [HC, cTarget] using congrArg Complex.re heq
    have hy : (liftHomotopySurf H (s, t)).2 = 93 / 56 := by simpa [HC, cTarget] using congrArg Complex.im heq
    have hl := liftHomotopySurf_lifts H s t
    rw [hx, hy] at hl
    have h11 : ((11 / 8 : ℝ) : AddCircle (1 : ℝ)) = ((3 / 8 : ℝ) : AddCircle (1 : ℝ)) :=
      ((addCircle_eq_iff_exists_int (3 / 8) (11 / 8)).mpr ⟨1, by norm_num⟩).symm
    have h93 : ((93 / 56 : ℝ) : AddCircle (1 : ℝ)) = ((37 / 56 : ℝ) : AddCircle (1 : ℝ)) :=
      ((addCircle_eq_iff_exists_int (37 / 56) (93 / 56)).mpr ⟨1, by norm_num⟩).symm
    rw [h11, h93] at hl
    exact puncture_seg_not_mem_torusMap_surface (37 / 56) le_rfl (by norm_num) (H (s, t)) hl.symm
  have hcl : ∀ s, HC (s, 0) = HC (s, 1) := fun s => by
    change toC (liftHomotopySurf H (s, 0)) = toC (liftHomotopySurf H (s, 1))
    rw [liftHomotopySurf_zero_right, liftHomotopySurf_one_right, h1]
  have hinv := wind_homotopy_invariant HC cTarget hne hcl
  let γH0 : C(unitInterval, ℂ) := ⟨fun t => HC (0, t), HC.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let γH1 : C(unitInterval, ℂ) := ⟨fun t => HC (1, t), HC.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hL : windLoop γ₁ h1 = wind γH0 cTarget (hne 0) (hcl 0) := by
    unfold windLoop
    refine wind_eq_of_lift_int _ _ _ _ (windLift γH0 cTarget (hne 0)) (fun t => ?_) _ (wind_spec γH0 cTarget (hne 0) (hcl 0))
    rw [windLift_lifts]; simp only [angPath_apply]
    have hev : γH0 t = liftLoopC γ₁ t := by
      change toC (liftHomotopySurf H (0, t)) = toC (liftLoop γ₁ t)
      rw [liftHomotopySurf_zero_left]
    rw [hev]
  have hR : windLoop γ₂ h2 = wind γH1 cTarget (hne 1) (hcl 1) := by
    unfold windLoop
    refine wind_eq_of_lift_int _ _ _ _ (windLift γH1 cTarget (hne 1)) (fun t => ?_) _ (wind_spec γH1 cTarget (hne 1) (hcl 1))
    rw [windLift_lifts]; simp only [angPath_apply]
    have hev : γH1 t = liftLoopC γ₂ t := by
      change toC (liftHomotopySurf H (1, t)) = toC (liftLoop γ₂ t)
      rw [liftHomotopySurf_one_left]
    rw [hev]
  rw [hL, hR, hinv]

lemma windLoop_trans {γ₁ γ₂ : Path basepoint basepoint}
    (h1 : liftLoop γ₁ 1 = p0Lift) (h2 : liftLoop γ₂ 1 = p0Lift)
    (h12 : liftLoop (γ₁.trans γ₂) 1 = p0Lift)
    (hns1 : netShift γ₁ = (0, 0)) :
    windLoop (γ₁.trans γ₂) h12 = windLoop γ₁ h1 + windLoop γ₂ h2 := by
  unfold windLoop
  refine wind_trans (liftLoopC γ₁) (liftLoopC γ₂) cTarget
    (liftLoop_ne_cTarget γ₁) (liftLoop_ne_cTarget γ₂)
    (by change toC (liftLoop γ₁ 0) = toC (liftLoop γ₁ 1); rw [liftLoop_zero, h1])
    (by change toC (liftLoop γ₂ 0) = toC (liftLoop γ₂ 1); rw [liftLoop_zero, h2])
    (by change toC (liftLoop γ₁ 1) = toC (liftLoop γ₂ 0); rw [h1, liftLoop_zero])
    (liftLoopC (γ₁.trans γ₂)) (liftLoop_ne_cTarget (γ₁.trans γ₂))
    (by change toC (liftLoop (γ₁.trans γ₂) 0) = toC (liftLoop (γ₁.trans γ₂) 1); rw [liftLoop_zero, h12])
    fun t => ?_
  change toC (liftLoop (γ₁.trans γ₂) t) = _
  rw [liftLoop_trans_eval γ₁ γ₂ t]
  split_ifs with ht
  · rfl
  · rw [hns1]; simp [liftLoopC]

/-- Group homomorphism `commutator FG →* Multiplicative ℤ`. -/
def windHom : commutator FG →* Multiplicative ℤ where
  toFun a :=
    Quotient.liftOn a.1
      (fun γ => if h : liftLoop γ 1 = p0Lift then Multiplicative.ofAdd (windLoop γ h) else 1)
      fun γ₁ γ₂ heq => by
        have h1eq : liftLoop γ₁ 1 = liftLoop γ₂ 1 := by
          rw [liftLoop_one_eq γ₁, liftLoop_one_eq γ₂, netShift_eq_of_homotopic heq]
        by_cases h1 : liftLoop γ₁ 1 = p0Lift
        · have h2 : liftLoop γ₂ 1 = p0Lift := h1eq.symm.trans h1
          rw [dif_pos h1, dif_pos h2]
          exact congrArg Multiplicative.ofAdd (windLoop_eq_of_homotopic h1 h2 heq)
        · have h2 : ¬ liftLoop γ₂ 1 = p0Lift := fun h => h1 (h1eq.trans h)
          rw [dif_neg h1, dif_neg h2]
  map_one' := by
    have h1mem : mkFG (Path.refl basepoint) ∈ commutator FG :=
      fg_one ▸ Subgroup.one_mem (commutator FG)
    have hrefl : liftLoop (Path.refl basepoint) 1 = p0Lift :=
      liftLoop_one_eq_p0Lift_of_mem_commutator (Path.refl basepoint) h1mem
    change (if h : liftLoop (Path.refl basepoint) 1 = p0Lift then Multiplicative.ofAdd (windLoop _ h) else 1) = 1
    rw [dif_pos hrefl]
    have h0 : liftLoop (Path.refl basepoint) = ContinuousMap.const unitInterval p0Lift :=
      (liftLoop_eq_of_lifts (Path.refl basepoint) (ContinuousMap.const _ p0Lift) rfl fun _ =>
        torusMap_basepoint.symm).symm
    have hw0 : windLoop (Path.refl basepoint) hrefl = 0 := by
      unfold windLoop
      refine wind_eq_of_lift_int _ _ _ _ (ContinuousMap.const unitInterval (toC p0Lift - cTarget).arg)
        (fun t => ?_) 0 (by simp)
      rw [angPath_apply]
      simp only [ContinuousMap.const_apply, liftLoopC, ContinuousMap.coe_mk, h0]
    rw [hw0]; rfl
  map_mul' a b := by
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    refine Quotient.inductionOn₂ a b (fun γ₁ γ₂ (ha : mkFG γ₁ ∈ commutator FG) (hb : mkFG γ₂ ∈ commutator FG) => ?_) ha hb
    have hmul_mem : mkFG (γ₂.trans γ₁) ∈ commutator FG :=
      (fg_mul_mk γ₁ γ₂) ▸ Subgroup.mul_mem _ ha hb
    have h1 := liftLoop_one_eq_p0Lift_of_mem_commutator γ₁ ha
    have h2 := liftLoop_one_eq_p0Lift_of_mem_commutator γ₂ hb
    have h21 := liftLoop_one_eq_p0Lift_of_mem_commutator (γ₂.trans γ₁) hmul_mem
    have hns2 := netShift_eq_zero_of_mem_commutator γ₂ hb
    have hcoe_mul : ((⟨mkFG γ₁, ha⟩ * ⟨mkFG γ₂, hb⟩ : commutator FG) : FG) = mkFG (γ₂.trans γ₁) :=
      fg_mul_mk γ₁ γ₂
    change Quotient.liftOn ((⟨mkFG γ₁, ha⟩ * ⟨mkFG γ₂, hb⟩ : commutator FG) : FG) _ _ =
      (if h : liftLoop γ₁ 1 = p0Lift then Multiplicative.ofAdd (windLoop γ₁ h) else 1) *
      (if h : liftLoop γ₂ 1 = p0Lift then Multiplicative.ofAdd (windLoop γ₂ h) else 1)
    rw [hcoe_mul]
    change (if h : liftLoop (γ₂.trans γ₁) 1 = p0Lift then Multiplicative.ofAdd (windLoop _ h) else 1) = _
    rw [dif_pos h21, dif_pos h1, dif_pos h2, windLoop_trans h2 h1 h21 hns2, add_comm]
    rfl

lemma windHom_apply_mk (γ : Path basepoint basepoint)
    (hmem : (Path.Homotopic.Quotient.mk γ : FG) ∈ commutator FG) :
    windHom ⟨Path.Homotopic.Quotient.mk γ, hmem⟩ =
      Multiplicative.ofAdd (windLoop γ (liftLoop_one_eq_p0Lift_of_mem_commutator γ hmem)) := by
  change (if h : liftLoop γ 1 = p0Lift then Multiplicative.ofAdd (windLoop γ h) else 1) = _
  rw [dif_pos (liftLoop_one_eq_p0Lift_of_mem_commutator γ hmem)]

/-! ### Part 4: Evaluating `windHom` on the explicit commutator `commPath` -/

/-- The explicit commutator path `commPath = (loopA * loopB) * (loopA⁻¹ * loopB⁻¹)`. -/
def commPath : Path basepoint basepoint :=
  (loopA.trans loopB).trans (loopA.symm.trans loopB.symm)

lemma commPath_mem_commutator :
    (Path.Homotopic.Quotient.mk commPath : FG) ∈ commutator FG := by
  let a : FG := mkFG loopA
  let b : FG := mkFG loopB
  have h1 : mkFG (loopA.trans loopB) = b * a := (fg_mul_mk loopB loopA).symm
  have h2 : mkFG (loopA.symm.trans loopB.symm) = b⁻¹ * a⁻¹ := by
    rw [fg_inv_mk, fg_inv_mk, fg_mul_mk]
  have hcomm : mkFG commPath = b⁻¹ * a⁻¹ * (b⁻¹)⁻¹ * (a⁻¹)⁻¹ := by
    change mkFG ((loopA.trans loopB).trans (loopA.symm.trans loopB.symm)) = _
    rw [← fg_mul_mk, h1, h2, inv_inv, inv_inv]; simp only [mul_assoc]
  change mkFG commPath ∈ commutator FG
  rw [hcomm]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top b⁻¹) (Subgroup.mem_top a⁻¹)

/-- Direct 4-piece explicit lift `commLift : I → ℝ × ℝ` of `commPath` (O(1) evaluation!). -/
def commLiftFun (t : unitInterval) : ℝ × ℝ :=
  if (t : ℝ) ≤ 1 / 4 then liftA (clamp01 (4 * (t : ℝ)))
  else if (t : ℝ) ≤ 1 / 2 then
    let p := liftB (clamp01 (4 * (t : ℝ) - 1))
    (p.1 + 1, p.2)
  else if (t : ℝ) ≤ 3 / 4 then
    let p := liftA (clamp01 (3 - 4 * (t : ℝ)))
    (p.1, p.2 + 1)
  else
    liftB (clamp01 (4 - 4 * (t : ℝ)))

lemma continuous_commLiftFun : Continuous commLiftFun := by
  let f1 : unitInterval → ℝ × ℝ := fun t => liftA (clamp01 (4 * (t : ℝ)))
  let f2 : unitInterval → ℝ × ℝ := fun t =>
    let p := liftB (clamp01 (4 * (t : ℝ) - 1)); (p.1 + 1, p.2)
  let f3 : unitInterval → ℝ × ℝ := fun t =>
    let p := liftA (clamp01 (3 - 4 * (t : ℝ))); (p.1, p.2 + 1)
  let f4 : unitInterval → ℝ × ℝ := fun t => liftB (clamp01 (4 - 4 * (t : ℝ)))
  have hf1 : Continuous f1 :=
    continuous_liftA.comp (continuous_clamp01.comp (continuous_const.mul continuous_subtype_val))
  have hf2 : Continuous f2 := by
    have hb : Continuous fun t : unitInterval => liftB (clamp01 (4 * (t : ℝ) - 1)) :=
      continuous_liftB.comp (continuous_clamp01.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const))
    exact ((continuous_fst.comp hb).add continuous_const).prodMk (continuous_snd.comp hb)
  have hf3 : Continuous f3 := by
    have ha : Continuous fun t : unitInterval => liftA (clamp01 (3 - 4 * (t : ℝ))) :=
      continuous_liftA.comp (continuous_clamp01.comp (continuous_const.sub (continuous_const.mul continuous_subtype_val)))
    exact (continuous_fst.comp ha).prodMk ((continuous_snd.comp ha).add continuous_const)
  have hf4 : Continuous f4 :=
    continuous_liftB.comp (continuous_clamp01.comp (continuous_const.sub (continuous_const.mul continuous_subtype_val)))
  let S1 : Set unitInterval := {t | (t : ℝ) ≤ 1 / 4}
  let S2 : Set unitInterval := {t | 1 / 4 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1 / 2}
  let S3 : Set unitInterval := {t | 1 / 2 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 3 / 4}
  let S4 : Set unitInterval := {t | 3 / 4 ≤ (t : ℝ)}
  have hS1 : IsClosed S1 := isClosed_le continuous_subtype_val continuous_const
  have hS2 : IsClosed S2 := (isClosed_le continuous_const continuous_subtype_val).inter
    (isClosed_le continuous_subtype_val continuous_const)
  have hS3 : IsClosed S3 := (isClosed_le continuous_const continuous_subtype_val).inter
    (isClosed_le continuous_subtype_val continuous_const)
  have hS4 : IsClosed S4 := isClosed_le continuous_const continuous_subtype_val
  have hc1 : ContinuousOn commLiftFun S1 := hf1.continuousOn.congr fun t ht => by
    change (t : ℝ) ≤ 1 / 4 at ht; simp only [commLiftFun, ht, ↓reduceIte]; rfl
  have hc2 : ContinuousOn commLiftFun S2 := hf2.continuousOn.congr fun t ht => by
    change 1 / 4 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1 / 2 at ht
    dsimp only [commLiftFun, f2]
    by_cases h14 : (t : ℝ) ≤ 1 / 4
    · rw [if_pos h14]
      have hteq : (t : ℝ) = 1 / 4 := le_antisymm h14 ht.1
      rw [clamp01_eq_one (by linarith), clamp01_eq_zero (by linarith)]
      unfold liftA liftB; norm_num
    · rw [if_neg h14, if_pos ht.2]
  have hc3 : ContinuousOn commLiftFun S3 := hf3.continuousOn.congr fun t ht => by
    change 1 / 2 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 3 / 4 at ht
    dsimp only [commLiftFun, f3]
    rw [if_neg (by linarith [ht.1])]
    by_cases h12 : (t : ℝ) ≤ 1 / 2
    · rw [if_pos h12]
      have hteq : (t : ℝ) = 1 / 2 := le_antisymm h12 ht.1
      rw [clamp01_eq_one (by linarith), clamp01_eq_one (by linarith)]
      unfold liftA liftB; norm_num
    · rw [if_neg h12, if_pos ht.2]
  have hc4 : ContinuousOn commLiftFun S4 := hf4.continuousOn.congr fun t ht => by
    change 3 / 4 ≤ (t : ℝ) at ht
    dsimp only [commLiftFun, f4]
    rw [if_neg (by linarith), if_neg (by linarith)]
    by_cases h34 : (t : ℝ) ≤ 3 / 4
    · rw [if_pos h34]
      have hteq : (t : ℝ) = 3 / 4 := le_antisymm h34 ht
      rw [clamp01_eq_zero (by linarith), clamp01_eq_one (by linarith)]
      unfold liftA liftB; norm_num
    · rw [if_neg h34]
  have hall := (hc1.union_of_isClosed hc2 hS1 hS2).union_of_isClosed (hc3.union_of_isClosed hc4 hS3 hS4)
    (hS1.union hS2) (hS3.union hS4)
  have hun : (S1 ∪ S2) ∪ (S3 ∪ S4) = univ := by
    ext t; simp only [S1, S2, S3, S4, mem_union, mem_ofPred_eq, mem_univ, iff_true]
    by_cases h1 : (t : ℝ) ≤ 1 / 4
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : (t : ℝ) ≤ 1 / 2
      · exact Or.inl (Or.inr ⟨le_of_not_ge h1, h2⟩)
      · by_cases h3 : (t : ℝ) ≤ 3 / 4
        · exact Or.inr (Or.inl ⟨le_of_not_ge h2, h3⟩)
        · exact Or.inr (Or.inr (le_of_not_ge h3))
  rw [hun] at hall
  exact continuousOn_univ.mp hall

lemma liftLoop_commPath_eq (t : unitInterval) : liftLoop commPath t = commLiftFun t := by
  let Γ : C(unitInterval, ℝ × ℝ) := ⟨commLiftFun, continuous_commLiftFun⟩
  have h0 : Γ 0 = p0Lift := by
    change commLiftFun 0 = p0Lift
    dsimp only [commLiftFun]; rw [if_pos (by norm_num), clamp01_eq_zero (by norm_num)]
    unfold liftA p0Lift; ext <;> norm_num
  have hl : ∀ u, (((Γ u).1 : AddCircle (1 : ℝ)), ((Γ u).2 : AddCircle (1 : ℝ))) = torusMap (commPath u).1 := by
    intro u
    change (((commLiftFun u).1 : AddCircle (1 : ℝ)), ((commLiftFun u).2 : AddCircle (1 : ℝ))) =
      torusMap (((loopA.trans loopB).trans (loopA.symm.trans loopB.symm)) u).1
    rw [Path.trans_apply]
    by_cases h12 : (u : ℝ) ≤ 1 / 2
    · rw [dif_pos h12, Path.trans_apply]
      by_cases h14 : (u : ℝ) ≤ 1 / 4
      · have h2 : 2 * (u : ℝ) ≤ 1 / 2 := by linarith
        rw [dif_pos h2]
        dsimp only [commLiftFun]; rw [if_pos h14]
        have harg : clamp01 (4 * (u : ℝ)) = ⟨2 * (2 * (u : ℝ)), ⟨by linarith [u.2.1], by linarith⟩⟩ :=
          Subtype.ext (by rw [clamp01_val (by linarith [u.2.1]) (by linarith)]; ring)
        rw [harg]; exact (torusMap_torusInv _).symm
      · have h2 : ¬ 2 * (u : ℝ) ≤ 1 / 2 := by linarith
        rw [dif_neg h2]
        dsimp only [commLiftFun]; rw [if_neg h14, if_pos h12]
        have harg : clamp01 (4 * (u : ℝ) - 1) = ⟨2 * (2 * (u : ℝ)) - 1, ⟨by linarith, by linarith⟩⟩ :=
          Subtype.ext (by rw [clamp01_val (by linarith) (by linarith)]; ring)
        have hadd1 : ∀ x : ℝ, ((x + 1 : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) :=
          fun x => by simpa only [Int.cast_one] using addCircle_add_int x 1
        dsimp only; rw [harg, hadd1]
        exact (torusMap_torusInv _).symm
    · rw [dif_neg h12, Path.trans_apply]
      by_cases h34 : (u : ℝ) ≤ 3 / 4
      · have h2 : 2 * (u : ℝ) - 1 ≤ 1 / 2 := by linarith
        rw [dif_pos h2]
        dsimp only [commLiftFun]; rw [if_neg (by linarith), if_neg h12, if_pos h34]
        have harg : clamp01 (3 - 4 * (u : ℝ)) =
            unitInterval.symm ⟨2 * (2 * (u : ℝ) - 1), ⟨by linarith, by linarith⟩⟩ :=
          Subtype.ext (by rw [clamp01_val (by linarith) (by linarith)]; change _ = 1 - _; ring)
        have hadd1 : ∀ x : ℝ, ((x + 1 : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) :=
          fun x => by simpa only [Int.cast_one] using addCircle_add_int x 1
        dsimp only; rw [harg, hadd1]
        exact (torusMap_torusInv _).symm
      · have h2 : ¬ 2 * (u : ℝ) - 1 ≤ 1 / 2 := by linarith
        rw [dif_neg h2]
        dsimp only [commLiftFun]; rw [if_neg (by linarith), if_neg h12, if_neg h34]
        have harg : clamp01 (4 - 4 * (u : ℝ)) =
            unitInterval.symm ⟨2 * (2 * (u : ℝ) - 1) - 1, ⟨by linarith, by linarith [u.2.2]⟩⟩ :=
          Subtype.ext (by rw [clamp01_val (by linarith [u.2.2]) (by linarith)]; change _ = 1 - _; ring)
        rw [harg]; exact (torusMap_torusInv _).symm
  exact (congr_fun (congrArg DFunLike.coe (liftLoop_eq_of_lifts commPath Γ h0 hl)) t).symm

/-- The center `zCenter = (11/8, 33/28)` of the unit square `[7/8, 15/8] × [19/28, 47/28]`. -/
def zCenter : ℂ := toC (11 / 8, 33 / 28)

/-- `commLiftFun` avoids the entire vertical segment from `zCenter` to `cTarget`! -/
lemma liftLoopC_commPath_avoids_seg (y : ℝ) (hy1 : 33 / 28 ≤ y) (hy2 : y ≤ 93 / 56) (t : unitInterval) :
    liftLoopC commPath t ≠ toC (11 / 8, y) := by
  intro heq
  have hx : (commLiftFun t).1 = 11 / 8 := by
    have := congrArg Complex.re heq; simpa [liftLoopC, liftLoop_commPath_eq] using this
  have hy : (commLiftFun t).2 = y := by
    have := congrArg Complex.im heq; simpa [liftLoopC, liftLoop_commPath_eq] using this
  unfold commLiftFun at hx hy
  split_ifs at hx hy with h1 h2 h3
  · dsimp only [liftA] at hy; linarith
  · dsimp only [liftB] at hx hy; split_ifs at hx hy <;> linarith
  · dsimp only [liftA] at hy; linarith
  · dsimp only [liftB] at hx hy; split_ifs at hx hy <;> linarith

/-- Explicit continuous angle lift `Θ : I → ℝ` of `liftLoopC commPath - zCenter` going from `θ₀` to `θ₀ + 2π`! -/
lemma windLoop_commPath_eq_one :
    windLoop commPath (liftLoop_one_eq_p0Lift_of_mem_commutator commPath commPath_mem_commutator) = 1 := by
  have hcl_p0 := liftLoop_one_eq_p0Lift_of_mem_commutator commPath commPath_mem_commutator
  have hcl : liftLoopC commPath 0 = liftLoopC commPath 1 := by
    change toC (liftLoop commPath 0) = toC (liftLoop commPath 1); rw [liftLoop_zero, hcl_p0]
  let seg : ℝ → ℂ := fun s => toC (11 / 8, (1 - s) * (33 / 28) + s * (93 / 56))
  have hseg_sub : seg '' Icc 0 1 ⊆ (range (liftLoopC commPath))ᶜ := by
    rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩ ⟨t, ht⟩
    exact liftLoopC_commPath_avoids_seg _ (by linarith) (by linarith) t ht
  have hzCenter_ne : ∀ t, liftLoopC commPath t ≠ zCenter :=
    liftLoopC_commPath_avoids_seg (33 / 28) le_rfl (by norm_num)
  have hcc : zCenter ∈ connectedComponentIn (range (liftLoopC commPath))ᶜ cTarget := by
    have hpre : IsPreconnected (seg '' Icc 0 1) :=
      isPreconnected_Icc.image seg (continuous_toC.comp (continuous_const.prodMk (by fun_prop))).continuousOn
    have hcT_in : cTarget ∈ seg '' Icc 0 1 := ⟨1, ⟨by norm_num, le_rfl⟩, by simp [seg, cTarget]⟩
    have hzC_in : zCenter ∈ seg '' Icc 0 1 := ⟨0, ⟨le_rfl, by norm_num⟩, by simp [seg, zCenter]⟩
    exact hpre.subset_connectedComponentIn hcT_in hseg_sub hzC_in
  have hmove : windLoop commPath hcl_p0 = wind (liftLoopC commPath) zCenter hzCenter_ne hcl :=
    wind_const_on_connectedComponentIn (liftLoopC commPath) hcl (liftLoop_ne_cTarget commPath) hzCenter_ne hcc
  rw [hmove]
  let w : unitInterval → ℂ := fun t => liftLoopC commPath t - zCenter
  have hw_cont : Continuous w := (liftLoopC commPath).continuous.sub continuous_const
  have hw_re : ∀ t, (w t).re = (commLiftFun t).1 - 11 / 8 := fun t => by
    simp [w, liftLoopC, liftLoop_commPath_eq, zCenter]
  have hw_im : ∀ t, (w t).im = (commLiftFun t).2 - 33 / 28 := fun t => by
    simp [w, liftLoopC, liftLoop_commPath_eq, zCenter]
  have hw_slit1 : ∀ t : unitInterval, (t : ℝ) ≤ 5 / 6 → w t ∈ Complex.slitPlane := by
    intro t ht
    have hre := hw_re t; have him := hw_im t
    unfold commLiftFun at hre him
    split_ifs at hre him with h1 h2 h3
    · dsimp only [liftA] at him; exact Or.inr (by linarith)
    · dsimp only [liftB] at hre him; split_ifs at hre him
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · dsimp only [liftA] at him; exact Or.inr (by linarith)
    · have hc : (clamp01 (4 - 4 * (t : ℝ)) : ℝ) = 4 - 4 * (t : ℝ) :=
        clamp01_val (by linarith [t.2.2]) (by linarith)
      dsimp only [liftB] at him; rw [hc] at him
      split_ifs at him <;> first | linarith | exact Or.inr (by linarith)
  have hw_re_neg : ∀ t : unitInterval, 5 / 6 ≤ (t : ℝ) → (t : ℝ) ≤ 11 / 12 → (w t).re < 0 := by
    intro t ht1 ht2
    have hre := hw_re t
    unfold commLiftFun at hre
    rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)] at hre
    have hc : (clamp01 (4 - 4 * (t : ℝ)) : ℝ) = 4 - 4 * (t : ℝ) :=
      clamp01_val (by linarith [t.2.2]) (by linarith)
    dsimp only [liftB] at hre; rw [hc] at hre
    split_ifs at hre <;> linarith
  have hw_im_neg : ∀ t : unitInterval, 11 / 12 ≤ (t : ℝ) → (w t).im < 0 := by
    intro t ht
    have him := hw_im t
    unfold commLiftFun at him
    rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)] at him
    have hc : (clamp01 (4 - 4 * (t : ℝ)) : ℝ) = 4 - 4 * (t : ℝ) :=
      clamp01_val (by linarith [t.2.2]) (by linarith)
    dsimp only [liftB] at him; rw [hc] at him
    rw [if_pos (by linarith)] at him; linarith
  have hw_56_im_pos : ∀ t : unitInterval, (t : ℝ) = 5 / 6 → 0 < (w t).im := by
    intro t ht
    have him := hw_im t
    unfold commLiftFun at him
    rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)] at him
    have hc : (clamp01 (4 - 4 * (t : ℝ)) : ℝ) = 2 / 3 := by rw [clamp01_val (by linarith) (by linarith)]; linarith
    dsimp only [liftB] at him; rw [hc] at him; norm_num at him; linarith
  let Θf : unitInterval → ℝ := fun t =>
    if (t : ℝ) ≤ 5 / 6 then (w t).arg
    else if (t : ℝ) ≤ 11 / 12 then (-w t).arg + Real.pi
    else (w t).arg + 2 * Real.pi
  have hΘ_cont : Continuous Θf := by
    let S1 : Set unitInterval := {t | (t : ℝ) ≤ 5 / 6}
    let S2 : Set unitInterval := {t | 5 / 6 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 11 / 12}
    let S3 : Set unitInterval := {t | 11 / 12 ≤ (t : ℝ)}
    have hS1 : IsClosed S1 := isClosed_le continuous_subtype_val continuous_const
    have hS2 : IsClosed S2 := (isClosed_le continuous_const continuous_subtype_val).inter
      (isClosed_le continuous_subtype_val continuous_const)
    have hS3 : IsClosed S3 := isClosed_le continuous_const continuous_subtype_val
    have hc1 : ContinuousOn Θf S1 := by
      refine ContinuousOn.congr (f := fun t => (w t).arg) ?_ fun t ht => by
        change (t : ℝ) ≤ 5 / 6 at ht; simp only [Θf, ht, ↓reduceIte]
      intro t ht
      exact ((Complex.continuousAt_arg (hw_slit1 t ht)).comp hw_cont.continuousAt).continuousWithinAt
    have hc2 : ContinuousOn Θf S2 := by
      refine ContinuousOn.congr (f := fun t => (-w t).arg + Real.pi) ?_ fun t ht => ?_
      · intro t ht
        have hpos : 0 < (-w t).re := by simp [hw_re_neg t ht.1 ht.2]
        exact (((Complex.continuousAt_arg (Or.inl hpos)).comp (f := fun u => -w u)
          (by fun_prop : Continuous fun u => -w u).continuousAt).add continuousAt_const).continuousWithinAt
      · change 5 / 6 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 11 / 12 at ht
        dsimp only [Θf]
        by_cases h56 : (t : ℝ) ≤ 5 / 6
        · rw [if_pos h56]
          have heq56 : (t : ℝ) = 5 / 6 := le_antisymm h56 ht.1
          rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos (hw_56_im_pos t heq56)]; ring
        · rw [if_neg h56, if_pos ht.2]
    have hc3 : ContinuousOn Θf S3 := by
      refine ContinuousOn.congr (f := fun t => (w t).arg + 2 * Real.pi) ?_ fun t ht => ?_
      · intro t ht
        have hne : (w t).im ≠ 0 := (hw_im_neg t ht).ne
        exact (((Complex.continuousAt_arg (Or.inr hne)).comp hw_cont.continuousAt).add continuousAt_const).continuousWithinAt
      · change 11 / 12 ≤ (t : ℝ) at ht
        dsimp only [Θf]
        rw [if_neg (by linarith)]
        by_cases h11 : (t : ℝ) ≤ 11 / 12
        · rw [if_pos h11, Complex.arg_neg_eq_arg_add_pi_of_im_neg (hw_im_neg t ht)]; ring
        · rw [if_neg h11]
    have hall := (hc1.union_of_isClosed hc2 hS1 hS2).union_of_isClosed hc3 (hS1.union hS2) hS3
    have hun : (S1 ∪ S2) ∪ S3 = univ := by
      ext t; simp only [S1, S2, S3, mem_union, mem_ofPred_eq, mem_univ, iff_true]
      by_cases h1 : (t : ℝ) ≤ 5 / 6
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : (t : ℝ) ≤ 11 / 12
        · exact Or.inl (Or.inr ⟨le_of_not_ge h1, h2⟩)
        · exact Or.inr (le_of_not_ge h2)
    rw [hun] at hall
    exact continuousOn_univ.mp hall
  let Θ : C(unitInterval, ℝ) := ⟨Θf, hΘ_cont⟩
  have hΘ_lifts : ∀ t, (Θ t : AddCircle (2 * Real.pi)) = angPath (liftLoopC commPath) zCenter hzCenter_ne t := by
    intro t
    rw [angPath_apply]
    change (Θf t : AddCircle (2 * Real.pi)) = ((w t).arg : AddCircle (2 * Real.pi))
    dsimp only [Θf]
    split_ifs with h1 h2
    · rfl
    · have hre : (w t).re < 0 := hw_re_neg t (le_of_not_ge h1) h2
      by_cases him : 0 ≤ (w t).im
      · rcases eq_or_lt_of_le him with him0 | him_pos
        · have harg : (w t).arg = Real.pi := Complex.arg_eq_pi_iff.mpr ⟨hre, him0.symm⟩
          have harg_neg : (-w t).arg = 0 := Complex.arg_eq_zero_iff.mpr ⟨by simp [hre.le], by simp [him0.symm]⟩
          rw [harg, harg_neg, zero_add]
        · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos him_pos, sub_add_cancel]
      · rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg (not_le.mp him)]
        exact ((addCircle2pi_eq_iff (w t).arg ((w t).arg + Real.pi + Real.pi)).mpr ⟨1, by ring⟩).symm
    · exact ((addCircle2pi_eq_iff (w t).arg ((w t).arg + 2 * Real.pi)).mpr ⟨1, by ring⟩).symm
  refine wind_eq_of_lift_int (liftLoopC commPath) zCenter hzCenter_ne hcl Θ hΘ_lifts 1 ?_
  have h0 : Θ 0 = (w 0).arg := by change Θf 0 = _; dsimp only [Θf]; rw [if_pos (by norm_num)]
  have h1 : Θ 1 = (w 1).arg + 2 * Real.pi := by
    change Θf 1 = _; dsimp only [Θf]; rw [if_neg (by norm_num), if_neg (by norm_num)]
  have hw01 : w 0 = w 1 := by dsimp only [w]; rw [hcl]
  rw [h0, h1, hw01]; ring


end -- WindingHom.lean

section -- Main.lean


open Set Filter Topology

/-! ### Part 1: Elementary unbounded-component lemma (zero JCT) -/

/-- The complement of the closed square `[-R, R]²` in `ℂ` is preconnected. -/
lemma isPreconnected_outerSquare {R : ℝ} (hR : 0 < R) :
    IsPreconnected {w : ℂ | R < |w.re| ∨ R < |w.im|} := by
  let H1 : Set ℂ := {w | w.re < -R}
  let H2 : Set ℂ := {w | R < w.im}
  let H3 : Set ℂ := {w | R < w.re}
  let H4 : Set ℂ := {w | w.im < -R}
  have h1 : IsPreconnected H1 := (convex_halfSpace_lt Complex.reCLM.isLinear (-R)).isPreconnected
  have h2 : IsPreconnected H2 := (convex_halfSpace_gt Complex.imCLM.isLinear R).isPreconnected
  have h3 : IsPreconnected H3 := (convex_halfSpace_gt Complex.reCLM.isLinear R).isPreconnected
  have h4 : IsPreconnected H4 := (convex_halfSpace_lt Complex.imCLM.isLinear (-R)).isPreconnected
  have h12 : IsPreconnected (H1 ∪ H2) := h1.union' ⟨⟨-2 * R, 2 * R⟩, by simp [H1]; linarith, by simp [H2]; linarith⟩ h2
  have h123 : IsPreconnected ((H1 ∪ H2) ∪ H3) :=
    h12.union' ⟨⟨2 * R, 2 * R⟩, Or.inr (by simp [H2]; linarith), by simp [H3]; linarith⟩ h3
  have h1234 : IsPreconnected (((H1 ∪ H2) ∪ H3) ∪ H4) :=
    h123.union' ⟨⟨2 * R, -2 * R⟩, Or.inr (by simp [H3]; linarith), by simp [H4]; linarith⟩ h4
  have heq : (((H1 ∪ H2) ∪ H3) ∪ H4) = {w : ℂ | R < |w.re| ∨ R < |w.im|} := by
    ext w
    simp only [H1, H2, H3, H4, mem_union, mem_ofPred_eq, lt_abs, lt_neg]
    tauto
  rwa [heq] at h1234

/-- Any nonzero translate `v + K` of a compact connected subset `K ⊂ B(0, R)` in `ℂ`
that is disjoint from `K` must lie inside the unbounded connected component of `Kᶜ`. -/
lemma translate_subset_unboundedComponent {K : Set ℂ} {R : ℝ} (hR : 0 < R)
    (hKne : K.Nonempty) (hKconn : IsPreconnected K) (hKbd : ∀ z ∈ K, ‖z‖ < R)
    {v : ℂ} (hv : v ≠ 0) (hdisj : Disjoint ((fun z => v + z) '' K) K) :
    (fun z => v + z) '' K ⊆ connectedComponentIn Kᶜ ((-2 * R : ℝ) : ℂ) := by
  let zInf : ℂ := ((-2 * R : ℝ) : ℂ)
  let Outer : Set ℂ := {w : ℂ | R < |w.re| ∨ R < |w.im|}
  let Uinf : Set ℂ := connectedComponentIn Kᶜ zInf
  have hOuter_sub : Outer ⊆ Kᶜ := by
    intro w hw hwK
    have hnorm := hKbd w hwK
    rcases hw with hre | him
    · exact not_lt_of_ge ((Complex.abs_re_le_norm w).trans hnorm.le) hre
    · exact not_lt_of_ge ((Complex.abs_im_le_norm w).trans hnorm.le) him
  have hzInf_Outer : zInf ∈ Outer := by
    left; simp [zInf, abs_of_pos hR]; linarith
  have hOuter_sub_Uinf : Outer ⊆ Uinf :=
    (isPreconnected_outerSquare hR).subset_connectedComponentIn hzInf_Outer hOuter_sub
  -- Suppose for contradiction that `(v + ·) '' K` is not contained in `Uinf`.
  by_contra hnot
  have hK_trans_conn : IsPreconnected ((fun z => v + z) '' K) :=
    hKconn.image _ (continuous_const.add continuous_id).continuousOn
  have hK_trans_sub : (fun z => v + z) '' K ⊆ Kᶜ := Set.disjoint_left.mp hdisj
  -- Then `(v + ·) '' K` is completely disjoint from `Uinf`!
  have hdisj_Uinf : Disjoint ((fun z => v + z) '' K) Uinf := by
    rw [Set.disjoint_left]
    intro w hwK hwU
    apply hnot
    change (fun z => v + z) '' K ⊆ Uinf
    have hcc : Uinf = connectedComponentIn Kᶜ w := connectedComponentIn_eq hwU
    rw [hcc]
    exact hK_trans_conn.subset_connectedComponentIn hwK hK_trans_sub
  -- Hence `Uinf ⊆ ((v + ·) '' K)ᶜ`!
  have hUinf_sub_compl : Uinf ⊆ ((fun z => v + z) '' K)ᶜ :=
    Set.disjoint_right.mp hdisj_Uinf
  -- Translation by `v` sends `Uinf` onto `connectedComponentIn ((v + ·) '' K)ᶜ (v + zInf)`.
  let W : ℂ := ((2 * R + ‖v‖ + 1 : ℝ) : ℂ)
  have hW_Uinf : W ∈ Uinf := by
    apply hOuter_sub_Uinf; left
    have hpos : 0 < 2 * R + ‖v‖ + 1 := by positivity
    simp [W, abs_of_pos hpos]; linarith [norm_nonneg v]
  have hWv_Uinf : W - v ∈ Uinf := by
    apply hOuter_sub_Uinf; left
    have hre_ge : R < (W - v).re := by
      have hv_re : v.re ≤ ‖v‖ := (le_abs_self v.re).trans (Complex.abs_re_le_norm v)
      simp only [W, Complex.sub_re, Complex.ofReal_re]
      linarith
    exact lt_of_lt_of_le hre_ge (le_abs_self _)
  -- Since `Uinf` is connected, contained in `((v + ·) '' K)ᶜ`, and meets `(v + ·) '' Uinf` at `W`,
  -- we have `Uinf ⊆ (v + ·) '' Uinf`!
  have htrans_cc : connectedComponentIn ((fun z => v + z) '' K)ᶜ W = (fun z => v + z) '' Uinf := by
    let e := Homeomorph.addLeft v
    have himg_compl : e '' Kᶜ = ((fun z => v + z) '' K)ᶜ := by
      ext z; constructor
      · rintro ⟨u, hu, rfl⟩ ⟨y, hy, hyu⟩
        exact hu (by have : y = u := add_left_cancel hyu; rwa [← this])
      · intro hz
        refine ⟨z - v, fun hmem => hz ⟨z - v, hmem, by ring⟩, by simp [e]⟩
    have hUinf_ccW : Uinf = connectedComponentIn Kᶜ (W - v) := connectedComponentIn_eq hWv_Uinf
    have hWv_Kc : W - v ∈ Kᶜ := connectedComponentIn_subset Kᶜ zInf hWv_Uinf
    have he_cc := e.image_connectedComponentIn hWv_Kc
    rw [himg_compl, ← hUinf_ccW] at he_cc
    have heW : e (W - v) = W := by simp [e]
    rw [heW] at he_cc
    exact he_cc.symm
  have hUinf_sub_trans : Uinf ⊆ (fun z => v + z) '' Uinf := by
    rw [← htrans_cc]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hW_Uinf hUinf_sub_compl
  -- Taking complements: for every `z ∈ Uinfᶜ`, `z + v ∈ Uinfᶜ`!
  have hstep : ∀ z, z ∉ Uinf → z + v ∉ Uinf := by
    intro z hz hzv
    obtain ⟨u, hu, huv⟩ := hUinf_sub_trans hzv
    have : u = z := by linear_combination huv
    exact hz (this ▸ hu)
  -- By induction, `x₀ + k • v ∉ Uinf` for all `k : ℕ`, contradicting boundedness of `Uinfᶜ`!
  obtain ⟨x₀, hx₀⟩ := hKne
  have hind : ∀ k : ℕ, x₀ + (k : ℂ) * v ∉ Uinf := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero]
      intro hmem; exact connectedComponentIn_subset Kᶜ zInf hmem hx₀
    | succ k ih =>
      have heq : x₀ + ((k + 1 : ℕ) : ℂ) * v = (x₀ + (k : ℂ) * v) + v := by push_cast; ring
      rw [heq]
      exact hstep _ ih
  let N : ℕ := Nat.ceil ((‖x₀‖ + 2 * R + 1) / ‖v‖)
  have hN_out : x₀ + (N : ℂ) * v ∈ Outer := by
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hNge : (‖x₀‖ + 2 * R + 1) / ‖v‖ ≤ (N : ℝ) := Nat.le_ceil _
    have hNmul : ‖x₀‖ + 2 * R + 1 ≤ (N : ℝ) * ‖v‖ := (div_le_iff₀ hvpos).mp hNge
    have hnorm_ge : 2 * R + 1 ≤ ‖x₀ + (N : ℂ) * v‖ := by
      have htri := norm_sub_norm_le ((N : ℂ) * v) (-x₀)
      have h1 : ‖(N : ℂ) * v‖ = (N : ℝ) * ‖v‖ := by simp
      have h2 : (N : ℂ) * v - (-x₀) = x₀ + (N : ℂ) * v := by ring
      rw [h1, h2, norm_neg] at htri
      linarith
    have hreim : ‖x₀ + (N : ℂ) * v‖ ≤ |(x₀ + (N : ℂ) * v).re| + |(x₀ + (N : ℂ) * v).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    by_cases hre : R < |(x₀ + (N : ℂ) * v).re|
    · exact Or.inl hre
    · exact Or.inr (by linarith)
  exact hind N (hOuter_sub_Uinf hN_out)

/-! ### Part 2: Every simple loop in `commutator` based at `basepoint` has `windLoop = 0` -/

lemma windLoop_eq_zero_of_simpleLoop (γ : Path basepoint basepoint)
    (hsimp : OMA.S_mo_38413.simpleLoop γ) (hcl : liftLoop γ 1 = p0Lift) :
    windLoop γ hcl = 0 := by
  let K : Set ℂ := range (liftLoopC γ)
  have hK_cpt : IsCompact K := isCompact_range (liftLoopC γ).continuous
  have hK_ne : K.Nonempty := ⟨liftLoopC γ 0, mem_range_self 0⟩
  have hK_conn : IsPreconnected K := by
    rw [show K = (liftLoopC γ) '' univ from Set.image_univ.symm]
    exact isPreconnected_univ.image _ (liftLoopC γ).continuous.continuousOn
  obtain ⟨R₀, hR₀⟩ := hK_cpt.isBounded.subset_closedBall (0 : ℂ)
  let R : ℝ := max R₀ 1 + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  have hK_bd : ∀ z ∈ K, ‖z‖ < R := by
    intro z hz
    have hle : ‖z‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hz
    have : R₀ ≤ max R₀ 1 := le_max_left _ _
    dsimp only [R]; linarith
  -- Translate by `v = (1, 1) ≠ 0` is disjoint from `K` because `γ` is a simple loop and `torusMap` is injective!
  let v : ℂ := ⟨1, 1⟩
  have hv : v ≠ 0 := by intro h; have := congrArg Complex.re h; norm_num [v] at this
  have hdisj : Disjoint ((fun z => v + z) '' K) K := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩ ⟨t, ht⟩
    have hre : 1 + (liftLoop γ s).1 = (liftLoop γ t).1 := by
      have := congrArg Complex.re ht; simpa [v, liftLoopC, toC] using this.symm
    have him : 1 + (liftLoop γ s).2 = (liftLoop γ t).2 := by
      have := congrArg Complex.im ht; simpa [v, liftLoopC, toC] using this.symm
    have htor : torusMap (γ s).1 = torusMap (γ t).1 := by
      rw [← liftLoop_lifts γ s, ← liftLoop_lifts γ t]
      apply Prod.ext
      · exact (addCircle_eq_iff_exists_int _ _).mpr ⟨1, by push_cast; linarith⟩
      · exact (addCircle_eq_iff_exists_int _ _).mpr ⟨1, by push_cast; linarith⟩
    have hγ_eq : γ s = γ t := Subtype.ext (torusMap_injOn (surface11_inClosedBox _) (surface11_inClosedBox _) htor)
    rcases hsimp s t hγ_eq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith
    · rw [liftLoop_zero, hcl] at hre; linarith
    · rw [liftLoop_zero, hcl] at hre; linarith
  -- Therefore `v + toC p0Lift = (11/8, 47/28)` lies in `Uinf := connectedComponentIn Kᶜ (-2*R)`!
  let zInf : ℂ := ((-2 * R : ℝ) : ℂ)
  have hvp0_Uinf : v + toC p0Lift ∈ connectedComponentIn Kᶜ zInf := by
    apply translate_subset_unboundedComponent hR hK_ne hK_conn hK_bd hv hdisj
    refine ⟨toC p0Lift, ⟨0, ?_⟩, rfl⟩
    change toC (liftLoop γ 0) = toC p0Lift; rw [liftLoop_zero]
  -- Connect `v + toC p0Lift = (11/8, 47/28)` to `cTarget = (11/8, 93/56)` along the open puncture segment!
  let seg : ℝ → ℂ := fun s => toC (11 / 8, (1 - s) * (47 / 28) + s * (93 / 56))
  have hseg_sub : seg '' Icc 0 1 ⊆ Kᶜ := by
    rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩ ⟨t, ht⟩
    by_cases hs : s = 0
    · rw [hs] at ht
      have heq : liftLoopC γ t = v + toC p0Lift := by
        rw [ht]; apply Complex.ext <;> simp [seg, v, toC, p0Lift] <;> norm_num
      exact Set.disjoint_left.mp hdisj ⟨toC p0Lift, ⟨0, by change toC (liftLoop γ 0) = _; rw [liftLoop_zero]⟩, rfl⟩
        ⟨t, heq⟩
    · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
      have hx : (liftLoop γ t).1 = 11 / 8 := by simpa [liftLoopC, seg] using congrArg Complex.re ht
      have hy : (liftLoop γ t).2 = (1 - s) * (47 / 28) + s * (93 / 56) := by
        simpa [liftLoopC, seg] using congrArg Complex.im ht
      have hl := liftLoop_lifts γ t
      rw [hx, hy] at hl
      let b : ℝ := (1 - s) * (47 / 28) + s * (93 / 56) - 1
      have h11 : ((11 / 8 : ℝ) : AddCircle (1 : ℝ)) = ((3 / 8 : ℝ) : AddCircle (1 : ℝ)) :=
        ((addCircle_eq_iff_exists_int (3 / 8) (11 / 8)).mpr ⟨1, by norm_num⟩).symm
      have hb_eq : (((1 - s) * (47 / 28) + s * (93 / 56) : ℝ) : AddCircle (1 : ℝ)) = (b : AddCircle (1 : ℝ)) :=
        ((addCircle_eq_iff_exists_int b _).mpr ⟨1, by dsimp only [b]; ring⟩).symm
      rw [h11, hb_eq] at hl
      exact puncture_seg_not_mem_torusMap_surface b (by dsimp only [b]; linarith)
        (by dsimp only [b]; linarith) (γ t) hl.symm
  have hcTarget_Uinf : cTarget ∈ connectedComponentIn Kᶜ zInf := by
    have hpre : IsPreconnected (seg '' Icc 0 1) :=
      isPreconnected_Icc.image seg (continuous_toC.comp (continuous_const.prodMk (by fun_prop))).continuousOn
    have h0_mem : v + toC p0Lift ∈ seg '' Icc 0 1 :=
      ⟨0, ⟨le_rfl, by norm_num⟩, by apply Complex.ext <;> simp [seg, v, toC, p0Lift] <;> norm_num⟩
    have h1_mem : cTarget ∈ seg '' Icc 0 1 :=
      ⟨1, ⟨by norm_num, le_rfl⟩, by apply Complex.ext <;> simp [seg, cTarget]⟩
    rw [connectedComponentIn_eq hvp0_Uinf]
    exact hpre.subset_connectedComponentIn h0_mem hseg_sub h1_mem
  -- Evaluate `wind` at `zInf` (where `Re(γ t - zInf) > R > 0`)!
  have hzInf_re : ∀ t, 0 < (liftLoopC γ t - zInf).re := by
    intro t
    have hlt : ‖liftLoopC γ t‖ < R := hK_bd _ (mem_range_self t)
    have hre_ge : -R < (liftLoopC γ t).re := by
      have := (abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm _) hlt)).1; linarith
    simp only [Complex.sub_re, zInf, Complex.ofReal_re]; linarith
  have hzInf_ne : ∀ t, liftLoopC γ t ≠ zInf := fun t h => by
    have := hzInf_re t; rw [h, sub_self, Complex.zero_re] at this; exact lt_irrefl _ this
  have hcl_C : liftLoopC γ 0 = liftLoopC γ 1 := by
    change toC (liftLoop γ 0) = toC (liftLoop γ 1); rw [liftLoop_zero, hcl]
  unfold windLoop
  rw [← wind_const_on_connectedComponentIn (liftLoopC γ) hcl_C hzInf_ne (liftLoop_ne_cTarget γ) hcTarget_Uinf]
  exact wind_eq_zero_of_re_pos (liftLoopC γ) zInf hzInf_ne hcl_C hzInf_re

/-! ### Part 3: Final disproof of `OMA.S_mo_38413.main` -/

theorem disproof_mo_38413 : ¬ (type_of% @OMA.S_mo_38413.main) := by
  intro hmain
  have heq : Subgroup.closure (OMA.S_mo_38413.torusLoopClasses basepoint) =
      commutator (FundamentalGroup (OMA.S_mo_38413.Surface 1 1) basepoint) :=
    hmain 1 1 le_rfl basepoint basepoint_mem_boundary
  -- Every generator in `torusLoopClasses basepoint` lies in `windHom.ker.map (commutator _).subtype`!
  let Kker : Subgroup (FundamentalGroup (OMA.S_mo_38413.Surface 1 1) basepoint) :=
    windHom.ker.map (commutator (FundamentalGroup (OMA.S_mo_38413.Surface 1 1) basepoint)).subtype
  have hsub : Subgroup.closure (OMA.S_mo_38413.torusLoopClasses basepoint) ≤ Kker := by
    rw [Subgroup.closure_le]
    intro a ha
    have ha_comm : a ∈ commutator (FundamentalGroup (OMA.S_mo_38413.Surface 1 1) basepoint) := by
      rw [← heq]; exact Subgroup.subset_closure ha
    rcases ha with ⟨γ, hsimp, _, rfl⟩
    refine ⟨⟨Path.Homotopic.Quotient.mk γ, ha_comm⟩, ?_, rfl⟩
    change windHom ⟨Path.Homotopic.Quotient.mk γ, ha_comm⟩ = 1
    rw [windHom_apply_mk γ ha_comm, windLoop_eq_zero_of_simpleLoop γ hsimp]
    rfl
  rw [heq] at hsub
  obtain ⟨⟨a, ha⟩, haker, haeq⟩ := hsub commPath_mem_commutator
  have hsub_eq : (⟨a, ha⟩ : commutator (FundamentalGroup (OMA.S_mo_38413.Surface 1 1) basepoint)) =
      ⟨Path.Homotopic.Quotient.mk commPath, commPath_mem_commutator⟩ := Subtype.ext haeq
  have hw0 : windHom ⟨Path.Homotopic.Quotient.mk commPath, commPath_mem_commutator⟩ = 1 :=
    hsub_eq ▸ haker
  rw [windHom_apply_mk commPath commPath_mem_commutator, windLoop_commPath_eq_one] at hw0
  have h10 : (1 : ℤ) = 0 := Multiplicative.ofAdd.injective hw0
  omega


end -- Main.lean

end

end MO38413

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_38413.main) :=
  MO38413.disproof_mo_38413

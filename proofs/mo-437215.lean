import OMAStatements.S_mo_437215
import Mathlib

open OMA.S_mo_437215

namespace OMA.P_mo_437215

noncomputable def ev (e : QSqrt2) : ℝ := (e.a : ℝ) + (e.b : ℝ) * Real.sqrt 2

lemma s2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
lemma s2pos : 0 < Real.sqrt 2 := by positivity
lemma s2lt : Real.sqrt 2 < 2 := by nlinarith [s2sq, s2pos]

lemma ratAbs_eq (q : ℚ) : ratAbs q = |q| := by
  unfold ratAbs
  split_ifs with h
  · exact (abs_of_nonneg h).symm
  · exact (abs_of_neg (not_le.mp h)).symm

lemma bt (b : ℝ) : (b * Real.sqrt 2) * (b * Real.sqrt 2) = 2 * b * b := by
  linear_combination (b * b) * s2sq

lemma pos_iff (a b : ℚ) : posQS2Bool a b = true ↔ 0 < (a : ℝ) + (b : ℝ) * Real.sqrt 2 := by
  have hp := s2pos
  have ht := bt (b : ℝ)
  simp only [posQS2Bool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (((⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨⟨ha, hb⟩, h⟩) | ⟨⟨ha, hb⟩, h⟩)
    · have ha' : (0:ℝ) < a := by exact_mod_cast ha
      have hb' : (0:ℝ) ≤ b := by exact_mod_cast hb
      nlinarith [mul_nonneg hb' hp.le]
    · have ha' : (0:ℝ) ≤ a := by exact_mod_cast ha
      have hb' : (0:ℝ) < b := by exact_mod_cast hb
      nlinarith [mul_pos hb' hp]
    · have ha' : (0:ℝ) < a := by exact_mod_cast ha
      have hb' : (b:ℝ) < 0 := by exact_mod_cast hb
      have h' : 2 * (b:ℝ) * b < a * a := by exact_mod_cast h
      have ht0 : (b:ℝ) * Real.sqrt 2 < 0 := mul_neg_of_neg_of_pos hb' hp
      by_contra hc
      push Not at hc
      nlinarith
    · have ha' : (a:ℝ) < 0 := by exact_mod_cast ha
      have hb' : (0:ℝ) < b := by exact_mod_cast hb
      have h' : (a:ℝ) * a < 2 * b * b := by exact_mod_cast h
      have ht0 : 0 < (b:ℝ) * Real.sqrt 2 := mul_pos hb' hp
      by_contra hc
      push Not at hc
      nlinarith
  · intro h
    rcases lt_trichotomy a 0 with ha | ha | ha
    · have ha' : (a:ℝ) < 0 := by exact_mod_cast ha
      have hb' : (0:ℝ) < b := by
        by_contra hc
        push Not at hc
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hc hp.le]
      have hb : 0 < b := by exact_mod_cast hb'
      have ht0 : 0 < (b:ℝ) * Real.sqrt 2 := mul_pos hb' hp
      right
      refine ⟨⟨ha, hb⟩, ?_⟩
      have : (a:ℝ) * a < 2 * b * b := by nlinarith
      exact_mod_cast this
    · subst ha
      have hb' : (0:ℝ) < b := by
        by_contra hc
        push Not at hc
        have := mul_nonpos_of_nonpos_of_nonneg hc hp.le
        push_cast at h
        linarith
      left; left; right
      exact ⟨le_refl 0, by exact_mod_cast hb'⟩
    · have ha' : (0:ℝ) < a := by exact_mod_cast ha
      rcases le_or_gt 0 b with hb | hb
      · left; left; left; exact ⟨ha, hb⟩
      · left; right
        have hb' : (b:ℝ) < 0 := by exact_mod_cast hb
        have ht0 : (b:ℝ) * Real.sqrt 2 < 0 := mul_neg_of_neg_of_pos hb' hp
        refine ⟨⟨ha, hb⟩, ?_⟩
        have : 2 * (b:ℝ) * b < a * a := by nlinarith
        exact_mod_cast this

lemma margin (a b : ℚ) (h : posQS2Bool a b = true) :
    0 < posMargin a b ∧ ((posMargin a b : ℚ) : ℝ) ≤ (a:ℝ) + (b:ℝ) * Real.sqrt 2 := by
  have hp0 := (pos_iff a b).1 h
  have hp := s2pos
  have hs2 := s2lt
  have ht := bt (b : ℝ)
  unfold posMargin
  split_ifs with h1 h2 h3
  · obtain ⟨ha, hb⟩ := h1
    have ha' : (0:ℝ) < a := by exact_mod_cast ha
    have hb' : (0:ℝ) ≤ b := by exact_mod_cast hb
    refine ⟨by linarith, ?_⟩
    push_cast
    nlinarith [mul_nonneg hb' hp.le]
  · obtain ⟨ha, hb⟩ := h2
    have ha' : (0:ℝ) ≤ a := by exact_mod_cast ha
    have hb' : (0:ℝ) < b := by exact_mod_cast hb
    refine ⟨hb, ?_⟩
    nlinarith [mul_pos hb' hp]
  · obtain ⟨ha, hb⟩ := h3
    have ha' : (0:ℝ) < a := by exact_mod_cast ha
    have hb' : (b:ℝ) < 0 := by exact_mod_cast hb
    have ht0 : (b:ℝ) * Real.sqrt 2 < 0 := mul_neg_of_neg_of_pos hb' hp
    have hnum' : (0:ℝ) < a * a - 2 * b * b := by nlinarith
    have hnum : 0 < a * a - 2 * b * b := by exact_mod_cast hnum'
    refine ⟨div_pos hnum (by linarith), ?_⟩
    push_cast
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_self_nonneg ((a:ℝ) + b * Real.sqrt 2)]
  · push Not at h1 h2 h3
    have ha : a < 0 := by
      by_contra hc
      push Not at hc
      have hb := h2 hc
      rcases hc.lt_or_eq with hc | hc
      · exact absurd (h3 hc) (not_le.mpr (h1 hc))
      · have hb' : (b:ℝ) ≤ 0 := by exact_mod_cast hb
        have : (a:ℝ) = 0 := by exact_mod_cast hc.symm
        have := mul_nonpos_of_nonpos_of_nonneg hb' hp.le
        linarith
    have ha' : (a:ℝ) < 0 := by exact_mod_cast ha
    have hb' : (0:ℝ) < b := by
      by_contra hc
      push Not at hc
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hc hp.le]
    have hb : 0 < b := by exact_mod_cast hb'
    have ht0 : 0 < (b:ℝ) * Real.sqrt 2 := mul_pos hb' hp
    have hnum' : (0:ℝ) < 2 * b * b - a * a := by nlinarith
    have hnum : 0 < 2 * b * b - a * a := by exact_mod_cast hnum'
    refine ⟨div_pos hnum (by linarith), ?_⟩
    push_cast
    rw [div_le_iff₀ (by linarith)]
    have key : (b:ℝ) * Real.sqrt 2 - a ≤ 4 * b - 2 * a := by nlinarith
    have := mul_le_mul_of_nonneg_left key hp0.le
    nlinarith

lemma irr (a b : ℚ) (hb : b ≠ 0) (q : ℚ) : (q:ℝ) ≠ (a:ℝ) + (b:ℝ) * Real.sqrt 2 := by
  intro h
  apply irrational_sqrt_two
  refine ⟨(q - a) / b, ?_⟩
  have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  push_cast
  field_simp
  linarith

lemma no_half (q : ℚ) : 2 * q * q ≠ 1 := by
  intro h
  have h' : (2:ℝ) * q * q = 1 := by exact_mod_cast h
  have : ((q:ℝ) - (1/2) * Real.sqrt 2) * ((q:ℝ) + (1/2) * Real.sqrt 2) = 0 := by
    linear_combination (1/2) * h' - (1/4) * s2sq
  rcases mul_eq_zero.1 this with h1 | h1
  · exact irr 0 (1/2) (by norm_num) q (by push_cast; linarith)
  · exact irr 0 (-(1/2)) (by norm_num) q (by push_cast; linarith)

lemma inSeg_iff (q : ℚ) (s : StairSeg) : inSegBool q s = true ↔ ev s.lo ≤ q ∧ (q:ℝ) ≤ ev s.hi := by
  unfold inSegBool
  rw [Bool.and_eq_true]
  have key : ∀ b : Bool, ((!b) = true) ↔ ¬ (b = true) := by decide
  rw [key, key, pos_iff, pos_iff]
  unfold ev
  push_cast
  constructor
  · rintro ⟨h1, h2⟩
    push Not at h1 h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> (push Not; linarith)

lemma ratMin_le_left (x y : ℚ) : ratMin x y ≤ x := by unfold ratMin; split_ifs <;> linarith
lemma ratMin_le_right (x y : ℚ) : ratMin x y ≤ y := by unfold ratMin; split_ifs <;> linarith
lemma ratMin_pos (x y : ℚ) (hx : 0 < x) (hy : 0 < y) : 0 < ratMin x y := by
  unfold ratMin; split_ifs <;> assumption

def gapTest (u : ℚ) (s₁ s₂ : StairSeg) : Bool :=
  posQS2Bool (u - s₁.hi.a) (-s₁.hi.b) && posQS2Bool (s₂.lo.a - u) s₂.lo.b

def mkMid (u : ℚ) (s₁ s₂ : StairSeg) : StairSeg :=
  ⟨⟨u, -(ratMin (posMargin (u - s₁.hi.a) (-s₁.hi.b)) (posMargin (s₂.lo.a - u) s₂.lo.b) / 2)⟩,
   ⟨u, ratMin (posMargin (u - s₁.hi.a) (-s₁.hi.b)) (posMargin (s₂.lo.a - u) s₂.lo.b) / 2⟩,
   (s₁.val + s₂.val) / 2⟩

lemma ins_pos (u : ℚ) (s₁ s₂ : StairSeg) (rest : List StairSeg) (h : gapTest u s₁ s₂ = true) :
    insertGap u (s₁ :: s₂ :: rest) = s₁ :: mkMid u s₁ s₂ :: s₂ :: rest := by
  unfold gapTest at h
  rw [insertGap, if_pos h]
  rfl

lemma ins_neg (u : ℚ) (s₁ s₂ : StairSeg) (rest : List StairSeg) (h : gapTest u s₁ s₂ = false) :
    insertGap u (s₁ :: s₂ :: rest) = s₁ :: insertGap u (s₂ :: rest) := by
  unfold gapTest at h
  rw [insertGap, if_neg (Bool.eq_false_iff.mp h)]

lemma gap_iff (u : ℚ) (s₁ s₂ : StairSeg) :
    gapTest u s₁ s₂ = true ↔ ev s₁.hi < u ∧ (u:ℝ) < ev s₂.lo := by
  unfold gapTest
  rw [Bool.and_eq_true, pos_iff, pos_iff]
  unfold ev
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma mid_facts (u : ℚ) (s₁ s₂ : StairSeg) (hg : gapTest u s₁ s₂ = true) :
    ev s₁.hi < ev (mkMid u s₁ s₂).lo ∧ ev (mkMid u s₁ s₂).hi < ev s₂.lo ∧
    ev (mkMid u s₁ s₂).lo ≤ u ∧ (u:ℝ) ≤ ev (mkMid u s₁ s₂).hi ∧
    (∀ q : ℚ, (q:ℝ) ≠ ev (mkMid u s₁ s₂).lo) ∧ (∀ q : ℚ, (q:ℝ) ≠ ev (mkMid u s₁ s₂).hi) := by
  have hg' := hg
  unfold gapTest at hg'
  rw [Bool.and_eq_true] at hg'
  obtain ⟨m1, m1'⟩ := margin _ _ hg'.1
  obtain ⟨m2, m2'⟩ := margin _ _ hg'.2
  have hp := s2pos
  have hs2 := s2lt
  have hmin1 := ratMin_le_left (posMargin (u - s₁.hi.a) (-s₁.hi.b)) (posMargin (s₂.lo.a - u) s₂.lo.b)
  have hmin2 := ratMin_le_right (posMargin (u - s₁.hi.a) (-s₁.hi.b)) (posMargin (s₂.lo.a - u) s₂.lo.b)
  have hminp := ratMin_pos _ _ m1 m2
  have hd0 : 0 < ratMin (posMargin (u - s₁.hi.a) (-s₁.hi.b)) (posMargin (s₂.lo.a - u) s₂.lo.b) / 2 := by
    linarith
  refine ⟨?_, ?_, ?_, ?_, fun q => irr _ _ (neg_ne_zero.2 hd0.ne') q, fun q => irr _ _ hd0.ne' q⟩
  all_goals
    simp only [mkMid, ev]
    have c1 : ((ratMin (posMargin (u - s₁.hi.a) (-s₁.hi.b)) (posMargin (s₂.lo.a - u) s₂.lo.b) : ℚ) : ℝ)
        ≤ ((posMargin (u - s₁.hi.a) (-s₁.hi.b) : ℚ) : ℝ) := by exact_mod_cast hmin1
    have c2 : ((ratMin (posMargin (u - s₁.hi.a) (-s₁.hi.b)) (posMargin (s₂.lo.a - u) s₂.lo.b) : ℚ) : ℝ)
        ≤ ((posMargin (s₂.lo.a - u) s₂.lo.b : ℚ) : ℝ) := by exact_mod_cast hmin2
    have c3 : (0:ℝ) < ((ratMin (posMargin (u - s₁.hi.a) (-s₁.hi.b)) (posMargin (s₂.lo.a - u) s₂.lo.b) : ℚ) : ℝ) := by
      exact_mod_cast hminp
    push_cast at m1' m2' ⊢
    generalize ((ratMin (posMargin (u - s₁.hi.a) (-s₁.hi.b)) (posMargin (s₂.lo.a - u) s₂.lo.b) : ℚ) : ℝ) = m at c1 c2 c3 ⊢
    have c4 := mul_lt_mul_of_pos_left hs2 c3
    nlinarith

def R (s t : StairSeg) : Prop := ev s.hi < ev t.lo ∧ s.val ≤ t.val

def WF (s : StairSeg) : Prop :=
  ev s.lo ≤ ev s.hi ∧ (ev s.lo ≤ 0 ∨ ∀ q : ℚ, (q:ℝ) ≠ ev s.lo) ∧ (1 ≤ ev s.hi ∨ ∀ q : ℚ, (q:ℝ) ≠ ev s.hi)

def Chain (L : List StairSeg) : Prop := L.Pairwise R ∧ ∀ s ∈ L, WF s

lemma R_trans {a b c : StairSeg} (h1 : R a b) (hb : WF b) (h2 : R b c) : R a c :=
  ⟨by linarith [h1.1, hb.1, h2.1], le_trans h1.2 h2.2⟩

lemma chain_tail {s : StairSeg} {L : List StairSeg} (h : Chain (s :: L)) : Chain L :=
  ⟨(List.pairwise_cons.1 h.1).2, fun t ht => h.2 t (List.mem_cons_of_mem _ ht)⟩

theorem lk_some : ∀ (L : List StairSeg) (q v : ℚ), lookupSeg q L = some v →
    ∃ s ∈ L, inSegBool q s = true ∧ s.val = v
  | [], q, v, h => by simp [lookupSeg] at h
  | s :: rest, q, v, h => by
    unfold lookupSeg at h
    split_ifs at h with hs
    · exact ⟨s, by simp, hs, Option.some.inj h⟩
    · obtain ⟨t, ht, h1, h2⟩ := lk_some rest q v h
      exact ⟨t, List.mem_cons_of_mem _ ht, h1, h2⟩

theorem lk_none : ∀ (L : List StairSeg) (q : ℚ), lookupSeg q L = none →
    ∀ s ∈ L, inSegBool q s = false
  | [], q, h, s, hs => by simp at hs
  | t :: rest, q, h, s, hs => by
    unfold lookupSeg at h
    split_ifs at h with ht
    rcases List.mem_cons.1 hs with rfl | hs'
    · simpa using ht
    · exact lk_none rest q h s hs'

theorem lk_of_in : ∀ (L : List StairSeg) (q : ℚ) (s : StairSeg), s ∈ L → inSegBool q s = true →
    ∃ v, lookupSeg q L = some v
  | [], q, s, hs, _ => by simp at hs
  | t :: rest, q, s, hs, hin => by
    unfold lookupSeg
    split_ifs with ht
    · exact ⟨_, rfl⟩
    · rcases List.mem_cons.1 hs with rfl | hs'
      · exact absurd hin ht
      · exact lk_of_in rest q s hs' hin

theorem lk_of_mem : ∀ (L : List StairSeg), Chain L → ∀ (q : ℚ) (s : StairSeg), s ∈ L →
    inSegBool q s = true → lookupSeg q L = some s.val
  | [], _, q, s, hs, _ => by simp at hs
  | t :: rest, hc, q, s, hs, hin => by
    unfold lookupSeg
    rcases List.mem_cons.1 hs with rfl | hs'
    · rw [if_pos hin]
    · have hR := (List.pairwise_cons.1 hc.1).1 s hs'
      have hnot : ¬ inSegBool q t = true := by
        intro h
        rw [inSeg_iff] at hin h
        linarith [hR.1, h.2, hin.1]
      rw [if_neg hnot]
      exact lk_of_mem rest (chain_tail hc) q s hs' hin

theorem lk_le : ∀ (L : List StairSeg), Chain L → ∀ (x y v w : ℚ), lookupSeg x L = some v →
    lookupSeg y L = some w → (x:ℝ) ≤ y → v ≤ w
  | [], _, x, y, v, w, hx, _, _ => by simp [lookupSeg] at hx
  | s :: rest, hc, x, y, v, w, hx, hy, hxy => by
    unfold lookupSeg at hx hy
    have hpw := List.pairwise_cons.1 hc.1
    by_cases h1 : inSegBool x s = true
    · rw [if_pos h1] at hx
      obtain rfl := Option.some.inj hx
      by_cases h2 : inSegBool y s = true
      · rw [if_pos h2] at hy
        obtain rfl := Option.some.inj hy
        exact le_refl _
      · rw [if_neg h2] at hy
        obtain ⟨t, ht, -, rfl⟩ := lk_some rest y w hy
        exact (hpw.1 t ht).2
    · rw [if_neg h1] at hx
      by_cases h2 : inSegBool y s = true
      · exfalso
        obtain ⟨t, ht, hin, -⟩ := lk_some rest x v hx
        rw [inSeg_iff] at hin h2
        have := (hpw.1 t ht).1
        linarith [hin.1, h2.2]
      · rw [if_neg h2] at hy
        exact lk_le rest (chain_tail hc) x y v w hx hy hxy

theorem ins_sub (u : ℚ) : ∀ (L : List StairSeg) (t : StairSeg), t ∈ L → t ∈ insertGap u L
  | [], t, h => by simp at h
  | [s], t, h => by simpa [insertGap] using h
  | s₁ :: s₂ :: rest, t, h => by
    cases hg : gapTest u s₁ s₂
    · rw [ins_neg u s₁ s₂ rest hg]
      rcases List.mem_cons.1 h with rfl | h'
      · simp
      · exact List.mem_cons_of_mem _ (ins_sub u (s₂ :: rest) t h')
    · rw [ins_pos u s₁ s₂ rest hg]
      simp only [List.mem_cons] at h ⊢
      tauto

lemma ins_head (u : ℚ) (s : StairSeg) (rest : List StairSeg) : ∃ r, insertGap u (s :: rest) = s :: r := by
  cases rest with
  | nil => exact ⟨[], by simp [insertGap]⟩
  | cons s₂ rest =>
    cases hg : gapTest u s s₂
    · exact ⟨_, ins_neg u s s₂ rest hg⟩
    · exact ⟨_, ins_pos u s s₂ rest hg⟩

lemma mid_R1 (u : ℚ) (s₁ s₂ : StairSeg) (hg : gapTest u s₁ s₂ = true) (h12 : R s₁ s₂) :
    R s₁ (mkMid u s₁ s₂) :=
  ⟨(mid_facts u s₁ s₂ hg).1, by simp only [mkMid]; linarith [h12.2]⟩

lemma mid_R2 (u : ℚ) (s₁ s₂ : StairSeg) (hg : gapTest u s₁ s₂ = true) (h12 : R s₁ s₂) :
    R (mkMid u s₁ s₂) s₂ :=
  ⟨(mid_facts u s₁ s₂ hg).2.1, by simp only [mkMid]; linarith [h12.2]⟩

lemma mid_WF (u : ℚ) (s₁ s₂ : StairSeg) (hg : gapTest u s₁ s₂ = true) : WF (mkMid u s₁ s₂) := by
  obtain ⟨-, -, h3, h4, h5, h6⟩ := mid_facts u s₁ s₂ hg
  exact ⟨le_trans h3 h4, Or.inr h5, Or.inr h6⟩

theorem ins_mem (u : ℚ) : ∀ (L : List StairSeg), Chain L → ∀ t ∈ insertGap u L,
    t ∈ L ∨ (WF t ∧ ∃ s ∈ L, R s t)
  | [], _, t, ht => by simp [insertGap] at ht
  | [s], _, t, ht => by left; simpa [insertGap] using ht
  | s₁ :: s₂ :: rest, hc, t, ht => by
    cases hg : gapTest u s₁ s₂
    · rw [ins_neg u s₁ s₂ rest hg] at ht
      rcases List.mem_cons.1 ht with rfl | ht'
      · left; simp
      · rcases ins_mem u (s₂ :: rest) (chain_tail hc) t ht' with h | ⟨hw, s, hs, hR⟩
        · left; exact List.mem_cons_of_mem _ h
        · right; exact ⟨hw, s, List.mem_cons_of_mem _ hs, hR⟩
    · rw [ins_pos u s₁ s₂ rest hg] at ht
      have h12 : R s₁ s₂ := (List.pairwise_cons.1 hc.1).1 s₂ (by simp)
      rcases List.mem_cons.1 ht with rfl | ht'
      · left; simp
      rcases List.mem_cons.1 ht' with rfl | ht''
      · right; exact ⟨mid_WF u s₁ s₂ hg, s₁, by simp, mid_R1 u s₁ s₂ hg h12⟩
      · left; exact List.mem_cons_of_mem _ ht''

theorem ins_chain (u : ℚ) : ∀ (L : List StairSeg), Chain L → Chain (insertGap u L)
  | [], h => by simpa [insertGap] using h
  | [s], h => by simpa [insertGap] using h
  | s₁ :: s₂ :: rest, hc => by
    have hpw := List.pairwise_cons.1 hc.1
    have h12 : R s₁ s₂ := hpw.1 s₂ (by simp)
    have hwf1 := hc.2 s₁ (by simp)
    cases hg : gapTest u s₁ s₂
    · rw [ins_neg u s₁ s₂ rest hg]
      have ih := ins_chain u (s₂ :: rest) (chain_tail hc)
      refine ⟨List.pairwise_cons.2 ⟨?_, ih.1⟩, ?_⟩
      · intro t ht
        rcases ins_mem u (s₂ :: rest) (chain_tail hc) t ht with h | ⟨_, s, hs, hR⟩
        · exact hpw.1 t h
        · exact R_trans (hpw.1 s hs) ((chain_tail hc).2 s hs) hR
      · intro t ht
        rcases List.mem_cons.1 ht with rfl | ht'
        · exact hwf1
        · exact ih.2 t ht'
    · rw [ins_pos u s₁ s₂ rest hg]
      have hwf2 := hc.2 s₂ (by simp)
      have hp2 := List.pairwise_cons.1 hpw.2
      have hR1 := mid_R1 u s₁ s₂ hg h12
      have hR2 := mid_R2 u s₁ s₂ hg h12
      refine ⟨List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨?_, hpw.2⟩⟩, ?_⟩
      · intro t ht
        rcases List.mem_cons.1 ht with rfl | ht'
        · exact hR1
        · exact hpw.1 t ht'
      · intro t ht
        rcases List.mem_cons.1 ht with rfl | ht'
        · exact hR2
        · exact R_trans hR2 hwf2 (hp2.1 t ht')
      · intro t ht
        simp only [List.mem_cons] at ht
        rcases ht with rfl | rfl | ht
        · exact hwf1
        · exact mid_WF u s₁ s₂ hg
        · exact hc.2 t (by simp [ht])

theorem cover (u : ℚ) : ∀ (rest : List StairSeg) (s : StairSeg), ev s.lo ≤ u →
    (∃ t ∈ s :: rest, (u:ℝ) ≤ ev t.hi) → (∀ t ∈ s :: rest, inSegBool u t = false) →
    ∃ t ∈ insertGap u (s :: rest), inSegBool u t = true
  | [], s, hlo, ⟨t, ht, hhi⟩, hnot => by
    exfalso
    simp only [List.mem_singleton] at ht
    subst ht
    have := hnot t (by simp)
    rw [← Bool.not_eq_true, inSeg_iff] at this
    exact this ⟨hlo, hhi⟩
  | s₂ :: rest, s, hlo, ⟨t, ht, hhi⟩, hnot => by
    have hs := hnot s (by simp)
    rw [← Bool.not_eq_true, inSeg_iff] at hs
    have hgt : ev s.hi < u := by
      by_contra h
      push Not at h
      exact hs ⟨hlo, h⟩
    cases hg : gapTest u s s₂
    · rw [ins_neg u s s₂ rest hg]
      have hlo2 : ev s₂.lo ≤ u := by
        by_contra h
        push Not at h
        have : gapTest u s s₂ = true := (gap_iff u s s₂).2 ⟨hgt, h⟩
        rw [hg] at this
        exact absurd this (by decide)
      have ht2 : ∃ t ∈ s₂ :: rest, (u:ℝ) ≤ ev t.hi := by
        rcases List.mem_cons.1 ht with rfl | ht'
        · exfalso; linarith
        · exact ⟨t, ht', hhi⟩
      obtain ⟨t', ht', hin⟩ := cover u rest s₂ hlo2 ht2 (fun x hx => hnot x (List.mem_cons_of_mem _ hx))
      exact ⟨t', List.mem_cons_of_mem _ ht', hin⟩
    · rw [ins_pos u s s₂ rest hg]
      have := mid_facts u s s₂ hg
      exact ⟨mkMid u s s₂, by simp, (inSeg_iff _ _).2 ⟨this.2.2.1, this.2.2.2.1⟩⟩

def S0 : StairSeg := ⟨ofRat 0, ⟨0, 1 / 4⟩, 0⟩
def S1 : StairSeg := ⟨⟨1, -(1 / 4)⟩, ofRat 1, 1⟩

lemma init_eq : stairInit = [S0, S1] := rfl

lemma init_chain : Chain stairInit := by
  have hs2 := s2lt
  have hp := s2pos
  rw [init_eq]
  refine ⟨List.pairwise_cons.2 ⟨?_, List.pairwise_singleton _ _⟩, ?_⟩
  · intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    refine ⟨?_, by norm_num [S0, S1]⟩
    simp only [ev, S0, S1, ofRat]
    push_cast
    nlinarith
  · intro t ht
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · refine ⟨?_, Or.inl ?_, Or.inr (fun q => irr 0 (1/4) (by norm_num) q)⟩
      · simp only [ev, S0, ofRat]; push_cast; nlinarith
      · simp only [ev, S0, ofRat]; push_cast; norm_num
    · refine ⟨?_, Or.inr (fun q => irr 1 (-(1/4)) (by norm_num) q), Or.inl ?_⟩
      · simp only [ev, S1, ofRat]; push_cast; nlinarith
      · simp only [ev, S1, ofRat]; push_cast; norm_num

lemma step_cases (enum : ℕ → ℚ) (n : ℕ) :
    stairStep enum (n+1) = stairStep enum n ∨
      stairStep enum (n+1) = insertGap (enum n) (stairStep enum n) := by
  rw [stairStep]
  split
  · split
    · left; rfl
    · right; rfl
  · left; rfl

theorem stage_chain (enum : ℕ → ℚ) : ∀ n, Chain (stairStep enum n)
  | 0 => init_chain
  | n+1 => by
    rcases step_cases enum n with h | h <;> rw [h]
    · exact stage_chain enum n
    · exact ins_chain _ _ (stage_chain enum n)

lemma stage_sub (enum : ℕ → ℚ) (n : ℕ) (t : StairSeg) (h : t ∈ stairStep enum n) :
    t ∈ stairStep enum (n+1) := by
  rcases step_cases enum n with e | e <;> rw [e]
  · exact h
  · exact ins_sub _ _ _ h

lemma stage_mono (enum : ℕ → ℚ) {n m : ℕ} (hnm : n ≤ m) (t : StairSeg) (h : t ∈ stairStep enum n) :
    t ∈ stairStep enum m := by
  induction m, hnm using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact stage_sub enum k t ih

theorem stage_head (enum : ℕ → ℚ) : ∀ n, ∃ r, stairStep enum n = S0 :: r
  | 0 => ⟨[S1], rfl⟩
  | n+1 => by
    obtain ⟨r, hr⟩ := stage_head enum n
    rcases step_cases enum n with h | h <;> rw [h, hr]
    · exact ⟨r, rfl⟩
    · exact ins_head _ _ _

lemma S0_mem (enum : ℕ → ℚ) (n : ℕ) : S0 ∈ stairStep enum n := by
  obtain ⟨r, hr⟩ := stage_head enum n
  rw [hr]; simp

lemma S1_mem (enum : ℕ → ℚ) (n : ℕ) : S1 ∈ stairStep enum n :=
  stage_mono enum (Nat.zero_le n) S1 (by rw [stairStep, init_eq]; simp)

lemma stab (enum : ℕ → ℚ) (n m : ℕ) (hnm : n ≤ m) (q v : ℚ)
    (h : lookupSeg q (stairStep enum n) = some v) : lookupSeg q (stairStep enum m) = some v := by
  obtain ⟨s, hs, hin, rfl⟩ := lk_some _ q v h
  exact lk_of_mem _ (stage_chain enum m) q s (stage_mono enum hnm s hs) hin

lemma total (enum : ℕ → ℚ) (idx : ℚ → ℕ) (hcov : ∀ q : ℚ, 0 ≤ q → q ≤ 1 → enum (idx q) = q)
    (q : ℚ) (h0 : 0 ≤ q) (h1 : q ≤ 1) : ∃ v, lookupSeg q (stairStep enum (idx q + 1)) = some v := by
  have hu : enum (idx q) = q := hcov q h0 h1
  cases hl : lookupSeg q (stairStep enum (idx q)) with
  | some v =>
    have e : stairStep enum (idx q + 1) = stairStep enum (idx q) := by
      rw [stairStep]; simp [hu, h0, h1, hl]
    rw [e, hl]
    exact ⟨v, rfl⟩
  | none =>
    have e : stairStep enum (idx q + 1) = insertGap q (stairStep enum (idx q)) := by
      rw [stairStep]; simp [hu, h0, h1, hl]
    obtain ⟨r, hr⟩ := stage_head enum (idx q)
    have hnot := lk_none _ q hl
    have hS1 := S1_mem enum (idx q)
    rw [hr] at hnot hS1
    have hlo : ev S0.lo ≤ q := by
      simp only [ev, S0, ofRat]; push_cast
      have : (0:ℝ) ≤ q := by exact_mod_cast h0
      linarith
    have hhi : (q:ℝ) ≤ ev S1.hi := by
      simp only [ev, S1, ofRat]; push_cast
      have : (q:ℝ) ≤ 1 := by exact_mod_cast h1
      linarith
    obtain ⟨t, ht, hin⟩ := cover q r S0 hlo ⟨S1, hS1, hhi⟩ hnot
    rw [e, hr]
    exact lk_of_in _ q t ht hin

lemma limit_spec (enum : ℕ → ℚ) (idx : ℚ → ℕ) (hcov : ∀ q : ℚ, 0 ≤ q → q ≤ 1 → enum (idx q) = q)
    (q : ℚ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    lookupSeg q (stairStep enum (idx q + 1)) = some (stairLimit enum idx q) := by
  obtain ⟨v, hv⟩ := total enum idx hcov q h0 h1
  unfold stairLimit
  rw [hv]

lemma limit_at (enum : ℕ → ℚ) (idx : ℚ → ℕ) (hcov : ∀ q : ℚ, 0 ≤ q → q ≤ 1 → enum (idx q) = q)
    (q : ℚ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (N : ℕ) (hN : idx q + 1 ≤ N) :
    lookupSeg q (stairStep enum N) = some (stairLimit enum idx q) :=
  stab enum _ _ hN _ _ (limit_spec enum idx hcov q h0 h1)

lemma nbhd (x : ℚ) (α β : ℝ) (hα : α ≤ 0 ∨ α < x) (hβ : 1 ≤ β ∨ (x:ℝ) < β) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ y : ℚ, 0 ≤ y → y ≤ 1 → ratAbs (y - x) < δ → α ≤ y ∧ (y:ℝ) ≤ β := by
  obtain ⟨d1, hd1, hd1'⟩ : ∃ d1 : ℚ, 0 < d1 ∧ (α ≤ 0 ∨ α ≤ (x:ℝ) - d1) := by
    rcases hα with h | h
    · exact ⟨1, one_pos, Or.inl h⟩
    · obtain ⟨d, hd, hd'⟩ := exists_rat_btwn (show (0:ℝ) < x - α by linarith)
      exact ⟨d, by exact_mod_cast hd, Or.inr (by linarith)⟩
  obtain ⟨d2, hd2, hd2'⟩ : ∃ d2 : ℚ, 0 < d2 ∧ (1 ≤ β ∨ (x:ℝ) + d2 ≤ β) := by
    rcases hβ with h | h
    · exact ⟨1, one_pos, Or.inl h⟩
    · obtain ⟨d, hd, hd'⟩ := exists_rat_btwn (show (0:ℝ) < β - x by linarith)
      exact ⟨d, by exact_mod_cast hd, Or.inr (by linarith)⟩
  refine ⟨min d1 d2, lt_min hd1 hd2, fun y hy0 hy1 hyx => ?_⟩
  rw [ratAbs_eq, abs_lt] at hyx
  have e1 : (x:ℝ) - d1 < y := by
    have : x - d1 < y := by linarith [min_le_left d1 d2, hyx.1]
    exact_mod_cast this
  have e2 : (y:ℝ) < x + d2 := by
    have : y < x + d2 := by linarith [min_le_right d1 d2, hyx.2]
    exact_mod_cast this
  have hy0' : (0:ℝ) ≤ y := by exact_mod_cast hy0
  have hy1' : (y:ℝ) ≤ 1 := by exact_mod_cast hy1
  constructor
  · rcases hd1' with h | h <;> linarith
  · rcases hd2' with h | h <;> linarith

lemma pw_of_lc (f : ℚ → ℚ) (hf : LocallyConstOnUnit f) (x : ℚ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    PointwiseZeroDerivAt f x := by
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := hf x h0 h1
  refine ⟨δ, hδ, fun y hy0 hy1 hyx => ?_⟩
  rw [hδ' y hy0 hy1 hyx, sub_self, ratAbs_eq, ratAbs_eq, abs_zero]
  exact mul_nonneg hε.le (abs_nonneg _)

lemma limit_lc (enum : ℕ → ℚ) (idx : ℚ → ℕ) (hcov : ∀ q : ℚ, 0 ≤ q → q ≤ 1 → enum (idx q) = q) :
    LocallyConstOnUnit (stairLimit enum idx) := by
  intro x hx0 hx1
  obtain ⟨s, hs, hin, hval⟩ := lk_some _ x _ (limit_spec enum idx hcov x hx0 hx1)
  have hwf := (stage_chain enum _).2 s hs
  have hin' := (inSeg_iff x s).1 hin
  have hα : ev s.lo ≤ 0 ∨ ev s.lo < x := by
    rcases hwf.2.1 with h | h
    · exact Or.inl h
    · exact Or.inr (lt_of_le_of_ne hin'.1 (fun e => h x e.symm))
  have hβ : 1 ≤ ev s.hi ∨ (x:ℝ) < ev s.hi := by
    rcases hwf.2.2 with h | h
    · exact Or.inl h
    · exact Or.inr (lt_of_le_of_ne hin'.2 (fun e => h x e))
  obtain ⟨δ, hδ, hδ'⟩ := nbhd x (ev s.lo) (ev s.hi) hα hβ
  refine ⟨δ, hδ, fun y hy0 hy1 hyx => ?_⟩
  obtain ⟨hy_lo, hy_hi⟩ := hδ' y hy0 hy1 hyx
  have h1 := limit_at enum idx hcov y hy0 hy1 (max (idx x + 1) (idx y + 1)) (le_max_right _ _)
  have h2 := lk_of_mem _ (stage_chain enum (max (idx x + 1) (idx y + 1))) y s
    (stage_mono enum (le_max_left _ _) s hs) ((inSeg_iff _ _).2 ⟨hy_lo, hy_hi⟩)
  rw [h1] at h2
  rw [Option.some.inj h2, hval]

lemma limit_mono (enum : ℕ → ℚ) (idx : ℚ → ℕ) (hcov : ∀ q : ℚ, 0 ≤ q → q ≤ 1 → enum (idx q) = q) :
    MonotoneOnUnit (stairLimit enum idx) := by
  intro x y hx hxy hy
  have hy0 : 0 ≤ y := le_trans hx hxy
  have hx1 : x ≤ 1 := le_trans hxy hy
  exact lk_le _ (stage_chain enum (max (idx x + 1) (idx y + 1))) x y _ _
    (limit_at enum idx hcov x hx hx1 _ (le_max_left _ _))
    (limit_at enum idx hcov y hy0 hy _ (le_max_right _ _)) (by exact_mod_cast hxy)

lemma limit_zero (enum : ℕ → ℚ) (idx : ℚ → ℕ) : stairLimit enum idx 0 = 0 := by
  have hp := s2pos
  have hin : inSegBool 0 S0 = true := by
    rw [inSeg_iff]; simp only [ev, S0, ofRat]; push_cast; constructor <;> nlinarith
  have := lk_of_mem _ (stage_chain enum (idx 0 + 1)) 0 S0 (S0_mem enum _) hin
  unfold stairLimit
  rw [this]
  rfl

lemma limit_one (enum : ℕ → ℚ) (idx : ℚ → ℕ) : stairLimit enum idx 1 = 1 := by
  have hp := s2pos
  have hin : inSegBool 1 S1 = true := by
    rw [inSeg_iff]; simp only [ev, S1, ofRat]; push_cast; constructor <;> nlinarith
  have := lk_of_mem _ (stage_chain enum (idx 1 + 1)) 1 S1 (S1_mem enum _) hin
  unfold stairLimit
  rw [this]
  rfl

lemma limit_half (enum : ℕ → ℚ) (idx : ℚ → ℕ) (hcov : ∀ q : ℚ, 0 ≤ q → q ≤ 1 → enum (idx q) = q)
    (he : enum 0 = 1 / 2) : stairLimit enum idx (1 / 2) = 1 / 2 := by
  have hs2 := s2lt
  have hp := s2pos
  have a0 : inSegBool (1/2) S0 = false := by
    rw [← Bool.not_eq_true, inSeg_iff]; simp only [ev, S0, ofRat]; push_cast
    intro h; linarith [h.2]
  have a1 : inSegBool (1/2) S1 = false := by
    rw [← Bool.not_eq_true, inSeg_iff]; simp only [ev, S1, ofRat]; push_cast
    intro h; linarith [h.1]
  have hl : lookupSeg (1/2) stairInit = none := by
    rw [init_eq]; simp only [lookupSeg, a0, a1]; rfl
  have hg : gapTest (1/2) S0 S1 = true := by
    rw [gap_iff]; simp only [ev, S0, S1, ofRat]; push_cast
    constructor <;> linarith
  have q0 : (0:ℚ) ≤ 1/2 := by norm_num
  have q1 : (1/2:ℚ) ≤ 1 := by norm_num
  have e1 : stairStep enum 1 = S0 :: mkMid (1/2) S0 S1 :: S1 :: [] := by
    show stairStep enum (0+1) = _
    rw [stairStep]
    simp only [he, q0, q1, decide_true, Bool.and_self, if_true]
    have : stairStep enum 0 = stairInit := rfl
    rw [this, hl, init_eq, ins_pos _ _ _ _ hg]
  have hmem : mkMid (1/2) S0 S1 ∈ stairStep enum (idx (1/2) + 1) :=
    stage_mono enum (Nat.succ_le_succ (Nat.zero_le _)) _ (by rw [e1]; simp)
  have mf := mid_facts (1/2) S0 S1 hg
  have hin : inSegBool (1/2) (mkMid (1/2) S0 S1) = true := (inSeg_iff _ _).2 ⟨mf.2.2.1, mf.2.2.2.1⟩
  have h1 := lk_of_mem _ (stage_chain enum _) _ _ hmem hin
  rw [limit_spec enum idx hcov (1/2) q0 q1] at h1
  rw [Option.some.inj h1]
  simp only [mkMid, S0, S1]
  norm_num

lemma cut_lc : LocallyConstOnUnit cutStep := by
  intro x hx0 hx1
  have hs := s2sq
  have hp := s2pos
  have hx0' : (0:ℝ) ≤ x := by exact_mod_cast hx0
  by_cases hc : 2 * x * x < 1
  · have hxr : (x:ℝ) < Real.sqrt 2 / 2 := by
      have : (2:ℝ) * x * x < 1 := by exact_mod_cast hc
      by_contra h
      push Not at h
      nlinarith [mul_le_mul h h (by positivity) hx0']
    obtain ⟨δ, hδ, hδ'⟩ := nbhd x (-1) (Real.sqrt 2 / 2) (Or.inl (by norm_num)) (Or.inr hxr)
    refine ⟨δ, hδ, fun y hy0 hy1 hyx => ?_⟩
    have hy := (hδ' y hy0 hy1 hyx).2
    have hy0' : (0:ℝ) ≤ y := by exact_mod_cast hy0
    have h3 : (2:ℝ) * y * y ≤ 1 := by nlinarith [mul_le_mul hy hy hy0' (by positivity)]
    have h4 : 2 * y * y ≤ 1 := by exact_mod_cast h3
    have h5 : 2 * y * y < 1 := lt_of_le_of_ne h4 (no_half y)
    simp only [cutStep, if_pos h5, if_pos hc]
  · have hc' : 1 < 2 * x * x := lt_of_le_of_ne (not_lt.1 hc) (Ne.symm (no_half x))
    have hxr : Real.sqrt 2 / 2 < (x:ℝ) := by
      have : (1:ℝ) < 2 * x * x := by exact_mod_cast hc'
      by_contra h
      push Not at h
      nlinarith [mul_le_mul h h hx0' (by positivity)]
    obtain ⟨δ, hδ, hδ'⟩ := nbhd x (Real.sqrt 2 / 2) 2 (Or.inr hxr) (Or.inl (by norm_num))
    refine ⟨δ, hδ, fun y hy0 hy1 hyx => ?_⟩
    have hy := (hδ' y hy0 hy1 hyx).1
    have h5 : ¬ (2 * y * y < 1) := by
      intro h
      have : (2:ℝ) * y * y < 1 := by exact_mod_cast h
      nlinarith [mul_le_mul hy hy (by positivity) (le_trans (by positivity) hy)]
    simp only [cutStep, if_neg h5, if_neg hc]

lemma cut_mono : MonotoneOnUnit cutStep := by
  intro x y hx hxy hy
  unfold cutStep
  split_ifs with h1 h2 <;> try norm_num
  nlinarith [mul_le_mul hxy hxy hx (le_trans hx hxy)]

lemma cut_nuc : ¬ UniformContOnUnit cutStep := by
  intro h
  obtain ⟨δ, hδ, hδ'⟩ := h 1 one_pos
  have hs := s2sq
  have hp := s2pos
  have hs2 := s2lt
  have hδr : (0:ℝ) < δ := by exact_mod_cast hδ
  obtain ⟨y, hy1, hy2⟩ := exists_rat_btwn
    (show Real.sqrt 2 / 2 < min (Real.sqrt 2 / 2 + δ / 2) 1 by
      rw [lt_min_iff]; constructor <;> linarith)
  obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn
    (show max (Real.sqrt 2 / 2 - δ / 2) 0 < Real.sqrt 2 / 2 by
      rw [max_lt_iff]; constructor <;> linarith)
  rw [lt_min_iff] at hy2
  rw [max_lt_iff] at hx1
  have hx0 : 0 ≤ x := by have : (0:ℝ) ≤ x := hx1.2.le; exact_mod_cast this
  have hxle : x ≤ 1 := by have : (x:ℝ) ≤ 1 := (by linarith); exact_mod_cast this
  have hy0 : 0 ≤ y := by have : (0:ℝ) ≤ y := (by linarith); exact_mod_cast this
  have hyle : y ≤ 1 := by have : (y:ℝ) ≤ 1 := hy2.2.le; exact_mod_cast this
  have hyx : ratAbs (y - x) < δ := by
    rw [ratAbs_eq, abs_lt]
    have a : (y:ℝ) - x < δ := by linarith
    have b : -(δ:ℝ) < y - x := by linarith
    constructor
    · exact_mod_cast b
    · exact_mod_cast a
  have hxq : 2 * x * x < 1 := by
    have := mul_self_lt_mul_self hx1.2.le hx2
    have : (2:ℝ) * x * x < 1 := by nlinarith
    exact_mod_cast this
  have hyq : ¬ (2 * y * y < 1) := by
    have := mul_self_lt_mul_self (by positivity) hy1
    have : (1:ℝ) < 2 * y * y := by nlinarith
    have : (1:ℚ) < 2 * y * y := by exact_mod_cast this
    exact not_lt.2 this.le
  have := hδ' x y hx0 hxle hy0 hyle hyx
  simp only [cutStep, if_pos hxq, if_neg hyq] at this
  norm_num [ratAbs] at this

lemma const_of_unif (f : ℚ → ℚ) (hf : UniformZeroDerivOnUnit f) (x : ℚ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    f x = f 0 := by
  by_contra hne
  have hd : 0 < |f x - f 0| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨δ, hδ, hδ'⟩ := hf (|f x - f 0| / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (x / δ)
  have hNpos : (0:ℚ) < N := lt_of_le_of_lt (div_nonneg h0 hδ.le) hN
  have hw0 : 0 ≤ x / N := div_nonneg h0 hNpos.le
  have hwδ : x / N < δ := by
    rw [div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hδ] at hN
    linarith
  have hNw : (N:ℚ) * (x / N) = x := by field_simp
  have key : ∀ k : ℕ, k ≤ N → |f (k * (x / N)) - f 0| ≤ (|f x - f 0| / 2) * (k * (x / N)) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : (k:ℚ) + 1 ≤ N := by exact_mod_cast hk
      have hkN : k ≤ N := by omega
      push_cast
      have hy1 : ((k:ℚ) + 1) * (x / N) ≤ 1 := by nlinarith
      have hx1 : (k:ℚ) * (x / N) ≤ 1 := by nlinarith
      have e : ((k:ℚ) + 1) * (x / N) - k * (x / N) = x / N := by ring
      have step := hδ' (k * (x / N)) (((k:ℚ) + 1) * (x / N)) (by positivity) hx1 (by positivity) hy1
        (by rw [ratAbs_eq, e, abs_of_nonneg hw0]; exact hwδ)
      rw [ratAbs_eq, ratAbs_eq, e, abs_of_nonneg hw0] at step
      calc |f (((k:ℚ) + 1) * (x / N)) - f 0|
          ≤ |f (((k:ℚ) + 1) * (x / N)) - f (k * (x / N))| + |f (k * (x / N)) - f 0| := abs_sub_le _ _ _
        _ ≤ (|f x - f 0| / 2) * (x / N) + (|f x - f 0| / 2) * (k * (x / N)) := add_le_add step (ih hkN)
        _ = (|f x - f 0| / 2) * (((k:ℚ) + 1) * (x / N)) := by ring
  have := key N le_rfl
  rw [hNw] at this
  have : (|f x - f 0| / 2) * x ≤ |f x - f 0| / 2 := by nlinarith
  linarith

def G : ℕ → ℕ → ℕ
  | _, 0 => 0
  | k, d+1 => (k+1) + G (k+1) d

theorem G_two : ∀ d k, 2 * G k d = d * (2 * k + d + 1)
  | 0, k => by simp [G]
  | d+1, k => by
    have := G_two d (k+1)
    rw [G, mul_add, this]
    ring

theorem unpair_G : ∀ d k b, b ≤ k + d → unpairAux (G k d + b) k = (k + d - b, b)
  | 0, k, b, h => by
    rw [unpairAux, if_pos (by simp only [G]; omega)]
    simp only [G]
    congr 1 <;> omega
  | d+1, k, b, h => by
    rw [unpairAux, if_neg (by simp only [G]; omega)]
    have e : G k (d+1) + b - (k+1) = G (k+1) d + b := by simp only [G]; omega
    rw [e, unpair_G d (k+1) b (by omega)]
    congr 1
    omega

lemma pair_eq (a b : ℕ) : pairNat a b = G 0 (a+b) + b := by
  unfold pairNat
  have := G_two (a+b) 0
  have h : (a+b) * (a+b+1) = 2 * G 0 (a+b) := by rw [this]; ring
  rw [h]
  omega

lemma enum_ok (q : ℚ) (h0 : 0 ≤ q) (h1 : q ≤ 1) : ratEnum (ratIdx q) = q := by
  unfold ratIdx
  rw [ratEnum]
  rw [pair_eq, unpair_G _ 0 _ (by omega)]
  have hd := q.den_nz
  have e1 : 0 + (q.num.toNat + (q.den - 1)) - (q.den - 1) = q.num.toNat := by omega
  have e2 : q.den - 1 + 1 = q.den := by omega
  simp only [e1, e2]
  have hn : (0:ℤ) ≤ q.num := Rat.num_nonneg.mpr h0
  have : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hn
  rw [this]
  exact Rat.num_div_den q

end OMA.P_mo_437215

open OMA.P_mo_437215

theorem OMA.solution : type_of% @OMA.S_mo_437215.main := by
  refine ⟨⟨no_half, cut_lc, fun x h0 h1 => pw_of_lc _ cut_lc x h0 h1, cut_mono,
    by norm_num [cutStep], by norm_num [cutStep], cut_nuc⟩,
    fun enum idx hcov => ⟨fun n m hnm q v h => stab enum n m hnm q v h,
      fun q h0 h1 => limit_spec enum idx hcov q h0 h1,
      limit_lc enum idx hcov,
      fun x h0 h1 => pw_of_lc _ (limit_lc enum idx hcov) x h0 h1,
      limit_mono enum idx hcov, limit_zero enum idx, limit_one enum idx,
      limit_half enum idx hcov⟩,
    ⟨rfl, enum_ok⟩, ⟨const_of_unif, ?_, ?_⟩⟩
  · intro h
    have := const_of_unif _ h 1 (by norm_num) (by norm_num)
    norm_num [cutStep] at this
  · intro enum idx hcov h
    have := const_of_unif _ h 1 (by norm_num) (by norm_num)
    rw [limit_zero, limit_one] at this
    norm_num at this

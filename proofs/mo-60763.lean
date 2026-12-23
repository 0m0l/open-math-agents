import OMAStatements.S_mo_60763
import Mathlib

namespace OMA.P60763
open OMA.S_mo_60763

noncomputable def cc : C(I × I × I, I) :=
  ⟨fun q => ⟨(1 - (q.1 : ℝ)) * q.2.1 + q.1 * q.2.2, by
      obtain ⟨⟨t, ht0, ht1⟩, ⟨a, ha0, ha1⟩, ⟨c, hc0, hc1⟩⟩ := q
      constructor
      · dsimp only; nlinarith
      · dsimp only; nlinarith⟩, by fun_prop⟩

lemma cc_coe (t a c : I) : ((cc (t, a, c) : I) : ℝ) = (1 - (t : ℝ)) * a + t * c := rfl

@[simp] lemma cc_zero (a c : I) : cc (0, a, c) = a := by
  apply Subtype.ext; rw [cc_coe]; simp

@[simp] lemma cc_one (a c : I) : cc (1, a, c) = c := by
  apply Subtype.ext; rw [cc_coe]; simp

@[simp] lemma cc_same (t a : I) : cc (t, a, a) = a := by
  apply Subtype.ext; rw [cc_coe]; ring

/-- straight path from `p y` to `b` -/
noncomputable def lin (p : C(I, I)) (b : I) : C(I, C(I, I)) :=
  ContinuousMap.curry ⟨fun q : I × I => cc (q.2, p q.1, b), by fun_prop⟩

lemma lin_apply (p : C(I, I)) (b y s : I) : lin p b y s = cc (s, p y, b) := rfl

noncomputable def Smap (p : C(I, I)) (b : I) : C(HF p b, HF p b) :=
  ⟨fun z => ⟨(z.1.1, lin p b z.1.1), by simp [lin_apply]⟩, by fun_prop⟩

noncomputable def stageA (p : C(I, I)) (b : I) :
    ContinuousMap.Homotopy (ContinuousMap.id (HF p b)) (Smap p b) where
  toFun q := ⟨(q.2.1.1, ContinuousMap.curry
      ⟨fun r : (I × HF p b) × I => cc (r.1.1, r.1.2.1.2 r.2, lin p b r.1.2.1.1 r.2),
        by fun_prop⟩ q), by
      constructor
      · simp [lin_apply, q.2.2.1]
      · simp [lin_apply, q.2.2.2]⟩
  continuous_toFun := by fun_prop
  map_zero_left z := by
    apply Subtype.ext; refine Prod.ext rfl ?_; ext s; simp
  map_one_left z := by
    apply Subtype.ext; refine Prod.ext rfl ?_; ext s; simp [Smap]

noncomputable def stageB (p : C(I, I)) (b x0 : I) (hx0 : p x0 = b) :
    ContinuousMap.Homotopy (Smap p b)
      (ContinuousMap.const (HF p b) ⟨(x0, lin p b x0), by simp [lin_apply, hx0]⟩) where
  toFun q := ⟨(cc (q.1, q.2.1.1, x0), lin p b (cc (q.1, q.2.1.1, x0))), by simp [lin_apply]⟩
  continuous_toFun := by fun_prop
  map_zero_left z := by
    apply Subtype.ext; simp [Smap]
  map_one_left z := by
    apply Subtype.ext; simp

lemma contr (p : C(I, I)) (b x0 : I) (hx0 : p x0 = b) : ContractibleSpace (HF p b) := by
  rw [contractible_iff_id_nullhomotopic]
  exact ⟨_, ContinuousMap.Homotopic.trans ⟨stageA p b⟩ ⟨stageB p b x0 hx0⟩⟩

noncomputable def pm : C(I, I) :=
  ⟨fun x => ⟨max 0 (min 1 (3 * (x : ℝ) - 1)), le_max_left _ _,
      max_le zero_le_one (min_le_left _ _)⟩, by fun_prop⟩

lemma pm_coe (x : I) : ((pm x : I) : ℝ) = max 0 (min 1 (3 * (x : ℝ) - 1)) := rfl

lemma pm_eq_iff (x b : I) : pm x = b ↔ (b : ℝ) = max 0 (min 1 (3 * (x : ℝ) - 1)) := by
  rw [Subtype.ext_iff, pm_coe, eq_comm]

end OMA.P60763

open OMA.P60763 OMA.S_mo_60763 in
theorem OMA.solution : type_of% @OMA.S_mo_60763.main := by
  have hfib : ∀ b : I, ∃ l r : I, l ≤ r ∧ ∀ x, pm x = b ↔ l ≤ x ∧ x ≤ r := by
    intro b
    obtain ⟨bv, hb0, hb1⟩ := b
    by_cases h0 : bv = 0
    · subst h0
      refine ⟨0, ⟨1/3, by norm_num, by norm_num⟩, ?_, ?_⟩
      · exact Subtype.mk_le_mk.mpr (by norm_num)
      · intro x
        obtain ⟨xv, hx0, hx1⟩ := x
        rw [pm_eq_iff]
        change (0:ℝ) = _ ↔ (0:ℝ) ≤ xv ∧ xv ≤ 1/3
        constructor
        · intro h
          refine ⟨hx0, ?_⟩
          by_contra hc
          have : 0 < min 1 (3 * xv - 1) := lt_min one_pos (by linarith)
          have := le_max_right 0 (min 1 (3 * xv - 1))
          linarith
        · rintro ⟨-, h⟩
          rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    by_cases h1 : bv = 1
    · subst h1
      refine ⟨⟨2/3, by norm_num, by norm_num⟩, 1, ?_, ?_⟩
      · exact Subtype.mk_le_mk.mpr (by norm_num)
      · intro x
        obtain ⟨xv, hx0, hx1⟩ := x
        rw [pm_eq_iff]
        change (1:ℝ) = _ ↔ (2/3:ℝ) ≤ xv ∧ xv ≤ 1
        constructor
        · intro h
          refine ⟨?_, hx1⟩
          by_contra hc
          have : max 0 (min 1 (3 * xv - 1)) < 1 :=
            max_lt one_pos (lt_of_le_of_lt (min_le_right _ _) (by linarith))
          linarith
        · rintro ⟨h, -⟩
          rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    · have hbl : 0 < bv := lt_of_le_of_ne hb0 (Ne.symm h0)
      have hbu : bv < 1 := lt_of_le_of_ne hb1 h1
      let m : I := ⟨(bv + 1) / 3, by constructor <;> linarith⟩
      refine ⟨m, m, le_rfl, ?_⟩
      intro x
      obtain ⟨xv, hx0, hx1⟩ := x
      rw [pm_eq_iff]
      change bv = max 0 (min 1 (3 * xv - 1)) ↔ (bv + 1) / 3 ≤ xv ∧ xv ≤ (bv + 1) / 3
      constructor
      · intro h
        rcases le_total 1 (3 * xv - 1) with h2 | h2
        · rw [min_eq_left h2, max_eq_right zero_le_one] at h; linarith
        · rw [min_eq_right h2] at h
          rcases le_total 0 (3 * xv - 1) with h3 | h3
          · rw [max_eq_right h3] at h; constructor <;> linarith
          · rw [max_eq_left h3] at h; linarith
      · rintro ⟨h, h'⟩
        have : xv = (bv + 1) / 3 := le_antisymm h' h
        subst this
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
  refine ⟨pm, ?_, hfib, ?_, ?_⟩
  · apply Subtype.ext; rw [pm_coe]; simp
  · intro b
    obtain ⟨l, r, hlr, hiff⟩ := hfib b
    exact contr pm b l ((hiff l).mpr ⟨le_rfl, hlr⟩)
  · rintro ⟨g, hg0, hg⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (g.continuous.continuousAt (x := 0)) (1/3) (by norm_num)
    let t : I := ⟨min (δ / 2) 1, le_min (by linarith) zero_le_one, min_le_right _ _⟩
    have ht : dist t 0 < δ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      change |min (δ / 2) 1 - 0| < δ
      rw [sub_zero, abs_of_nonneg (le_min (by linarith) zero_le_one)]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have h1 := hball ht
    rw [hg0, Subtype.dist_eq, Real.dist_eq] at h1
    have h2 := hg t
    rw [pm_eq_iff] at h2
    change min (δ / 2) 1 = max 0 (min 1 (3 * ((g t : I) : ℝ) - 1)) at h2
    change |((g t : I) : ℝ) - 0| < 1/3 at h1
    have hpos : 0 < min (δ / 2) 1 := lt_min (by linarith) one_pos
    have hg3 : ((g t : I) : ℝ) < 1/3 := by
      have := le_abs_self (((g t : I) : ℝ) - 0); linarith
    have : max 0 (min 1 (3 * ((g t : I) : ℝ) - 1)) = 0 :=
      max_eq_left (le_trans (min_le_right _ _) (by linarith))
    linarith

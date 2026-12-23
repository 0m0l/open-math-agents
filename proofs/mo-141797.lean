import OMAStatements.S_mo_141797
import Mathlib

open scoped NNReal

namespace OMA.Aux141797
open OMA.S_mo_141797

lemma mem_points (P : Finset Cell) (r : Rect) (p : Cell) :
    p ∈ r.points P ↔ p ∈ P ∧ r.contains p := by
  simp [Rect.points, Rect.contains]

lemma cost_le_of (P : Finset Cell) (w : Cell → ℕ) (a b : ℝ≥0) (s r : Rect)
    (hper : s.perimeter ≤ r.perimeter) (hpts : s.points P ⊆ r.points P) :
    s.cost P w a b ≤ r.cost P w a b := by
  unfold Rect.cost
  have h2 : (∑ p ∈ s.points P, w p) ≤ ∑ p ∈ r.points P, w p :=
    Finset.sum_le_sum_of_subset hpts
  have h1' : (s.perimeter : ℝ≥0) ≤ r.perimeter := by exact_mod_cast hper
  have h2' : ((∑ p ∈ s.points P, w p : ℕ) : ℝ≥0) ≤ ((∑ p ∈ r.points P, w p : ℕ) : ℝ≥0) := by
    exact_mod_cast h2
  gcongr

lemma points_mono (P : Finset Cell) (s r : Rect) (hsub : s.subbox r) :
    s.points P ⊆ r.points P := by
  intro p hp
  rw [mem_points] at hp ⊢
  unfold Rect.subbox at hsub
  unfold Rect.contains at *
  exact ⟨hp.1, by omega⟩

lemma cost_mono (P : Finset Cell) (w : Cell → ℕ) (a b : ℝ≥0) (s r : Rect)
    (hs : s.proper) (hsub : s.subbox r) : s.cost P w a b ≤ r.cost P w a b := by
  apply cost_le_of
  · unfold Rect.perimeter; unfold Rect.proper Rect.subbox at *; omega
  · exact points_mono P s r hsub

lemma hull_contains (S : Finset Cell) (h : S.Nonempty) (p : Cell) (hp : p ∈ S) :
    (Guillotine.hullBox S h).contains p := by
  unfold Guillotine.hullBox Rect.contains
  exact ⟨Finset.inf'_le _ hp, Finset.le_sup' _ hp, Finset.inf'_le _ hp, Finset.le_sup' _ hp⟩

lemma hull_proper (S : Finset Cell) (h : S.Nonempty) : (Guillotine.hullBox S h).proper := by
  obtain ⟨p, hp⟩ := h
  have := hull_contains S ⟨p, hp⟩ p hp
  unfold Rect.contains at this
  unfold Rect.proper
  omega

lemma hull_subbox (S : Finset Cell) (h : S.Nonempty) (r : Rect)
    (hr : ∀ p ∈ S, r.contains p) : (Guillotine.hullBox S h).subbox r := by
  unfold Guillotine.hullBox Rect.subbox
  refine ⟨Finset.le_inf' h _ (fun p hp => (hr p hp).1), Finset.sup'_le h _ (fun p hp => (hr p hp).2.1),
    Finset.le_inf' h _ (fun p hp => (hr p hp).2.2.1), Finset.sup'_le h _ (fun p hp => (hr p hp).2.2.2)⟩

lemma hull_attained (S : Finset Cell) (h : S.Nonempty) :
    (∃ p ∈ S, (Guillotine.hullBox S h).x₀ = p.1) ∧ (∃ p ∈ S, (Guillotine.hullBox S h).x₁ = p.1) ∧
    (∃ p ∈ S, (Guillotine.hullBox S h).y₀ = p.2) ∧ (∃ p ∈ S, (Guillotine.hullBox S h).y₁ = p.2) := by
  unfold Guillotine.hullBox
  exact ⟨Finset.exists_mem_eq_inf' h _, Finset.exists_mem_eq_sup' h _,
    Finset.exists_mem_eq_inf' h _, Finset.exists_mem_eq_sup' h _⟩

lemma tight_pos (P : Finset Cell) (r : Rect) (h : (r.points P).Nonempty) :
    tight P r = Guillotine.hullBox (r.points P) h := by
  unfold tight; rw [dif_pos h]; rfl

lemma tight_neg (P : Finset Cell) (r : Rect) (h : ¬ (r.points P).Nonempty) :
    tight P r = ⟨r.x₀, r.x₀, r.y₀, r.y₀⟩ := by
  unfold tight; rw [dif_neg h]

lemma tight_spec (P : Finset Cell) (r : Rect) (hr : r.proper) :
    (tight P r).proper ∧ (tight P r).subbox r ∧ (∀ p ∈ r.points P, (tight P r).contains p) := by
  by_cases h : (r.points P).Nonempty
  · rw [tight_pos P r h]
    refine ⟨hull_proper _ h, hull_subbox _ h r (fun p hp => ((mem_points P r p).1 hp).2),
      fun p hp => hull_contains _ h p hp⟩
  · rw [tight_neg P r h]
    refine ⟨by unfold Rect.proper; simp, by unfold Rect.subbox Rect.proper at *; dsimp only; omega, ?_⟩
    intro p hp; exact absurd ⟨p, hp⟩ h

/-- cost of tight is at most the cost of any proper rect covering the points of r -/
lemma tight_cost (P : Finset Cell) (w : Cell → ℕ) (a b : ℝ≥0) (r A : Rect) (hr : r.proper)
    (hA' : A.proper) (hcov : ∀ p ∈ r.points P, A.contains p) :
    (tight P r).cost P w a b ≤ A.cost P w a b := by
  by_cases h : (r.points P).Nonempty
  · rw [tight_pos P r h]
    have _u := hA'
    exact cost_mono P w a b _ _ (hull_proper _ h) (hull_subbox _ h A hcov)
  · have hsp := tight_spec P r hr
    apply cost_le_of
    · rw [tight_neg P r h]; unfold Rect.perimeter; simp; omega
    · intro p hp
      exfalso; apply h
      exact ⟨p, points_mono P _ _ hsp.2.1 hp⟩

lemma apart_of_subbox (s r s' r' : Rect) (h1 : s.subbox r) (h2 : s'.subbox r')
    (h : r.apart r') : s.apart s' := by
  unfold Rect.subbox at *; unfold Rect.apart at *; omega

lemma score_le (P : Finset Cell) (w : Cell → ℕ) (a b : ℝ≥0) {J : ℕ} (f : Fin J → Rect) (T : ℝ≥0) :
    score P w a b f ≤ T ↔ ∀ i, (f i).cost P w a b ≤ T := by
  unfold score; simp [Finset.sup_le_iff]

lemma cost_le_score (P : Finset Cell) (w : Cell → ℕ) (a b : ℝ≥0) {J : ℕ} (f : Fin J → Rect) (i : Fin J) :
    (f i).cost P w a b ≤ score P w a b f := by
  unfold score; exact Finset.le_sup (f := fun i => (f i).cost P w a b) (Finset.mem_univ i)

lemma tight_mem_cand (P : Finset Cell) (n m : ℕ) (r : Rect) (hr : r.inside n m) :
    tight P r ∈ candidates P n m := by
  unfold candidates
  by_cases h : (r.points P).Nonempty
  · rw [tight_pos P r h]
    apply Finset.mem_union_left
    obtain ⟨⟨p0, hp0, e0⟩, ⟨p1, hp1, e1⟩, ⟨p2, hp2, e2⟩, ⟨p3, hp3, e3⟩⟩ := hull_attained _ h
    unfold fromCoords
    rw [Finset.mem_image]
    refine ⟨((p0.1, p1.1), (p2.2, p3.2)), ?_, ?_⟩
    · have m0 := ((mem_points P r p0).1 hp0).1
      have m1 := ((mem_points P r p1).1 hp1).1
      have m2 := ((mem_points P r p2).1 hp2).1
      have m3 := ((mem_points P r p3).1 hp3).1
      simp only [Finset.mem_product, Finset.mem_image]
      exact ⟨⟨⟨p0, m0, rfl⟩, ⟨p1, m1, rfl⟩⟩, ⟨⟨p2, m2, rfl⟩, ⟨p3, m3, rfl⟩⟩⟩
    · rw [← e0, ← e1, ← e2, ← e3]
  · rw [tight_neg P r h]
    apply Finset.mem_union_right
    rw [Finset.mem_image]
    refine ⟨(r.x₀, r.y₀), ?_, rfl⟩
    unfold Rect.inside Rect.proper at hr
    simp only [Finset.mem_product, Finset.mem_range]
    omega

lemma shrink (n m J : ℕ) (P : Finset Cell) (w : Cell → ℕ) (a b : ℝ≥0) (g : Fin J → Rect)
    (hg : feasible n m P g) :
    ∃ g' ∈ layouts P n m J, score P w a b g' ≤ score P w a b g := by
  classical
  obtain ⟨hin, hap, hcov⟩ := hg
  have hsp : ∀ i, (tight P (g i)).proper ∧ (tight P (g i)).subbox (g i) ∧
      (∀ p ∈ (g i).points P, (tight P (g i)).contains p) := fun i => tight_spec P (g i) (hin i).1
  refine ⟨fun i => tight P (g i), ?_, ?_⟩
  · unfold layouts assignments
    rw [Finset.mem_filter, Finset.mem_image]
    refine ⟨⟨fun i => ⟨tight P (g i), tight_mem_cand P n m (g i) (hin i)⟩, Finset.mem_univ _, rfl⟩, ?_, ?_, ?_⟩
    · intro i
      show (tight P (g i)).inside n m
      have := hin i; have := hsp i
      unfold Rect.inside Rect.proper Rect.subbox at *
      omega
    · intro i j hij
      exact apart_of_subbox _ _ _ _ (hsp i).2.1 (hsp j).2.1 (hap i j hij)
    · intro p hp
      obtain ⟨i, hi⟩ := hcov p hp
      exact ⟨i, (hsp i).2.2 p ((mem_points P _ p).2 ⟨hp, hi⟩)⟩
  · rw [score_le]
    intro i
    exact le_trans (cost_mono P w a b _ _ (hsp i).1 (hsp i).2.1) (cost_le_score P w a b g i)

lemma mem_layouts (P : Finset Cell) (n m J : ℕ) (f : Fin J → Rect) (h : f ∈ layouts P n m J) :
    feasible n m P f := by
  classical
  unfold layouts at h
  exact (Finset.mem_filter.1 h).2

lemma mem_answers (P : Finset Cell) (w : Cell → ℕ) (a b : ℝ≥0) (n m J : ℕ) (f : Fin J → Rect) :
    f ∈ answers P w a b n m J ↔ f ∈ layouts P n m J ∧
      ∀ g ∈ layouts P n m J, score P w a b f ≤ score P w a b g := by
  unfold answers
  simp only [Finset.mem_filter]

lemma claim1 (P : Finset Cell) (w : Cell → ℕ) (a b : ℝ≥0) (n m J : ℕ) :
    (answers P w a b n m J).Nonempty ↔ ∃ g : Fin J → Rect, feasible n m P g := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, mem_layouts P n m J f ((mem_answers P w a b n m J f).1 hf).1⟩
  · rintro ⟨g, hg⟩
    obtain ⟨g', hg', -⟩ := shrink n m J P w a b g hg
    obtain ⟨f, hf, hmin⟩ := Finset.exists_min_image (layouts P n m J) (score P w a b) ⟨g', hg'⟩
    exact ⟨f, (mem_answers P w a b n m J f).2 ⟨hf, hmin⟩⟩

lemma claim2 (P : Finset Cell) (w : Cell → ℕ) (a b : ℝ≥0) (n m J : ℕ) (f : Fin J → Rect) :
    f ∈ answers P w a b n m J ↔
      f ∈ layouts P n m J ∧ ∀ g : Fin J → Rect, feasible n m P g →
        score P w a b f ≤ score P w a b g := by
  rw [mem_answers]
  constructor
  · rintro ⟨hf, hmin⟩
    refine ⟨hf, fun g hg => ?_⟩
    obtain ⟨g', hg', hle⟩ := shrink n m J P w a b g hg
    exact le_trans (hmin g' hg') hle
  · rintro ⟨hf, hmin⟩
    exact ⟨hf, fun g hg => hmin g (mem_layouts P n m J g hg)⟩

lemma two_tight (n m : ℕ) (P : Finset Cell) (w : Cell → ℕ) (a b : ℝ≥0) (f : Fin 2 → Rect)
    (hf : feasible n m P f) (R1 R2 : Rect) (h1 : R1.inside n m) (h2 : R2.inside n m)
    (h12 : R1.apart R2) (hcov : ∀ p ∈ P, R1.contains p ∨ R2.contains p) (i j : Fin 2)
    (hlow : ∀ p ∈ R1.points P, (f i).contains p) (hhigh : ∀ p ∈ R2.points P, (f j).contains p) :
    feasible n m P ![tight P R1, tight P R2] ∧
      score P w a b ![tight P R1, tight P R2] ≤ score P w a b f := by
  have s1 := tight_spec P R1 h1.1
  have s2 := tight_spec P R2 h2.1
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro k
    fin_cases k
    · have := s1; simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      unfold Rect.inside Rect.proper Rect.subbox at *; omega
    · have := s2; simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      unfold Rect.inside Rect.proper Rect.subbox at *; omega
  · intro k l hkl
    fin_cases k <;> fin_cases l
    · exact absurd rfl hkl
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      exact apart_of_subbox _ _ _ _ s1.2.1 s2.2.1 h12
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      apply apart_of_subbox _ _ _ _ s2.2.1 s1.2.1
      unfold Rect.apart at *; omega
    · exact absurd rfl hkl
  · intro p hp
    rcases hcov p hp with h | h
    · exact ⟨0, by simpa using s1.2.2 p ((mem_points P R1 p).2 ⟨hp, h⟩)⟩
    · exact ⟨1, by simpa using s2.2.2 p ((mem_points P R2 p).2 ⟨hp, h⟩)⟩
  · rw [score_le]
    intro k
    have hfi := (hf.1 i).1
    have hfj := (hf.1 j).1
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      exact le_trans (tight_cost P w a b R1 (f i) h1.1 hfi hlow) (cost_le_score P w a b f i)
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact le_trans (tight_cost P w a b R2 (f j) h2.1 hfj hhigh) (cost_le_score P w a b f j)

def coord (x : Bool) (p : Cell) : ℕ := if x then p.1 else p.2

lemma slab_facts (n m : ℕ) (P : Finset Cell) (hsupp : ∀ p ∈ P, p.1 < n ∧ p.2 < m)
    (x : Bool) (t : ℕ) (hcut : cutAllowed n m x t) (hn : 0 < n) (hm : 0 < m) :
    (slabs n m x t).1.inside n m ∧ (slabs n m x t).2.inside n m ∧
    (slabs n m x t).1.apart (slabs n m x t).2 ∧
    (∀ p ∈ P, (slabs n m x t).1.contains p ∨ (slabs n m x t).2.contains p) ∧
    (∀ p, (slabs n m x t).1.contains p → coord x p < t) ∧
    (∀ p, (slabs n m x t).2.contains p → t ≤ coord x p) := by
  unfold cutAllowed at hcut
  cases x
  · simp only [slabs, coord, Bool.false_eq_true, if_false] at hcut ⊢
    unfold Rect.inside Rect.proper Rect.apart Rect.contains
    refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fun p hp => ?_,
      fun p hp => by dsimp only at hp ⊢; omega, fun p hp => by dsimp only at hp ⊢; omega⟩
    have := hsupp p hp; dsimp only; omega
  · simp only [slabs, coord, if_true] at hcut ⊢
    unfold Rect.inside Rect.proper Rect.apart Rect.contains
    refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fun p hp => ?_,
      fun p hp => by dsimp only at hp ⊢; omega, fun p hp => by dsimp only at hp ⊢; omega⟩
    have := hsupp p hp; dsimp only; omega

lemma claim3 (n m : ℕ) (P : Finset Cell) (w : Cell → ℕ) (a b : ℝ≥0)
    (hsupp : ∀ p ∈ P, p.1 < n ∧ p.2 < m) (f : Fin 2 → Rect) (hf : feasible n m P f) :
    ∃ x t, cutAllowed n m x t ∧
      feasible n m P (sweep P n m x t) ∧ score P w a b (sweep P n m x t) ≤ score P w a b f := by
  have hin0 := hf.1 0
  have hin1 := hf.1 1
  have hap := hf.2.1 0 1 (by decide)
  have hcov := hf.2.2
  have hn : 0 < n := by unfold Rect.inside Rect.proper at hin0; omega
  have hm : 0 < m := by unfold Rect.inside Rect.proper at hin0; omega
  have key : ∀ (x : Bool) (t : ℕ) (i j : Fin 2), cutAllowed n m x t →
      (∀ p, (f j).contains p → t ≤ coord x p) → (∀ p, (f i).contains p → coord x p < t) →
      ∃ x t, cutAllowed n m x t ∧
      feasible n m P (sweep P n m x t) ∧ score P w a b (sweep P n m x t) ≤ score P w a b f := by
    intro x t i j hcut hj hi
    obtain ⟨s1, s2, s12, scov, slo, shi⟩ := slab_facts n m P hsupp x t hcut hn hm
    refine ⟨x, t, hcut, ?_⟩
    have hij : i ≠ j := by
      intro e; subst e
      obtain ⟨r, hr⟩ := (⟨((f i).x₀, (f i).y₀), by
        have := hin0; have := (hf.1 i).1; unfold Rect.contains; unfold Rect.proper at this; omega⟩ :
        ∃ p, (f i).contains p)
      have := hj _ hr; have := hi _ hr; omega
    have hother : ∀ k : Fin 2, k ≠ i → k = j := by
      intro k hk; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
    exact two_tight n m P w a b f hf _ _ s1 s2 s12 scov i j
      (fun p hp => by
        rw [mem_points] at hp
        obtain ⟨k, hk⟩ := hcov p hp.1
        by_cases e : k = i
        · subst e; exact hk
        · have := hother k e; subst this
          have := hj p hk; have := slo p hp.2; omega)
      (fun p hp => by
        rw [mem_points] at hp
        obtain ⟨k, hk⟩ := hcov p hp.1
        by_cases e : k = i
        · subst e
          have := hi p hk; have := shi p hp.2; omega
        · rw [hother k e] at hk; exact hk)
  unfold Rect.apart at hap
  unfold Rect.inside Rect.proper at hin0 hin1
  rcases hap with h | h | h | h
  · exact key true (f 1).x₀ 0 1 (by unfold cutAllowed; simp; omega)
      (fun p hp => by unfold Rect.contains at hp; simp [coord]; omega)
      (fun p hp => by unfold Rect.contains at hp; simp [coord]; omega)
  · exact key true (f 0).x₀ 1 0 (by unfold cutAllowed; simp; omega)
      (fun p hp => by unfold Rect.contains at hp; simp [coord]; omega)
      (fun p hp => by unfold Rect.contains at hp; simp [coord]; omega)
  · exact key false (f 1).y₀ 0 1 (by unfold cutAllowed; simp; omega)
      (fun p hp => by unfold Rect.contains at hp; simp [coord]; omega)
      (fun p hp => by unfold Rect.contains at hp; simp [coord]; omega)
  · exact key false (f 0).y₀ 1 0 (by unfold cutAllowed; simp; omega)
      (fun p hp => by unfold Rect.contains at hp; simp [coord]; omega)
      (fun p hp => by unfold Rect.contains at hp; simp [coord]; omega)

lemma gap3 (lo hi : Fin 3 → ℕ) (c i j : Fin 3) (hall : ∀ k, k = c ∨ k = i ∨ k = j)
    (hle : ∀ k, lo k ≤ hi k)
    (hi_ : hi i < lo c ∨ hi c < lo i) (hj_ : hi j < lo c ∨ hi c < lo j) : AxisGap lo hi := by
  have hc := hle c
  by_cases hb : hi c < lo i ∧ hi c < lo j
  · refine ⟨hi c + 1, ⟨c, by omega⟩, ⟨i, by omega⟩, fun k => ?_⟩
    rcases hall k with rfl | rfl | rfl <;> omega
  · rcases (show hi i < lo c ∨ hi j < lo c by omega) with h | h
    · refine ⟨lo c, ⟨i, h⟩, ⟨c, le_rfl⟩, fun k => ?_⟩
      rcases hall k with rfl | rfl | rfl <;> omega
    · refine ⟨lo c, ⟨j, h⟩, ⟨c, le_rfl⟩, fun k => ?_⟩
      rcases hall k with rfl | rfl | rfl <;> omega

lemma claim4 (n m : ℕ) (P : Finset Cell) (f : Fin 3 → Rect) (hf : feasible n m P f) :
    AxisGap (fun i => (f i).x₀) (fun i => (f i).x₁) ∨
      AxisGap (fun i => (f i).y₀) (fun i => (f i).y₁) := by
  have hlex : ∀ k, (f k).x₀ ≤ (f k).x₁ := fun k => (hf.1 k).1.1
  have hley : ∀ k, (f k).y₀ ≤ (f k).y₁ := fun k => (hf.1 k).1.2
  have h01 := hf.2.1 0 1 (by decide)
  have h02 := hf.2.1 0 2 (by decide)
  have h12 := hf.2.1 1 2 (by decide)
  unfold Rect.apart at h01 h02 h12
  have e01 : ((f 0).x₁ < (f 1).x₀ ∨ (f 1).x₁ < (f 0).x₀) ∨
      ((f 0).y₁ < (f 1).y₀ ∨ (f 1).y₁ < (f 0).y₀) := by omega
  have e02 : ((f 0).x₁ < (f 2).x₀ ∨ (f 2).x₁ < (f 0).x₀) ∨
      ((f 0).y₁ < (f 2).y₀ ∨ (f 2).y₁ < (f 0).y₀) := by omega
  have e12 : ((f 1).x₁ < (f 2).x₀ ∨ (f 2).x₁ < (f 1).x₀) ∨
      ((f 1).y₁ < (f 2).y₀ ∨ (f 2).y₁ < (f 1).y₀) := by omega
  have a0 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  have a1 : ∀ k : Fin 3, k = 1 ∨ k = 0 ∨ k = 2 := by decide
  have a2 : ∀ k : Fin 3, k = 2 ∨ k = 0 ∨ k = 1 := by decide
  rcases e01 with h01 | h01 <;> rcases e02 with h02 | h02 <;> rcases e12 with h12 | h12
  · exact Or.inl (gap3 _ _ 0 1 2 a0 hlex (by omega) (by omega))
  · exact Or.inl (gap3 _ _ 0 1 2 a0 hlex (by omega) (by omega))
  · exact Or.inl (gap3 _ _ 1 0 2 a1 hlex (by omega) (by omega))
  · exact Or.inr (gap3 _ _ 2 0 1 a2 hley (by omega) (by omega))
  · exact Or.inl (gap3 _ _ 2 0 1 a2 hlex (by omega) (by omega))
  · exact Or.inr (gap3 _ _ 1 0 2 a1 hley (by omega) (by omega))
  · exact Or.inr (gap3 _ _ 0 1 2 a0 hley (by omega) (by omega))
  · exact Or.inr (gap3 _ _ 0 1 2 a0 hley (by omega) (by omega))

lemma bisect_spec (test : ℕ → Bool) : ∀ (k lo hi : ℕ), hi - lo = k → lo < hi → test lo = true →
    test hi = false →
    test (Guillotine.bisect test lo hi) = true ∧ test (Guillotine.bisect test lo hi + 1) = false := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro lo hi hk hlt hlo hhi
    rw [Guillotine.bisect]
    by_cases hstop : hi ≤ lo + 1
    · rw [dif_pos hstop]
      have : hi = lo + 1 := by omega
      subst this; exact ⟨hlo, hhi⟩
    · rw [dif_neg hstop]
      by_cases hm : test ((lo + hi) / 2) = true
      · rw [if_pos hm]
        exact ih (hi - (lo+hi)/2) (by omega) _ _ rfl (by omega) hm hhi
      · rw [if_neg hm]
        exact ih ((lo+hi)/2 - lo) (by omega) _ _ rfl (by omega) hlo (by simpa using hm)

lemma bisect_max (test : ℕ → Bool) (M : ℕ) (hmono : ∀ a b, a ≤ b → test b = true → test a = true)
    (h0 : test 0 = true) (hM : test (M + 1) = false) :
    test (Guillotine.bisect test 0 (M + 1)) = true ∧
      ∀ t, test t = true → t ≤ Guillotine.bisect test 0 (M + 1) := by
  obtain ⟨h1, h2⟩ := bisect_spec test (M + 1 - 0) 0 (M + 1) rfl (by omega) h0 hM
  refine ⟨h1, fun t ht => ?_⟩
  by_contra hlt
  have := hmono (Guillotine.bisect test 0 (M + 1) + 1) t (by omega) ht
  rw [h2] at this; exact absurd this (by simp)

lemma leftCells_zero (S : Finset Cell) (d : Bool) : Guillotine.leftCells S d 0 = ∅ := by
  unfold Guillotine.leftCells
  ext p; simp

lemma leftCells_empty (d : Bool) (t : ℕ) : Guillotine.leftCells (∅ : Finset Cell) d t = ∅ := by
  unfold Guillotine.leftCells; simp

lemma rightCells_empty (d : Bool) (t : ℕ) : Guillotine.rightCells (∅ : Finset Cell) d t = ∅ := by
  unfold Guillotine.rightCells; simp

lemma check_branch (single : Finset Cell → Bool) (M : ℕ) (d : Bool) (L R : Guillotine.Shape)
    (S : Finset Cell) :
    Guillotine.check single M (.branch d L R) S =
      Guillotine.check single M R (Guillotine.rightCells S d
        (Guillotine.bisect (fun t => decide (t ≤ M) &&
          Guillotine.check single M L (Guillotine.leftCells S d t)) 0 (M + 1))) := by
  rfl

lemma check_empty (single : Finset Cell → Bool) (M : ℕ) (hse : single ∅ = true) :
    ∀ sh, Guillotine.check single M sh ∅ = true := by
  intro sh
  induction sh with
  | leaf => exact hse
  | branch d L R ihL ihR =>
    rw [check_branch, rightCells_empty]; exact ihR

lemma check_anti (single : Finset Cell → Bool) (M : ℕ) (hse : single ∅ = true)
    (hs : ∀ S S', S' ⊆ S → single S = true → single S' = true) :
    ∀ sh S S', S' ⊆ S → Guillotine.check single M sh S = true →
      Guillotine.check single M sh S' = true := by
  intro sh
  induction sh with
  | leaf => exact hs
  | branch d L R ihL ihR =>
    intro S S' hsub h
    rw [check_branch] at h ⊢
    have mono : ∀ U : Finset Cell, ∀ a b, a ≤ b →
        (decide (b ≤ M) && Guillotine.check single M L (Guillotine.leftCells U d b)) = true →
        (decide (a ≤ M) && Guillotine.check single M L (Guillotine.leftCells U d a)) = true := by
      intro U a b hab hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
      refine ⟨by omega, ihL _ _ ?_ hb.2⟩
      intro p hp
      unfold Guillotine.leftCells at hp ⊢
      simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, by omega⟩
    have z : ∀ U : Finset Cell,
        (decide (0 ≤ M) && Guillotine.check single M L (Guillotine.leftCells U d 0)) = true := by
      intro U; rw [leftCells_zero]; simp [check_empty single M hse L]
    have top : ∀ U : Finset Cell,
        (decide (M + 1 ≤ M) && Guillotine.check single M L (Guillotine.leftCells U d (M+1))) = false := by
      intro U; simp
    obtain ⟨hS1, -⟩ := bisect_max _ M (mono S) (z S) (top S)
    obtain ⟨-, hS'2⟩ := bisect_max _ M (mono S') (z S') (top S')
    set rS := Guillotine.bisect (fun t => decide (t ≤ M) &&
          Guillotine.check single M L (Guillotine.leftCells S d t)) 0 (M + 1) with hrS
    set rS' := Guillotine.bisect (fun t => decide (t ≤ M) &&
          Guillotine.check single M L (Guillotine.leftCells S' d t)) 0 (M + 1) with hrS'
    have hle : rS ≤ rS' := by
      apply hS'2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hS1 ⊢
      refine ⟨hS1.1, ihL _ _ ?_ hS1.2⟩
      intro p hp
      unfold Guillotine.leftCells at hp ⊢
      simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hsub hp.1, hp.2⟩
    apply ihR _ _ _ h
    intro p hp
    unfold Guillotine.rightCells at hp ⊢
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hsub hp.1, by omega⟩

lemma check_iff (single : Finset Cell → Bool) (ok : Finset Cell → Prop) (M : ℕ)
    (hse : single ∅ = true)
    (hs : ∀ S S', S' ⊆ S → single S = true → single S' = true)
    (hiff : ∀ S, single S = true ↔ ok S) :
    ∀ sh S, Guillotine.check single M sh S = true ↔ Guillotine.Fits ok M sh S := by
  intro sh
  induction sh with
  | leaf => exact hiff
  | branch d L R ihL ihR =>
    intro S
    rw [check_branch]
    simp only [Guillotine.Fits]
    have mono : ∀ a b, a ≤ b →
        (decide (b ≤ M) && Guillotine.check single M L (Guillotine.leftCells S d b)) = true →
        (decide (a ≤ M) && Guillotine.check single M L (Guillotine.leftCells S d a)) = true := by
      intro a b hab hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
      refine ⟨by omega, check_anti single M hse hs L _ _ ?_ hb.2⟩
      intro p hp
      unfold Guillotine.leftCells at hp ⊢
      simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, by omega⟩
    have z : (decide (0 ≤ M) && Guillotine.check single M L (Guillotine.leftCells S d 0)) = true := by
      rw [leftCells_zero]; simp [check_empty single M hse L]
    have top : (decide (M + 1 ≤ M) &&
        Guillotine.check single M L (Guillotine.leftCells S d (M+1))) = false := by simp
    obtain ⟨h1, h2⟩ := bisect_max _ M mono z top
    set r := Guillotine.bisect (fun t => decide (t ≤ M) &&
          Guillotine.check single M L (Guillotine.leftCells S d t)) 0 (M + 1) with hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    constructor
    · intro h
      exact ⟨r, h1.1, (ihL _).1 h1.2, (ihR _).1 h⟩
    · rintro ⟨t, ht, hL, hR⟩
      have htr : t ≤ r := h2 t (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨ht, (ihL _).2 hL⟩)
      apply check_anti single M hse hs R _ _ ?_ ((ihR _).2 hR)
      intro p hp
      unfold Guillotine.rightCells at hp ⊢
      simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, by omega⟩

lemma single_empty (P : Finset Cell) (w : Cell → ℕ) (a b T : ℝ≥0) :
    Guillotine.singleCheck P w a b T ∅ = true := by
  unfold Guillotine.singleCheck; simp

lemma single_anti (P : Finset Cell) (w : Cell → ℕ) (a b T : ℝ≥0) :
    ∀ S S' : Finset Cell, S' ⊆ S → Guillotine.singleCheck P w a b T S = true →
      Guillotine.singleCheck P w a b T S' = true := by
  intro S S' hsub h
  unfold Guillotine.singleCheck at h ⊢
  by_cases h' : S'.Nonempty
  · have hS : S.Nonempty := h'.mono hsub
    rw [dif_pos hS] at h
    rw [dif_pos h']
    simp only [decide_eq_true_eq] at h ⊢
    refine le_trans (cost_mono P w a b _ _ (hull_proper _ h') (hull_subbox _ h' _ ?_)) h
    intro p hp; exact hull_contains S hS p (hsub hp)
  · rw [dif_neg h']

lemma single_iff (P : Finset Cell) (w : Cell → ℕ) (a b T : ℝ≥0) (S : Finset Cell) :
    Guillotine.singleCheck P w a b T S = true ↔ Guillotine.One P w a b T S := by
  unfold Guillotine.singleCheck Guillotine.One
  by_cases h : S.Nonempty
  · rw [dif_pos h]
    simp only [decide_eq_true_eq]
    constructor
    · intro hc
      exact Or.inr ⟨_, hull_proper S h, hull_contains S h, hc⟩
    · rintro (he | ⟨r, hr, hcon, hc⟩)
      · subst he; exact absurd h (by simp)
      · exact le_trans (cost_mono P w a b _ _ (hull_proper S h) (hull_subbox S h r hcon)) hc
  · rw [dif_neg h]
    simp only [true_iff]
    exact Or.inl (Finset.not_nonempty_iff_eq_empty.1 h)

lemma claim5 (P : Finset Cell) (w : Cell → ℕ) (a b T : ℝ≥0) (M : ℕ) (sh : Guillotine.Shape) :
    Guillotine.check (Guillotine.singleCheck P w a b T) M sh P = true ↔
      Guillotine.Fits (Guillotine.One P w a b T) M sh P :=
  check_iff _ _ M (single_empty P w a b T) (single_anti P w a b T) (single_iff P w a b T) sh P

def Attained (S : Finset Cell) (r : Rect) : Prop :=
  (∃ p ∈ S, r.x₀ = p.1) ∧ (∃ p ∈ S, r.x₁ = p.1) ∧ (∃ p ∈ S, r.y₀ = p.2) ∧ (∃ p ∈ S, r.y₁ = p.2)

lemma check_cover (P : Finset Cell) (w : Cell → ℕ) (a b T : ℝ≥0) (M : ℕ) :
    ∀ (sh : Guillotine.Shape) (S : Finset Cell),
      Guillotine.check (Guillotine.singleCheck P w a b T) M sh S = true →
      ∃ rs : List Rect, rs.length ≤ sh.leaves ∧ rs.Pairwise Rect.apart ∧
        (∀ r ∈ rs, r.proper ∧ r.cost P w a b ≤ T ∧ Attained S r) ∧
        ∀ p ∈ S, ∃ r ∈ rs, r.contains p := by
  intro sh
  induction sh with
  | leaf =>
    intro S h
    by_cases hS : S.Nonempty
    · refine ⟨[Guillotine.hullBox S hS], by simp [Guillotine.Shape.leaves], by simp, ?_, ?_⟩
      · intro r hr
        simp only [List.mem_singleton] at hr
        subst hr
        have h' := h
        change Guillotine.singleCheck P w a b T S = true at h'
        unfold Guillotine.singleCheck at h'
        rw [dif_pos hS] at h'
        simp only [decide_eq_true_eq] at h'
        exact ⟨hull_proper S hS, h', hull_attained S hS⟩
      · intro p hp
        exact ⟨_, List.mem_singleton_self _, hull_contains S hS p hp⟩
    · refine ⟨[], by simp, by simp, by simp, ?_⟩
      intro p hp; exact absurd ⟨p, hp⟩ hS
  | branch d L R ihL ihR =>
    intro S h
    rw [check_branch] at h
    have mono : ∀ a' b', a' ≤ b' →
        (decide (b' ≤ M) && Guillotine.check (Guillotine.singleCheck P w a b T) M L
          (Guillotine.leftCells S d b')) = true →
        (decide (a' ≤ M) && Guillotine.check (Guillotine.singleCheck P w a b T) M L
          (Guillotine.leftCells S d a')) = true := by
      intro a' b' hab hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
      refine ⟨by omega, check_anti _ M (single_empty P w a b T) (single_anti P w a b T) L _ _ ?_ hb.2⟩
      intro p hp
      unfold Guillotine.leftCells at hp ⊢
      simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, by omega⟩
    have z : (decide (0 ≤ M) && Guillotine.check (Guillotine.singleCheck P w a b T) M L
        (Guillotine.leftCells S d 0)) = true := by
      rw [leftCells_zero]; simp [check_empty _ M (single_empty P w a b T) L]
    have top : (decide (M + 1 ≤ M) && Guillotine.check (Guillotine.singleCheck P w a b T) M L
        (Guillotine.leftCells S d (M+1))) = false := by simp
    obtain ⟨h1, -⟩ := bisect_max _ M mono z top
    set r := Guillotine.bisect (fun t => decide (t ≤ M) &&
          Guillotine.check (Guillotine.singleCheck P w a b T) M L (Guillotine.leftCells S d t)) 0 (M + 1)
      with hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨rsL, lenL, pairL, invL, covL⟩ := ihL _ h1.2
    obtain ⟨rsR, lenR, pairR, invR, covR⟩ := ihR _ h
    have memL : ∀ p ∈ Guillotine.leftCells S d r, p ∈ S ∧ coord d p < r := by
      intro p hp
      unfold Guillotine.leftCells at hp
      simp only [Finset.mem_filter] at hp
      exact ⟨hp.1, by unfold coord; exact hp.2⟩
    have memR : ∀ p ∈ Guillotine.rightCells S d r, p ∈ S ∧ r ≤ coord d p := by
      intro p hp
      unfold Guillotine.rightCells at hp
      simp only [Finset.mem_filter] at hp
      exact ⟨hp.1, by unfold coord; exact hp.2⟩
    refine ⟨rsL ++ rsR, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, Guillotine.Shape.leaves]; omega
    · rw [List.pairwise_append]
      refine ⟨pairL, pairR, fun A hA B hB => ?_⟩
      obtain ⟨-, -, ⟨-, ⟨p1, hp1, e1⟩, -, ⟨p3, hp3, e3⟩⟩⟩ := invL A hA
      obtain ⟨-, -, ⟨⟨q0, hq0, f0⟩, -, ⟨q2, hq2, f2⟩, -⟩⟩ := invR B hB
      have a1 := (memL p1 hp1).2
      have a3 := (memL p3 hp3).2
      have b0 := (memR q0 hq0).2
      have b2 := (memR q2 hq2).2
      unfold Rect.apart
      cases d
      · simp only [coord, Bool.false_eq_true, if_false] at a1 a3 b0 b2; omega
      · simp only [coord, if_true] at a1 a3 b0 b2; omega
    · intro A hA
      rw [List.mem_append] at hA
      rcases hA with hA | hA
      · obtain ⟨h1, h2, ⟨p0, hp0, e0⟩, ⟨p1, hp1, e1⟩, ⟨p2, hp2, e2⟩, ⟨p3, hp3, e3⟩⟩ := invL A hA
        exact ⟨h1, h2, ⟨p0, (memL p0 hp0).1, e0⟩, ⟨p1, (memL p1 hp1).1, e1⟩,
          ⟨p2, (memL p2 hp2).1, e2⟩, ⟨p3, (memL p3 hp3).1, e3⟩⟩
      · obtain ⟨h1, h2, ⟨p0, hp0, e0⟩, ⟨p1, hp1, e1⟩, ⟨p2, hp2, e2⟩, ⟨p3, hp3, e3⟩⟩ := invR A hA
        exact ⟨h1, h2, ⟨p0, (memR p0 hp0).1, e0⟩, ⟨p1, (memR p1 hp1).1, e1⟩,
          ⟨p2, (memR p2 hp2).1, e2⟩, ⟨p3, (memR p3 hp3).1, e3⟩⟩
    · intro p hp
      by_cases hc : coord d p < r
      · obtain ⟨A, hA, hcA⟩ := covL p (by
          unfold Guillotine.leftCells; simp only [Finset.mem_filter]; exact ⟨hp, hc⟩)
        exact ⟨A, List.mem_append_left _ hA, hcA⟩
      · obtain ⟨A, hA, hcA⟩ := covR p (by
          unfold Guillotine.rightCells; simp only [Finset.mem_filter]
          exact ⟨hp, by unfold coord at hc; omega⟩)
        exact ⟨A, List.mem_append_right _ hA, hcA⟩

lemma claim6 (n m : ℕ) (P : Finset Cell) (w : Cell → ℕ) (a b : ℝ≥0)
    (hsupp : ∀ p ∈ P, p.1 < n ∧ p.2 < m) (T : ℝ≥0) (M : ℕ) (sh : Guillotine.Shape)
    (h : Guillotine.check (Guillotine.singleCheck P w a b T) M sh P = true) :
    ∃ rs : List Rect, rs.length ≤ sh.leaves ∧ rs.Pairwise Rect.apart ∧
        (∀ r ∈ rs, r.inside n m ∧ r.cost P w a b ≤ T) ∧
        ∀ p ∈ P, ∃ r ∈ rs, r.contains p := by
  obtain ⟨rs, h1, h2, h3, h4⟩ := check_cover P w a b T M sh P h
  refine ⟨rs, h1, h2, fun r hr => ?_, h4⟩
  obtain ⟨hp, hc, -, ⟨p1, hp1, e1⟩, -, ⟨p3, hp3, e3⟩⟩ := h3 r hr
  have := hsupp p1 hp1
  have := hsupp p3 hp3
  exact ⟨⟨hp, by omega, by omega⟩, hc⟩

lemma fits_leaf (n m : ℕ) (P : Finset Cell) (w : Cell → ℕ) (a b T : ℝ≥0) (M : ℕ)
    (f : Fin 3 → Rect) (hf : feasible n m P f) (hT : score P w a b f ≤ T)
    (S : Finset Cell) (i : Fin 3) (hS : ∀ p ∈ S, (f i).contains p) :
    Guillotine.Fits (Guillotine.One P w a b T) M .leaf S := by
  show Guillotine.One P w a b T S
  exact Or.inr ⟨f i, (hf.1 i).1, hS, le_trans (cost_le_score P w a b f i) hT⟩

lemma fits_two_aux (n m : ℕ) (P : Finset Cell) (w : Cell → ℕ) (a b T : ℝ≥0) (M : ℕ)
    (f : Fin 3 → Rect) (hf : feasible n m P f) (hT : score P w a b f ≤ T)
    (S : Finset Cell) (d : Bool) (t : ℕ) (ht : t ≤ M) (A B : Fin 3)
    (hA : ∀ p, (f A).contains p → coord d p < t) (hB : ∀ p, (f B).contains p → t ≤ coord d p)
    (hS : ∀ p ∈ S, (f A).contains p ∨ (f B).contains p) :
    Guillotine.Fits (Guillotine.One P w a b T) M (.branch d .leaf .leaf) S := by
  show ∃ t ≤ M, _ ∧ _
  refine ⟨t, ht, fits_leaf n m P w a b T M f hf hT _ A ?_, fits_leaf n m P w a b T M f hf hT _ B ?_⟩
  · intro p hp
    unfold Guillotine.leftCells at hp; simp only [Finset.mem_filter] at hp
    rcases hS p hp.1 with h | h
    · exact h
    · have := hB p h; unfold coord at this; omega
  · intro p hp
    unfold Guillotine.rightCells at hp; simp only [Finset.mem_filter] at hp
    rcases hS p hp.1 with h | h
    · have := hA p h; unfold coord at this; omega
    · exact h

lemma fits_two (n m : ℕ) (P : Finset Cell) (w : Cell → ℕ) (a b T : ℝ≥0) (M : ℕ)
    (hM : n ≤ M ∧ m ≤ M)
    (f : Fin 3 → Rect) (hf : feasible n m P f) (hT : score P w a b f ≤ T)
    (S : Finset Cell) (j k : Fin 3) (hjk : j ≠ k)
    (hS : ∀ p ∈ S, (f j).contains p ∨ (f k).contains p) :
    ∃ d', Guillotine.Fits (Guillotine.One P w a b T) M (.branch d' .leaf .leaf) S := by
  have hap := hf.2.1 j k hjk
  have ij := hf.1 j
  have ik := hf.1 k
  unfold Rect.inside Rect.proper at ij ik
  unfold Rect.apart at hap
  rcases hap with h | h | h | h
  · exact ⟨true, fits_two_aux n m P w a b T M f hf hT S true (f k).x₀ (by omega) j k
      (fun p hp => by unfold Rect.contains at hp; simp only [coord, if_true]; omega)
      (fun p hp => by unfold Rect.contains at hp; simp only [coord, if_true]; omega) hS⟩
  · exact ⟨true, fits_two_aux n m P w a b T M f hf hT S true (f j).x₀ (by omega) k j
      (fun p hp => by unfold Rect.contains at hp; simp only [coord, if_true]; omega)
      (fun p hp => by unfold Rect.contains at hp; simp only [coord, if_true]; omega)
      (fun p hp => (hS p hp).symm)⟩
  · exact ⟨false, fits_two_aux n m P w a b T M f hf hT S false (f k).y₀ (by omega) j k
      (fun p hp => by
        unfold Rect.contains at hp; simp only [coord, Bool.false_eq_true, if_false]; omega)
      (fun p hp => by
        unfold Rect.contains at hp; simp only [coord, Bool.false_eq_true, if_false]; omega) hS⟩
  · exact ⟨false, fits_two_aux n m P w a b T M f hf hT S false (f j).y₀ (by omega) k j
      (fun p hp => by
        unfold Rect.contains at hp; simp only [coord, Bool.false_eq_true, if_false]; omega)
      (fun p hp => by
        unfold Rect.contains at hp; simp only [coord, Bool.false_eq_true, if_false]; omega)
      (fun p hp => (hS p hp).symm)⟩

lemma fits_group (n m : ℕ) (P : Finset Cell) (w : Cell → ℕ) (a b T : ℝ≥0) (M : ℕ)
    (hM : n ≤ M ∧ m ≤ M)
    (f : Fin 3 → Rect) (hf : feasible n m P f) (hT : score P w a b f ≤ T)
    (I : Finset (Fin 3)) (S : Finset Cell) (hS : ∀ p ∈ S, ∃ i ∈ I, (f i).contains p) :
    (I.card = 1 → Guillotine.Fits (Guillotine.One P w a b T) M .leaf S) ∧
    (I.card = 2 → ∃ d', Guillotine.Fits (Guillotine.One P w a b T) M (.branch d' .leaf .leaf) S) := by
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h
    refine fits_leaf n m P w a b T M f hf hT S i (fun p hp => ?_)
    obtain ⟨i', hi', hc⟩ := hS p hp
    rw [Finset.mem_singleton] at hi'
    subst hi'; exact hc
  · intro h
    obtain ⟨j, k, hjk, rfl⟩ := Finset.card_eq_two.1 h
    refine fits_two n m P w a b T M hM f hf hT S j k hjk (fun p hp => ?_)
    obtain ⟨i', hi', hc⟩ := hS p hp
    rw [Finset.mem_insert, Finset.mem_singleton] at hi'
    rcases hi' with rfl | rfl
    · exact Or.inl hc
    · exact Or.inr hc

lemma claim7_core (n m : ℕ) (P : Finset Cell) (w : Cell → ℕ) (a b T : ℝ≥0) (M : ℕ)
    (hM : n ≤ M ∧ m ≤ M)
    (f : Fin 3 → Rect) (hf : feasible n m P f) (hT : score P w a b f ≤ T)
    (d : Bool) (T₀ : ℕ) (hT0 : T₀ ≤ M) (L R : Finset (Fin 3))
    (hcard : (L.card = 1 ∧ R.card = 2) ∨ (L.card = 2 ∧ R.card = 1))
    (hL : ∀ p ∈ Guillotine.leftCells P d T₀, ∃ i ∈ L, (f i).contains p)
    (hR : ∀ p ∈ Guillotine.rightCells P d T₀, ∃ i ∈ R, (f i).contains p) :
    Guillotine.threeSearch (Guillotine.singleCheck P w a b T) M P = true := by
  unfold Guillotine.threeSearch
  rw [List.any_eq_true]
  have gL := fits_group n m P w a b T M hM f hf hT L _ hL
  have gR := fits_group n m P w a b T M hM f hf hT R _ hR
  rcases hcard with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨d', hd'⟩ := gR.2 h2
    refine ⟨.branch d .leaf (.branch d' .leaf .leaf), ?_, ?_⟩
    · cases d <;> cases d' <;> simp [Guillotine.trees]
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨by simp [Guillotine.Shape.leaves], (claim5 P w a b T M _).2 ?_⟩
      exact ⟨T₀, hT0, gL.1 h1, hd'⟩
  · obtain ⟨d', hd'⟩ := gL.2 h1
    refine ⟨.branch d (.branch d' .leaf .leaf) .leaf, ?_, ?_⟩
    · cases d <;> cases d' <;> simp [Guillotine.trees]
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨by simp [Guillotine.Shape.leaves], (claim5 P w a b T M _).2 ?_⟩
      exact ⟨T₀, hT0, hd', gR.1 h2⟩

lemma claim7 (n m : ℕ) (P : Finset Cell) (w : Cell → ℕ) (a b T : ℝ≥0)
    (f : Fin 3 → Rect) (hf : feasible n m P f) (hT : score P w a b f ≤ T) :
    Guillotine.threeSearch (Guillotine.singleCheck P w a b T) (max n m) P = true := by
  classical
  have hM : n ≤ max n m ∧ m ≤ max n m := ⟨le_max_left _ _, le_max_right _ _⟩
  rcases claim4 n m P f hf with ⟨T₀, ⟨i1, h1⟩, ⟨i2, h2⟩, hall⟩ | ⟨T₀, ⟨i1, h1⟩, ⟨i2, h2⟩, hall⟩
  · dsimp only at h1 h2 hall
    have in2 := hf.1 i2
    unfold Rect.inside Rect.proper at in2
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 3))) (fun i => (f i).x₁ < T₀)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    have c1 : 1 ≤ (Finset.univ.filter (fun i => (f i).x₁ < T₀)).card :=
      Finset.card_pos.2 ⟨i1, by simp [h1]⟩
    have c2 : 1 ≤ (Finset.univ.filter (fun i => ¬ (f i).x₁ < T₀)).card :=
      Finset.card_pos.2 ⟨i2, by simp; omega⟩
    refine claim7_core n m P w a b T _ hM f hf hT true T₀ (by omega)
      (Finset.univ.filter (fun i => (f i).x₁ < T₀)) (Finset.univ.filter (fun i => ¬ (f i).x₁ < T₀))
      (by omega) ?_ ?_
    · intro p hp
      unfold Guillotine.leftCells at hp; simp only [Finset.mem_filter, if_true] at hp
      obtain ⟨i, hi⟩ := hf.2.2 p hp.1
      refine ⟨i, ?_, hi⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := hall i
      unfold Rect.contains at hi
      omega
    · intro p hp
      unfold Guillotine.rightCells at hp; simp only [Finset.mem_filter, if_true] at hp
      obtain ⟨i, hi⟩ := hf.2.2 p hp.1
      refine ⟨i, ?_, hi⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold Rect.contains at hi
      omega
  · dsimp only at h1 h2 hall
    have in2 := hf.1 i2
    unfold Rect.inside Rect.proper at in2
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 3))) (fun i => (f i).y₁ < T₀)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    have c1 : 1 ≤ (Finset.univ.filter (fun i => (f i).y₁ < T₀)).card :=
      Finset.card_pos.2 ⟨i1, by simp [h1]⟩
    have c2 : 1 ≤ (Finset.univ.filter (fun i => ¬ (f i).y₁ < T₀)).card :=
      Finset.card_pos.2 ⟨i2, by simp; omega⟩
    refine claim7_core n m P w a b T _ hM f hf hT false T₀ (by omega)
      (Finset.univ.filter (fun i => (f i).y₁ < T₀)) (Finset.univ.filter (fun i => ¬ (f i).y₁ < T₀))
      (by omega) ?_ ?_
    · intro p hp
      unfold Guillotine.leftCells at hp
      simp only [Finset.mem_filter, Bool.false_eq_true, if_false] at hp
      obtain ⟨i, hi⟩ := hf.2.2 p hp.1
      refine ⟨i, ?_, hi⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := hall i
      unfold Rect.contains at hi
      omega
    · intro p hp
      unfold Guillotine.rightCells at hp
      simp only [Finset.mem_filter, Bool.false_eq_true, if_false] at hp
      obtain ⟨i, hi⟩ := hf.2.2 p hp.1
      refine ⟨i, ?_, hi⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold Rect.contains at hi
      omega

end OMA.Aux141797

theorem OMA.solution : type_of% @OMA.S_mo_141797.main := by
  intro n m J P w a b hsupp _hw
  have hs' : ∀ p ∈ P, p.1 < n ∧ p.2 < m := fun p hp => ⟨(hsupp p hp).1, (hsupp p hp).2.1⟩
  exact ⟨OMA.Aux141797.claim1 P w a b n m J,
    fun f => OMA.Aux141797.claim2 P w a b n m J f,
    fun f hf => OMA.Aux141797.claim3 n m P w a b hs' f hf,
    fun f hf => OMA.Aux141797.claim4 n m P f hf,
    fun T M sh => OMA.Aux141797.claim5 P w a b T M sh,
    fun T M sh h => OMA.Aux141797.claim6 n m P w a b hs' T M sh h,
    fun T f hf hT => OMA.Aux141797.claim7 n m P w a b T f hf hT⟩

import OMAStatements.S_mo_456890
import Mathlib

namespace OMA.S_mo_456890

/-- the line a x + b y = c -/
def ln (a b c : ℝ) : Set (ℝ × ℝ) := {p | a * p.1 + b * p.2 = c}

/-- the line through two points -/
def two (x y : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p | (y.2 - x.2) * (p.1 - x.1) = (y.1 - x.1) * (p.2 - x.2)}

lemma isLine_ln (a b c : ℝ) (h : a ≠ 0 ∨ b ≠ 0) : IsLine (ln a b c) := ⟨a, b, c, h, rfl⟩

lemma eq_two {l : Set (ℝ × ℝ)} (hl : IsLine l) {x y : ℝ × ℝ} (hx : x ∈ l) (hy : y ∈ l)
    (hxy : x ≠ y) : l = two x y := by
  obtain ⟨a, b, c, hab, rfl⟩ := hl
  change a * x.1 + b * x.2 = c at hx
  change a * y.1 + b * y.2 = c at hy
  ext p
  show a * p.1 + b * p.2 = c ↔ (y.2 - x.2) * (p.1 - x.1) = (y.1 - x.1) * (p.2 - x.2)
  constructor
  · intro hp
    have h1 : a * ((y.2 - x.2) * (p.1 - x.1) - (y.1 - x.1) * (p.2 - x.2)) = 0 := by
      linear_combination (y.2 - x.2) * (hp - hx) - (p.2 - x.2) * (hy - hx)
    have h2 : b * ((y.2 - x.2) * (p.1 - x.1) - (y.1 - x.1) * (p.2 - x.2)) = 0 := by
      linear_combination (p.1 - x.1) * (hy - hx) - (y.1 - x.1) * (hp - hx)
    rcases hab with ha | hb
    · have := (mul_eq_zero.mp h1).resolve_left ha
      linarith
    · have := (mul_eq_zero.mp h2).resolve_left hb
      linarith
  · intro hp
    have h3 : (y.1 - x.1) * (a * p.1 + b * p.2 - c) = 0 := by
      linear_combination (p.1 - x.1) * (hy - hx) - b * hp + (y.1 - x.1) * hx
    have h4 : (y.2 - x.2) * (a * p.1 + b * p.2 - c) = 0 := by
      linear_combination (p.2 - x.2) * (hy - hx) + a * hp + (y.2 - x.2) * hx
    by_cases hd : y.1 - x.1 = 0
    · have hd2 : y.2 - x.2 ≠ 0 := by
        intro h
        apply hxy
        apply Prod.ext <;> linarith
      have := (mul_eq_zero.mp h4).resolve_left hd2
      linarith
    · have := (mul_eq_zero.mp h3).resolve_left hd
      linarith

lemma finite_lns {E : Set (ℝ × ℝ)} (hE : E.Finite) : (lns E).Finite := by
  apply ((hE.prod hE).image (fun q : (ℝ × ℝ) × (ℝ × ℝ) => two q.1 q.2)).subset
  rintro l ⟨hl, x, hx, y, hy, hxy, hxl, hyl⟩
  exact ⟨(x, y), ⟨hx, hy⟩, (eq_two hl hxl hyl hxy).symm⟩

lemma finite_pts {L : Set (Set (ℝ × ℝ))} (hL : L.Finite) (hl : ∀ l ∈ L, IsLine l) :
    (pts L).Finite := by
  have hfin : (⋃ q ∈ (L ×ˢ L) ∩ {q : Set (ℝ × ℝ) × Set (ℝ × ℝ) | q.1 ≠ q.2},
      (q.1 ∩ q.2 : Set (ℝ × ℝ))).Finite := by
    apply Set.Finite.biUnion ((hL.prod hL).subset Set.inter_subset_left)
    rintro ⟨l₁, l₂⟩ ⟨⟨h1, h2⟩, hne⟩
    apply Set.Subsingleton.finite
    intro p hp q hq
    by_contra hpq
    apply hne
    show l₁ = l₂
    rw [eq_two (hl l₁ h1) hp.1 hq.1 hpq, eq_two (hl l₂ h2) hp.2 hq.2 hpq]
  apply hfin.subset
  rintro p ⟨l₁, h1, l₂, h2, hne, hp1, hp2⟩
  simp only [Set.mem_iUnion]
  exact ⟨(l₁, l₂), ⟨⟨h1, h2⟩, hne⟩, hp1, hp2⟩

lemma finite_iter (L : Set (Set (ℝ × ℝ))) (hL : L.Finite) (hl : ∀ l ∈ L, IsLine l) (k : ℕ) :
    (phi^[k] L).Finite ∧ ∀ l ∈ phi^[k] L, IsLine l := by
  induction k with
  | zero => exact ⟨hL, hl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨finite_lns (finite_pts ih.1 ih.2), fun l h => h.1⟩

lemma ln_ne (u v : ℝ) : ln 0 1 v ≠ ln 1 0 u := by
  intro h
  have h1 : ((u + 1, v) : ℝ × ℝ) ∈ ln 0 1 v := by simp [ln]
  rw [h] at h1
  simp [ln] at h1

/-- a horizontal line through two known points meets a vertical line through two known points -/
lemma cross (E : Set (ℝ × ℝ)) (u v s t : ℝ) (hst : s ≠ t) (h0 : ((0, v) : ℝ × ℝ) ∈ E)
    (h1 : ((1, v) : ℝ × ℝ) ∈ E) (hs : ((u, s) : ℝ × ℝ) ∈ E) (ht : ((u, t) : ℝ × ℝ) ∈ E) :
    ((u, v) : ℝ × ℝ) ∈ pts (lns E) := by
  refine ⟨ln 0 1 v, ⟨isLine_ln _ _ _ (Or.inr one_ne_zero), (0, v), h0, (1, v), h1, ?_, ?_, ?_⟩,
    ln 1 0 u, ⟨isLine_ln _ _ _ (Or.inl one_ne_zero), (u, s), hs, (u, t), ht, ?_, ?_, ?_⟩,
    ln_ne u v, ?_, ?_⟩
  · simp
  · simp [ln]
  · simp [ln]
  · simpa using hst
  · simp [ln]
  · simp [ln]
  · simp [ln]
  · simp [ln]

/-- the grid of points (i, j) with i ≤ k and j ≤ 2 lies in E -/
def G (k : ℕ) (E : Set (ℝ × ℝ)) : Prop :=
  ∀ i j : ℕ, i ≤ k → j ≤ 2 → (((i : ℝ), (j : ℝ)) : ℝ × ℝ) ∈ E

lemma step (k : ℕ) (E : Set (ℝ × ℝ)) (hG : G (k + 1) E) :
    G (k + 2) (pts (lns (pts (lns E)))) := by
  have e00 : (((0 : ℝ), (0 : ℝ)) : ℝ × ℝ) ∈ E := by simpa using hG 0 0 (by omega) (by omega)
  have hrow0 : ∀ j : ℕ, j ≤ 2 → (((0 : ℝ), (j : ℝ)) : ℝ × ℝ) ∈ E := fun j hj => by
    simpa using hG 0 j (by omega) hj
  have hrow1 : ∀ j : ℕ, j ≤ 2 → (((1 : ℝ), (j : ℝ)) : ℝ × ℝ) ∈ E := fun j hj => by
    simpa using hG 1 j (by omega) hj
  have hcol0 : ∀ i : ℕ, i ≤ k + 1 → (((i : ℝ), (0 : ℝ)) : ℝ × ℝ) ∈ E := fun i hi => by
    simpa using hG i 0 hi (by omega)
  have hcol1 : ∀ i : ℕ, i ≤ k + 1 → (((i : ℝ), (1 : ℝ)) : ℝ × ℝ) ∈ E := fun i hi => by
    simpa using hG i 1 hi (by omega)
  have hcol2 : ∀ i : ℕ, i ≤ k + 1 → (((i : ℝ), (2 : ℝ)) : ℝ × ℝ) ∈ E := fun i hi => by
    simpa using hG i 2 hi (by omega)
  -- the grid persists
  have hG1 : G (k + 1) (pts (lns E)) := fun i j hi hj =>
    cross E i j 0 1 zero_ne_one (hrow0 j hj) (hrow1 j hj) (hcol0 i hi) (hcol1 i hi)
  -- the two new corner points
  have c2 : ((((k : ℝ) + 2), (2 : ℝ)) : ℝ × ℝ) ∈ pts (lns E) := by
    refine ⟨ln 0 1 2, ⟨isLine_ln _ _ _ (Or.inr one_ne_zero), (0, 2), by simpa using hrow0 2 le_rfl,
      (1, 2), by simpa using hrow1 2 le_rfl, by simp, by simp [ln], by simp [ln]⟩,
      ln 1 (-1) k, ⟨isLine_ln _ _ _ (Or.inl one_ne_zero), ((k : ℝ), 0), hcol0 k (by omega),
      ((k : ℝ) + 1, 1), by simpa using hcol1 (k + 1) le_rfl, by simp, by simp [ln],
      by simp [ln]⟩, ?_, by simp [ln], by simp [ln]⟩
    intro h
    have h1 : (((0 : ℝ), (2 : ℝ)) : ℝ × ℝ) ∈ ln 0 1 2 := by simp [ln]
    rw [h] at h1
    change (1 : ℝ) * 0 + (-1) * 2 = k at h1
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have c0 : ((((k : ℝ) + 2), (0 : ℝ)) : ℝ × ℝ) ∈ pts (lns E) := by
    refine ⟨ln 0 1 0, ⟨isLine_ln _ _ _ (Or.inr one_ne_zero), (0, 0), e00,
      (1, 0), by simpa using hrow1 0 (by omega), by simp, by simp [ln], by simp [ln]⟩,
      ln 1 1 (k + 2), ⟨isLine_ln _ _ _ (Or.inl one_ne_zero), ((k : ℝ), 2), hcol2 k (by omega),
      ((k : ℝ) + 1, 1), by simpa using hcol1 (k + 1) le_rfl, by simp, by simp [ln],
      by simp [ln]; ring⟩, ?_, by simp [ln], by simp [ln]⟩
    intro h
    have h1 : (((0 : ℝ), (0 : ℝ)) : ℝ × ℝ) ∈ ln 0 1 0 := by simp [ln]
    rw [h] at h1
    change (1 : ℝ) * 0 + 1 * 0 = k + 2 at h1
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  -- second round
  have r0 : ∀ j : ℕ, j ≤ 2 → (((0 : ℝ), (j : ℝ)) : ℝ × ℝ) ∈ pts (lns E) := fun j hj => by
    simpa using hG1 0 j (by omega) hj
  have r1 : ∀ j : ℕ, j ≤ 2 → (((1 : ℝ), (j : ℝ)) : ℝ × ℝ) ∈ pts (lns E) := fun j hj => by
    simpa using hG1 1 j (by omega) hj
  intro i j hi hj
  rcases Nat.lt_or_ge i (k + 2) with hlt | hge
  · exact cross _ i j 0 1 zero_ne_one (r0 j hj) (r1 j hj)
      (by simpa using hG1 i 0 (by omega) (by omega)) (by simpa using hG1 i 1 (by omega) (by omega))
  · have hik : i = k + 2 := le_antisymm hi hge
    subst hik
    have := cross _ ((k : ℝ) + 2) j 0 2 (by norm_num) (r0 j hj) (r1 j hj) c0 c2
    simpa using this

/-- the starting configuration -/
def L0 : Set (Set (ℝ × ℝ)) := {ln 0 1 0, ln 0 1 1, ln 0 1 2, ln 1 0 0, ln 1 0 1}

lemma grid0 : G 1 (pts L0) := by
  intro i j hi hj
  refine ⟨ln 0 1 j, ?_, ln 1 0 i, ?_, ln_ne _ _, by simp [ln], by simp [ln]⟩
  · interval_cases j <;> simp [L0]
  · interval_cases i <;> simp [L0]

lemma grid_iter (j : ℕ) : G (j + 1) ((fun E => pts (lns E))^[2 * j] (pts L0)) := by
  induction j with
  | zero => exact grid0
  | succ j ih =>
    show G (j + 2) ((fun E => pts (lns E))^[2 * j + 1 + 1] (pts L0))
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact step j _ ih

lemma phi_iter (L : Set (Set (ℝ × ℝ))) (k : ℕ) :
    phi^[k + 1] L = lns ((fun E => pts (lns E))^[k] (pts L)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    rfl

end OMA.S_mo_456890

open OMA.S_mo_456890 in
theorem OMA.solution : type_of% @OMA.S_mo_456890.main := by
  refine ⟨L0, by simp [L0], ?_, ?_⟩
  · intro l hl
    simp only [L0, Set.mem_insert_iff, Set.mem_singleton_iff] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl
    · exact isLine_ln _ _ _ (Or.inr one_ne_zero)
    · exact isLine_ln _ _ _ (Or.inr one_ne_zero)
    · exact isLine_ln _ _ _ (Or.inr one_ne_zero)
    · exact isLine_ln _ _ _ (Or.inl one_ne_zero)
    · exact isLine_ln _ _ _ (Or.inl one_ne_zero)
  · rintro ⟨K, hK⟩
    have hfin : (phi^[K] L0).Finite := (finite_iter L0 (by simp [L0]) (by
      intro l hl
      simp only [L0, Set.mem_insert_iff, Set.mem_singleton_iff] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl
      · exact isLine_ln _ _ _ (Or.inr one_ne_zero)
      · exact isLine_ln _ _ _ (Or.inr one_ne_zero)
      · exact isLine_ln _ _ _ (Or.inr one_ne_zero)
      · exact isLine_ln _ _ _ (Or.inl one_ne_zero)
      · exact isLine_ln _ _ _ (Or.inl one_ne_zero)) K).1
    have hinf : (phi^[K] L0).Infinite := by
      apply Set.infinite_of_injective_forall_mem (f := fun i : ℕ => ln 1 0 (i : ℝ))
      · intro a b hab
        have h1 : (((a : ℝ), (0 : ℝ)) : ℝ × ℝ) ∈ ln 1 0 (a : ℝ) := by simp [ln]
        simp only at hab
        rw [hab] at h1
        change (1 : ℝ) * a + 0 * 0 = b at h1
        have : (a : ℝ) = b := by linarith
        exact_mod_cast this
      · intro i
        rw [← hK (2 * (i + K) + 1) (by omega), phi_iter]
        have hg := grid_iter (i + K)
        refine ⟨isLine_ln _ _ _ (Or.inl one_ne_zero), ((i : ℝ), 0), ?_, ((i : ℝ), 1), ?_,
          by simp, by simp [ln], by simp [ln]⟩
        · simpa using hg i 0 (by omega) (by omega)
        · simpa using hg i 1 (by omega) (by omega)
    exact hinf hfin

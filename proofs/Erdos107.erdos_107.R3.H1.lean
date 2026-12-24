import OMAReductions.R_Erdos107_erdos_107_R3

/-!
Proof of the Erdos-Szekeres (1960) lower bound construction for Erdos Problem 107 (hypothesis H1 of
reduction Erdos107.erdos_107.R3): for every n >= 5 there exists a set S of 2^(n-2) points in R^2
in general position such that every n-element subset Y of S contains a point strictly inside the
triangle spanned by three other points of Y.

We recursively construct finite point sets T(a, b) inside [0, 1]^2 of size choose (a + b) a with
distinct x-coordinates, all internal slopes strictly less than 1, no three points collinear, no
(a + 2)-cup, and no (b + 2)-cap, by rescaling and shifting T(a, b + 1) and T(a + 1, b) via
(x, y) |-> (x / 3, y / 24) and (x, y) |-> ((x + 2) / 3, (y + 5) / 24). For m = n - 2 we place
tiny copies of T(i, m - i) around (i, 2 i^2) for i = 0, ..., m, giving 2^m points in general
position. Any n-point subset with no point strictly inside a triangle of three others decomposes
into an upper cap and lower cup sharing the extreme x-points, forcing a contradiction via the
block cup/cap bounds.
-/

open Finset
open scoped BigOperators Classical

namespace Erdos107H1Proof

private def orient (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private def InStrictTri (a b c d : ℝ × ℝ) : Prop :=
  d ≠ a ∧ d ≠ b ∧ d ≠ c ∧
  ∃ w₁ w₂ w₃ : ℝ, 0 < w₁ ∧ 0 < w₂ ∧ 0 < w₃ ∧ w₁ + w₂ + w₃ = 1 ∧
    d.1 = w₁ * a.1 + w₂ * b.1 + w₃ * c.1 ∧
    d.2 = w₁ * a.2 + w₂ * b.2 + w₃ * c.2

private def IsCupSet (U : Finset (ℝ × ℝ)) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a.1 < b.1 → b.1 < c.1 → 0 < orient a b c

private def IsCapSet (U : Finset (ℝ × ℝ)) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a.1 < b.1 → b.1 < c.1 → orient a b c < 0

private lemma orient_step (a b c : ℝ × ℝ) :
    orient a b c = (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) := by
  unfold orient; ring

private lemma orient_swap23 (a b c : ℝ × ℝ) : orient a c b = -orient a b c := by
  unfold orient; ring

private lemma orient_swap12 (a b c : ℝ × ℝ) : orient b a c = -orient a b c := by
  unfold orient; ring

private lemma orient_swap13 (a b c : ℝ × ℝ) : orient c b a = -orient a b c := by
  unfold orient; ring

private lemma orient_self12 (a c : ℝ × ℝ) : orient a a c = 0 := by
  unfold orient; ring

private lemma orient_self23 (a b : ℝ × ℝ) : orient a b b = 0 := by
  unfold orient; ring

private lemma orient_self13 (a b : ℝ × ℝ) : orient a b a = 0 := by
  unfold orient; ring

private lemma inStrictTri_of_orient {a b c d : ℝ × ℝ}
    (h0 : 0 < orient a b c) (h1 : 0 < orient d b c)
    (h2 : 0 < orient a d c) (h3 : 0 < orient a b d) :
    InStrictTri a b c d := by
  refine ⟨?_, ?_, ?_, orient d b c / orient a b c, orient a d c / orient a b c,
    orient a b d / orient a b c, div_pos h1 h0, div_pos h2 h0, div_pos h3 h0, ?_, ?_, ?_⟩
  · intro hda; subst hda; rw [orient_self12] at h2; linarith
  · intro hdb; subst hdb; rw [orient_self23] at h3; linarith
  · intro hdc; subst hdc; rw [orient_self13] at h1; linarith
  · have hne : orient a b c ≠ 0 := h0.ne'
    field_simp [hne]; unfold orient; ring
  · have hne : orient a b c ≠ 0 := h0.ne'
    field_simp [hne]; unfold orient; ring
  · have hne : orient a b c ≠ 0 := h0.ne'
    field_simp [hne]; unfold orient; ring

private lemma inStrictTri_of_above_below_left {p d q r : ℝ × ℝ}
    (hpd : p.1 < d.1) (hdq : d.1 < q.1) (hqr : q.1 < r.1)
    (hprq : 0 < orient p r q) (hprd : 0 < orient p r d) (hpqd : orient p q d < 0) :
    InStrictTri p r q d := by
  have hpdq : 0 < orient p d q := by rw [orient_swap23]; linarith
  have hid : (q.1 - p.1) * orient d r q =
      (q.1 - d.1) * orient p r q + (r.1 - q.1) * orient p d q := by
    unfold orient; ring
  have hdrq : 0 < orient d r q := by nlinarith
  exact inStrictTri_of_orient hprq hdrq hpdq hprd

private lemma inStrictTri_of_above_below_right {p q d r : ℝ × ℝ}
    (hpq : p.1 < q.1) (hqd : q.1 < d.1) (hdr : d.1 < r.1)
    (hprq : 0 < orient p r q) (hprd : 0 < orient p r d) (hqrd : orient q r d < 0) :
    InStrictTri p r q d := by
  have hdrq : 0 < orient d r q := by rw [orient_swap13]; linarith
  have hid : (r.1 - q.1) * orient p d q =
      (d.1 - q.1) * orient p r q + (q.1 - p.1) * orient d r q := by
    unfold orient; ring
  have hpdq : 0 < orient p d q := by nlinarith
  exact inStrictTri_of_orient hprq hdrq hpdq hprd

private def negY (p : ℝ × ℝ) : ℝ × ℝ := (p.1, -p.2)

private lemma negY_invol (p : ℝ × ℝ) : negY (negY p) = p := by
  rcases p with ⟨x, y⟩; simp [negY]

private lemma negY_inj : Function.Injective negY := by
  intro p q h
  have := congrArg negY h
  simpa [negY_invol] using this

private lemma orient_negY (a b c : ℝ × ℝ) :
    orient (negY a) (negY b) (negY c) = -orient a b c := by
  unfold orient negY; ring

private lemma inStrictTri_of_negY {a b c d : ℝ × ℝ}
    (h : InStrictTri (negY a) (negY b) (negY c) (negY d)) :
    InStrictTri a b c d := by
  rcases h with ⟨h1, h2, h3, w1, w2, w3, hw1, hw2, hw3, hsum, hx, hy⟩
  refine ⟨fun heq => h1 (congrArg negY heq), fun heq => h2 (congrArg negY heq),
    fun heq => h3 (congrArg negY heq), w1, w2, w3, hw1, hw2, hw3, hsum, hx, ?_⟩
  simp only [negY] at hy
  linarith

private lemma isCapSet_upper {Y : Finset (ℝ × ℝ)} {pmin pmax : ℝ × ℝ}
    (hpmin : pmin ∈ Y) (hpmax : pmax ∈ Y)
    (hmin : ∀ q ∈ Y, pmin.1 ≤ q.1) (hmax : ∀ q ∈ Y, q.1 ≤ pmax.1)
    (hxinj : ∀ a ∈ Y, ∀ b ∈ Y, a.1 = b.1 → a = b)
    (hnocol : ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, a ≠ b → b ≠ c → a ≠ c → orient a b c ≠ 0)
    (hnotri : ¬ ∃ a ∈ Y, ∃ b ∈ Y, ∃ c ∈ Y, ∃ d ∈ Y, InStrictTri a b c d) :
    IsCapSet (Y.filter (fun q => q = pmin ∨ q = pmax ∨ 0 < orient pmin pmax q)) := by
  intro a ha b hb c hc hab hbc
  rcases Finset.mem_filter.mp ha with ⟨haY, haU⟩
  rcases Finset.mem_filter.mp hb with ⟨hbY, hbU⟩
  rcases Finset.mem_filter.mp hc with ⟨hcY, hcU⟩
  have hne_ab : a ≠ b := fun h => by subst h; linarith
  have hne_bc : b ≠ c := fun h => by subst h; linarith
  have hne_ac : a ≠ c := fun h => by subst h; linarith
  have hne0 : orient a b c ≠ 0 := hnocol a haY b hbY c hcY hne_ab hne_bc hne_ac
  by_contra hnotlt
  push Not at hnotlt
  have habc_pos : 0 < orient a b c := lt_of_le_of_ne hnotlt (Ne.symm hne0)
  have hacb_neg : orient a c b < 0 := by rw [orient_swap23]; linarith
  have hpmin_a : pmin.1 ≤ a.1 := hmin a haY
  have hc_pmax : c.1 ≤ pmax.1 := hmax c hcY
  have hb_ne_min : b ≠ pmin := fun h => by subst h; linarith
  have hb_ne_max : b ≠ pmax := fun h => by subst h; linarith
  have hb_above : 0 < orient pmin pmax b := by
    rcases hbU with rfl | rfl | h
    · exact False.elim (hb_ne_min rfl)
    · exact False.elim (hb_ne_max rfl)
    · exact h
  by_cases hc_eq : c = pmax
  · rw [hc_eq] at hbc hacb_neg
    have ha_ne_min : a ≠ pmin := by
      intro h; rw [h] at hacb_neg; linarith
    have ha_ne_max : a ≠ pmax := by
      intro h; rw [h] at hab; linarith
    have ha_above : 0 < orient pmin pmax a := by
      rcases haU with rfl | rfl | h
      · exact False.elim (ha_ne_min rfl)
      · exact False.elim (ha_ne_max rfl)
      · exact h
    have hpmin_lt_a : pmin.1 < a.1 :=
      lt_of_le_of_ne hpmin_a (fun h => ha_ne_min (hxinj a haY pmin hpmin h.symm))
    exact hnotri ⟨pmin, hpmin, pmax, hpmax, a, haY, b, hbY,
      inStrictTri_of_above_below_right hpmin_lt_a hab hbc ha_above hb_above hacb_neg⟩
  · have hc_ne_min : c ≠ pmin := fun h => by subst h; linarith
    have hc_above : 0 < orient pmin pmax c := by
      rcases hcU with rfl | rfl | h
      · exact False.elim (hc_ne_min rfl)
      · exact False.elim (hc_eq rfl)
      · exact h
    have hc_lt_pmax : c.1 < pmax.1 :=
      lt_of_le_of_ne hc_pmax (fun h => hc_eq (hxinj c hcY pmax hpmax h))
    have hne_mcb : orient pmin c b ≠ 0 :=
      hnocol pmin hpmin c hcY b hbY hc_ne_min.symm hne_bc.symm hb_ne_min.symm
    rcases lt_or_gt_of_ne hne_mcb with hmcb_neg | hmcb_pos
    · exact hnotri ⟨pmin, hpmin, pmax, hpmax, c, hcY, b, hbY,
        inStrictTri_of_above_below_left (by linarith) hbc hc_lt_pmax hc_above hb_above hmcb_neg⟩
    · have ha_ne_min : a ≠ pmin := by
        intro h; subst h; linarith
      have ha_ne_max : a ≠ pmax := fun h => by subst h; linarith
      have ha_above : 0 < orient pmin pmax a := by
        rcases haU with rfl | rfl | h
        · exact False.elim (ha_ne_min rfl)
        · exact False.elim (ha_ne_max rfl)
        · exact h
      have hpmin_lt_a : pmin.1 < a.1 :=
        lt_of_le_of_ne hpmin_a (fun h => ha_ne_min (hxinj a haY pmin hpmin h.symm))
      have hne_mca : orient pmin c a ≠ 0 :=
        hnocol pmin hpmin c hcY a haY hc_ne_min.symm hne_ac.symm ha_ne_min.symm
      rcases lt_or_gt_of_ne hne_mca with hmca_neg | hmca_pos
      · exact hnotri ⟨pmin, hpmin, pmax, hpmax, c, hcY, a, haY,
          inStrictTri_of_above_below_left hpmin_lt_a (by linarith) hc_lt_pmax hc_above ha_above hmca_neg⟩
      · exact hnotri ⟨pmin, hpmin, c, hcY, a, haY, b, hbY,
          inStrictTri_of_above_below_right hpmin_lt_a hab hbc hmca_pos hmcb_pos hacb_neg⟩

private lemma exists_cup_cap_of_no_tri {Y : Finset (ℝ × ℝ)}
    (hcard : 2 ≤ Y.card)
    (hxinj : ∀ a ∈ Y, ∀ b ∈ Y, a.1 = b.1 → a = b)
    (hnocol : ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, a ≠ b → b ≠ c → a ≠ c → orient a b c ≠ 0)
    (hnotri : ¬ ∃ a ∈ Y, ∃ b ∈ Y, ∃ c ∈ Y, ∃ d ∈ Y, InStrictTri a b c d) :
    ∃ pmin ∈ Y, ∃ pmax ∈ Y, ∃ U ⊆ Y, ∃ L ⊆ Y,
      pmin ∈ U ∧ pmax ∈ U ∧ pmin ∈ L ∧ pmax ∈ L ∧
      (∀ q ∈ Y, pmin.1 ≤ q.1 ∧ q.1 ≤ pmax.1) ∧
      (∀ q ∈ U, q = pmin ∨ q = pmax ∨ 0 < orient pmin pmax q) ∧
      IsCapSet U ∧ IsCupSet L ∧ U.card + L.card = Y.card + 2 := by
  have hne : Y.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨pmin, hpmin, hmin⟩ := Finset.exists_min_image Y Prod.fst hne
  obtain ⟨pmax, hpmax, hmax⟩ := Finset.exists_max_image Y Prod.fst hne
  have hne_mm : pmin ≠ pmax := by
    intro heq
    have hsub : Y ⊆ {pmin} := by
      intro q hq
      rw [Finset.mem_singleton]
      have h1 : pmin.1 ≤ q.1 := hmin q hq
      have h2 : q.1 ≤ pmin.1 := by simpa [heq] using hmax q hq
      exact hxinj q hq pmin hpmin (le_antisymm h2 h1)
    have hle : Y.card ≤ 1 := by simpa using Finset.card_le_card hsub
    omega
  let U : Finset (ℝ × ℝ) := Y.filter (fun q => q = pmin ∨ q = pmax ∨ 0 < orient pmin pmax q)
  let L : Finset (ℝ × ℝ) := Y.filter (fun q => q = pmin ∨ q = pmax ∨ orient pmin pmax q < 0)
  have hUsub : U ⊆ Y := Finset.filter_subset _ _
  have hLsub : L ⊆ Y := Finset.filter_subset _ _
  have hpminU : pmin ∈ U := Finset.mem_filter.mpr ⟨hpmin, Or.inl rfl⟩
  have hpmaxU : pmax ∈ U := Finset.mem_filter.mpr ⟨hpmax, Or.inr (Or.inl rfl)⟩
  have hpminL : pmin ∈ L := Finset.mem_filter.mpr ⟨hpmin, Or.inl rfl⟩
  have hpmaxL : pmax ∈ L := Finset.mem_filter.mpr ⟨hpmax, Or.inr (Or.inl rfl)⟩
  have hcap : IsCapSet U := isCapSet_upper hpmin hpmax hmin hmax hxinj hnocol hnotri
  have hcup : IsCupSet L := by
    let Y' : Finset (ℝ × ℝ) := Y.image negY
    have hpmin' : negY pmin ∈ Y' := Finset.mem_image_of_mem negY hpmin
    have hpmax' : negY pmax ∈ Y' := Finset.mem_image_of_mem negY hpmax
    have hmin' : ∀ q ∈ Y', (negY pmin).1 ≤ q.1 := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨q₀, hq₀, rfl⟩
      exact hmin q₀ hq₀
    have hmax' : ∀ q ∈ Y', q.1 ≤ (negY pmax).1 := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨q₀, hq₀, rfl⟩
      exact hmax q₀ hq₀
    have hxinj' : ∀ a ∈ Y', ∀ b ∈ Y', a.1 = b.1 → a = b := by
      intro a ha b hb hab
      rcases Finset.mem_image.mp ha with ⟨a₀, ha₀, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨b₀, hb₀, rfl⟩
      exact congrArg negY (hxinj a₀ ha₀ b₀ hb₀ hab)
    have hnocol' : ∀ a ∈ Y', ∀ b ∈ Y', ∀ c ∈ Y',
        a ≠ b → b ≠ c → a ≠ c → orient a b c ≠ 0 := by
      intro a ha b hb c hc hab hbc hac
      rcases Finset.mem_image.mp ha with ⟨a₀, ha₀, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨b₀, hb₀, rfl⟩
      rcases Finset.mem_image.mp hc with ⟨c₀, hc₀, rfl⟩
      rw [orient_negY]
      exact neg_ne_zero.mpr (hnocol a₀ ha₀ b₀ hb₀ c₀ hc₀
        (fun h => hab (congrArg negY h)) (fun h => hbc (congrArg negY h))
        (fun h => hac (congrArg negY h)))
    have hnotri' : ¬ ∃ a ∈ Y', ∃ b ∈ Y', ∃ c ∈ Y', ∃ d ∈ Y', InStrictTri a b c d := by
      rintro ⟨a, ha, b, hb, c, hc, d, hd, htri⟩
      rcases Finset.mem_image.mp ha with ⟨a₀, ha₀, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨b₀, hb₀, rfl⟩
      rcases Finset.mem_image.mp hc with ⟨c₀, hc₀, rfl⟩
      rcases Finset.mem_image.mp hd with ⟨d₀, hd₀, rfl⟩
      exact hnotri ⟨a₀, ha₀, b₀, hb₀, c₀, hc₀, d₀, hd₀, inStrictTri_of_negY htri⟩
    have hcap' := isCapSet_upper hpmin' hpmax' hmin' hmax' hxinj' hnocol' hnotri'
    intro a ha b hb c hc hab hbc
    have mem' : ∀ q ∈ L, negY q ∈ Y'.filter
        (fun r => r = negY pmin ∨ r = negY pmax ∨ 0 < orient (negY pmin) (negY pmax) r) := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqY, hqL⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem negY hqY, ?_⟩
      rcases hqL with rfl | rfl | hneg
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · refine Or.inr (Or.inr ?_)
        rw [orient_negY]
        linarith
    have hneg := hcap' (negY a) (mem' a ha) (negY b) (mem' b hb) (negY c) (mem' c hc) hab hbc
    rw [orient_negY] at hneg
    linarith
  have hUnion : U ∪ L = Y := by
    ext q
    simp only [Finset.mem_union, Finset.mem_filter, U, L]
    constructor
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
    · intro hq
      by_cases h1 : q = pmin
      · exact Or.inl ⟨hq, Or.inl h1⟩
      by_cases h2 : q = pmax
      · exact Or.inl ⟨hq, Or.inr (Or.inl h2)⟩
      have hne0 := hnocol pmin hpmin pmax hpmax q hq hne_mm (Ne.symm h2) (Ne.symm h1)
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · exact Or.inr ⟨hq, Or.inr (Or.inr hlt)⟩
      · exact Or.inl ⟨hq, Or.inr (Or.inr hgt)⟩
  have hInter : U ∩ L = {pmin, pmax} := by
    ext q
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, U, L]
    constructor
    · rintro ⟨⟨_, hU⟩, ⟨_, hL⟩⟩
      rcases hU with rfl | rfl | hpos
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rcases hL with rfl | rfl | hneg
        · exact Or.inl rfl
        · exact Or.inr rfl
        · linarith
    · rintro (rfl | rfl)
      · exact ⟨⟨hpmin, Or.inl rfl⟩, ⟨hpmin, Or.inl rfl⟩⟩
      · exact ⟨⟨hpmax, Or.inr (Or.inl rfl)⟩, ⟨hpmax, Or.inr (Or.inl rfl)⟩⟩
  have hcards : U.card + L.card = Y.card + 2 := by
    have h := Finset.card_union_add_card_inter U L
    rw [hUnion, hInter, Finset.card_pair hne_mm] at h
    omega
  exact ⟨pmin, hpmin, pmax, hpmax, U, hUsub, L, hLsub, hpminU, hpmaxU, hpminL, hpmaxL,
    fun q hq => ⟨hmin q hq, hmax q hq⟩, fun q hq => (Finset.mem_filter.mp hq).2,
    hcap, hcup, hcards⟩

/- Recursive Erdos-Szekeres cup-cap blocks T(a, b) -/

private noncomputable def mapL (p : ℝ × ℝ) : ℝ × ℝ := (p.1 / 3, p.2 / 24)
private noncomputable def mapR (p : ℝ × ℝ) : ℝ × ℝ := ((p.1 + 2) / 3, (p.2 + 5) / 24)

private lemma mapL_inj : Function.Injective mapL := by
  intro p q h
  simp only [mapL, Prod.mk.injEq] at h
  ext <;> linarith

private lemma mapR_inj : Function.Injective mapR := by
  intro p q h
  simp only [mapR, Prod.mk.injEq] at h
  ext <;> linarith

private lemma orient_mapL (a b c : ℝ × ℝ) :
    orient (mapL a) (mapL b) (mapL c) = orient a b c / 72 := by
  unfold orient mapL; ring

private lemma orient_mapR (a b c : ℝ × ℝ) :
    orient (mapR a) (mapR b) (mapR c) = orient a b c / 72 := by
  unfold orient mapR; ring

private noncomputable def T : ℕ → ℕ → Finset (ℝ × ℝ)
  | 0, _ => {(0, 0)}
  | _ + 1, 0 => {(0, 0)}
  | a + 1, b + 1 => (T a (b + 1)).image mapL ∪ (T (a + 1) b).image mapR

private lemma T_box (a b : ℕ) :
    ∀ p ∈ T a b, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  induction a generalizing b with
  | zero =>
    intro p hp
    simp only [T, Finset.mem_singleton] at hp
    subst hp; norm_num
  | succ a iha =>
    induction b with
    | zero =>
      intro p hp
      simp only [T, Finset.mem_singleton] at hp
      subst hp; norm_num
    | succ b ihb =>
      intro p hp
      simp only [T, Finset.mem_union, Finset.mem_image] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · have h := iha (b + 1) q hq
        simp only [mapL]; constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]]
      · have h := ihb q hq
        simp only [mapR]; constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]]

private lemma mapL_lt_mapR {a b : ℕ} {p q : ℝ × ℝ}
    (hp : p ∈ (T a (b + 1)).image mapL) (hq : q ∈ (T (a + 1) b).image mapR) :
    p.1 < q.1 := by
  rcases Finset.mem_image.mp hp with ⟨p₀, hp₀, rfl⟩
  rcases Finset.mem_image.mp hq with ⟨q₀, hq₀, rfl⟩
  have h1 := T_box a (b + 1) p₀ hp₀
  have h2 := T_box (a + 1) b q₀ hq₀
  simp only [mapL, mapR]; linarith

private lemma disjoint_LR (a b : ℕ) :
    Disjoint ((T a (b + 1)).image mapL) ((T (a + 1) b).image mapR) := by
  rw [Finset.disjoint_left]
  intro p hpL hpR
  have h := mapL_lt_mapR hpL hpR
  linarith

private lemma T_card (a b : ℕ) : (T a b).card = Nat.choose (a + b) a := by
  induction a generalizing b with
  | zero => simp [T]
  | succ a iha =>
    induction b with
    | zero => simp [T]
    | succ b ihb =>
      simp only [T]
      rw [Finset.card_union_of_disjoint (disjoint_LR a b),
        Finset.card_image_of_injective _ mapL_inj,
        Finset.card_image_of_injective _ mapR_inj,
        iha (b + 1), ihb]
      have h1 : a + (b + 1) = a + b + 1 := by omega
      have h2 : a + 1 + b = a + b + 1 := by omega
      have h3 : a + 1 + (b + 1) = (a + b + 1) + 1 := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ (a + b + 1) a]

private lemma T_x_inj (a b : ℕ) :
    ∀ p ∈ T a b, ∀ q ∈ T a b, p.1 = q.1 → p = q := by
  induction a generalizing b with
  | zero =>
    intro p hp q hq _
    simp only [T, Finset.mem_singleton] at hp hq
    rw [hp, hq]
  | succ a iha =>
    induction b with
    | zero =>
      intro p hp q hq _
      simp only [T, Finset.mem_singleton] at hp hq
      rw [hp, hq]
    | succ b ihb =>
      intro p hp q hq hpq
      simp only [T, Finset.mem_union] at hp hq
      rcases hp with hpL | hpR <;> rcases hq with hqL | hqR
      · rcases Finset.mem_image.mp hpL with ⟨p₀, hp₀, rfl⟩
        rcases Finset.mem_image.mp hqL with ⟨q₀, hq₀, rfl⟩
        simp only [mapL] at hpq
        exact congrArg mapL (iha (b + 1) p₀ hp₀ q₀ hq₀ (by linarith))
      · have := mapL_lt_mapR hpL hqR; linarith
      · have := mapL_lt_mapR hqL hpR; linarith
      · rcases Finset.mem_image.mp hpR with ⟨p₀, hp₀, rfl⟩
        rcases Finset.mem_image.mp hqR with ⟨q₀, hq₀, rfl⟩
        simp only [mapR] at hpq
        exact congrArg mapR (ihb p₀ hp₀ q₀ hq₀ (by linarith))

private lemma T_slope_lt_one (a b : ℕ) :
    ∀ p ∈ T a b, ∀ q ∈ T a b, p.1 < q.1 → q.2 - p.2 < q.1 - p.1 := by
  induction a generalizing b with
  | zero =>
    intro p hp q hq hlt
    simp only [T, Finset.mem_singleton] at hp hq
    rw [hp, hq] at hlt; linarith
  | succ a iha =>
    induction b with
    | zero =>
      intro p hp q hq hlt
      simp only [T, Finset.mem_singleton] at hp hq
      rw [hp, hq] at hlt; linarith
    | succ b ihb =>
      intro p hp q hq hlt
      simp only [T, Finset.mem_union] at hp hq
      rcases hp with hpL | hpR <;> rcases hq with hqL | hqR
      · rcases Finset.mem_image.mp hpL with ⟨p₀, hp₀, rfl⟩
        rcases Finset.mem_image.mp hqL with ⟨q₀, hq₀, rfl⟩
        simp only [mapL] at hlt ⊢
        have h := iha (b + 1) p₀ hp₀ q₀ hq₀ (by linarith)
        linarith
      · rcases Finset.mem_image.mp hpL with ⟨p₀, hp₀, rfl⟩
        rcases Finset.mem_image.mp hqR with ⟨q₀, hq₀, rfl⟩
        have h1 := T_box a (b + 1) p₀ hp₀
        have h2 := T_box (a + 1) b q₀ hq₀
        simp only [mapL, mapR]; linarith
      · have := mapL_lt_mapR hqL hpR; linarith
      · rcases Finset.mem_image.mp hpR with ⟨p₀, hp₀, rfl⟩
        rcases Finset.mem_image.mp hqR with ⟨q₀, hq₀, rfl⟩
        simp only [mapR] at hlt ⊢
        have h := ihb p₀ hp₀ q₀ hq₀ (by linarith)
        linarith

private lemma orient_LLR {a b : ℕ} {p q r : ℝ × ℝ}
    (hp : p ∈ (T a (b + 1)).image mapL) (hq : q ∈ (T a (b + 1)).image mapL)
    (hr : r ∈ (T (a + 1) b).image mapR) (hpq : p.1 < q.1) :
    0 < orient p q r := by
  rcases Finset.mem_image.mp hp with ⟨p₀, hp₀, rfl⟩
  rcases Finset.mem_image.mp hq with ⟨q₀, hq₀, rfl⟩
  rcases Finset.mem_image.mp hr with ⟨r₀, hr₀, rfl⟩
  have hs := T_slope_lt_one a (b + 1) p₀ hp₀ q₀ hq₀ (by simp only [mapL] at hpq; linarith)
  have hqB := T_box a (b + 1) q₀ hq₀
  have hrB := T_box (a + 1) b r₀ hr₀
  have h1 : 8 * ((mapL q₀).2 - (mapL p₀).2) < (mapL q₀).1 - (mapL p₀).1 := by
    simp only [mapL]; linarith
  have h2 : (mapR r₀).1 - (mapL q₀).1 < 8 * ((mapR r₀).2 - (mapL q₀).2) := by
    simp only [mapL, mapR]; linarith
  have hqr : 0 < (mapR r₀).1 - (mapL q₀).1 := by
    simp only [mapL, mapR]; linarith
  rw [orient_step]
  nlinarith

private lemma orient_LRR {a b : ℕ} {p q r : ℝ × ℝ}
    (hp : p ∈ (T a (b + 1)).image mapL)
    (hq : q ∈ (T (a + 1) b).image mapR) (hr : r ∈ (T (a + 1) b).image mapR)
    (hqr : q.1 < r.1) :
    orient p q r < 0 := by
  rcases Finset.mem_image.mp hp with ⟨p₀, hp₀, rfl⟩
  rcases Finset.mem_image.mp hq with ⟨q₀, hq₀, rfl⟩
  rcases Finset.mem_image.mp hr with ⟨r₀, hr₀, rfl⟩
  have hs := T_slope_lt_one (a + 1) b q₀ hq₀ r₀ hr₀ (by simp only [mapR] at hqr; linarith)
  have hpB := T_box a (b + 1) p₀ hp₀
  have hqB := T_box (a + 1) b q₀ hq₀
  have h1 : (mapR q₀).1 - (mapL p₀).1 < 8 * ((mapR q₀).2 - (mapL p₀).2) := by
    simp only [mapL, mapR]; linarith
  have h2 : 8 * ((mapR r₀).2 - (mapR q₀).2) < (mapR r₀).1 - (mapR q₀).1 := by
    simp only [mapR]; linarith
  have hpq : 0 < (mapR q₀).1 - (mapL p₀).1 := by
    simp only [mapL, mapR]; linarith
  rw [orient_step]
  nlinarith

private lemma T_no_collinear (a b : ℕ) :
    ∀ p ∈ T a b, ∀ q ∈ T a b, ∀ r ∈ T a b, p.1 < q.1 → q.1 < r.1 → orient p q r ≠ 0 := by
  induction a generalizing b with
  | zero =>
    intro p hp q hq _ _ hpq _
    simp only [T, Finset.mem_singleton] at hp hq
    rw [hp, hq] at hpq; linarith
  | succ a iha =>
    induction b with
    | zero =>
      intro p hp q hq _ _ hpq _
      simp only [T, Finset.mem_singleton] at hp hq
      rw [hp, hq] at hpq; linarith
    | succ b ihb =>
      intro p hp q hq r hr hpq hqr
      simp only [T, Finset.mem_union] at hp hq hr
      rcases hp with hpL | hpR
      · rcases hq with hqL | hqR
        · rcases hr with hrL | hrR
          · rcases Finset.mem_image.mp hpL with ⟨p₀, hp₀, rfl⟩
            rcases Finset.mem_image.mp hqL with ⟨q₀, hq₀, rfl⟩
            rcases Finset.mem_image.mp hrL with ⟨r₀, hr₀, rfl⟩
            rw [orient_mapL]
            simp only [mapL] at hpq hqr
            have h0 := iha (b + 1) p₀ hp₀ q₀ hq₀ r₀ hr₀ (by linarith) (by linarith)
            exact div_ne_zero h0 (by norm_num)
          · exact (orient_LLR hpL hqL hrR hpq).ne'
        · rcases hr with hrL | hrR
          · have := mapL_lt_mapR hrL hqR; linarith
          · exact (orient_LRR hpL hqR hrR hqr).ne
      · rcases hq with hqL | hqR
        · have := mapL_lt_mapR hqL hpR; linarith
        · rcases hr with hrL | hrR
          · have := mapL_lt_mapR hrL hqR; linarith
          · rcases Finset.mem_image.mp hpR with ⟨p₀, hp₀, rfl⟩
            rcases Finset.mem_image.mp hqR with ⟨q₀, hq₀, rfl⟩
            rcases Finset.mem_image.mp hrR with ⟨r₀, hr₀, rfl⟩
            rw [orient_mapR]
            simp only [mapR] at hpq hqr
            have h0 := ihb p₀ hp₀ q₀ hq₀ r₀ hr₀ (by linarith) (by linarith)
            exact div_ne_zero h0 (by norm_num)

private lemma T_cup_le (a b : ℕ) :
    ∀ U ⊆ T a b, IsCupSet U → U.card ≤ a + 1 := by
  induction a generalizing b with
  | zero =>
    intro U hU _
    have h := Finset.card_le_card hU
    simp only [T, Finset.card_singleton] at h
    omega
  | succ a iha =>
    induction b with
    | zero =>
      intro U hU _
      have h := Finset.card_le_card hU
      simp only [T, Finset.card_singleton] at h
      omega
    | succ b ihb =>
      intro U hU hcup
      let Lset := (T a (b + 1)).image mapL
      let Rset := (T (a + 1) b).image mapR
      let UL := U ∩ Lset
      let UR := U ∩ Rset
      have hUeq : U = UL ∪ UR := by
        ext p
        simp only [UL, UR, Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hp
          have hmem : p ∈ Lset ∪ Rset := by simpa only [T, Lset, Rset] using hU hp
          rcases Finset.mem_union.mp hmem with h | h
          · exact Or.inl ⟨hp, h⟩
          · exact Or.inr ⟨hp, h⟩
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      have hdisj : Disjoint UL UR :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (disjoint_LR a b)
      have hcardU : U.card = UL.card + UR.card := by
        rw [hUeq, Finset.card_union_of_disjoint hdisj]
      by_cases hUL_empty : UL = ∅
      · have hUsubR : U ⊆ Rset := by
          intro p hp
          have hmem : p ∈ UL ∪ UR := by rw [← hUeq]; exact hp
          rw [hUL_empty, Finset.empty_union] at hmem
          exact (Finset.mem_inter.mp hmem).2
        let U₀ := (T (a + 1) b).filter (fun q => mapR q ∈ U)
        have himg : U₀.image mapR = U := by
          ext p
          simp only [U₀, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨q, ⟨_, hqU⟩, rfl⟩; exact hqU
          · intro hp
            rcases Finset.mem_image.mp (hUsubR hp) with ⟨q, hq, rfl⟩
            exact ⟨q, ⟨hq, hp⟩, rfl⟩
        have hcup0 : IsCupSet U₀ := by
          intro p hp q hq r hr hpq hqr
          have hpU := (Finset.mem_filter.mp hp).2
          have hqU := (Finset.mem_filter.mp hq).2
          have hrU := (Finset.mem_filter.mp hr).2
          have hpos := hcup (mapR p) hpU (mapR q) hqU (mapR r) hrU
            (by simp only [mapR]; linarith) (by simp only [mapR]; linarith)
          rw [orient_mapR] at hpos
          linarith
        have hle := ihb U₀ (Finset.filter_subset _ _) hcup0
        rw [← himg, Finset.card_image_of_injective _ mapR_inj]
        exact hle
      · obtain ⟨p, hpUL⟩ := Finset.nonempty_iff_ne_empty.mpr hUL_empty
        have hpU : p ∈ U := (Finset.mem_inter.mp hpUL).1
        have hpL : p ∈ Lset := (Finset.mem_inter.mp hpUL).2
        have hUR_le : UR.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro q hq r hr
          by_contra hne
          have hqU := (Finset.mem_inter.mp hq).1
          have hqR := (Finset.mem_inter.mp hq).2
          have hrU := (Finset.mem_inter.mp hr).1
          have hrR := (Finset.mem_inter.mp hr).2
          have hqx_ne : q.1 ≠ r.1 := fun heq =>
            hne (T_x_inj (a + 1) (b + 1) q (hU hqU) r (hU hrU) heq)
          rcases lt_or_gt_of_ne hqx_ne with hlt | hgt
          · have hneg := orient_LRR hpL hqR hrR hlt
            have hpos := hcup p hpU q hqU r hrU (mapL_lt_mapR hpL hqR) hlt
            linarith
          · have hneg := orient_LRR hpL hrR hqR hgt
            have hpos := hcup p hpU r hrU q hqU (mapL_lt_mapR hpL hrR) hgt
            linarith
        let U₀ := (T a (b + 1)).filter (fun q => mapL q ∈ UL)
        have himg : U₀.image mapL = UL := by
          ext x
          simp only [U₀, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨q, ⟨_, hq⟩, rfl⟩; exact hq
          · intro hx
            rcases Finset.mem_image.mp (Finset.mem_inter.mp hx).2 with ⟨q, hq, rfl⟩
            exact ⟨q, ⟨hq, hx⟩, rfl⟩
        have hcup0 : IsCupSet U₀ := by
          intro x hx y hy z hz hxy hyz
          have hxU := (Finset.mem_inter.mp (Finset.mem_filter.mp hx).2).1
          have hyU := (Finset.mem_inter.mp (Finset.mem_filter.mp hy).2).1
          have hzU := (Finset.mem_inter.mp (Finset.mem_filter.mp hz).2).1
          have hpos := hcup (mapL x) hxU (mapL y) hyU (mapL z) hzU
            (by simp only [mapL]; linarith) (by simp only [mapL]; linarith)
          rw [orient_mapL] at hpos
          linarith
        have hUL_le : UL.card ≤ a + 1 := by
          rw [← himg, Finset.card_image_of_injective _ mapL_inj]
          exact iha (b + 1) U₀ (Finset.filter_subset _ _) hcup0
        omega

private lemma T_cap_le (a b : ℕ) :
    ∀ U ⊆ T a b, IsCapSet U → U.card ≤ b + 1 := by
  induction a generalizing b with
  | zero =>
    intro U hU _
    have h := Finset.card_le_card hU
    simp only [T, Finset.card_singleton] at h
    omega
  | succ a iha =>
    induction b with
    | zero =>
      intro U hU _
      have h := Finset.card_le_card hU
      simp only [T, Finset.card_singleton] at h
      omega
    | succ b ihb =>
      intro U hU hcap
      let Lset := (T a (b + 1)).image mapL
      let Rset := (T (a + 1) b).image mapR
      let UL := U ∩ Lset
      let UR := U ∩ Rset
      have hUeq : U = UL ∪ UR := by
        ext p
        simp only [UL, UR, Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hp
          have hmem : p ∈ Lset ∪ Rset := by simpa only [T, Lset, Rset] using hU hp
          rcases Finset.mem_union.mp hmem with h | h
          · exact Or.inl ⟨hp, h⟩
          · exact Or.inr ⟨hp, h⟩
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      have hdisj : Disjoint UL UR :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (disjoint_LR a b)
      have hcardU : U.card = UL.card + UR.card := by
        rw [hUeq, Finset.card_union_of_disjoint hdisj]
      by_cases hUR_empty : UR = ∅
      · have hUsubL : U ⊆ Lset := by
          intro p hp
          have hmem : p ∈ UL ∪ UR := by rw [← hUeq]; exact hp
          rw [hUR_empty, Finset.union_empty] at hmem
          exact (Finset.mem_inter.mp hmem).2
        let U₀ := (T a (b + 1)).filter (fun q => mapL q ∈ U)
        have himg : U₀.image mapL = U := by
          ext p
          simp only [U₀, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨q, ⟨_, hqU⟩, rfl⟩; exact hqU
          · intro hp
            rcases Finset.mem_image.mp (hUsubL hp) with ⟨q, hq, rfl⟩
            exact ⟨q, ⟨hq, hp⟩, rfl⟩
        have hcap0 : IsCapSet U₀ := by
          intro p hp q hq r hr hpq hqr
          have hpU := (Finset.mem_filter.mp hp).2
          have hqU := (Finset.mem_filter.mp hq).2
          have hrU := (Finset.mem_filter.mp hr).2
          have hneg := hcap (mapL p) hpU (mapL q) hqU (mapL r) hrU
            (by simp only [mapL]; linarith) (by simp only [mapL]; linarith)
          rw [orient_mapL] at hneg
          linarith
        have hle := iha (b + 1) U₀ (Finset.filter_subset _ _) hcap0
        rw [← himg, Finset.card_image_of_injective _ mapL_inj]
        exact hle
      · obtain ⟨r, hrUR⟩ := Finset.nonempty_iff_ne_empty.mpr hUR_empty
        have hrU : r ∈ U := (Finset.mem_inter.mp hrUR).1
        have hrR : r ∈ Rset := (Finset.mem_inter.mp hrUR).2
        have hUL_le : UL.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro p hp q hq
          by_contra hne
          have hpU := (Finset.mem_inter.mp hp).1
          have hpL := (Finset.mem_inter.mp hp).2
          have hqU := (Finset.mem_inter.mp hq).1
          have hqL := (Finset.mem_inter.mp hq).2
          have hpx_ne : p.1 ≠ q.1 := fun heq =>
            hne (T_x_inj (a + 1) (b + 1) p (hU hpU) q (hU hqU) heq)
          rcases lt_or_gt_of_ne hpx_ne with hlt | hgt
          · have hpos := orient_LLR hpL hqL hrR hlt
            have hneg := hcap p hpU q hqU r hrU hlt (mapL_lt_mapR hqL hrR)
            linarith
          · have hpos := orient_LLR hqL hpL hrR hgt
            have hneg := hcap q hqU p hpU r hrU hgt (mapL_lt_mapR hpL hrR)
            linarith
        let U₀ := (T (a + 1) b).filter (fun q => mapR q ∈ UR)
        have himg : U₀.image mapR = UR := by
          ext x
          simp only [U₀, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨q, ⟨_, hq⟩, rfl⟩; exact hq
          · intro hx
            rcases Finset.mem_image.mp (Finset.mem_inter.mp hx).2 with ⟨q, hq, rfl⟩
            exact ⟨q, ⟨hq, hx⟩, rfl⟩
        have hcap0 : IsCapSet U₀ := by
          intro x hx y hy z hz hxy hyz
          have hxU := (Finset.mem_inter.mp (Finset.mem_filter.mp hx).2).1
          have hyU := (Finset.mem_inter.mp (Finset.mem_filter.mp hy).2).1
          have hzU := (Finset.mem_inter.mp (Finset.mem_filter.mp hz).2).1
          have hneg := hcap (mapR x) hxU (mapR y) hyU (mapR z) hzU
            (by simp only [mapR]; linarith) (by simp only [mapR]; linarith)
          rw [orient_mapR] at hneg
          linarith
        have hUR_le : UR.card ≤ b + 1 := by
          rw [← himg, Finset.card_image_of_injective _ mapR_inj]
          exact ihb U₀ (Finset.filter_subset _ _) hcap0
        omega

/- Global assembly of 2^m points along the convex arc (i, 2 i^2) -/

private noncomputable def eps (m : ℕ) : ℝ := 1 / (16 * ((m : ℝ) + 1))

private lemma eps_pos (m : ℕ) : 0 < eps m := by
  unfold eps; positivity

private lemma eps_le (m : ℕ) : eps m ≤ 1 / 16 := by
  unfold eps
  have h : (16 : ℝ) ≤ 16 * ((m : ℝ) + 1) := by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  exact one_div_le_one_div_of_le (by norm_num) h

private lemma eps_mul_m (m : ℕ) : 4 * ((m : ℝ) + 1) * eps m = 1 / 4 := by
  unfold eps
  have hne : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hne]
  norm_num

private noncomputable def blockMap (m i : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((i : ℝ) + eps m * p.1, 2 * ((i : ℝ) ^ 2) + eps m * p.2)

private lemma blockMap_inj (m i : ℕ) : Function.Injective (blockMap m i) := by
  intro p q h
  simp only [blockMap, Prod.mk.injEq] at h
  have he : eps m ≠ 0 := (eps_pos m).ne'
  ext
  · exact mul_left_cancel₀ he (by linarith)
  · exact mul_left_cancel₀ he (by linarith)

private lemma orient_blockMap (m i : ℕ) (a b c : ℝ × ℝ) :
    orient (blockMap m i a) (blockMap m i b) (blockMap m i c) = (eps m) ^ 2 * orient a b c := by
  unfold orient blockMap; ring

private noncomputable def block (m i : ℕ) : Finset (ℝ × ℝ) :=
  (T i (m - i)).image (blockMap m i)

private noncomputable def Sset (m : ℕ) : Finset (ℝ × ℝ) :=
  (Finset.range (m + 1)).biUnion (block m)

private lemma block_box {m i : ℕ} {p : ℝ × ℝ} (hp : p ∈ block m i) :
    (i : ℝ) ≤ p.1 ∧ p.1 ≤ (i : ℝ) + eps m ∧
    2 * ((i : ℝ) ^ 2) ≤ p.2 ∧ p.2 ≤ 2 * ((i : ℝ) ^ 2) + eps m := by
  rcases Finset.mem_image.mp hp with ⟨p₀, hp₀, rfl⟩
  have hb := T_box i (m - i) p₀ hp₀
  have he := (eps_pos m).le
  simp only [blockMap]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma block_lt_x {m i j : ℕ} {p q : ℝ × ℝ}
    (hij : i < j) (hp : p ∈ block m i) (hq : q ∈ block m j) : p.1 < q.1 := by
  have hb1 := block_box hp
  have hb2 := block_box hq
  have he := eps_le m
  have hijR : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
  linarith

private lemma block_disjoint {m i j : ℕ} (hne : i ≠ j) :
    Disjoint (block m i) (block m j) := by
  rw [Finset.disjoint_left]
  intro p hpi hpj
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := block_lt_x hlt hpi hpj; linarith
  · have := block_lt_x hgt hpj hpi; linarith

private lemma Sset_card (m : ℕ) : (Sset m).card = 2 ^ m := by
  unfold Sset
  rw [Finset.card_biUnion (fun i _ j _ hne => block_disjoint hne)]
  have hsum : ∀ i ∈ Finset.range (m + 1), (block m i).card = Nat.choose m i := by
    intro i hi
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    unfold block
    rw [Finset.card_image_of_injective _ (blockMap_inj m i), T_card, Nat.add_sub_of_le him]
  rw [Finset.sum_congr rfl hsum, Nat.sum_range_choose]

private lemma Sset_x_inj (m : ℕ) :
    ∀ p ∈ Sset m, ∀ q ∈ Sset m, p.1 = q.1 → p = q := by
  intro p hp q hq hpq
  rcases Finset.mem_biUnion.mp hp with ⟨i, _, hpi⟩
  rcases Finset.mem_biUnion.mp hq with ⟨j, _, hqj⟩
  have hij : i = j := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := block_lt_x hlt hpi hqj; linarith
    · have := block_lt_x hgt hqj hpi; linarith
  subst hij
  rcases Finset.mem_image.mp hpi with ⟨p₀, hp₀, rfl⟩
  rcases Finset.mem_image.mp hqj with ⟨q₀, hq₀, rfl⟩
  simp only [blockMap] at hpq
  have he : eps m ≠ 0 := (eps_pos m).ne'
  have hx : p₀.1 = q₀.1 := mul_left_cancel₀ he (by linarith)
  exact congrArg (blockMap m i) (T_x_inj i (m - i) p₀ hp₀ q₀ hq₀ hx)

private lemma block_internal_slope {m i : ℕ} {p q : ℝ × ℝ}
    (hp : p ∈ block m i) (hq : q ∈ block m i) (hlt : p.1 < q.1) :
    q.2 - p.2 < q.1 - p.1 := by
  rcases Finset.mem_image.mp hp with ⟨p₀, hp₀, rfl⟩
  rcases Finset.mem_image.mp hq with ⟨q₀, hq₀, rfl⟩
  have he := eps_pos m
  simp only [blockMap] at hlt ⊢
  have hlt0 : p₀.1 < q₀.1 := by nlinarith
  have hs := T_slope_lt_one i (m - i) p₀ hp₀ q₀ hq₀ hlt0
  nlinarith

private lemma block_cross_slope_gt_one {m i j : ℕ} {p q : ℝ × ℝ}
    (hij : i < j) (hp : p ∈ block m i) (hq : q ∈ block m j) :
    q.1 - p.1 < q.2 - p.2 := by
  have hb1 := block_box hp
  have hb2 := block_box hq
  have he := eps_le m
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hijR : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
  have hsq : 2 * ((j : ℝ) - (i : ℝ)) ≤ 2 * ((j : ℝ) ^ 2 - (i : ℝ) ^ 2) := by nlinarith
  nlinarith

private lemma block_orient_IIJ {m i j : ℕ} {a b c : ℝ × ℝ}
    (hij : i < j) (ha : a ∈ block m i) (hb : b ∈ block m i) (hc : c ∈ block m j)
    (hab : a.1 < b.1) :
    0 < orient a b c := by
  have h1 := block_internal_slope ha hb hab
  have h2 := block_cross_slope_gt_one hij hb hc
  have hbc : 0 < c.1 - b.1 := sub_pos.mpr (block_lt_x hij hb hc)
  rw [orient_step]
  nlinarith

private lemma block_orient_IJJ {m i j : ℕ} {a b c : ℝ × ℝ}
    (hij : i < j) (ha : a ∈ block m i) (hb : b ∈ block m j) (hc : c ∈ block m j)
    (hbc : b.1 < c.1) :
    orient a b c < 0 := by
  have h1 := block_cross_slope_gt_one hij ha hb
  have h2 := block_internal_slope hb hc hbc
  have hab : 0 < b.1 - a.1 := sub_pos.mpr (block_lt_x hij ha hb)
  rw [orient_step]
  nlinarith

private lemma block_orient_IJK {m i j k : ℕ} {a b c : ℝ × ℝ}
    (hij : i < j) (hjk : j < k) (hkm : k ≤ m)
    (ha : a ∈ block m i) (hb : b ∈ block m j) (hc : c ∈ block m k) :
    0 < orient a b c := by
  have hba := block_box ha
  have hbb := block_box hb
  have hbc := block_box hc
  have hep := eps_pos m
  have hem := eps_mul_m m
  have hijR : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
  have hjkR : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hjk
  have hkmR : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hdx1 : 0 < b.1 - a.1 := sub_pos.mpr (block_lt_x hij ha hb)
  have hdx2 : 0 < c.1 - b.1 := sub_pos.mpr (block_lt_x hjk hb hc)
  have hcoef1 : 2 * ((i : ℝ) + (j : ℝ)) + 3 / 2 ≤ 4 * ((m : ℝ) + 1) := by linarith
  have hcoef2 : 2 * ((j : ℝ) + (k : ℝ)) + 1 / 2 ≤ 4 * ((m : ℝ) + 1) := by linarith
  have hprod1 : (2 * ((i : ℝ) + (j : ℝ)) + 3 / 2) * eps m ≤ 1 / 4 := by
    calc (2 * ((i : ℝ) + (j : ℝ)) + 3 / 2) * eps m
        ≤ (4 * ((m : ℝ) + 1)) * eps m := mul_le_mul_of_nonneg_right hcoef1 hep.le
      _ = 1 / 4 := hem
  have hprod2 : (2 * ((j : ℝ) + (k : ℝ)) + 1 / 2) * eps m ≤ 1 / 4 := by
    calc (2 * ((j : ℝ) + (k : ℝ)) + 1 / 2) * eps m
        ≤ (4 * ((m : ℝ) + 1)) * eps m := mul_le_mul_of_nonneg_right hcoef2 hep.le
      _ = 1 / 4 := hem
  have hup_lo : (2 * ((i : ℝ) + (j : ℝ)) + 1 / 2) * (((j : ℝ) - (i : ℝ)) - eps m) ≤
      (2 * ((i : ℝ) + (j : ℝ)) + 1 / 2) * (b.1 - a.1) :=
    mul_le_mul_of_nonneg_left (by linarith [hba.2.1, hbb.1]) (by linarith)
  have hup : b.2 - a.2 < (2 * ((i : ℝ) + (j : ℝ)) + 1 / 2) * (b.1 - a.1) := by
    have hdiff : 2 * ((j : ℝ) ^ 2 - (i : ℝ) ^ 2) + eps m <
        (2 * ((i : ℝ) + (j : ℝ)) + 1 / 2) * (((j : ℝ) - (i : ℝ)) - eps m) := by
      have hid : (2 * ((i : ℝ) + (j : ℝ)) + 1 / 2) * (((j : ℝ) - (i : ℝ)) - eps m) -
          (2 * ((j : ℝ) ^ 2 - (i : ℝ) ^ 2) + eps m) =
          (1 / 2) * ((j : ℝ) - (i : ℝ)) - (2 * ((i : ℝ) + (j : ℝ)) + 3 / 2) * eps m := by ring
      linarith
    linarith [hba.2.2.1, hbb.2.2.2]
  have hlo_hi : (2 * ((j : ℝ) + (k : ℝ)) - 1 / 2) * (c.1 - b.1) ≤
      (2 * ((j : ℝ) + (k : ℝ)) - 1 / 2) * (((k : ℝ) - (j : ℝ)) + eps m) :=
    mul_le_mul_of_nonneg_left (by linarith [hbb.1, hbc.2.1]) (by linarith)
  have hlo : (2 * ((j : ℝ) + (k : ℝ)) - 1 / 2) * (c.1 - b.1) < c.2 - b.2 := by
    have hdiff : (2 * ((j : ℝ) + (k : ℝ)) - 1 / 2) * (((k : ℝ) - (j : ℝ)) + eps m) <
        2 * ((k : ℝ) ^ 2 - (j : ℝ) ^ 2) - eps m := by
      have hid : (2 * ((k : ℝ) ^ 2 - (j : ℝ) ^ 2) - eps m) -
          (2 * ((j : ℝ) + (k : ℝ)) - 1 / 2) * (((k : ℝ) - (j : ℝ)) + eps m) =
          (1 / 2) * ((k : ℝ) - (j : ℝ)) - (2 * ((j : ℝ) + (k : ℝ)) + 1 / 2) * eps m := by ring
      linarith
    linarith [hbb.2.2.2, hbc.2.2.1]
  have hgap : 2 * ((i : ℝ) + (j : ℝ)) + 1 / 2 < 2 * ((j : ℝ) + (k : ℝ)) - 1 / 2 := by linarith
  have hmul1 : (b.2 - a.2) * (c.1 - b.1) <
      (2 * ((i : ℝ) + (j : ℝ)) + 1 / 2) * ((b.1 - a.1) * (c.1 - b.1)) := by
    simpa [mul_assoc] using mul_lt_mul_of_pos_right hup hdx2
  have hmul2 : (2 * ((j : ℝ) + (k : ℝ)) - 1 / 2) * ((b.1 - a.1) * (c.1 - b.1)) <
      (b.1 - a.1) * (c.2 - b.2) := by
    have h := mul_lt_mul_of_pos_left hlo hdx1
    have hr : (b.1 - a.1) * ((2 * ((j : ℝ) + (k : ℝ)) - 1 / 2) * (c.1 - b.1)) =
        (2 * ((j : ℝ) + (k : ℝ)) - 1 / 2) * ((b.1 - a.1) * (c.1 - b.1)) := by ring
    linarith
  have hmid : (2 * ((i : ℝ) + (j : ℝ)) + 1 / 2) * ((b.1 - a.1) * (c.1 - b.1)) <
      (2 * ((j : ℝ) + (k : ℝ)) - 1 / 2) * ((b.1 - a.1) * (c.1 - b.1)) :=
    mul_lt_mul_of_pos_right hgap (mul_pos hdx1 hdx2)
  rw [orient_step]
  linarith

private lemma Sset_no_collinear_ord (m : ℕ) :
    ∀ a ∈ Sset m, ∀ b ∈ Sset m, ∀ c ∈ Sset m,
      a.1 < b.1 → b.1 < c.1 → orient a b c ≠ 0 := by
  intro a ha b hb c hc hab hbc
  rcases Finset.mem_biUnion.mp ha with ⟨i, hi, hai⟩
  rcases Finset.mem_biUnion.mp hb with ⟨j, hj, hbj⟩
  rcases Finset.mem_biUnion.mp hc with ⟨k, hk, hck⟩
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hij : i ≤ j := by
    by_contra hlt; push Not at hlt
    have := block_lt_x hlt hbj hai; linarith
  have hjk : j ≤ k := by
    by_contra hlt; push Not at hlt
    have := block_lt_x hlt hck hbj; linarith
  rcases eq_or_lt_of_le hij with rfl | hij'
  · rcases eq_or_lt_of_le hjk with rfl | hjk'
    · rcases Finset.mem_image.mp hai with ⟨a₀, ha₀, rfl⟩
      rcases Finset.mem_image.mp hbj with ⟨b₀, hb₀, rfl⟩
      rcases Finset.mem_image.mp hck with ⟨c₀, hc₀, rfl⟩
      rw [orient_blockMap]
      have he := eps_pos m
      simp only [blockMap] at hab hbc
      have h0 := T_no_collinear i (m - i) a₀ ha₀ b₀ hb₀ c₀ hc₀ (by nlinarith) (by nlinarith)
      exact mul_ne_zero (pow_ne_zero 2 he.ne') h0
    · exact (block_orient_IIJ hjk' hai hbj hck hab).ne'
  · rcases eq_or_lt_of_le hjk with rfl | hjk'
    · exact (block_orient_IJJ hij' hai hbj hck hbc).ne
    · exact (block_orient_IJK hij' hjk' hkm hai hbj hck).ne'

private lemma Sset_no_collinear (m : ℕ) :
    ∀ a ∈ Sset m, ∀ b ∈ Sset m, ∀ c ∈ Sset m,
      a ≠ b → b ≠ c → a ≠ c → orient a b c ≠ 0 := by
  intro a ha b hb c hc hab hbc hac
  have h1 : a.1 ≠ b.1 := fun h => hab (Sset_x_inj m a ha b hb h)
  have h2 : b.1 ≠ c.1 := fun h => hbc (Sset_x_inj m b hb c hc h)
  have h3 : a.1 ≠ c.1 := fun h => hac (Sset_x_inj m a ha c hc h)
  rcases lt_or_gt_of_ne h1 with h_ab | h_ba
  · rcases lt_or_gt_of_ne h2 with h_bc | h_cb
    · exact Sset_no_collinear_ord m a ha b hb c hc h_ab h_bc
    · rcases lt_or_gt_of_ne h3 with h_ac | h_ca
      · rw [← neg_ne_zero, ← orient_swap23]
        exact Sset_no_collinear_ord m a ha c hc b hb h_ac h_cb
      · have h0 := Sset_no_collinear_ord m c hc a ha b hb h_ca h_ab
        have heq : orient a b c = orient c a b := by unfold orient; ring
        rw [heq]; exact h0
  · rcases lt_or_gt_of_ne h3 with h_ac | h_ca
    · rw [← neg_ne_zero, ← orient_swap12]
      exact Sset_no_collinear_ord m b hb a ha c hc h_ba h_ac
    · rcases lt_or_gt_of_ne h2 with h_bc | h_cb
      · have h0 := Sset_no_collinear_ord m b hb c hc a ha h_bc h_ca
        have heq : orient a b c = orient b c a := by unfold orient; ring
        rw [heq]; exact h0
      · rw [← neg_ne_zero, ← orient_swap13]
        exact Sset_no_collinear_ord m c hc b hb a ha h_cb h_ba

private lemma block_cup_le {m i : ℕ} {W : Finset (ℝ × ℝ)}
    (hW : W ⊆ block m i) (hcup : IsCupSet W) : W.card ≤ i + 1 := by
  let W₀ := (T i (m - i)).filter (fun q => blockMap m i q ∈ W)
  have himg : W₀.image (blockMap m i) = W := by
    ext p
    simp only [W₀, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨q, ⟨_, hq⟩, rfl⟩; exact hq
    · intro hp
      rcases Finset.mem_image.mp (hW hp) with ⟨q, hq, rfl⟩
      exact ⟨q, ⟨hq, hp⟩, rfl⟩
  have hcup0 : IsCupSet W₀ := by
    intro a ha b hb c hc hab hbc
    have he := eps_pos m
    have haW := (Finset.mem_filter.mp ha).2
    have hbW := (Finset.mem_filter.mp hb).2
    have hcW := (Finset.mem_filter.mp hc).2
    have hpos := hcup (blockMap m i a) haW (blockMap m i b) hbW (blockMap m i c) hcW
      (by simp only [blockMap]; nlinarith) (by simp only [blockMap]; nlinarith)
    rw [orient_blockMap] at hpos
    have hsq : 0 < (eps m) ^ 2 := sq_pos_of_pos he
    nlinarith
  rw [← himg, Finset.card_image_of_injective _ (blockMap_inj m i)]
  exact T_cup_le i (m - i) W₀ (Finset.filter_subset _ _) hcup0

private lemma block_cap_le {m i : ℕ} {W : Finset (ℝ × ℝ)}
    (hW : W ⊆ block m i) (hcap : IsCapSet W) : W.card ≤ m - i + 1 := by
  let W₀ := (T i (m - i)).filter (fun q => blockMap m i q ∈ W)
  have himg : W₀.image (blockMap m i) = W := by
    ext p
    simp only [W₀, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨q, ⟨_, hq⟩, rfl⟩; exact hq
    · intro hp
      rcases Finset.mem_image.mp (hW hp) with ⟨q, hq, rfl⟩
      exact ⟨q, ⟨hq, hp⟩, rfl⟩
  have hcap0 : IsCapSet W₀ := by
    intro a ha b hb c hc hab hbc
    have he := eps_pos m
    have haW := (Finset.mem_filter.mp ha).2
    have hbW := (Finset.mem_filter.mp hb).2
    have hcW := (Finset.mem_filter.mp hc).2
    have hneg := hcap (blockMap m i a) haW (blockMap m i b) hbW (blockMap m i c) hcW
      (by simp only [blockMap]; nlinarith) (by simp only [blockMap]; nlinarith)
    rw [orient_blockMap] at hneg
    have hsq : 0 < (eps m) ^ 2 := sq_pos_of_pos he
    nlinarith
  rw [← himg, Finset.card_image_of_injective _ (blockMap_inj m i)]
  exact T_cap_le i (m - i) W₀ (Finset.filter_subset _ _) hcap0

private lemma Sset_has_tri (m : ℕ) {Y : Finset (ℝ × ℝ)}
    (hY : Y ⊆ Sset m) (hcard : Y.card = m + 2) :
    ∃ a ∈ Y, ∃ b ∈ Y, ∃ c ∈ Y, ∃ d ∈ Y, InStrictTri a b c d := by
  by_contra hnotri
  have hxinj : ∀ a ∈ Y, ∀ b ∈ Y, a.1 = b.1 → a = b :=
    fun a ha b hb => Sset_x_inj m a (hY ha) b (hY hb)
  have hnocol : ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, a ≠ b → b ≠ c → a ≠ c → orient a b c ≠ 0 :=
    fun a ha b hb c hc => Sset_no_collinear m a (hY ha) b (hY hb) c (hY hc)
  obtain ⟨pmin, hpminY, pmax, hpmaxY, U, hUY, L, hLY, hpminU, hpmaxU, hpminL, hpmaxL,
      hbounds, hUspec, hcap, hcup, hcards⟩ :=
    exists_cup_cap_of_no_tri (by omega) hxinj hnocol hnotri
  rcases Finset.mem_biUnion.mp (hY hpminY) with ⟨imin, himinR, hpminB⟩
  rcases Finset.mem_biUnion.mp (hY hpmaxY) with ⟨imax, himaxR, hpmaxB⟩
  have himaxM : imax ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp himaxR)
  have hblock_bounds : ∀ q ∈ Y, ∀ j, q ∈ block m j → imin ≤ j ∧ j ≤ imax := by
    intro q hq j hqj
    have hbq := hbounds q hq
    constructor
    · by_contra hlt; push Not at hlt
      have := block_lt_x hlt hqj hpminB; linarith
    · by_contra hlt; push Not at hlt
      have := block_lt_x hlt hpmaxB hqj; linarith
  have himin_le : imin ≤ imax := (hblock_bounds pmax hpmaxY imax hpmaxB).1
  rcases eq_or_lt_of_le himin_le with rfl | hlt_mm
  · have hUsubB : U ⊆ block m imin := by
      intro q hq
      rcases Finset.mem_biUnion.mp (hY (hUY hq)) with ⟨j, _, hqj⟩
      have hb := hblock_bounds q (hUY hq) j hqj
      have hjeq : j = imin := by omega
      rwa [← hjeq]
    have hLsubB : L ⊆ block m imin := by
      intro q hq
      rcases Finset.mem_biUnion.mp (hY (hLY hq)) with ⟨j, _, hqj⟩
      have hb := hblock_bounds q (hLY hq) j hqj
      have hjeq : j = imin := by omega
      rwa [← hjeq]
    have hUle := block_cap_le hUsubB hcap
    have hLle := block_cup_le hLsubB hcup
    omega
  · have hUsub : U ⊆ (U ∩ block m imin) ∪ (U ∩ block m imax) := by
      intro q hq
      rcases Finset.mem_biUnion.mp (hY (hUY hq)) with ⟨j, _, hqj⟩
      have hb := hblock_bounds q (hUY hq) j hqj
      by_cases h1 : j = imin
      · subst h1; exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hq, hqj⟩)
      by_cases h2 : j = imax
      · subst h2; exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hq, hqj⟩)
      have hj_gt : imin < j := by omega
      have hj_lt : j < imax := by omega
      have hor := block_orient_IJK hj_gt hj_lt himaxM hpminB hqj hpmaxB
      have hne_min : q ≠ pmin := by
        intro heq; subst heq
        exact (Finset.disjoint_left.mp (block_disjoint (Ne.symm h1)) hpminB hqj).elim
      have hne_max : q ≠ pmax := by
        intro heq; subst heq
        exact (Finset.disjoint_left.mp (block_disjoint (Ne.symm h2)) hpmaxB hqj).elim
      rcases hUspec q hq with rfl | rfl | hpos
      · exact False.elim (hne_min rfl)
      · exact False.elim (hne_max rfl)
      · rw [orient_swap23] at hpos
        linarith
    have hUmin_le : (U ∩ block m imin).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      by_contra hne
      have haU := (Finset.mem_inter.mp ha).1
      have haB := (Finset.mem_inter.mp ha).2
      have hbU := (Finset.mem_inter.mp hb).1
      have hbB := (Finset.mem_inter.mp hb).2
      have hax : a.1 ≠ b.1 := fun h => hne (hxinj a (hUY haU) b (hUY hbU) h)
      rcases lt_or_gt_of_ne hax with hab | hba
      · have hpos := block_orient_IIJ hlt_mm haB hbB hpmaxB hab
        have hneg := hcap a haU b hbU pmax hpmaxU hab (block_lt_x hlt_mm hbB hpmaxB)
        linarith
      · have hpos := block_orient_IIJ hlt_mm hbB haB hpmaxB hba
        have hneg := hcap b hbU a haU pmax hpmaxU hba (block_lt_x hlt_mm haB hpmaxB)
        linarith
    have hUmax_le : (U ∩ block m imax).card ≤ m - imax + 1 := by
      apply block_cap_le Finset.inter_subset_right
      intro a ha b hb c hc hab hbc
      exact hcap a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1
        c (Finset.mem_inter.mp hc).1 hab hbc
    have hU_le : U.card ≤ m - imax + 2 := by
      have h1 := Finset.card_le_card hUsub
      have h2 := Finset.card_union_le (U ∩ block m imin) (U ∩ block m imax)
      omega
    have hLsub : L ⊆ (L ∩ block m imin) ∪ (Finset.Ioc imin imax).biUnion (fun j => L ∩ block m j) := by
      intro q hq
      rcases Finset.mem_biUnion.mp (hY (hLY hq)) with ⟨j, _, hqj⟩
      have hb := hblock_bounds q (hLY hq) j hqj
      by_cases h1 : j = imin
      · subst h1; exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hq, hqj⟩)
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, ?_, Finset.mem_inter.mpr ⟨hq, hqj⟩⟩)
        exact Finset.mem_Ioc.mpr ⟨by omega, hb.2⟩
    have hLmin_le : (L ∩ block m imin).card ≤ imin + 1 := by
      apply block_cup_le Finset.inter_subset_right
      intro a ha b hb c hc hab hbc
      exact hcup a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1
        c (Finset.mem_inter.mp hc).1 hab hbc
    have hLj_le : ∀ j ∈ Finset.Ioc imin imax, (L ∩ block m j).card ≤ 1 := by
      intro j hj
      have hj_gt : imin < j := (Finset.mem_Ioc.mp hj).1
      rw [Finset.card_le_one]
      intro a ha b hb
      by_contra hne
      have haL := (Finset.mem_inter.mp ha).1
      have haB := (Finset.mem_inter.mp ha).2
      have hbL := (Finset.mem_inter.mp hb).1
      have hbB := (Finset.mem_inter.mp hb).2
      have hax : a.1 ≠ b.1 := fun h => hne (hxinj a (hLY haL) b (hLY hbL) h)
      rcases lt_or_gt_of_ne hax with hab | hba
      · have hneg := block_orient_IJJ hj_gt hpminB haB hbB hab
        have hpos := hcup pmin hpminL a haL b hbL (block_lt_x hj_gt hpminB haB) hab
        linarith
      · have hneg := block_orient_IJJ hj_gt hpminB hbB haB hba
        have hpos := hcup pmin hpminL b hbL a haL (block_lt_x hj_gt hpminB hbB) hba
        linarith
    have hLrest_le : ((Finset.Ioc imin imax).biUnion (fun j => L ∩ block m j)).card ≤ imax - imin := by
      calc ((Finset.Ioc imin imax).biUnion (fun j => L ∩ block m j)).card
          ≤ ∑ j ∈ Finset.Ioc imin imax, (L ∩ block m j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ Finset.Ioc imin imax, 1 := Finset.sum_le_sum hLj_le
        _ = (Finset.Ioc imin imax).card := by simp
        _ = imax - imin := Nat.card_Ioc imin imax
    have hL_le : L.card ≤ imax + 1 := by
      have h1 := Finset.card_le_card hLsub
      have h2 := Finset.card_union_le (L ∩ block m imin)
        ((Finset.Ioc imin imax).biUnion (fun j => L ∩ block m j))
      omega
    omega

end Erdos107H1Proof

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R3.H1 := by
  intro n hn
  refine ⟨Erdos107H1Proof.Sset (n - 2), Erdos107H1Proof.Sset_card (n - 2), ?_, ?_⟩
  · exact Erdos107H1Proof.Sset_no_collinear (n - 2)
  · intro Y hY hcard
    have hcard' : Y.card = (n - 2) + 2 := by omega
    exact Erdos107H1Proof.Sset_has_tri (n - 2) hY hcard'

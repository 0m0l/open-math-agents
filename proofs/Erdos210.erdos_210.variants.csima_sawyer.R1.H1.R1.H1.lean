import OMAReductions.R_Erdos210_erdos_210_variants_csima_sawyer_R1_H1_R1
import Mathlib

-- Extracted from @iskan-ai's merged proof of Erdős 210's Csima–Sawyer bound (PR #5154).
-- This part proves the Kelly–Moser attachment bound at a point of ordinary-line degree zero.

namespace Erdos210KM

open EuclideanGeometry Finset
open scoped BigOperators Classical

private noncomputable def aa (u v : ℝ²) : ℝ :=
  u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0

private noncomputable def ab (u v : ℝ²) : ℝ :=
  u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1

private noncomputable def ac (u : ℝ²) : ℝ² :=
  !₂[-u.ofLp 1, u.ofLp 0]

private lemma ad (u v : ℝ²) : ab u v = ab v u := by
  dsimp [ab]; ring

private lemma ae (u v w : ℝ²) : ab (u + v) w = ab u w + ab v w := by
  simp only [ab, PiLp.add_apply]; ring

private lemma af (u v w : ℝ²) : ab u (v + w) = ab u v + ab u w := by
  simp only [ab, PiLp.add_apply]; ring

private lemma ag (u v w : ℝ²) : ab (u - v) w = ab u w - ab v w := by
  simp only [ab, PiLp.sub_apply]; ring

private lemma ah (u v w : ℝ²) : ab u (v - w) = ab u v - ab u w := by
  simp only [ab, PiLp.sub_apply]; ring

private lemma ai (c : ℝ) (u v : ℝ²) : ab (c • u) v = c * ab u v := by
  simp only [ab, PiLp.smul_apply, smul_eq_mul]; ring

private lemma aj (c : ℝ) (u v : ℝ²) : ab u (c • v) = c * ab u v := by
  simp only [ab, PiLp.smul_apply, smul_eq_mul]; ring

private lemma ak {u : ℝ²} (hu : u ≠ 0) : 0 < ab u u := by
  have hnn : 0 ≤ ab u u := by dsimp [ab]; nlinarith
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · exfalso; apply hu; ext i
    dsimp [ab] at h0
    match i with
    | 0 => change u.ofLp 0 = 0; nlinarith
    | 1 => change u.ofLp 1 = 0; nlinarith
  · exact hpos

private lemma al (u v : ℝ²) : aa u v = -aa v u := by
  dsimp [aa]; ring

private lemma am (u : ℝ²) : aa u u = 0 := by
  dsimp [aa]; ring

private lemma ao (u v w : ℝ²) : aa (u + v) w = aa u w + aa v w := by
  simp only [aa, PiLp.add_apply]; ring

private lemma ap (c : ℝ) (u v : ℝ²) : aa (c • u) v = c * aa u v := by
  simp only [aa, PiLp.smul_apply, smul_eq_mul]; ring

private lemma aq (c : ℝ) (u v : ℝ²) : aa u (c • v) = c * aa u v := by
  simp only [aa, PiLp.smul_apply, smul_eq_mul]; ring

private lemma ar (u v : ℝ²) : ab (ac u) v = aa u v := by
  simp only [ab, ac, aa, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma au (u v : ℝ²) : ab u (ac v) = -aa u v := by
  simp only [ab, ac, aa, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma av (u : ℝ²) : ab u (ac u) = 0 := by
  rw [au, am, neg_zero]

private lemma aw {u : ℝ²} (hu : u ≠ 0) : ac u ≠ 0 := by
  intro h; apply hu; ext i
  have h0 := congrArg (fun x : ℝ² => x.ofLp 0) h
  have h1 := congrArg (fun x : ℝ² => x.ofLp 1) h
  simp only [ac, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  change -u.ofLp 1 = 0 at h0
  change u.ofLp 0 = 0 at h1
  match i with
  | 0 => exact h1
  | 1 => change u.ofLp 1 = 0; linarith

private lemma ax {u v : ℝ²} (hu : u ≠ 0) (hdet : aa u v = 0) :
    ∃ t : ℝ, v = t • u := by
  by_cases h0 : u.ofLp 0 ≠ 0
  · refine ⟨v.ofLp 0 / u.ofLp 0, ?_⟩
    ext i; match i with
    | 0 => change v.ofLp 0 = (v.ofLp 0 / u.ofLp 0) * u.ofLp 0; field_simp [h0]
    | 1 =>
      change v.ofLp 1 = (v.ofLp 0 / u.ofLp 0) * u.ofLp 1
      dsimp [aa] at hdet; field_simp [h0]; linarith
  · push Not at h0
    have h1 : u.ofLp 1 ≠ 0 := by
      intro h1; apply hu; ext i; match i with | 0 => exact h0 | 1 => exact h1
    refine ⟨v.ofLp 1 / u.ofLp 1, ?_⟩
    ext i; match i with
    | 0 =>
      change v.ofLp 0 = (v.ofLp 1 / u.ofLp 1) * u.ofLp 0
      dsimp [aa] at hdet; rw [h0] at hdet ⊢
      have hv0 : v.ofLp 0 = 0 := (mul_eq_zero.mp (show u.ofLp 1 * v.ofLp 0 = 0 by linarith)).resolve_left h1
      rw [hv0, mul_zero]
    | 1 => change v.ofLp 1 = (v.ofLp 1 / u.ofLp 1) * u.ofLp 1; field_simp [h1]

private lemma ay {a b c : ℝ²} (hab : a ≠ b) :
    c ∈ line[ℝ, a, b] ↔ aa (b - a) (c - a) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    have : AffineMap.lineMap a b t - a = t • (b - a) := by
      rw [AffineMap.lineMap_apply_module']; abel
    rw [this, aq, am, mul_zero]
  · intro hdet
    obtain ⟨t, ht⟩ := ax (sub_ne_zero.mpr hab.symm) hdet
    refine ⟨t, ?_⟩
    rw [AffineMap.lineMap_apply_module']
    have : c = t • (b - a) + a := eq_add_of_sub_eq ht
    exact this.symm

private lemma az {u v : ℝ²} (hdet : aa u v ≠ 0) (z : ℝ²) :
    ∃ a b : ℝ, z = a • u + b • v := by
  set D := aa u v
  refine ⟨aa z v / D, aa u z / D, ?_⟩
  ext i; match i with
  | 0 =>
    change z.ofLp 0 = (aa z v / D) * u.ofLp 0 + (aa u z / D) * v.ofLp 0
    field_simp [hdet]; dsimp [D, aa]; ring
  | 1 =>
    change z.ofLp 1 = (aa z v / D) * u.ofLp 1 + (aa u z / D) * v.ofLp 1
    field_simp [hdet]; dsimp [D, aa]; ring

private lemma a0 {h : ℝ²} (hh : h ≠ 0) (r : ℝ²) (hr : ab h r = 1) :
    r = (1 / ab h h) • h + (ab (ac h) r / ab h h) • ac h := by
  set D := ab h h
  have hpos : 0 < D := ak hh
  have hne : D ≠ 0 := hpos.ne'
  ext i; match i with
  | 0 =>
    change r.ofLp 0 = (1 / D) * h.ofLp 0 + (ab (ac h) r / D) * (ac h).ofLp 0
    field_simp [hne]
    simp only [D, ab, ac, Matrix.cons_val_zero, Matrix.cons_val_one] at hr ⊢
    linear_combination h.ofLp 0 * hr
  | 1 =>
    change r.ofLp 1 = (1 / D) * h.ofLp 1 + (ab (ac h) r / D) * (ac h).ofLp 1
    field_simp [hne]
    simp only [D, ab, ac, Matrix.cons_val_zero, Matrix.cons_val_one] at hr ⊢
    linear_combination h.ofLp 1 * hr

/- ### Polar duality centered at `w` -/

private noncomputable def a1 (w z u : ℝ²) : ℝ :=
  ab (z - w) u + 1

private noncomputable def a2 (w p q : ℝ²) : ℝ² :=
  let dp := p - w
  let dq := q - w
  let D := aa dp dq
  !₂[(dp.ofLp 1 - dq.ofLp 1) / D, (dq.ofLp 0 - dp.ofLp 0) / D]

private lemma a3 {w p q : ℝ²} (hdet : aa (p - w) (q - w) ≠ 0) :
    a1 w p (a2 w p q) = 0 := by
  set D := aa (p - w) (q - w)
  change (p - w).ofLp 0 * (((p - w).ofLp 1 - (q - w).ofLp 1) / D) +
    (p - w).ofLp 1 * (((q - w).ofLp 0 - (p - w).ofLp 0) / D) + 1 = 0
  field_simp [hdet]; dsimp [D, aa]; ring

private lemma a4 {w p q : ℝ²} (hdet : aa (p - w) (q - w) ≠ 0) :
    a1 w q (a2 w p q) = 0 := by
  set D := aa (p - w) (q - w)
  change (q - w).ofLp 0 * (((p - w).ofLp 1 - (q - w).ofLp 1) / D) +
    (q - w).ofLp 1 * (((q - w).ofLp 0 - (p - w).ofLp 0) / D) + 1 = 0
  field_simp [hdet]; dsimp [D, aa]; ring

private lemma a5 {w p q u : ℝ²} (hdet : aa (p - w) (q - w) ≠ 0)
    (hp : a1 w p u = 0) (hq : a1 w q u = 0) :
    u = a2 w p q := by
  set d := u - a2 w p q
  have hp' : ab (p - w) d = 0 := by
    dsimp [d]; rw [ah]
    have h1 : ab (p - w) u = -1 := by dsimp [a1] at hp; linarith
    have h2 : ab (p - w) (a2 w p q) = -1 := by
      have := a3 hdet; dsimp [a1] at this; linarith
    linarith
  have hq' : ab (q - w) d = 0 := by
    dsimp [d]; rw [ah]
    have h1 : ab (q - w) u = -1 := by dsimp [a1] at hq; linarith
    have h2 : ab (q - w) (a2 w p q) = -1 := by
      have := a4 hdet; dsimp [a1] at this; linarith
    linarith
  have h0 : d = 0 := by
    dsimp [ab] at hp' hq'
    dsimp [aa] at hdet
    ext i; match i with
    | 0 =>
      change d.ofLp 0 = 0
      have : ((p.ofLp 0 - w.ofLp 0) * (q.ofLp 1 - w.ofLp 1) - (p.ofLp 1 - w.ofLp 1) * (q.ofLp 0 - w.ofLp 0)) * d.ofLp 0 = 0 := by
        linear_combination (q.ofLp 1 - w.ofLp 1) * hp' - (p.ofLp 1 - w.ofLp 1) * hq'
      exact (mul_eq_zero.mp this).resolve_left hdet
    | 1 =>
      change d.ofLp 1 = 0
      have : ((p.ofLp 0 - w.ofLp 0) * (q.ofLp 1 - w.ofLp 1) - (p.ofLp 1 - w.ofLp 1) * (q.ofLp 0 - w.ofLp 0)) * d.ofLp 1 = 0 := by
        linear_combination (p.ofLp 0 - w.ofLp 0) * hq' - (q.ofLp 0 - w.ofLp 0) * hp'
      exact (mul_eq_zero.mp this).resolve_left hdet
  exact sub_eq_zero.mp h0

private lemma a6 {w p q z : ℝ²} (hdet : aa (p - w) (q - w) ≠ 0) :
    z ∈ line[ℝ, p, q] ↔ a1 w z (a2 w p q) = 0 := by
  have hpq : p ≠ q := by
    intro h; subst h; exact hdet (am _)
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    have hsub : AffineMap.lineMap p q t - w = (1 - t) • (p - w) + t • (q - w) := by
      rw [AffineMap.lineMap_apply_module']; module
    dsimp [a1]
    rw [hsub, ae, ai, ai]
    have h1 := a3 hdet
    have h2 := a4 hdet
    dsimp [a1] at h1 h2
    have h1' : ab (p - w) (a2 w p q) = -1 := by linarith
    have h2' : ab (q - w) (a2 w p q) = -1 := by linarith
    rw [h1', h2']; ring
  · intro hz
    obtain ⟨a, b, hab⟩ := az hdet (z - w)
    have hsum : a + b = 1 := by
      dsimp [a1] at hz
      rw [hab, ae, ai, ai] at hz
      have h1 := a3 hdet
      have h2 := a4 hdet
      dsimp [a1] at h1 h2
      have h1' : ab (p - w) (a2 w p q) = -1 := by linarith
      have h2' : ab (q - w) (a2 w p q) = -1 := by linarith
      rw [h1', h2'] at hz; linarith
    refine ⟨b, ?_⟩
    rw [AffineMap.lineMap_apply_module']
    have ha : a = 1 - b := by linarith
    rw [ha] at hab
    have : z = b • (q - p) + p := by
      calc z = (z - w) + w := (sub_add_cancel z w).symm
        _ = (1 - b) • (p - w) + b • (q - w) + w := by rw [hab]
        _ = b • (q - p) + p := by module
    exact this.symm

private lemma a7 {w p q : ℝ²} (hdet : aa (p - w) (q - w) ≠ 0) :
    w ∉ line[ℝ, p, q] := by
  rw [a6 hdet]
  simp [a1, ab]

/- ### Perturbed maximization produces strictly exposed vertices -/

private lemma a8 (s V : Finset ℝ²) (w : ℝ²)
    (hV : V.Nonempty) (h₀ : ℝ²) (hh₀ : h₀ ≠ 0) :
    ∃ X ∈ V, ∃ h : ℝ², h ≠ 0 ∧
      (∀ Y ∈ V, Y ≠ X → ab h Y < ab h X) ∧
      (∀ z ∈ s, z ≠ w → aa h (z - w) ≠ 0) ∧
      (∀ Y ∈ V, ab h₀ Y ≤ ab h₀ X) := by
  obtain ⟨X₀, hX₀V, hmax₀⟩ := V.exists_max_image (fun Y => ab h₀ Y) hV
  let V₀ := V.filter (fun Y => ab h₀ Y = ab h₀ X₀)
  have hV₀_ne : V₀.Nonempty := ⟨X₀, Finset.mem_filter.mpr ⟨hX₀V, rfl⟩⟩
  let h₁ := ac h₀
  obtain ⟨X, hXV₀, hmax₁⟩ := V₀.exists_max_image (fun Y => ab h₁ Y) hV₀_ne
  obtain ⟨hXV, hX_eq⟩ := Finset.mem_filter.mp hXV₀
  have hmax₀X : ∀ Y ∈ V, ab h₀ Y ≤ ab h₀ X := fun Y hY => hX_eq ▸ hmax₀ Y hY
  -- Compute gap threshold for ε > 0 so h = h₀ + ε • h₁ exposes X strictly
  let V_out := V.filter (fun Y => ab h₀ Y < ab h₀ X)
  have hε_bound : ∃ δ : ℝ, 0 < δ ∧
      ∀ ε : ℝ, 0 < ε → ε < δ →
        ∀ Y ∈ V_out, ab (h₀ + ε • h₁) Y < ab (h₀ + ε • h₁) X := by
    by_cases hout : V_out.Nonempty
    · have hexY : ∀ Y ∈ V_out, ∃ δY : ℝ, 0 < δY ∧
          ∀ ε : ℝ, 0 < ε → ε < δY → ab (h₀ + ε • h₁) Y < ab (h₀ + ε • h₁) X := by
        intro Y hY
        have hlt : ab h₀ Y < ab h₀ X := (Finset.mem_filter.mp hY).2
        let gap := ab h₀ X - ab h₀ Y
        have hgap : 0 < gap := sub_pos.mpr hlt
        let diff := ab h₁ Y - ab h₁ X
        refine ⟨gap / (|diff| + 1), by positivity, fun ε hε0 hεδ => ?_⟩
        rw [ae, ae, ai, ai]
        have h1 : ε * (|diff| + 1) < gap := (lt_div_iff₀ (by positivity : (0 : ℝ) < |diff| + 1)).mp hεδ
        have h2 : diff ≤ |diff| := le_abs_self _
        have h3 : ε * diff < gap := by nlinarith
        dsimp [gap, diff] at h3
        linarith
      choose δY hδY_pos hδY_ok using hexY
      let δs := V_out.attach.image (fun y => δY y.1 y.2)
      have hδs_ne : δs.Nonempty := by
        obtain ⟨y, hy⟩ := hout
        exact ⟨δY y hy, Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩⟩
      let δ := δs.min' hδs_ne
      have hδ_pos : 0 < δ := by
        obtain ⟨y, _, hy⟩ := Finset.mem_image.mp (δs.min'_mem hδs_ne)
        change 0 < δs.min' hδs_ne; rw [← hy]; exact hδY_pos y.1 y.2
      refine ⟨δ, hδ_pos, fun ε hε0 hεδ Y hY => hδY_ok Y hY ε hε0 (lt_of_lt_of_le hεδ ?_)⟩
      exact δs.min'_le _ (Finset.mem_image.mpr ⟨⟨Y, hY⟩, Finset.mem_attach _ _, rfl⟩)
    · refine ⟨1, zero_lt_one, fun _ _ _ Y hY => absurd ⟨Y, hY⟩ hout⟩
  obtain ⟨δ, hδ_pos, hδ_ok⟩ := hε_bound
  -- Avoid the finitely many ε where aa (h₀ + ε • h₁) (z - w) = 0
  let bad : Finset ℝ :=
    (s.filter (fun z => z ≠ w)).image (fun z => -aa h₀ (z - w) / aa h₁ (z - w))
  have hex_ε : ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ε ∉ bad := by
    have hinf : (Set.Ioo (0 : ℝ) δ).Infinite := Set.Ioo_infinite hδ_pos
    obtain ⟨ε, hεI, hεB⟩ := (hinf.sdiff (bad.finite_toSet)).nonempty
    exact ⟨ε, hεI.1, hεI.2, hεB⟩
  obtain ⟨ε, hε0, hεδ, hε_not_bad⟩ := hex_ε
  let h := h₀ + ε • h₁
  have hh_ne : h ≠ 0 := by
    intro hzero
    have hdot := congrArg (fun v => ab h₀ v) hzero
    rw [af, aj, av, mul_zero, add_zero] at hdot
    have hpos := ak hh₀
    have hz0 : ab h₀ 0 = 0 := by simp [ab]
    linarith
  refine ⟨X, hXV, h, hh_ne, ?_, ?_, hmax₀X⟩
  · intro Y hYV hYX
    rcases lt_or_eq_of_le (hmax₀X Y hYV) with hlt | heq
    · exact hδ_ok ε hε0 hεδ Y (Finset.mem_filter.mpr ⟨hYV, hlt⟩)
    · have hYV₀ : Y ∈ V₀ := Finset.mem_filter.mpr ⟨hYV, heq.trans hX_eq⟩
      have hle₁ := hmax₁ Y hYV₀
      have hne₁ : ab h₁ Y ≠ ab h₁ X := by
        intro heq₁
        apply hYX
        have hdot0 : ab h₀ (Y - X) = 0 := by rw [ah]; linarith
        have hdot1 : ab (ac h₀) (Y - X) = 0 := by rw [ah]; linarith
        have hdet : aa h₀ (Y - X) = 0 := by rw [← ar]; exact hdot1
        obtain ⟨t, ht⟩ := ax hh₀ hdet
        rw [ht, aj] at hdot0
        have ht0 : t = 0 := (mul_eq_zero.mp hdot0).resolve_right (ak hh₀).ne'
        rw [ht0, zero_smul] at ht
        exact sub_eq_zero.mp ht
      have hlt₁ : ab h₁ Y < ab h₁ X := lt_of_le_of_ne hle₁ hne₁
      dsimp [h]
      rw [ae, ae, ai, ai]
      nlinarith
  · intro z hzs hzw hdet0
    dsimp [h] at hdet0
    rw [ao, ap] at hdet0
    by_cases hd1 : aa h₁ (z - w) = 0
    · rw [hd1, mul_zero, add_zero] at hdet0
      have hdot : ab h₀ (z - w) = 0 := by
        have : aa (ac h₀) (z - w) = -ab h₀ (z - w) := by
          simp only [aa, ac, ab, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
        linarith
      obtain ⟨t, ht⟩ := ax hh₀ hdet0
      rw [ht, aj] at hdot
      have ht0 : t = 0 := (mul_eq_zero.mp hdot).resolve_right (ak hh₀).ne'
      rw [ht0, zero_smul] at ht
      exact hzw (sub_eq_zero.mp ht)
    · have hε_eq : ε = -aa h₀ (z - w) / aa h₁ (z - w) := by
        field_simp [hd1]; linarith
      apply hε_not_bad
      exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzs, hzw⟩, hε_eq.symm⟩

/- ### Main Kelly–Moser local attachment theorem -/

private lemma a9 {s : Finset ℝ²} (hcol : ¬ Collinear ℝ (s : Set ℝ²))
    (hno2 : ¬ (∃ L M : AffineSubspace ℝ ℝ², Module.finrank ℝ L.direction = 1 ∧
      Module.finrank ℝ M.direction = 1 ∧ ∀ p ∈ s, p ∈ L ∨ p ∈ M))
    {w : ℝ²} (hw : w ∈ s) :
    ∃ p₁ ∈ s, ∃ p₂ ∈ s, ∃ p₃ ∈ s,
      aa (p₁ - w) (p₂ - w) ≠ 0 ∧ aa (p₁ - w) (p₃ - w) ≠ 0 ∧ aa (p₂ - w) (p₃ - w) ≠ 0 := by
  have hex1 : ∃ p₁ ∈ s, p₁ ≠ w := by
    by_contra! hall
    apply hcol
    refine (collinear_singleton ℝ w).subset fun z hz => ?_
    simp [hall z hz]
  obtain ⟨p₁, hp₁s, hp₁ne⟩ := hex1
  have hL1 : Module.finrank ℝ (line[ℝ, w, p₁]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hp₁ne.symm)]
  have hex2 : ∃ p₂ ∈ s, p₂ ∉ line[ℝ, w, p₁] := by
    by_contra! hall
    apply hcol
    rw [collinear_iff_finrank_le_one]
    have hle : vectorSpan ℝ (s : Set ℝ²) ≤ (line[ℝ, w, p₁]).direction := by
      rw [← direction_affineSpan]
      exact AffineSubspace.direction_le (affineSpan_le.mpr fun z hz => hall z hz)
    exact (Submodule.finrank_mono hle).trans hL1.le
  obtain ⟨p₂, hp₂s, hp₂not⟩ := hex2
  have hp₂ne : p₂ ≠ w := fun h => hp₂not (h ▸ left_mem_affineSpan_pair ℝ w p₁)
  have hL2 : Module.finrank ℝ (line[ℝ, w, p₂]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hp₂ne.symm)]
  have hex3 : ∃ p₃ ∈ s, p₃ ∉ line[ℝ, w, p₁] ∧ p₃ ∉ line[ℝ, w, p₂] := by
    by_contra! hall
    apply hno2
    refine ⟨line[ℝ, w, p₁], line[ℝ, w, p₂], hL1, hL2, fun z hz => ?_⟩
    by_cases h1 : z ∈ line[ℝ, w, p₁]
    · exact Or.inl h1
    · exact Or.inr (hall z hz h1)
  obtain ⟨p₃, hp₃s, hp₃not1, hp₃not2⟩ := hex3
  refine ⟨p₁, hp₁s, p₂, hp₂s, p₃, hp₃s, ?_, ?_, ?_⟩
  · exact (ay hp₁ne.symm).not.mp hp₂not
  · exact (ay hp₁ne.symm).not.mp hp₃not1
  · exact (ay hp₂ne.symm).not.mp hp₃not2

/-- The dual vertex set `V` of all pairwise intersections of dual lines `ℓ_p, ℓ_q` (`p, q ∈ s \ {w}`). -/
private noncomputable def ba (s : Finset ℝ²) (w : ℝ²) : Finset ℝ² :=
  ((s ×ˢ s).filter (fun pq => aa (pq.1 - w) (pq.2 - w) ≠ 0)).image (fun pq => a2 w pq.1 pq.2)

private lemma bb {s : Finset ℝ²} (hcol : ¬ Collinear ℝ (s : Set ℝ²))
    (hno2 : ¬ (∃ L M : AffineSubspace ℝ ℝ², Module.finrank ℝ L.direction = 1 ∧
      Module.finrank ℝ M.direction = 1 ∧ ∀ p ∈ s, p ∈ L ∨ p ∈ M))
    {w : ℝ²} (hw : w ∈ s) :
    ¬ Collinear ℝ (ba s w : Set ℝ²) := by
  obtain ⟨p₁, hp₁s, p₂, hp₂s, p₃, hp₃s, h12, h13, h23⟩ :=
    a9 hcol hno2 hw
  have hmemV : ∀ {a b : ℝ²}, a ∈ s → b ∈ s → aa (a - w) (b - w) ≠ 0 →
      a2 w a b ∈ ba s w := fun {a b} ha hb hd =>
    Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hd⟩, rfl⟩
  let X12 := a2 w p₁ p₂
  let X13 := a2 w p₁ p₃
  let X23 := a2 w p₂ p₃
  have hX12 : X12 ∈ ba s w := hmemV hp₁s hp₂s h12
  have hX13 : X13 ∈ ba s w := hmemV hp₁s hp₃s h13
  have hX23 : X23 ∈ ba s w := hmemV hp₂s hp₃s h23
  intro hVcol
  -- Case 1: all points of ba equal X12
  by_cases hall_eq : ∀ X ∈ ba s w, X = X12
  · -- Then every z ∈ s \ {w} lies on line[p₁, p₂]
    have hp₁p₂ : p₁ ≠ p₂ := fun h => h12 (h ▸ am _)
    have hp₁w : p₁ ≠ w := fun h => h12 (by rw [h, sub_self]; simp [aa])
    have hL12 : Module.finrank ℝ (line[ℝ, p₁, p₂]).direction = 1 := by
      rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hp₁p₂)]
    have hLw1 : Module.finrank ℝ (line[ℝ, w, p₁]).direction = 1 := by
      rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hp₁w.symm)]
    apply hno2
    refine ⟨line[ℝ, p₁, p₂], line[ℝ, w, p₁], hL12, hLw1, fun z hz => ?_⟩
    by_cases hzw : z = w
    · exact Or.inr (hzw ▸ left_mem_affineSpan_pair ℝ w p₁)
    · by_cases hdz1 : aa (p₁ - w) (z - w) = 0
      · exact Or.inr ((ay hp₁w.symm).mpr hdz1)
      · left
        rw [a6 h12]
        have hXz : a2 w p₁ z = a2 w p₁ p₂ := hall_eq _ (hmemV hp₁s hz hdz1)
        rw [← hXz]
        exact a4 hdz1
  · -- There exists X' ∈ ba with X' ≠ X12
    push Not at hall_eq
    obtain ⟨X', hX'V, hX'ne⟩ := hall_eq
    -- Every X ∈ ba lies on line[X12, X']
    have honM : ∀ X ∈ ba s w, X ∈ line[ℝ, X12, X'] := fun X hXV =>
      hVcol.mem_affineSpan_of_mem_of_ne hX12 hX'V hXV hX'ne.symm
    -- Show X12 = X13 = X23
    have hX13_eq : X13 = X12 := by
      by_contra hne
      -- Both X12, X13 lie on line[X12, X'] and satisfy a1 w p₁ _ = 0
      -- Hence every point of line[X12, X'] satisfies a1 w p₁ _ = 0
      have hp1_on_M : ∀ Y ∈ line[ℝ, X12, X'], a1 w p₁ Y = 0 := by
        intro Y hY
        have hM_eq : line[ℝ, X12, X'] = line[ℝ, X12, X13] :=
          (affineSpan_pair_eq_of_mem_of_mem_of_ne
            (left_mem_affineSpan_pair ℝ X12 X') (honM X13 hX13) (Ne.symm hne)).symm
        rw [hM_eq, mem_affineSpan_pair_iff_exists_lineMap_eq] at hY
        obtain ⟨t, rfl⟩ := hY
        have hsub : AffineMap.lineMap X12 X13 t = (1 - t) • X12 + t • X13 := by
          rw [AffineMap.lineMap_apply_module']; module
        dsimp [a1]
        rw [hsub, af, aj, aj]
        have e1 : ab (p₁ - w) X12 + 1 = 0 := a3 h12
        have e2 : ab (p₁ - w) X13 + 1 = 0 := a3 h13
        linear_combination (1 - t) * e1 + t * e2
      -- Since X23 ∈ line[X12, X'], a1 w p₁ X23 = 0, so X23 = X12 = X13!
      have he1 : a1 w p₁ X23 = 0 := hp1_on_M X23 (honM X23 hX23)
      have h23_12 : X23 = X12 := a5 h12 he1 (a3 h23)
      have h23_13 : X23 = X13 := a5 h13 he1 (a4 h23)
      exact hne (h23_13.symm.trans h23_12)
    have hX23_eq : X23 = X12 := by
      have hp2 : a1 w p₂ X12 = 0 := a4 h12
      have hp3 : a1 w p₃ X12 = 0 := by rw [← hX13_eq]; exact a4 h13
      exact (a5 h23 hp2 hp3).symm
    -- Now X12 lies on ℓ_{p₁}, ℓ_{p₂}, ℓ_{p₃} and X' ≠ X12 lies on M = line[X12, X'].
    -- At most one of ℓ_{p₁}, ℓ_{p₂}, ℓ_{p₃} contains X'!
    have hnot_two : ∀ {a b : ℝ²}, aa (a - w) (b - w) ≠ 0 →
        a1 w a X12 = 0 → a1 w b X12 = 0 →
        ¬ (a1 w a X' = 0 ∧ a1 w b X' = 0) := by
      rintro a b hab ha12 hb12 ⟨ha', hb'⟩
      have h1 : X12 = a2 w a b := a5 hab ha12 hb12
      have h2 : X' = a2 w a b := a5 hab ha' hb'
      exact hX'ne (h2.trans h1.symm)
    -- Therefore we can pick two of {p₁, p₂, p₃}, say q₁, q₂, with a1 w q₁ X' ≠ 0 and a1 w q₂ X' ≠ 0
    have hex_pair : ∃ q₁ ∈ s, ∃ q₂ ∈ s, aa (q₁ - w) (q₂ - w) ≠ 0 ∧
        a1 w q₁ X12 = 0 ∧ a1 w q₂ X12 = 0 ∧
        a1 w q₁ X' ≠ 0 ∧ a1 w q₂ X' ≠ 0 := by
      have e1 : a1 w p₁ X12 = 0 := a3 h12
      have e2 : a1 w p₂ X12 = 0 := a4 h12
      have e3 : a1 w p₃ X12 = 0 := hX13_eq ▸ a4 h13
      by_cases h1' : a1 w p₁ X' = 0
      · have h2' : a1 w p₂ X' ≠ 0 := fun h => hnot_two h12 e1 e2 ⟨h1', h⟩
        have h3' : a1 w p₃ X' ≠ 0 := fun h => hnot_two h13 e1 e3 ⟨h1', h⟩
        exact ⟨p₂, hp₂s, p₃, hp₃s, h23, e2, e3, h2', h3'⟩
      · by_cases h2' : a1 w p₂ X' = 0
        · have h3' : a1 w p₃ X' ≠ 0 := fun h => hnot_two h23 e2 e3 ⟨h2', h⟩
          exact ⟨p₁, hp₁s, p₃, hp₃s, h13, e1, e3, h1', h3'⟩
        · exact ⟨p₁, hp₁s, p₂, hp₂s, h12, e1, e2, h1', h2'⟩
    obtain ⟨q₁, hq₁s, q₂, hq₂s, hq12, eq1, eq2, hq1', hq2'⟩ := hex_pair
    -- Any Y ∈ line[X12, X'] with a1 w qᵢ Y = 0 must equal X12!
    have huniq_on_M : ∀ {q Y : ℝ²}, a1 w q X12 = 0 → a1 w q X' ≠ 0 →
        Y ∈ line[ℝ, X12, X'] → a1 w q Y = 0 → Y = X12 := by
      intro q Y hq0 hqne hYM hqY
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hYM
      obtain ⟨t, rfl⟩ := hYM
      have hsub : AffineMap.lineMap X12 X' t = (1 - t) • X12 + t • X' := by
        rw [AffineMap.lineMap_apply_module']; module
      dsimp [a1] at hq0 hqne hqY
      rw [hsub, af, aj, aj] at hqY
      have ht0 : t = 0 := by
        have : t * (ab (q - w) X' + 1) = 0 := by linear_combination hqY - (1 - t) * hq0
        exact (mul_eq_zero.mp this).resolve_right hqne
      simp [ht0]
    -- Hence EVERY z ∈ s \ {w} satisfies a1 w z X12 = 0!
    have hall_zero : ∀ z ∈ s, z ≠ w → a1 w z X12 = 0 := by
      intro z hzs hzw
      by_cases hd1 : aa (q₁ - w) (z - w) = 0
      · have hd2 : aa (q₂ - w) (z - w) ≠ 0 := by
          have hq1w : q₁ - w ≠ 0 := fun h => hq12 (by rw [h]; simp [aa])
          obtain ⟨t, ht⟩ := ax hq1w hd1
          have ht0 : t ≠ 0 := fun h => hzw (sub_eq_zero.mp (by rw [ht, h, zero_smul]))
          rw [ht, aq, al]
          exact mul_ne_zero ht0 (neg_ne_zero.mpr hq12)
        have hY : a2 w q₂ z = X12 :=
          huniq_on_M eq2 hq2' (honM _ (hmemV hq₂s hzs hd2)) (a3 hd2)
        rw [← hY]; exact a4 hd2
      · have hY : a2 w q₁ z = X12 :=
          huniq_on_M eq1 hq1' (honM _ (hmemV hq₁s hzs hd1)) (a3 hd1)
        rw [← hY]; exact a4 hd1
    -- Contradiction: X' ∈ ba must equal X12!
    obtain ⟨⟨a, b⟩, habf, rfl⟩ := Finset.mem_image.mp hX'V
    obtain ⟨habp, hdet_ab⟩ := Finset.mem_filter.mp habf
    obtain ⟨has, hbs⟩ := Finset.mem_product.mp habp
    have haw : a ≠ w := fun h => hdet_ab (by rw [h, sub_self]; simp [aa])
    have hbw : b ≠ w := fun h => hdet_ab (by rw [h, sub_self]; simp [aa])
    exact hX'ne (a5 hdet_ab (hall_zero a has haw) (hall_zero b hbs hbw)).symm

/-- Given a strictly exposed vertex `X ∈ ba s w` with supporting normal `h`,
the normalized ray direction `r_z` along `ℓ_z` has `ab (z - w) r_z = 0` and `ab h r_z = 1`. -/
private noncomputable def bc (w h z : ℝ²) : ℝ² :=
  (1 / (-aa h (z - w))) • ac (z - w)

private lemma bd {w h z : ℝ²} :
    ab (z - w) (bc w h z) = 0 := by
  rw [bc, aj, av, mul_zero]

private lemma be {w h z : ℝ²} (hdet : aa h (z - w) ≠ 0) :
    ab h (bc w h z) = 1 := by
  rw [bc, aj, au]
  field_simp [hdet]

/-- Slope coordinate of `bc w h z` along `ac h`. -/
private noncomputable def bf (w h z : ℝ²) : ℝ :=
  ab (ac h) (bc w h z) / ab h h

private lemma bg {w h a b : ℝ²} (hh : h ≠ 0)
    (ha : aa h (a - w) ≠ 0) (hb : aa h (b - w) ≠ 0) :
    bc w h a - bc w h b = (bf w h a - bf w h b) • ac h := by
  have ha' := a0 hh (bc w h a) (be ha)
  have hb' := a0 hh (bc w h b) (be hb)
  dsimp [bf]
  conv_lhs => rw [ha', hb']
  module

private lemma bh {w h a b : ℝ²} (hh : h ≠ 0)
    (ha : aa h (a - w) ≠ 0) (hb : aa h (b - w) ≠ 0) :
    ab (b - w) (bc w h a) = (bf w h a - bf w h b) * ab (b - w) (ac h) := by
  have hsub := bg hh ha hb
  have : bc w h a = (bf w h a - bf w h b) • ac h + bc w h b :=
    eq_add_of_sub_eq hsub
  rw [this, af, bd, add_zero, aj]

private lemma bi {w h X a b : ℝ²} (hh : h ≠ 0)
    (ha : aa h (a - w) ≠ 0) (hb : aa h (b - w) ≠ 0)
    (haX : a1 w a X = 0) (hbX : a1 w b X = 0) (hab : a ≠ b) :
    bf w h a ≠ bf w h b := by
  intro heq
  have hreq : bc w h a = bc w h b := by
    have := bg hh ha hb
    rw [heq, sub_self, zero_smul] at this
    exact sub_eq_zero.mp this
  have hdot : ab (a - w) (bc w h b) = 0 := hreq ▸ bd
  rw [bc, aj, au] at hdot
  have hdet0 : aa (a - w) (b - w) = 0 := by
    have := (mul_eq_zero.mp hdot).resolve_left (by simp [hb])
    linarith
  have haw : a - w ≠ 0 := fun h0 => ha (by rw [h0]; simp [aa])
  obtain ⟨t, ht⟩ := ax haw hdet0
  dsimp [a1] at haX hbX
  rw [ht, ai] at hbX
  have haX' : ab (a - w) X = -1 := by linarith
  rw [haX'] at hbX
  have ht1 : t = 1 := by linarith
  rw [ht1, one_smul] at ht
  exact hab (sub_left_inj.mp ht.symm)

/-- Claim A: At a strictly exposed vertex `X` with supporting normal `h`, if three distinct points
`p₁, p₂, p₃ ∈ s \ {w}` pass through `X` with `bf p₁ < bf p₂ < bf p₃`, then
`p₂` has NO parallel partner in `s \ {w}` (i.e., `line[w, p₂]` is an ordinary line of `s`). -/
private lemma bj {s : Finset ℝ²} {w X h p₁ p₂ p₃ : ℝ²}
    (hh : h ≠ 0)
    (hmax : ∀ Y ∈ ba s w, Y ≠ X → ab h Y < ab h X)
    (hdet : ∀ z ∈ s, z ≠ w → aa h (z - w) ≠ 0)
    (hp₁ : p₁ ∈ s) (hp₁w : p₁ ≠ w) (hp₂ : p₂ ∈ s) (hp₂w : p₂ ≠ w) (hp₃ : p₃ ∈ s) (hp₃w : p₃ ≠ w)
    (hX₁ : a1 w p₁ X = 0) (hX₂ : a1 w p₂ X = 0) (hX₃ : a1 w p₃ X = 0)
    (hs12 : bf w h p₁ < bf w h p₂) (hs23 : bf w h p₂ < bf w h p₃) :
    ∀ z ∈ s, z ≠ w → z ≠ p₂ → aa (p₂ - w) (z - w) ≠ 0 := by
  intro z hzs hzw hzp2 hpar
  obtain ⟨lam, hlam⟩ := ax (sub_ne_zero.mpr hp₂w) hpar
  have hlam0 : lam ≠ 0 := fun h0 => hzw (sub_eq_zero.mp (by rw [hlam, h0, zero_smul]))
  have hlam1 : lam ≠ 1 := fun h1 => hzp2 (sub_left_inj.mp (by rw [hlam, h1, one_smul]))
  have hd1 := hdet p₁ hp₁ hp₁w
  have hd2 := hdet p₂ hp₂ hp₂w
  have hd3 := hdet p₃ hp₃ hp₃w
  have hdp2_perp : ab (p₂ - w) (ac h) ≠ 0 := by
    rw [au, al, neg_neg]; exact hd2
  have hg1 : ab (p₂ - w) (bc w h p₁) = (bf w h p₁ - bf w h p₂) * ab (p₂ - w) (ac h) :=
    bh hh hd1 hd2
  have hg3 : ab (p₂ - w) (bc w h p₃) = (bf w h p₃ - bf w h p₂) * ab (p₂ - w) (ac h) :=
    bh hh hd3 hd2
  have hprod_neg : ab (p₂ - w) (bc w h p₁) * ab (p₂ - w) (bc w h p₃) < 0 := by
    rw [hg1, hg3]
    have hsq : 0 < ab (p₂ - w) (ac h) ^ 2 := sq_pos_of_ne_zero hdp2_perp
    have hss : (bf w h p₁ - bf w h p₂) * (bf w h p₃ - bf w h p₂) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have heq : (bf w h p₁ - bf w h p₂) * ab (p₂ - w) (ac h) *
        ((bf w h p₃ - bf w h p₂) * ab (p₂ - w) (ac h)) =
        ((bf w h p₁ - bf w h p₂) * (bf w h p₃ - bf w h p₂)) *
        ab (p₂ - w) (ac h) ^ 2 := by ring
    rw [heq]
    exact mul_neg_of_neg_of_pos hss hsq
  have h1m : 1 - 1 / lam ≠ 0 := by
    intro h0; apply hlam1; field_simp [hlam0] at h0; linarith
  -- Helper: if t > 0 solves a1 w z (X + t • bc w h p) = 0, contradiction with hmax
  have kill : ∀ p : ℝ², p ∈ s → p ≠ w → a1 w p X = 0 →
      aa (p₂ - w) (p - w) ≠ 0 →
      0 < (1 - 1 / lam) / ab (p₂ - w) (bc w h p) → False := by
    intro p hps hpw hXp hdet_p2p htpos
    set t := (1 - 1 / lam) / ab (p₂ - w) (bc w h p)
    have hdp_ne : ab (p₂ - w) (bc w h p) ≠ 0 := by
      intro h0; simp [t, h0] at htpos
    have hdet_zp : aa (z - w) (p - w) ≠ 0 := by
      rw [hlam, ap]; exact mul_ne_zero hlam0 hdet_p2p
    let Y := X + t • bc w h p
    have hYp : a1 w p Y = 0 := by
      dsimp [a1, Y]; rw [af, aj, bd, mul_zero, add_zero]
      exact hXp
    have hYz : a1 w z Y = 0 := by
      dsimp [a1, Y]
      rw [hlam, ai, af, aj]
      have hX2' : ab (p₂ - w) X = -1 := by dsimp [a1] at hX₂; linarith
      rw [hX2']
      dsimp [t]
      field_simp [hlam0, hdp_ne]; ring
    have hY_eq : Y = a2 w z p := a5 hdet_zp hYz hYp
    have hYV : Y ∈ ba s w := by
      rw [hY_eq]
      exact Finset.mem_image.mpr ⟨(z, p), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hzs, hps⟩, hdet_zp⟩, rfl⟩
    have hdotY : ab h Y = ab h X + t := by
      dsimp [Y]; rw [af, aj, be (hdet p hps hpw), mul_one]
    have hYne : Y ≠ X := fun h => by rw [h] at hdotY; linarith
    have hlt := hmax Y hYV hYne
    linarith
  have hdet_p2p1 : aa (p₂ - w) (p₁ - w) ≠ 0 := by
    intro h0
    have hdot : ab (p₂ - w) (bc w h p₁) = 0 := by
      rw [bc, aj, au, h0, neg_zero, mul_zero]
    rw [hdot] at hprod_neg; linarith
  have hdet_p2p3 : aa (p₂ - w) (p₃ - w) ≠ 0 := by
    intro h0
    have hdot : ab (p₂ - w) (bc w h p₃) = 0 := by
      rw [bc, aj, au, h0, neg_zero, mul_zero]
    rw [hdot] at hprod_neg; linarith
  by_cases ht1 : 0 < (1 - 1 / lam) / ab (p₂ - w) (bc w h p₁)
  · exact kill p₁ hp₁ hp₁w hX₁ hdet_p2p1 ht1
  · have ht3 : 0 < (1 - 1 / lam) / ab (p₂ - w) (bc w h p₃) := by
      have h1ne : ab (p₂ - w) (bc w h p₁) ≠ 0 := by intro h0; rw [h0, zero_mul] at hprod_neg; linarith
      have h3ne : ab (p₂ - w) (bc w h p₃) ≠ 0 := by intro h0; rw [h0, mul_zero] at hprod_neg; linarith
      have hdiv_prod : ((1 - 1 / lam) / ab (p₂ - w) (bc w h p₁)) *
          ((1 - 1 / lam) / ab (p₂ - w) (bc w h p₃)) < 0 := by
        rw [div_mul_div_comm]
        exact div_neg_of_pos_of_neg (mul_self_pos.mpr h1m) hprod_neg
      have hne0 : (1 - 1 / lam) / ab (p₂ - w) (bc w h p₁) ≠ 0 := div_ne_zero h1m h1ne
      have hlt0 : (1 - 1 / lam) / ab (p₂ - w) (bc w h p₁) < 0 := lt_of_le_of_ne (not_lt.mp ht1) hne0
      nlinarith
    exact kill p₃ hp₃ hp₃w hX₃ hdet_p2p3 ht3

/-- An ordinary strictly exposed vertex `X ∈ ba s w` yields an ordinary line of `s`
attached to `w`. -/
private lemma bk {s : Finset ℝ²} {w X h : ℝ²}
    (hh : h ≠ 0)
    (hXV : X ∈ ba s w)
    (hmax : ∀ Y ∈ ba s w, Y ≠ X → ab h Y < ab h X)
    (hdet : ∀ z ∈ s, z ≠ w → aa h (z - w) ≠ 0)
    (hord : (s.filter (fun z => a1 w z X = 0)).card ≤ 2) :
    ∃ L ∈ ordinaryLines s,
      (∀ z ∈ s, z ∈ L ↔ a1 w z X = 0) ∧
      (∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ p ∈ L ∧ q ∈ L ∧ w ∉ L ∧
        ∃ ε δ : ℝ, ε ^ 2 = 1 ∧ δ ^ 2 = 1 ∧
          ∀ z ∈ s, ∃ a b c : ℝ,
            (![z 0, z 1, 1] : Fin 3 → ℝ) =
              a • (![p 0, p 1, 1] : Fin 3 → ℝ) +
              b • (ε • (![q 0, q 1, 1] : Fin 3 → ℝ)) +
              c • (δ • (![w 0, w 1, 1] : Fin 3 → ℝ)) ∧
            ((0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) ∨ (a ≤ 0 ∧ b ≤ 0 ∧ c ≤ 0))) := by
  obtain ⟨⟨p, q⟩, hpqf, rfl⟩ := Finset.mem_image.mp hXV
  obtain ⟨hpqp, hdet_pq⟩ := Finset.mem_filter.mp hpqf
  obtain ⟨hps, hqs⟩ := Finset.mem_product.mp hpqp
  have hpw : p ≠ w := fun h0 => hdet_pq (by rw [h0, sub_self]; simp [aa])
  have hqw : q ≠ w := fun h0 => hdet_pq (by rw [h0, sub_self]; simp [aa])
  have hpq : p ≠ q := fun h0 => hdet_pq (h0 ▸ am _)
  set X := a2 w p q
  let L := line[ℝ, p, q]
  have hmemL : ∀ z ∈ s, z ∈ L ↔ a1 w z X = 0 := fun z _ => a6 hdet_pq
  have hL_ord : L ∈ ordinaryLines s := by
    rw [mem_ordinaryLines]
    refine ⟨⟨p, hps, q, hqs, hpq, rfl⟩, ?_⟩
    have hfilt : s.filter (fun z => z ∈ L) = s.filter (fun z => a1 w z X = 0) :=
      Finset.filter_congr fun z hz => hmemL z hz
    rw [hfilt]
    have hsub : ({p, q} : Finset ℝ²) ⊆ s.filter (fun z => a1 w z X = 0) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hps, a3 hdet_pq⟩
      · exact Finset.mem_filter.mpr ⟨hqs, a4 hdet_pq⟩
    have hge : 2 ≤ (s.filter (fun z => a1 w z X = 0)).card := by
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hpq] at hle
      exact hle
    omega
  -- Now construct ε, δ ∈ {±1} for the attachment certificate!
  have hdp := hdet p hps hpw
  have hdq := hdet q hqs hqw
  have hα_ne : ab (p - w) (bc w h q) ≠ 0 := by
    rw [bc, aj, au]
    exact mul_ne_zero (by simp [hdq]) (neg_ne_zero.mpr hdet_pq)
  have hβ_ne : ab (q - w) (bc w h p) ≠ 0 := by
    rw [bc, aj, au]
    refine mul_ne_zero (by simp [hdp]) (neg_ne_zero.mpr ?_)
    rw [al]; exact neg_ne_zero.mpr hdet_pq
  let εp : ℝ := if 0 < ab (p - w) (bc w h q) then 1 else -1
  let εq : ℝ := if 0 < ab (q - w) (bc w h p) then 1 else -1
  have hεp_sq : εp ^ 2 = 1 := by dsimp [εp]; split_ifs <;> norm_num
  have hεq_sq : εq ^ 2 = 1 := by dsimp [εq]; split_ifs <;> norm_num
  have hα_pos : 0 < εp * ab (p - w) (bc w h q) := by
    dsimp [εp]; split_ifs with h1
    · linarith
    · have := lt_of_le_of_ne (not_lt.mp h1) hα_ne; linarith
  have hβ_pos : 0 < εq * ab (q - w) (bc w h p) := by
    dsimp [εq]; split_ifs with h1
    · linarith
    · have := lt_of_le_of_ne (not_lt.mp h1) hβ_ne; linarith
  refine ⟨L, hL_ord, hmemL, p, hps, q, hqs, hpq, left_mem_affineSpan_pair ℝ p q,
    right_mem_affineSpan_pair ℝ p q, a7 hdet_pq,
    εp * εq, εp, by rw [mul_pow, hεp_sq, hεq_sq, one_mul], hεp_sq, fun z hzs => ?_⟩
  by_cases hzw : z = w
  · subst hzw
    refine ⟨0, 0, εp, ?_, ?_⟩
    · have hsq : εp * εp = 1 := by nlinarith [hεp_sq]
      ext i; fin_cases i <;> simp [← mul_assoc, hsq]
    · dsimp [εp]; split_ifs <;> [exact Or.inl (by norm_num); exact Or.inr (by norm_num)]
  by_cases hzp : z = p
  · subst hzp
    exact ⟨1, 0, 0, by ext i; fin_cases i <;> simp, Or.inl (by norm_num)⟩
  by_cases hzq : z = q
  · subst hzq
    refine ⟨0, εp * εq, 0, ?_, ?_⟩
    · ext i
      have hsq : (εp * εq) * (εp * εq) = 1 := by nlinarith [hεp_sq, hεq_sq]
      fin_cases i <;> simp [← mul_assoc, hsq]
    · dsimp [εp, εq]; split_ifs <;> [exact Or.inl (by norm_num); exact Or.inr (by norm_num);
        exact Or.inr (by norm_num); exact Or.inl (by norm_num)]
  -- General z ∉ {w, p, q}: a1 w z X ≠ 0!
  have hzX_ne : a1 w z X ≠ 0 := by
    intro h0
    have hsub : ({p, q, z} : Finset ℝ²) ⊆ s.filter (fun u => a1 w u X = 0) := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hps, a3 hdet_pq⟩
      · exact Finset.mem_filter.mpr ⟨hqs, a4 hdet_pq⟩
      · exact Finset.mem_filter.mpr ⟨hzs, h0⟩
    have h3 : ({p, q, z} : Finset ℝ²).card = 3 :=
      Finset.card_eq_three.mpr ⟨p, q, z, hpq, Ne.symm hzp, Ne.symm hzq, rfl⟩
    have := Finset.card_le_card hsub
    omega
  -- Key sign lemma: a1 w z X and ab (z - w) (bc w h r) cannot have opposite strict signs!
  have same_sign_ray : ∀ r : ℝ², r ∈ s → r ≠ w → a1 w r X = 0 →
      0 ≤ a1 w z X * ab (z - w) (bc w h r) := by
    intro r hrs hrw hXr
    by_contra hneg
    push Not at hneg
    have hg_ne : ab (z - w) (bc w h r) ≠ 0 := fun h0 => by rw [h0, mul_zero] at hneg; linarith
    have hdet_zr : aa (z - w) (r - w) ≠ 0 := by
      intro h0
      rw [bc, aj, au, h0, neg_zero, mul_zero] at hg_ne
      exact hg_ne rfl
    set t := -a1 w z X / ab (z - w) (bc w h r)
    have ht_pos : 0 < t := by
      dsimp [t]
      rw [div_pos_iff]
      rcases lt_or_gt_of_ne hzX_ne with h1 | h1
      · left; exact ⟨by linarith, by nlinarith⟩
      · right; exact ⟨by linarith, by nlinarith⟩
    let Y := X + t • bc w h r
    have hYr : a1 w r Y = 0 := by
      dsimp [a1, Y]; rw [af, aj, bd, mul_zero, add_zero]
      exact hXr
    have hYz : a1 w z Y = 0 := by
      dsimp [a1, Y]; rw [af, aj]
      dsimp [t, a1]; field_simp [hg_ne]; ring
    have hY_eq : Y = a2 w z r := a5 hdet_zr hYz hYr
    have hYV : Y ∈ ba s w := by
      rw [hY_eq]
      exact Finset.mem_image.mpr ⟨(z, r), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hzs, hrs⟩, hdet_zr⟩, rfl⟩
    have hdotY : ab h Y = ab h X + t := by
      dsimp [Y]; rw [af, aj, be (hdet r hrs hrw), mul_one]
    have hYne : Y ≠ X := fun h => by rw [h] at hdotY; linarith
    linarith [hmax Y hYV hYne]
  have hsp : 0 ≤ a1 w z X * ab (z - w) (bc w h p) :=
    same_sign_ray p hps hpw (a3 hdet_pq)
  have hsq : 0 ≤ a1 w z X * ab (z - w) (bc w h q) :=
    same_sign_ray q hqs hqw (a4 hdet_pq)
  -- Express z - w = a • (p - w) + (b * (εp * εq)) • (q - w)
  obtain ⟨a₀, b₀, hab⟩ := az hdet_pq (z - w)
  let a := a₀
  let b := b₀ * (εp * εq)
  let c := εp * a1 w z X
  have hb_eq : b * (εp * εq) = b₀ := by
    dsimp [b]
    calc b₀ * (εp * εq) * (εp * εq) = b₀ * (εp ^ 2 * εq ^ 2) := by ring
      _ = b₀ := by rw [hεp_sq, hεq_sq]; ring
  have hce : c * εp = a1 w z X := by
    dsimp [c]
    calc εp * a1 w z X * εp = εp ^ 2 * a1 w z X := by ring
      _ = a1 w z X := by rw [hεp_sq, one_mul]
  have ha_dot : ab (z - w) (bc w h q) = a * ab (p - w) (bc w h q) := by
    rw [hab, ae, ai, ai, bd, mul_zero, add_zero]
  have hb_dot : ab (z - w) (bc w h p) = b₀ * ab (q - w) (bc w h p) := by
    rw [hab, ae, ai, ai, bd, mul_zero, zero_add]
  have hsum1 : a + b * (εp * εq) + c * εp = 1 := by
    rw [hb_eq, hce]
    dsimp [a1]
    rw [hab, ae, ai, ai]
    have ep : ab (p - w) X = -1 := by
      have h := a3 hdet_pq; dsimp [a1] at h; linarith
    have eq : ab (q - w) X = -1 := by
      have h := a4 hdet_pq; dsimp [a1] at h; linarith
    change a₀ + b₀ + (a₀ * ab (p - w) X + b₀ * ab (q - w) X + 1) = 1
    rw [ep, eq]; ring
  have hs0 : a₀ + b₀ + c * εp = 1 := by rw [← hb_eq]; exact hsum1
  refine ⟨a, b, c, ?_, ?_⟩
  · ext i
    have h0 := congrArg (fun v : ℝ² => v.ofLp 0) hab
    have h1 := congrArg (fun v : ℝ² => v.ofLp 1) hab
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
    fin_cases i
    · change z.ofLp 0 = a₀ * p.ofLp 0 + b * (εp * εq * q.ofLp 0) + c * (εp * w.ofLp 0)
      have hb0 : b * (εp * εq * q.ofLp 0) = b₀ * q.ofLp 0 := by rw [← mul_assoc, hb_eq]
      rw [hb0]
      linear_combination h0 - w.ofLp 0 * hs0
    · change z.ofLp 1 = a₀ * p.ofLp 1 + b * (εp * εq * q.ofLp 1) + c * (εp * w.ofLp 1)
      have hb1 : b * (εp * εq * q.ofLp 1) = b₀ * q.ofLp 1 := by rw [← mul_assoc, hb_eq]
      rw [hb1]
      linear_combination h1 - w.ofLp 1 * hs0
    · change (1 : ℝ) = a * 1 + b * (εp * εq * 1) + c * (εp * 1)
      linarith [hsum1]
  · -- Check all three of a, b, c have the same sign as c = εp * a1 w z X!
    have hca : 0 ≤ c * a := by
      have h1 : (c * a) * (εp * ab (p - w) (bc w h q)) =
          a1 w z X * ab (z - w) (bc w h q) := by
        rw [ha_dot]; dsimp [c]
        calc εp * a1 w z X * a * (εp * ab (p - w) (bc w h q))
            = εp ^ 2 * (a1 w z X * (a * ab (p - w) (bc w h q))) := by ring
          _ = a1 w z X * (a * ab (p - w) (bc w h q)) := by rw [hεp_sq, one_mul]
      nlinarith
    have hcb : 0 ≤ c * b := by
      have h1 : (c * b) * (εq * ab (q - w) (bc w h p)) =
          a1 w z X * ab (z - w) (bc w h p) := by
        rw [hb_dot]; dsimp [c, b]
        calc εp * a1 w z X * (b₀ * (εp * εq)) * (εq * ab (q - w) (bc w h p))
            = (εp ^ 2) * (εq ^ 2) * (a1 w z X * (b₀ * ab (q - w) (bc w h p))) := by ring
          _ = a1 w z X * (b₀ * ab (q - w) (bc w h p)) := by rw [hεp_sq, hεq_sq]; ring
      nlinarith
    have hc_ne : c ≠ 0 := by
      dsimp [c]; exact mul_ne_zero (by dsimp [εp]; split_ifs <;> norm_num) hzX_ne
    rcases lt_or_gt_of_ne hc_ne with hcneg | hcpos
    · right; exact ⟨by nlinarith, by nlinarith, hcneg.le⟩
    · left; exact ⟨by nlinarith, by nlinarith, hcpos.le⟩

/-- Distinct dual vertices give distinct ordinary lines (when each characterizes its line). -/
private lemma bl {s : Finset ℝ²} {w X₁ X₂ : ℝ²}
    {L₁ L₂ : AffineSubspace ℝ ℝ²}
    (hX₁ : X₁ ∈ ba s w) (hX₂ : X₂ ∈ ba s w) (hne : X₁ ≠ X₂)
    (h1 : ∀ z ∈ s, z ∈ L₁ ↔ a1 w z X₁ = 0)
    (h2 : ∀ z ∈ s, z ∈ L₂ ↔ a1 w z X₂ = 0) : L₁ ≠ L₂ := by
  intro heq
  obtain ⟨⟨p, q⟩, hpqf, rfl⟩ := Finset.mem_image.mp hX₁
  obtain ⟨hpqp, hdet⟩ := Finset.mem_filter.mp hpqf
  obtain ⟨hps, hqs⟩ := Finset.mem_product.mp hpqp
  have hp2 : a1 w p X₂ = 0 := (h2 p hps).mp (heq ▸ (h1 p hps).mpr (a3 hdet))
  have hq2 : a1 w q X₂ = 0 := (h2 q hqs).mp (heq ▸ (h1 q hqs).mpr (a4 hdet))
  exact hne (a5 hdet hp2 hq2).symm

/-- If a strictly exposed vertex `X` has ≥ 3 incident dual lines, there are 3 with strictly ordered slopes. -/
private lemma bm {s : Finset ℝ²} {w X h : ℝ²}
    (hh : h ≠ 0)
    (hdet : ∀ z ∈ s, z ≠ w → aa h (z - w) ≠ 0)
    (hgt : 2 < (s.filter (fun z => a1 w z X = 0)).card) :
    ∃ p₁ ∈ s, ∃ p₂ ∈ s, ∃ p₃ ∈ s,
      p₁ ≠ w ∧ p₂ ≠ w ∧ p₃ ≠ w ∧
      a1 w p₁ X = 0 ∧ a1 w p₂ X = 0 ∧ a1 w p₃ X = 0 ∧
      bf w h p₁ < bf w h p₂ ∧ bf w h p₂ < bf w h p₃ := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hgt
  obtain ⟨has, haX⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbs, hbX⟩ := Finset.mem_filter.mp hb
  obtain ⟨hcs, hcX⟩ := Finset.mem_filter.mp hc
  have haw : a ≠ w := fun h0 => by rw [h0] at haX; simp [a1, ab] at haX
  have hbw : b ≠ w := fun h0 => by rw [h0] at hbX; simp [a1, ab] at hbX
  have hcw : c ≠ w := fun h0 => by rw [h0] at hcX; simp [a1, ab] at hcX
  have sab : bf w h a ≠ bf w h b :=
    bi hh (hdet a has haw) (hdet b hbs hbw) haX hbX hab
  have sac : bf w h a ≠ bf w h c :=
    bi hh (hdet a has haw) (hdet c hcs hcw) haX hcX hac
  have sbc : bf w h b ≠ bf w h c :=
    bi hh (hdet b hbs hbw) (hdet c hcs hcw) hbX hcX hbc
  rcases lt_or_gt_of_ne sab with h1 | h1 <;>
  rcases lt_or_gt_of_ne sac with h2 | h2 <;>
  rcases lt_or_gt_of_ne sbc with h3 | h3
  · exact ⟨a, has, b, hbs, c, hcs, haw, hbw, hcw, haX, hbX, hcX, h1, h3⟩
  · exact ⟨a, has, c, hcs, b, hbs, haw, hcw, hbw, haX, hcX, hbX, h2, h3⟩
  · linarith
  · exact ⟨c, hcs, a, has, b, hbs, hcw, haw, hbw, hcX, haX, hbX, h2, h1⟩
  · exact ⟨b, hbs, a, has, c, hcs, hbw, haw, hcw, hbX, haX, hcX, h1, h2⟩
  · linarith
  · exact ⟨b, hbs, c, hcs, a, has, hbw, hcw, haw, hbX, hcX, haX, h3, h2⟩
  · exact ⟨c, hcs, b, hbs, a, has, hcw, hbw, haw, hcX, hbX, haX, h3, h1⟩

/-- If `z ∈ s \ {w}` has NO parallel partner in `s \ {w}`, then `line[w, z]` is an ordinary line through `w`. -/
private lemma bn {s : Finset ℝ²} {w z : ℝ²}
    (hw : w ∈ s) (hz : z ∈ s) (hzw : z ≠ w)
    (hno : ∀ u ∈ s, u ≠ w → u ≠ z → aa (z - w) (u - w) ≠ 0) :
    line[ℝ, w, z] ∈ ordinaryLines s ∧ w ∈ line[ℝ, w, z] := by
  refine ⟨?_, left_mem_affineSpan_pair ℝ w z⟩
  rw [mem_ordinaryLines]
  refine ⟨⟨w, hw, z, hz, hzw.symm, rfl⟩, ?_⟩
  have heq : s.filter (fun u => u ∈ line[ℝ, w, z]) = {w, z} := by
    ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hus, huL⟩
      by_cases huw : u = w
      · exact Or.inl huw
      · by_cases huz : u = z
        · exact Or.inr huz
        · exfalso; exact hno u hus huw huz ((ay hzw.symm).mp huL)
    · rintro (hu | hu)
      · rw [hu]; exact ⟨hw, left_mem_affineSpan_pair ℝ w z⟩
      · rw [hu]; exact ⟨hz, right_mem_affineSpan_pair ℝ w z⟩
  rw [heq, Finset.card_pair hzw.symm]

/-- Existence of three distinct strictly exposed vertices of any non-collinear finite set `V`. -/
private lemma bo (s V : Finset ℝ²) (w : ℝ²)
    (hVcol : ¬ Collinear ℝ (V : Set ℝ²)) :
    ∃ (X₁ X₂ X₃ : ℝ²), X₁ ∈ V ∧ X₂ ∈ V ∧ X₃ ∈ V ∧ X₁ ≠ X₂ ∧ X₁ ≠ X₃ ∧ X₂ ≠ X₃ ∧
      (∃ h₁ : ℝ², h₁ ≠ 0 ∧ (∀ Y ∈ V, Y ≠ X₁ → ab h₁ Y < ab h₁ X₁) ∧
        (∀ z ∈ s, z ≠ w → aa h₁ (z - w) ≠ 0)) ∧
      (∃ h₂ : ℝ², h₂ ≠ 0 ∧ (∀ Y ∈ V, Y ≠ X₂ → ab h₂ Y < ab h₂ X₂) ∧
        (∀ z ∈ s, z ≠ w → aa h₂ (z - w) ≠ 0)) ∧
      (∃ h₃ : ℝ², h₃ ≠ 0 ∧ (∀ Y ∈ V, Y ≠ X₃ → ab h₃ Y < ab h₃ X₃) ∧
        (∀ z ∈ s, z ≠ w → aa h₃ (z - w) ≠ 0)) := by
  have hVne : V.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hVcol (by simp [h, collinear_empty])
  let e₀ : ℝ² := !₂[1, 0]
  have he₀ : e₀ ≠ 0 := by intro h; have := congrArg (fun x : ℝ² => x.ofLp 0) h; norm_num [e₀] at this
  obtain ⟨X₁, hX₁V, h₁, hh₁, hmax₁, hdet₁, hle₁⟩ := a8 s V w hVne e₀ he₀
  obtain ⟨X₂, hX₂V, h₂, hh₂, hmax₂, hdet₂, hle₂⟩ :=
    a8 s V w hVne (-e₀) (neg_ne_zero.mpr he₀)
  have hX₁₂ : X₁ ≠ X₂ := by
    intro heq; subst heq
    -- Every Y ∈ V has ab e₀ Y = ab e₀ X₁, so V lies on a vertical line (collinear!)
    apply hVcol
    have hall : ∀ Y ∈ V, Y.ofLp 0 = X₁.ofLp 0 := fun Y hY => by
      have h1 := hle₁ Y hY
      have h2 := hle₂ Y hY
      simp only [ab, e₀, PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
      linarith
    have hsub : (V : Set ℝ²) ⊆ line[ℝ, X₁, X₁ + !₂[0, 1]] := by
      intro Y hY
      change Y ∈ line[ℝ, X₁, X₁ + !₂[0, 1]]
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨Y.ofLp 1 - X₁.ofLp 1, ?_⟩
      ext i; rw [AffineMap.lineMap_apply_module']
      match i with
      | 0 => simp [hall Y hY]
      | 1 => simp
    rw [collinear_iff_finrank_le_one]
    have hdir : Module.finrank ℝ (line[ℝ, X₁, X₁ + !₂[(0 : ℝ), 1]]).direction = 1 := by
      rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton]
      intro h0
      have := congrArg (fun x : ℝ² => x.ofLp 1) h0
      simp at this
    exact (Submodule.finrank_mono (by rw [← direction_affineSpan]; exact AffineSubspace.direction_le (affineSpan_le.mpr hsub))).trans hdir.le
  let n₁₂ := ac (X₂ - X₁)
  have hn₁₂ : n₁₂ ≠ 0 := aw (sub_ne_zero.mpr hX₁₂.symm)
  have h12_eq : ab n₁₂ X₁ = ab n₁₂ X₂ := by
    have : ab n₁₂ (X₂ - X₁) = 0 := by rw [ad, av]
    rw [ah] at this; linarith
  have hex_off : ∃ Y ∈ V, ab n₁₂ Y ≠ ab n₁₂ X₁ := by
    by_contra! hall
    apply hVcol
    have hsub : (V : Set ℝ²) ⊆ line[ℝ, X₁, X₂] := by
      intro Y hY
      change Y ∈ line[ℝ, X₁, X₂]
      rw [ay hX₁₂]
      have h0 : ab n₁₂ (Y - X₁) = 0 := by rw [ah, hall Y hY, sub_self]
      rw [← ar]; exact h0
    rw [collinear_iff_finrank_le_one]
    have hdir : Module.finrank ℝ (line[ℝ, X₁, X₂]).direction = 1 := by
      rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hX₁₂)]
    exact (Submodule.finrank_mono (by rw [← direction_affineSpan]; exact AffineSubspace.direction_le (affineSpan_le.mpr hsub))).trans hdir.le
  obtain ⟨Y₀, hY₀V, hY₀ne⟩ := hex_off
  rcases lt_or_gt_of_ne hY₀ne with hlt | hgt
  · obtain ⟨X₃, hX₃V, h₃, hh₃, hmax₃, hdet₃, hle₃⟩ :=
      a8 s V w hVne (-n₁₂) (neg_ne_zero.mpr hn₁₂)
    have hlt3 : ab n₁₂ X₃ < ab n₁₂ X₁ := by
      have := hle₃ Y₀ hY₀V
      simp only [ab, PiLp.neg_apply] at this hlt ⊢; linarith
    exact ⟨X₁, X₂, X₃, hX₁V, hX₂V, hX₃V, hX₁₂,
      fun h => by rw [h] at hlt3; linarith,
      fun h => by rw [← h, ← h12_eq] at hlt3; linarith,
      ⟨h₁, hh₁, hmax₁, hdet₁⟩, ⟨h₂, hh₂, hmax₂, hdet₂⟩, ⟨h₃, hh₃, hmax₃, hdet₃⟩⟩
  · obtain ⟨X₃, hX₃V, h₃, hh₃, hmax₃, hdet₃, hle₃⟩ :=
      a8 s V w hVne n₁₂ hn₁₂
    have hgt3 : ab n₁₂ X₁ < ab n₁₂ X₃ := lt_of_lt_of_le hgt (hle₃ Y₀ hY₀V)
    exact ⟨X₁, X₂, X₃, hX₁V, hX₂V, hX₃V, hX₁₂,
      fun h => by rw [h] at hgt3; linarith,
      fun h => by rw [← h, ← h12_eq] at hgt3; linarith,
      ⟨h₁, hh₁, hmax₁, hdet₁⟩, ⟨h₂, hh₂, hmax₂, hdet₂⟩, ⟨h₃, hh₃, hmax₃, hdet₃⟩⟩

theorem bp :
    ∀ (s : Finset ℝ²), 8 ≤ s.card → ¬ Collinear ℝ (s : Set ℝ²) →
    ¬ (∃ L M : AffineSubspace ℝ ℝ², Module.finrank ℝ L.direction = 1 ∧
      Module.finrank ℝ M.direction = 1 ∧ ∀ p ∈ s, p ∈ L ∨ p ∈ M) →
    let O := ordinaryLines s
    let d := fun p : ℝ² => (O.filter (fun L => p ∈ L)).card
    let v := fun p : ℝ² => (![p 0, p 1, 1] : Fin 3 → ℝ)
    let attached := fun (w : ℝ²) (L : AffineSubspace ℝ ℝ²) =>
      ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ p ∈ L ∧ q ∈ L ∧ w ∉ L ∧
        ∃ ε δ : ℝ, ε ^ 2 = 1 ∧ δ ^ 2 = 1 ∧
          ∀ z ∈ s, ∃ a b c : ℝ,
            v z = a • v p + b • (ε • v q) + c • (δ • v w) ∧
            ((0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) ∨ (a ≤ 0 ∧ b ≤ 0 ∧ c ≤ 0))
    let A := fun p => (O.filter (attached p)).card
    ∀ w ∈ s, d w = 0 → 3 ≤ A w := by
  intro s _ hcol hno2 O d v attached A w hw hdw
  have hVcol := bb hcol hno2 hw
  obtain ⟨X₁, X₂, X₃, hX₁, hX₂, hX₃, h12, h13, h23,
    ⟨h₁, hh₁, hmax₁, hdet₁⟩, ⟨h₂, hh₂, hmax₂, hdet₂⟩, ⟨h₃, hh₃, hmax₃, hdet₃⟩⟩ :=
    bo s (ba s w) w hVcol
  have ord_of_exposed : ∀ {X h : ℝ²}, h ≠ 0 →
      (∀ Y ∈ ba s w, Y ≠ X → ab h Y < ab h X) →
      (∀ z ∈ s, z ≠ w → aa h (z - w) ≠ 0) →
      (s.filter (fun z => a1 w z X = 0)).card ≤ 2 := by
    intro X h hh hmax hdet
    by_contra! hgt
    obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, hp₁w, hp₂w, hp₃w, hX₁', hX₂', hX₃', hs12, hs23⟩ :=
      bm hh hdet hgt
    have hno_par := bj hh hmax hdet hp₁ hp₁w hp₂ hp₂w hp₃ hp₃w hX₁' hX₂' hX₃' hs12 hs23
    obtain ⟨hord, hmem⟩ := bn hw hp₂ hp₂w hno_par
    have hpos : 0 < d w := Finset.card_pos.mpr ⟨line[ℝ, w, p₂], Finset.mem_filter.mpr ⟨hord, hmem⟩⟩
    omega
  obtain ⟨L₁, hL₁O, hL₁m, hL₁a⟩ := bk hh₁ hX₁ hmax₁ hdet₁ (ord_of_exposed hh₁ hmax₁ hdet₁)
  obtain ⟨L₂, hL₂O, hL₂m, hL₂a⟩ := bk hh₂ hX₂ hmax₂ hdet₂ (ord_of_exposed hh₂ hmax₂ hdet₂)
  obtain ⟨L₃, hL₃O, hL₃m, hL₃a⟩ := bk hh₃ hX₃ hmax₃ hdet₃ (ord_of_exposed hh₃ hmax₃ hdet₃)
  have hL12 : L₁ ≠ L₂ := bl hX₁ hX₂ h12 hL₁m hL₂m
  have hL13 : L₁ ≠ L₃ := bl hX₁ hX₃ h13 hL₁m hL₃m
  have hL23 : L₂ ≠ L₃ := bl hX₂ hX₃ h23 hL₂m hL₃m
  have hsub : ({L₁, L₂, L₃} : Finset (AffineSubspace ℝ ℝ²)) ⊆ O.filter (attached w) := by
    intro L hL; simp only [Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hL₁O, hL₁a⟩
    · exact Finset.mem_filter.mpr ⟨hL₂O, hL₂a⟩
    · exact Finset.mem_filter.mpr ⟨hL₃O, hL₃a⟩
  have h3 : ({L₁, L₂, L₃} : Finset (AffineSubspace ℝ ℝ²)).card = 3 :=
    Finset.card_eq_three.mpr ⟨L₁, L₂, L₃, hL12, hL13, hL23, rfl⟩
  exact h3 ▸ Finset.card_le_card hsub

end Erdos210KM

theorem OMA.solution : OMA.R_Erdos210_erdos_210_variants_csima_sawyer_R1_H1_R1.H1 := by
  exact Erdos210KM.bp

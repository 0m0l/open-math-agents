import OMAStatements.S_mo_386403
import Mathlib

namespace OMA.W3004.O386403

open OMA.S_mo_386403

noncomputable def V : Set Plane :=
  {((2 : ℝ), (1 : ℝ)), (1, 2), (-1, 2), (-2, 1), (-2, -1), (-1, -2), (1, -2), (2, -1)}

def qf (z : Plane) : ℝ := z.1 ^ 2 + z.2 ^ 2

theorem qf_of_mem {z : Plane} (hz : z ∈ V) : qf z = 5 := by
  simp only [V, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [qf]

theorem convex_disk : Convex ℝ {z : Plane | qf z ≤ 5} := by
  intro z hz w hw a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  simp only [Set.mem_ofPred_eq, qf] at hz hw ⊢
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have P1 := mul_le_mul_of_nonneg_left hz ha
  have P2 := mul_le_mul_of_nonneg_left hw hb
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (z.1 - w.1)),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (z.2 - w.2))]

theorem hull_le {z : Plane} (hz : z ∈ convexHull ℝ V) : qf z ≤ 5 :=
  convexHull_min (fun w hw => by
    show qf w ≤ 5
    rw [qf_of_mem hw]) convex_disk hz

theorem mem_ext {x : Plane} (hx : x ∈ V) : x ∈ (convexHull ℝ V).extremePoints ℝ := by
  rw [mem_extremePoints]
  refine ⟨subset_convexHull ℝ V hx, ?_⟩
  intro x₁ h₁ x₂ h₂ hseg
  obtain ⟨a, b, ha, hb, hab, hx'⟩ := hseg
  obtain rfl : b = 1 - a := by linarith
  have h5 := qf_of_mem hx
  have q1 := hull_le h₁
  have q2 := hull_le h₂
  rw [← hx'] at h5
  simp only [qf, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h5 q1 q2
  have P1 := mul_le_mul_of_nonneg_left q1 ha.le
  have P2 := mul_le_mul_of_nonneg_left q2 hb.le
  have hD : a * (1 - a) * ((x₁.1 - x₂.1) ^ 2 + (x₁.2 - x₂.2) ^ 2) ≤ 0 := by
    nlinarith
  have hpos : 0 < a * (1 - a) := mul_pos ha hb
  have hD0 : (x₁.1 - x₂.1) ^ 2 + (x₁.2 - x₂.2) ^ 2 ≤ 0 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_pos hpos hc]
  have e1 : x₁.1 = x₂.1 := by
    have : (x₁.1 - x₂.1) ^ 2 = 0 := by nlinarith [sq_nonneg (x₁.1 - x₂.1), sq_nonneg (x₁.2 - x₂.2)]
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  have e2 : x₁.2 = x₂.2 := by
    have : (x₁.2 - x₂.2) ^ 2 = 0 := by nlinarith [sq_nonneg (x₁.1 - x₂.1), sq_nonneg (x₁.2 - x₂.2)]
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  have hxx : x₁ = x₂ := Prod.ext e1 e2
  subst hxx
  have hsum : a • x₁ + (1 - a) • x₁ = x₁ := by
    rw [← add_smul]
    simp
  rw [← hx', hsum]
  exact ⟨rfl, rfl⟩

theorem ext_eq : (convexHull ℝ V).extremePoints ℝ = V :=
  Set.Subset.antisymm extremePoints_convexHull_subset (fun _ hx => mem_ext hx)

theorem span_top : affineSpan ℝ V = ⊤ := by
  have hne : V.Nonempty := ⟨(2, 1), by simp [V]⟩
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ Plane Plane hne, Submodule.eq_top_iff']
  intro v
  have h1 : ((2 : ℝ), (1 : ℝ)) -ᵥ ((-2 : ℝ), (1 : ℝ)) ∈ vectorSpan ℝ V :=
    vsub_mem_vectorSpan ℝ (by simp [V]) (by simp [V])
  have h2 : ((2 : ℝ), (1 : ℝ)) -ᵥ ((2 : ℝ), (-1 : ℝ)) ∈ vectorSpan ℝ V :=
    vsub_mem_vectorSpan ℝ (by simp [V]) (by norm_num [V])
  have key : v = (v.1 / 4) • (((2 : ℝ), (1 : ℝ)) -ᵥ ((-2 : ℝ), (1 : ℝ))) +
      (v.2 / 2) • (((2 : ℝ), (1 : ℝ)) -ᵥ ((2 : ℝ), (-1 : ℝ))) := by
    ext
    · simp only [vsub_eq_sub, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      ring
    · simp only [vsub_eq_sub, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      ring
  rw [key]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)

theorem not_collinear {p q r : Plane} (hp : qf p = 5) (hq : qf q = 5) (hr : qf r = 5)
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) : ¬ Collinear ℝ ({p, q, r} : Set Plane) := by
  intro hcol
  rw [collinear_iff_of_mem (Set.mem_insert p _)] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨s, hs⟩ := hv q (by simp)
  obtain ⟨t, ht⟩ := hv r (by simp)
  have hs1 : q.1 = s * v.1 + p.1 := by rw [hs]; simp
  have hs2 : q.2 = s * v.2 + p.2 := by rw [hs]; simp
  have ht1 : r.1 = t * v.1 + p.1 := by rw [ht]; simp
  have ht2 : r.2 = t * v.2 + p.2 := by rw [ht]; simp
  have hs0 : s ≠ 0 := by
    intro h
    apply hpq
    rw [hs, h]
    simp
  have ht0 : t ≠ 0 := by
    intro h
    apply hpr
    rw [ht, h]
    simp
  have hst : s ≠ t := by
    intro h
    apply hqr
    rw [hs, ht, h]
  simp only [qf] at hp hq hr
  rw [hs1, hs2] at hq
  rw [ht1, ht2] at hr
  have e1 : s * (2 * (p.1 * v.1 + p.2 * v.2) + s * (v.1 ^ 2 + v.2 ^ 2)) = 0 := by
    linear_combination hq - hp
  have e2 : t * (2 * (p.1 * v.1 + p.2 * v.2) + t * (v.1 ^ 2 + v.2 ^ 2)) = 0 := by
    linear_combination hr - hp
  have f1 := (mul_eq_zero.mp e1).resolve_left hs0
  have f2 := (mul_eq_zero.mp e2).resolve_left ht0
  have hN : (s - t) * (v.1 ^ 2 + v.2 ^ 2) = 0 := by linear_combination f1 - f2
  have hN0 := (mul_eq_zero.mp hN).resolve_left (sub_ne_zero.mpr hst)
  have v1 : v.1 = 0 := by
    have : v.1 ^ 2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  have v2 : v.2 = 0 := by
    have : v.2 ^ 2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  apply hpq
  rw [hs]
  ext <;> simp [v1, v2]

noncomputable def negX : Plane ≃ₗ[ℝ] Plane :=
  LinearEquiv.prodCongr (LinearEquiv.neg ℝ) (LinearEquiv.refl ℝ ℝ)
noncomputable def negY : Plane ≃ₗ[ℝ] Plane :=
  LinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ) (LinearEquiv.neg ℝ)
noncomputable def swp : Plane ≃ₗ[ℝ] Plane := LinearEquiv.prodComm ℝ ℝ ℝ

@[simp] theorem negX_apply (z : Plane) : negX z = (-z.1, z.2) := rfl
@[simp] theorem negY_apply (z : Plane) : negY z = (z.1, -z.2) := rfl
@[simp] theorem swp_apply (z : Plane) : swp z = (z.2, z.1) := rfl

theorem image_eq_of_invol (g : Plane ≃ₗ[ℝ] Plane) (hmap : ∀ z ∈ V, g z ∈ V)
    (hinv : ∀ z, g (g z) = z) : g '' V = V := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hmap w hw
  · intro hz
    exact ⟨g z, hmap z hz, hinv z⟩

theorem sym_negX : Symmetry V negX := by
  refine ⟨fun p q => by simp only [sqDist, negX_apply]; ring,
    image_eq_of_invol _ ?_ (fun z => by simp)⟩
  intro z hz
  simp only [V, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [V]

theorem sym_negY : Symmetry V negY := by
  refine ⟨fun p q => by simp only [sqDist, negY_apply]; ring,
    image_eq_of_invol _ ?_ (fun z => by simp)⟩
  intro z hz
  simp only [V, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [V]

theorem sym_swp : Symmetry V swp := by
  refine ⟨fun p q => by simp only [sqDist, swp_apply]; ring,
    image_eq_of_invol _ ?_ (fun z => by simp)⟩
  intro z hz
  simp only [V, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [V]

theorem sym_trans {g h : Plane ≃ₗ[ℝ] Plane} (hg : Symmetry V g) (hh : Symmetry V h) :
    Symmetry V (g.trans h) := by
  refine ⟨fun p q => by rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hh.1, hg.1], ?_⟩
  have hc : ⇑(g.trans h) = fun x => h (g x) := by
    funext x
    rfl
  rw [hc, ← Set.image_image, hg.2, hh.2]

theorem sym_symm {g : Plane ≃ₗ[ℝ] Plane} (hg : Symmetry V g) : Symmetry V g.symm := by
  refine ⟨fun p q => ?_, ?_⟩
  · rw [← hg.1 (g.symm p) (g.symm q)]
    simp
  · calc g.symm '' V = g.symm '' (g '' V) := by rw [hg.2]
      _ = V := by rw [Set.image_image]; simp

theorem sym_refl : Symmetry V (LinearEquiv.refl ℝ Plane) :=
  ⟨fun _ _ => rfl, by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      exact ⟨z, hz, rfl⟩⟩

theorem from_base {p : Plane} (hp : p ∈ V) :
    ∃ g : Plane ≃ₗ[ℝ] Plane, Symmetry V g ∧ g (2, 1) = p := by
  simp only [V, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨LinearEquiv.refl ℝ Plane, sym_refl, rfl⟩
  · exact ⟨swp, sym_swp, by simp⟩
  · exact ⟨swp.trans negX, sym_trans sym_swp sym_negX, by simp⟩
  · exact ⟨negX, sym_negX, by simp⟩
  · exact ⟨negX.trans negY, sym_trans sym_negX sym_negY, by simp⟩
  · exact ⟨(swp.trans negX).trans negY, sym_trans (sym_trans sym_swp sym_negX) sym_negY,
      by simp⟩
  · exact ⟨swp.trans negY, sym_trans sym_swp sym_negY, by simp⟩
  · exact ⟨negY, sym_negY, by simp⟩

theorem trans_V : ∀ p ∈ V, ∀ q ∈ V, ∃ g : Plane ≃ₗ[ℝ] Plane, Symmetry V g ∧ g p = q := by
  intro p hp q hq
  obtain ⟨g1, hg1, e1⟩ := from_base hp
  obtain ⟨g2, hg2, e2⟩ := from_base hq
  refine ⟨g1.symm.trans g2, sym_trans (sym_symm hg1) hg2, ?_⟩
  rw [LinearEquiv.trans_apply, ← e1, LinearEquiv.symm_apply_apply, e2]

theorem irred : ∀ W : Submodule ℝ Plane,
    (∀ g : Plane ≃ₗ[ℝ] Plane, Symmetry V g → ∀ x ∈ W, g x ∈ W) → W = ⊥ ∨ W = ⊤ := by
  intro W hW
  by_cases hb : W = ⊥
  · exact Or.inl hb
  right
  obtain ⟨w, hwW, hw0⟩ := (Submodule.ne_bot_iff W).mp hb
  have hrw : (swp.trans negX) w ∈ W := hW _ (sym_trans sym_swp sym_negX) w hwW
  have hr : (swp.trans negX) w = (-w.2, w.1) := rfl
  rw [hr] at hrw
  have hN : w.1 ^ 2 + w.2 ^ 2 ≠ 0 := by
    intro h
    apply hw0
    have h1 : w.1 = 0 := by
      have : w.1 ^ 2 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    have h2 : w.2 = 0 := by
      have : w.2 ^ 2 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    ext <;> simp [h1, h2]
  rw [Submodule.eq_top_iff']
  intro v
  have key : v = ((v.1 * w.1 + v.2 * w.2) / (w.1 ^ 2 + w.2 ^ 2)) • w +
      ((v.2 * w.1 - v.1 * w.2) / (w.1 ^ 2 + w.2 ^ 2)) • ((-w.2, w.1) : Plane) := by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp
      ring
  rw [key]
  exact W.add_mem (W.smul_mem _ hwW) (W.smul_mem _ hrw)

theorem edge1 : Edge V (2, 1) (1, 2) := by
  refine ⟨by simp [V], by simp [V], by norm_num, LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ, 3,
    ?_, ?_, ?_⟩
  · intro h
    have := LinearMap.congr_fun h (1, 0)
    simp at this
  · intro z hz
    simp only [V, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · ext z
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz, hf⟩
      simp only [V, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try norm_num at hf) <;> (try norm_num)
    · rintro (rfl | rfl) <;> norm_num [V]

theorem edge2 : Edge V (2, 1) (2, -1) := by
  refine ⟨by simp [V], by norm_num [V], by norm_num, LinearMap.fst ℝ ℝ ℝ, 2,
    ?_, ?_, ?_⟩
  · intro h
    have := LinearMap.congr_fun h (1, 0)
    simp at this
  · intro z hz
    simp only [V, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · ext z
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz, hf⟩
      simp only [V, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try norm_num at hf) <;> (try norm_num)
    · rintro (rfl | rfl) <;> norm_num [V]

theorem result : type_of% @OMA.S_mo_386403.main := by
  refine ⟨V, (by unfold V; exact Set.toFinite _), ext_eq, span_top, ?_, trans_V, irred,
    ⟨(2, 1), (1, 2), (2, 1), (2, -1), edge1, edge2, ?_⟩⟩
  · intro p hp q hq r hr h1 h2 h3
    exact not_collinear (qf_of_mem hp) (qf_of_mem hq) (qf_of_mem hr) h1 h2 h3
  · simp only [sqDist]
    norm_num

end OMA.W3004.O386403

theorem OMA.solution : type_of% @OMA.S_mo_386403.main := OMA.W3004.O386403.result

import OMAStatements.S_mo_99732
import Mathlib

open Set Filter
open scoped Topology

namespace OMA.Folding99732

open OMA.S_mo_99732

private lemma fold_odd (k : ℤ) {x : ℝ} (hl : 2 * (k : ℝ) + 1 ≤ x)
    (hr : x ≤ 2 * (k : ℝ) + 2) : fold x = 2 * (k : ℝ) + 2 - x := by
  have hk : ⌊(x + 1) / 2⌋ = k + 1 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  rw [fold, hk, Int.cast_add, Int.cast_one, abs_of_nonpos (by linarith)]
  ring

private lemma fold_even (k : ℤ) {x : ℝ} (hl : 2 * (k : ℝ) ≤ x)
    (hr : x ≤ 2 * (k : ℝ) + 1) : fold x = x - 2 * (k : ℝ) := by
  rcases hr.lt_or_eq with hr | hr
  · have hk : ⌊(x + 1) / 2⌋ = k := by
      apply Int.floor_eq_iff.mpr
      constructor <;> linarith
    rw [fold, hk, abs_of_nonneg (by linarith)]
  · rw [fold_odd k hr.ge (by linarith)]
    linarith

private lemma fold_period (x : ℝ) : fold (x + 2) = fold x := by
  unfold fold
  rw [show (x + 2 + 1) / 2 = (x + 1) / 2 + 1 by ring, Int.floor_add_one]
  push_cast
  congr 1
  ring

private lemma cell (m : ℤ) :
    ∃ a b : ℝ, ((a = -(m : ℝ) ∧ b = 1) ∨ (a = (m : ℝ) + 1 ∧ b = -1)) ∧
      EqOn fold (fun t => a + b * t) (Icc (m : ℝ) ((m : ℝ) + 1)) := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' m
  · refine ⟨-((2 * k : ℤ) : ℝ), 1, Or.inl ⟨rfl, rfl⟩, ?_⟩
    intro t ht
    rcases ht with ⟨hl, hr⟩
    push_cast at hl hr ⊢
    rw [fold_even k (by linarith) (by linarith)]
    ring
  · refine ⟨((2 * k + 1 : ℤ) : ℝ) + 1, -1, Or.inr ⟨rfl, rfl⟩, ?_⟩
    intro t ht
    rcases ht with ⟨hl, hr⟩
    push_cast at hl hr ⊢
    rw [fold_odd k (by linarith) (by linarith)]
    ring

private lemma fold_mem (x : ℝ) : fold x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨a, b, hab, h⟩ := cell ⌊x⌋
  have hl := Int.floor_le x
  have hr := Int.lt_floor_add_one x
  rw [h (show x ∈ Icc (⌊x⌋ : ℝ) ((⌊x⌋ : ℝ) + 1) from ⟨hl, hr.le⟩)]
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> linarith

private lemma fold_mem_open {m : ℤ} {x : ℝ} (hl : (m : ℝ) < x)
    (hr : x < (m : ℝ) + 1) : fold x ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨a, b, hab, h⟩ := cell m
  rw [h (show x ∈ Icc (m : ℝ) ((m : ℝ) + 1) from ⟨hl.le, hr.le⟩)]
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> linarith

private lemma fold_int (m : ℤ) : fold m = 0 ∨ fold m = 1 := by
  obtain ⟨a, b, hab, h⟩ := cell m
  rw [h (show (m : ℝ) ∈ Icc (m : ℝ) ((m : ℝ) + 1) from ⟨le_rfl, by linarith⟩)]
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    ring
  · right
    ring

private lemma deriv_through_cell {g : ℝ → ℝ} {x d : ℝ} {m : ℤ}
    (hx : x ∈ Icc (m : ℝ) ((m : ℝ) + 1)) (hg : HasDerivAt g d (fold x)) :
    ∃ b : ℝ, HasDerivWithinAt (fun t => g (fold t)) (d * b)
      (Icc (m : ℝ) ((m : ℝ) + 1)) x := by
  obtain ⟨a, b, _, h⟩ := cell m
  refine ⟨b, ?_⟩
  have ha : HasDerivAt (fun t : ℝ => a + b * t) b x := by
    simpa using (((hasDerivAt_id x).const_mul b).const_add a)
  rw [h hx] at hg
  exact (hg.comp x ha).hasDerivWithinAt.congr
    (fun t ht => congrArg g (h ht)) (congrArg g (h hx))

private lemma grid_deriv {g : ℝ → ℝ} (k : ℤ) (hg : HasDerivAt g 0 (fold k)) :
    HasDerivAt (fun t => g (fold t)) 0 (k : ℝ) := by
  have hleft : (k : ℝ) ∈ Icc ((k - 1 : ℤ) : ℝ) (((k - 1 : ℤ) : ℝ) + 1) := by
    push_cast
    constructor <;> linarith
  have hright : (k : ℝ) ∈ Icc (k : ℝ) ((k : ℝ) + 1) := ⟨le_rfl, by linarith⟩
  obtain ⟨b, hb⟩ := deriv_through_cell hleft hg
  obtain ⟨c, hc⟩ := deriv_through_cell hright hg
  simp only [zero_mul, Int.cast_sub, Int.cast_one, sub_add_cancel] at hb hc
  apply (hb.union hc).hasDerivAt
  rw [Icc_union_Icc_eq_Icc (by linarith) (by linarith)]
  exact mem_of_superset (Ioo_mem_nhds (show (k : ℝ) - 1 < k by linarith)
    (show (k : ℝ) < (k : ℝ) + 1 by linarith)) (fun _ ht => ⟨ht.1.le, ht.2.le⟩)

private lemma global_diff {g : ℝ → ℝ}
    (hg : ∀ u ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ g u)
    (h0 : deriv g 0 = 0) (h1 : deriv g 1 = 0) :
    (∀ x, DifferentiableAt ℝ (fun t => g (fold t)) x) ∧
    (∀ k : ℤ, deriv (fun t => g (fold t)) k = 0) := by
  have hd (x : ℝ) := (hg (fold x) (fold_mem x)).hasDerivAt
  have hk (k : ℤ) : HasDerivAt (fun t => g (fold t)) 0 (k : ℝ) := by
    apply grid_deriv k
    have hz : deriv g (fold k) = 0 := by
      rcases fold_int k with h | h <;> rw [h] <;> assumption
    simpa only [hz] using hd (k : ℝ)
  refine ⟨?_, fun k => (hk k).deriv⟩
  intro x
  rcases (Int.floor_le x).lt_or_eq with hl | hl
  · have hr := Int.lt_floor_add_one x
    obtain ⟨b, hb⟩ := deriv_through_cell
      (show x ∈ Icc (⌊x⌋ : ℝ) ((⌊x⌋ : ℝ) + 1) from ⟨hl.le, hr.le⟩) (hd x)
    exact (hb.hasDerivAt (mem_of_superset (Ioo_mem_nhds hl hr)
      (fun _ ht => ⟨ht.1.le, ht.2.le⟩))).differentiableAt
  · rw [← hl]
    exact (hk ⌊x⌋).differentiableAt

private lemma deriv_affine (g : ℝ → ℝ) (a b x : ℝ) :
    deriv (fun t => g (a + b * t)) x = b * deriv g (a + b * x) := by
  calc
    _ = b * deriv (fun t => g (a + t)) (b * x) := by
      simpa only [smul_eq_mul] using deriv_comp_mul_left b (fun t => g (a + t)) x
    _ = _ := by rw [deriv_comp_const_add]

private lemma second_deriv (g : ℝ → ℝ) {m : ℤ} {x : ℝ} (hl : (m : ℝ) < x)
    (hr : x < (m : ℝ) + 1) :
    deriv (deriv (fun t => g (fold t))) x = deriv (deriv g) (fold x) := by
  obtain ⟨a, b, hab, h⟩ := cell m
  have he : deriv (fun t => g (fold t)) =ᶠ[𝓝 x]
      (fun t => b * deriv g (a + b * t)) := by
    filter_upwards [Ioo_mem_nhds hl hr] with t ht
    have hlocal : (fun s => g (fold s)) =ᶠ[𝓝 t] (fun s => g (a + b * s)) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact congrArg g (h ⟨hs.1.le, hs.2.le⟩)
    rw [hlocal.deriv_eq, deriv_affine]
  have hx : fold x = a + b * x := h ⟨hl.le, hr.le⟩
  rw [he.deriv_eq, deriv_const_mul_field, deriv_affine, ← hx]
  rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> ring

end OMA.Folding99732

open OMA.S_mo_99732 OMA.Folding99732 in
theorem OMA.solution : type_of% @OMA.S_mo_99732.main := by
  intro f hd hx hy hh
  have fx (y : ℝ) := global_diff (fun u hu => (hd u hu (fold y) (fold_mem y)).1)
    (hx (fold y) (fold_mem y)).1 (hx (fold y) (fold_mem y)).2
  have fy (x : ℝ) := global_diff (fun v hv => (hd (fold x) (fold_mem x) v hv).2)
    (hy (fold x) (fold_mem x)).1 (hy (fold x) (fold_mem x)).2
  have hid (x : ℝ) (h : x ∈ Icc (0 : ℝ) 1) : fold x = x := by
    simpa using fold_even 0 (by simpa using h.1) (by simpa using h.2)
  refine ⟨?_, ?_, fun x y => ⟨(fx y).1 x, (fy x).1 y⟩,
    fun k y => (fx y).2 k, fun x k => (fy x).2 k, ?_⟩
  · intro x hx y hy
    simp only [reflectExt2D, hid x hx, hid y hy]
  · intro x y
    simp [reflectExt2D, fold_period]
  · intro m n x y hmx hxm hny hyn
    unfold reflectExt2D
    rw [second_deriv (fun t => f t (fold y)) hmx hxm,
      second_deriv (fun t => f (fold x) t) hny hyn]
    exact hh (fold x) (fold_mem_open hmx hxm) (fold y) (fold_mem_open hny hyn)

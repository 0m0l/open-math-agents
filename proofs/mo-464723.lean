import OMAStatements.S_mo_464723
import Mathlib

open OMA.S_mo_464723

namespace Torus

lemma start {v : Fin 2 → ℤ} (hv : IsPrimitive v) :
    ∃ w, IsAssociated v w := by
  obtain ⟨a,b,h⟩ := hv
  refine ⟨![-b,a], ?_⟩
  have e : det2 v ![-b,a] = 1 := by
    simp [det2]
    linarith
  simp [IsAssociated, e]

lemma primitive {v w : Fin 2 → ℤ} (hw : IsAssociated v w) : IsPrimitive w := by
  unfold IsAssociated det2 at hw
  rcases le_total 0 (v 0 * w 1 - v 1 * w 0) with h|h
  · rw [abs_of_nonneg h] at hw
    exact ⟨-v 1, v 0, by linarith⟩
  · rw [abs_of_nonpos h] at hw
    exact ⟨v 1, -v 0, by linarith⟩

lemma shift {v u : Fin 2 → ℤ} (hu : IsAssociated v u) (k : ℤ) :
    IsAssociated v (u + k • v) := by
  have e : det2 v (u + k • v) = det2 v u := by
    simp [det2]
    ring
  simpa only [IsAssociated, e] using hu

lemma param {v : Fin 2 → ℤ} (hv : IsPrimitive v) (u w : Fin 2 → ℤ)
    (hu : IsAssociated v u) :
    IsAssociated v w ↔ ∃ k : ℤ, w = u + k • v ∨ w = -u + k • v := by
  have neg : det2 v (-u) = -det2 v u := by simp [det2]; ring
  constructor
  · intro hw
    obtain ⟨a,b,h⟩ := hv
    have aux (p : Fin 2 → ℤ) (e : det2 v w = det2 v p) :
        ∃ k : ℤ, w = p + k • v := by
      refine ⟨a * (w 0 - p 0) + b * (w 1 - p 1), ?_⟩
      unfold det2 at e
      funext i
      fin_cases i <;> simp
      · linear_combination (p 0 - w 0) * h - b * e
      · linear_combination (p 1 - w 1) * h + a * e
    unfold IsAssociated at hu hw
    rcases abs_eq_abs.mp (hw.trans hu.symm) with e|e
    · obtain ⟨k,hk⟩ := aux u e
      exact ⟨k, Or.inl hk⟩
    · obtain ⟨k,hk⟩ := aux (-u) (e.trans neg.symm)
      exact ⟨k, Or.inr hk⟩
  · rintro ⟨k,rfl|rfl⟩
    · exact shift hu k
    · exact shift (by simpa only [IsAssociated, neg, abs_neg] using hu) k

lemma line (N : Seminorm ℝ (Fin 2 → ℝ)) (u v : Fin 2 → ℝ) (hv : 0 < N v) :
    ∃ k : ℤ, (∀ j : ℤ, N (u + (k : ℝ) • v) ≤ N (u + (j : ℝ) • v)) ∧
    ∃ t : ℝ, (∀ s : ℝ, N (u + t • v) ≤ N (u + s • v)) ∧
      N (u + (k : ℝ) • v) ≤ N (u + t • v) + N v / 2 := by
  let f := fun t : ℝ => N (u + t • v)
  have lip (s t : ℝ) : |f s - f t| ≤ N v * |s - t| := by
    apply (abs_sub_map_le_sub N (u + s • v) (u + t • v)).trans
    rw [add_sub_add_left_eq_sub, ← sub_smul, map_smul_eq_mul, Real.norm_eq_abs, mul_comm]
  have cont : Continuous f := by
    apply LipschitzWith.continuous (K := ⟨N v,hv.le⟩)
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.dist_eq, Real.dist_eq]
    exact lip s t
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 * N u) / N v)
  have bound (s : ℝ) (hs : f s ≤ f 0) : |s| ≤ (m : ℝ) := by
    have h := map_sub_le_add N (u + s • v) u
    rw [add_sub_cancel_left, map_smul_eq_mul, Real.norm_eq_abs] at h
    simp [f] at hs
    exact ((le_div_iff₀ hv).mpr (by linarith)).trans hm.le
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image (Finset.Icc (-(m : ℤ)) m)
    (fun j : ℤ => f j) ⟨0, by simp⟩
  have km (j : ℤ) : f k ≤ f j := by
    by_cases hj : f j ≤ f 0
    · apply hk
      rw [Finset.mem_Icc]
      exact_mod_cast abs_le.mp (bound j hj)
    · exact (hk 0 (by simp)).trans (by simpa using le_of_not_ge hj)
  obtain ⟨t, -, ht⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (show -(m : ℝ) ≤ m by simp)) cont.continuousOn
  refine ⟨k, km, t, ?_, ?_⟩
  · intro s
    by_cases hs : f s ≤ f 0
    · exact ht (abs_le.mp (bound s hs))
    · exact (ht (show (0 : ℝ) ∈ Set.Icc (-(m : ℝ)) m by simp)).trans (le_of_not_ge hs)
  · apply (km (round t)).trans
    change f (round t) ≤ f t + N v / 2
    linarith [(abs_le.mp (lip t (round t))).1, mul_le_mul_of_nonneg_left (abs_sub_round t) hv.le]

lemma translate (u v : Fin 2 → ℤ) (k : ℤ) :
    toR2 (u + k • v) = toR2 u + (k : ℝ) • toR2 v := by
  ext i
  simp [toR2]

lemma shortest (N : Seminorm ℝ (Fin 2 → ℝ)) (hn : ∀ u, N u = 0 → u = 0)
    (v : Fin 2 → ℤ) (hv : IsPrimitive v) :
    ∃ w₀ : Fin 2 → ℤ, IsAssociated v w₀ ∧
      (∀ w, IsAssociated v w → N (toR2 w₀) ≤ N (toR2 w)) ∧
      N (toR2 w₀) ≤ N (toR2 (w₀ + v)) ∧
      N (toR2 w₀) ≤ N (toR2 (w₀ - v)) ∧
      ∃ h : ℝ, (∀ w, IsAssociated v w →
        ∀ t : ℝ, h ≤ N (toR2 w + t • toR2 v)) ∧
        (∃ t : ℝ, N (toR2 w₀ + t • toR2 v) = h) ∧
        h ≤ N (toR2 w₀) ∧ N (toR2 w₀) ≤ h + N (toR2 v) / 2 := by
  obtain ⟨u,hu⟩ := start hv
  have pos : 0 < N (toR2 v) := by
    refine lt_of_le_of_ne (apply_nonneg N _) fun e => ?_
    have vz : ∀ i, v i = 0 := by
      intro i
      simpa [toR2] using congrFun (hn _ e.symm) i
    simp [IsAssociated, det2, vz] at hu
  obtain ⟨k,hk,t,ht,hb⟩ := line N (toR2 u) (toR2 v) pos
  have hw := shift hu k
  have mn (w) (h : IsAssociated v w) : N (toR2 (u + k • v)) ≤ N (toR2 w) := by
    rw [translate]
    obtain ⟨j,rfl|rfl⟩ := (param hv u w hu).mp h
    · rw [translate]
      exact hk j
    · rw [translate, show toR2 (-u) = -toR2 u by ext; simp [toR2], ← map_neg_eq_map N (-toR2 u + _)]
      rw [neg_add_rev, neg_neg, add_comm _ (toR2 u)]
      simpa only [Int.cast_neg, neg_smul] using hk (-j)
  refine ⟨_, hw, mn, mn _ (by simpa using shift hw 1),
    mn _ (by simpa [sub_eq_add_neg] using shift hw (-1)), N (toR2 u + t • toR2 v), ?_,
    ⟨t - k, ?_⟩, ?_, ?_⟩
  · intro w h s
    obtain ⟨j,rfl|rfl⟩ := (param hv u w hu).mp h
    · rw [translate, add_assoc, ← add_smul]
      exact ht _
    · rw [translate, show toR2 (-u) = -toR2 u by ext; simp [toR2], add_assoc, ← add_smul,
        ← map_neg_eq_map N (-toR2 u + _)]
      rw [neg_add_rev, neg_neg, add_comm _ (toR2 u)]
      simpa only [Int.cast_neg, neg_smul] using ht (-(j + s))
  · rw [translate, add_assoc, ← add_smul, add_sub_cancel]
  · rw [translate]
    exact ht _
  · rw [translate]
    exact hb

lemma high {x y z : ℝ} (hy : 2 < y) (e : x^2 + y^2 + z^2 = x*y*z) :
    2 < x*z-y := by
  by_contra! h
  nlinarith [mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ y-2), sq_nonneg (x-z)]

def Good (x : ℝ) (p : ℝ × ℝ) : Prop :=
  2 < p.1 ∧ 2 < p.2 ∧ x^2 + p.1^2 + p.2^2 = x*p.1*p.2

lemma steps {x : ℝ} {p : ℝ × ℝ} (h : Good x p) :
    Good x (vietaStep x p) ∧ Good x (vietaPrev x p) := by
  obtain ⟨y,z⟩ := p
  simp only [Good, vietaStep, vietaPrev] at *
  obtain ⟨hy,hz,e⟩ := h
  exact ⟨⟨hz, high hy e, by linarith⟩, high hz (x := x) (z := y) (by linarith), hy, by linarith⟩

lemma collar {x y z : ℝ} (hx : 2 < x) (hy : 2 < y) (e : x^2+y^2+z^2=x*y*z) :
    1/x^2 + 1/y^2 ≤ 1/4 ∧
    ∀ l l' : ℝ, 0 < l → 0 < l' →
      x = 2 * Real.cosh (l/2) → y = 2 * Real.cosh (l'/2) →
      1 ≤ Real.sinh (l/2) * Real.sinh (l'/2) := by
  have d : 4*x^2 + 4*y^2 ≤ x^2*y^2 := by
    nlinarith [sq_nonneg (x*y-2*z)]
  constructor
  · have xp : 0 < x := by linarith
    have yp : 0 < y := by linarith
    field_simp
    linarith
  · rintro l r hl hr rfl rfl
    have h : 1 ≤ (Real.sinh (l/2) * Real.sinh (r/2))^2 := by
      rw [mul_pow, Real.sinh_sq, Real.sinh_sq]
      linarith
    have p := mul_pos (Real.sinh_pos_iff.mpr (half_pos hl)) (Real.sinh_pos_iff.mpr (half_pos hr))
    nlinarith

lemma next (x y z : ℝ) (n : ℤ) :
    vietaOrbit x y z (n+1) = vietaStep x (vietaOrbit x y z n) := by
  cases n with
  | ofNat k =>
    change (vietaStep x)^[k+1] (y,z) = vietaStep x ((vietaStep x)^[k] (y,z))
    rw [Function.iterate_succ_apply']
  | negSucc k =>
    have inv (p : ℝ × ℝ) : vietaStep x (vietaPrev x p) = p := by
      simp [vietaStep, vietaPrev]
    cases k with
    | zero => exact (inv (y,z)).symm
    | succ k =>
      change (vietaPrev x)^[k+1] (y,z) =
        vietaStep x ((vietaPrev x)^[k+1+1] (y,z))
      rw [Function.iterate_succ_apply' _ (k+1), inv]

lemma allGood {x y z : ℝ} (h : Good x (y,z)) (n : ℤ) :
    Good x (vietaOrbit x y z n) := by
  have aux (g : ℝ × ℝ → ℝ × ℝ) (hg : ∀ p, Good x p → Good x (g p)) (k : ℕ) :
      Good x (g^[k] (y,z)) := by
    induction k with
    | zero => exact h
    | succ k ih => rw [Function.iterate_succ_apply']; exact hg _ ih
  cases n with
  | ofNat k => exact aux _ (fun _ hp => (steps hp).1) k
  | negSucc k => exact aux _ (fun _ hp => (steps hp).2) (k+1)

lemma discrete (f : ℤ → ℝ) (low : ∀ n, 2 < f n) (c : ℝ) (hc : 0 < c)
    (diff : ∀ n, 2*f n + c ≤ f (n+1) + f (n-1)) :
    (∃ i, ∀ n, f i ≤ f n) ∧
    ∀ i, (f i ≤ f (i+1) ∧ f i ≤ f (i-1)) ↔ ∀ n, f i ≤ f n := by
  have glob (i : ℤ) (hi : f i ≤ f (i+1) ∧ f i ≤ f (i-1)) (n : ℤ) : f i ≤ f n := by
    have ray (d : ℤ) (hd : d = 1 ∨ d = -1) (k : ℕ) :
        f i ≤ f (i+k*d) ∧ f (i+k*d) ≤ f (i+k*d+d) := by
      induction k with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, add_zero, le_refl, true_and]
        rcases hd with rfl|rfl
        · exact hi.1
        · simpa [sub_eq_add_neg] using hi.2
      | succ k ih =>
        rw [show i + (↑(k+1 : ℕ) : ℤ)*d = i+k*d+d by push_cast; ring]
        refine ⟨ih.1.trans ih.2, ?_⟩
        generalize i + (k : ℤ)*d = j at *
        rcases hd with rfl|rfl
        · have h := diff (j+1)
          rw [add_sub_cancel_right] at h
          linarith [ih.2]
        · simp only [← sub_eq_add_neg] at ih ⊢
          have h := diff (j-1)
          rw [sub_add_cancel] at h
          linarith [ih.2]
    cases e : n-i with
    | ofNat k =>
      change n-i = (k : ℤ) at e
      rw [show n = i + (k : ℤ)*1 by omega]
      exact (ray 1 (.inl rfl) k).1
    | negSucc k =>
      rw [show n = i + (↑(k+1 : ℕ) : ℤ)*(-1) by omega]
      exact (ray (-1) (.inr rfl) (k+1)).1
  refine ⟨?_, fun i => ⟨glob i, fun h => ⟨h _, h _⟩⟩⟩
  have bd : BddBelow (Set.range f) := ⟨2, by rintro _ ⟨j,rfl⟩; exact (low j).le⟩
  obtain ⟨i,hi⟩ := exists_lt_of_ciInf_lt (show (⨅ j, f j) < (⨅ j, f j) + c by linarith)
  by_cases hp : f i ≤ f (i+1)
  · by_cases hm : f i ≤ f (i-1)
    · exact ⟨i, glob i ⟨hp,hm⟩⟩
    · refine ⟨i-1, glob _ ?_⟩
      have h := diff (i-1)
      rw [sub_add_cancel] at h ⊢
      constructor <;> linarith [ciInf_le bd (i-1)]
  · refine ⟨i+1, glob _ ?_⟩
    have h := diff (i+1)
    rw [add_sub_cancel_right] at h ⊢
    constructor <;> linarith [ciInf_le bd (i+1)]

end Torus

open Torus

theorem OMA.solution : type_of% @OMA.S_mo_464723.main := by
  refine ⟨fun v hv => ⟨start hv, fun _ hw => primitive hw, param hv⟩, shortest, ?_, ?_⟩
  · intro x y z hx hy hz e
    obtain ⟨a,b⟩ := steps (show Good x (y,z) from ⟨hy,hz,e⟩)
    exact ⟨⟨a.2.1,a.2.2⟩, ⟨b.1,b.2.2⟩, collar hx hy e⟩
  · intro x y z hx hy hz e
    have hg := allGood (show Good x (y,z) from ⟨hy,hz,e⟩)
    let f := fun n => (vietaOrbit x y z n).1
    have recu (n : ℤ) : f (n+1) + f (n-1) = x * f n := by
      have h := next x y z (n-1)
      rw [sub_add_cancel] at h
      unfold f
      rw [next x y z n, h]
      simp [vietaStep]
    refine ⟨hg, discrete f (fun n => (hg n).1) (2*(x-2)) (by linarith) ?_⟩
    intro n
    rw [recu]
    have hn : 2 < f n := (hg n).1
    nlinarith

import OMAStatements.S_mo_145385
import Mathlib

open OMA.S_mo_145385
namespace CuspProof
open scoped Matrix.Norms.Elementwise
abbrev G := Matrix.SpecialLinearGroup (Fin 2) ℝ
abbrev M := Matrix (Fin 2) (Fin 2) ℝ

lemma small (F : M → M) (h : Continuous F) (x : M) (e : ℝ) (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ ∀ y : M, (∀ i j, |y i j - x i j| < d) →
      ∀ i j, |F y i j - F x i j| < e := by
  obtain ⟨d, hd, H⟩ := Metric.continuous_iff.mp h x e he
  simp only [dist_eq_norm, Matrix.norm_lt_iff he, Matrix.norm_lt_iff hd,
    Matrix.sub_apply, Real.norm_eq_abs] at H
  exact ⟨d, hd, H⟩

lemma disc (P : G) (D : Subgroup G) (h : IsDiscreteSL2 D) :
    IsDiscreteSL2 (conjSubgroup P D) := by
  obtain ⟨e, he, H⟩ := h
  let F : M → M := fun y => P⁻¹.1 * y * P.1
  obtain ⟨d, hd, K⟩ := small F (by unfold F; fun_prop) 1 e he
  have E : F 1 = 1 := by
    change (P⁻¹ * 1 * P).1 = (1 : G).1
    simp
  rw [E] at K
  refine ⟨d, hd, fun g hg hsmall => ?_⟩
  have t := H (P⁻¹ * g * P) hg (K g.1 hsmall)
  exact mul_left_cancel (a := P⁻¹) (mul_right_cancel (b := P) (by simpa using t))

lemma prodG (x y : G) (i j : Fin 2) : (x * y).1 i j = x.1 i 0 * y.1 0 j + x.1 i 1 * y.1 1 j := by
  change (x.1 * y.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

lemma det (g : G) : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using g.property

lemma step (g : G) (l : ℝ) :
    (g * transMat l * g⁻¹).1 =
      !![1 - g.1 0 0 * l * g.1 1 0, g.1 0 0 * l * g.1 0 0;
        -(g.1 1 0 * l * g.1 1 0), 1 + g.1 0 0 * l * g.1 1 0] := by
  ext i j
  simp only [prodG]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, transMat] <;>
    linarith only [det g]

lemma shift (D : Subgroup G) (l : ℝ) (hl : 0 < l) (ht : transMat l ∈ D)
    (g : G) (hc : g.1 1 0 ≠ 0) :
    ∃ y ∈ D, y.1 0 0 = 1 ∧ (y * g).1 1 0 = g.1 1 0 ∧ |(y * g).1 0 0| ≤ 1 / 2 * (l * |g.1 1 0|) := by
  have T (n : ℤ) : transMat (n * l) ∈ D := by
    have addT (x z : ℝ) : transMat (x + z) = transMat x * transMat z := by
      apply Subtype.ext
      ext i j
      rw [prodG]
      fin_cases i <;> fin_cases j <;>
        simp [transMat, add_comm]
    induction n using Int.induction_on with
    | zero =>
      have E : transMat 0 = 1 := by
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j <;> simp [transMat]
      simp [E]
    | succ i ih =>
      push_cast
      rw [add_mul, one_mul, addT]
      exact D.mul_mem ih ht
    | pred i ih =>
      push_cast at *
      rw [sub_mul, one_mul]
      apply (D.mul_mem_cancel_right ht).mp
      rw [← addT, sub_add_cancel]
      exact ih
  let n := round (g.1 0 0 / (l * g.1 1 0))
  refine ⟨transMat ((-n : ℤ) * l), T _, rfl, ?_, ?_⟩
  · rw [prodG]; simp [transMat]
  rw [prodG]; simp [transMat]
  have B := mul_le_mul_of_nonneg_right (abs_sub_round (g.1 0 0 / (l * g.1 1 0)))
    (abs_nonneg (l * g.1 1 0))
  rw [← abs_mul, sub_mul, div_mul_cancel₀ _ (mul_ne_zero hl.ne' hc), abs_mul, abs_of_pos hl] at B
  unfold n
  convert B using 2 <;> congr 1 <;> ring

lemma descend (p : G → Prop) (r : ℝ) (hr : 0 < r) (hr' : r < 1)
    (g : G) (hg : p g)
    (next : ∀ x, p x → ∃ y, p y ∧ |y.1 1 0| ≤ r * |x.1 1 0|)
    (d : ℝ) (hd : 0 < d) : ∃ y, p y ∧ |y.1 1 0| < d := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < d / (|g.1 1 0| + 1) by positivity) hr'
  have aux (k : ℕ) : ∃ y, p y ∧ |y.1 1 0| ≤ r ^ k * (|g.1 1 0| + 1) := by
    induction k with
    | zero => exact ⟨g, hg, by simp⟩
    | succ k ih =>
      obtain ⟨x, hx, h⟩ := ih
      obtain ⟨y, hy, H⟩ := next x hx
      rw [pow_succ', mul_assoc]
      exact ⟨y, hy, H.trans (mul_le_mul_of_nonneg_left h hr.le)⟩
  obtain ⟨y, hy, h⟩ := aux n
  exact ⟨y, hy, h.trans_lt ((lt_div_iff₀ (by positivity)).mp hn)⟩

lemma shim (D : Subgroup G) (l : ℝ) (hd : IsDiscreteSL2 D)
    (hl : 0 < l) (ht : transMat l ∈ D) (g : G) (hg : g ∈ D)
    (hc : g.1 1 0 ≠ 0) : 1 ≤ |g.1 1 0| * l := by
  by_contra! h
  obtain ⟨e, he, H⟩ := hd
  let F : M → M := fun x =>
    !![1 - x 0 0 * l * x 1 0, x 0 0 * l * x 0 0;
      -(x 1 0 * l * x 1 0), 1 + x 0 0 * l * x 1 0]
  have cont : Continuous F := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [F] <;> fun_prop
  obtain ⟨d, hd, K⟩ := small F cont 0 e he
  have E : F 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F]
  rw [E] at K
  let p : G → Prop := fun x => x ∈ D ∧ x.1 1 0 ≠ 0 ∧ |x.1 1 0| ≤ |g.1 1 0|
  have next (x : G) (hx : p x) :
      ∃ y, p y ∧ |y.1 1 0| ≤ |g.1 1 0| * l * |x.1 1 0| := by
    obtain ⟨hx, hn, hb⟩ := hx
    refine ⟨x * transMat l * x⁻¹, ?_⟩
    have B : |(x * transMat l * x⁻¹).1 1 0| ≤ |g.1 1 0| * l * |x.1 1 0| := by
      rw [step]
      simp [abs_mul, abs_of_pos hl]
      gcongr
    refine ⟨⟨D.mul_mem (D.mul_mem hx ht) (D.inv_mem hx), ?_, B.trans ?_⟩, B⟩
    · rw [step]
      simp [hn, hl.ne']
    · exact (mul_le_of_le_one_left (abs_nonneg _) h.le).trans hb
  obtain ⟨x, ⟨hx, hn, _⟩, hb⟩ := descend p _ (by positivity) h g ⟨hg, hc, le_rfl⟩
    next (min d (d / l)) (by positivity)
  obtain ⟨z, hz, _, hz1, hz2⟩ := shift D l hl ht x hn
  have h1 := (lt_min_iff.mp hb).1
  have h2 := (lt_div_iff₀ hl).mp (lt_min_iff.mp hb).2
  have h3 : |(z * x).1 0 0| < d := by linarith
  let y : M := !![(z * x).1 0 0, 0; (z * x).1 1 0, 0]
  have L := K y (by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [y, hz1, h1, hd]; exact h3)
  have hy := D.mul_mem hz hx
  have R := H (z * x * transMat l * (z * x)⁻¹)
    (D.mul_mem (D.mul_mem hy ht) (D.inv_mem hy)) (by rw [step]; exact L)
  have W := congrArg (fun u : G => u.1 1 0) R
  change (z * x * transMat l * (z * x)⁻¹).1 1 0 = (1 : G).1 1 0 at W
  rw [step] at W
  simp [hz1, hn, hl.ne'] at W

def S : G := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

lemma sz : S ∈ sl2Z := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨0, by simp [S]⟩
  · exact ⟨-1, by simp [S]⟩
  · exact ⟨1, by simp [S]⟩
  · exact ⟨0, by simp [S]⟩

lemma tz : transMat 1 ∈ sl2Z := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨1, by simp [transMat]⟩
  · exact ⟨1, by simp [transMat]⟩
  · exact ⟨0, by simp [transMat]⟩
  · exact ⟨1, by simp [transMat]⟩

lemma gap {x : ℝ} (h : ∃ n : ℤ, x = n) (hx : |x| < 1) : x = 0 := by
  obtain ⟨n, rfl⟩ := h
  have hn : |n| < 1 := by exact_mod_cast hx
  rw [abs_lt] at hn
  exact_mod_cast (show n = 0 by omega)

lemma dz : IsDiscreteSL2 sl2Z := by
  refine ⟨1, zero_lt_one, fun g hg h => Subtype.ext ?_⟩
  ext i j
  apply sub_eq_zero.mp
  apply gap _ (h i j)
  obtain ⟨n, hn⟩ := hg i j
  obtain ⟨m, hm⟩ := sl2Z.one_mem i j
  change (1 : M) i j = _ at hm
  exact ⟨n - m, by rw [hn, hm, Int.cast_sub]⟩

lemma unitInt {x : ℝ} (h : |x| = 1) : ∃ n : ℤ, x = n := by
  rcases le_total 0 x with hx | hx
  · exact ⟨1, by simpa [abs_of_nonneg hx] using h⟩
  · rw [abs_of_nonpos hx] at h
    exact ⟨-1, by push_cast; linarith⟩

lemma mz : IsMaximalDiscreteSL2 sl2Z := by
  refine ⟨dz, fun D hd hD => le_antisymm ?_ hD⟩
  have bound (g : G) (hg : g ∈ D) (hc : g.1 1 0 ≠ 0) : 1 ≤ |g.1 1 0| := by
    simpa using shim D 1 hd zero_lt_one (hD tz) g hg hc
  have top (g : G) (hg : g ∈ D) (ha : g.1 0 0 ≠ 0) : 1 ≤ |g.1 0 0| := by
    have E : (S * g).1 1 0 = g.1 0 0 := by rw [prodG]; simp [S]
    rw [← E] at ha ⊢
    exact bound _ (D.mul_mem (hD sz) hg) ha
  have tri (g : G) (hg : g ∈ D) (hc : g.1 1 0 = 0) : g ∈ sl2Z := by
    have H := det g
    rw [hc, mul_zero, sub_zero] at H
    obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp (H.trans_ne one_ne_zero)
    have A := top g hg ha
    have E : (g * S).1 1 0 = g.1 1 1 := by rw [prodG]; simp [S]
    have B := bound (g * S) (D.mul_mem hg (hD sz)) (E.trans_ne hb)
    rw [E] at B
    have C := congrArg abs H
    rw [abs_mul, abs_one] at C
    have U : |g.1 1 1| = 1 := by nlinarith
    have V : |g.1 0 0| = 1 := by rwa [U, mul_one] at C
    obtain ⟨z, hz, hz0, _, h⟩ := shift sl2Z 1 zero_lt_one tz (g * S) (E.trans_ne hb)
    rw [E, U] at h
    have Z : (z * (g * S)).1 0 0 = 0 := by
      by_contra hn
      have := top _ (D.mul_mem (hD hz) (D.mul_mem hg (hD sz))) hn
      linarith
    -- use the triangular product after undoing the rotation
    rw [← mul_assoc, prodG] at Z
    simp [S] at Z
    intro i j
    fin_cases i <;> fin_cases j
    · exact unitInt V
    · obtain ⟨m, hm⟩ := hz 0 1
      obtain ⟨k, hk⟩ := unitInt U
      change (z * g).1 0 1 = 0 at Z
      rw [prodG, hz0, hm, hk] at Z
      exact ⟨-(m * k), by push_cast; linarith⟩
    · exact ⟨0, by simpa using hc⟩
    · exact unitInt U
  intro g hg
  by_contra hn
  let p : G → Prop := fun x => x ∈ D ∧ x ∉ sl2Z
  have keep (x : G) (hx : p x) (z : G) (hz : z ∈ sl2Z) : p (z * x) :=
    ⟨D.mul_mem (hD hz) hx.1, fun h => hx.2 ((sl2Z.mul_mem_cancel_left hz).mp h)⟩
  have nz (x : G) (hx : p x) : x.1 1 0 ≠ 0 := fun h => hx.2 (tri x hx.1 h)
  have next (x : G) (hx : p x) : ∃ y, p y ∧ |y.1 1 0| ≤ 1 / 2 * |x.1 1 0| := by
    obtain ⟨z, hz, _, _, h⟩ := shift sl2Z 1 zero_lt_one tz x (nz x hx)
    refine ⟨_, keep _ (keep _ hx z hz) S sz, ?_⟩
    rw [prodG]
    simpa [S] using h
  obtain ⟨x, hx, h⟩ := descend p (1 / 2) (by norm_num) (by norm_num) g ⟨hg, hn⟩
    next 1 zero_lt_one
  exact h.not_ge (bound _ hx.1 (nz _ hx))

lemma liftMem (P : G) {D : Subgroup G} {x : G} (h : x ∈ D) :
    P * x * P⁻¹ ∈ conjSubgroup P D := by
  change P⁻¹ * (P * x * P⁻¹) * P ∈ D
  rwa [show P⁻¹ * (P * x * P⁻¹) * P = x by group]

lemma maximal (P : G) : IsMaximalDiscreteSL2 (conjSubgroup P sl2Z) := by
  refine ⟨disc P _ dz, fun D hd hD => le_antisymm ?_ hD⟩
  have E := mz.2 (conjSubgroup P⁻¹ D) (disc _ _ hd) (by
    intro x hx
    change (P⁻¹)⁻¹ * x * P⁻¹ ∈ D
    rw [inv_inv]
    exact hD (liftMem P hx))
  intro g hg
  change P⁻¹ * g * P ∈ sl2Z
  rw [← E]
  simpa using liftMem P⁻¹ hg

lemma width (a b : ℝ) (ha : 0 < a) :
    transMat (a * a) ∈ conjSubgroup (affineElem a b ha) sl2Z := by
  have E : transMat (a * a) = affineElem a b ha * transMat 1 * (affineElem a b ha)⁻¹ := by
    apply Subtype.ext
    rw [step]
    simp [affineElem, transMat]
  rw [E]
  exact liftMem _ tz

lemma compareWidth (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : conjSubgroup (affineElem a 0 ha) sl2Z = conjSubgroup (affineElem b 0 hb) sl2Z) :
    b ≤ a := by
  have t := width a 0 ha
  rw [h] at t
  let P := affineElem b 0 hb
  have Q := shim _ _ (maximal P).1 (mul_pos ha ha) t _ (liftMem P sz)
  have E : (P * S * P⁻¹).1 1 0 = (b * b)⁻¹ := by
    simp only [prodG, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp [P, affineElem, S]
  rw [E, abs_of_pos (by positivity)] at Q
  have H := (le_inv_mul_iff₀ (mul_pos hb hb)).mp (Q (by positivity))
  nlinarith

lemma compareShift (a b : ℝ) (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 ≤ b) (hb' : b < 1)
    (h : conjSubgroup (affineElem 1 a zero_lt_one) sl2Z =
      conjSubgroup (affineElem 1 b zero_lt_one) sl2Z) : a = b := by
  let P := affineElem 1 a zero_lt_one
  let Q := affineElem 1 b zero_lt_one
  have t := liftMem (affineElem 1 a zero_lt_one) sz
  rw [h] at t
  have E : (Q⁻¹ * (P * S * P⁻¹) * Q).1 0 0 = a - b := by
    simp only [prodG, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp [P, Q, affineElem, S]
    ring
  apply sub_eq_zero.mp
  apply gap _ (abs_lt.mpr ⟨by linarith, by linarith⟩)
  rw [← E]
  exact t 0 0

def termQ (k : ℕ) : ℚ := (1 : ℚ) - 1 / (k : ℚ)

lemma lower (k : ℕ) (h : 2 ≤ k) : 1 / 2 ≤ termQ k := by
  have H : (2 : ℚ) ≤ k := by exact_mod_cast h
  unfold termQ
  linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) H]

lemma pair (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : 1 < termQ a + termQ b) (h' : termQ a + termQ b < 5 / 4) :
    termQ a + termQ b = 7 / 6 := by
  have lim (k : ℕ) (hk : termQ k < 3 / 4) : k < 4 := by
    by_contra! h4
    have H : (4 : ℚ) ≤ k := by exact_mod_cast h4
    unfold termQ at hk
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 4) H]
  have A := lim a (by linarith [lower b hb])
  have B := lim b (by linarith [lower a ha])
  interval_cases a <;> interval_cases b <;> norm_num [termQ] at *

lemma smallDef (g s : ℕ) (m : List ℕ) (hv : IsValidNonCocompactSig g s m)
    (h : orbifoldDefect g s m < 1 / 4) : orbifoldDefect g s m = 1 / 6 := by
  obtain ⟨hs, hm, hp⟩ := hv
  unfold orbifoldDefect at hp h ⊢
  simp only [bind_pure_comp, List.map_eq_map, List.map_map, Function.comp_def] at hp h ⊢
  change 0 < 2 * (g : ℚ) - 2 + s + (m.map termQ).sum at hp
  change 2 * (g : ℚ) - 2 + s + (m.map termQ).sum < 1 / 4 at h
  change 2 * (g : ℚ) - 2 + s + (m.map termQ).sum = 1 / 6
  have hs' : (1 : ℚ) ≤ s := by exact_mod_cast hs
  have hg : (0 : ℚ) ≤ g := by positivity
  have len : (m.length : ℚ) / 2 ≤ (m.map termQ).sum := by
    clear h hp
    induction m with
    | nil => simp
    | cons a m ih =>
      simp only [List.forall_mem_cons] at hm
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
      linarith [ih hm.2, lower a hm.1]
  have base : (2 : ℚ) * g + s < 3 := by linarith [show (0 : ℚ) ≤ m.length by positivity]
  have bn : 2 * g + s < 3 := by exact_mod_cast base
  have G0 : g = 0 := by omega
  subst g
  have L : (m.length : ℚ) < 3 := by linarith
  have ln : m.length < 3 := by exact_mod_cast L
  match m with
  | [] =>
    have : s ≤ 2 := by omega
    interval_cases s <;> norm_num at hp
  | [a] =>
    have A := hm a (by simp)
    have B := lower a A
    have C : termQ a ≤ 1 := sub_le_self _ (by positivity)
    have : s ≤ 2 := by omega
    simp at hp h
    interval_cases s <;> norm_num at hp h <;> linarith
  | [a,b] =>
    have A := hm a (by simp)
    have B := hm b (by simp)
    simp at hp h ⊢
    have S1 : (s : ℚ) < 2 := by linarith [lower a A, lower b B]
    have S2 : s < 2 := by exact_mod_cast S1
    have S3 : s = 1 := by omega
    subst s
    norm_num at hp h ⊢
    linarith [pair a b A B (by linarith) (by linarith)]
  | a :: b :: c :: l => simp at ln; omega

lemma triangle (q : ℕ) : orbifoldDefect 0 1 [2,q] = 1 / 2 - 1 / (q : ℚ) := by
  norm_num [orbifoldDefect, bind_pure_comp, List.map_eq_map]
  ring

lemma valid (q : ℕ) (hq : 3 ≤ q) : IsValidNonCocompactSig 0 1 [2,q] := by
  refine ⟨le_rfl, ?_, ?_⟩
  · simp
    omega
  rw [triangle]
  have H : (3 : ℚ) ≤ q := by exact_mod_cast hq
  linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 3) H]

lemma obstruction (q : ℕ) (hq : 3 ≤ q) (d g s : ℕ) (m : List ℕ)
    (hd : 2 ≤ d) (hv : IsValidNonCocompactSig g s m)
    (he : (d : ℚ) * orbifoldDefect g s m = orbifoldDefect 0 1 [2,q]) : q = 6 := by
  rw [triangle] at he
  have H : (3 : ℚ) ≤ q := by exact_mod_cast hq
  have J : (2 : ℚ) ≤ d := by exact_mod_cast hd
  have K : 0 < (1 : ℚ) / q := by positivity
  have L : orbifoldDefect g s m < 1 / 4 := by
    nlinarith [mul_le_mul_of_nonneg_right J hv.2.2.le]
  rw [smallDef g s m hv L] at he
  have D : (d : ℚ) < 3 := by linarith
  have D' : d < 3 := by exact_mod_cast D
  have D2 : d = 2 := by omega
  subst d
  norm_num at he
  have W : (1 : ℚ) / q = 1 / 6 := by norm_num; linarith
  have U : (q : ℚ) = 6 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)] at W
    linarith
  exact_mod_cast U

end CuspProof

open CuspProof

theorem OMA.solution : type_of% @OMA.S_mo_145385.main := by
  refine ⟨shim, ⟨⟨1, zero_lt_one, tz⟩, mz⟩, ⟨?_, ?_⟩, ⟨?_, compareShift⟩,
    ?_, ⟨valid 3 le_rfl, by rw [triangle]; norm_num⟩, ?_⟩
  · intro a ha
    exact ⟨⟨a * a, mul_pos ha ha, width a 0 ha⟩, maximal _⟩
  · intro a b ha hb h
    exact le_antisymm (compareWidth b a hb ha h.symm) (compareWidth a b ha hb h)
  · intro b
    exact ⟨by simpa using width 1 b zero_lt_one, maximal _⟩
  · intro g s m hv
    by_cases h : orbifoldDefect g s m < 1 / 4
    · exact (smallDef g s m hv h).ge
    · linarith
  · intro q hq
    refine ⟨valid q hq, ?_, ?_⟩
    · rintro ⟨d, g, s, m, hd, hv, he⟩
      exact obstruction q hq d g s m hd hv he
    · rintro rfl
      exact ⟨2, 0, 1, [2,3], le_rfl, valid 3 le_rfl, by rw [triangle, triangle]; norm_num⟩

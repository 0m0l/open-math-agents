import OMAStatements.S_mo_182255
import Mathlib

/-!
Glue two unit triangles by half turns. Every pair of points can be joined
through the seam with length at most four. Shrinking the scale contradicts
the distance between the quarter and three-quarter heights.
-/

open OMA.S_mo_182255.FlatGluing in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_182255.main) := by
  intro h
  let F : Face := ⟨(1,0), (0,1), by norm_num⟩
  let m : Edge 2 → Edge 2 := fun e => (1 - e.1, e.2)
  have hc : ∀ e : Edge 2, ∃ b : Plane, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ t : Interval, F.pos (side (m e).2 (rev t)) = b + s • F.pos (side e.2 t) := by
    rintro ⟨i,j⟩
    refine ⟨if j = 0 then (1,0) else if j = 1 then (1,1) else (0,1), -1, Or.inr rfl, ?_⟩
    intro t
    fin_cases j <;> ext <;> simp [m, Face.pos, F, side, rev] <;> ring
  let P : Pattern := {
    n := 2
    positive := by decide
    face := fun _ => F
    mate := m
    twice := by intro e; exact Prod.ext (sub_sub_cancel 1 e.1) rfl
    different := by unfold m; decide
    compatible := hc
    connected := by
      intro i j
      by_cases hij : i = j
      · subst j
        exact .refl
      · apply Relation.ReflTransGen.single
        refine ⟨0, ?_⟩
        revert hij
        fin_cases i <;> fin_cases j <;> decide }
  have bound (p q : Delta) : euclid (F.pos p) (F.pos q) ≤ 2 := by
    obtain ⟨a,b,c⟩ := p.property
    obtain ⟨d,e,f⟩ := q.property
    simp only [euclid, Face.pos, F, mul_one, mul_zero, add_zero, zero_add]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    have aux (x : ℝ) (l : -1 ≤ x) (u : x ≤ 1) : x^2 ≤ 1 := by
      nlinarith
    nlinarith [aux (p.val.1 - q.val.1) (by linarith) (by linarith),
      aux (p.val.2 - q.val.2) (by linarith) (by linarith)]
  have nonneg {x y : Surface P} {a : ℝ} (ha : Chain P x y a) : 0 ≤ a := by
    induction ha with
    | line => exact Real.sqrt_nonneg _
    | join _ _ ih ik => exact add_nonneg ih ik
  have diam (x y : Surface P) : sInf {a | Chain P x y a} ≤ 4 := by
    refine Quot.inductionOn x ?_
    rintro ⟨i,p⟩
    refine Quot.inductionOn y ?_
    rintro ⟨j,q⟩
    change sInf {a | Chain P (point P i p) (point P j q) a} ≤ 4
    have aux {a : ℝ} (ha : Chain P (point P i p) (point P j q) a) (hle : a ≤ 4) :
        sInf {b | Chain P (point P i p) (point P j q) b} ≤ 4 :=
      le_trans (csInf_le ⟨0, fun _ hb => nonneg hb⟩ ha) hle
    by_cases hij : i = j
    · subst j
      exact aux (.line i p q) ((bound p q).trans (by norm_num))
    have hm : (P.mate (i,0)).1 = j := by
      exact (show ∀ a b : Fin 2, a ≠ b → 1 - a = b by decide) i j hij
    let t : Interval := ⟨0, by simp⟩
    have eq : point P i (side 0 t) = point P j (side 0 (rev t)) := by
      apply Quot.sound
      exact ⟨(i,0), t, rfl, Prod.ext hm.symm rfl⟩
    have l := Chain.line (P := P) i p (side 0 t)
    rw [eq] at l
    exact aux (.join l (.line j _ q))
      ((add_le_add (bound p (side 0 t)) (bound (side 0 (rev t)) q)).trans (by norm_num))
  obtain ⟨K,hK,H⟩ := h P
  obtain ⟨w,hw,_,L,_,f,hf⟩ := H P ⟨Homeomorph.refl _⟩ (K/16) (by positivity)
  let u : Set.Ioo (0 : ℝ) w := ⟨w/4, by constructor <;> linarith⟩
  let v : Set.Ioo (0 : ℝ) w := ⟨3*w/4, by constructor <;> linarith⟩
  obtain ⟨z,hz⟩ := (hf 0 0 u v).1
  have low : w/2 ≤ euclid (0,u.val) (0 + z * L,v.val) := by
    apply Real.le_sqrt_of_sq_le
    change (w/2)^2 ≤ (0 - (0 + z * L))^2 + (w/4 - 3*w/4)^2
    nlinarith [sq_nonneg (0 - (0 + (z : ℝ) * L))]
  dsimp only at hz
  rw [hz] at low
  unfold rho at low
  linarith [mul_le_mul_of_nonneg_left (diam (f 0 u) (f 0 v)) (show 0 ≤ K/16 by positivity)]

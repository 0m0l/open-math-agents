import OMAStatements.S_mo_359735
import Mathlib
open MeasureTheory Set OMA.S_mo_359735
set_option maxHeartbeats 2000000 in
private lemma section_eq (e : Oval) (hL : 0 < e.major) (hK : 0 < e.major^2-e.hx^2-e.hy^2) (x y : ℝ) : filled e (x,y) ↔ y ∈ Icc (bounds e x).1 (bounds e x).2 := by
  let X := x-e.mx
  let Y := y-e.my
  let h := e.hx
  let k := e.hy
  let L := e.major
  let A := L^2-k^2
  let D := L^2*(L^2-h^2-k^2)*(A/4-X^2)
  let r := Real.sqrt ((X+h/2)^2+(Y+k/2)^2)
  let s := Real.sqrt ((X-h/2)^2+(Y-k/2)^2)
  have hr : r^2 = (X+h/2)^2+(Y+k/2)^2 := Real.sq_sqrt (by positivity)
  have hs : s^2 = (X-h/2)^2+(Y-k/2)^2 := Real.sq_sqrt (by positivity)
  have hk : 0 < L^2-h^2-k^2 := hK
  have ha : 0 < A := by dsimp [A]; nlinarith [sq_nonneg h]
  have H : (r-s)^2 ≤ h^2+k^2 := by
    have p : (r*s)^2-((X+h/2)*(X-h/2)+(Y+k/2)*(Y-k/2))^2 ≥ 0 := by rw [mul_pow,hr,hs]; nlinarith [sq_nonneg ((X+h/2)*(Y-k/2)-(Y+k/2)*(X-h/2))]
    have q : 0 ≤ r*s := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have z : (X+h/2)*(X-h/2)+(Y+k/2)*(Y-k/2) ≤ r*s := by nlinarith [sq_nonneg ((X+h/2)*(X-h/2)+(Y+k/2)*(Y-k/2)-r*s), mul_nonneg q (show 0 ≤ r*s by exact q)]
    nlinarith
  have hp : 0 < L^2-(r-s)^2 := by linarith
  have ident : D-(A*Y-h*k*X)^2 = A/4*((L^2-(r+s)^2)*(L^2-(r-s)^2)) := by
    calc
      _ = A/4*((L^2-r^2-s^2)^2-4*r^2*s^2) := by rw [hr,hs]; dsimp [D,A]; ring
      _ = _ := by ring
  have eqv : r+s ≤ L ↔ (A*Y-h*k*X)^2 ≤ D := by
    have rs : 0 ≤ r+s := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    constructor
    · intro u; have v : 0 ≤ L^2-(r+s)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr u) (show 0 ≤ L+(r+s) by linarith)]
      linarith [mul_nonneg (show 0 ≤ A/4 by positivity) (mul_nonneg v hp.le)]
    · intro u; by_contra! v
      have w : L^2-(r+s)^2 < 0 := by nlinarith [mul_pos (sub_pos.mpr v) (show 0 < L+(r+s) by linarith)]
      linarith [mul_neg_of_pos_of_neg (show 0 < A/4 by positivity) (mul_neg_of_neg_of_pos w hp)]
  change r+s ≤ L ↔ _
  rw [eqv]; let B : ℝ × ℝ := if D < 0 then (1,0) else (e.my+(h*k*X-Real.sqrt D)/A,e.my+(h*k*X+Real.sqrt D)/A)
  change _ ↔ B.1 ≤ y ∧ y ≤ B.2
  dsimp only [B]
  split_ifs with hd
  · change _ ↔ 1 ≤ y ∧ y ≤ 0
    constructor
    · intro u; exfalso; linarith only [u,hd,sq_nonneg (A*Y-h*k*X)]
    · rintro ⟨u,v⟩; linarith only [u,v]
  · change _ ↔ e.my+_ ≤ y ∧ y ≤ e.my+_
    have hd' := Real.sq_sqrt (le_of_not_gt hd)
    have hnn := Real.sqrt_nonneg D
    rw [← le_sub_iff_add_le', ← sub_le_iff_le_add', div_le_iff₀ ha, le_div_iff₀ ha]
    change _ ↔ h*k*X-Real.sqrt D ≤ Y*A ∧ Y*A ≤ h*k*X+Real.sqrt D
    calc
      _ ↔ (A*Y-h*k*X)^2 ≤ (Real.sqrt D)^2 := by rw [hd']
      _ ↔ _ := by rw [sq_le_sq, abs_of_nonneg hnn, abs_le]; constructor <;> intro u <;> constructor <;> linarith only [u.1,u.2]

theorem OMA.solution : type_of% @OMA.S_mo_359735.main := by
  intro a b c ha hb hc hab hbc hca
  unfold areaFromSides
  have hm (e : Oval) : MeasurableSet {p | filled e p} := by unfold filled; apply measurableSet_le <;> fun_prop
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply (show MeasurableSet (common (abOval a b c) (bcOval a b c) (caOval a b c)) from (hm _).inter ((hm _).inter (hm _)))]
  apply lintegral_congr
  intro x
  let X := apexX a b c
  let Y := apexY a b c
  have hx : 2*c*X = b^2+c^2-a^2 := by dsimp [X,apexX]; field_simp
  have p : 0 < b-X := by apply pos_of_mul_pos_right (a := 2*c) _ (by positivity); nlinarith [mul_pos (show 0 < a-b+c by linarith) (show 0 < a+b-c by linarith)]
  have q : 0 < b+X := by apply pos_of_mul_pos_right (a := 2*c) _ (by positivity); nlinarith [mul_pos (show 0 < b+c-a by linarith) (show 0 < b+c+a by linarith)]
  have hy : Y^2 = b^2-X^2 := Real.sq_sqrt (by nlinarith [mul_pos p q])
  let E := abOval a b c
  let F := bcOval a b c
  let G := caOval a b c
  have he : 0 < E.major^2-E.hx^2-E.hy^2 := by change 0 < (a+b)^2-(c-0)^2-(0-0)^2; nlinarith [mul_pos (sub_pos.mpr hab) (show 0 < a+b+c by positivity)]
  have hf : 0 < F.major^2-F.hx^2-F.hy^2 := by change 0 < (b+c)^2-(X-c)^2-(Y-0)^2; nlinarith [mul_pos (sub_pos.mpr hbc) (show 0 < b+c+a by positivity)]
  have hg : 0 < G.major^2-G.hx^2-G.hy^2 := by change 0 < (c+a)^2-(0-X)^2-(0-Y)^2; nlinarith [mul_pos (sub_pos.mpr hca) (show 0 < c+a+b by positivity)]
  have eqs : Prod.mk x ⁻¹' common E F G = Icc (max (bounds E x).1 (max (bounds F x).1 (bounds G x).1)) (min (bounds E x).2 (min (bounds F x).2 (bounds G x).2)) := by
    ext y
    change (filled E (x,y) ∧ filled F (x,y) ∧ filled G (x,y)) ↔ _
    rw [section_eq E (show 0 < a+b by positivity) he, section_eq F (show 0 < b+c by positivity) hf, section_eq G (show 0 < c+a by positivity) hg]; simp only [mem_Icc,max_le_iff,le_min_iff]; tauto
  rw [eqs, Real.volume_Icc]; rfl

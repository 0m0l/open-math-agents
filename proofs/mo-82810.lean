import OMAStatements.S_mo_82810
import Mathlib

namespace OMA.Aux82810

open Polynomial

abbrev R := Polynomial (ZMod 2)

lemma two_eq : (2 : R) = 0 := CharTwo.two_eq_zero

def A : Type := R × R

noncomputable instance instACG : AddCommGroup A := inferInstanceAs (AddCommGroup (R × R))

def mk (f g : R) : A := (f, g)
def p1 (v : A) : R := Prod.fst v
def p2 (v : A) : R := Prod.snd v

lemma ext' {v w : A} (h1 : p1 v = p1 w) (h2 : p2 v = p2 w) : v = w := Prod.ext h1 h2

lemma p1_mk (f g : R) : p1 (mk f g) = f := rfl
lemma p2_mk (f g : R) : p2 (mk f g) = g := rfl
lemma p1_add (v w : A) : p1 (v + w) = p1 v + p1 w := rfl
lemma p2_add (v w : A) : p2 (v + w) = p2 v + p2 w := rfl
lemma p1_sub (v w : A) : p1 (v - w) = p1 v - p1 w := rfl
lemma p2_sub (v w : A) : p2 (v - w) = p2 v - p2 w := rfl
lemma p1_neg (v : A) : p1 (-v) = - p1 v := rfl
lemma p2_neg (v : A) : p2 (-v) = - p2 v := rfl
lemma p1_zero : p1 (0 : A) = 0 := rfl
lemma p2_zero : p2 (0 : A) = 0 := rfl

noncomputable def rho (v : A) : R := X * p1 v ^ 2 + (X ^ 2 + 1) * p2 v ^ 2

lemma rho_add (v w : A) : rho (v + w) = rho v + rho w := by
  unfold rho
  rw [p1_add, p2_add]
  linear_combination (X * p1 v * p1 w + (X ^ 2 + 1) * p2 v * p2 w) * two_eq

lemma rho_zero : rho (0 : A) = 0 := by
  unfold rho
  rw [p1_zero, p2_zero]
  ring

lemma rho_neg (v : A) : rho (-v) = rho v := by
  unfold rho
  rw [p1_neg, p2_neg]
  ring

noncomputable def sm (p : R) (w : A) : A := mk (p * p1 w) (p * p2 w)

lemma rho_sm (p : R) (w : A) : rho (sm p w) = p ^ 2 * rho w := by
  unfold rho sm
  rw [p1_mk, p2_mk]
  ring

noncomputable instance instRing : NonUnitalNonAssocRing A :=
  { instACG with
    mul := fun v w => sm (rho v) w
    left_distrib := fun a b c => ext' (mul_add _ _ _) (mul_add _ _ _)
    right_distrib := fun a b c => by
      show sm (rho (a + b)) c = sm (rho a) c + sm (rho b) c
      rw [rho_add]
      exact ext' (add_mul _ _ _) (add_mul _ _ _)
    zero_mul := fun a => by
      show sm (rho 0) a = 0
      rw [rho_zero]
      exact ext' (zero_mul _) (zero_mul _)
    mul_zero := fun a => ext' (mul_zero _) (mul_zero _) }

lemma mul_def (v w : A) : v * w = sm (rho v) w := rfl

lemma rho_mul (v w : A) : rho (v * w) = rho v ^ 2 * rho w := by
  rw [mul_def, rho_sm]

noncomputable def e1 : A := mk 1 0
noncomputable def e2 : A := mk 0 1

lemma rho_e1 : rho e1 = X := by
  unfold rho e1
  rw [p1_mk, p2_mk]
  ring

lemma rho_e2 : rho e2 = X ^ 2 + 1 := by
  unfold rho e2
  rw [p1_mk, p2_mk]
  ring

lemma decomp (w : A) : w = e2 * w - e1 * (e1 * w) := by
  rw [mul_def, mul_def, mul_def, rho_e1, rho_e2]
  refine ext' ?_ ?_
  · rw [p1_sub]
    show p1 w = (X ^ 2 + 1) * p1 w - X * (X * p1 w)
    ring
  · rw [p2_sub]
    show p2 w = (X ^ 2 + 1) * p2 w - X * (X * p2 w)
    ring

lemma sq_top : AddSubgroup.closure (Set.range fun ab : A × A => ab.1 * ab.2) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  rw [decomp w]
  exact AddSubgroup.sub_mem _ (AddSubgroup.subset_closure ⟨(e2, w), rfl⟩)
    (AddSubgroup.subset_closure ⟨(e1, e1 * w), rfl⟩)

lemma fg (s : Set A) (h1 : e1 ∈ s) (h2 : e2 ∈ s) : NonUnitalSubring.closure s = ⊤ := by
  have m1 : e1 ∈ NonUnitalSubring.closure s := NonUnitalSubring.subset_closure h1
  have m2 : e2 ∈ NonUnitalSubring.closure s := NonUnitalSubring.subset_closure h2
  have hX : ∀ w ∈ NonUnitalSubring.closure s, sm X w ∈ NonUnitalSubring.closure s := by
    intro w hw
    have h := (NonUnitalSubring.closure s).mul_mem m1 hw
    rw [mul_def, rho_e1] at h
    exact h
  have key : ∀ p : R, mk p 0 ∈ NonUnitalSubring.closure s ∧
      mk 0 p ∈ NonUnitalSubring.closure s := by
    intro p
    induction p using Polynomial.induction_on with
    | C a =>
      have ha : a = 0 ∨ a = 1 := by
        fin_cases a
        · left; rfl
        · right; rfl
      rcases ha with rfl | rfl
      · rw [map_zero]
        exact ⟨(NonUnitalSubring.closure s).zero_mem, (NonUnitalSubring.closure s).zero_mem⟩
      · rw [map_one]
        exact ⟨m1, m2⟩
    | add p q hp hq =>
      exact ⟨(NonUnitalSubring.closure s).add_mem hp.1 hq.1,
        (NonUnitalSubring.closure s).add_mem hp.2 hq.2⟩
    | monomial n a ih =>
      have e : ∀ q : R, mk (C a * X ^ (n + 1)) 0 = sm X (mk (C a * X ^ n) 0) ∧
          mk 0 (C a * X ^ (n + 1)) = sm X (mk 0 (C a * X ^ n)) := by
        intro q
        constructor
        · refine ext' ?_ ?_
          · show C a * X ^ (n + 1) = X * (C a * X ^ n)
            ring
          · show (0 : R) = X * 0
            ring
        · refine ext' ?_ ?_
          · show (0 : R) = X * 0
            ring
          · show C a * X ^ (n + 1) = X * (C a * X ^ n)
            ring
      rw [(e 0).1, (e 0).2]
      exact ⟨hX _ ih.1, hX _ ih.2⟩
  rw [eq_top_iff]
  intro w _
  have e : w = mk (p1 w) 0 + mk 0 (p2 w) := by
    refine ext' ?_ ?_
    · show p1 w = p1 w + 0
      ring
    · show p2 w = 0 + p2 w
      ring
  rw [e]
  exact (NonUnitalSubring.closure s).add_mem (key _).1 (key _).2

lemma not_unit (v : A) : ¬ IsUnit (rho v) := by
  intro h
  obtain ⟨r, hr, hC⟩ := Polynomial.isUnit_iff.1 h
  have hd : derivative (rho v) = p1 v ^ 2 := by
    unfold rho
    have hC2 : (C (2 : ZMod 2) : R) = 0 := by
      rw [show (2 : ZMod 2) = 0 by decide, map_zero]
    simp only [derivative_add, derivative_mul, derivative_X, derivative_pow, derivative_one]
    push_cast
    linear_combination (X * p1 v * derivative (p1 v) + X * p2 v ^ 2 +
      (X ^ 2 + 1) * p2 v * derivative (p2 v)) * hC2
  rw [← hC, derivative_C] at hd
  have h1 : p1 v = 0 := by
    have h2 : p1 v ^ 2 = 0 := hd.symm
    exact pow_eq_zero_iff (two_ne_zero) |>.1 h2
  have h3 : eval 1 (rho v) = 0 := by
    unfold rho
    rw [h1]
    simp only [eval_add, eval_mul, eval_X, eval_pow, eval_one, eval_zero]
    have h4 : (1 : ZMod 2) ^ 2 + 1 = 0 := by decide
    rw [h4]
    ring
  rw [← hC, eval_C] at h3
  rw [h3] at hr
  exact not_isUnit_zero hr

noncomputable def idl (x : A) : TwoSidedIdeal A :=
  TwoSidedIdeal.mk' {v | rho x ∣ rho v}
    (by
      show rho x ∣ rho 0
      rw [rho_zero]
      exact dvd_zero _)
    (by
      intro a b ha hb
      show rho x ∣ rho (a + b)
      rw [rho_add]
      exact dvd_add ha hb)
    (by
      intro a ha
      show rho x ∣ rho (-a)
      rw [rho_neg]
      exact ha)
    (by
      intro a b hb
      show rho x ∣ rho (a * b)
      rw [rho_mul]
      exact Dvd.dvd.mul_left hb _)
    (by
      intro a b ha
      show rho x ∣ rho (a * b)
      rw [rho_mul, pow_two, mul_assoc]
      exact Dvd.dvd.mul_right ha _)

lemma mem_idl (x v : A) : v ∈ idl x ↔ rho x ∣ rho v := by
  unfold idl
  rw [TwoSidedIdeal.mem_mk']
  rfl

end OMA.Aux82810

open OMA.Aux82810 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82810.main) := by
  intro h
  obtain ⟨_, _, h3⟩ := h
  have hfg : ∃ s : Finset A, NonUnitalSubring.closure (s : Set A) = ⊤ := by
    classical
    exact ⟨{e1, e2}, fg _ (by simp) (by simp)⟩
  obtain ⟨x, hx⟩ := h3 A hfg sq_top
  have htop := hx (idl x) ((mem_idl x x).2 dvd_rfl)
  have m1 : e1 ∈ idl x := by
    rw [htop]
    exact TwoSidedIdeal.mem_top A
  have m2 : e2 ∈ idl x := by
    rw [htop]
    exact TwoSidedIdeal.mem_top A
  rw [mem_idl, rho_e1] at m1
  rw [mem_idl, rho_e2] at m2
  have hone : rho x ∣ 1 := by
    have h5 := dvd_sub m2 (Dvd.dvd.mul_left m1 Polynomial.X)
    have h6 : (Polynomial.X ^ 2 + 1 - Polynomial.X * Polynomial.X : R) = 1 := by ring
    rw [h6] at h5
    exact h5
  exact not_unit x (isUnit_of_dvd_one hone)

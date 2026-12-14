import OMAStatements.S_mo_298698
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

open OMA.S_mo_298698 Polynomial

namespace OMA.P_mo_298698

lemma bound_aux (us ps : List (Polynomial Int)) (n a : Int)
    (h : IsSimultaneousRootMod ps n a) :
    n ∣ ((List.zipWith (· * ·) us ps).sum).eval a := by
  induction us generalizing ps with
  | nil => simp
  | cons u us ih =>
    cases ps with
    | nil => simp
    | cons f fs =>
      simp only [List.zipWith_cons_cons, List.sum_cons, eval_add, eval_mul]
      exact dvd_add (dvd_mul_of_dvd_right (h f (by simp)) _) (ih fs (fun x hx => h x (by simp [hx])))

lemma bound (ps : List (Polynomial Int)) (R : Nat) (hb : HasResultantBound ps R)
    (n a : Int) (h : IsSimultaneousRootMod ps n a) : n ∣ (R : Int) := by
  obtain ⟨_, us, _, hu⟩ := hb
  simpa [hu] using bound_aux us ps n a h

lemma root_dvd (ps : List (Polynomial Int)) (g : Polynomial Int)
    (hg : ∀ f ∈ ps, g ∣ f) (n a : Int) (h : n ∣ g.eval a) :
    IsSimultaneousRootMod ps n a := by
  intro f hf
  obtain ⟨k, rfl⟩ := hg f hf
  rw [eval_mul]
  exact dvd_mul_of_dvd_left h _

lemma schur (g : Polynomial Int) (hg : 1 ≤ g.natDegree) (N : Nat) :
    ∃ q : Nat, q.Prime ∧ N < q ∧ ∃ a : Int, (q : Int) ∣ g.eval a := by
  have hb : ∃ b : Int, g.eval b ≠ 0 := by
    by_contra! hh
    have hz := Polynomial.zero_of_eval_zero g hh
    simp [hz] at hg
  obtain ⟨b, hb⟩ := hb
  let c := g.eval b
  let F : Int := (N.factorial : Int)
  have hc : c ≠ 0 := hb
  have hF : F ≠ 0 := by
    dsimp [F]
    exact_mod_cast Nat.factorial_ne_zero N
  let P : Polynomial Int := g.comp (C (c * F) * X + C b)
  have hP : 1 ≤ P.natDegree := by
    dsimp [P]
    rw [natDegree_comp, natDegree_add_C, natDegree_C_mul_X _ (mul_ne_zero hc hF), mul_one]
    exact hg
  have hx : ∃ x : Int, P.eval x ≠ c ∧ P.eval x ≠ -c := by
    by_contra! hh
    have hz : (P - C c) * (P + C c) = 0 := by
      apply Polynomial.zero_of_eval_zero
      intro x
      by_cases he : P.eval x = c
      · simp [he]
      · simp [hh x he]
    rcases mul_eq_zero.mp hz with hz | hz
    · have hp := sub_eq_zero.mp hz
      simp [hp] at hP
    · have hp : P = -C c := eq_neg_of_add_eq_zero_left hz
      simp [hp] at hP
  obtain ⟨x, hx₁, hx₂⟩ := hx
  let a := c * F * x + b
  have he : P.eval x = g.eval a := by simp [P, a]
  obtain ⟨k, hk⟩ := g.sub_dvd_eval_sub a b
  have hk' : g.eval a = c * (1 + F * x * k) := by
    change g.eval a - c = (a - b) * k at hk
    dsimp [a] at hk
    linear_combination hk
  let v : Int := 1 + F * x * k
  have hv : v.natAbs ≠ 1 := by
    intro hv
    have hv' := Int.natAbs_eq v
    rw [hv] at hv'
    rcases hv' with hv' | hv'
    · apply hx₁
      rw [he, hk']
      change c * v = c
      rw [hv']; simp
    · apply hx₂
      rw [he, hk']
      change c * v = -c
      rw [hv']; ring
  obtain ⟨q, hq, hqv⟩ := Nat.exists_prime_and_dvd hv
  have hqv' : (q : Int) ∣ v := Int.natCast_dvd.mpr hqv
  refine ⟨q, hq, ?_, a, ?_⟩
  · by_contra! hle
    have hd : (q : Int) ∣ F := by
      dsimp [F]
      exact_mod_cast Nat.dvd_factorial hq.pos hle
    have h1 := dvd_sub hqv' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd x) k)
    have h2 : (q : Int) ∣ (1 : Int) := by simpa [v] using h1
    have h3 : q ∣ 1 := by exact_mod_cast h2
    exact hq.ne_one (Nat.dvd_one.mp h3)
  · rw [hk']
    exact dvd_mul_of_dvd_right hqv' _

lemma lift_root (g : Polynomial Int) (p : Nat) (a₀ : Int)
    (ha : (p : Int) ∣ g.eval a₀) (hc : IsCoprime (g.derivative.eval a₀) (p : Int)) :
    ∀ m : Nat, ∃ a : Int, (p : Int) ^ (m+1) ∣ g.eval a ∧
      IsCoprime (g.derivative.eval a) (p : Int) := by
  intro m
  induction m with
  | zero => exact ⟨a₀, by simpa using ha, hc⟩
  | succ m ih =>
    obtain ⟨a, ⟨k, hk⟩, u, v, huv⟩ := ih
    let t : Int := (p : Int)^m
    let y : Int := (p : Int) * t * (-k*u)
    have hp : (p : Int)^(m+1) = (p : Int)*t := by simp [t, pow_succ', mul_comm]
    obtain ⟨z, hz⟩ := g.exists_mul_sq_add_linear_part_eq_eval_add a y
    obtain ⟨w, hw⟩ := g.derivative.sub_dvd_eval_sub (a+y) a
    refine ⟨a+y, ?_, u, v-u*t*(-k*u)*w, ?_⟩
    · refine ⟨z*t*(k*u)^2 + k*v, ?_⟩
      rw [pow_succ, hp, ← hz, hk, hp]
      dsimp [y]
      linear_combination -((p : Int)*t*k)*huv
    · simp only [add_sub_cancel_left] at hw
      dsimp [y] at hw
      linear_combination u*hw + huv

end OMA.P_mo_298698

open OMA.P_mo_298698

theorem OMA.solution : type_of% @OMA.S_mo_298698.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    induction s with
    | nil => simp [toPoly, derivSparse]
    | cons x xs ih =>
      obtain ⟨c,d⟩ := x
      simp [toPoly, derivSparse] at ih
      cases d <;> simp [toPoly, derivSparse, derivative_add, derivative_C_mul_X_pow, ih, mul_assoc]
  · intro ps R hb
    refine ⟨bound ps R hb, ?_⟩
    rintro rfl n hn a h
    have hd := bound ps 1 hb n a h
    have h1 : n ∣ 1 := by exact_mod_cast hd
    have := Nat.dvd_one.mp h1
    omega
  · rintro ps ⟨g,hg,hdiv⟩ N
    obtain ⟨q,hq,hN,a,ha⟩ := schur g hg N
    exact ⟨q,hq,hN,a,root_dvd ps g hdiv q a ha⟩
  · intro ps R hb p hp
    refine ⟨R, ?_⟩
    intro e he a ha
    have hd := bound ps R hb ((p : Int)^e) a ha
    have hd' : p^e ∣ R := by exact_mod_cast hd
    exact (not_lt_of_ge (Nat.le_of_dvd hb.1 hd')) (lt_of_le_of_lt he (Nat.lt_pow_self hp))
  · intro ps g hg p hp a₀ ha hc e he
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
    obtain ⟨a,ha',_⟩ := lift_root g p a₀ ha hc m
    exact ⟨a,root_dvd ps g hg _ a ha'⟩
  · refine ⟨⟨X^2+1, ?_, ?_⟩, ?_, ?_⟩
    · change 1 ≤ (X^2 + C (1 : Int)).natDegree
      rw [natDegree_X_pow_add_C]
      decide
    · intro f hf
      simp [falseNegPolys] at hf
      rcases hf with rfl | rfl
      · exact dvd_refl _
      · exact dvd_mul_right _ _
    · intro a h
      have hd := h (X^2+1) (by simp [falseNegPolys])
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hd
      have hn : ∀ x : ZMod 3, x^2+1 ≠ 0 := by decide
      apply hn (a : ZMod 3)
      simpa using hz
    · intro a h
      have hd := h (X^2+1) (by simp [falseNegPolys])
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr hd
      have hn : ∀ x : ZMod 4, x^2+1 ≠ 0 := by decide
      apply hn (a : ZMod 4)
      simpa using hz
  · refine ⟨⟨by decide, [-3,2], by decide, ?_⟩, ?_, ?_⟩
    · simp [falsePosPolys, C_eq_natCast]
      ring
    · intro f hf
      simp [falsePosPolys] at hf
      rcases hf with rfl | rfl <;> norm_num
    · intro a h
      have h1 := h (2*X) (by simp [falsePosPolys])
      have h2 := h (3*X+1) (by simp [falsePosPolys])
      simp at h1 h2
      omega

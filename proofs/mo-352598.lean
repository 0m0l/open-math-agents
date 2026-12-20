import OMAStatements.S_mo_352598
import Mathlib

namespace OMA.MO352598

open OMA.S_mo_352598

open OMA.S_mo_352598

theorem main' : 
    ((bilin2 alpha1 alpha1 = 4 ∧ bilin2 alpha0 alpha0 = 4 ∧ bilin2 alpha0 alpha1 = -4 ∧
        bilin2 delta delta = 0 ∧ bilin2 delta alpha1 = 0 ∧ bilin2 delta alpha0 = 0 ∧
        2 * bilin2 rho alpha1 = bilin2 alpha1 alpha1 ∧
        2 * bilin2 rho alpha0 = bilin2 alpha0 alpha0) ∧
      (∀ lam : Wt, IsNonCritical lam ↔ lam.1 ≠ -2) ∧
      (∀ μ ν : Wt,
        refl1 (refl1 μ) = μ ∧ refl0 (refl0 μ) = μ ∧
        bilin2 (refl1 μ) (refl1 ν) = bilin2 μ ν ∧
        bilin2 (refl0 μ) (refl0 ν) = bilin2 μ ν) ∧
      (∀ m : Nat, ∀ k ell d : Int,
        dotIterTrans m (k, ell, d) =
          (k, ell + 2 * (m : Int) * (k + 2),
           d - (m : Int) * (m : Int) * (k + 2) - (m : Int) * (ell + 1))) ∧
      (∀ lam : Wt, IsNonCritical lam → ∀ m : Nat, 1 ≤ m →
        ∀ r : Int, dotIterTrans m lam ≠ wtSub lam (wtSmul r delta)) ∧
      (∀ m : Nat, dotIterTrans m (-2, 0, 0) = wtSub (-2, 0, 0) (wtSmul (m : Int) delta))) ∧
    ((∀ k ell : Int, k ≠ -2 → ∀ v : Vec2, singOp1 k ell v = (0, 0) → v = (0, 0)) ∧
      (∀ k ell : Int, k ≠ -2 → ∀ v : Vec6,
        singOp2 k ell v = (0, 0, 0, 0, 0, 0) → v = (0, 0, 0, 0, 0, 0))) ∧
    (¬ IsNonCritical (-2, 0, 0) ∧
      (∃ u : Vec2, u ≠ (0, 0) ∧ singOp1 (-2) 0 u = (0, 0)) ∧
      (∃ v₁ v₂ : Vec6,
        singOp2 (-2) 0 v₁ = (0, 0, 0, 0, 0, 0) ∧
        singOp2 (-2) 0 v₂ = (0, 0, 0, 0, 0, 0) ∧
        ∀ c₁ c₂ : Int, linComb6 c₁ v₁ c₂ v₂ = (0, 0, 0, 0, 0, 0) → c₁ = 0 ∧ c₂ = 0))
    := by
  have T3 : ∀ (a b c a' b' c' : Int), a = a' → b = b' → c = c' →
      ((a, b, c) : Int × Int × Int) = (a', b', c') := by
    intro a b c a' b' c' h1 h2 h3
    rw [h1, h2, h3]
  have hNC : ∀ (lam : OMA.S_mo_352598.Wt) (m : Int),
      2 * OMA.S_mo_352598.bilin2 (OMA.S_mo_352598.wtAdd lam OMA.S_mo_352598.rho) (OMA.S_mo_352598.wtSmul m OMA.S_mo_352598.delta)
        - OMA.S_mo_352598.bilin2 (OMA.S_mo_352598.wtSmul m OMA.S_mo_352598.delta) (OMA.S_mo_352598.wtSmul m OMA.S_mo_352598.delta) = 4 * (lam.1 + 2) * m := by
    rintro ⟨a, b, c⟩ m
    show 2 * (2 * ((a + 2) * (m * 1) + (c + 0) * (m * 0)) + (b + 1) * (m * 0))
        - (2 * (m * 0 * (m * 1) + m * 1 * (m * 0)) + m * 0 * (m * 0)) = 4 * (a + 2) * m
    ring
  have hA2 : ∀ lam : OMA.S_mo_352598.Wt, OMA.S_mo_352598.IsNonCritical lam ↔ lam.1 ≠ -2 := by
    intro lam
    constructor
    · intro h e
      refine h 1 one_ne_zero ?_
      have k := hNC lam 1
      rw [e] at k
      linarith
    · intro h m hm e
      have k := hNC lam m
      have k2 : (lam.1 + 2) * m = 0 := by linarith
      rcases mul_eq_zero.mp k2 with h1 | h1
      · exact h (by linarith)
      · exact hm h1
  have IT : ∀ (m : Nat) (x y z : Int), OMA.S_mo_352598.iterTrans m (x, y, z)
      = (x, y + 2 * (m : Int) * x, z - (m : Int) * (m : Int) * x - (m : Int) * y) := by
    intro m x y z
    induction m with
    | zero =>
      show ((x, y, z) : Int × Int × Int) = _
      exact T3 _ _ _ _ _ _ rfl (by simp) (by simp)
    | succ m ih =>
      show OMA.S_mo_352598.refl0 (OMA.S_mo_352598.refl1 (OMA.S_mo_352598.iterTrans m (x, y, z))) = _
      rw [ih]
      show ((x, 2 * x - -(y + 2 * (m : Int) * x),
          z - (m : Int) * (m : Int) * x - (m : Int) * y - x + -(y + 2 * (m : Int) * x))
            : Int × Int × Int) = _
      exact T3 _ _ _ _ _ _ rfl (by push_cast; ring) (by push_cast; ring)
  have hA4 : ∀ m : Nat, ∀ k ell d : Int, OMA.S_mo_352598.dotIterTrans m (k, ell, d)
      = (k, ell + 2 * (m : Int) * (k + 2),
          d - (m : Int) * (m : Int) * (k + 2) - (m : Int) * (ell + 1)) := by
    intro m k ell d
    show OMA.S_mo_352598.wtSub (OMA.S_mo_352598.iterTrans m (k + 2, ell + 1, d + 0)) OMA.S_mo_352598.rho = _
    rw [IT]
    show ((k + 2 - 2, ell + 1 + 2 * (m : Int) * (k + 2) - 1,
        d + 0 - (m : Int) * (m : Int) * (k + 2) - (m : Int) * (ell + 1) - 0)
          : Int × Int × Int) = _
    exact T3 _ _ _ _ _ _ (by ring) (by ring) (by ring)
  refine ⟨⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩, hA2, ?_, hA4, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ((a, - -b, c) : Int × Int × Int) = (a, b, c)
      exact T3 _ _ _ _ _ _ rfl (by ring) rfl
    · show ((a, 2 * a - (2 * a - b), c - a + b - a + (2 * a - b)) : Int × Int × Int) = (a, b, c)
      exact T3 _ _ _ _ _ _ rfl (by ring) (by ring)
    · show 2 * (a * f + c * d) + -b * -e = 2 * (a * f + c * d) + b * e
      ring
    · show 2 * (a * (f - d + e) + (c - a + b) * d) + (2 * a - b) * (2 * d - e)
          = 2 * (a * f + c * d) + b * e
      ring
  · rintro ⟨k, ell, d⟩ hnc m hm r e
    have hk : k ≠ -2 := (hA2 (k, ell, d)).mp hnc
    rw [hA4 m k ell d] at e
    have e2 : ell + 2 * (m : Int) * (k + 2) = ell - r * 0 :=
      congrArg (fun w : Int × Int × Int => w.2.1) e
    have hm' : (1 : Int) ≤ (m : Int) := by exact_mod_cast hm
    have e3 : (m : Int) * (k + 2) = 0 := by linarith
    rcases mul_eq_zero.mp e3 with h1 | h1
    · omega
    · exact hk (by linarith)
  · intro m
    rw [hA4 m (-2) 0 0]
    show (((-2 : Int), (0 : Int) + 2 * (m : Int) * (-2 + 2),
        (0 : Int) - (m : Int) * (m : Int) * (-2 + 2) - (m : Int) * (0 + 1)) : Int × Int × Int)
        = ((-2 : Int) - (m : Int) * 0, (0 : Int) - (m : Int) * 0, (0 : Int) - (m : Int) * 1)
    exact T3 _ _ _ _ _ _ (by ring) (by ring) (by ring)
  · rintro k ell hk ⟨a, b⟩ e
    have e1 : -2 * a + (ell + 2) * b = 0 := congrArg Prod.fst e
    have e2 : 2 * a + (k - ell) * b = 0 := congrArg Prod.snd e
    have hk2 : k + 2 ≠ 0 := fun h => hk (by linarith)
    have hb : b = 0 := by
      have h0 : (k + 2) * b = 0 := by linarith
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h hk2
      · exact h
    subst hb
    have ha : a = 0 := by linarith
    subst ha
    rfl
  · rintro k ell hk ⟨v0, v1, v2, v3, v4, v5⟩ e
    have e1 : -2 * v0 + 4 * v1 + (ell + 2) * v2 = 0 :=
      congrArg (fun w : Int × Int × Int × Int × Int × Int => w.1) e
    have e2 : -4 * v1 + v3 + (ell + 2) * v4 = 0 :=
      congrArg (fun w : Int × Int × Int × Int × Int × Int => w.2.1) e
    have e3 : -2 * v4 + (2 * ell + 6) * v5 = 0 :=
      congrArg (fun w : Int × Int × Int × Int × Int × Int => w.2.2.1) e
    have e4 : 2 * v0 - 4 * v1 + (k - ell) * v3 = 0 :=
      congrArg (fun w : Int × Int × Int × Int × Int × Int => w.2.2.2.1) e
    have e5 : 4 * v1 - v2 + (k - ell) * v4 = 0 :=
      congrArg (fun w : Int × Int × Int × Int × Int × Int => w.2.2.2.2.1) e
    have e6 : 2 * v4 + (2 * k - 2 * ell - 2) * v5 = 0 :=
      congrArg (fun w : Int × Int × Int × Int × Int × Int => w.2.2.2.2.2) e
    have hk2 : k + 2 ≠ 0 := fun h => hk (by linarith)
    have h5 : v5 = 0 := by
      have h0 : (k + 2) * v5 = 0 := by linarith
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h hk2
      · exact h
    subst h5
    have h4 : v4 = 0 := by linarith
    subst h4
    have h3 : v3 = 4 * v1 := by linarith
    subst h3
    have h2 : v2 = 4 * v1 := by linarith
    subst h2
    have h1 : v1 = 0 := by
      have h0 : (k + 2) * v1 = 0 := by linarith
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h hk2
      · exact h
    subst h1
    have h0 : v0 = 0 := by linarith
    subst h0
    rfl
  · exact fun h => (hA2 (-2, 0, 0)).mp h rfl
  · exact ⟨(1, 1), by decide, by decide⟩
  · refine ⟨(6, 1, 4, 4, 0, 0), (-6, 0, -6, -6, 3, 1), by decide, by decide, ?_⟩
    intro c₁ c₂ e
    have e2 : c₁ * 1 + c₂ * 0 = 0 :=
      congrArg (fun w : Int × Int × Int × Int × Int × Int => w.2.1) e
    have e6 : c₁ * 0 + c₂ * 1 = 0 :=
      congrArg (fun w : Int × Int × Int × Int × Int × Int => w.2.2.2.2.2) e
    constructor
    · linarith
    · linarith

end OMA.MO352598

theorem OMA.solution : type_of% @OMA.S_mo_352598.main := by
  exact OMA.MO352598.main'

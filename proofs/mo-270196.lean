import OMAStatements.S_mo_270196
import Mathlib.Tactic

open OMA.S_mo_270196

namespace OMA.P_mo_270196

theorem zmod2_key : ∀ a b c : ZMod 2, a + b = c → a = b + c := by decide

theorem p1 (n : ℕ) (A : PoincareDualityData n) (j k : ℕ) (h : j + (k + 1) = n)
    (h' : (j + 1) + k = n) (u : A.H_2_coh k) :
    A.sq1H j (A.pd h' u) =
      A.pd h (A.sq1 k u + A.cup (Nat.add_comm 1 k) A.w1 u) := by
  subst h
  apply A.kronecker_nondeg j
  intro v
  simp only [PoincareDualityData.sq1H, PoincareDualityData.sq1, AddMonoidHom.comp_apply]
  rw [A.kronecker_bock, A.kronecker_pd, A.kronecker_pd, map_add, map_add]
  have hC := A.cartan_sq1 v u
  have hW : A.evalFund (A.redC (j + k + 1) (A.bockC (j + k) (A.cup rfl v u))) =
      A.evalFund (A.cup (by omega : 1 + (j + k) = j + (k + 1)) A.w1 (A.cup rfl v u)) :=
    A.wu_formula (m := j + k) rfl _
  have hA : A.cup (by omega : 1 + (j + k) = j + (k + 1)) A.w1 (A.cup rfl v u) =
      A.cup (rfl : j + (k + 1) = j + (k + 1)) v (A.cup (Nat.add_comm 1 k) A.w1 u) := by
    have e1 := A.cup_assoc (p := 1) (q := j) (r := k) (s := j + 1) (t := j + k) (u := j + (k + 1))
      (by omega) (by omega) rfl (by omega) A.w1 v u
    have e2 := A.cup_comm (p := 1) (q := j) (r := j + 1) (by omega) rfl A.w1 v
    have e3 := A.cup_assoc (p := j) (q := 1) (r := k) (s := j + 1) (t := k + 1) (u := j + (k + 1))
      rfl (by omega) (Nat.add_comm 1 k) rfl v A.w1 u
    rw [← e1, e2, e3]
  rw [hC, map_add, hA] at hW
  exact zmod2_key _ _ _ hW

theorem p2 (n : ℕ) (A : PoincareDualityData n) (j k : ℕ) (h' : (j + 1) + k = n)
    (hA : AlmostPoincareDuality A (j + 1) k h') (x : A.H_Z_coh k) :
    A.cup (Nat.add_comm 1 k) A.w1 (A.redC k x) = 0 := by
  obtain ⟨a, ha⟩ := hA x
  have h : j + (k + 1) = n := by omega
  have e := p1 n A j k h h' (A.redC k x)
  rw [ha] at e
  have z1 : A.bockH j (A.redH (j + 1) a) = 0 := (A.exact_red_bockH j _).mpr ⟨a, rfl⟩
  have z2 : A.bockC k (A.redC k x) = 0 := (A.exact_red_bockC k _).mpr ⟨x, rfl⟩
  simp only [PoincareDualityData.sq1H, PoincareDualityData.sq1, AddMonoidHom.comp_apply,
    z1, z2, map_zero, zero_add] at e
  apply (A.pd h).injective
  rw [map_zero]
  exact e.symm

theorem p3 (n : ℕ) (A : PoincareDualityData n) (j k : ℕ) (h' : (j + 1) + k = n)
    (hT : ∀ a : A.H_Z j, a + a = 0 → a = 0) : AlmostPoincareDuality A (j + 1) k h' := by
  intro x
  have t : A.bockH j (A.pd h' (A.redC k x)) + A.bockH j (A.pd h' (A.redC k x)) = 0 :=
    (A.exact_bock_twoH j _).mp ⟨_, rfl⟩
  obtain ⟨y, hy⟩ := (A.exact_red_bockH j _).mp (hT _ t)
  exact ⟨y, hy.symm⟩

theorem p4 (n : ℕ) (A : PoincareDualityData n) (j k : ℕ) (h' : (j + 1) + k = n)
    (hT : ∀ a : A.H_Z j, (a + a) + (a + a) = 0 → a + a = 0) :
    (AlmostPoincareDuality A (j + 1) k h' ↔
        ∀ x : A.H_Z_coh k, A.cup (Nat.add_comm 1 k) A.w1 (A.redC k x) = 0) := by
  constructor
  · exact p2 n A j k h'
  · intro hw x
    have h : j + (k + 1) = n := by omega
    have e := p1 n A j k h h' (A.redC k x)
    have z2 : A.bockC k (A.redC k x) = 0 := (A.exact_red_bockC k _).mpr ⟨x, rfl⟩
    simp only [PoincareDualityData.sq1H, PoincareDualityData.sq1, AddMonoidHom.comp_apply,
      z2, map_zero, zero_add, hw x] at e
    obtain ⟨y, hy⟩ := (A.exact_two_redH j _).mp e
    have t : A.bockH j (A.pd h' (A.redC k x)) + A.bockH j (A.pd h' (A.redC k x)) = 0 :=
      (A.exact_bock_twoH j _).mp ⟨_, rfl⟩
    rw [← hy] at t
    have hy0 := hT y t
    rw [hy0] at hy
    obtain ⟨b, hb⟩ := (A.exact_red_bockH j _).mp hy.symm
    exact ⟨b, hb.symm⟩

theorem p7 (m : ℕ) (hm : 1 ≤ m) :
      (∀ k (x : ℤ), rpBoundary m k (rpBoundary m (k + 1) x) = 0) ∧
      (∀ k (x : ℤ), rpCoboundary m (k + 1) (rpCoboundary m k x) = 0) ∧
      (∀ k, k ≤ 2 * m →
        ((∀ x : rpCohomZ m k, ∃ a : rpHomZ m (2 * m - k),
            rpCohomRed m k x = rpHomRed m (2 * m - k) a) ↔
          (k % 2 = 1 ∨ k = 2 * m))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k x
    unfold rpBoundary
    split_ifs <;> omega
  · intro k x
    unfold rpCoboundary rpBoundary
    split_ifs <;> omega
  · intro k hk
    constructor
    · intro H
      by_contra hc
      have h1 : rpCoboundary m k 1 = 0 := by
        unfold rpCoboundary rpBoundary
        rw [if_neg (by omega)]
      obtain ⟨a, ha⟩ := H (Quotient.mk (rpCohomSetoid m k) ⟨1, h1⟩)
      revert ha
      refine Quotient.inductionOn (s := rpHomSetoid m (2 * m - k)) a ?_
      rintro ⟨y, hy⟩ ha
      have hy0 : y = 0 := by
        unfold rpBoundary at hy
        rw [if_pos (by omega)] at hy
        omega
      subst hy0
      change ((1 : ℤ) : ZMod 2) = ((0 : ℤ) : ZMod 2) at ha
      revert ha
      decide
    · intro hk'
      intro x
      refine Quotient.inductionOn (s := rpCohomSetoid m k) x ?_
      rintro ⟨y, hy⟩
      rcases hk' with hodd | heq
      · have hy0 : y = 0 := by
          unfold rpCoboundary rpBoundary at hy
          rw [if_pos (by omega)] at hy
          omega
        subst hy0
        have h0 : rpBoundary m (2 * m - k) 0 = 0 := by
          unfold rpBoundary
          split_ifs <;> omega
        exact ⟨Quotient.mk (rpHomSetoid m (2 * m - k)) ⟨0, h0⟩, rfl⟩
      · have h0 : rpBoundary m (2 * m - k) y = 0 := by
          unfold rpBoundary
          rw [if_neg (by omega)]
        exact ⟨Quotient.mk (rpHomSetoid m (2 * m - k)) ⟨y, h0⟩, rfl⟩

end OMA.P_mo_270196

theorem OMA.solution : type_of% @OMA.S_mo_270196.main := by
  refine ⟨OMA.P_mo_270196.p1, OMA.P_mo_270196.p2, OMA.P_mo_270196.p3, OMA.P_mo_270196.p4,
    ?_, ?_, OMA.P_mo_270196.p7⟩
  · intro n A j k h D hD x
    exact ⟨D x, (hD x).symm⟩
  · intro n A j h' hA
    obtain ⟨x0, hx0⟩ := A.unit0_lift
    have e := OMA.P_mo_270196.p2 n A j 0 h' hA x0
    rw [hx0, A.cup_w1_unit0] at e
    exact e

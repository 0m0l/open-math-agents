import OMAStatements.S_mo_270196
import Mathlib.Tactic

open OMA.S_mo_270196

namespace OMA.P_mo_270196

theorem p1 (n : ℕ) (A : PoincareDualityData n) (j k : ℕ) (h : j + (k + 1) = n)
    (h' : (j + 1) + k = n) (u : A.H_2_coh k) :
    A.sq1H j (A.pd h' u) =
      A.pd h (A.sq1 k u + A.cup (Nat.add_comm 1 k) A.w1 u) := by
  subst h
  apply A.kronecker_nondeg j
  intro v
  simp only [PoincareDualityData.sq1H, PoincareDualityData.sq1, AddMonoidHom.comp_apply]
  rw [A.kronecker_bock, A.kronecker_pd, A.kronecker_pd, map_add, map_add]
  have hW : A.evalFund (A.redC (j + k + 1) (A.bockC (j + k) (A.cup rfl v u))) =
      A.evalFund (A.cup (by omega : 1 + (j + k) = j + (k + 1)) A.w1 (A.cup rfl v u)) :=
    A.wu_formula (m := j + k) rfl _
  rw [A.cartan_sq1 v u, map_add,
    ← A.cup_assoc (s := j + 1) (by omega) (by omega) rfl (by omega) A.w1 v u,
    A.cup_comm (r := j + 1) (by omega) rfl A.w1 v,
    A.cup_assoc (t := k + 1) rfl (by omega) (Nat.add_comm 1 k) rfl v A.w1 u] at hW
  simp [← hW, add_left_comm, CharTwo.add_self_eq_zero]

theorem e2 (n : ℕ) (A : PoincareDualityData n) (j k : ℕ) (h : j + (k + 1) = n)
    (h' : (j + 1) + k = n) (x : A.H_Z_coh k) :
    A.redH j (A.bockH j (A.pd h' (A.redC k x))) =
      A.pd h (A.cup (Nat.add_comm 1 k) A.w1 (A.redC k x)) := by
  simpa [PoincareDualityData.sq1H, PoincareDualityData.sq1, (A.exact_red_bockC k _).2 ⟨x, rfl⟩]
    using p1 n A j k h h' (A.redC k x)

theorem p2 (n : ℕ) (A : PoincareDualityData n) (j k : ℕ) (h' : (j + 1) + k = n)
    (hA : AlmostPoincareDuality A (j + 1) k h') (x : A.H_Z_coh k) :
    A.cup (Nat.add_comm 1 k) A.w1 (A.redC k x) = 0 := by
  obtain ⟨a, ha⟩ := hA x
  have h : j + (k + 1) = n := by omega
  apply (A.pd h).injective
  rw [← e2 n A j k h h', ha, (A.exact_red_bockH j _).2 ⟨a, rfl⟩, map_zero, map_zero]

theorem key (n : ℕ) (A : PoincareDualityData n) (j k : ℕ) (h' : (j + 1) + k = n)
    (H : ∀ x, A.bockH j (A.pd h' (A.redC k x)) = 0) : AlmostPoincareDuality A (j + 1) k h' :=
  fun x => ((A.exact_red_bockH j _).1 (H x)).imp fun _ => Eq.symm

theorem p7 (m : ℕ) (hm : 1 ≤ m) :
      (∀ k (x : ℤ), rpBoundary m k (rpBoundary m (k + 1) x) = 0) ∧
      (∀ k (x : ℤ), rpCoboundary m (k + 1) (rpCoboundary m k x) = 0) ∧
      (∀ k, k ≤ 2 * m →
        ((∀ x : rpCohomZ m k, ∃ a : rpHomZ m (2 * m - k),
            rpCohomRed m k x = rpHomRed m (2 * m - k) a) ↔
          (k % 2 = 1 ∨ k = 2 * m))) := by
  refine ⟨by grind [rpBoundary], by grind [rpBoundary, rpCoboundary],
    fun k hk => ⟨fun H => ?_, fun _ x => ?_⟩⟩
  · by_contra
    obtain ⟨a, ha⟩ := H (Quot.mk _ ⟨1, by grind [rpBoundary, rpCoboundary]⟩)
    obtain ⟨⟨y, hy⟩, rfl⟩ := Quot.exists_rep a
    obtain rfl : y = 0 := by grind [rpBoundary]
    exact absurd ha (show (1 : ZMod 2) ≠ (0 : ℤ) by decide)
  · obtain ⟨⟨y, hy⟩, rfl⟩ := Quot.exists_rep x
    exact ⟨Quot.mk _ ⟨y, by grind [rpBoundary, rpCoboundary]⟩, rfl⟩

end OMA.P_mo_270196

open OMA.P_mo_270196

theorem OMA.solution : type_of% @OMA.S_mo_270196.main := by
  refine ⟨p1, p2,
    fun n A j k h' hT => key n A j k h' fun x => hT _ ((A.exact_bock_twoH j _).1 ⟨_, rfl⟩),
    fun n A j k h' hT => ⟨p2 n A j k h', fun hw => key n A j k h' fun x => ?_⟩,
    fun n A j k h D hD x => ⟨D x, (hD x).symm⟩, fun n A j h' hA => ?_, p7⟩
  · have e := e2 n A j k (by omega) h' x
    rw [hw, map_zero] at e
    obtain ⟨y, hy⟩ := (A.exact_two_redH j _).1 e
    rw [← hy]
    exact hT y (hy ▸ (A.exact_bock_twoH j _).1 ⟨_, rfl⟩)
  · obtain ⟨x, hx⟩ := A.unit0_lift
    simpa [hx, A.cup_w1_unit0] using p2 n A j 0 h' hA x

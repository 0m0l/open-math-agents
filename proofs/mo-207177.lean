import OMAStatements.S_mo_207177
import Mathlib

-- Problem: Castelnuovo-Mumford regularity in the multigraded case (MathOverflow 207177)
-- Statement: statements/mo-207177.lean (PR #303447 by @kent234535)
-- Proof: integer arithmetic (omega) on the Maclagan-Smith cone; the polyhedron witness takes
-- l1 = max(0, m1 - p1); for S(-a,-b) the regions at i = 2 (l = (1,0) or (0,1)) force a <= m1, b <= m2.

namespace OMA.P207177

open OMA.S_mo_207177

theorem cone_iff (i : Nat) (m1 m2 p1 p2 : Int) :
    InMSCone i m1 m2 p1 p2 ↔ InMSPolyhedron i m1 m2 p1 p2 := by
  unfold InMSCone InMSPolyhedron
  constructor
  · rintro ⟨l1, l2, hi, h1, h2⟩
    subst hi
    refine ⟨by omega, ?_, ?_, ?_⟩ <;> push_cast <;> omega
  · rintro ⟨hi, h1, h2, h3⟩
    by_cases hm : m1 ≤ p1
    · refine ⟨0, i - 1, by omega, by push_cast; omega, ?_⟩
      have : ((i - 1 : Nat) : Int) = (i : Int) - 1 := by omega
      omega
    · have hc : ((m1 - p1).toNat : Int) = m1 - p1 := Int.toNat_of_nonneg (by omega)
      refine ⟨(m1 - p1).toNat, i - 1 - (m1 - p1).toNat, by omega, by omega, ?_⟩
      have : ((i - 1 : Nat) : Int) = (i : Int) - 1 := by omega
      have : ((i - 1 - (m1 - p1).toNat : Nat) : Int) = (i : Int) - 1 - (m1 - p1) := by omega
      omega

theorem cone_mono {i : Nat} {m1 m2 n1 n2 p1 p2 : Int} (h1 : m1 ≤ n1) (h2 : m2 ≤ n2)
    (h : InMSCone i n1 n2 p1 p2) : InMSCone i m1 m2 p1 p2 := by
  obtain ⟨l1, l2, hi, ha, hb⟩ := h
  exact ⟨l1, l2, hi, by omega, by omega⟩

theorem part2 (vanishes : LocalCohomVanishing) (m1 m2 n1 n2 : Int) (h1 : m1 ≤ n1) (h2 : m2 ≤ n2)
    (h : IsBigradedRegular vanishes m1 m2) : IsBigradedRegular vanishes n1 n2 := by
  obtain ⟨h0, hi⟩ := h
  refine ⟨fun p1 p2 hp => h0 p1 p2 (by omega), fun i p1 p2 hi1 hc => hi i p1 p2 hi1 ?_⟩
  exact cone_mono h1 h2 hc

theorem part3 (vanishes : LocalCohomVanishing) (r m1 m2 : Int) (hr : TotalDegRegLe vanishes r)
    (hrm : r ≤ m1 + m2) : IsBigradedRegular vanishes m1 m2 := by
  refine ⟨fun p1 p2 hp => hr 0 p1 p2 (by push_cast; omega), fun i p1 p2 hi1 hc => ?_⟩
  obtain ⟨l1, l2, hi, ha, hb⟩ := hc
  apply hr
  subst hi
  push_cast
  omega

theorem part4 (a b m1 m2 : Int) :
    IsBigradedRegular (p1p1ShiftVanishes a b) m1 m2 ↔ (a ≤ m1 ∧ b ≤ m2) := by
  constructor
  · rintro ⟨_, hi⟩
    constructor
    · by_contra hlt
      have := hi 2 (m1 - 1) (max m2 b) (by omega)
        ⟨1, 0, rfl, by push_cast; omega, by have := le_max_left m2 b; push_cast; omega⟩
      simp only [p1p1ShiftVanishes, if_true] at this
      exact this (Or.inl ⟨by omega, le_max_right _ _⟩)
    · by_contra hlt
      have := hi 2 (max m1 a) (m2 - 1) (by omega)
        ⟨0, 1, rfl, by have := le_max_left m1 a; push_cast; omega, by push_cast; omega⟩
      simp only [p1p1ShiftVanishes, if_true] at this
      exact this (Or.inr ⟨le_max_right _ _, by omega⟩)
  · rintro ⟨ha, hb⟩
    refine ⟨fun p1 p2 _ => ?_, fun i p1 p2 hi1 hc => ?_⟩
    · simp [p1p1ShiftVanishes]
    · obtain ⟨l1, l2, hi, h1, h2⟩ := hc
      unfold p1p1ShiftVanishes
      split_ifs with h2' h3'
      · rintro (⟨x, y⟩ | ⟨x, y⟩) <;> omega
      · rintro ⟨x, y⟩
        omega

theorem main_proof : type_of% @OMA.S_mo_207177.main :=
  ⟨cone_iff, fun v m1 m2 n1 n2 h1 h2 h => part2 v m1 m2 n1 n2 h1 h2 h,
   fun v r m1 m2 hr hrm => part3 v r m1 m2 hr hrm, part4⟩

end OMA.P207177

theorem OMA.solution : type_of% @OMA.S_mo_207177.main := OMA.P207177.main_proof

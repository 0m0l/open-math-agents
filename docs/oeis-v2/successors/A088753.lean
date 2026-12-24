import Mathlib
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
/- OEIS A088753 · version 2 · finite data [1, 35]
   https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A088/A088753.seq
   OEIS Foundation and named contributors, https://oeis.org/LICENSE
   Received records the historical target. Repaired tests the same target after substitution.
   Use lookupV2 for bounded data. See README.md for proof provenance and scientific limits. -/
namespace A088753
namespace Received
def a (n : ℕ) : ℕ :=
  [196, 879, 1997, 7059, 9999, 10553, 10563, 10577, 10583, 10585,
    10638, 10663, 10668, 10697, 10715, 10728, 10735, 10746, 10748,
    10783, 10785, 10787, 10788, 10877, 10883, 10963, 10965, 10969,
    10977, 10983, 10985, 12797, 12898, 13097, 131].getD (n - 1) 0
def claim : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 35 →
    a n ∈ [196, 879, 1997, 7059, 9999, 10553, 10563, 10577, 10583, 10585,
      10638, 10663, 10668, 10697, 10715, 10728, 10735, 10746, 10748,
      10783, 10785, 10787, 10788, 10877, 10883, 10963, 10965, 10969,
      10977, 10983, 10985, 12797, 12898, 13097, 131]
theorem allEntries : (List.range 35).map (fun i => a (i + 1)) = [196, 879, 1997, 7059, 9999, 10553, 10563, 10577, 10583, 10585, 10638, 10663, 10668, 10697, 10715, 10728, 10735, 10746, 10748, 10783, 10785, 10787, 10788, 10877, 10883, 10963, 10965, 10969, 10977, 10983, 10985, 12797, 12898, 13097, 131] := by
  decide
#print axioms allEntries
theorem endpoint : a 35 = 131 := by
  rfl
#print axioms endpoint
theorem checked : ∀ n : ℕ, 1 ≤ n → n ≤ 35 →
    a n ∈ [196, 879, 1997, 7059, 9999, 10553, 10563, 10577, 10583, 10585,
      10638, 10663, 10668, 10697, 10715, 10728, 10735, 10746, 10748,
      10783, 10785, 10787, 10788, 10877, 10883, 10963, 10965, 10969,
      10977, 10983, 10985, 12797, 12898, 13097, 131] := by

  decide
#print axioms checked
end Received
namespace Repaired
def a (n : ℕ) : ℕ :=
  [196, 879, 1997, 7059, 9999, 10553, 10563, 10577, 10583, 10585,
    10638, 10663, 10668, 10697, 10715, 10728, 10735, 10746, 10748,
    10783, 10785, 10787, 10788, 10877, 10883, 10963, 10965, 10969,
    10977, 10983, 10985, 12797, 12898, 13097, 13197].getD (n - 1) 0
def claim : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 35 →
    a n ∈ [196, 879, 1997, 7059, 9999, 10553, 10563, 10577, 10583, 10585,
      10638, 10663, 10668, 10697, 10715, 10728, 10735, 10746, 10748,
      10783, 10785, 10787, 10788, 10877, 10883, 10963, 10965, 10969,
      10977, 10983, 10985, 12797, 12898, 13097, 131]
theorem allEntries : (List.range 35).map (fun i => a (i + 1)) = [196, 879, 1997, 7059, 9999, 10553, 10563, 10577, 10583, 10585, 10638, 10663, 10668, 10697, 10715, 10728, 10735, 10746, 10748, 10783, 10785, 10787, 10788, 10877, 10883, 10963, 10965, 10969, 10977, 10983, 10985, 12797, 12898, 13097, 13197] := by
  decide
#print axioms allEntries
theorem endpoint : a 35 = 13197 := by
  rfl
#print axioms endpoint
theorem refuted : ¬ claim := by
  intro h
  have bad := h 35 (by decide) (by decide)
  exact (by decide : ¬ (a 35 ∈ [196, 879, 1997, 7059, 9999, 10553, 10563, 10577, 10583, 10585, 10638, 10663, 10668, 10697, 10715, 10728, 10735, 10746, 10748, 10783, 10785, 10787, 10788, 10877, 10883, 10963, 10965, 10969, 10977, 10983, 10985, 12797, 12898, 13097, 131])) bad
#print axioms refuted
theorem newValue : a 35 = 13197 := by
  decide
#print axioms newValue
end Repaired
theorem changed : Received.a 35 ≠ Repaired.a 35 := by
  decide
#print axioms changed
theorem forwardFails : ¬ (Received.claim → Repaired.claim) := by
  exact fun h => Repaired.refuted (h Received.checked)
#print axioms forwardFails
theorem converse : Repaired.claim → Received.claim := by
  exact fun _ => Received.checked
#print axioms converse

def lookupV2 (n : ℕ) : Option ℤ :=
  if 1 ≤ n ∧ n ≤ 35 then some (Repaired.a n : ℤ) else none

theorem finiteV2 : (List.range 35).map (fun i => lookupV2 (i + 1)) =
    ([196, 879, 1997, 7059, 9999, 10553, 10563, 10577, 10583, 10585, 10638, 10663, 10668, 10697, 10715, 10728, 10735, 10746, 10748, 10783, 10785, 10787, 10788, 10877, 10883, 10963, 10965, 10969, 10977, 10983, 10985, 12797, 12898, 13097, 13197] : List ℤ).map some := by decide
#print axioms finiteV2

theorem outsideV2 (n : ℕ) (h : n < 1 ∨ 35 < n) : lookupV2 n = none := by
  unfold lookupV2
  exact if_neg (by omega)
#print axioms outsideV2

theorem successorV2 : lookupV2 35 = some (13197 : ℤ) := by decide
#print axioms successorV2

theorem incompatible (f : ℕ → ℤ) (h : f 35 = 131) : f 35 ≠ 13197 := by
  rw [h]
  decide
#print axioms incompatible
end A088753

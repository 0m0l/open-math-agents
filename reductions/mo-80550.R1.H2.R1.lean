import OMAReductions.R_mo_80550_R1

/-! Split the original first-crossing condition into widths 9–20 and widths above 20. -/
namespace OMA.R_mo_80550_R1_H2_R1
open Finset
noncomputable section

def H1 : Prop :=
  ∀ i v r : ℕ, 0 < i → 2 ≤ v → i < r → ∀ t : ℕ,
  let w := i+v+r
  let P (h z : ℕ) := ∏ k ∈ range h, (z+k+1)
  8 < w → w ≤ 20 → P w t ^ v < P v (t+i) ^ w →
  let k := sInf {s : ℕ | P w t ^ v * P v (s+r)^w ≤ P w s ^ v * P v (t+i)^w}
  P w t ^ v * P v (k+r)^w < P w k ^ v * P v (t+i)^w

def H2 : Prop :=
  ∀ i v r : ℕ, 0 < i → 2 ≤ v → i < r → ∀ t : ℕ,
  let w := i+v+r
  let P (h z : ℕ) := ∏ k ∈ range h, (z+k+1)
  20 < w → P w t ^ v < P v (t+i) ^ w →
  let k := sInf {s : ℕ | P w t ^ v * P v (s+r)^w ≤ P w s ^ v * P v (t+i)^w}
  P w t ^ v * P v (k+r)^w < P w k ^ v * P v (t+i)^w

theorem main : H1 → H2 → OMA.R_mo_80550_R1.H2 := by
  intro bounded tail i v r hi hv hir t w P hw hlt
  by_cases hcap : i + v + r ≤ 20
  · exact bounded i v r hi hv hir t hw hcap hlt
  · exact tail i v r hi hv hir t (Nat.lt_of_not_ge hcap) hlt

end
end OMA.R_mo_80550_R1_H2_R1

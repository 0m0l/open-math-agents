import OMAStatements.S_mo_235581
import Mathlib.Tactic

open OMA.S_mo_235581

namespace GrassmannHelper

noncomputable def splitPair (p : GrPlus22) : S2 × S2 :=
  (⟨(p.val 0 + p.val 5, p.val 1 - p.val 4, p.val 2 + p.val 3), by
      dsimp
      linear_combination p.property.2 + 2 * p.property.1⟩,
   ⟨(p.val 0 - p.val 5, p.val 1 + p.val 4, p.val 2 - p.val 3), by
      dsimp
      linear_combination p.property.2 - 2 * p.property.1⟩)

noncomputable def combinePair (s : S2 × S2) : GrPlus22 :=
  let x := s.1.val
  let y := s.2.val
  ⟨![(x.1 + y.1) / 2, (x.2.1 + y.2.1) / 2, (x.2.2 + y.2.2) / 2,
     (x.2.2 - y.2.2) / 2, (y.2.1 - x.2.1) / 2, (x.1 - y.1) / 2], by
    simp [x, y]
    constructor
    · linear_combination s.1.property / 4 - s.2.property / 4
    · linear_combination s.1.property / 2 + s.2.property / 2⟩

end GrassmannHelper

open GrassmannHelper

theorem OMA.solution : type_of% @OMA.S_mo_235581.main := by
  constructor
  · intro u v hu hv huv
    simp [wedge]
    constructor
    · ring
    · trans (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) *
          (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) -
          (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3) ^ 2
      · ring
      · rw [hu, hv, huv]
        norm_num
  · refine ⟨⟨splitPair, combinePair, ?_, ?_⟩⟩
    · intro p
      apply Subtype.ext
      funext i
      fin_cases i <;> simp [combinePair, splitPair] <;> ring
    · intro s
      apply Prod.ext <;> apply Subtype.ext <;>
        simp [combinePair, splitPair, Prod.ext_iff] <;>
        repeat' first | constructor | ring

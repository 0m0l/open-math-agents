import OMAStatements.S_mo_345830
import Mathlib
/-- The stabilizer filter is a duplicate-free list of copies of o containing o, so it has length one; the self-intersection is additive over translates, giving 2|K|, and the rest is arithmetic. -/
theorem OMA.solution : type_of% @OMA.S_mo_345830.main := by
  intro G D Pic _ K o tr same _ pol z add pair degree square genus sections
    hoK hnd hso hpol hinj hdeg hz hadd htr htwo hsq hsec hgen
  have hd1 : degree = 1 := by
    rw [hdeg]
    set l := K.filter (fun g => decide (same g)) with hl
    have hall : ∀ x ∈ l, x = o := by
      intro x hx
      rw [hl, List.mem_filter] at hx
      exact hinj _ _ (hpol x (by simpa using hx.2))
    have hmem : o ∈ l := by rw [hl, List.mem_filter]; exact ⟨hoK, by simpa using hso⟩
    have hrep : l = List.replicate l.length o := List.eq_replicate_iff.mpr ⟨rfl, hall⟩
    have hndl : l.Nodup := hnd.filter _
    rw [hrep, List.nodup_replicate] at hndl
    have hpos : 0 < l.length := List.length_pos_of_mem hmem
    omega
  have hfold : ∀ l : List G, pair ((l.map tr).foldr add z) = 2 * (l.length : Int) := by
    intro l
    induction l with
    | nil => simp [hz]
    | cons x xs ih => simp [hadd, ih, htr x, htwo]; ring
  have hsq' : square = 2 * (K.length : Int) := by rw [hsq hd1, hfold]
  have hpos : 0 < K.length := List.length_pos_of_mem hoK
  refine ⟨hd1, hsq', by omega, by omega, by omega⟩

import OMAStatements.S_mo_514116
open OMA.S_mo_514116 MulAction

-- simp turns stabilizer membership into a membership iff via mem_stabilizer_set; the degree equality is one
-- Finset.sum_equiv along toPerm g, and the Marked induction is a single term-mode recursor application.
theorem OMA.solution : type_of% @OMA.S_mo_514116.main := fun _ _ i j _ _ a b n => by
  ext g
  simp [↓mem_stabilizer_set, Equiv.ext_iff]
  have k T (h : ∀ b, g • b ∈ T ↔ b ∈ T) x := (Finset.sum_equiv (toPerm g) (h · |>.symm) fun y _ => (i g x y).symm).symm
  exact ⟨fun ⟨p, q⟩ x => (n x).rec (·.elim (fun h => a ((p _).2 h) h (k _ q _)) fun h => b ((q _).2 h) h (k _ p _)) fun F _ _ u h => (u _).1 fun w r => h w r ▸ (j g _ w).2 ((u _).2 rfl w r), fun h => by simp [h]⟩

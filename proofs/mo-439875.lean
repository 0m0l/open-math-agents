import OMAStatements.S_mo_439875

namespace OMA.P439875

open OMA.S_mo_439875

def PP : DiagramPair 4 :=
  (fun j => [[1], [2], [3], [1, 1, 1]].getD j.val [],
   fun j => [[1], [2], [3], [2, 1, 1]].getD j.val [])

def V0 : DiagramPair 4 :=
  (fun j => [[1], [2], [3], [3, 1]].getD j.val [],
   fun j => [[1], [2], [3], [3, 1]].getD j.val [])

def V1 : DiagramPair 4 :=
  (fun j => [[1], [2], [3], [1, 1]].getD j.val [],
   fun j => [[1], [2], [3], [2, 2]].getD j.val [])

def V2 : DiagramPair 4 :=
  (fun j => [[1], [2], [1, 1], [1, 1, 1, 1]].getD j.val [],
   fun j => [[1], [2], [2, 1], [1, 1, 1, 1]].getD j.val [])

def VV : Fin 3 → DiagramPair 4 := fun i => [V0, V1, V2].getD i.val V0

lemma adm_PP : Admissible PP := by
  unfold Admissible partitionRows
  decide +kernel

lemma adm_VV : ∀ j, Admissible (VV j) := by
  unfold Admissible partitionRows
  decide +kernel

lemma inj_VV : Function.Injective VV := by
  decide +kernel

lemma ne_VV : ∀ j, VV j ≠ PP := by
  decide +kernel

lemma bal_one : OMA.S_mo_439875.Balanced PP VV (fun _ => 1) := by
  unfold OMA.S_mo_439875.Balanced rowCount
  decide +kernel

lemma gcd_one : Finset.univ.gcd (fun _ : Fin 3 => (1 : ℕ)) = 1 := by
  decide +kernel

lemma c1 : (rowCount (VV 0) (true, 1) - rowCount PP (true, 1),
    rowCount (VV 1) (true, 1) - rowCount PP (true, 1),
    rowCount (VV 2) (true, 1) - rowCount PP (true, 1)) = (-1, 1, 0) := by
  unfold rowCount
  decide +kernel

lemma c2 : (rowCount (VV 0) (false, 2) - rowCount PP (false, 2),
    rowCount (VV 1) (false, 2) - rowCount PP (false, 2),
    rowCount (VV 2) (false, 2) - rowCount PP (false, 2)) = (1, 0, -1) := by
  unfold rowCount
  decide +kernel

lemma min_VV : Minimal PP VV := by
  intro b hb hbal j
  have h1 := hbal (true, 1)
  have h2 := hbal (false, 2)
  simp only [Fin.sum_univ_three] at h1 h2
  have hc1 := c1
  have hc2 := c2
  simp only [Prod.mk.injEq] at hc1 hc2
  obtain ⟨e0, e1, e2⟩ := hc1
  obtain ⟨f0, f1, f2⟩ := hc2
  rw [e0, e1, e2] at h1
  rw [f0, f1, f2] at h2
  obtain ⟨j0, hj0⟩ := hb
  fin_cases j <;> fin_cases j0 <;> simp at hj0 ⊢ <;> omega

end OMA.P439875

open OMA.P439875 OMA.S_mo_439875 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_439875.main) := by
  rintro ⟨-, hB⟩
  unfold BinaryDecomposition at hB
  have h := hB 4 (by norm_num) PP adm_PP 3 (by norm_num) VV inj_VV adm_VV ne_VV
    (fun _ => 1) (fun _ => Nat.one_pos) gcd_one bal_one min_VV
  omega

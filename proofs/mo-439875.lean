import OMAStatements.S_mo_439875

open OMA.S_mo_439875

namespace OMA.P_mo_439875

def fP : Fin 4 → List ℕ := ![[1], [2], [3], [2, 1, 1]]
def f1 : Fin 4 → List ℕ := ![[1], [2], [3], [3, 1]]
def f2 : Fin 4 → List ℕ := ![[1], [2], [3], [2, 2]]
def f3 : Fin 4 → List ℕ := ![[1], [2], [2, 1], [1, 1, 1, 1]]

def P0 : DiagramPair 4 := (fP, fP)
def V : Fin 3 → DiagramPair 4 := ![(f1, f1), (f2, f2), (f3, f3)]

lemma admP : Admissible P0 := by
  unfold Admissible partitionRows P0 fP
  decide

lemma admV : ∀ j, Admissible (V j) := by
  unfold Admissible partitionRows V f1 f2 f3
  decide

lemma injV : Function.Injective V := by
  unfold V f1 f2 f3
  decide

lemma neV : ∀ j, V j ≠ P0 := by
  unfold V P0 f1 f2 f3 fP
  decide

lemma balV : OMA.S_mo_439875.Balanced P0 V (fun _ => 1) := by
  unfold OMA.S_mo_439875.Balanced rowCount V P0 f1 f2 f3 fP
  decide

lemma minV : Minimal P0 V := by
  intro b hne hb
  obtain ⟨i, hi⟩ := hne
  have h0 := hb (false, 0)
  have h1 := hb (false, 1)
  have h2 := hb (false, 2)
  simp only [Fin.sum_univ_three, rowCount, Fin.sum_univ_four, V, P0, f1, f2, f3, fP] at h0 h1 h2
  simp at h0 h1 h2
  intro j
  fin_cases i <;> fin_cases j <;> simp at hi ⊢ <;> omega

end OMA.P_mo_439875

open OMA.P_mo_439875 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_439875.main) := by
  rintro ⟨_, h⟩
  have hg : Finset.univ.gcd (fun _ : Fin 3 => (1 : ℕ)) = 1 :=
    Nat.dvd_one.mp (Finset.gcd_dvd (Finset.mem_univ (0 : Fin 3)))
  have := h 4 (by norm_num) P0 admP 3 (by norm_num) V injV admV neV (fun _ => 1)
    (fun _ => Nat.one_pos) hg balV minV
  omega

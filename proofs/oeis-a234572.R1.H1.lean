import OMAReductions.R_oeis_a234572_R1

namespace A234572Sol

def addOne {n : ℕ} (p : Nat.Partition n) : Nat.Partition (n + 1) where
  parts := 1 ::ₘ p.parts
  parts_pos := by
    intro i hi
    rcases Multiset.mem_cons.mp hi with rfl | h
    · exact Nat.one_pos
    · exact p.parts_pos h
  parts_sum := by rw [Multiset.sum_cons, p.parts_sum]; omega

theorem addOne_inj {n : ℕ} : Function.Injective (addOne (n := n)) := by
  intro p q h
  have : 1 ::ₘ p.parts = 1 ::ₘ q.parts := congrArg Nat.Partition.parts h
  exact Nat.Partition.ext (Multiset.cons_inj_right 1 |>.mp this)

end A234572Sol

open A234572Sol in
theorem OMA.solution : OMA.R_oeis_a234572_R1.H1 := by
  intro n hn
  unfold OMA.S_oeis_a234572.pt
  refine Fintype.card_lt_of_injective_of_notMem _ addOne_inj
    (b := Nat.Partition.indiscrete (n + 1)) ?_
  rintro ⟨p, hp⟩
  have h1 : (1 : ℕ) ∈ (Nat.Partition.indiscrete (n + 1)).parts := by
    rw [← hp]; exact Multiset.mem_cons_self 1 _
  simp [Nat.Partition.indiscrete_parts] at h1
  omega

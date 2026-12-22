import OMAReductions.R_Erdos830_erdos_830_parts_i_R2
import Mathlib

-- Credit: @wqty123

theorem OMA.solution : OMA.R_Erdos830_erdos_830_parts_i_R2.H3 := by
  classical
  intro h0 hstep
  let s : Set (ℕ × ℕ) := {(a, b) | IsAmicable a b}
  obtain ⟨p0, hp0⟩ := h0
  let next : {p : ℕ × ℕ // p ∈ s} → {p : ℕ × ℕ // p ∈ s} := fun x =>
    ⟨Classical.choose (hstep x.1 x.2), (Classical.choose_spec (hstep x.1 x.2)).1⟩
  have hnext_gt (x : {p : ℕ × ℕ // p ∈ s}) : x.1.1 + x.1.2 < (next x).1.1 + (next x).1.2 :=
    (Classical.choose_spec (hstep x.1 x.2)).2
  let x0 : {p : ℕ × ℕ // p ∈ s} := ⟨p0, hp0⟩
  let seq : ℕ → ℕ × ℕ := fun n => (next^[n] x0).1
  have hmono : StrictMono fun n => (seq n).1 + (seq n).2 := by
    apply strictMono_nat_of_lt_succ
    intro n
    dsimp [seq]
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    exact hnext_gt (next^[n] x0)
  have hinj : Function.Injective seq := by
    intro i j hij
    apply hmono.injective
    change (seq i).1 + (seq i).2 = (seq j).1 + (seq j).2
    rw [hij]
  exact Set.infinite_of_injective_forall_mem hinj (fun n => (next^[n] x0).2)

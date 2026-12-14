import OMAReductions.R_oeis_a000009_R1

/-!
# A linear lower bound on successive differences of strict partition counts
Credit: @Oceanswave

Euler's theorem converts strict partitions into odd-part partitions. Adjoining
a one injects the old partitions. For each i < k we take 2i + n mod 2 copies
of three and one odd part equal to the remaining sum. These k partitions have
no ones, and their numbers of parts are distinct.
-/
namespace OddPartitionGrowth
open Nat.Partition

lemma odd_mem {n : ℕ} {p : Nat.Partition n} :
    p ∈ odds n ↔ ∀ a ∈ p.parts, ¬Even a := by simp [odds,restricted]

def addOne {n : ℕ} (p : ↥(odds n)) : ↥(odds (n+1)) := by
  let q : Nat.Partition (n+1) := {
    parts := 1 ::ₘ p.val.parts
    parts_pos := by intro a ha; rcases Multiset.mem_cons.mp ha with rfl | h; decide; exact p.val.parts_pos h
    parts_sum := by simp [p.val.parts_sum,add_comm] }
  refine ⟨q,odd_mem.mpr ?_⟩
  intro a ha
  rcases Multiset.mem_cons.mp ha with rfl|h
  · decide
  · exact odd_mem.mp p.property a h

def extra {n k : ℕ} (hn : 6*k+9≤n) (i : Fin k) : ↥(odds (n+1)) := by
  let c := 2*i.val+n%2
  let r := n+1-3*c
  have hr : 3 < r := by dsimp [r,c]; omega
  have ho : ¬Even r := by dsimp [r,c]; rw [Nat.even_iff]; omega
  let q : Nat.Partition (n+1) := {
    parts := r ::ₘ Multiset.replicate c 3
    parts_pos := by
      intro a ha
      rcases Multiset.mem_cons.mp ha with rfl|h
      · omega
      · have he := Multiset.eq_of_mem_replicate h
        omega
    parts_sum := by simp [r,c,Multiset.sum_replicate]; omega }
  refine ⟨q,odd_mem.mpr ?_⟩
  intro a ha
  change a ∈ r ::ₘ Multiset.replicate c 3 at ha
  rcases Multiset.mem_cons.mp ha with hEq|h
  · exact hEq ▸ ho
  · rw [Multiset.eq_of_mem_replicate h]; decide

lemma extra_no_one {n k : ℕ} (hn : 6*k+9≤n) (i : Fin k) :
    1 ∉ (extra hn i).val.parts := by
  intro h
  change 1 ∈ (n+1-3*(2*i.val+n%2)) ::ₘ Multiset.replicate (2*i.val+n%2) 3 at h
  rcases Multiset.mem_cons.mp h with eq|m
  · change 1=n+1-3*(2*i.val+n%2) at eq
    omega
  · have eq : (1:ℕ)=3 := Multiset.eq_of_mem_replicate m
    omega

theorem grow (k n : ℕ) (hn : 6*k+9≤n) : (odds n).card + k ≤ (odds (n+1)).card := by
  let f : ↥(odds n) ⊕ Fin k → ↥(odds (n+1)) := Sum.elim addOne (extra hn)
  have inj : Function.Injective f := by
    rintro (p|i) (q|j) e
    · apply congrArg Sum.inl
      apply Subtype.ext
      apply Nat.Partition.ext
      have h := congrArg (fun p : ↥(odds (n+1)) => p.val.parts) e
      exact (Multiset.cons_inj_right 1).mp h
    · have h : 1 ∈ (f (.inr j)).val.parts := e ▸ (show 1 ∈ (f (.inl p)).val.parts from Multiset.mem_cons_self ..)
      exact (extra_no_one hn j h).elim
    · have h : 1 ∈ (f (.inl q)).val.parts := Multiset.mem_cons_self ..
      rw [← e] at h
      exact (extra_no_one hn i h).elim
    · apply congrArg Sum.inr
      apply Fin.ext
      have h := congrArg (fun p : ↥(odds (n+1)) => p.val.parts.card) e
      change ((n+1-3*(2*i.val+n%2)) ::ₘ Multiset.replicate (2*i.val+n%2) 3).card =
        ((n+1-3*(2*j.val+n%2)) ::ₘ Multiset.replicate (2*j.val+n%2) 3).card at h
      simp only [Multiset.card_cons,Multiset.card_replicate] at h
      omega
  simpa using Fintype.card_le_of_injective f inj
end OddPartitionGrowth

theorem OMA.solution : OMA.R_oeis_a000009_R1.H1 := by
  intro k n hn
  simpa only [OMA.S_oeis_a000009.strictPartitionCount,← Nat.Partition.card_odds_eq_card_distincts]
    using OddPartitionGrowth.grow k n hn

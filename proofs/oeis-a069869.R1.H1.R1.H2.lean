import OMAReductions.R_oeis_a069869_R1_H1_R1

open OMA.S_oeis_a069869

namespace PartitionPrimeWindows

theorem merge_digits (a : ℕ) :
    ([10*a+1] : List ℕ).flatMap (fun x => (Nat.digits 10 x).reverse) =
    [a,1].flatMap (fun x => (Nat.digits 10 x).reverse) := by
  have hd := Nat.digits_add 10 (by decide) 1 a (by decide) (Or.inl (by decide))
  rw [Nat.add_comm] at hd
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hd, List.reverse_cons]
  simp

theorem choose_windows (blocks : List (List ℕ × ℕ)) (tail : List ℕ) :
    let parts := blocks.flatMap (fun b => b.1 ++ [b.2, 1]) ++ tail
    (∀ x ∈ parts, 0 < x) →
    (∀ u b v, blocks = u ++ b :: v → b.2 ≤ (v.map Prod.snd).sum + 1) →
    ∀ k ≤ (blocks.map Prod.snd).sum,
      ∃ L : List ℕ, (∀ x ∈ L, 0 < x) ∧ L.sum = parts.sum + 9*k ∧
        L.flatMap (fun x => (Nat.digits 10 x).reverse) =
        parts.flatMap (fun x => (Nat.digits 10 x).reverse) := by
  dsimp only
  induction blocks with
  | nil =>
    intro hpos _ k hk
    have : k = 0 := by simpa using hk
    subst k
    exact ⟨tail, by simpa using hpos, by simp, by simp⟩
  | cons b blocks ih =>
    intro hpos hw k hk
    let rest := blocks.flatMap (fun z => z.1 ++ [z.2, 1]) ++ tail
    simp only [List.flatMap_cons, List.append_assoc] at hpos
    have hp : ∀ x ∈ (b.1 ++ [b.2,1]) ++ rest, 0 < x := by simpa [rest, List.append_assoc] using hpos
    have hrest : ∀ x ∈ rest, 0 < x := by
      intro x hx
      exact hp x (List.mem_append_right _ hx)
    have hpre : ∀ x ∈ b.1 ++ [b.2,1], 0 < x := by
      intro x hx
      exact hp x (List.mem_append_left _ hx)
    have hw' : ∀ u c v, blocks = u ++ c :: v → c.2 ≤ (v.map Prod.snd).sum + 1 := by
      intro u c v he
      apply hw (b :: u) c v
      simpa using he
    have hb := hw [] b blocks rfl
    simp only [List.map_cons, List.sum_cons] at hk
    by_cases h : k ≤ (blocks.map Prod.snd).sum
    · obtain ⟨L, hpos', hs, hd⟩ := ih hrest hw' k h
      refine ⟨(b.1 ++ [b.2,1]) ++ L, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hpre x hx
        · exact hpos' x hx
      · simp only [List.sum_append_nat, List.flatMap_cons] at hs ⊢
        omega
      · simp only [List.flatMap_cons, List.flatMap_append, List.append_assoc] at hd ⊢
        rw [hd]
    · have hlow : b.2 ≤ k := by omega
      obtain ⟨L, hpos', hs, hd⟩ := ih hrest hw' (k-b.2) (by omega)
      refine ⟨(b.1 ++ [10*b.2+1]) ++ L, ?_, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with (hx | rfl) | hx
        · exact hpre x (List.mem_append_left _ hx)
        · omega
        · exact hpos' x hx
      · simp only [List.sum_append_nat, List.sum_cons, List.sum_nil, List.flatMap_cons] at hs ⊢
        omega
      · have hm := merge_digits b.2
        simp only [List.flatMap_cons, List.flatMap_append, List.append_assoc] at hm hd ⊢
        rw [hd]
        simpa [List.append_assoc] using congrArg (fun s => b.1.flatMap (fun x => (Nat.digits 10 x).reverse) ++ s ++ rest.flatMap (fun x => (Nat.digits 10 x).reverse)) hm

end PartitionPrimeWindows

theorem OMA.solution : OMA.R_oeis_a069869_R1_H1_R1.H2 := by
  intro blocks tail
  dsimp only
  intro hpos hw k hk
  obtain ⟨L, hp, hs, hd⟩ := PartitionPrimeWindows.choose_windows blocks tail hpos hw k hk
  exact ⟨L, hp, hs, by unfold concat10; rw [hd]⟩

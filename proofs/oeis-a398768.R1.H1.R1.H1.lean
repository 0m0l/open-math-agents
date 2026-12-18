import OMAReductions.R_oeis_a398768_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a398768_R1_H1_R1.H1 := by
  intro k hk hd _ he hdvd
  have s : ∀ l : List ℕ, (∀ d ∈ l, d % 2 = 1) → l.sum % 2 = l.length % 2 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro h
      simp only [List.sum_cons, List.length_cons]
      have ha := h a (List.mem_cons_self ..)
      have hl := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
      omega
  have o : ∀ d ∈ Nat.digits 10 k, d % 2 = 1 := fun d hd' => by grind
  have := s _ o
  have l : (Nat.digits 10 k).length % 2 = 0 := Nat.even_iff.mp he
  have a : 2 ∣ (Nat.digits 10 k).sum := Nat.dvd_of_mod_eq_zero (by omega)
  have b : 2 ∣ k := (Dvd.dvd.mul_left a _).trans hdvd
  omega

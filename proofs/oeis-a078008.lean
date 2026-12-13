import OMAStatements.S_oeis_a078008
import Mathlib

open OMA.S_oeis_a078008 in
theorem OMA.solution : type_of% @OMA.S_oeis_a078008.main := by
  let ok (g : Gap) := g.1.1 * g.2.2 + 1 = g.2.1 * g.1.2
  have vc (g : Gap) (hg : ok g) : ok (g.1, mediant g) ∧ ok (mediant g, g.2) := by
    dsimp [ok, mediant] at hg ⊢; simp only [Nat.mul_add, Nat.add_mul]; constructor <;> omega
  have vg (n : ℕ) : ∀ g ∈ gaps n, ok g := by
    induction n with
    | zero => simp [gaps, ok]
    | succ n ih =>
      intro g hg; rw [gaps] at hg; obtain ⟨c, hc, hgc⟩ := List.mem_flatMap.1 hg
      rcases (by simpa only [children, List.mem_cons, List.not_mem_nil, or_false] using hgc :
        g = (c.1, mediant c) ∨ g = (mediant c, c.2)) with rfl | rfl
      · exact (vc c (ih c hc)).1
      · exact (vc c (ih c hc)).2
  let cnt (g : Gap) : Bool := evenDen (mediant g)
  have cp (g : Gap) (hg : ok g) : cnt g = ((g.1.2 + g.2.2) % 2 == 0) := by
    have red : (mediant g).1.gcd (mediant g).2 = 1 := by
      let d := (mediant g).1.gcd (mediant g).2
      have hdiff : (g.1.1 + g.2.1) * g.1.2 - (g.1.2 + g.2.2) * g.1.1 = 1 := by
        dsimp [ok] at hg; simp only [Nat.add_mul, Nat.mul_comm g.1.2 g.1.1, Nat.mul_comm g.2.2 g.1.1]; omega
      exact Nat.dvd_one.1 (hdiff ▸ Nat.dvd_sub (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _))
    dsimp [cnt]; unfold evenDen; rw [red, Nat.div_one]; rfl
  have cc (g : Gap) (hg : ok g) : (children g).countP cnt + (if cnt g then 1 else 0) = 1 := by
    have hv := vc g hg
    have hn : ¬ (g.1.2 % 2 = 0 ∧ g.2.2 % 2 = 0) := fun ⟨hl, hr⟩ => by
      have hdiff : g.2.1 * g.1.2 - g.1.1 * g.2.2 = 1 := by dsimp [ok] at hg; omega
      exact (by decide : ¬ 2 ∣ 1) (hdiff ▸ Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hl) _)
        (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hr) _))
    have hL : cnt (g.1, mediant g) = (g.2.2 % 2 == 0) :=
      (cp _ hv.1).trans (congrArg (fun x : ℕ => x == 0) (show (g.1.2 + (g.1.2 + g.2.2)) % 2 = g.2.2 % 2 by omega))
    have hR : cnt (mediant g, g.2) = (g.1.2 % 2 == 0) :=
      (cp _ hv.2).trans (congrArg (fun x : ℕ => x == 0) (show (g.1.2 + g.2.2 + g.2.2) % 2 = g.1.2 % 2 by omega))
    simp only [children, List.countP_cons, List.countP_nil, hL, hR, cp _ hg, beq_iff_eq]; split_ifs <;> omega
  have lc (l : List Gap) (hl : ∀ g ∈ l, ok g) : (l.flatMap children).countP cnt + l.countP cnt = l.length := by
    induction l with
    | nil => simp
    | cons g l ih =>
      have := cc g (hl g (by simp)); have := ih fun v hv => hl v (List.mem_cons_of_mem _ hv)
      simp only [List.flatMap_cons, List.countP_append, List.countP_cons, List.length_cons]; omega
  have lg (n : ℕ) : (gaps n).length = 2 ^ n := by
    have ll (l : List Gap) : (l.flatMap children).length = 2 * l.length := by
      induction l with | nil => simp | cons g l ih => simp [children, ih]; omega
    induction n with | zero => rfl | succ n ih => rw [gaps, ll, ih, pow_succ, Nat.mul_comm]
  have sc (n : ℕ) : fareyCount (n + 1) + fareyCount n = 2 ^ n := by
    change ((gaps n).flatMap children).countP cnt + (gaps n).countP cnt = _; rw [lc _ (vg n), lg]
  have val (n : ℕ) : a n = fareyCount n ∧ a (n + 1) = fareyCount (n + 1) := by
    induction n with
    | zero => decide
    | succ n ih =>
      refine ⟨ih.2, ?_⟩; change a (n + 2) = fareyCount (n + 2); rw [a, ih.1, ih.2]
      have hs := sc n; have ht := sc (n + 1)
      change fareyCount (n + 2) + fareyCount (n + 1) = 2 ^ (n + 1) at ht; rw [pow_succ] at ht; omega
  exact fun n => (val n).1

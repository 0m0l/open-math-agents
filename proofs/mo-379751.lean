import OMAStatements.S_mo_379751
import Mathlib
open OMA.S_mo_379751
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_379751.main) := by
  intro h
  obtain ⟨m, r, d, hr, hd, -, hm⟩ := h (· ^ 2) (by fun_prop) (by simp) (by simp) ⟨1, one_pos, by ext; simp [hits]; aesop⟩
  have e : hits (· ^ 2) r (-d/2) = ∅ := Set.eq_empty_of_forall_notMem fun x hx => by simp [hits] at hx; nlinarith [sq_nonneg x]
  have := hm (-d/2) (by rw [abs_of_neg] <;> linarith) (by simp [e]) (by simp [e])
  simp [e] at this
  subst this
  obtain ⟨s, h0, hs⟩ := exists_between (lt_min (lt_min hr hd) one_pos)
  simp only [lt_min_iff] at hs
  have fin : (hits (· ^ 2) r (s ^ 2)).Finite := (Set.toFinite {s, -s}).subset fun x hx => by simp [hits] at hx ⊢; exact sq_eq_sq_iff_eq_or_eq_neg.1 hx.2
  have := hm (s ^ 2) (by rw [abs_of_nonneg (by positivity)]; nlinarith) fin (fun x hx => by simp [hits] at hx ⊢; rintro rfl; nlinarith)
  exact ((Set.ncard_pos fin).2 ⟨s, by simp [hits, abs_of_pos h0]; linarith⟩).ne' this

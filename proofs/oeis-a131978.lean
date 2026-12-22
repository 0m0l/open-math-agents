import OMAStatements.S_oeis_a131978
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

open OMA.S_oeis_a131978 in
theorem OMA.solution : type_of% @OMA.S_oeis_a131978.main := by
  intro n _
  have h (k) (H : ∀ p ≤ n, p.Prime → p ∣ k) : primorial n ∣ k :=
    Finset.prod_primes_dvd _ (fun p hp => (Finset.mem_filter.1 hp).2.prime) fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_range] at hp; exact H p (by omega) hp.2
  have hf := h _ fun p hp q => Nat.dvd_factorial q.pos hp
  have ha : A049614 n ∈ {m | 0 < m ∧ ∀ i, Nat.factorial n ∣ m * polyProd n i} := ⟨Nat.div_pos (Nat.le_of_dvd n.factorial_pos hf) (Finset.prod_pos fun p hp => (Finset.mem_filter.1 hp).2.pos), fun i => by
    rw [← Nat.div_mul_cancel hf]
    refine mul_dvd_mul_left _ (h _ fun p hp q => ?_)
    have := Fact.mk q
    by_cases hi : p ∣ i
    · exact (dvd_add (dvd_pow hi q.ne_zero) dvd_rfl).trans (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.2 ⟨q.one_le, hp⟩))
    · refine (?_ : p ∣ i ^ (p - 1) + (p - 1)).trans (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.2 ⟨by have := q.two_le; omega, by omega⟩))
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast [ZMod.pow_card_sub_one_eq_one (mt (ZMod.natCast_eq_zero_iff i p).1 hi), q.one_le]
      simp⟩
  have hm := Nat.sInf_mem ⟨_, ha⟩
  by_contra hd
  exact (Nat.mod_lt _ hm.1).not_ge (Nat.sInf_le ⟨Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hd), fun i => by
    rw [← Nat.mul_mod_mul_right]; exact (Nat.dvd_mod_iff (hm.2 i)).2 (ha.2 i)⟩)

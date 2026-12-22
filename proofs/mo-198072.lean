import OMAStatements.S_mo_198072
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_198072.main := by
  intro G _ _ _ P Q hd hu
  have pr : ∀ p ∈ P ∪ Q, p.Prime := by rw [hu]; exact fun p h => h.1
  have hc (a : G) q (hc : (orderOf a).Coprime q) (h : a ^ q ∈ Subgroup.center G) : a ∈ Subgroup.center G := by
    rw [← zpow_one a, ← Nat.cast_one, ← hc.gcd_eq_one, Nat.gcd_eq_gcd_ab, zpow_add, zpow_mul, zpow_mul]
    simpa using zpow_mem h _
  refine ⟨fun h x p q hp hq hx => ?_, fun h a b ha hb hp hq hab => ?_⟩
  · by_contra! hn
    have := (pr p (.inl hp)).pos; have := (pr q (.inr hq)).pos
    refine h _ _ hn.2 hn.1 ?_ ?_ ((Commute.refl x).pow_pow q p) <;> simp [orderOf_pow, *]
  · have := (Nat.coprime_primes (pr _ (.inl hp)) (pr _ (.inr hq))).2 (hd.ne_of_mem hp hq)
    rcases h _ _ _ hp hq (hab.orderOf_mul_eq_mul_orderOf_of_coprime this) with h | h <;>
      simp [hab.mul_pow, pow_orderOf_eq_one] at h
    exacts [hb (hc b _ this.symm h), ha (hc a _ this h)]

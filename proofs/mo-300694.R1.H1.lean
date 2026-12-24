import OMAReductions.R_mo_300694_R1

/-!
Credit: @bigdegenenergy

The finite search uses natural-number remainders. To certify full order it
suffices to test the exponent p - 1 and its quotients by prime factors.
-/

namespace SmallCommonRoots

open OMA.S_mo_300694 (exceptions)

private def R (p g : ℕ) : Bool :=
  g ^ (p - 1) ≡ 1 [MOD p] ∧ ∀ r ∈ (p - 1).primeFactorsList, ¬g ^ ((p - 1) / r) ≡ 1 [MOD p]

private theorem sound {p g : ℕ} (hp : p.Prime) (h : R p g) :
    (g : ZMod p) ^ (p - 1) = 1 ∧ ∀ k : Fin (p - 1), 0 < k.val → (g : ZMod p) ^ k.val ≠ 1 := by
  have hn : 0 < p - 1 := hp.pred_pos
  simp only [R, decide_eq_true_eq, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one,
    Nat.mem_primeFactorsList hn.ne', and_imp] at h
  exact ⟨h.1, fun k hk => pow_ne_one_of_lt_orderOf hk.ne'
    (by simp [orderOf_eq_of_pow_and_pow_div_prime hn h.1 h.2])⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 1000 in
private theorem all_pairs : ∀ q < 301, q.Prime → ∀ p < q, p.Prime →
    ∃ g < 73, 0 < g ∧ g ^ 2 ≤ (if (p, q) ∈ exceptions then 4 * p * q + 1 else p * q) ∧
      R p g ∧ R q g := by
  decide +kernel

end SmallCommonRoots

open SmallCommonRoots in
theorem OMA.solution : OMA.R_mo_300694_R1.H1 := by
  intro p q hp hq hlt
  obtain ⟨g, hg, h0, hb, h1, h2⟩ := all_pairs q q.2 hq p hlt hp
  have ⟨a, b⟩ := sound hp h1
  exact ⟨⟨g, by omega⟩, h0, hb, a, b, sound hq h2⟩

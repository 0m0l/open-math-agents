import OMAReductions.R_mo_300694_R1

/-!
Credit: @bigdegenenergy

The finite search uses natural-number remainders. To certify full order it
suffices to test the exponent p - 1 and its quotients by prime factors.
-/

namespace SmallCommonRoots

open OMA.S_mo_300694 (exceptions)

private def powOne (p g e : ℕ) : Bool :=
  g ^ e % p == 1 % p

private theorem powOne_spec (p g e : ℕ) :
    powOne p g e = true ↔ (g : ZMod p) ^ e = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff']
  simp [powOne]

private def rootTest (p g : ℕ) : Bool :=
  powOne p g (p - 1) &&
    (p - 1).primeFactorsList.all (fun r => !(powOne p g ((p - 1) / r)))

private theorem rootTest_sound {p g : ℕ} (hp : p.Prime) (h : rootTest p g = true) :
    orderOf (g : ZMod p) = p - 1 := by
  have hn : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  rw [rootTest, Bool.and_eq_true] at h
  apply orderOf_eq_of_pow_and_pow_div_prime hn ((powOne_spec _ _ _).mp h.1)
  intro r hr hd he
  have hm : r ∈ (p - 1).primeFactorsList :=
    (Nat.mem_primeFactorsList_iff_dvd hn.ne' hr).mpr hd
  have ht := List.all_eq_true.mp h.2 r hm
  simp [(powOne_spec _ _ _).mpr he] at ht

private def smallPrimes : List ℕ :=
  (List.range 301).filter fun p => decide p.Prime

private theorem mem_smallPrimes {p : ℕ} (hp : p.Prime) (hlt : p < 301) :
    p ∈ smallPrimes :=
  List.mem_filter.mpr ⟨List.mem_range.mpr hlt, decide_eq_true hp⟩

private def bound (p q : ℕ) : ℕ :=
  if (p, q) ∈ exceptions then 4 * p * q + 1 else p * q

private def pairTest (p q : ℕ) : Bool :=
  if p < q then
    (List.range 73).any fun g =>
      decide (0 < g ∧ g ^ 2 ≤ bound p q) && (rootTest p g && rootTest q g)
  else true

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem all_pairs :
    smallPrimes.all (fun p => smallPrimes.all (pairTest p)) = true := by
  decide +kernel

private theorem pair_witness {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp' : p < 301) (hq' : q < 301) (hlt : p < q) :
    ∃ g : Fin 601, 0 < g.val ∧ g.val ^ 2 ≤ bound p q ∧
      orderOf (g.val : ZMod p) = p - 1 ∧ orderOf (g.val : ZMod q) = q - 1 := by
  have hrow := List.all_eq_true.mp all_pairs p (mem_smallPrimes hp hp')
  have hpair := List.all_eq_true.mp hrow q (mem_smallPrimes hq hq')
  rw [pairTest, if_pos hlt, List.any_eq_true] at hpair
  obtain ⟨g, hg, h⟩ := hpair
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  have hgb : g < 73 := List.mem_range.mp hg
  have hsize : 0 < g ∧ g ^ 2 ≤ bound p q := of_decide_eq_true h.1
  exact ⟨⟨g, by omega⟩, hsize.1, hsize.2, rootTest_sound hp h.2.1, rootTest_sound hq h.2.2⟩

private theorem order_power_tests {p g : ℕ} (h : orderOf (g : ZMod p) = p - 1) :
    (g : ZMod p) ^ (p - 1) = 1 ∧
      (∀ k : Fin (p - 1), 0 < k.val → (g : ZMod p) ^ k.val ≠ 1) := by
  constructor
  · rw [← h, pow_orderOf_eq_one]
  · intro k hk
    apply pow_ne_one_of_lt_orderOf hk.ne'
    rw [h]
    exact k.isLt

end SmallCommonRoots

open SmallCommonRoots in
theorem OMA.solution : OMA.R_mo_300694_R1.H1 := by
  intro p q hp hq hlt
  obtain ⟨g, hg, hb, hgp, hgq⟩ := pair_witness hp hq p.isLt q.isLt hlt
  exact ⟨g, hg, hb, (order_power_tests hgp).1, (order_power_tests hgp).2,
    (order_power_tests hgq).1, (order_power_tests hgq).2⟩

import OMAStatements.S_mo_300694

/-!
Credit: @bigdegenenergy

For ordered pairs the larger prime determines whether to use the finite
modular-power test or the large-prime bound. All listed exceptions lie in
the finite range. In that range the weaker bound allows witnesses at most
600, since `4 * 300 * 300 + 1 < 601 ^ 2`.
-/

namespace OMA.R_mo_300694_R1

open OMA.S_mo_300694 (IsPrimRoot exceptions)

/-- Finite modular-power certificates for all ordered prime pairs up to 300. -/
def H1 : Prop :=
  ∀ p q : Fin 301, p.val.Prime → q.val.Prime → p.val < q.val →
    ∃ g : Fin 601, 0 < g.val ∧
      g.val ^ 2 ≤ (if (p.val, q.val) ∈ exceptions then 4 * p.val * q.val + 1
                  else p.val * q.val) ∧
      (g.val : ZMod p.val) ^ (p.val - 1) = 1 ∧
      (∀ k : Fin (p.val - 1), 0 < k.val → (g.val : ZMod p.val) ^ k.val ≠ 1) ∧
      (g.val : ZMod q.val) ^ (q.val - 1) = 1 ∧
      (∀ k : Fin (q.val - 1), 0 < k.val → (g.val : ZMod q.val) ^ k.val ≠ 1)

/-- The square-root bound for ordered pairs whose larger prime exceeds 300. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q → 300 < q →
    ∃ g : ℕ, 0 < g ∧ g ^ 2 ≤ p * q ∧ IsPrimRoot g p ∧ IsPrimRoot g q

lemma root_of_power_test {g p : ℕ} (hp : p.Prime)
    (hpow : (g : ZMod p) ^ (p - 1) = 1)
    (hsmall : ∀ k : Fin (p - 1), 0 < k.val → (g : ZMod p) ^ k.val ≠ 1) :
    IsPrimRoot g p := by
  have hn : 0 < p - 1 := by have := hp.two_le; omega
  have ho : 0 < orderOf (g : ZMod p) :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨p - 1, hn, hpow⟩)
  unfold IsPrimRoot
  apply le_antisymm (orderOf_le_of_pow_eq_one hn hpow)
  apply le_of_not_gt
  intro hlt
  exact hsmall ⟨orderOf (g : ZMod p), hlt⟩ ho (pow_orderOf_eq_one _)

private lemma ordered_bounds (small : H1) (large : H2) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    ∃ g : ℕ, 0 < g ∧ g ^ 2 ≤ 4 * p * q + 1 ∧
      ((p, q) ∉ exceptions → g ^ 2 ≤ p * q) ∧ IsPrimRoot g p ∧ IsPrimRoot g q := by
  have hle : p * q ≤ 4 * p * q + 1 := by
    calc
      p * q ≤ (4 * p) * q := Nat.mul_le_mul_right q (by omega)
      _ ≤ 4 * p * q + 1 := Nat.le_succ _
  by_cases hq' : q ≤ 300
  · obtain ⟨g, hg, hb, hppow, hpsmall, hqpow, hqsmall⟩ :=
      small ⟨p, by omega⟩ ⟨q, by omega⟩ hp hq hlt
    refine ⟨g.val, hg, ?_, ?_, root_of_power_test hp hppow hpsmall,
      root_of_power_test hq hqpow hqsmall⟩
    · by_cases he : (p, q) ∈ exceptions
      · simpa only [if_pos he] using hb
      · exact (show g.val ^ 2 ≤ p * q by simpa only [if_neg he] using hb).trans hle
    · intro he
      simpa only [if_neg he] using hb
  · obtain ⟨g, hg, hb, hgp, hgq⟩ := large p q hp hq hlt (by omega)
    exact ⟨g, hg, hb.trans hle, fun _ => hb, hgp, hgq⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_300694.main := by
  intro small large
  constructor
  · intro p q hp hq hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨g, hg, hb, _, hgp, hgq⟩ := ordered_bounds small large hp hq hlt
      exact ⟨g, hg, hb, hgp, hgq⟩
    · obtain ⟨g, hg, hb, _, hgq, hgp⟩ := ordered_bounds small large hq hp hgt
      refine ⟨g, hg, ?_, hgp, hgq⟩
      rwa [Nat.mul_assoc, Nat.mul_comm p q, ← Nat.mul_assoc]
  · intro p q hp hq hlt he
    obtain ⟨g, hg, _, hb, hgp, hgq⟩ := ordered_bounds small large hp hq hlt
    exact ⟨g, hg, hb he, hgp, hgq⟩

end OMA.R_mo_300694_R1

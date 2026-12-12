import OMAReductions.R_Erdos396_erdos_396_R13

namespace OMA.R_Erdos396_erdos_396_R13_H2_R2

open Finset Filter
open scoped Classical

/-- Elementary missing-digit estimate. Among the first p^d integers at most
(p-1)^d omit the digit p-1, so their natural density is zero. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ D : ℕ, ∀ᶠ N : ℕ in atTop,
    D * ((range N).filter (fun q => ∀ r : ℕ, q / p ^ r % p ≠ p - 1)).card ≤ N

/-- Only the tail beyond an independently chosen fixed cutoff X needs
simultaneous control. The required density along a subsequence is explicit. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B X : ℕ, k + 2 ≤ B ∧ B ≤ X ∧
    let M := (k + 2).factorial ^ (k + 1) *
      ∏ p ∈ (Ioc (k + 2) B).filter Nat.Prime, p
    ∀ L : ℕ, ∃ T ≥ L, ∃ A ⊆ range T, (k + 2) * T < B * A.card ∧
      ∀ t ∈ A, ∀ i ≤ k, ∀ p : ℕ, p.Prime → X < p →
        p ∣ M * (t + 1) - 1 - i →
          p ^ 2 ≤ 2 * (M * (t + 1) - 1) ∧
          (p ^ 2 ≤ M * (t + 1) - 1 →
            ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1 - i) / p / p ^ r) % p))

lemma small_sqrt (C M T : ℕ) (ht : C ^ 2 * M ≤ T) :
    C * Nat.sqrt (M * T) ≤ T := by
  have h := Nat.mul_le_mul_left (C ^ 2) (Nat.sqrt_le' (M * T))
  have g := Nat.mul_le_mul_right T ht
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow, pow_two T]
  exact h.trans (by rw [← mul_assoc]; exact g)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R13.H2 := by
  intro h₁ h₂ k
  obtain ⟨B, X, hb, hx, h⟩ := h₂ k
  refine ⟨B, by omega, hb, ?_⟩
  intro M
  have hm : k + 1 < M :=
    (OMA.R_Erdos396_erdos_396_R13.modulus_properties hb).2.1
  have mp : 0 < M := by omega
  let S := range (k + 1) ×ˢ ((Ioc B X).filter Nat.Prime)
  let D := 2 * B * S.card
  have he : ∀ᶠ N : ℕ in atTop, ∀ a ∈ S,
      D * M * ((range N).filter (fun q => ∀ r : ℕ,
        q / a.2 ^ r % a.2 ≠ a.2 - 1)).card ≤ N := by
    apply (eventually_all_finset S).2
    intro a ha
    exact h₁ a.2 (mem_filter.mp (mem_product.mp ha).2).2 (D * M)
  obtain ⟨L, hl⟩ := eventually_atTop.1 he
  obtain ⟨T, ht, A, ha, hc, good⟩ :=
    h (L + (2 * B * (k + 1)) ^ 2 * M + 1)
  have hmt : T ≤ M * T := Nat.le_mul_of_pos_left T mp
  let bad := fun a : ℕ × ℕ => (range T).filter fun t =>
    a.2 ∣ M * (t + 1) - 1 - a.1 ∧
    ∀ r : ℕ, (M * (t + 1) - 1 - a.1) / a.2 / a.2 ^ r % a.2 ≠ a.2 - 1
  let E := S.biUnion bad
  have loss : 2 * B * E.card ≤ T := by
    have bound : ∀ a ∈ S, (bad a).card ≤ T / D := by
      intro a hs
      have hi := mem_range.mp (mem_product.mp hs).1
      have hp := (mem_filter.mp (mem_product.mp hs).2).2
      have hd : 0 < D := by
        have : 0 < S.card := card_pos.mpr ⟨a, hs⟩
        have : 0 < B := by omega
        unfold D
        positivity
      apply (Nat.le_div_iff_mul_le hd).2
      apply Nat.le_of_mul_le_mul_left _ mp
      rw [show M * ((bad a).card * D) = D * M * (bad a).card by ring]
      refine le_trans (Nat.mul_le_mul_left (D * M) ?_) (hl (M * T) (by omega) a hs)
      apply card_le_card_of_injOn (fun t => (M * (t + 1) - 1 - a.1) / a.2)
      · intro t ht'
        obtain ⟨ht'', _, hdig⟩ := mem_filter.mp ht'
        have hu := Nat.mul_le_mul_left M (mem_range.mp ht'' : t + 1 ≤ T)
        exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt (Nat.div_le_self _ _) ((Nat.sub_le _ _).trans_lt ((Nat.sub_lt (Nat.mul_pos mp (Nat.succ_pos t)) Nat.one_pos).trans_le hu))), hdig⟩
      · intro t ht' u hu' eq
        have e := congrArg (fun x : ℕ => x * a.2) eq
        change (M * (t + 1) - 1 - a.1) / a.2 * a.2 = (M * (u + 1) - 1 - a.1) / a.2 * a.2 at e
        rw [Nat.div_mul_cancel (mem_filter.mp ht').2.1,
          Nat.div_mul_cancel (mem_filter.mp hu').2.1] at e
        have et : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
        have eu : M ≤ M * (u + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos u)
        have : t + 1 = u + 1 := Nat.eq_of_mul_eq_mul_left mp (by
          have w := congrArg (fun z : ℕ => z + a.1 + 1) e
          rw [Nat.sub_add_cancel (show a.1 ≤ M * (t + 1) - 1 by omega),
            Nat.sub_add_cancel (show a.1 ≤ M * (u + 1) - 1 by omega),
            Nat.sub_add_cancel (show 1 ≤ M * (t + 1) by omega),
            Nat.sub_add_cancel (show 1 ≤ M * (u + 1) by omega)] at w
          exact w)
        omega
    refine (Nat.mul_le_mul_left (2 * B) (card_biUnion_le_card_mul S bad _ bound)).trans ?_
    rw [← mul_assoc]
    exact Nat.mul_div_le T D
  have sq := small_sqrt (2 * B * (k + 1)) M T (by omega)
  refine ⟨T, by omega, A \ E, (sdiff_subset.trans ha), ?_, ?_⟩
  · have rem : A.card ≤ (A \ E).card + E.card := by
      have := card_le_card (show A ⊆ (A \ E) ∪ E by grind)
      exact this.trans (card_union_le _ _)
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2 * B))
    nlinarith only [sq, loss, hc, Nat.mul_le_mul_left (2 * B) rem,
      Nat.mul_le_mul_left (2 * (k + 1)) (Nat.mul_div_le T B)]
  · intro t ht' i hi p hp pb dvd
    obtain ⟨ta, te⟩ := mem_sdiff.mp ht'
    by_cases px : X < p
    · exact good t ta i hi p hp px dvd
    have hs : (i,p) ∈ S := mem_product.mpr ⟨mem_range.mpr (by omega),
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨pb, by omega⟩, hp⟩⟩
    have ex : ∃ r : ℕ, (M * (t + 1) - 1 - i) / p / p ^ r % p = p - 1 := by
      by_contra! hn
      exact te (mem_biUnion.mpr ⟨(i,p), hs, mem_filter.mpr ⟨ha ta, dvd, hn⟩⟩)
    obtain ⟨r, hr⟩ := ex
    have lower := le_trans (le_of_eq hr.symm) (Nat.mod_le _ _)
    have q := lower.trans (Nat.div_le_self _ _)
    have mul := Nat.mul_le_mul_right p q
    rw [Nat.div_mul_cancel dvd] at mul
    have pp := hp.two_le
    constructor
    · have e : p - 1 + 1 = p := by omega
      have g : p ≤ (p - 1) * p := Nat.le_mul_of_pos_left _ (by omega)
      have eg := congrArg (fun x : ℕ => x * p) e
      nlinarith only [eg, mul, g, Nat.sub_le (M * (t + 1) - 1) i]
    · exact fun _ => ⟨r, by rw [hr]; omega⟩

end OMA.R_Erdos396_erdos_396_R13_H2_R2

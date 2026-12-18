import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41
import Mathlib

open Finset

theorem shift396 (p R d : ℕ) (hp : 0 < p) (hd : d < p ^ (R + 1))
    (h : ∀ r ∈ range R, 2 * ((d / p ^ (r + 1)) % p) < p) :
    d / p ∈ (range (p ^ R)).filter fun d => ∀ r ∈ range R, 2 * ((d / p ^ r) % p) < p :=
  mem_filter.2 ⟨mem_range.2 ((Nat.div_lt_iff_lt_mul hp).2 (by rwa [← pow_succ])), fun r hr => by
    rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact h r hr⟩

theorem lowDigitsCount (p : ℕ) (hp : 0 < p) : ∀ R : ℕ,
    ((range (p ^ R)).filter fun d => ∀ r ∈ range R, 2 * ((d / p ^ r) % p) < p).card ≤
      ((p + 1) / 2) ^ R
  | 0 => by simp
  | R + 1 => by
    calc _ ≤ ((range ((p + 1) / 2)) ×ˢ
          ((range (p ^ R)).filter fun d => ∀ r ∈ range R, 2 * ((d / p ^ r) % p) < p)).card := by
          apply card_le_card_of_injOn (fun d => (d % p, d / p))
          · intro d hd
            obtain ⟨hdlt, hdig⟩ := mem_filter.1 (mem_coe.1 hd)
            rw [mem_range] at hdlt
            refine mem_coe.2 (mem_product.2 ⟨mem_range.2 ?_,
              shift396 p R d hp hdlt fun r hr => hdig (r + 1) (by simp at hr ⊢; omega)⟩)
            have h0 := hdig 0 (by simp)
            rw [pow_zero, Nat.div_one] at h0
            show d % p < (p + 1) / 2
            omega
          · intro a _ b _ hab
            simp only [Prod.mk.injEq] at hab
            rw [← Nat.mod_add_div a p, ← Nat.mod_add_div b p, hab.1, hab.2]
      _ ≤ ((p + 1) / 2) ^ (R + 1) := by
          rw [card_product, card_range, pow_succ']
          exact Nat.mul_le_mul_left _ (lowDigitsCount p hp R)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41.H2 := by
  intro p R i hp
  have hp0 : 0 < p := hp.pos
  refine le_trans ?_ (lowDigitsCount p hp0 R)
  apply card_le_card_of_injOn (fun c => c / p)
  · intro c hc
    rw [coe_filter, Set.mem_ofPred_eq, mem_range] at hc
    exact mem_coe.2 (shift396 p R c hp0 hc.1 hc.2.2)
  · intro a ha b hb hab
    rw [coe_filter, Set.mem_ofPred_eq] at ha hb
    rw [← Nat.mod_add_div a p, ← Nat.mod_add_div b p, ha.2.1, hb.2.1, show a / p = b / p from hab]

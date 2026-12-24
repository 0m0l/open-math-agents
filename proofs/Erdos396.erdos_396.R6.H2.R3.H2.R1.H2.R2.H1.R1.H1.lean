import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R1_H2_R2_H1_R1
import Mathlib

/- KNOWN. Count the possible blocks by adjoining one leading digit at a time,
then apply Cauchy-Schwarz to the sizes of the surviving fibres. -/
open Finset

namespace DigitSieve396

lemma blocks (G : Finset ℕ) (n : ℕ → ℕ) (p d : ℕ)
    (h : ∀ t ∈ G, ∀ r ≤ d+1, 2 * (n t % p^r) < p^r) :
    (G.image fun t => n t / p % p^d).card ≤ ((p+1)/2)^d := by
  induction d with
  | zero =>
    simp only [pow_zero, Nat.mod_one]
    exact card_le_one.mpr fun a ha b hb => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      obtain ⟨j, _, rfl⟩ := mem_image.mp hb
      rfl
  | succ d ih =>
    let B := G.image fun t => n t / p % p^d
    let S := B ×ˢ range ((p+1)/2)
    have sub : (G.image fun t => n t / p % p^(d+1)) ⊆
        S.image (fun z => z.1 + p^d * z.2) := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
      refine mem_image.mpr ⟨(n t / p % p^d, n t / p / p^d % p),
        mem_product.mpr ⟨mem_image_of_mem _ ht, mem_range.mpr ?_⟩, ?_⟩
      · rw [Nat.div_div_eq_div_mul, ← pow_succ', ← Nat.mod_mul_right_div_self]
        have ht' := h t ht (d+1+1) le_rfl
        rw [pow_succ p (d+1)] at ht'
        have hd := Nat.mul_div_le (n t % (p^(d+1)*p)) (p^(d+1))
        have hh : 2 * (n t % (p^(d+1)*p) / p^(d+1)) < p := by
          apply Nat.lt_of_mul_lt_mul_left (a := p^(d+1))
          nlinarith only [hd, ht']
        rw [Nat.mod_mul_right_div_self] at hh
        omega
      · rw [pow_succ, Nat.mod_mul]
    refine (card_le_card sub).trans (card_image_le.trans ?_)
    unfold S
    rw [card_product, card_range, pow_succ]
    exact Nat.mul_le_mul_right _ (ih fun t ht r hr => h t ht r (by omega))

lemma collisions (D G : Finset ℕ) (sub : G ⊆ D) (f : ℕ → ℕ) :
    G.card^2 ≤ (G.image f).card * ∑ t ∈ D, (D.filter fun s => f s = f t).card := by
  let c := fun j => (G.filter fun i => f i = j).card
  have hm : ∀ i ∈ G, f i ∈ G.image f := fun i hi => mem_image_of_mem _ hi
  have hs : ∑ j ∈ G.image f, c j = G.card := by
    simpa [c] using sum_fiberwise_of_maps_to hm (fun _ => (1 : ℕ))
  have he : ∑ j ∈ G.image f, c j ^ 2 = ∑ i ∈ G, c (f i) := by
    rw [← sum_fiberwise_of_maps_to hm (fun i => c (f i))]
    refine sum_congr rfl fun j _ => ?_
    calc
      c j ^ 2 = ∑ _i ∈ G with f _i = j, c j := by simp [sq, c]
      _ = _ := sum_congr rfl fun i hi => congrArg c (mem_filter.mp hi).2.symm
  have cs := sum_mul_sq_le_sq_mul_sq (G.image f) (fun _ => (1 : ℕ)) c
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, hs, he] at cs
  refine cs.trans (Nat.mul_le_mul_left _ ?_)
  refine (sum_le_sum_of_subset sub).trans (sum_le_sum fun t _ => ?_)
  exact card_le_card (filter_subset_filter _ sub)

end DigitSieve396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R1_H2_R2_H1_R1.H1 := by
  intro D n p d hp f pairs G
  have hb : (G.image f).card ≤ ((p+1)/2)^d :=
    DigitSieve396.blocks G n p d fun _ ht => (mem_filter.mp ht).2
  have hc : G.card^2 ≤ (G.image f).card * pairs :=
    DigitSieve396.collisions D G (filter_subset _ _) f
  calc
    _ ≤ 16^d * (((p+1)/2)^d * pairs) :=
      Nat.mul_le_mul_left _ (hc.trans (Nat.mul_le_mul_right _ hb))
    _ = (16 * ((p+1)/2))^d * pairs := by rw [mul_pow, mul_assoc]
    _ ≤ (9*p)^d * pairs := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by rw [mul_pow, mul_assoc]

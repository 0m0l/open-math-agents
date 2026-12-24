import OMAReductions.R_OeisA234642_conjecture_R2_H1_R1

/-!
# Switching a reflected sieve to products

For x+y=2t, x,y≥5, retain each ordered pair if both sides have
least factor above their own cube root. Count these pairs by A.
Replace the first side by ab with 2≤a≤b<a², keeping the sieve on
ab and y. Count the new triples by T. Do this on both sides and
count the resulting quadruples by D. The unconditional identity
G + 2T = A + D counts all ordered prime representations G.

We ask for two uniform estimates on these counts. The first allows
more than half the pairs to have a composite on a given side. The
second only asks for one third of the overlap predicted from the
marginal counts. Together they give 36G > A by a quadratic bound.

Unconditionally, every residue class of centers contains arbitrarily
large composite examples, even with a prescribed lower bound on both
primes. See progression, using Dirichlet's theorem twice.

Source for the parent problem: https://oeis.org/A234642
Credit: @connoranderson
-/

namespace OMA.R_OeisA234642_conjecture_R2_H1_R1_H2_R2

open Finset

/-- Single product upper bound. -/
def H1 : Prop := ∀ t : ℕ, ¬ t.Prime → 2000 < t →
  let sides := (range (2*t+1)).filter (fun x => 5 ≤ x ∧ x < x.minFac ^ 3)
  let blocks := ((range (2*t+1)) ×ˢ (range (2*t+1))).filter fun u =>
    (2 ≤ u.1 ∧ u.1 ≤ u.2 ∧ u.2 < u.1 ^ 2 ∧
    (5 ≤ u.1*u.2 ∧ u.1*u.2 < (u.1*u.2).minFac ^ 3)) ∧ u.1*u.2 ≤ 2*t
  let A := ((sides ×ˢ sides).filter fun u => u.1 + u.2 = 2*t).card
  let T := ((blocks ×ˢ sides).filter fun u => u.1.1*u.1.2 + u.2 = 2*t).card
  15 * T < 8 * A

/-- Product overlap at least one third of the independence prediction. -/
def H2 : Prop := ∀ t : ℕ, ¬ t.Prime → 2000 < t →
  let sides := (range (2*t+1)).filter (fun x => 5 ≤ x ∧ x < x.minFac ^ 3)
  let blocks := ((range (2*t+1)) ×ˢ (range (2*t+1))).filter fun u =>
    (2 ≤ u.1 ∧ u.1 ≤ u.2 ∧ u.2 < u.1 ^ 2 ∧
    (5 ≤ u.1*u.2 ∧ u.1*u.2 < (u.1*u.2).minFac ^ 3)) ∧ u.1*u.2 ≤ 2*t
  let A := ((sides ×ˢ sides).filter fun u => u.1 + u.2 = 2*t).card
  let T := ((blocks ×ˢ sides).filter fun u => u.1.1*u.1.2 + u.2 = 2*t).card
  let D := ((blocks ×ˢ blocks).filter fun u => u.1.1*u.1.2 + u.2.1*u.2.2 = 2*t).card
  T^2 ≤ 3 * A * D

/-- Every even residue is the sum of two units. The displacement d is
divisible by precisely the primes of the modulus that miss r. -/
lemma unit_pair (r n : ℕ) (hn : 0 < n) :
    ∃ a b : ℕ, a.Coprime n ∧ b.Coprime n ∧ a+b ≡ 2*r [MOD n] := by
  let S := n.primeFactors.filter fun p => ¬ p ∣ r
  let d := ∏ p ∈ S, p
  have split (p : ℕ) (hp : p.Prime) (hpn : p ∣ n) : p ∣ d ↔ ¬ p ∣ r := by
    constructor
    · intro hd hpr
      obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp hd
      obtain ⟨hq, hqr⟩ := mem_filter.mp hq
      rcases (Nat.mem_primeFactors.mp hq).1.eq_one_or_self_of_dvd p hpq with h | h
      · exact hp.ne_one h
      · exact hqr (h ▸ hpr)
    · intro hpr
      exact dvd_prod_of_mem (fun x : ℕ => x)
        (show p ∈ S from mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.ne'⟩, hpr⟩)
  have ha : (r+d).Coprime n := by
    apply Nat.coprime_of_dvd
    intro p hp hpa hpn
    have hs := split p hp hpn
    by_cases hr : p ∣ r
    · exact (hs.mp ((Nat.dvd_add_iff_right hr).mpr hpa)) hr
    · exact hr ((Nat.dvd_add_iff_left (hs.mpr hr)).mpr hpa)
  have he : r+d+(r+(n-1)*d) = 2*r+n*d := by
    calc
      _ = 2*r + (n-1+1)*d := by ring
      _ = 2*r + n*d := by rw [Nat.sub_add_cancel hn]
  refine ⟨r+d, r+(n-1)*d, ha, ?_, by rw [he, Nat.add_modulus_mul_modEq_iff]⟩
  apply Nat.coprime_of_dvd
  intro p hp hpb hpn
  by_cases hr : p ∣ r
  · have hs : p ∣ r+d+(r+(n-1)*d) := by
      rw [he]
      exact dvd_add (dvd_mul_of_dvd_right hr _) (dvd_mul_of_dvd_left hpn _)
    exact (hp.coprime_iff_not_dvd.mp ((ha.symm.of_dvd_left hpn))) ((Nat.dvd_add_iff_left hpb).mpr hs)
  · exact hr ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_right ((split p hp hpn).mpr hr) _)).mpr hpb)

/-- Unconditional progress in every residue class. One arbitrarily large
prime p can be fixed first. Then the composite center and the other
prime can be taken arbitrarily large. -/
theorem progression (r m L : ℕ) (hm : 0 < m) :
    ∃ p : ℕ, L < p ∧ 5 ≤ p ∧ p.Prime ∧ ∀ B : ℕ, ∃ t q : ℕ,
      B < t ∧ 2000 < t ∧ ¬ t.Prime ∧ t ≡ r [MOD m] ∧
      p < q ∧ q.Prime ∧ p + q = 2*t := by
  let k := r+2*m
  have hk : 2 ≤ k := by unfold k; omega
  have hn : 0 < 2*(m*k) := by positivity
  obtain ⟨a,b,ha,hb,he⟩ := unit_pair k (2*(m*k)) hn
  obtain ⟨p,hl,hp,hpa⟩ := Nat.forall_exists_prime_gt_and_modEq (L+5) hn.ne' ha
  refine ⟨p, by omega, by omega, hp, ?_⟩
  intro B
  obtain ⟨q,hq,hqp,hqb⟩ := Nat.forall_exists_prime_gt_and_modEq
    (2*(B+k+2000)+p) hn.ne' hb
  have hs := (hpa.add hqb).trans he
  have hd := (hs.dvd_iff (dvd_mul_right 2 (m*k))).mpr (dvd_mul_right 2 k)
  obtain ⟨t,ht⟩ := hd
  rw [ht] at hs
  have hc : t ≡ k [MOD m*k] := Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) hs
  have hkt := (hc.dvd_iff (dvd_mul_left k m)).mpr (dvd_refl k)
  refine ⟨t,q,by omega,by omega,?_,?_,by omega,hqp,ht⟩
  · intro h
    rcases h.eq_one_or_self_of_dvd k hkt with h' | h' <;> omega
  · apply (hc.of_dvd (dvd_mul_right m k)).trans
    unfold k
    rw [Nat.add_mul_modulus_modEq_iff]

lemma quadratic {a b d g : ℕ} (he : g + 2*b = a + d)
    (hu : 15*b < 8*a) (hl : b^2 ≤ 3*a*d) : a < 36*g := by
  have ha : 0 < a := by omega
  by_contra! h
  zify at he hu hl ha h
  have s := sq_nonneg (8*(a : ℤ) - 15*(b : ℤ))
  have p := mul_lt_mul_of_pos_left hu ha
  have q := mul_le_mul_of_nonneg_left h ha.le
  have e := congrArg (fun x : ℤ => (a : ℤ)*x) he
  linarith only [s, p, q, e, hl, sq_nonneg (a : ℤ)]

/-- The two estimates imply the composite-center tail. -/
theorem main : H1 → H2 → OMA.R_OeisA234642_conjecture_R2_H1_R1.H2 := by
  /- A single sifted side. -/
  let sift (x : ℕ) : Prop := 5 ≤ x ∧ x < x.minFac ^ 3

  let (x : ℕ) : Decidable (sift x) := by unfold sift; infer_instance

  /- A two-factor block, allowing equality between the factors. -/
  let block (a b : ℕ) : Prop := 2 ≤ a ∧ a ≤ b ∧ b < a ^ 2 ∧ sift (a * b)

  let (a b : ℕ) : Decidable (block a b) := by unfold block; infer_instance

  /- Every proper factorization of a survivor has the least prime factor first
  when its factors are in increasing order. -/
  have first_factor {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b)
      (hr : sift (a * b)) : a = (a * b).minFac := by
    let p := (a * b).minFac
    have hp : p.Prime := Nat.minFac_prime (by have := hr.1; omega)
    have hpa : p ≤ a := Nat.minFac_le_of_dvd ha (dvd_mul_right a b)
    have hpb : p ≤ b := hpa.trans hab
    have small (d e : ℕ) (he : p ≤ e) (hd : p ∣ d) (h : d * e = a * b) : d ≤ p := by
      obtain ⟨k, rfl⟩ := hd
      by_contra! hl
      have hk : 2 ≤ k := by
        by_contra! ht
        interval_cases k <;> simp at hl
      have hdvd : k ∣ a * b := h ▸ dvd_mul_of_dvd_left (dvd_mul_left k p) e
      have hpk : p ≤ k := Nat.minFac_le_of_dvd hk hdvd
      have hbig := Nat.mul_le_mul (Nat.mul_le_mul_left p hpk) he
      rw [h] at hbig
      exact (not_le.mpr hr.2) (by simpa only [pow_succ, pow_zero, one_mul, p] using hbig)
    rcases hp.dvd_mul.mp (Nat.minFac_dvd (a * b)) with hd | hd
    · exact le_antisymm (small a b hpb hd rfl) hpa
    · exact le_antisymm (hab.trans (small b a hpa hd (mul_comm b a))) hpa

  /- The canonical product used for the switch. -/
  let splitSide (x : ℕ) : ℕ × ℕ := (x.minFac, x / x.minFac)

  /- Evaluate a block. -/
  let val (u : ℕ × ℕ) : ℕ := u.1 * u.2

  have val_split (x : ℕ) : val (splitSide x) = x :=
    Nat.mul_div_cancel' (Nat.minFac_dvd x)

  have split_val {u : ℕ × ℕ} (hu : block u.1 u.2) : splitSide (val u) = u := by
    obtain ⟨a,b⟩ := u
    change block a b at hu
    have hf := first_factor hu.1 hu.2.1 hu.2.2.2
    change ((a * b).minFac, a * b / (a * b).minFac) = (a,b)
    rw [← hf, Nat.mul_div_cancel_left _ (by have := hu.1; omega : 0 < a)]

  have split_block {x : ℕ} (hr : sift x) (hc : ¬ x.Prime) :
      block (splitSide x).1 (splitSide x).2 := by
    have hx := hr.1
    have hp := Nat.minFac_prime (by omega : x ≠ 1)
    have he := Nat.mul_div_cancel' (Nat.minFac_dvd x)
    refine ⟨hp.two_le, Nat.minFac_le_div (by omega) hc, ?_, ?_⟩
    · change x / x.minFac < x.minFac ^ 2
      exact lt_of_mul_lt_mul_left (show x.minFac * (x / x.minFac) < x.minFac * x.minFac ^ 2 by
        rw [he, ← pow_succ']
        exact hr.2) (Nat.zero_le _)
    · change sift (x.minFac * (x / x.minFac))
      rwa [he]

  have block_composite {a b : ℕ} (hu : block a b) : ¬ (a * b).Prime := by
    intro hp
    have ha := hu.1
    have hb := hu.2.1
    have e := (first_factor ha hb hu.2.2.2).trans hp.minFac_eq
    nlinarith

  /- Sifted integers in the relevant range. -/
  let sides (t : ℕ) := (range (2*t+1)).filter sift

  /- Factor pairs for one side. -/
  let blocks (t : ℕ) :=
    ((range (2*t+1)) ×ˢ (range (2*t+1))).filter (fun u => block u.1 u.2 ∧ val u ≤ 2*t)

  have mem_blocks {t : ℕ} {u : ℕ × ℕ} :
      u ∈ blocks t ↔ block u.1 u.2 ∧ val u ≤ 2*t := by
    refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
    have ha := h.1.1
    have hb := h.1.2.1
    have hc : u.1 * u.2 ≤ 2*t := h.2
    simp only [mem_product, mem_range]
    constructor <;> nlinarith

  have block_to_side {t : ℕ} {u : ℕ × ℕ} (h : u ∈ blocks t) :
      val u ∈ sides t ∧ ¬ (val u).Prime := by
    obtain ⟨hb,hle⟩ := mem_blocks.mp h
    exact ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), hb.2.2.2⟩, block_composite hb⟩

  have side_to_block {x t : ℕ} (h : x ∈ sides t) (hc : ¬ x.Prime) :
      splitSide x ∈ blocks t := by
    obtain ⟨hr,hs⟩ := mem_filter.mp h
    have := mem_range.mp hr
    exact mem_blocks.mpr ⟨split_block hs hc, by rw [val_split]; omega⟩

  /- All ordered survivors. -/
  let pairs (t : ℕ) := (sides t ×ˢ sides t).filter (fun u => u.1 + u.2 = 2*t)

  /- All solutions of ab + y = 2t under the block and side restrictions. -/
  let triples (t : ℕ) := (blocks t ×ˢ sides t).filter (fun u => val u.1 + u.2 = 2*t)

  /- All solutions of ab + cd = 2t under the two block restrictions. -/
  let quads (t : ℕ) := (blocks t ×ˢ blocks t).filter (fun u => val u.1 + val u.2 = 2*t)

  let left (t : ℕ) := (pairs t).filter (fun u => ¬ u.1.Prime)
  let right (t : ℕ) := (pairs t).filter (fun u => ¬ u.2.Prime)

  let A (t : ℕ) := (pairs t).card
  let T (t : ℕ) := (triples t).card
  let D (t : ℕ) := (quads t).card

  /- Prime representations, counted with both orders. -/
  let good (t : ℕ) := (pairs t).filter (fun u => u.1.Prime ∧ u.2.Prime)
  let G (t : ℕ) := (good t).card

  have count_left (t : ℕ) : T t = (left t).card := by
    refine card_bij' (fun u _ => (val u.1, u.2)) (fun v _ => (splitSide v.1, v.2)) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [triples, mem_filter, mem_product] at hu
      obtain ⟨hs,hc⟩ := block_to_side hu.1.1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hs, hu.1.2⟩, hu.2⟩, hc⟩
    · intro v hv
      simp only [left, pairs, mem_filter, mem_product] at hv
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨side_to_block hv.1.1.1 hv.2, hv.1.1.2⟩, by simpa only [val_split] using hv.1.2⟩
    · intro u hu
      simp only [triples, mem_filter, mem_product] at hu
      simp only [split_val (mem_blocks.mp hu.1.1).1]
    · intro v _
      simp only [val_split]

  have count_right (t : ℕ) : (left t).card = (right t).card := by
    refine card_bij' (fun u _ => u.swap) (fun v _ => v.swap) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [left, right, pairs, mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hu ⊢
      exact ⟨⟨hu.1.1.symm, (add_comm _ _).trans hu.1.2⟩, hu.2⟩
    · intro u hu
      simp only [left, right, pairs, mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hu ⊢
      exact ⟨⟨hu.1.1.symm, (add_comm _ _).trans hu.1.2⟩, hu.2⟩
    · intros; rfl
    · intros; rfl

  have count_both (t : ℕ) : D t = (left t ∩ right t).card := by
    refine card_bij' (fun u _ => (val u.1, val u.2))
      (fun v _ => (splitSide v.1, splitSide v.2)) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [quads, mem_filter, mem_product] at hu
      obtain ⟨hs,hc⟩ := block_to_side hu.1.1
      obtain ⟨hs',hc'⟩ := block_to_side hu.1.2
      have hm : (val u.1, val u.2) ∈ pairs t :=
        mem_filter.mpr ⟨mem_product.mpr ⟨hs,hs'⟩, hu.2⟩
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨hm,hc⟩, mem_filter.mpr ⟨hm,hc'⟩⟩
    · intro v hv
      simp only [mem_inter, left, right, pairs, mem_filter, mem_product] at hv
      exact mem_filter.mpr ⟨mem_product.mpr ⟨side_to_block hv.1.1.1.1 hv.1.2,
        side_to_block hv.1.1.1.2 hv.2.2⟩, by simpa only [val_split] using hv.1.1.2⟩
    · intro u hu
      simp only [quads, mem_filter, mem_product] at hu
      simp only [split_val (mem_blocks.mp hu.1.1).1, split_val (mem_blocks.mp hu.1.2).1]
    · intro v _
      simp only [val_split]

  /- The exact count, including the diagonal and square blocks. -/
  have switched (t : ℕ) : G t + 2 * T t = A t + D t := by
    have hs : left t ∪ right t ⊆ pairs t :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have he : good t = pairs t \ (left t ∪ right t) := by
      ext u
      simp only [good, left, right, mem_filter, mem_sdiff, mem_union]
      tauto
    unfold G A
    rw [he, count_left, count_both]
    have := card_sdiff_add_card_eq_card hs
    have := card_union_add_card_inter (left t) (right t)
    have := count_right t
    omega

  intro h₁ h₂ t _ hc ht
  have h : A t < 36 * G t := quadratic (switched t) (h₁ t hc ht) (h₂ t hc ht)
  obtain ⟨⟨x,y⟩,hu⟩ := card_pos.mp (show 0 < (good t).card from
    (show 0 < G t by omega))
  simp only [good, pairs, sides, mem_filter, mem_product] at hu
  obtain ⟨⟨⟨⟨_,hx⟩,⟨_,hy⟩⟩,he⟩,hp,hq⟩ := hu
  rcases le_total x y with hxy | hyx
  · exact ⟨x,y,hx.1,hxy,hp,hq,he⟩
  · exact ⟨y,x,hy.1,hyx,hq,hp,(add_comm _ _).trans he⟩

end OMA.R_OeisA234642_conjecture_R2_H1_R1_H2_R2

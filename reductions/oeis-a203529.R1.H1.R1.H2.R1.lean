import OMAReductions.R_oeis_a203529_R1_H1_R1
import Mathlib

/-!
# Removing prime endpoints in the large-power tail of A203529

Reduction of oeis-a203529.R1.H1.R1.H2. Credit: @TheBeems.
The positive-index facts below and the reindexing argument are adapted
from reductions/oeis-a203529.R1.H1.R1.H1.R1.lean (moduli four and eight).

In the full interval, a new right endpoint k*d + a contributes k - 1
partners if a = 0, k if 0 < a ≤ d/2 and k + 1 otherwise. This suggests H1.
For H2 each marked endpoint has at most one partner per complete block
and possibly one in the last partial block. The representative d, not 0,
handles a complementary residue of zero.

Removing each prime incidence deletes prime-prime edges twice. H3 asks
for the aggregate correction at multiples of d using only primes and
floor sums. No pointwise estimate for individual multiples is needed.
-/

namespace OMA.R_oeis_a203529_R1_H1_R1_H2_R1

open Finset OMA.S_oeis_a203529

private theorem infinite_nonprime : (Set.ofPred (fun x : ℕ => 0 < x ∧ ¬ x.Prime)).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun a : ℕ => 2*(a+2))
    (fun a b h => by dsimp at h; omega) ?_
  intro a
  exact ⟨by omega, Nat.not_prime_of_dvd_of_lt (dvd_mul_right 2 (a+2)) (by decide) (by omega)⟩

private theorem c_lt_iff {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    c i < c j ↔ i < j := by
  rw [c,c,(Nat.nth_strictMono infinite_nonprime).lt_iff_lt]
  omega

private theorem mem_c (i : ℕ) : 0 < c i ∧ ¬ (c i).Prime :=
  Nat.nth_mem_of_infinite infinite_nonprime (i-1)

def H1 : Prop :=
  ∀ m r : ℕ, 4 ≤ r →
    let d := 2 ^ r
    let u := Icc 1 m
    ((u ×ˢ u).filter fun z => z.2 < z.1 ∧ d ∣ z.2 + z.1).card =
      (∑ j ∈ range m, j / d) + (d / 2 - 1) * (m / d) + (m % d - d / 2)

def H2 : Prop :=
  ∀ m d : ℕ, 1 ≤ d → ∀ s : Finset ℕ, s ⊆ Icc 1 m →
    let u := Icc 1 m
    let E := (u ×ˢ u).filter fun z => z.2 < z.1 ∧ d ∣ z.2 + z.1
    (E.filter (fun z => z.1 ∈ s)).card + (E.filter (fun z => z.2 ∈ s)).card ≤
      m / d * s.card + (s.filter fun p => d - p % d ≤ m % d).card

def H3 : Prop :=
  ∀ m r : ℕ, ¬ m.Prime → 4 ≤ r →
    let s := (Icc 1 m).filter Nat.Prime
    let n := m - s.card
    let d := 2 ^ r
    r < n → 2 * d < n →
      (∑ j ∈ range n, j / d) +
          (m / d * s.card + (s.filter fun p => d - p % d ≤ m % d).card) ≤
        (∑ j ∈ range m, j / d) + (d / 2 - 1) * (m / d) + (m % d - d / 2) +
          ((s ×ˢ s).filter fun z => z.2 < z.1 ∧ d ∣ z.2 + z.1).card

lemma prefix_data (n : ℕ) (hn : 1 ≤ n) :
    (Icc 1 n).image c = (Icc 1 (c n)) \ ((Icc 1 (c n)).filter Nat.Prime) ∧
    Set.InjOn c ↑(Icc 1 n) ∧ ¬ (c n).Prime ∧ c n - ((Icc 1 (c n)).filter Nat.Prime).card = n := by
  have himage : (Icc 1 n).image c = (Icc 1 (c n)) \ ((Icc 1 (c n)).filter Nat.Prime) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp hi
      have hle : c i ≤ c n := by
        apply le_of_not_gt
        intro h
        exact (not_lt_of_ge hi₂) ((c_lt_iff hn hi₁).mp h)
      exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨(mem_c i).1, hle⟩,
        fun hp => (mem_c i).2 (mem_filter.mp hp).2⟩
    · intro hx
      obtain ⟨hI, hx'⟩ := mem_sdiff.mp hx
      have hxp : 0 < x ∧ ¬ x.Prime :=
        ⟨(mem_Icc.mp hI).1, fun hp => hx' (mem_filter.mpr ⟨hI, hp⟩)⟩
      let i := Nat.count (fun y : ℕ => 0 < y ∧ ¬ y.Prime) x + 1
      have hi : 1 ≤ i := by dsimp [i]; omega
      have hv : c i = x := by
        simpa [c, i] using (Nat.nth_count (p := fun y : ℕ => 0 < y ∧ ¬ y.Prime) hxp)
      refine mem_image.mpr ⟨i, mem_Icc.mpr ⟨hi, ?_⟩, hv⟩
      by_contra! hlt
      exact (not_lt_of_ge (mem_Icc.mp hI).2) (hv ▸ (c_lt_iff hn hi).mpr hlt)
  have hinj : Set.InjOn c ↑(Icc 1 n) := by
    intro i hi j hj he
    have hi₁ := (mem_Icc.mp (show i ∈ Icc 1 n from hi)).1
    have hj₁ := (mem_Icc.mp (show j ∈ Icc 1 n from hj)).1
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (ne_of_lt ((c_lt_iff hi₁ hj₁).mpr hij) he).elim
    · exact hij
    · exact (ne_of_lt ((c_lt_iff hj₁ hi₁).mpr hij) he.symm).elim
  have hcount := card_sdiff_add_card_eq_card
    (filter_subset Nat.Prime (Icc 1 (c n)))
  rw [← himage, card_image_of_injOn hinj] at hcount
  simp only [Nat.card_Icc] at hcount
  exact ⟨himage, hinj, (mem_c n).2, by omega⟩

lemma indexed_count (d n : ℕ) (hn : 1 ≤ n) :
    let u := Icc 1 (c n)
    let t := u \ (u.filter Nat.Prime)
    ((t ×ˢ t).filter fun z => z.2 < z.1 ∧ d ∣ z.2 + z.1).card =
      ∑ j ∈ Icc 1 n, ∑ i ∈ Ico 1 j, if d ∣ c i + c j then 1 else 0 := by
  intro u t
  obtain ⟨him, hinj, _, _⟩ := prefix_data n hn
  trans ∑ z ∈ t ×ˢ t, if z.2 < z.1 ∧ d ∣ z.2 + z.1 then (1 : ℕ) else 0
  · simp only [Finset.sum_boole, Nat.cast_id]
  have ht : t = (Icc 1 n).image c := him.symm
  rw [Finset.sum_product, ht, Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro j hj
  have hf : Ico 1 j = (Icc 1 n).filter (fun i => i < j) := by
    ext i
    obtain ⟨_, hjn⟩ := mem_Icc.mp hj
    simp only [mem_filter, mem_Icc, mem_Ico]
    omega
  rw [Finset.sum_image hinj, hf, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  have h := c_lt_iff (mem_Icc.mp hi).1 (mem_Icc.mp hj).1
  by_cases hij : i < j <;> simp [h, hij]

lemma endpoint_split (d : ℕ) (u s : Finset ℕ) (hs : s ⊆ u) :
    let e := fun t : Finset ℕ => (t ×ˢ t).filter fun z => z.2 < z.1 ∧ d ∣ z.2 + z.1
    (e (u \ s)).card + ((e u).filter (fun z => z.1 ∈ s)).card +
        ((e u).filter (fun z => z.2 ∈ s)).card =
      (e u).card + (e s).card := by
  intro e
  let a := (e u).filter (fun z => z.1 ∈ s)
  let b := (e u).filter (fun z => z.2 ∈ s)
  have hu : a ∪ b ⊆ e u :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hi : a ∩ b = e s := by
    ext z
    simp only [a, b, e, mem_inter, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨_, hp⟩, h₁⟩, ⟨_, h₂⟩⟩
      exact ⟨⟨h₁, h₂⟩, hp⟩
    · rintro ⟨⟨h₁, h₂⟩, hp⟩
      exact ⟨⟨⟨⟨hs h₁, hs h₂⟩, hp⟩, h₁⟩,
        ⟨⟨⟨hs h₁, hs h₂⟩, hp⟩, h₂⟩⟩
  have hd : e u \ (a ∪ b) = e (u \ s) := by
    ext z
    simp only [a, b, e, mem_sdiff, mem_union, mem_filter, mem_product]
    tauto
  have h₁ := card_union_add_card_inter a b
  have h₂ := card_sdiff_add_card_eq_card hu
  rw [hi] at h₁
  rw [hd] at h₂
  change (e (u \ s)).card + a.card + b.card = (e u).card + (e s).card
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a203529_R1_H1_R1.H2 := by
  intro hfull hcost hprime n r hn hr hrn hlarge
  let m := c n
  let s := (Icc 1 m).filter Nat.Prime
  let d := 2 ^ r
  have hs : s ⊆ Icc 1 m := filter_subset _ _
  obtain ⟨_, _, hm, hcard⟩ := prefix_data n hn
  have h₁ := hfull m r hr
  have h₂ := hcost m d (by change 0 < (2 : ℕ) ^ r; positivity) s hs
  have h₃ := hprime (c n) r hm hr
  dsimp only at h₃
  rw [hcard] at h₃
  have h₄ := h₃ hrn hlarge
  have h₅ := endpoint_split d (Icc 1 m) s hs
  rw [← indexed_count (2 ^ r) n hn]
  dsimp only [m, s, d] at h₁ h₂ h₄ h₅ ⊢
  omega

end OMA.R_oeis_a203529_R1_H1_R1_H2_R1

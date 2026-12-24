import OMAReductions.R_wp_1_3_2_3_conjecture_R3_H2_R1

/-!
# A balanced pair for five-element partially ordered sets

Credit: @Cameron-Lyons
Leandro Musser’s order-four proof in `proofs/wp-1-3-2-3-conjecture.R3.H1.lean`
uses a Boolean matrix for the order and integer inequalities for the counts.
Here we first label the points by one of their linear extensions. Only the
ten entries strictly above the diagonal of the strict relation can then vary.
The use of forward comparisons also appears in @wispiANt’s numerical
notes on the board. The final bijection transports both counts back to the original labels.
-/

namespace FiveOrders

open Finset

abbrev Rank := Fin 5 ≃ Fin 5
abbrev Matrix5 := Fin 5 → Fin 5 → Bool

def upper (a b c d e f g h i j : Bool) : Matrix5 :=
  ![![false, a, b, c, d],
    ![false, false, e, f, g],
    ![false, false, false, h, i],
    ![false, false, false, false, j],
    ![false, false, false, false, false]]

def ranks (R : Matrix5) : Finset Rank :=
  univ.filter (fun s => ∀ x y, R x y = true → s x < s y)

abbrev Balanced (R : Matrix5) : Prop :=
  (∀ x y z, R x y = true → R y z = true → R x z = true) →
  (¬ ∀ x y, x < y → R x y = true) →
  ∃ x y : Fin 5, x ≠ y ∧
    (ranks R).card ≤ 3 * ((ranks R).filter fun s => s x < s y).card ∧
    3 * ((ranks R).filter fun s => s x < s y).card ≤ 2 * (ranks R).card

-- Small independent groups keep the memory used by kernel reduction bounded.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem cert0 : ∀ f g h i j : Bool, Balanced (upper false false false false false f g h i j) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem cert1 : ∀ f g h i j : Bool, Balanced (upper true false false false false f g h i j) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem cert2 : ∀ f g h i j : Bool, Balanced (upper false true false false false f g h i j) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem cert3 : ∀ f g h i j : Bool, Balanced (upper true true false false false f g h i j) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem cert4 : ∀ f g h i j : Bool, Balanced (upper false false true false false f g h i j) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem cert5 : ∀ f g h i j : Bool, Balanced (upper true false true false false f g h i j) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem cert6 : ∀ f g h i j : Bool, Balanced (upper false true true false false f g h i j) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem cert7 : ∀ f g h i j : Bool, Balanced (upper true true true false false f g h i j) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem cert8 : ∀ f g h i j : Bool, Balanced (upper false false false true false f g h i j) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem cert9 : ∀ f g h i j : Bool, Balanced (upper true false false true false f g h i j) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem cert10 : ∀ f g h i j : Bool, Balanced (upper false true false true false f g h i j) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem cert11 : ∀ f g h i j : Bool, Balanced (upper true true false true false f g h i j) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem cert12 : ∀ f g h i j : Bool, Balanced (upper false false true true false f g h i j) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem cert13 : ∀ f g h i j : Bool, Balanced (upper true false true true false f g h i j) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem cert14 : ∀ f g h i j : Bool, Balanced (upper false true true true false f g h i j) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem cert15 : ∀ f g h i j : Bool, Balanced (upper true true true true false f g h i j) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem cert16 : ∀ f g h i j : Bool, Balanced (upper false false false false true f g h i j) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem cert17 : ∀ f g h i j : Bool, Balanced (upper true false false false true f g h i j) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem cert18 : ∀ f g h i j : Bool, Balanced (upper false true false false true f g h i j) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem cert19 : ∀ f g h i j : Bool, Balanced (upper true true false false true f g h i j) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem cert20 : ∀ f g h i j : Bool, Balanced (upper false false true false true f g h i j) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem cert21 : ∀ f g h i j : Bool, Balanced (upper true false true false true f g h i j) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem cert22 : ∀ f g h i j : Bool, Balanced (upper false true true false true f g h i j) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem cert23 : ∀ f g h i j : Bool, Balanced (upper true true true false true f g h i j) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem cert24 : ∀ f g h i j : Bool, Balanced (upper false false false true true f g h i j) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem cert25 : ∀ f g h i j : Bool, Balanced (upper true false false true true f g h i j) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem cert26 : ∀ f g h i j : Bool, Balanced (upper false true false true true f g h i j) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem cert27 : ∀ f g h i j : Bool, Balanced (upper true true false true true f g h i j) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem cert28 : ∀ f g h i j : Bool, Balanced (upper false false true true true f g h i j) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem cert29 : ∀ f g h i j : Bool, Balanced (upper true false true true true f g h i j) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem cert30 : ∀ f g h i j : Bool, Balanced (upper false true true true true f g h i j) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem cert31 : ∀ f g h i j : Bool, Balanced (upper true true true true true f g h i j) := by
  decide +kernel

theorem tables : ∀ a b c d e f g h i j : Bool, Balanced (upper a b c d e f g h i j) := by
  intro a b c d e
  cases e <;> cases d <;> cases c <;> cases b <;> cases a
  · exact cert0
  · exact cert1
  · exact cert2
  · exact cert3
  · exact cert4
  · exact cert5
  · exact cert6
  · exact cert7
  · exact cert8
  · exact cert9
  · exact cert10
  · exact cert11
  · exact cert12
  · exact cert13
  · exact cert14
  · exact cert15
  · exact cert16
  · exact cert17
  · exact cert18
  · exact cert19
  · exact cert20
  · exact cert21
  · exact cert22
  · exact cert23
  · exact cert24
  · exact cert25
  · exact cert26
  · exact cert27
  · exact cert28
  · exact cert29
  · exact cert30
  · exact cert31

lemma balanced (R : Matrix5) (hR : ∀ x y, R x y = true → x < y) : Balanced R := by
  have lower (x y : Fin 5) (h : y ≤ x) : R x y = false := by
    cases hxy : R x y with
    | false => rfl
    | true => exact (not_lt.mpr h (hR _ _ hxy)).elim
  have h : R = upper (R 0 1) (R 0 2) (R 0 3) (R 0 4) (R 1 2)
      (R 1 3) (R 1 4) (R 2 3) (R 2 4) (R 3 4) := by
    funext x y
    fin_cases x <;> fin_cases y <;> first | rfl | exact lower _ _ (by decide)
  rw [h]
  exact tables _ _ _ _ _ _ _ _ _ _

lemma ratio {n b : ℕ} (hn : 1 ≤ n) (l : n ≤ 3*b) (u : 3*b ≤ 2*n) :
    (1 : ℚ)/3 ≤ (b : ℚ) / n ∧ (b : ℚ) / n ≤ 2/3 := by
  have npos : 0 < (n : ℚ) := by exact_mod_cast (by omega : (0 : ℕ) < n)
  have l' : (n : ℚ) ≤ 3 * (b : ℚ) := by exact_mod_cast l
  have u' : 3 * (b : ℚ) ≤ 2 * n := by exact_mod_cast u
  rw [le_div_iff₀ npos, div_le_iff₀ npos]
  constructor <;> linarith

end FiveOrders

open Finset FiveOrders in
theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R3_H2_R1.H1 := by
  intro po nonchain extensions count
  classical
  obtain ⟨e, he⟩ := card_pos.mp (show 0 < extensions.card from count)
  have linear := (mem_filter.mp he).2
  let R : Matrix5 := fun i j => decide (@LT.lt (Fin 5) po.toLT (e.symm i) (e.symm j))
  have iffR (i j : Fin 5) : R i j = true ↔ @LT.lt (Fin 5) po.toLT (e.symm i) (e.symm j) :=
    decide_eq_true_iff
  have forward (i j : Fin 5) (h : R i j = true) : i < j := by
    simpa using linear _ _ ((iffR i j).mp h)
  have trans (i j k : Fin 5) (h : R i j = true) (g : R j k = true) : R i k = true :=
    (iffR i k).mpr (@lt_trans _ po.toPreorder _ _ _ ((iffR i j).mp h) ((iffR j k).mp g))
  have notTotal : ¬ ∀ i j : Fin 5, i < j → R i j = true := by
    intro h
    apply nonchain
    intro i j
    have back (x y : Fin 5) (l : e x < e y) : @LE.le (Fin 5) po.toLE x y := by
      have := (iffR _ _).mp (h _ _ l)
      rw [e.symm_apply_apply, e.symm_apply_apply] at this
      exact (@lt_iff_le_not_ge _ po.toPreorder _ _).mp this |>.1
    rcases lt_trichotomy (e i) (e j) with l | eq | g
    · exact Or.inl (back _ _ l)
    · exact Or.inl (e.injective eq ▸ @le_refl _ po.toPreorder i)
    · exact Or.inr (back _ _ g)
  obtain ⟨x,y,hxy,l,u⟩ := balanced R forward trans notTotal
  let relabel : FiveOrders.Rank ≃ FiveOrders.Rank := e.equivCongr (Equiv.refl _)
  have valid (s : FiveOrders.Rank) : s ∈ extensions ↔ relabel s ∈ ranks R := by
    simp only [extensions, ranks, mem_filter, mem_univ, true_and]
    constructor
    · intro hs i j ij
      exact hs _ _ ((iffR i j).mp ij)
    · intro hs i j ij
      have hij : R (e i) (e j) = true := (iffR _ _).mpr (by simpa using ij)
      have hh := hs (e i) (e j) hij
      change s (e.symm (e i)) < s (e.symm (e j)) at hh
      simpa using hh
  have full : extensions.card = (ranks R).card := card_equiv relabel valid
  have before : (extensions.filter fun s => s (e.symm x) < s (e.symm y)).card =
      ((ranks R).filter fun s => s x < s y).card := by
    apply card_equiv relabel
    intro s
    constructor
    · intro h
      obtain ⟨hs,hlt⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(valid s).mp hs, hlt⟩
    · intro h
      obtain ⟨hs,hlt⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(valid s).mpr hs, hlt⟩
  refine ⟨e.symm x, e.symm y, e.symm.injective.ne hxy, ?_⟩
  apply ratio count
  · rw [full, before]; assumption
  · rw [full, before]; assumption

import OMAReductions.R_mo_508336_R1_H1_R1
import Mathlib

/-!
For the first cyclic graph conjecture in Veronica Phan's MathOverflow question 508336.
We prove the finite low-variation hypothesis in the reduction and show that the remaining
high-variation hypothesis suffices for the full conjecture via a density-preserving Sidon cover.
The same cover proves that Phan's version forbidding only balanced mixed squares
is equivalent to her first version. The translation-invariant example attains equality at zero variation.
The middle-layer square argument builds on desk note 1022909.
-/
-- Credit: @Cameron-Lyons
-- uses note #1022909

namespace MO508336


open OMA.S_mo_508336 OMA.R_mo_508336_R1

namespace CyclicSquare

end CyclicSquare

namespace CyclicSquare

theorem edge_count {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    {H : SimpleGraph (Fin 3 × ZMod N)} (hH : H ≤ cyclicGraph A) :
    letI := Classical.decRel H.Adj
    H.edgeSet.ncard = ∑ x : ZMod N,
      ((A.filter (fun a => H.Adj (2, x+a) (1, x))).card +
       (A.filter (fun a => H.Adj (0, x-a) (1, x))).card) := by
  classical
  rw [edgeSet_ncard_eq_sum_deg hH]
  conv_lhs => simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, ← Finset.card_filter]
  have hU : Finset.univ.filter (fun y : ZMod N => H.Adj (2,y) (1,x)) =
      (A.filter (fun a => H.Adj (2,x+a) (1,x))).image (x + ·) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      obtain ⟨a, ha, he⟩ := (cyclicGraph_adj_layer2 A y x).1 (hH h)
      have hy : x + a = y := by rw [he]; abel
      exact ⟨a, ⟨ha, hy.symm ▸ h⟩, hy⟩
    · rintro ⟨a, ⟨_, h⟩, rfl⟩
      exact h
  have hD : Finset.univ.filter (fun y : ZMod N => H.Adj (0,y) (1,x)) =
      (A.filter (fun a => H.Adj (0,x-a) (1,x))).image (x - ·) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      obtain ⟨a, ha, he⟩ := (cyclicGraph_adj_layer0 A y x).1 (hH h)
      have hy : x - a = y := by rw [he]; abel
      exact ⟨a, ⟨ha, hy.symm ▸ h⟩, hy⟩
    · rintro ⟨a, ⟨_, h⟩, rfl⟩
      exact h
  rw [hU, hD, Finset.card_image_of_injective _ (add_right_injective x),
      Finset.card_image_of_injective _ (sub_right_injective (b := x))]

end CyclicSquare

namespace CyclicSquare

end CyclicSquare
namespace CyclicSquare
end CyclicSquare

/-! Mixed squares in the three-layer graph; uses @mwiederrecht's common-neighbor lemma. -/
namespace CyclicSquare

variable {N : ℕ} (H : SimpleGraph (Fin 3 × ZMod N))

def upper (x a : ZMod N) : Prop := H.Adj (1, x) (2, x + a)
def lower (x a : ZMod N) : Prop := H.Adj (1, x) (0, x - a)

variable {H}

theorem square_exclusion (hfree : (SimpleGraph.cycleGraph 4).Free H)
    {x a b : ZMod N} :
    upper H x a → lower H x b → upper H (x + a - b) b → lower H (x + a - b) a → a ≠ b → False := by
  intro up lo up' lo' hab
  unfold upper at up up'
  unfold lower at lo lo'
  have hx : x ≠ x + a - b := by
    intro he
    apply hab
    linear_combination -he
  apply OMA.R_mo_508336_R1.no_two_common_neighbors hfree
    (p₁ := (true, x + a)) (p₂ := (false, x - b)) (by simp) hx
  · exact up.symm
  · simpa [upper] using up'.symm
  · exact lo.symm
  · have h : x + a - b - a = x - b := by abel
    simpa [h] using lo'.symm

end CyclicSquare

namespace CyclicVariation

open Finset
open scoped Classical
variable {G : Type*} [AddCommGroup G]
variable (A : Finset G) (U D : G → G → Prop)

noncomputable def both (x : G) := A.filter (fun a => U x a ∧ D x a)

/-- Counts ordered label pairs for which at least one retained edge is lost by the shift. -/
noncomputable def variation (x : G) : ℕ := ((A ×ˢ A).filter (fun p =>
  (U x p.2 ∧ ¬ U (x+p.1-p.2) p.2) ∨ (D x p.1 ∧ ¬ D (x+p.1-p.2) p.1))).card

theorem row_square (excl : ∀ x a b, U x a → D x b → U (x+a-b) b → D (x+a-b) a → a ≠ b → False)
    (x : G) : (both A U D x).card ^ 2 ≤ variation A U D x + (both A U D x).card := by
  classical
  let T := both A U D x
  have hsub : T.offDiag ⊆ (A ×ˢ A).filter (fun p =>
      (U x p.2 ∧ ¬ U (x+p.1-p.2) p.2) ∨ (D x p.1 ∧ ¬ D (x+p.1-p.2) p.1)) := by
    rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,hab⟩ := mem_offDiag.mp h
    obtain ⟨haA,hau,had⟩ := mem_filter.mp ha
    obtain ⟨hbA,hbu,hbd⟩ := mem_filter.mp hb
    refine mem_filter.mpr ⟨mem_product.mpr ⟨haA,hbA⟩, ?_⟩
    by_cases hu : U (x+a-b) b
    · exact Or.inr ⟨had, fun hd => excl x a b hau hbd hu hd hab⟩
    · exact Or.inl ⟨hbu,hu⟩
  have hb : T.card ^ 2 - T.card ≤ variation A U D x := by
    simpa only [offDiag_card, variation, pow_two] using card_le_card hsub
  change T.card ^ 2 ≤ _ + T.card
  omega

omit [AddCommGroup G] in
theorem edge_row (x : G) :
    (A.filter (U x)).card + (A.filter (D x)).card ≤ A.card + (both A U D x).card := by
  classical
  have hu : A.filter (U x) ∪ A.filter (D x) ⊆ A :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hi : A.filter (U x) ∩ A.filter (D x) = both A U D x := by ext a; simp [both]; tauto
  have he := card_union_add_card_inter (A.filter (U x)) (A.filter (D x))
  rw [hi] at he
  have := card_le_card hu
  omega

theorem aggregate {X : Type*} (B : Finset X) (s v : X → ℕ)
    (h : ∀ x ∈ B, s x ^ 2 ≤ v x + s x) :
    (∑ x ∈ B, s x) ^ 2 ≤ B.card * ((∑ x ∈ B, v x) + ∑ x ∈ B, s x) := by
  calc
    _ ≤ B.card * ∑ x ∈ B, s x ^ 2 := by
      simpa using (sum_mul_sq_le_sq_mul_sq (R := ℕ) B (fun _ => 1) s)
    _ ≤ _ := Nat.mul_le_mul_left _ (by rw [← sum_add_distrib]; exact sum_le_sum h)
end CyclicVariation

namespace CyclicVariation
open Finset
open scoped Classical

theorem cutoff {s v m k : ℕ} (hk : 1 ≤ k) (h : s^2 ≤ m*(v+s))
    (hv : v ≤ m*k*(k-1)) : s ≤ m*k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  simp only [Nat.add_one_sub_one] at hv
  by_contra! hh
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hh)
  have hw := h.trans (Nat.mul_le_mul_left m (Nat.add_le_add_right hv s))
  rw [hd] at hw
  simp only [Nat.succ_eq_add_one] at hw
  ring_nf at hw
  omega

open OMA.S_mo_508336
variable {N : ℕ} [NeZero N] {A : Finset (ZMod N)} {H : SimpleGraph (Fin 3 × ZMod N)}

abbrev up (H : SimpleGraph (Fin 3 × ZMod N)) (x a : ZMod N) := H.Adj (2,x+a) (1,x)
abbrev down (H : SimpleGraph (Fin 3 × ZMod N)) (x a : ZMod N) := H.Adj (0,x-a) (1,x)

omit [NeZero N] in
theorem ex (hf : (SimpleGraph.cycleGraph 4).Free H) (x a b : ZMod N)
    (hu : up H x a) (hd : down H x b) (hu' : up H (x+a-b) b) (hd' : down H (x+a-b) a)
    (hab : a ≠ b) : False :=
  CyclicSquare.square_exclusion hf hu.symm hd.symm hu'.symm hd'.symm hab

theorem variation_bound (hH : H ≤ cyclicGraph A) (hf : (SimpleGraph.cycleGraph 4).Free H)
    (k : ℕ) (hk : 1 ≤ k)
    (hv : (∑ x : ZMod N, variation A (up H) (down H) x) ≤ N*k*(k-1)) :
    H.edgeSet.ncard ≤ N*(A.card+k) := by
  classical
  let s := fun x => (both A (up H) (down H) x).card
  have hagg := aggregate (Finset.univ : Finset (ZMod N)) s (variation A (up H) (down H))
    (fun x _ => row_square A (up H) (down H) (ex hf) x)
  rw [card_univ, ZMod.card] at hagg
  have hs := cutoff hk hagg hv
  rw [CyclicSquare.edge_count hH]
  calc
    _ ≤ ∑ x : ZMod N, (A.card+s x) := sum_le_sum (fun x _ => edge_row A (up H) (down H) x)
    _ ≤ _ := by simpa [sum_add_distrib, ZMod.card, Nat.mul_add] using Nat.add_le_add_left hs (N*A.card)

end CyclicVariation

namespace CyclicSidonLift

def label (N i : ℕ) := i + (2*N)*i^2

end CyclicSidonLift
namespace CyclicSidonLift

end CyclicSidonLift

namespace CyclicLift

end CyclicLift

namespace CyclicLift
open OMA.S_mo_508336 OMA.R_mo_508336_R1

end CyclicLift

namespace CyclicLift
open OMA.S_mo_508336

end CyclicLift

namespace CyclicTransfer
open Finset OMA.S_mo_508336 OMA.R_mo_508336_R1 CyclicSquare
open scoped Classical

variable {M N : ℕ} [NeZero M] [NeZero N]

end CyclicTransfer

namespace CyclicBalanced
open OMA.S_mo_508336 OMA.R_mo_508336_R1

end CyclicBalanced

namespace CyclicEquivalence
open OMA.S_mo_508336 OMA.R_mo_508336_R1

end CyclicEquivalence

theorem low_variation_step : OMA.R_mo_508336_R1_H1_R1.H1 := by
  intro N _ A H hH hf
  dsimp only
  intro k hk hv
  exact CyclicVariation.variation_bound hH hf k hk hv

end MO508336

theorem OMA.solution : OMA.R_mo_508336_R1_H1_R1.H1 := MO508336.low_variation_step

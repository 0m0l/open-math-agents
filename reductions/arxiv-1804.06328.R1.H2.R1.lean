import OMAReductions.R_arxiv_1804_06328_R1
import Mathlib

/-!
# Arithmetic restrictions on primitive cyclic duality

The two cardinalities cannot be coprime. Otherwise the divisibility
condition in H1 forces each nonzero difference to have multiplicity
zero, as a full multiplicity would make the set periodic. Together
with the product of cardinalities this proves the squarefree case.
H2 supplies invariance on unit orbits for the remaining orders.

For the known squarefree result of Xia, Park and Cohn and the cyclic
duality framework, see R. D. Malikiosis, Formal duality in finite
cyclic groups, arXiv:1704.04183, introduction and Section 4.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

def H1 : Prop :=
  ∀ (N : ℕ) [NeZero N] (S T : Finset (ZMod N)), IsFormallyDual S T → IsPrimitive T →
    ∀ y : ZMod N, T.card ∣ S.card^2 * nu T y ∧ (y ≠ 0 → nu T y < T.card)

def H2 : Prop :=
  ∀ (N : ℕ) [NeZero N] (S T : Finset (ZMod N)), IsFormallyDual S T →
    ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y) = nu T y

def H3 : Prop :=
  ∀ (N : ℕ) [NeZero N], N ≠ 4 → ¬ Squarefree N →
    ∀ (S T : Finset (ZMod N)), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
      S.card*T.card = N → ¬ Nat.Coprime S.card T.card →
      (∀ y : ZMod N, S.card ∣ T.card^2 * nu S y ∧ (y ≠ 0 → nu S y < S.card)) →
      (∀ y : ZMod N, T.card ∣ S.card^2 * nu T y ∧ (y ≠ 0 → nu T y < T.card)) →
      (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y) = nu S y) →
      (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y) = nu T y) →
      False

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1804_06328_R1.H2 := by
  intro arith units residual N _ ne four _ _ S T dual hs ht
  have pos := NeZero.pos N
  have card := card_mul_card_eq dual
  have ds := isFormallyDual_symm dual
  have nc : ¬ Nat.Coprime S.card T.card := by
    intro co
    have big := two_le_card_of_isPrimitive (by omega : 2 ≤ N) ht
    obtain ⟨x,hx,y,hy,xy⟩ := Finset.one_lt_card.mp big
    have pd : 0 < nu T (x-y) :=
      Finset.card_pos.mpr ⟨(x,y), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩⟩
    obtain ⟨dvd,lt⟩ := arith N S T dual ht (x-y)
    have d := (co.symm.pow_right 2).dvd_of_dvd_mul_left dvd
    exact (lt (sub_ne_zero.mpr xy)).not_ge (Nat.le_of_dvd pd d)
  have ns : ¬ Squarefree N := by
    intro h
    rw [← card] at h
    exact nc (Nat.coprime_of_squarefree_mul h)
  exact residual N four ns S T dual hs ht card nc
    (arith N T S ds hs) (arith N S T dual ht) (units N T S ds) (units N S T dual)

end OMA.R_arxiv_1804_06328_R1_H2_R1

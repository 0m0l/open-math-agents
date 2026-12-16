import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R3
import Mathlib

/-!
# A one-level size test and a parity test for divisible classes

Write A[n] for the subgroup killed by 2^n. Multiplication by 2^n
identifies the quotient A[n+1]/A[n] with a descending subgroup of A[1].
Consequently, one level of size below 4^n forces all later indices
to be below four. A square index at even one such later level then
forces the quotient to vanish.

Both arithmetic inputs concern only the split curves in the parent.
The size bound alone allows one divisible direction, while the square
index condition alone allows two.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R3_H1_R1

/-- A single finite layer below the growth of two independent towers. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    (∃ i : K, i ^ 2 = -1) →
    (∃ e₁ e₂ e₃ : K, ∀ x : K,
      4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆ = 4 * (x - e₁) * (x - e₂) * (x - e₃)) →
    let s := fun n : ℕ => Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ n : ℕ, 0 < s n ∧ s n < 4 ^ n

/-- At arbitrarily high levels the successive index is a square.
The positivity condition excludes infinite layers under the cardinal convention. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    (∃ i : K, i ^ 2 = -1) →
    (∃ e₁ e₂ e₃ : K, ∀ x : K,
      4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆ = 4 * (x - e₁) * (x - e₂) * (x - e₃)) →
    let s := fun n : ℕ => Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∀ N : ℕ, ∃ n ≥ N, 0 < s (n + 1) ∧ ∃ k : ℕ, s (n + 1) = k ^ 2 * s n

section
variable (A : Type*) [AddCommGroup A]

private abbrev Layer (n : ℕ) := {x : A // (2 ^ n : ℕ) • x = 0}
private abbrev TopImage (n : ℕ) :=
  {x : A // (2 : ℕ) • x = 0 ∧ ∃ y : A, (2 ^ n : ℕ) • y = x}

private lemma count_layer (n : ℕ) :
    Nat.card (Layer A (n + 1)) = Nat.card (TopImage A n) * Nat.card (Layer A n) := by
  choose lift hlift using fun t : TopImage A n => t.property.2
  let top : Layer A (n + 1) → TopImage A n := fun z =>
    ⟨(2 ^ n : ℕ) • z.val, by rw [← mul_smul, ← pow_succ']; exact z.property, z.val, rfl⟩
  let f : Layer A (n + 1) → TopImage A n × Layer A n := fun z =>
    (top z, ⟨z.val - lift (top z), by rw [smul_sub, hlift]; exact sub_self _⟩)
  let g : TopImage A n × Layer A n → Layer A (n + 1) := fun p =>
    ⟨p.2.val + lift p.1, by
      rw [pow_succ', mul_smul, smul_add, p.2.property, zero_add, hlift]
      exact p.1.property.1⟩
  have htop (p : TopImage A n × Layer A n) : top (g p) = p.1 := by
    apply Subtype.ext
    change (2 ^ n : ℕ) • (p.2.val + lift p.1) = p.1.val
    rw [smul_add, p.2.property, zero_add, hlift]
  rw [← Nat.card_prod]
  apply Nat.card_congr
  refine ⟨f, g, ?_, ?_⟩
  · intro z
    exact Subtype.ext (sub_add_cancel z.val (lift (top z)))
  · intro p
    refine Prod.ext (htop p) (Subtype.ext ?_)
    change p.2.val + lift p.1 - lift (top (g p)) = p.2.val
    rw [htop, add_sub_cancel_right]

private lemma index_bound {n : ℕ} (m : ℕ) (hm : m ≤ n)
    (hpos : 0 < Nat.card (Layer A m)) :
    Nat.card (TopImage A n) ^ m ≤ Nat.card (Layer A m) := by
  induction m with
  | zero => rw [pow_zero]; omega
  | succ m ih =>
    rw [count_layer] at hpos ⊢
    have hleft := Nat.pos_of_mul_pos_right hpos
    have hright := Nat.pos_of_mul_pos_left hpos
    have : Finite (TopImage A m) := (Nat.card_pos_iff.mp hleft).2
    have hmn : m ≤ n := by omega
    let embed : TopImage A n → TopImage A m := fun x =>
      ⟨x.val, x.property.1, by
        obtain ⟨y, hy⟩ := x.property.2
        refine ⟨(2 ^ (n - m) : ℕ) • y, ?_⟩
        rw [← mul_smul, ← pow_add, Nat.add_sub_of_le hmn, hy]⟩
    have hinj : Function.Injective embed :=
      fun _ _ h => Subtype.ext (congrArg (fun t : TopImage A m => t.val) h)
    rw [pow_succ']
    exact Nat.mul_le_mul (Nat.card_le_card_of_injective embed hinj) (ih hmn hright)

private lemma vanish (m n k : ℕ) (hmn : m ≤ n)
    (hm : 0 < Nat.card (Layer A m)) (hsmall : Nat.card (Layer A m) < 4 ^ m)
    (hn : 0 < Nat.card (Layer A (n + 1)))
    (hsq : Nat.card (Layer A (n + 1)) = k ^ 2 * Nat.card (Layer A n))
    (x : A) (hx : (2 : ℕ) • x = 0) (hy : ∃ y : A, (2 ^ n : ℕ) • y = x) : x = 0 := by
  rw [count_layer] at hn hsq
  have hcard := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mul_pos_left hn) hsq
  have hlt : Nat.card (TopImage A n) < 4 := by
    by_contra! h
    exact (not_le_of_gt hsmall) ((Nat.pow_le_pow_left h m).trans (index_bound A m hmn hm))
  have hk : k < 2 := by
    by_contra! h
    have h4 : 4 ≤ k ^ 2 := Nat.pow_le_pow_left h 2
    omega
  have hone : Nat.card (TopImage A n) = 1 := by
    have hp := Nat.pos_of_mul_pos_right hn
    interval_cases k <;> norm_num at hcard <;> omega
  have hsub := (Nat.card_eq_one_iff_unique.mp hone).1
  exact congrArg Subtype.val (hsub.elim (⟨x, hx, hy⟩ : TopImage A n)
    ⟨0, smul_zero _, 0, smul_zero _⟩)

end

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R3.H1 := by
  intro hsize hpar K _ _ _ E _ hi hsplit x hx hdiv
  obtain ⟨m, hm, hsmall⟩ := hsize K E hi hsplit
  obtain ⟨n, hmn, hn, k, hsq⟩ := hpar K E hi hsplit m
  exact vanish E.tateShafarevich m n k hmn hm hsmall hn hsq x hx (hdiv n)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R3_H1_R1

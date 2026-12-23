import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R3
import Mathlib

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R3_H2_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ),
    N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card →
    ∃ r : Fin 12, N < 12 * ((A ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ p.2 % 12 = r.val)).card

def H2 : Prop :=
  ∃ L : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N*(A ∩ Icc (t+1) (t+M)).card^3 < M*A.card^3) →
    N < ((A ×ˢ Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)).card →
    N*A.card < ((A ×ˢ A).image (fun p => p.1+p.2)).card^2 →
    ¬ (∃ (P : ℕ) (hp : NeZero P), letI := hp
      N < P ∧ 64 ≤ P ∧ P ≤ 10000*(N+1) ∧
      ∃ lo hi b : ℕ, lo ≤ hi ∧ hi ≤ N+1 ∧ 0 < b ∧ b ≤ A.card ∧ A.card^3 ≤ N*b^2 ∧
      ∃ s₀ s₁ : ZMod P,
      let l := P/64
      let c (x : ℕ) := decide (x ∈ Icc lo hi)
      let r (x d : ℕ) :=
        let v := ((if c x then s₁ else s₀) * (d : ZMod P)).val
        min v (P-v)
      let w (x d : ℕ) := let y := x+d; let z := y+d
        if c x = c y then
          if c x = c z then P*(l-2*r x d) else l*(l-r x d)
        else if c x = c z then l*(l-r x (2*d)) else l*(l-r y d)
      P^2*b + (∑ p ∈ (A ×ˢ Icc 1 N).filter
        (fun p => p.1+p.2 ∈ A ∧ p.1+2*p.2 ∈ A), w p.1 p.2) ≤ P*A.card*l) →
    (∃ r₀ : Fin 12, N < 12 * ((A ×ˢ Icc 1 N).filter
      (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A ∧ p.2 % 12 = r₀.val)).card) →
    ∃ B ⊆ A, B.Nonempty ∧ ∃ m k r : ℕ, 0 < m ∧ m ≤ 12^k ∧
      ∃ d : Fin r → ℕ → ℕ, (∀ u i, 3^i ≤ d u i ∧ d u i < 3^(i+1)) ∧
        A.card^3 * 9^k * 16^r * (B.card + ((B ×ˢ Icc 1 N).filter
          (fun p => p.1+p.2∈B ∧ p.1+2*p.2∈B ∧ m ∣ p.2 ∧
            ∀ u, p.2 ≠ d u (Nat.log 3 p.2))).card) ≤ L*N*B.card^3

theorem prove_H1 : H1 := by
  intro N A hlt
  let E : Finset (ℕ × ℕ) :=
    (A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)
  let fib : Fin 12 → Finset (ℕ × ℕ) := fun r => E.filter (fun p => p.2 % 12 = r.val)
  have hsum : ∑ r : Fin 12, (fib r).card = E.card := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := fun p : ℕ × ℕ => (⟨p.2 % 12, Nat.mod_lt _ (by decide)⟩ : Fin 12))
      (s := E) (t := (Finset.univ : Finset (Fin 12))) (fun _ _ => Finset.mem_univ _)
    rw [h]
    refine Finset.sum_congr rfl (fun r _ => congrArg Finset.card ?_)
    ext p
    simp [fib, Fin.ext_iff]
  by_contra! hle
  have hsum_le : ∑ r : Fin 12, 12 * (fib r).card ≤ ∑ _r : Fin 12, N := by
    refine Finset.sum_le_sum (fun r _ => ?_)
    have hfib_eq : fib r = (A ×ˢ Finset.Icc 1 N).filter
        (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ p.2 % 12 = r.val) := by
      ext p
      simp [fib, E, and_assoc]
    rw [hfib_eq]
    exact hle r
  rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum_le
  change N < E.card at hlt
  omega

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R3.H2 := by
  intro hH1 hH2
  rcases hH2 with ⟨L, hstep⟩
  refine ⟨L, fun N A hN hsub hfree hflat htrip hsum hnot => ?_⟩
  exact hstep N A hN hsub hfree hflat htrip hsum hnot (hH1 N A htrip)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R3_H2_R1

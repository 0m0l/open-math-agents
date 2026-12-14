import OMAReductions.R_erdos_530_R1
import Mathlib

/-!
# erdos-530.R1.H2: Freiman 2-isomorphism from any finite set of reals to integers

Given any finite set `A : Finset ℝ`, its `ℚ`-linear span `V = Submodule.span ℚ (A : Set ℝ)` is
finite-dimensional over `ℚ`. Choosing a finite `ℚ`-basis `b : Module.Basis (Fin r) ℚ V`, clearing
all coordinate denominators by their common product `D > 0` yields integer coordinates `p a i` with
`|p a i| ≤ M`. Encoding each `a ∈ A` in base `B = 4 * M + 1` as
`f a = ∑ i : Fin r, p a i * B ^ (i : ℕ)` avoids all carries when evaluating
`f a + f b - (f c + f d)`, giving `a + b = c + d ↔ f a + f b = f c + f d` on `A`.
-/

namespace OMA.Proof_erdos_530_R1_H2

open Finset

private lemma zero_carry_int : ∀ {r : ℕ} (B : ℤ), 0 < B →
    ∀ g : Fin r → ℤ, (∀ i, |g i| < B) →
    (∑ i : Fin r, g i * B ^ (i : ℕ)) = 0 → ∀ i, g i = 0
  | 0, _, _, _, _, _, i => Fin.elim0 i
  | r + 1, B, hB, g, hlt, hsum, i => by
    rw [Fin.sum_univ_succ] at hsum
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ'] at hsum
    have hpull : ∑ x : Fin r, g x.succ * (B * B ^ (x : ℕ)) =
        B * ∑ x : Fin r, g x.succ * B ^ (x : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hpull] at hsum
    have hdvd : B ∣ g 0 := ⟨-(∑ x : Fin r, g x.succ * B ^ (x : ℕ)), by linarith⟩
    have hg0 : g 0 = 0 := by
      obtain ⟨k, hk⟩ := hdvd
      have h0 : |g 0| < B := hlt 0
      rw [hk, abs_mul, abs_of_pos hB] at h0
      have hk0 : |k| < 1 := by nlinarith
      have : k = 0 := by rw [abs_lt] at hk0; omega
      rw [hk, this, mul_zero]
    rw [hg0, zero_add] at hsum
    have hrest : ∑ x : Fin r, g x.succ * B ^ (x : ℕ) = 0 :=
      (mul_eq_zero.mp hsum).resolve_left hB.ne'
    have hih := zero_carry_int B hB (fun x => g x.succ) (fun x => hlt x.succ) hrest
    cases i using Fin.cases with
    | zero => exact hg0
    | succ x => exact hih x

end OMA.Proof_erdos_530_R1_H2

theorem OMA.solution : OMA.R_erdos_530_R1.H2 := by
  classical
  intro A
  let V : Submodule ℚ ℝ := Submodule.span ℚ (A : Set ℝ)
  have : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ A.finite_toSet
  let b := Module.finBasis ℚ V
  set r : ℕ := Module.finrank ℚ V
  let coord : ℝ → Fin r → ℚ := fun x i =>
    if hx : x ∈ A then b.repr ⟨x, Submodule.subset_span hx⟩ i else 0
  let D : ℕ := ∏ a ∈ A, ∏ i : Fin r, (coord a i).den
  have hD_pos : 0 < D :=
    Finset.prod_pos fun a _ => Finset.prod_pos fun i _ => (coord a i).pos
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let p : ℝ → Fin r → ℤ := fun a i =>
    (coord a i).num * ((D / (coord a i).den : ℕ) : ℤ)
  have hp_cast : ∀ a ∈ A, ∀ i : Fin r, (p a i : ℚ) = (D : ℚ) * coord a i := by
    intro a ha i
    dsimp [p]
    have hdvd : (coord a i).den ∣ D := by
      have h1 : (coord a i).den ∣ ∏ j : Fin r, (coord a j).den :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      exact h1.trans (Finset.dvd_prod_of_mem _ ha)
    have hmul_nat : (D / (coord a i).den) * (coord a i).den = D := Nat.div_mul_cancel hdvd
    have hrat := (coord a i).mul_den_eq_num
    have hmul_q : ((D / (coord a i).den : ℕ) : ℚ) * ((coord a i).den : ℚ) = (D : ℚ) := by
      exact_mod_cast hmul_nat
    push_cast
    calc
      ((coord a i).num : ℚ) * ((D / (coord a i).den : ℕ) : ℚ)
          = (coord a i * ((coord a i).den : ℚ)) * ((D / (coord a i).den : ℕ) : ℚ) := by rw [hrat]
      _ = coord a i * (((D / (coord a i).den : ℕ) : ℚ) * ((coord a i).den : ℚ)) := by ring
      _ = (D : ℚ) * coord a i := by rw [hmul_q, mul_comm]
  set M : ℕ := A.sup fun a => Finset.univ.sup fun i : Fin r => (p a i).natAbs
  set B : ℤ := 4 * (M : ℤ) + 1
  have hB_pos : 0 < B := by dsimp [B]; omega
  have hp_bound : ∀ a ∈ A, ∀ i : Fin r, |p a i| ≤ (M : ℤ) := by
    intro a ha i
    have h1 : (p a i).natAbs ≤ Finset.univ.sup (fun j : Fin r => (p a j).natAbs) :=
      Finset.le_sup (f := fun j : Fin r => (p a j).natAbs) (Finset.mem_univ i)
    have h2 : Finset.univ.sup (fun j : Fin r => (p a j).natAbs) ≤ M :=
      Finset.le_sup (f := fun x => Finset.univ.sup fun j : Fin r => (p x j).natAbs) ha
    have h3 : (p a i).natAbs ≤ M := le_trans h1 h2
    have habs : (|p a i| : ℤ) = ((p a i).natAbs : ℤ) := (Int.natCast_natAbs _).symm
    omega
  let f : ℝ → ℤ := fun a => ∑ i : Fin r, p a i * B ^ (i : ℕ)
  refine ⟨f, fun a ha b' hb c hc d hd => ?_⟩
  have hcoord_iff : a + b' = c + d ↔ ∀ i : Fin r, coord a i + coord b' i = coord c i + coord d i := by
    let va : V := ⟨a, Submodule.subset_span ha⟩
    let vb : V := ⟨b', Submodule.subset_span hb⟩
    let vc : V := ⟨c, Submodule.subset_span hc⟩
    let vd : V := ⟨d, Submodule.subset_span hd⟩
    have hsum_iff : a + b' = c + d ↔ va + vb = vc + vd := by
      constructor
      · intro h; ext; exact h
      · intro h; exact congrArg Subtype.val h
    rw [hsum_iff, ← b.repr.injective.eq_iff, map_add, map_add, Finsupp.ext_iff]
    refine forall_congr' fun i => ?_
    simp only [Finsupp.coe_add, Pi.add_apply, coord, dif_pos ha, dif_pos hb, dif_pos hc, dif_pos hd,
      va, vb, vc, vd]
  have hp_iff : (∀ i : Fin r, coord a i + coord b' i = coord c i + coord d i) ↔
      (∀ i : Fin r, p a i + p b' i = p c i + p d i) := by
    refine forall_congr' fun i => ?_
    constructor
    · intro h
      have hq : ((p a i + p b' i : ℤ) : ℚ) = ((p c i + p d i : ℤ) : ℚ) := by
        push_cast
        rw [hp_cast a ha i, hp_cast b' hb i, hp_cast c hc i, hp_cast d hd i, ← mul_add, ← mul_add, h]
      exact_mod_cast hq
    · intro h
      have hq : (D : ℚ) * (coord a i + coord b' i) = (D : ℚ) * (coord c i + coord d i) := by
        rw [mul_add, mul_add, ← hp_cast a ha i, ← hp_cast b' hb i, ← hp_cast c hc i, ← hp_cast d hd i]
        exact_mod_cast h
      exact mul_left_cancel₀ hD_ne hq
  rw [hcoord_iff, hp_iff]
  constructor
  · intro h
    dsimp [f]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_mul, ← add_mul, h i]
  · intro hf
    let g : Fin r → ℤ := fun i => p a i + p b' i - (p c i + p d i)
    have hg_lt : ∀ i, |g i| < B := by
      intro i
      have h1 := hp_bound a ha i
      have h2 := hp_bound b' hb i
      have h3 := hp_bound c hc i
      have h4 := hp_bound d hd i
      dsimp [g, B]
      rw [abs_lt]
      rw [abs_le] at h1 h2 h3 h4
      constructor <;> omega
    have hg_sum : ∑ i : Fin r, g i * B ^ (i : ℕ) = 0 := by
      dsimp [g, f] at hf ⊢
      have hsub : ∑ i : Fin r, (p a i + p b' i - (p c i + p d i)) * B ^ (i : ℕ) =
          (∑ i : Fin r, p a i * B ^ (i : ℕ) + ∑ i : Fin r, p b' i * B ^ (i : ℕ)) -
          (∑ i : Fin r, p c i * B ^ (i : ℕ) + ∑ i : Fin r, p d i * B ^ (i : ℕ)) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsub, hf, sub_self]
    intro i
    have h0 := OMA.Proof_erdos_530_R1_H2.zero_carry_int B hB_pos g hg_lt hg_sum i
    dsimp [g] at h0
    omega

import FormalConjectures.GreensOpenProblems.«21»
import Mathlib.Algebra.Field.ZMod

/-!
# Equal coefficients in the modular Fox–Kleitman problem

Credit: @bigdegenenergy
-/

namespace OMA.R_Green21_green_21_variants_fox_kleitman_modular_R3

open Finset

/-- The equal-coefficient case after cancelling the common coefficient. -/
def H1 : Prop :=
  ∀ (k p : ℕ), 0 < k → p.Prime → (k : ZMod p) ≠ 0 →
    ∃ col : (ZMod p)ˣ → Fin k, ∀ x : Fin k → (ZMod p)ˣ,
      (∀ i j, col (x i) = col (x j)) → ∑ i, (x i : ZMod p) ≠ 0

/-- The open remainder: a uniform bound for nonconstant coefficient vectors modulo `p`. -/
def H2 : Prop :=
  ∃ g : ℕ → ℕ, ∀ (k p : ℕ), 0 < k → p.Prime → ∀ a : Fin k → ℤ,
    (∀ I : Finset (Fin k), (p : ℤ) ∣ ∑ i ∈ I, a i → I = ∅) →
    (∃ i j, (a i : ZMod p) ≠ (a j : ZMod p)) →
    ∃ col : (ZMod p)ˣ → Fin (g k), ∀ x : Fin k → (ZMod p)ˣ,
      (∀ i j, col (x i) = col (x j)) → ∑ i, (a i : ZMod p) * (x i : ZMod p) ≠ 0

/-- Colour by `⌊k * val(x) / p⌋`. For a tuple of colour `q`, the sum of its
canonical representatives lies strictly between `q * p` and `(q + 1) * p`.
The lower endpoint is strict because `k * val(x)` is nonzero modulo `p`. -/
theorem equal_case : H1 := by
  intro k p hk hp hkp
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let col : (ZMod p)ˣ → Fin k := fun u =>
    ⟨k * (u : ZMod p).val / p, (Nat.div_lt_iff_lt_mul hp.pos).2
      (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (u : ZMod p)) hk)⟩
  refine ⟨col, ?_⟩
  intro x hmono hzero
  let i₀ : Fin k := ⟨0, hk⟩
  let q : ℕ := (col (x i₀)).val
  let v : Fin k → ℕ := fun i => (x i : ZMod p).val
  have hq (i : Fin k) : k * v i / p = q := congrArg Fin.val (hmono i i₀)
  have hlo (i : Fin k) : q * p < k * v i := by
    apply lt_of_le_of_ne
    · rw [← hq i]
      exact Nat.div_mul_le_self _ _
    · intro heq
      have hcast := congrArg (fun n : ℕ => (n : ZMod p)) heq
      have hzero' : (k : ZMod p) * (x i : ZMod p) = 0 := by
        simpa only [Nat.cast_mul, ZMod.natCast_self, mul_zero, v, ZMod.natCast_zmod_val]
          using hcast.symm
      exact mul_ne_zero hkp (Units.ne_zero _) hzero'
  have hhi (i : Fin k) : k * v i < (q + 1) * p := by
    apply (Nat.div_lt_iff_lt_mul hp.pos).1
    rw [hq i]
    exact Nat.lt_succ_self q
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨i₀, mem_univ _⟩
  have hsumlo : q * p < ∑ i, v i := by
    have h := sum_lt_sum_of_nonempty hne (fun i _ => hlo i)
    rw [← mul_sum univ v k] at h
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact (mul_lt_mul_iff_of_pos_left hk).1 h
  have hsumhi : ∑ i, v i < (q + 1) * p := by
    have h := sum_lt_sum_of_nonempty hne (fun i _ => hhi i)
    rw [← mul_sum univ v k] at h
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact (mul_lt_mul_iff_of_pos_left hk).1 h
  have hcast : ((∑ i, v i : ℕ) : ZMod p) = 0 := by
    simpa only [Nat.cast_sum, v, ZMod.natCast_zmod_val] using hzero
  obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff (∑ i, v i) p).1 hcast
  rw [hm, mul_comm p m] at hsumlo hsumhi
  have hmq := (mul_lt_mul_iff_of_pos_right hp.pos).1 hsumlo
  have hqm := (mul_lt_mul_iff_of_pos_right hp.pos).1 hsumhi
  omega

/-- On the congruent branch, admissibility of the full index set ensures that
both the common coefficient and the arity are nonzero modulo `p`.
On the other branch use the remainder bound, and enlarge either palette. -/
theorem main : H1 → H2 → type_of% @Green21.green_21.variants.fox_kleitman_modular := by
  classical
  intro h₁ h₂
  obtain ⟨g, hg⟩ := h₂
  refine ⟨fun k => max k (g k), ?_⟩
  intro k p hk hp a ha
  let : Fact p.Prime := ⟨hp⟩
  have hsmall : ∃ m : ℕ, m ≤ max k (g k) ∧
      ∃ col : (ZMod p)ˣ → Fin m, ∀ x : Fin k → (ZMod p)ˣ,
        (∀ i j, col (x i) = col (x j)) → ∑ i, (a i : ZMod p) * (x i : ZMod p) ≠ 0 := by
    by_cases hdiff : ∃ i j, (a i : ZMod p) ≠ (a j : ZMod p)
    · exact ⟨g k, le_max_right _ _, hg k p hk hp a ha hdiff⟩
    · push Not at hdiff
      let i₀ : Fin k := ⟨0, hk⟩
      have htotal : (k : ZMod p) * (a i₀ : ZMod p) ≠ 0 := by
        intro hz
        have hcast : ((∑ i, a i : ℤ) : ZMod p) = 0 := by
          calc
            _ = ∑ i, (a i : ZMod p) := Int.cast_sum _ _
            _ = ∑ _i : Fin k, (a i₀ : ZMod p) := sum_congr rfl fun i _ => hdiff i i₀
            _ = 0 := by simpa [nsmul_eq_mul] using hz
        have hempty := ha univ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hcast)
        exact (show (univ : Finset (Fin k)).Nonempty from ⟨i₀, mem_univ _⟩).ne_empty hempty
      have hkp : (k : ZMod p) ≠ 0 := fun hz => htotal (by rw [hz, zero_mul])
      have ha₀ : (a i₀ : ZMod p) ≠ 0 := fun hz => htotal (by rw [hz, mul_zero])
      obtain ⟨col, hcol⟩ := h₁ k p hk hp hkp
      refine ⟨k, le_max_left _ _, col, fun x hx => ?_⟩
      have hfactor : ∑ i, (a i : ZMod p) * (x i : ZMod p) =
          (a i₀ : ZMod p) * ∑ i, (x i : ZMod p) := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => congrArg (fun z => z * (x i : ZMod p)) (hdiff i i₀)
      rw [hfactor]
      exact mul_ne_zero ha₀ (hcol x hx)
  obtain ⟨m, hm, col, hcol⟩ := hsmall
  exact ⟨fun u => Fin.castLE hm (col u), fun x hx =>
    hcol x fun i j => Fin.castLE_injective hm (hx i j)⟩

end OMA.R_Green21_green_21_variants_fox_kleitman_modular_R3

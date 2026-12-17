import OMAStatements.S_mo_392341
import Mathlib

namespace MO392341P

theorem slack_pwo (m : ℕ) : (Set.univ : Set (Fin m → ℕ)).IsPWO := by
  have h := Set.IsPWO.pi (s := fun _ : Fin m => (Set.univ : Set ℕ))
    (fun _ => Set.isPWO_of_wellQuasiOrderedLE _)
  simpa using h

end MO392341P

open MO392341P in
theorem OMA.solution : type_of% @OMA.S_mo_392341.main := by
  refine ⟨?_, ?_⟩
  · intro m n A b ⟨x0, hx0⟩
    constructor
    · rintro ⟨B, hB⟩ ⟨d, hd0, hd⟩
      obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
        by_contra h
        push Not at h
        exact hd0 (funext h)
      have htpos : (0 : ℤ) < |B| + |x0 j| + 1 := by positivity
      set t : ℤ := |B| + |x0 j| + 1 with ht
      have hfeas : ∀ i, (∑ k, A i k * (x0 k + t * d k)) ≤ b i := by
        intro i
        have e : (∑ k, A i k * (x0 k + t * d k)) = (∑ k, A i k * x0 k) + t * ∑ k, A i k * d k := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
        rw [e]
        have h1 := hd i
        have h2 := hx0 i
        nlinarith
      have hb := hB _ hfeas j
      have h1 : 1 ≤ |d j| := Int.one_le_abs hj
      have h2 : t ≤ |t * d j| := by
        rw [abs_mul, abs_of_pos htpos]
        nlinarith
      have h3 : |t * d j| ≤ |x0 j + t * d j| + |x0 j| := by
        calc |t * d j| = |(x0 j + t * d j) - x0 j| := by ring_nf
          _ ≤ |x0 j + t * d j| + |x0 j| := abs_sub _ _
      linarith [le_abs_self B]
    · intro hno
      by_contra hunb
      apply hno
      set F : Set (Fin n → ℤ) := {x | ∀ i, (∑ j, A i j * x j) ≤ b i} with hF
      have hinf : F.Infinite := by
        intro hfin
        apply hunb
        refine ⟨∑ y ∈ hfin.toFinset, ∑ j, |y j|, fun x hx j => ?_⟩
        have hxF : x ∈ hfin.toFinset := by
          rw [Set.Finite.mem_toFinset]
          exact hx
        calc |x j| ≤ ∑ j, |x j| :=
              Finset.single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
          _ ≤ ∑ y ∈ hfin.toFinset, ∑ j, |y j| :=
              Finset.single_le_sum (f := fun y => ∑ j, |y j|)
                (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hxF
      let e := hinf.natEmbedding
      let x : ℕ → Fin n → ℤ := fun k => (e k : Fin n → ℤ)
      have hxF : ∀ k, x k ∈ F := fun k => (e k).2
      let s : ℕ → Fin m → ℕ := fun k i => (b i - ∑ j, A i j * x k j).toNat
      obtain ⟨g, hg⟩ := (slack_pwo m).exists_monotone_subseq (f := s) (fun _ => Set.mem_univ _)
      have hle : s (g 0) ≤ s (g 1) := hg (Nat.zero_le 1)
      have hlt : g 0 < g 1 := g.strictMono Nat.zero_lt_one
      refine ⟨x (g 1) - x (g 0), ?_, ?_⟩
      · intro h
        have : x (g 1) = x (g 0) := sub_eq_zero.mp h
        have : e (g 1) = e (g 0) := Subtype.ext this
        exact absurd (e.injective this) (ne_of_gt hlt)
      · intro i
        have hi := hle i
        have f0 := hxF (g 0) i
        have f1 := hxF (g 1) i
        simp only [s] at hi
        have hi' : b i - ∑ j, A i j * x (g 0) j ≤ b i - ∑ j, A i j * x (g 1) j := by
          have ha0 : 0 ≤ b i - ∑ j, A i j * x (g 0) j := by linarith
          have hb0 : 0 ≤ b i - ∑ j, A i j * x (g 1) j := by linarith
          have hc : (((b i - ∑ j, A i j * x (g 0) j).toNat : ℕ) : ℤ) ≤
              (((b i - ∑ j, A i j * x (g 1) j).toNat : ℕ) : ℤ) := by exact_mod_cast hi
          rwa [Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0] at hc
        have e2 : (∑ j, A i j * (x (g 1) - x (g 0)) j) =
            (∑ j, A i j * x (g 1) j) - ∑ j, A i j * x (g 0) j := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Pi.sub_apply]
          ring
        rw [e2]
        linarith
  · intro B
    refine ⟨!![1; -1], ![|B| + 1, -(|B| + 1)], fun _ => |B| + 1, ?_, ?_⟩
    · intro y
      constructor
      · intro h
        funext j
        fin_cases j
        have h0 := h 0
        have h1 := h 1
        simp at h0 h1
        simp
        linarith
      · rintro rfl i
        fin_cases i <;> simp
    · simp only
      rw [abs_of_pos (by positivity)]
      linarith [le_abs_self B]

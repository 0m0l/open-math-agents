import FormalConjectures.ErdosProblems.«138»
import Mathlib.NumberTheory.Bertrand

namespace OMA.R_Erdos138_erdos_138_variants_upper_R2

open Finset
open scoped Classical BigOperators

-- The interval conversion and the cases k <= 2 are adapted from the merged R1 by tkaiman.
private lemma hasKAP_to_monoAP {N k : ℕ} (coloring : Finset.Icc 1 N → Fin 2)
    (c : Fin 2) (A : Finset ℕ) (hA_sub : A ⊆ Finset.Icc 1 N)
    (hA_col : ∀ m : Finset.Icc 1 N, m.1 ∈ A → coloring m = c)
    (hAP : ∃ b r : ℕ, 0 < r ∧ ∀ j < k, b + j * r ∈ A) :
    ContainsMonoAPofLength coloring k := by
  obtain ⟨a, d, hd, hmem⟩ := hAP
  let ap : Set (Finset.Icc 1 N) := {m | ∃ j < k, m.1 = a + j * d}
  refine ⟨c, ap, ?_, ?_⟩
  · refine ⟨a, d, ?_, ?_⟩
    · have hinj : Function.Injective (fun j : Fin k => a + j.1 * d) := by
        intro j₁ j₂ h
        have hmul : j₁.1 * d = j₂.1 * d := Nat.add_left_cancel h
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd hmul)
      refine (congrArg (fun s : Set ℕ => ENat.card s)
          (a₂ := Set.range (fun j : Fin k => a + j.1 * d)) ?_).trans ?_
      · ext x
        constructor
        · rintro ⟨m, ⟨j, hjk, hmx⟩, rfl⟩
          exact ⟨⟨j, hjk⟩, hmx.symm⟩
        · rintro ⟨⟨j, hjk⟩, rfl⟩
          have hx : a + j * d ∈ Finset.Icc 1 N := hA_sub (hmem j hjk)
          exact ⟨⟨a + j * d, hx⟩, ⟨j, hjk, rfl⟩, rfl⟩
      · rw [ENat.card_congr (Equiv.ofInjective _ hinj).symm,
          ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    · ext x
      constructor
      · rintro ⟨m, ⟨j, hjk, hmx⟩, rfl⟩
        exact ⟨j, by exact_mod_cast hjk, by simpa [nsmul_eq_mul] using hmx.symm⟩
      · rintro ⟨j, hjk, rfl⟩
        have hjk' : j < k := by exact_mod_cast hjk
        have hx : a + j * d ∈ Finset.Icc 1 N := hA_sub (hmem j hjk')
        exact ⟨⟨a + j * d, hx⟩, ⟨j, hjk', rfl⟩, by simp⟩
  · intro m hm
    obtain ⟨j, hjk, hmx⟩ := hm
    exact hA_col m (hmx ▸ hmem j hjk)

private lemma fin_two_cases (c : Fin 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma monoAP_of_k_le_two {N k : ℕ} (hN : 3 ≤ N) (hk : k ≤ 2)
    (coloring : Finset.Icc 1 N → Fin 2) :
    ContainsMonoAPofLength coloring k := by
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨0, ∅, ⟨0, 0, Set.IsAPOfLengthWith.zero.mpr (by simp)⟩,
      fun _ h => absurd h (Set.notMem_empty _)⟩
  by_cases hk1 : k = 1
  · subst hk1
    let x1 : Finset.Icc 1 N := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    refine ⟨coloring x1, {x1}, ⟨1, 0, Set.IsAPOfLengthWith.one.mpr (by simp [x1])⟩, ?_⟩
    intro m hm; rw [Set.mem_singleton_iff.mp hm]
  have hk2 : k = 2 := by omega
  subst hk2
  let x1 : Finset.Icc 1 N := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  let x2 : Finset.Icc 1 N := ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let x3 : Finset.Icc 1 N := ⟨3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hpair : ∀ (u v : Finset.Icc 1 N), u.1 < v.1 → coloring u = coloring v →
      ContainsMonoAPofLength coloring 2 := by
    intro u v huv hcol
    refine ⟨coloring u, {u, v}, ?_, ?_⟩
    · rw [Set.image_pair]
      exact Nat.isAPOfLength_pair huv
    · rintro m (rfl | rfl)
      · rfl
      · exact hcol.symm
  rcases fin_two_cases (coloring x1) with h1c | h1c <;>
  rcases fin_two_cases (coloring x2) with h2c | h2c <;>
  rcases fin_two_cases (coloring x3) with h3c | h3c
  · exact hpair x1 x2 (by norm_num : (1 : ℕ) < 2) (h1c.trans h2c.symm)
  · exact hpair x1 x2 (by norm_num : (1 : ℕ) < 2) (h1c.trans h2c.symm)
  · exact hpair x1 x3 (by norm_num : (1 : ℕ) < 3) (h1c.trans h3c.symm)
  · exact hpair x2 x3 (by norm_num : (2 : ℕ) < 3) (h2c.trans h3c.symm)
  · exact hpair x2 x3 (by norm_num : (2 : ℕ) < 3) (h2c.trans h3c.symm)
  · exact hpair x1 x3 (by norm_num : (1 : ℕ) < 3) (h1c.trans h3c.symm)
  · exact hpair x1 x2 (by norm_num : (1 : ℕ) < 2) (h1c.trans h2c.symm)
  · exact hpair x1 x2 (by norm_num : (1 : ℕ) < 2) (h1c.trans h2c.symm)

/-- Local two-colour counting for a balanced indicator. For odd k the leading
signed term cancels. The order is always at least two to control characters. -/
def H1 : Prop :=
  ∀ k M P : ℕ, 3 ≤ k → (P + 1).Prime → 2 * M < P + 1 → P + 1 ≤ 4 * M →
  1024 * k * 2^k ≤ P + 1 →
  ∀ χ : ℕ → Fin 2, ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
  (let s := max 2 (if Odd k then k - 2 else k - 1);
    let F : Fin (P + 1) → ℝ := fun x =>
      if 1 ≤ x.val ∧ x.val ≤ M then (if χ x.val = 0 then 1 else 0) - δ else 0;
    let cube := ∑ x : Fin (P + 1), ∑ h : Fin s → Fin (P + 1),
      ∏ J : Finset (Fin s), F (x + ∑ j ∈ J, h j);
    let threshold := ((P + 1 : ℕ) : ℝ) ^ (s + 1) *
      (1 / (4096 * ((k + 1 : ℕ) : ℝ)^3 * (2 : ℝ)^k)) ^ (2^s);
    cube < threshold) →
  ∃ b r : ℕ, 0 < r ∧ ∀ j < k,
    (1 ≤ b + j * r ∧ b + j * r ≤ M) ∧ χ (b + j * r) = χ b

/-- Quantitative local uniformity on an affine copy of an interval. This asks
only about the balanced function and the interval, independently of an AP count. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ χ : ℕ → Fin 2,
  ∃ a d M P : ℕ, 0 < d ∧
    (∀ t : ℕ, 1 ≤ t → t ≤ M → 1 ≤ a + t * d ∧ a + t * d ≤ 2^(2^(2^2^2^(k+9)))) ∧
    (P + 1).Prime ∧ 2 * M < P + 1 ∧ P + 1 ≤ 4 * M ∧
    1024 * k * 2^k ≤ P + 1 ∧
    ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ 1 ∧
    let s := max 2 (if Odd k then k - 2 else k - 1);
    let F : Fin (P + 1) → ℝ := fun x =>
      if 1 ≤ x.val ∧ x.val ≤ M then (if χ (a + x.val * d) = 0 then 1 else 0) - δ else 0;
    let cube := ∑ x : Fin (P + 1), ∑ h : Fin s → Fin (P + 1),
      ∏ J : Finset (Fin s), F (x + ∑ j ∈ J, h j);
    let threshold := ((P + 1 : ℕ) : ℝ) ^ (s + 1) *
      (1 / (4096 * ((k + 1 : ℕ) : ℝ)^3 * (2 : ℝ)^k)) ^ (2^s);
    cube < threshold

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @Erdos138.erdos_138.variants.upper := by
  classical
  intro count regular k
  refine Nat.sInf_le ?_
  show 2 ^ (2 ^ (2 ^ 2 ^ 2 ^ (k + 9))) ∈ Erdos138.monoAP_guarantee_set 2 k
  intro coloring
  let N : ℕ := 2 ^ (2 ^ (2 ^ 2 ^ 2 ^ (k + 9)))
  have hN_ge3 : 3 ≤ N := by
    have hpow2 : ∀ m : ℕ, 1 ≤ m → 2 ≤ 2 ^ m := fun m hm => by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hm
    have h1' : 2 ≤ 2 ^ (k + 9) := hpow2 (k + 9) (by omega)
    have h2' : 2 ≤ 2 ^ 2 ^ (k + 9) := hpow2 _ (by omega)
    have h3' : 2 ≤ 2 ^ 2 ^ 2 ^ (k + 9) := hpow2 _ (by omega)
    have h4' : 2 ≤ 2 ^ (2 ^ 2 ^ 2 ^ (k + 9)) := hpow2 _ (by omega)
    have h5' : 4 ≤ N := by
      simpa [N] using Nat.pow_le_pow_right (by omega : 1 ≤ 2) h4'
    omega
  by_cases small : k ≤ 2
  · exact monoAP_of_k_le_two hN_ge3 small coloring
  have hk : 3 ≤ k := by omega
  let χ : ℕ → Fin 2 := fun x =>
    if hx : x ∈ Finset.Icc 1 N then coloring ⟨x, hx⟩ else 0
  have on_interval (x : Finset.Icc 1 N) : χ x.val = coloring x := by
    change (if hx : x.val ∈ Finset.Icc 1 N then coloring ⟨x.val, hx⟩ else 0) = coloring x
    rw [dif_pos x.property]
  obtain ⟨a,d,M,P,hd,fit,hp,lo,hi,big,δ,hδ,δ1,uniform⟩ := regular k hk χ
  let localColor : ℕ → Fin 2 := fun t => χ (a + t*d)
  obtain ⟨b,r,hr,hit⟩ := count k M P hk hp lo hi big localColor δ hδ δ1 uniform
  let A := (Finset.Icc 1 N).filter (fun x => χ x = localColor b)
  have mono : ∀ x : Finset.Icc 1 N, x.val ∈ A → coloring x = localColor b := by
    intro x hx
    have hsame : χ x.val = localColor b := (Finset.mem_filter.mp hx).2
    exact (on_interval x).symm.trans hsame
  apply hasKAP_to_monoAP coloring (localColor b) A (Finset.filter_subset _ _) mono
  refine ⟨a + b*d, r*d, Nat.mul_pos hr hd, ?_⟩
  intro j hj
  obtain ⟨⟨low,high⟩,color⟩ := hit j hj
  have loc : a + (b+j*r)*d ∈ Finset.Icc 1 N :=
    Finset.mem_Icc.mpr (fit (b+j*r) low high)
  have in_A : a + (b+j*r)*d ∈ A := Finset.mem_filter.mpr ⟨loc, color⟩
  have hindex : a+b*d+j*(r*d) = a+(b+j*r)*d := by ring
  rw [hindex]
  exact in_A

end OMA.R_Erdos138_erdos_138_variants_upper_R2

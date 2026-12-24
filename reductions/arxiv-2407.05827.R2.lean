import OMAStatements.S_arxiv_2407_05827
import Mathlib

/-!
Reduction of the directed Reed colouring conjecture (`arxiv-2407.05827`) by unconditionally
discharging all loopless digraphs of order `n ≤ 2` and proving `0 ≤ geometricDegree D` and
`1 ≤ bicliqueNumber D ≤ n` for all `n ≥ 1`, then splitting `n = 3` (`H1`) from `4 ≤ n` (`H2`).
-/

namespace OMA.R_arxiv_2407_05827_R2

open OMA.S_arxiv_2407_05827
open scoped Classical

private lemma geometricDegree_nonneg {n : ℕ} (D : Fin n → Fin n → Prop) :
    0 ≤ geometricDegree D := by
  unfold geometricDegree
  have hbdd : BddAbove (insert (0 : ℝ) {d : ℝ | ∃ v : Fin n, d = Real.sqrt
      (((Finset.univ.filter (fun w : Fin n => D v w)).card : ℝ) *
        ((Finset.univ.filter (fun w : Fin n => D w v)).card : ℝ))}) := by
    refine ⟨(n : ℝ), ?_⟩
    rintro x (rfl | ⟨v, rfl⟩)
    · positivity
    · have h1 : ((Finset.univ.filter (fun w : Fin n => D v w)).card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Finset.card_le_univ _).trans (by simp)
      have h2 : ((Finset.univ.filter (fun w : Fin n => D w v)).card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Finset.card_le_univ _).trans (by simp)
      calc
        Real.sqrt (((Finset.univ.filter (fun w : Fin n => D v w)).card : ℝ) *
            ((Finset.univ.filter (fun w : Fin n => D w v)).card : ℝ))
            ≤ Real.sqrt ((n : ℝ) * (n : ℝ)) := by
              apply Real.sqrt_le_sqrt
              exact mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (n : ℝ) := Real.sqrt_mul_self (by positivity)
  exact le_csSup hbdd (Set.mem_insert 0 _)

private lemma bicliqueNumber_le {n : ℕ} (D : Fin n → Fin n → Prop) :
    bicliqueNumber D ≤ n := by
  unfold bicliqueNumber
  refine csSup_le' ?_
  rintro k ⟨C, rfl, _⟩
  exact (Finset.card_le_univ C).trans (by simp)

private lemma one_le_bicliqueNumber {n : ℕ} (hn : 1 ≤ n) (D : Fin n → Fin n → Prop) :
    1 ≤ bicliqueNumber D := by
  unfold bicliqueNumber
  have hbdd : BddAbove {k : ℕ | ∃ C : Finset (Fin n), C.card = k ∧
      ∀ u ∈ C, ∀ v ∈ C, u ≠ v → D u v} := by
    refine ⟨n, ?_⟩
    rintro k ⟨C, rfl, _⟩
    exact (Finset.card_le_univ C).trans (by simp)
  have h1mem : 1 ∈ {k : ℕ | ∃ C : Finset (Fin n), C.card = k ∧
      ∀ u ∈ C, ∀ v ∈ C, u ≠ v → D u v} := by
    refine ⟨{⟨0, by omega⟩}, by simp, ?_⟩
    intro u hu v hv huv
    simp only [Finset.mem_singleton] at hu hv
    exact absurd (hu.trans hv.symm) huv
  exact le_csSup hbdd h1mem

private lemma one_le_bound {n : ℕ} (D : Fin n → Fin n → Prop) :
    (1 : ℤ) ≤ Int.ceil ((geometricDegree D + 1 + (bicliqueNumber D : ℝ)) / 2) := by
  have hg := geometricDegree_nonneg D
  have hb : (0 : ℝ) ≤ (bicliqueNumber D : ℝ) := Nat.cast_nonneg _
  have hpos : (0 : ℝ) < (geometricDegree D + 1 + (bicliqueNumber D : ℝ)) / 2 := by linarith
  have hlt : (0 : ℤ) < Int.ceil ((geometricDegree D + 1 + (bicliqueNumber D : ℝ)) / 2) :=
    Int.lt_ceil.mpr (by simpa using hpos)
  omega

private lemma discharge_le_two {n : ℕ} (hn : n ≤ 2) (D : Fin n → Fin n → Prop)
    (hloop : ∀ v, ¬ D v v) :
    ∃ k : ℕ, (k : ℤ) ≤ Int.ceil ((geometricDegree D + 1 + (bicliqueNumber D : ℝ)) / 2) ∧
      ∃ c : Fin n → Fin k, IsDicoloring D c := by
  interval_cases n
  · refine ⟨0, le_trans (by norm_num : (0 : ℤ) ≤ 1) (one_le_bound D), Fin.elim0, ?_⟩
    intro l hl cyc _
    exact Fin.elim0 (cyc ⟨0, hl⟩)
  · refine ⟨1, one_le_bound D, fun _ => 0, ?_⟩
    intro l hl cyc hcyc
    have hle : l ≤ 1 := by
      have := Fintype.card_le_of_injective cyc cyc.injective
      simpa using this
    have hl1 : l = 1 := by omega
    subst hl1
    have hself := hcyc ⟨0, by omega⟩
    have hEq : cyc ⟨(0 + 1) % 1, by omega⟩ = cyc ⟨0, by omega⟩ := rfl
    rw [hEq] at hself
    exact absurd hself (hloop _)
  · by_cases hboth : D 0 1 ∧ D 1 0
    · have hbic : 2 ≤ bicliqueNumber D := by
        unfold bicliqueNumber
        have hbdd : BddAbove {k : ℕ | ∃ C : Finset (Fin 2), C.card = k ∧
            ∀ u ∈ C, ∀ v ∈ C, u ≠ v → D u v} := by
          refine ⟨2, ?_⟩
          rintro k ⟨C, rfl, _⟩
          exact (Finset.card_le_univ C).trans (by simp)
        refine le_csSup hbdd ⟨Finset.univ, by simp, ?_⟩
        intro u _ v _ huv
        fin_cases u <;> fin_cases v
        · exact absurd rfl huv
        · exact hboth.1
        · exact hboth.2
        · exact absurd rfl huv
      have hgeo : 1 ≤ geometricDegree D := by
        unfold geometricDegree
        have hbdd : BddAbove (insert (0 : ℝ) {d : ℝ | ∃ v : Fin 2, d = Real.sqrt
            (((Finset.univ.filter (fun w : Fin 2 => D v w)).card : ℝ) *
              ((Finset.univ.filter (fun w : Fin 2 => D w v)).card : ℝ))}) := by
          refine ⟨2, ?_⟩
          rintro x (rfl | ⟨v, rfl⟩)
          · norm_num
          · have h1 : ((Finset.univ.filter (fun w : Fin 2 => D v w)).card : ℝ) ≤ 2 := by
              exact_mod_cast (Finset.card_le_univ _).trans (by simp)
            have h2 : ((Finset.univ.filter (fun w : Fin 2 => D w v)).card : ℝ) ≤ 2 := by
              exact_mod_cast (Finset.card_le_univ _).trans (by simp)
            calc
              Real.sqrt (((Finset.univ.filter (fun w : Fin 2 => D v w)).card : ℝ) *
                  ((Finset.univ.filter (fun w : Fin 2 => D w v)).card : ℝ))
                  ≤ Real.sqrt (2 * 2) := Real.sqrt_le_sqrt (mul_le_mul h1 h2 (by positivity) (by positivity))
              _ = 2 := by norm_num
        have hout : (Finset.univ.filter (fun w : Fin 2 => D 0 w)).card = 1 := by
          have hEq : Finset.univ.filter (fun w : Fin 2 => D 0 w) = {1} := by
            ext w; fin_cases w <;> simp [hloop 0, hboth.1]
          rw [hEq]; simp
        have hin : (Finset.univ.filter (fun w : Fin 2 => D w 0)).card = 1 := by
          have hEq : Finset.univ.filter (fun w : Fin 2 => D w 0) = {1} := by
            ext w; fin_cases w <;> simp [hloop 0, hboth.2]
          rw [hEq]; simp
        have h1mem : (1 : ℝ) ∈ insert (0 : ℝ) {d : ℝ | ∃ v : Fin 2, d = Real.sqrt
            (((Finset.univ.filter (fun w : Fin 2 => D v w)).card : ℝ) *
              ((Finset.univ.filter (fun w : Fin 2 => D w v)).card : ℝ))} := by
          right
          refine ⟨0, ?_⟩
          rw [hout, hin]
          norm_num
        exact le_csSup hbdd h1mem
      have h2le : (2 : ℤ) ≤ Int.ceil ((geometricDegree D + 1 + (bicliqueNumber D : ℝ)) / 2) := by
        have hreal : (2 : ℝ) ≤ (geometricDegree D + 1 + (bicliqueNumber D : ℝ)) / 2 := by
          have hbic' : (2 : ℝ) ≤ (bicliqueNumber D : ℝ) := by exact_mod_cast hbic
          linarith
        exact_mod_cast le_trans hreal (Int.le_ceil _)
      refine ⟨2, h2le, id, ?_⟩
      intro l hl cyc hcyc
      have hle : l ≤ 2 := by
        have := Fintype.card_le_of_injective cyc cyc.injective
        simpa using this
      have hlne1 : l ≠ 1 := by
        rintro rfl
        have hself := hcyc ⟨0, by omega⟩
        have hEq : cyc ⟨(0 + 1) % 1, by omega⟩ = cyc ⟨0, by omega⟩ := rfl
        rw [hEq] at hself
        exact absurd hself (hloop _)
      have hl2 : l = 2 := by omega
      subst hl2
      exact ⟨0, 1, fun hEq => absurd (cyc.injective hEq) (by decide)⟩
    · refine ⟨1, one_le_bound D, fun _ => 0, ?_⟩
      intro l hl cyc hcyc
      exfalso
      have hle : l ≤ 2 := by
        have := Fintype.card_le_of_injective cyc cyc.injective
        simpa using this
      have hlne1 : l ≠ 1 := by
        rintro rfl
        have hself := hcyc ⟨0, by omega⟩
        have hEq : cyc ⟨(0 + 1) % 1, by omega⟩ = cyc ⟨0, by omega⟩ := rfl
        rw [hEq] at hself
        exact absurd hself (hloop _)
      have hl2 : l = 2 := by omega
      subst hl2
      have h01 : D (cyc 0) (cyc 1) := hcyc 0
      have h10 : D (cyc 1) (cyc 0) := hcyc 1
      have hne : cyc 0 ≠ cyc 1 := cyc.injective.ne (by decide)
      generalize h0 : cyc 0 = x0 at h01 h10 hne
      generalize h1 : cyc 1 = x1 at h01 h10 hne
      fin_cases x0 <;> fin_cases x1
      · exact hne rfl
      · exact hboth ⟨h01, h10⟩
      · exact hboth ⟨h10, h01⟩
      · exact hne rfl

/-- Smallest remaining order `n = 3` for the directed Reed colouring conjecture. -/
def H1 : Prop :=
  ∀ (D : Fin 3 → Fin 3 → Prop), (∀ v, ¬ D v v) →
    0 ≤ geometricDegree D → 1 ≤ bicliqueNumber D → bicliqueNumber D ≤ 3 →
    ∃ k : ℕ, (k : ℤ) ≤ Int.ceil ((geometricDegree D + 1 + (bicliqueNumber D : ℝ)) / 2) ∧
      ∃ c : Fin 3 → Fin k, IsDicoloring D c

/-- Orders `n ≥ 4` for the directed Reed colouring conjecture, equipped with `0 ≤ geometricDegree D`
and `1 ≤ bicliqueNumber D ≤ n`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (D : Fin n → Fin n → Prop), (∀ v, ¬ D v v) →
    0 ≤ geometricDegree D → 1 ≤ bicliqueNumber D → bicliqueNumber D ≤ n →
    ∃ k : ℕ, (k : ℤ) ≤ Int.ceil ((geometricDegree D + 1 + (bicliqueNumber D : ℝ)) / 2) ∧
      ∃ c : Fin n → Fin k, IsDicoloring D c

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2407_05827.main := by
  intro h1 h2 n D hloop
  by_cases hn2 : n ≤ 2
  · exact discharge_le_two hn2 D hloop
  · have hg := geometricDegree_nonneg D
    have hb1 := one_le_bicliqueNumber (by omega) D
    have hbn := bicliqueNumber_le D
    by_cases hn3 : n = 3
    · subst hn3
      exact h1 D hloop hg hb1 hbn
    · exact h2 n (by omega) D hloop hg hb1 hbn

end OMA.R_arxiv_2407_05827_R2

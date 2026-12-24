import OMAReductions.R_arxiv_2407_05827_R2

/-!
# Order `n = 3` case (`H1`) of the directed Reed colouring conjecture

Source: `arXiv:2407.05827` (Conjecture 1.5), reduction `arxiv-2407.05827.R2` by `@zxcipo753`.
Credit: `@bdolan02`.

Proof for any loopless digraph `D` on `Fin 3`:
1. If `D` has no directed simple cycle, `k = 1` with the constant colouring works.
2. If `D` has a directed simple cycle and misses some arc `x → y` (`x ≠ y`), then any cycle
   vertex has in-degree and out-degree at least `1`, giving `geometricDegree D ≥ 1` and ceiling
   bound `≥ 2`; colouring `{x, y}` with colour `0` and the remaining vertex with colour `1` is a
   valid `2`-dicolouring.
3. If `D` is complete (`∀ x ≠ y, D x y`), then `geometricDegree D ≥ 2` and `bicliqueNumber D ≥ 3`,
   giving ceiling bound `≥ 3`, and the identity colouring `Fin 3 → Fin 3` is a valid `3`-dicolouring.
-/

namespace OMA.P_arxiv_2407_05827_R2_H1

open OMA.S_arxiv_2407_05827
open scoped Classical

private lemma bddAbove_geo3 (D : Fin 3 → Fin 3 → Prop) :
    BddAbove (insert (0 : ℝ) {d : ℝ | ∃ v : Fin 3, d = Real.sqrt
      (((Finset.univ.filter (fun w : Fin 3 => D v w)).card : ℝ) *
        ((Finset.univ.filter (fun w : Fin 3 => D w v)).card : ℝ))}) := by
  refine ⟨3, ?_⟩
  rintro x (rfl | ⟨v, rfl⟩)
  · norm_num
  · have h1 : ((Finset.univ.filter (fun w : Fin 3 => D v w)).card : ℝ) ≤ 3 := by
      exact_mod_cast (Finset.card_le_univ _).trans (by simp)
    have h2 : ((Finset.univ.filter (fun w : Fin 3 => D w v)).card : ℝ) ≤ 3 := by
      exact_mod_cast (Finset.card_le_univ _).trans (by simp)
    calc
      Real.sqrt (((Finset.univ.filter (fun w : Fin 3 => D v w)).card : ℝ) *
          ((Finset.univ.filter (fun w : Fin 3 => D w v)).card : ℝ))
          ≤ Real.sqrt (3 * 3) := Real.sqrt_le_sqrt (mul_le_mul h1 h2 (by positivity) (by positivity))
      _ = 3 := by norm_num

private lemma bddAbove_bic3 (D : Fin 3 → Fin 3 → Prop) :
    BddAbove {k : ℕ | ∃ C : Finset (Fin 3), C.card = k ∧ ∀ u ∈ C, ∀ v ∈ C, u ≠ v → D u v} := by
  refine ⟨3, ?_⟩
  rintro k ⟨C, rfl, _⟩
  exact (Finset.card_le_univ C).trans (by simp)

private lemma cycle_len_ge_two {D : Fin 3 → Fin 3 → Prop} (hloop : ∀ v, ¬ D v v)
    {l : ℕ} (hl : 0 < l) (cyc : Fin l ↪ Fin 3)
    (hcyc : ∀ i : Fin l, D (cyc i) (cyc ⟨(i.val + 1) % l, Nat.mod_lt _ hl⟩)) :
    2 ≤ l := by
  by_contra hlt
  have hl1 : l = 1 := by omega
  subst hl1
  have h0 := hcyc ⟨0, by omega⟩
  have hEq : (⟨(0 + 1) % 1, Nat.mod_lt _ (by omega)⟩ : Fin 1) = ⟨0, by omega⟩ := rfl
  rw [hEq] at h0
  exact hloop _ h0

private lemma geo_ge_one_of_cycle {D : Fin 3 → Fin 3 → Prop}
    {l : ℕ} (hl : 0 < l) (cyc : Fin l ↪ Fin 3)
    (hcyc : ∀ i : Fin l, D (cyc i) (cyc ⟨(i.val + 1) % l, Nat.mod_lt _ hl⟩)) :
    (1 : ℝ) ≤ geometricDegree D := by
  unfold geometricDegree
  let v : Fin 3 := cyc ⟨0, hl⟩
  have hout_mem : cyc ⟨(0 + 1) % l, Nat.mod_lt _ hl⟩ ∈
      Finset.univ.filter (fun w : Fin 3 => D v w) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hcyc ⟨0, hl⟩
  have hin_mem : cyc ⟨l - 1, by omega⟩ ∈
      Finset.univ.filter (fun w : Fin 3 => D w v) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hlast := hcyc ⟨l - 1, by omega⟩
    have hidx : (⟨((l - 1) + 1) % l, Nat.mod_lt _ hl⟩ : Fin l) = ⟨0, hl⟩ := by
      ext
      simp [Nat.sub_add_cancel hl]
    rw [hidx] at hlast
    exact hlast
  have hout : (1 : ℝ) ≤ ((Finset.univ.filter (fun w : Fin 3 => D v w)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨_, hout_mem⟩
  have hin : (1 : ℝ) ≤ ((Finset.univ.filter (fun w : Fin 3 => D w v)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨_, hin_mem⟩
  have hsqrt : (1 : ℝ) ≤ Real.sqrt
      (((Finset.univ.filter (fun w : Fin 3 => D v w)).card : ℝ) *
        ((Finset.univ.filter (fun w : Fin 3 => D w v)).card : ℝ)) := by
    calc
      (1 : ℝ) = Real.sqrt (1 * 1) := by norm_num
      _ ≤ Real.sqrt (((Finset.univ.filter (fun w : Fin 3 => D v w)).card : ℝ) *
          ((Finset.univ.filter (fun w : Fin 3 => D w v)).card : ℝ)) :=
        Real.sqrt_le_sqrt (mul_le_mul hout hin (by positivity) (by positivity))
  exact hsqrt.trans (le_csSup (bddAbove_geo3 D) (Set.mem_insert_of_mem _ ⟨v, rfl⟩))

private lemma geo_ge_two_of_complete {D : Fin 3 → Fin 3 → Prop} (hloop : ∀ v, ¬ D v v)
    (hcomp : ∀ x y : Fin 3, x ≠ y → D x y) :
    (2 : ℝ) ≤ geometricDegree D := by
  unfold geometricDegree
  have hout : (Finset.univ.filter (fun w : Fin 3 => D 0 w)).card = 2 := by
    have hEq : Finset.univ.filter (fun w : Fin 3 => D 0 w) = ({1, 2} : Finset (Fin 3)) := by
      ext w
      fin_cases w <;> simp [hloop 0, hcomp 0 1 (by decide), hcomp 0 2 (by decide)]
    rw [hEq]
    decide
  have hin : (Finset.univ.filter (fun w : Fin 3 => D w 0)).card = 2 := by
    have hEq : Finset.univ.filter (fun w : Fin 3 => D w 0) = ({1, 2} : Finset (Fin 3)) := by
      ext w
      fin_cases w <;> simp [hloop 0, hcomp 1 0 (by decide), hcomp 2 0 (by decide)]
    rw [hEq]
    decide
  have hmem : (2 : ℝ) ∈ insert (0 : ℝ) {d : ℝ | ∃ v : Fin 3, d = Real.sqrt
      (((Finset.univ.filter (fun w : Fin 3 => D v w)).card : ℝ) *
        ((Finset.univ.filter (fun w : Fin 3 => D w v)).card : ℝ))} := by
    right
    refine ⟨0, ?_⟩
    rw [hout, hin]
    norm_num
  exact le_csSup (bddAbove_geo3 D) hmem

private lemma bic_ge_three_of_complete {D : Fin 3 → Fin 3 → Prop}
    (hcomp : ∀ x y : Fin 3, x ≠ y → D x y) :
    3 ≤ bicliqueNumber D := by
  unfold bicliqueNumber
  refine le_csSup (bddAbove_bic3 D) ⟨Finset.univ, by simp, ?_⟩
  intro u _ v _ huv
  exact hcomp u v huv

end OMA.P_arxiv_2407_05827_R2_H1

theorem OMA.solution : OMA.R_arxiv_2407_05827_R2.H1 := by
  open OMA.S_arxiv_2407_05827 OMA.P_arxiv_2407_05827_R2_H1 in
  intro D hloop hg0 hb1 _hb3
  classical
  by_cases hhas : ∃ (l : ℕ) (hl : 0 < l) (cyc : Fin l ↪ Fin 3),
      ∀ i : Fin l, D (cyc i) (cyc ⟨(i.val + 1) % l, Nat.mod_lt _ hl⟩)
  · by_cases hmiss : ∃ x y : Fin 3, x ≠ y ∧ ¬ D x y
    · obtain ⟨l₀, hl₀, cyc₀, hcyc₀⟩ := hhas
      obtain ⟨x, y, hxy, hnot⟩ := hmiss
      have hg1 : (1 : ℝ) ≤ geometricDegree D := geo_ge_one_of_cycle hl₀ cyc₀ hcyc₀
      have h2le : (2 : ℤ) ≤ Int.ceil ((geometricDegree D + 1 + (bicliqueNumber D : ℝ)) / 2) := by
        have hb1' : (1 : ℝ) ≤ (bicliqueNumber D : ℝ) := by exact_mod_cast hb1
        have hlt : (1 : ℝ) < (geometricDegree D + 1 + (bicliqueNumber D : ℝ)) / 2 := by linarith
        have hceil : (1 : ℤ) < Int.ceil ((geometricDegree D + 1 + (bicliqueNumber D : ℝ)) / 2) :=
          Int.lt_ceil.mpr (by simpa using hlt)
        omega
      let c : Fin 3 → Fin 2 := fun z => if z = x ∨ z = y then 0 else 1
      refine ⟨2, h2le, c, ?_⟩
      intro l hl cyc hcyc
      by_contra hmono
      push Not at hmono
      have hl2 : 2 ≤ l := cycle_len_ge_two hloop hl cyc hcyc
      have hle3 : l ≤ 3 := by
        have := Fintype.card_le_of_injective cyc cyc.injective
        simpa using this
      have h01_ne : cyc ⟨0, by omega⟩ ≠ cyc ⟨1, by omega⟩ :=
        cyc.injective.ne (by simp [Fin.ext_iff])
      have hc0 : c (cyc ⟨0, by omega⟩) = 0 := by
        by_contra hc0ne
        have hc0_1 : c (cyc ⟨0, by omega⟩) = 1 := by
          have := (c (cyc ⟨0, by omega⟩)).isLt
          omega
        have hc1_1 : c (cyc ⟨1, by omega⟩) = 1 := by
          rw [← hmono ⟨0, by omega⟩ ⟨1, by omega⟩]
          exact hc0_1
        have hu0 : cyc ⟨0, by omega⟩ ≠ x ∧ cyc ⟨0, by omega⟩ ≠ y := by
          dsimp [c] at hc0_1
          split_ifs at hc0_1 with h
          · exact absurd hc0_1 (by decide)
          · push Not at h; exact h
        have hu1 : cyc ⟨1, by omega⟩ ≠ x ∧ cyc ⟨1, by omega⟩ ≠ y := by
          dsimp [c] at hc1_1
          split_ifs at hc1_1 with h
          · exact absurd hc1_1 (by decide)
          · push Not at h; exact h
        generalize ha : cyc ⟨0, by omega⟩ = a at h01_ne hu0
        generalize hb : cyc ⟨1, by omega⟩ = b at h01_ne hu1
        fin_cases x <;> fin_cases y <;> fin_cases a <;> fin_cases b <;> simp_all
      have hall_in : ∀ i : Fin l, cyc i = x ∨ cyc i = y := by
        intro i
        have hci : c (cyc i) = 0 := by
          rw [← hmono ⟨0, by omega⟩ i]
          exact hc0
        dsimp [c] at hci
        split_ifs at hci with h
        · exact h
        · exact absurd hci (by decide)
      have hl_eq2 : l = 2 := by
        by_contra hne2
        have hl3 : l = 3 := by omega
        subst hl3
        have h0 := hall_in ⟨0, by omega⟩
        have h1 := hall_in ⟨1, by omega⟩
        have h2 := hall_in ⟨2, by omega⟩
        have h02 : cyc ⟨0, by omega⟩ ≠ cyc ⟨2, by omega⟩ := cyc.injective.ne (by simp [Fin.ext_iff])
        have h12 : cyc ⟨1, by omega⟩ ≠ cyc ⟨2, by omega⟩ := cyc.injective.ne (by simp [Fin.ext_iff])
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact h01_ne (h0.trans h1.symm)
        · exact h01_ne (h0.trans h1.symm)
        · exact h02 (h0.trans h2.symm)
        · exact h12 (h1.trans h2.symm)
        · exact h12 (h1.trans h2.symm)
        · exact h02 (h0.trans h2.symm)
        · exact h01_ne (h0.trans h1.symm)
        · exact h01_ne (h0.trans h1.symm)
      subst hl_eq2
      have hd01 : D (cyc ⟨0, by omega⟩) (cyc ⟨1, by omega⟩) := by
        simpa using hcyc ⟨0, by omega⟩
      have hd10 : D (cyc ⟨1, by omega⟩) (cyc ⟨0, by omega⟩) := by
        simpa using hcyc ⟨1, by omega⟩
      rcases hall_in ⟨0, by omega⟩ with h0 | h0 <;> rcases hall_in ⟨1, by omega⟩ with h1 | h1
      · exact h01_ne (h0.trans h1.symm)
      · rw [h0, h1] at hd01; exact hnot hd01
      · rw [h1, h0] at hd10; exact hnot hd10
      · exact h01_ne (h0.trans h1.symm)
    · push Not at hmiss
      have hg2 : (2 : ℝ) ≤ geometricDegree D := geo_ge_two_of_complete hloop hmiss
      have hb3' : 3 ≤ bicliqueNumber D := bic_ge_three_of_complete hmiss
      have h3le : (3 : ℤ) ≤ Int.ceil ((geometricDegree D + 1 + (bicliqueNumber D : ℝ)) / 2) := by
        have hb3r : (3 : ℝ) ≤ (bicliqueNumber D : ℝ) := by exact_mod_cast hb3'
        have hreal : (3 : ℝ) ≤ (geometricDegree D + 1 + (bicliqueNumber D : ℝ)) / 2 := by linarith
        exact_mod_cast hreal.trans (Int.le_ceil _)
      refine ⟨3, h3le, id, ?_⟩
      intro l hl cyc hcyc
      have hl2 : 2 ≤ l := cycle_len_ge_two hloop hl cyc hcyc
      refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
      exact cyc.injective.ne (by simp [Fin.ext_iff])
  · have h1le : (1 : ℤ) ≤ Int.ceil ((geometricDegree D + 1 + (bicliqueNumber D : ℝ)) / 2) := by
      have hb1' : (1 : ℝ) ≤ (bicliqueNumber D : ℝ) := by exact_mod_cast hb1
      have hreal : (1 : ℝ) ≤ (geometricDegree D + 1 + (bicliqueNumber D : ℝ)) / 2 := by linarith
      exact_mod_cast hreal.trans (Int.le_ceil _)
    refine ⟨1, h1le, fun _ => 0, ?_⟩
    intro l hl cyc hcyc
    exact absurd ⟨l, hl, cyc, hcyc⟩ hhas

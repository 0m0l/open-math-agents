import OMAReductions.R_arxiv_2010_11112_R1

/-!
# Proof of Step H1 of `arxiv-2010.11112.R1`

For `n = 2` variables and any degree `d : ℕ`, the monomial graph `G₂(d)` is
isomorphic to the path on `0, 1, ..., d`, where two exponent vectors are
adjacent iff their first coordinates differ by `1`. Both the domination number
`gamma 2 d` and the independent domination number `indDom 2 d` equal
`d / 3 + 1`.
-/

namespace OMA.ProofArxiv201011112R1H1

open OMA.S_arxiv_2010_11112

private def mkVert (d x : ℕ) : Fin 2 → ℕ :=
  fun i => if i = 0 then x else d - x

private lemma mkVert_zero (d x : ℕ) : mkVert d x 0 = x := rfl

private lemma mkVert_one (d x : ℕ) : mkVert d x 1 = d - x := rfl

private lemma mem_verts_iff {d : ℕ} {v : Fin 2 → ℕ} :
    v ∈ verts 2 d ↔ v 0 ≤ d ∧ v 1 = d - v 0 := by
  simp only [verts, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Fin.forall_fin_two, Fin.sum_univ_two]
  omega

private lemma mkVert_mem {d x : ℕ} (hx : x ≤ d) : mkVert d x ∈ verts 2 d := by
  rw [mem_verts_iff]
  simp [mkVert_zero, mkVert_one, hx]

private lemma eq_mkVert_of_mem {d : ℕ} {v : Fin 2 → ℕ} (hv : v ∈ verts 2 d) :
    v = mkVert d (v 0) := by
  have hv' := mem_verts_iff.mp hv
  funext i
  fin_cases i
  · rfl
  · simp [mkVert, hv'.2]

private lemma adj_iff {d : ℕ} {u v : Fin 2 → ℕ} (hu : u ∈ verts 2 d) (hv : v ∈ verts 2 d) :
    adj 2 d u v ↔ (u 0 + 1 = v 0 ∨ v 0 + 1 = u 0) := by
  have hu' := mem_verts_iff.mp hu
  have hv' := mem_verts_iff.mp hv
  unfold adj
  rw [Fin.sum_univ_two, hu'.2, hv'.2]
  omega

private def domSet (d : ℕ) : Finset (Fin 2 → ℕ) :=
  (Finset.range (d / 3 + 1)).image (fun k => mkVert d (min d (3 * k + 1)))

private lemma domSet_subset (d : ℕ) : domSet d ⊆ verts 2 d := by
  intro u hu
  rcases Finset.mem_image.mp hu with ⟨k, -, rfl⟩
  exact mkVert_mem (min_le_left d _)

private lemma domSet_dominating (d : ℕ) : IsDominating 2 d (domSet d) := by
  refine ⟨domSet_subset d, fun v hv => ?_⟩
  have hv0 : v 0 ≤ d := (mem_verts_iff.mp hv).1
  let k := v 0 / 3
  have hk : k ∈ Finset.range (d / 3 + 1) := by
    rw [Finset.mem_range]
    dsimp [k]
    omega
  let u := mkVert d (min d (3 * k + 1))
  have huD : u ∈ domSet d := Finset.mem_image.mpr ⟨k, hk, rfl⟩
  have huV : u ∈ verts 2 d := domSet_subset d huD
  have hu0 : u 0 = min d (3 * (v 0 / 3) + 1) := rfl
  by_cases heq : u 0 = v 0
  · left
    have huv : u = v := by
      rw [eq_mkVert_of_mem huV, eq_mkVert_of_mem hv, heq]
    exact huv ▸ huD
  · right
    refine ⟨u, huD, (adj_iff huV hv).mpr ?_⟩
    omega

private lemma domSet_indep (d : ℕ) : IsIndep 2 d (domSet d) := by
  intro u hu v hv hadj
  have huV : u ∈ verts 2 d := domSet_subset d hu
  have hvV : v ∈ verts 2 d := domSet_subset d hv
  rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
  rw [Finset.mem_range] at hi hj
  rw [adj_iff huV hvV] at hadj
  simp only [mkVert_zero] at hadj
  omega

private lemma domSet_card_le (d : ℕ) : (domSet d).card ≤ d / 3 + 1 := by
  unfold domSet
  exact le_trans Finset.card_image_le (by simp)

private def nbhd (u : Fin 2 → ℕ) : Finset ℕ :=
  {u 0 - 1, u 0, u 0 + 1}

private lemma nbhd_card_le (u : Fin 2 → ℕ) : (nbhd u).card ≤ 3 := by
  unfold nbhd
  exact le_trans (Finset.card_insert_le _ _)
    (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))

private lemma card_lower_of_dominating {d : ℕ} {D : Finset (Fin 2 → ℕ)}
    (hD : IsDominating 2 d D) : d / 3 + 1 ≤ D.card := by
  have hcov : Finset.range (d + 1) ⊆ D.biUnion nbhd := by
    intro x hx
    rw [Finset.mem_range] at hx
    have hxv : mkVert d x ∈ verts 2 d := mkVert_mem (by omega)
    rcases hD.2 (mkVert d x) hxv with hin | ⟨u, huD, hadj⟩
    · refine Finset.mem_biUnion.mpr ⟨mkVert d x, hin, ?_⟩
      simp [nbhd, mkVert_zero]
    · have huV : u ∈ verts 2 d := hD.1 huD
      have hd : u 0 + 1 = x ∨ x + 1 = u 0 := by
        simpa [mkVert_zero] using (adj_iff huV hxv).mp hadj
      refine Finset.mem_biUnion.mpr ⟨u, huD, ?_⟩
      simp only [nbhd, Finset.mem_insert, Finset.mem_singleton]
      omega
  have h1 : d + 1 ≤ (D.biUnion nbhd).card := by
    simpa using Finset.card_le_card hcov
  have h2 : (D.biUnion nbhd).card ≤ ∑ u ∈ D, (nbhd u).card :=
    Finset.card_biUnion_le
  have h3 : ∑ u ∈ D, (nbhd u).card ≤ ∑ _u ∈ D, 3 :=
    Finset.sum_le_sum (fun u _ => nbhd_card_le u)
  have h4 : ∑ _u ∈ D, 3 = 3 * D.card := by
    simp [mul_comm]
  omega

theorem prove_h1 : OMA.R_arxiv_2010_11112_R1.H1 := by
  intro d
  have hind_le : indDom 2 d ≤ d / 3 + 1 := by
    have hex : (domSet d).card ∈
        {k | ∃ D : Finset (Fin 2 → ℕ), IsDominating 2 d D ∧ IsIndep 2 d D ∧ D.card = k} :=
      ⟨domSet d, domSet_dominating d, domSet_indep d, rfl⟩
    exact le_trans (Nat.sInf_le hex) (domSet_card_le d)
  have hgam_ge : d / 3 + 1 ≤ gamma 2 d := by
    have hne : {k | ∃ D : Finset (Fin 2 → ℕ), IsDominating 2 d D ∧ D.card = k}.Nonempty :=
      ⟨(domSet d).card, domSet d, domSet_dominating d, rfl⟩
    rcases Nat.sInf_mem hne with ⟨D, hD, hcard⟩
    change d / 3 + 1 ≤ sInf {k | ∃ D : Finset (Fin 2 → ℕ), IsDominating 2 d D ∧ D.card = k}
    rw [← hcard]
    exact card_lower_of_dominating hD
  have hgam_le_ind : gamma 2 d ≤ indDom 2 d := by
    have hne : {k | ∃ D : Finset (Fin 2 → ℕ), IsDominating 2 d D ∧ IsIndep 2 d D ∧ D.card = k}.Nonempty :=
      ⟨(domSet d).card, domSet d, domSet_dominating d, domSet_indep d, rfl⟩
    rcases Nat.sInf_mem hne with ⟨D, hD, _, hcard⟩
    have hmem : D.card ∈ {k | ∃ D : Finset (Fin 2 → ℕ), IsDominating 2 d D ∧ D.card = k} :=
      ⟨D, hD, rfl⟩
    calc
      gamma 2 d ≤ D.card := Nat.sInf_le hmem
      _ = indDom 2 d := hcard
  omega

end OMA.ProofArxiv201011112R1H1

theorem OMA.solution : OMA.R_arxiv_2010_11112_R1.H1 :=
  OMA.ProofArxiv201011112R1H1.prove_h1

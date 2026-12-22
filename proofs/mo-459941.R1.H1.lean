import OMAReductions.R_mo_459941_R1

/-!
# Characteristic-free hook-content rank formula for the Schur map (`mo-459941.R1.H1`)

For any field `K`, `0 < r`, and partition `lam : Fin s → ℕ` with `Antitone lam` and
`∀ i, r ≤ i.val → lam i = 0`, we prove
`((schurMap K lam r).rank : ℤ) * (∏ b : Box lam, (hook lam b : ℤ)) = ∏ b : Box lam, (r + b.2.val - b.1.val)`.

The proof is completely self-contained and splits into two independent halves:
1. **Characteristic-free SSYT basis (`(schurMap K lam r).rank = Fintype.card (SSYT lam r)`)**:
   - *Linear independence*: For any semistandard Young tableau `T` and any non-identity column
     permutation `p`, the row-sum sequence strictly increases in lexicographic order
     (`rowSumSeq T <_lex rowSumSeq (T ∘ p)`), while `rowCount T` uniquely determines `T` among
     SSYTs. Hence the SSYT columns of `schurMap K lam r` are linearly independent over any field `K`.
   - *Garnir straightening over `ℤ`*: Any column of `schurMap ℤ lam r` with a column repeat vanishes;
     any column inversion strictly increases `colWeight w = ∑ b, b.1.val * (w b).val` while fixing
     `colSum w`. At any adjacent row violation `w(i, c₀) > w(i, c₀ + 1)` of a column-strict word,
     the Garnir sum over `S_{A ∪ B}` vanishes identically by pigeonhole on the `m + 1` boxes in `m`
     rows. Factoring out the column-preserving subgroup `S_A × S_B` (nonzero order in `ℤ`) expresses
     `col_ℤ(w)` as a `ℤ`-linear combination of words with strictly smaller `colSum` in lexicographic
     order. Well-founded induction shows SSYT columns span `range (schurMap K lam r).mulVecLin` over
     every field `K`.
2. **Hook-content formula for `Fintype.card (SSYT lam r)`**:
   - Truncating `lam` to `Fin r → ℕ`, let `μ i = lam i + r - 1 - i`.
   - *Gelfand–Tsetlin branching + hockey-stick determinant*: By induction on `r`, deleting entries
     equal to `r - 1` yields a bijection with interlacing `η_a ∈ [μ_{a+1}, μ_a)`. Row-multilinearity
     of `det`, the hockey-stick identity, and an upper-bidiagonal row reduction prove
     `(Fintype.card (SSYT lam r) : ℤ) = (-1)^(r*(r-1)/2) * det [Nat.choose (μ a) b]`.
   - *Vandermonde & hook bijection*: Upper-triangular reduction of falling factorials to powers and
     `Matrix.det_vandermonde` evaluate `(∏ b!, signedBinomDet r μ) = ∏_{i < j} (μ i - μ j)`.
     Row by row, the hook lengths and the differences `μ i - μ k` (`k > i`) partition `{1, ..., μ i}`,
     yielding `∏ hook * ∏_{i < j} (μ i - μ j) = ∏ μ_i! = ∏ (r + j - i) * ∏ b!`.
-/

namespace OMA_mo_459941_R1_H1

open OMA.S_mo_459941
open scoped Classical

noncomputable section

private def finLex {k : ℕ} (f g : Fin k → ℕ) : Prop :=
  ∃ i : Fin k, (∀ j : Fin k, j < i → f j = g j) ∧ f i < g i

private lemma finLex_irrefl {k : ℕ} (f : Fin k → ℕ) : ¬ finLex f f := by
  rintro ⟨i, _, hlt⟩
  exact lt_irrefl _ hlt

private lemma finLex_wf : ∀ k : ℕ, WellFounded (finLex (k := k))
  | 0 => ⟨fun f => Acc.intro f fun _ ⟨i, _, _⟩ => Fin.elim0 i⟩
  | k + 1 => by
    let split : (Fin (k + 1) → ℕ) → ℕ × (Fin k → ℕ) := fun f => (f 0, fun i => f i.succ)
    have hwf_prod : WellFounded (Prod.Lex (· < ·) (finLex (k := k))) :=
      WellFounded.prod_lex Nat.lt_wfRel.wf (finLex_wf k)
    refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (finLex (k := k))) split) ?_
      (InvImage.wf split hwf_prod)
    intro f g ⟨i, heq, hlt⟩
    revert heq hlt
    refine Fin.cases ?_ ?_ i
    · intro _ hlt
      exact Prod.Lex.left _ _ hlt
    · intro j heq hlt
      have h0 : f 0 = g 0 := heq 0 (Fin.succ_pos j)
      have htail : finLex (fun m => f m.succ) (fun m => g m.succ) :=
        ⟨j, fun m hm => heq m.succ (Fin.succ_lt_succ_iff.mpr hm), hlt⟩
      change Prod.Lex (· < ·) (finLex (k := k)) (f 0, fun m => f m.succ) (g 0, fun m => g m.succ)
      rw [h0]
      exact Prod.Lex.right _ htail

/-! ### Part 1: Semistandard Young tableaux and characteristic-free rank of `schurMap` -/

private def IsSSYT {s r : ℕ} {lam : Fin s → ℕ} (w : Word lam r) : Prop :=
  (∀ (i : Fin s) (j₁ j₂ : Fin (lam i)), j₁ ≤ j₂ → w ⟨i, j₁⟩ ≤ w ⟨i, j₂⟩) ∧
  (∀ (i₁ i₂ : Fin s) (j₁ : Fin (lam i₁)) (j₂ : Fin (lam i₂)),
    i₁ < i₂ → j₁.val = j₂.val → w ⟨i₁, j₁⟩ < w ⟨i₂, j₂⟩)

private abbrev SSYT {s : ℕ} (lam : Fin s → ℕ) (r : ℕ) := {w : Word lam r // IsSSYT w}

private lemma map_schur {B C : Type*} [CommRing B] [CommRing C] (f : B →+* C)
    {s : ℕ} (lam : Fin s → ℕ) (r : ℕ) :
    (schurMap B lam r).map f = schurMap C lam r := by
  classical
  ext i j
  simp only [Matrix.map_apply, schurMap, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split <;> simp

private lemma sigma_eq_of_fst_eq {s : ℕ} {lam : Fin s → ℕ} (x : Box lam) (i : Fin s) (h : x.1 = i) :
    x = ⟨i, h ▸ x.2⟩ := by
  rcases x with ⟨i', j'⟩
  dsimp only at h ⊢
  subst h
  rfl

private lemma rowCount_comp_row_perm {s r : ℕ} {lam : Fin s → ℕ}
    (v : Word lam r) (σ : Equiv.Perm (Box lam)) (hσ : ∀ b : Box lam, (σ b).1 = b.1) :
    rowCount (v ∘ σ) = rowCount v := by
  classical
  funext i a
  apply Fin.ext
  change (Finset.univ.filter (fun j : Fin (lam i) => v (σ ⟨i, j⟩) = a)).card =
    (Finset.univ.filter (fun j : Fin (lam i) => v ⟨i, j⟩ = a)).card
  have hcast : ∀ j : Fin (lam i), ∃ j' : Fin (lam i), σ ⟨i, j⟩ = ⟨i, j'⟩ := fun j => by
    have h1 : (σ ⟨i, j⟩).1 = i := hσ ⟨i, j⟩
    exact ⟨h1 ▸ (σ ⟨i, j⟩).2, sigma_eq_of_fst_eq (σ ⟨i, j⟩) i h1⟩
  choose g hg using hcast
  refine Finset.card_bij (fun j _ => g j) ?_ ?_ ?_
  · intro j hj
    have hv := (Finset.mem_filter.mp hj).2
    rw [hg j] at hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
  · intro j₁ _ j₂ _ hge
    have hσeq : σ ⟨i, j₁⟩ = σ ⟨i, j₂⟩ := by rw [hg j₁, hg j₂, hge]
    have hpair := σ.injective hσeq
    exact eq_of_heq (Sigma.mk.inj_iff.mp hpair).2
  · intro k hk
    have h1 : (σ.symm ⟨i, k⟩).1 = i := by
      have := hσ (σ.symm ⟨i, k⟩)
      simpa using this.symm
    let j : Fin (lam i) := h1 ▸ (σ.symm ⟨i, k⟩).2
    have hj_eq : (⟨i, j⟩ : Box lam) = σ.symm ⟨i, k⟩ :=
      (sigma_eq_of_fst_eq (σ.symm ⟨i, k⟩) i h1).symm
    have hσj : σ ⟨i, j⟩ = ⟨i, k⟩ := by rw [hj_eq, Equiv.apply_symm_apply]
    have hgj : g j = k :=
      eq_of_heq (Sigma.mk.inj_iff.mp ((hg j).symm.trans hσj)).2
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hgj⟩
    rw [hσj]
    exact (Finset.mem_filter.mp hk).2

private lemma monotone_eq_of_card_fiber_eq {m r : ℕ} {f g : Fin m → Fin r}
    (hf : Monotone f) (hg : Monotone g)
    (hcard : ∀ a : Fin r, (Finset.univ.filter (fun j => f j = a)).card =
      (Finset.univ.filter (fun j => g j = a)).card) :
    f = g := by
  classical
  have hle_card : ∀ a : Fin r, (Finset.univ.filter (fun j => f j ≤ a)).card =
      (Finset.univ.filter (fun j => g j ≤ a)).card := by
    intro a
    have hpart : ∀ h : Fin m → Fin r,
        (Finset.univ.filter (fun j => h j ≤ a)).card =
          ∑ b ∈ Finset.univ.filter (fun b : Fin r => b ≤ a),
            (Finset.univ.filter (fun j => h j = b)).card := by
      intro h
      rw [← Finset.card_biUnion]
      · congr 1
        ext j
        simp
      · intro b₁ _ b₂ _ hne
        exact Finset.disjoint_left.mpr fun j hj₁ hj₂ =>
          hne ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2)
    rw [hpart f, hpart g]
    exact Finset.sum_congr rfl fun b _ => hcard b
  have hprefix : ∀ (h : Fin m → Fin r) (_ : Monotone h) (j : Fin m) (a : Fin r),
      h j ≤ a ↔ j.val < (Finset.univ.filter (fun k => h k ≤ a)).card := by
    intro h hm j a
    constructor
    · intro hja
      have hsub : Finset.univ.filter (fun k : Fin m => k ≤ j) ⊆
          Finset.univ.filter (fun k : Fin m => h k ≤ a) := by
        intro k hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hm (Finset.mem_filter.mp hk).2).trans hja⟩
      have hc : (Finset.univ.filter (fun k : Fin m => k ≤ j)).card = j.val + 1 := by
        have hbij : (Finset.univ.filter (fun k : Fin m => k ≤ j)).card = (Finset.range (j.val + 1)).card := by
          refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
          · intro k hk
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2)
          · intro k₁ _ k₂ _ heq
            exact Fin.ext heq
          · intro t ht
            have ht' : t ≤ j.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
            exact ⟨⟨t, lt_of_le_of_lt ht' j.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'⟩, rfl⟩
        rw [hbij, Finset.card_range]
      have := Finset.card_le_card hsub
      omega
    · intro hlt
      by_contra hnot
      have hgt : a < h j := lt_of_not_ge hnot
      have hsub : Finset.univ.filter (fun k : Fin m => h k ≤ a) ⊆
          Finset.univ.filter (fun k : Fin m => k < j) := by
        intro k hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hkj
        have hle := hm (le_of_not_gt hkj)
        exact absurd (hle.trans (Finset.mem_filter.mp hk).2) (not_le_of_gt hgt)
      have hc : (Finset.univ.filter (fun k : Fin m => k < j)).card = j.val := by
        have hbij : (Finset.univ.filter (fun k : Fin m => k < j)).card = (Finset.range j.val).card := by
          refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
          · intro k hk
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
          · intro k₁ _ k₂ _ heq
            exact Fin.ext heq
          · intro t ht
            have ht' : t < j.val := Finset.mem_range.mp ht
            exact ⟨⟨t, lt_trans ht' j.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'⟩, rfl⟩
        rw [hbij, Finset.card_range]
      have := Finset.card_le_card hsub
      omega
  funext j
  apply le_antisymm
  · exact (hprefix f hf j (g j)).mpr (by rw [hle_card]; exact (hprefix g hg j (g j)).mp le_rfl)
  · exact (hprefix g hg j (f j)).mpr (by rw [← hle_card]; exact (hprefix f hf j (f j)).mp le_rfl)

private lemma ssyt_eq_of_rowCount_eq {s r : ℕ} {lam : Fin s → ℕ}
    {T₁ T₂ : SSYT lam r} (h : rowCount T₁.1 = rowCount T₂.1) : T₁ = T₂ := by
  apply Subtype.ext
  funext ⟨i, j⟩
  have hrow : (fun k : Fin (lam i) => T₁.1 ⟨i, k⟩) = (fun k : Fin (lam i) => T₂.1 ⟨i, k⟩) := by
    refine monotone_eq_of_card_fiber_eq (T₁.2.1 i) (T₂.2.1 i) fun a => ?_
    have ha := congrArg Fin.val (congrFun (congrFun h i) a)
    simpa [rowCount] using ha
  exact congrFun hrow j

private def rowSumSeq {s r : ℕ} {lam : Fin s → ℕ} (w : Word lam r) : Fin s → ℕ :=
  fun i => ∑ j : Fin (lam i), (w ⟨i, j⟩).val

private lemma rowSumSeq_eq_of_rowCount_eq {s r : ℕ} {lam : Fin s → ℕ}
    {w₁ w₂ : Word lam r} (h : rowCount w₁ = rowCount w₂) :
    rowSumSeq w₁ = rowSumSeq w₂ := by
  classical
  funext i
  have hsum : ∀ w : Word lam r,
      ∑ j : Fin (lam i), (w ⟨i, j⟩).val =
        ∑ a : Fin r, (rowCount w i a).val * a.val := by
    intro w
    calc
      ∑ j : Fin (lam i), (w ⟨i, j⟩).val
          = ∑ a : Fin r, ∑ j ∈ Finset.univ.filter (fun j : Fin (lam i) => w ⟨i, j⟩ = a),
              (w ⟨i, j⟩).val := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun j : Fin (lam i) => w ⟨i, j⟩)
              (fun _ _ => Finset.mem_univ _)]
      _ = ∑ a : Fin r, (rowCount w i a).val * a.val := by
            refine Finset.sum_congr rfl fun a _ => ?_
            have hc : ∑ j ∈ Finset.univ.filter (fun j : Fin (lam i) => w ⟨i, j⟩ = a), (w ⟨i, j⟩).val =
                ∑ _ ∈ Finset.univ.filter (fun j : Fin (lam i) => w ⟨i, j⟩ = a), a.val :=
              Finset.sum_congr rfl fun j hj => congrArg Fin.val (Finset.mem_filter.mp hj).2
            rw [hc, Finset.sum_const, smul_eq_mul]
            rfl
  change ∑ j : Fin (lam i), (w₁ ⟨i, j⟩).val = ∑ j : Fin (lam i), (w₂ ⟨i, j⟩).val
  rw [hsum w₁, hsum w₂, h]

private lemma ssyt_colPerm_rowSum_lt {s r : ℕ} {lam : Fin s → ℕ}
    {T : Word lam r} (hT : IsSSYT T) {p : Equiv.Perm (Box lam)}
    (hp : ∀ b : Box lam, (p b).2.val = b.2.val) (hne : p ≠ 1) :
    finLex (rowSumSeq T) (rowSumSeq (T ∘ p)) := by
  classical
  have hex : (Finset.univ.filter (fun i : Fin s => ∃ j : Fin (lam i), p ⟨i, j⟩ ≠ ⟨i, j⟩)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    apply Equiv.ext
    rintro ⟨i, j⟩
    have hi : i ∉ Finset.univ.filter (fun i : Fin s => ∃ j : Fin (lam i), p ⟨i, j⟩ ≠ ⟨i, j⟩) := by
      rw [hemp]; exact Finset.notMem_empty _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not] at hi
    exact hi j
  let S := Finset.univ.filter (fun i : Fin s => ∃ j : Fin (lam i), p ⟨i, j⟩ ≠ ⟨i, j⟩)
  let i₀ : Fin s := S.min' hex
  have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hex
  have hfix_lt : ∀ i : Fin s, i < i₀ → ∀ j : Fin (lam i), p ⟨i, j⟩ = ⟨i, j⟩ := by
    intro i hilt j
    by_contra hneq
    have himem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hneq⟩⟩
    exact absurd hilt (not_lt_of_ge (Finset.min'_le S i himem))
  refine ⟨i₀, ?_, ?_⟩
  · intro i hilt
    simp only [rowSumSeq]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hfix_lt i hilt j]
  · simp only [rowSumSeq, Function.comp_apply]
    have hle : ∀ j : Fin (lam i₀), (T ⟨i₀, j⟩).val ≤ (T (p ⟨i₀, j⟩)).val := by
      intro j
      have hge_row : i₀ ≤ (p ⟨i₀, j⟩).1 := by
        by_contra hlt
        have hlt' : (p ⟨i₀, j⟩).1 < i₀ := lt_of_not_ge hlt
        have hself : p ⟨i₀, j⟩ = ⟨i₀, j⟩ := p.injective (hfix_lt (p ⟨i₀, j⟩).1 hlt' (p ⟨i₀, j⟩).2)
        rw [hself] at hlt'
        exact lt_irrefl i₀ hlt'
      rcases eq_or_lt_of_le hge_row with heq_row | hlt_row
      · have hbox : p ⟨i₀, j⟩ = ⟨i₀, j⟩ := by
          rcases h : p ⟨i₀, j⟩ with ⟨i', j'⟩
          have hi' : i' = i₀ := by simpa [h] using heq_row.symm
          have hj' : j'.val = j.val := by
            have := hp ⟨i₀, j⟩
            rw [h] at this
            exact this
          subst hi'
          congr 1
          exact Fin.ext hj'
        rw [hbox]
      · exact (hT.2 i₀ (p ⟨i₀, j⟩).1 j (p ⟨i₀, j⟩).2 hlt_row (hp ⟨i₀, j⟩).symm).le
    obtain ⟨j₀, hj₀⟩ := (Finset.mem_filter.mp hi₀_mem).2
    have hlt_j0 : (T ⟨i₀, j₀⟩).val < (T (p ⟨i₀, j₀⟩)).val := by
      have hge_row : i₀ ≤ (p ⟨i₀, j₀⟩).1 := by
        by_contra hlt
        have hlt' : (p ⟨i₀, j₀⟩).1 < i₀ := lt_of_not_ge hlt
        have hself : p ⟨i₀, j₀⟩ = ⟨i₀, j₀⟩ := p.injective (hfix_lt (p ⟨i₀, j₀⟩).1 hlt' (p ⟨i₀, j₀⟩).2)
        exact hj₀ hself
      rcases eq_or_lt_of_le hge_row with heq_row | hlt_row
      · exfalso
        apply hj₀
        rcases h : p ⟨i₀, j₀⟩ with ⟨i', j'⟩
        have hi' : i' = i₀ := by simpa [h] using heq_row.symm
        have hj' : j'.val = j₀.val := by
          have := hp ⟨i₀, j₀⟩
          rw [h] at this
          exact this
        subst hi'
        congr 1
        exact Fin.ext hj'
      · exact hT.2 i₀ (p ⟨i₀, j₀⟩).1 j₀ (p ⟨i₀, j₀⟩).2 hlt_row (hp ⟨i₀, j₀⟩).symm
    exact Finset.sum_lt_sum (fun j _ => hle j) ⟨j₀, Finset.mem_univ _, hlt_j0⟩

private lemma schurMap_diag_ssyt {K : Type*} [CommRing K] {s r : ℕ} {lam : Fin s → ℕ}
    (T : SSYT lam r) :
    schurMap K lam r (rowCount T.1) T.1 = 1 := by
  classical
  unfold schurMap
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Box lam))]
  · simp
  · intro p _ hp1
    rw [if_neg]
    rintro ⟨hpcol, hrc⟩
    have hlt := ssyt_colPerm_rowSum_lt T.2 hpcol hp1
    have heq : rowSumSeq (T.1 ∘ p) = rowSumSeq T.1 := rowSumSeq_eq_of_rowCount_eq hrc
    rw [heq] at hlt
    exact finLex_irrefl _ hlt
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma linearIndependent_ssyt_cols (K : Type) [Field K] {s r : ℕ} (lam : Fin s → ℕ) :
    LinearIndependent K (fun T : SSYT lam r => (schurMap K lam r).mulVec (Pi.single T.1 1)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  let S : Finset (SSYT lam r) := Finset.univ.filter (fun T => c T ≠ 0)
  have hSne : S.Nonempty := by
    obtain ⟨T, hT⟩ := hne
    exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩⟩
  have hwf : WellFounded (finLex (k := s)) := finLex_wf s
  let imgs : Set (Fin s → ℕ) := (fun T : SSYT lam r => rowSumSeq T.1) '' (S : Set (SSYT lam r))
  have himgs_ne : imgs.Nonempty := hSne.to_set.image _
  obtain ⟨T₀, hT₀S, hT₀_eq⟩ := hwf.min_mem imgs himgs_ne
  have hT₀_min : ∀ T ∈ S, ¬ finLex (rowSumSeq T.1) (rowSumSeq T₀.1) := by
    intro T hTS hlt
    dsimp only at hT₀_eq
    rw [hT₀_eq] at hlt
    have hmem : rowSumSeq T.1 ∈ imgs := ⟨T, hTS, rfl⟩
    exact hwf.not_lt_min imgs hmem hlt
  have heval := congrFun hc (rowCount T₀.1)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Matrix.mulVec_single_one, Matrix.col_apply] at heval
  have hterm : ∀ T : SSYT lam r, T ≠ T₀ → c T * schurMap K lam r (rowCount T₀.1) T.1 = 0 := by
    intro T hTT₀
    by_cases hcT : c T = 0
    · rw [hcT, zero_mul]
    · have hTS : T ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcT⟩
      have hschur0 : schurMap K lam r (rowCount T₀.1) T.1 = 0 := by
        unfold schurMap
        refine Finset.sum_eq_zero fun p _ => ?_
        rw [if_neg]
        rintro ⟨hpcol, hrc⟩
        by_cases hp1 : p = 1
        · subst hp1
          exact hTT₀ (ssyt_eq_of_rowCount_eq (by simpa using hrc))
        · have hlt := ssyt_colPerm_rowSum_lt T.2 hpcol hp1
          rw [rowSumSeq_eq_of_rowCount_eq hrc] at hlt
          exact hT₀_min T hTS hlt
      rw [hschur0, mul_zero]
  rw [Finset.sum_eq_single T₀ (fun T _ h => hterm T h) (fun h => absurd (Finset.mem_univ _) h),
    schurMap_diag_ssyt T₀, mul_one] at heval
  exact (Finset.mem_filter.mp hT₀S).2 heval

private lemma schurMap_colPerm_sign {s r : ℕ} (lam : Fin s → ℕ) (u : RowCount lam r)
    (w : Word lam r) {q : Equiv.Perm (Box lam)} (hq : ∀ b : Box lam, (q b).2.val = b.2.val) :
    schurMap ℤ lam r u (w ∘ q) = (Equiv.Perm.sign q : ℤ) * schurMap ℤ lam r u w := by
  classical
  unfold schurMap
  rw [Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft q⁻¹)]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hcol_iff : (∀ b : Box lam, ((q⁻¹ * p) b).2.val = b.2.val) ↔
      ∀ b : Box lam, (p b).2.val = b.2.val := by
    constructor
    · intro h b
      have hb := h b
      have hq' := hq ((q⁻¹ * p) b)
      have hqp : q ((q⁻¹ * p) b) = p b := by simp
      rw [hqp] at hq'
      exact hq'.trans hb
    · intro h b
      have hq' := hq ((q⁻¹ * p) b)
      have hqp : q ((q⁻¹ * p) b) = p b := by simp
      rw [hqp] at hq'
      exact hq'.symm.trans (h b)
  have hcomp : (w ∘ q) ∘ ⇑(q⁻¹ * p) = w ∘ ⇑p := by
    funext b; simp
  have hsign : ((Equiv.Perm.sign (q⁻¹ * p) : ℤ)) =
      (Equiv.Perm.sign q : ℤ) * (Equiv.Perm.sign p : ℤ) := by
    simp only [map_mul, map_inv, Units.val_mul]
    have hinv : ((Equiv.Perm.sign q)⁻¹ : ℤˣ) = Equiv.Perm.sign q := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign q) with h | h <;> simp [h]
    rw [hinv]
  change (if (∀ b : Box lam, ((q⁻¹ * p) b).2.val = b.2.val) ∧ rowCount ((w ∘ q) ∘ ⇑(q⁻¹ * p)) = u
      then (Equiv.Perm.sign (q⁻¹ * p) : ℤ) else 0) =
    (Equiv.Perm.sign q : ℤ) *
      if (∀ b : Box lam, (p b).2.val = b.2.val) ∧ rowCount (w ∘ ⇑p) = u
      then (Equiv.Perm.sign p : ℤ) else 0
  simp only [hcol_iff, hcomp]
  split_ifs
  · exact hsign
  · rw [mul_zero]

private lemma schurMap_col_repeat_zero {s r : ℕ} (lam : Fin s → ℕ) (u : RowCount lam r)
    (w : Word lam r) {a b : Box lam} (hab : a ≠ b) (hcol : a.2.val = b.2.val)
    (hw : w a = w b) : schurMap ℤ lam r u w = 0 := by
  classical
  let q := Equiv.swap a b
  have hqcol : ∀ x : Box lam, (q x).2.val = x.2.val := by
    intro x
    dsimp only [q]
    by_cases ha : x = a
    · subst ha; rw [Equiv.swap_apply_left]; exact hcol.symm
    · by_cases hb : x = b
      · subst hb; rw [Equiv.swap_apply_right]; exact hcol
      · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  have hcomp : w ∘ q = w := by
    funext x
    change w (Equiv.swap a b x) = w x
    by_cases ha : x = a
    · subst ha; rw [Equiv.swap_apply_left]; exact hw.symm
    · by_cases hb : x = b
      · subst hb; rw [Equiv.swap_apply_right]; exact hw
      · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  have h := schurMap_colPerm_sign lam u w hqcol
  rw [hcomp, Equiv.Perm.sign_swap hab] at h
  have : schurMap ℤ lam r u w = -schurMap ℤ lam r u w := by simpa using h
  omega

private def colSum {s r : ℕ} {lam : Fin s → ℕ} (w : Word lam r) :
    Fin (Finset.univ.sup lam) → ℕ :=
  fun c => ∑ b ∈ Finset.univ.filter (fun b : Box lam => b.2.val = c.val), (w b).val

private def colWeight {s r : ℕ} {lam : Fin s → ℕ} (w : Word lam r) : ℕ :=
  ∑ b : Box lam, b.1.val * (w b).val

private lemma colWeight_le {s r : ℕ} {lam : Fin s → ℕ} (w : Word lam r) :
    colWeight w ≤ Fintype.card (Box lam) * (s * r) := by
  unfold colWeight
  calc
    ∑ b : Box lam, b.1.val * (w b).val
        ≤ ∑ _ : Box lam, (s * r) := by
          refine Finset.sum_le_sum fun b _ => Nat.mul_le_mul b.1.isLt.le (w b).isLt.le
    _ = Fintype.card (Box lam) * (s * r) := by simp

private lemma garnir_span_int {s r : ℕ} (lam : Fin s → ℕ) (hlam : Antitone lam) :
    ∀ w : Word lam r,
      (fun u => schurMap ℤ lam r u w) ∈
        Submodule.span ℤ (Set.range (fun T : SSYT lam r => fun u => schurMap ℤ lam r u T.1)) := by
  classical
  let cap : ℕ := Fintype.card (Box lam) * (s * r)
  let M := (Fin (Finset.univ.sup lam) → ℕ) × ℕ
  let R : M → M → Prop := Prod.Lex (finLex (k := Finset.univ.sup lam)) (· < ·)
  have hwf : WellFounded R :=
    WellFounded.prod_lex (finLex_wf _) Nat.lt_wfRel.wf
  let meas : Word lam r → M := fun w => (colSum w, cap - colWeight w)
  let V : Submodule ℤ (RowCount lam r → ℤ) :=
    Submodule.span ℤ (Set.range (fun T : SSYT lam r => fun u => schurMap ℤ lam r u T.1))
  suffices hmain : ∀ m : M, ∀ w : Word lam r, meas w = m → (fun u => schurMap ℤ lam r u w) ∈ V by
    intro w
    exact hmain (meas w) w rfl
  intro m
  induction m using hwf.induction with
  | h m ih =>
    intro w hm
    -- Case 1: column repeat
    by_cases hrep : ∃ a b : Box lam, a ≠ b ∧ a.2.val = b.2.val ∧ w a = w b
    · obtain ⟨a, b, hab, hcol, hw⟩ := hrep
      have hz : (fun u => schurMap ℤ lam r u w) = 0 :=
        funext fun u => schurMap_col_repeat_zero lam u w hab hcol hw
      rw [hz]
      exact V.zero_mem
    push Not at hrep
    -- Case 2: column inversion
    by_cases hinv : ∃ a b : Box lam, a.1 < b.1 ∧ a.2.val = b.2.val ∧ w b < w a
    · obtain ⟨a, b, hrow, hcol, hwlt⟩ := hinv
      have hab : a ≠ b := fun h => ne_of_lt hrow (congrArg Sigma.fst h)
      let q : Equiv.Perm (Box lam) := Equiv.swap a b
      have hqcol : ∀ x : Box lam, (q x).2.val = x.2.val := by
        intro x
        dsimp only [q]
        by_cases ha : x = a
        · subst ha; rw [Equiv.swap_apply_left]; exact hcol.symm
        · by_cases hb : x = b
          · subst hb; rw [Equiv.swap_apply_right]; exact hcol
          · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
      have hcs : colSum (w ∘ q) = colSum w := by
        funext c
        simp only [colSum]
        refine Finset.sum_bij (fun x _ => q x) ?_ ?_ ?_ ?_
        · intro x hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hqcol x).trans (Finset.mem_filter.mp hx).2⟩
        · intro x₁ _ x₂ _ hqeq
          exact q.injective hqeq
        · intro y hy
          refine ⟨q y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hqcol y).trans (Finset.mem_filter.mp hy).2⟩, by simp [q]⟩
        · intro x _
          rfl
      have hcw : colWeight w < colWeight (w ∘ q) := by
        unfold colWeight
        have hpair : ∀ f : Box lam → ℕ,
            ∑ x : Box lam, f x = f a + f b + ∑ x ∈ (Finset.univ.erase a).erase b, f x := by
          intro f
          rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a),
            ← Finset.add_sum_erase (Finset.univ.erase a) f
              (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
          ring
        rw [hpair (fun x => x.1.val * (w x).val), hpair (fun x => x.1.val * ((w ∘ q) x).val)]
        have hrest : ∑ x ∈ (Finset.univ.erase a).erase b, x.1.val * (w x).val =
            ∑ x ∈ (Finset.univ.erase a).erase b, x.1.val * ((w ∘ q) x).val := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
          have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp [q, Equiv.swap_apply_of_ne_of_ne hxa hxb]
        rw [hrest]
        have hqa : (w ∘ q) a = w b := by simp [q]
        have hqb : (w ∘ q) b = w a := by simp [q]
        rw [hqa, hqb]
        have ha_lt : a.1.val < b.1.val := hrow
        have hwb_lt : (w b).val < (w a).val := hwlt
        nlinarith
      have hmeas_lt : R (meas (w ∘ q)) m := by
        rw [← hm]
        simp only [meas, hcs]
        exact Prod.Lex.right _ (Nat.sub_lt_sub_left (lt_of_lt_of_le hcw (colWeight_le (w ∘ q))) hcw)
      have hmem := ih (meas (w ∘ q)) hmeas_lt (w ∘ q) rfl
      have hneg : (fun u => schurMap ℤ lam r u w) = -fun u => schurMap ℤ lam r u (w ∘ q) := by
        funext u
        have h := schurMap_colPerm_sign lam u w hqcol
        rw [Equiv.Perm.sign_swap hab] at h
        simp only [Pi.neg_apply]
        have : schurMap ℤ lam r u (w ∘ q) = -schurMap ℤ lam r u w := by simpa using h
        omega
      rw [hneg]
      exact V.neg_mem hmem
    push Not at hinv
    have hcol_strict : ∀ (i₁ i₂ : Fin s) (j₁ : Fin (lam i₁)) (j₂ : Fin (lam i₂)),
        i₁ < i₂ → j₁.val = j₂.val → w ⟨i₁, j₁⟩ < w ⟨i₂, j₂⟩ := by
      intro i₁ i₂ j₁ j₂ hi hj
      have hne : (⟨i₁, j₁⟩ : Box lam) ≠ ⟨i₂, j₂⟩ := fun h => ne_of_lt hi (congrArg Sigma.fst h)
      have hneq : w ⟨i₁, j₁⟩ ≠ w ⟨i₂, j₂⟩ := hrep ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne hj
      have hle : w ⟨i₁, j₁⟩ ≤ w ⟨i₂, j₂⟩ := hinv ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hi hj
      exact lt_of_le_of_ne hle hneq
    -- Case 3: check if already SSYT
    by_cases hrow_ok : ∀ (i : Fin s) (j₁ j₂ : Fin (lam i)), j₁ ≤ j₂ → w ⟨i, j₁⟩ ≤ w ⟨i, j₂⟩
    · exact Submodule.subset_span ⟨⟨w, hrow_ok, hcol_strict⟩, rfl⟩
    -- Otherwise find an adjacent row violation
    have hadj : ∃ (i : Fin s) (j₁ j₂ : Fin (lam i)), j₁.val + 1 = j₂.val ∧ w ⟨i, j₂⟩ < w ⟨i, j₁⟩ := by
      by_contra hno
      push Not at hno
      apply hrow_ok
      intro i j₁ j₂ hle
      have hstep : ∀ d : ℕ, ∀ (a b : Fin (lam i)), b.val = a.val + d → w ⟨i, a⟩ ≤ w ⟨i, b⟩ := by
        intro d
        induction d with
        | zero =>
          intro a b heq
          have : a = b := Fin.ext (by omega)
          subst this; exact le_rfl
        | succ d ihd =>
          intro a b heq
          have hb_lt : b.val < lam i := b.isLt
          let mid : Fin (lam i) := ⟨a.val + d, by omega⟩
          have hmid_val : mid.val = a.val + d := rfl
          have h1 : w ⟨i, a⟩ ≤ w ⟨i, mid⟩ := ihd a mid rfl
          have h2 : w ⟨i, mid⟩ ≤ w ⟨i, b⟩ := hno i mid b (by omega)
          exact h1.trans h2
      exact hstep (j₂.val - j₁.val) j₁ j₂ (by omega)
    obtain ⟨i, j₁, j₂, hj_succ, hw_viol⟩ := hadj
    let c₀ : ℕ := j₁.val
    have hc₀_lt : c₀ < Finset.univ.sup lam :=
      lt_of_lt_of_le j₁.isLt (Finset.le_sup (f := lam) (Finset.mem_univ i))
    let A : Finset (Box lam) := Finset.univ.filter (fun b : Box lam => b.2.val = c₀ ∧ i ≤ b.1)
    let B : Finset (Box lam) := Finset.univ.filter (fun b : Box lam => b.2.val = c₀ + 1 ∧ b.1 ≤ i)
    let G : Finset (Box lam) := A ∪ B
    have hAB_disj : Disjoint A B := by
      refine Finset.disjoint_left.mpr fun b hbA hbB => ?_
      have h1 := (Finset.mem_filter.mp hbA).2.1
      have h2 := (Finset.mem_filter.mp hbB).2.1
      omega
    -- Garnir subgroup S_G and column-preserving subgroup S_AB
    let SG : Subgroup (Equiv.Perm (Box lam)) :=
      { carrier := {g | ∀ b : Box lam, b ∉ G → g b = b}
        one_mem' := fun _ _ => rfl
        mul_mem' := fun {g₁ g₂} h₁ h₂ b hb => by
          have hg2 : g₂ b = b := h₂ b hb
          rw [Equiv.Perm.mul_apply, hg2, h₁ b hb]
        inv_mem' := fun {g} hg b hb => by
          have hgb : g b = b := hg b hb
          exact (Equiv.symm_apply_eq g).mpr hgb.symm }
    let SAB : Subgroup SG :=
      { carrier := {g | ∀ b : Box lam, (g.1 b).2.val = b.2.val}
        one_mem' := fun _ => rfl
        mul_mem' := fun {g₁ g₂} h₁ h₂ b => by
          change (g₁.1 (g₂.1 b)).2.val = b.2.val
          rw [h₁ (g₂.1 b), h₂ b]
        inv_mem' := fun {g} hg b => by
          have h1 := hg (g.1⁻¹ b)
          have h2 : g.1 (g.1⁻¹ b) = b := by simp
          rw [h2] at h1
          exact h1.symm }
    -- Size of G = |Rows(c₀)| + 1
    let Rows : Finset (Fin s) := Finset.univ.filter (fun i' : Fin s => c₀ < lam i')
    have hG_rows : ∀ b ∈ G, b.1 ∈ Rows := by
      intro b hb
      rcases Finset.mem_union.mp hb with hbA | hbB
      · have h1 := (Finset.mem_filter.mp hbA).2.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 ▸ b.2.isLt⟩
      · have h1 := (Finset.mem_filter.mp hbB).2.1
        have hlt : c₀ + 1 < lam b.1 := h1 ▸ b.2.isLt
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hG_card : G.card = Rows.card + 1 := by
      rw [Finset.card_union_of_disjoint hAB_disj]
      have hA_card : A.card = (Rows.filter (fun i' => i ≤ i')).card := by
        refine Finset.card_bij (fun b _ => b.1) ?_ ?_ ?_
        · intro b hb
          have hbf := (Finset.mem_filter.mp hb).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbf.1 ▸ b.2.isLt⟩, hbf.2⟩
        · intro b₁ hb₁ b₂ hb₂ heq
          have h1 := (Finset.mem_filter.mp hb₁).2.1
          have h2 := (Finset.mem_filter.mp hb₂).2.1
          rcases b₁ with ⟨i₁, k₁⟩; rcases b₂ with ⟨i₂, k₂⟩
          dsimp only at heq h1 h2
          subst heq
          congr 1; exact Fin.ext (h1.trans h2.symm)
        · intro i' hi'
          have hc' : c₀ < lam i' := (Finset.mem_filter.mp (Finset.mem_filter.mp hi').1).2
          have hle' : i ≤ i' := (Finset.mem_filter.mp hi').2
          exact ⟨⟨i', ⟨c₀, hc'⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hle'⟩, rfl⟩
      have hB_card : B.card = (Rows.filter (fun i' => i' ≤ i)).card := by
        refine Finset.card_bij (fun b _ => b.1) ?_ ?_ ?_
        · intro b hb
          have hbf := (Finset.mem_filter.mp hb).2
          have hlt : c₀ + 1 < lam b.1 := hbf.1 ▸ b.2.isLt
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hbf.2⟩
        · intro b₁ hb₁ b₂ hb₂ heq
          have h1 := (Finset.mem_filter.mp hb₁).2.1
          have h2 := (Finset.mem_filter.mp hb₂).2.1
          rcases b₁ with ⟨i₁, k₁⟩; rcases b₂ with ⟨i₂, k₂⟩
          dsimp only at heq h1 h2
          subst heq
          congr 1; exact Fin.ext (h1.trans h2.symm)
        · intro i' hi'
          have hle' : i' ≤ i := (Finset.mem_filter.mp hi').2
          have hlt' : c₀ + 1 < lam i' := lt_of_lt_of_le (hj_succ ▸ j₂.isLt) (hlam hle')
          exact ⟨⟨i', ⟨c₀ + 1, hlt'⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hle'⟩, rfl⟩
      rw [hA_card, hB_card]
      have hi_mem : i ∈ Rows := Finset.mem_filter.mpr ⟨Finset.mem_univ _, j₁.isLt⟩
      have hpart : Rows.filter (fun i' => i' ≤ i) = insert i (Rows.filter (fun i' => ¬ i ≤ i')) := by
        ext i'
        simp only [Finset.mem_filter, Finset.mem_insert, not_le]
        constructor
        · rintro ⟨hr, hle⟩
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hr, hlt⟩
        · rintro (rfl | ⟨hr, hlt⟩)
          · exact ⟨hi_mem, le_rfl⟩
          · exact ⟨hr, hlt.le⟩
      rw [hpart, Finset.card_insert_of_notMem (by simp)]
      have htot := Finset.card_filter_add_card_filter_not (s := Rows) (p := fun i' => i ≤ i')
      omega
    -- Vanishing of the full Garnir sum over SG
    have hgarnir_zero : ∀ u : RowCount lam r,
        ∑ g : SG, (Equiv.Perm.sign g.1 : ℤ) * schurMap ℤ lam r u (w ∘ g.1) = 0 := by
      intro u
      simp only [schurMap, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hp : ∀ b : Box lam, (p b).2.val = b.2.val
      · have hp_inv : ∀ b : Box lam, (p.symm b).2.val = b.2.val := fun b => by
          have h1 := hp (p.symm b)
          rw [Equiv.apply_symm_apply] at h1
          exact h1.symm
        have hmap_rows : ∀ b : {b : Box lam // b ∈ G}, (p.symm b.1).1 ∈ Rows := by
          intro ⟨b, hb⟩
          have hbcol : (p.symm b).2.val = b.2.val := hp_inv b
          rcases Finset.mem_union.mp hb with hbA | hbB
          · have h1 := (Finset.mem_filter.mp hbA).2.1
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← h1, ← hbcol]; exact (p.symm b).2.isLt⟩
          · have h1 := (Finset.mem_filter.mp hbB).2.1
            have hlt : c₀ + 1 < lam (p.symm b).1 := by
              rw [← h1, ← hbcol]; exact (p.symm b).2.isLt
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            dsimp only
            omega
        have hcard_lt : Fintype.card {i' : Fin s // i' ∈ Rows} < Fintype.card {b : Box lam // b ∈ G} := by
          rw [Fintype.card_coe, Fintype.card_coe, hG_card]
          omega
        obtain ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩, hne12, hsame_row⟩ :=
          Fintype.exists_ne_map_eq_of_card_lt
            (fun b : {b : Box lam // b ∈ G} => (⟨(p.symm b.1).1, hmap_rows b⟩ : {i' : Fin s // i' ∈ Rows}))
            hcard_lt
        have ha12 : a₁ ≠ a₂ := fun h => hne12 (Subtype.ext h)
        have hrow_eq : (p.symm a₁).1 = (p.symm a₂).1 := congrArg Subtype.val hsame_row
        let τ_perm : Equiv.Perm (Box lam) := Equiv.swap a₁ a₂
        have hτ_mem : τ_perm ∈ SG := by
          intro b hb
          have h1 : b ≠ a₁ := fun h => hb (h ▸ ha₁)
          have h2 : b ≠ a₂ := fun h => hb (h ▸ ha₂)
          exact Equiv.swap_apply_of_ne_of_ne h1 h2
        let τ : SG := ⟨τ_perm, hτ_mem⟩
        let term : SG → ℤ := fun g =>
          (Equiv.Perm.sign g.1 : ℤ) *
            if (∀ b : Box lam, (p b).2.val = b.2.val) ∧ rowCount ((w ∘ g.1) ∘ p) = u
            then (Equiv.Perm.sign p : ℤ) else 0
        have hneg_term : ∀ g : SG, term (g * τ) = -term g := by
          intro g
          have hrow_perm : ∀ x : Box lam, (Equiv.swap (p.symm a₁) (p.symm a₂) x).1 = x.1 := by
            intro x
            by_cases h1 : x = p.symm a₁
            · subst h1; simp [hrow_eq]
            · by_cases h2 : x = p.symm a₂
              · subst h2; simp [hrow_eq]
              · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
          have hcomp : (w ∘ (g * τ).1) ∘ p = ((w ∘ g.1) ∘ p) ∘ Equiv.swap (p.symm a₁) (p.symm a₂) := by
            funext x
            change w (g.1 (Equiv.swap a₁ a₂ (p x))) = w (g.1 (p (Equiv.swap (p.symm a₁) (p.symm a₂) x)))
            congr 2
            by_cases h1 : x = p.symm a₁
            · subst h1; simp
            · by_cases h2 : x = p.symm a₂
              · subst h2; simp
              · have h1' : p x ≠ a₁ := fun h => h1 (by rw [← h, Equiv.symm_apply_apply])
                have h2' : p x ≠ a₂ := fun h => h2 (by rw [← h, Equiv.symm_apply_apply])
                rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2]
          have hrc : rowCount ((w ∘ (g * τ).1) ∘ p) = rowCount ((w ∘ g.1) ∘ p) := by
            rw [hcomp]
            exact rowCount_comp_row_perm _ _ hrow_perm
          have hsign : (Equiv.Perm.sign (g * τ).1 : ℤ) = -(Equiv.Perm.sign g.1 : ℤ) := by
            change (Equiv.Perm.sign (g.1 * τ_perm) : ℤ) = _
            rw [map_mul, Equiv.Perm.sign_swap ha12]
            simp
          dsimp only [term]
          rw [hrc, hsign]
          split_ifs <;> ring
        have hsum_neg : (∑ g : SG, term g) = -(∑ g : SG, term g) := by
          calc
            ∑ g : SG, term g = ∑ g : SG, term (g * τ) :=
              (Equiv.sum_comp (Equiv.mulRight τ) term).symm
            _ = ∑ g : SG, -term g := Finset.sum_congr rfl fun g _ => hneg_term g
            _ = -(∑ g : SG, term g) := Finset.sum_neg_distrib (f := term)
        change ∑ g : SG, term g = 0
        omega
      · refine Finset.sum_eq_zero fun g _ => ?_
        simp [hp]
    -- Factor out SAB via left cosets SG ⧸ SAB
    let F : SG → RowCount lam r → ℤ := fun g u =>
      (Equiv.Perm.sign g.1 : ℤ) * schurMap ℤ lam r u (w ∘ g.1)
    have hF_coset : ∀ (g : SG) (q : SAB), F (g * q.1) = F g := by
      intro g q
      funext u
      simp only [F]
      change (Equiv.Perm.sign (g.1 * q.1.1) : ℤ) * schurMap ℤ lam r u ((w ∘ g.1) ∘ q.1.1) = _
      rw [map_mul, Units.val_mul, schurMap_colPerm_sign lam u (w ∘ g.1) q.2]
      have hsq : (Equiv.Perm.sign q.1.1 : ℤ) * (Equiv.Perm.sign q.1.1 : ℤ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign q.1.1) with h | h <;> simp [h]
      calc
        (Equiv.Perm.sign g.1 : ℤ) * (Equiv.Perm.sign q.1.1 : ℤ) *
            ((Equiv.Perm.sign q.1.1 : ℤ) * schurMap ℤ lam r u (w ∘ g.1))
            = (Equiv.Perm.sign g.1 : ℤ) *
                ((Equiv.Perm.sign q.1.1 : ℤ) * (Equiv.Perm.sign q.1.1 : ℤ)) *
                schurMap ℤ lam r u (w ∘ g.1) := by ring
        _ = (Equiv.Perm.sign g.1 : ℤ) * schurMap ℤ lam r u (w ∘ g.1) := by rw [hsq, mul_one]
    let c₁ : SG ⧸ SAB := ((1 : SG) : SG ⧸ SAB)
    let rep : (SG ⧸ SAB) → SG := fun c => if c = c₁ then 1 else Quotient.out c
    have hrep_mk : ∀ c : SG ⧸ SAB, (rep c : SG ⧸ SAB) = c := by
      intro c
      by_cases hc : c = c₁
      · subst hc; simp [rep, c₁]
      · simp [rep, hc, Quotient.out_eq]
    have hcoset_sum : ∀ u : RowCount lam r,
        ∑ c : SG ⧸ SAB, F (rep c) u = 0 := by
      intro u
      have hcard_pos : (0 : ℤ) < Fintype.card SAB := Nat.cast_pos.mpr Fintype.card_pos
      have hprod : (Fintype.card SAB : ℤ) * (∑ c : SG ⧸ SAB, F (rep c) u) = 0 := by
        let e : (SG ⧸ SAB) × SAB ≃ SG :=
          { toFun := fun ⟨c, q⟩ => rep c * q.1
            invFun := fun g =>
              ⟨(g : SG ⧸ SAB), ⟨(rep (g : SG ⧸ SAB))⁻¹ * g, by
                have hmk : ((rep (g : SG ⧸ SAB) : SG) : SG ⧸ SAB) = (g : SG ⧸ SAB) :=
                  hrep_mk (g : SG ⧸ SAB)
                exact QuotientGroup.eq.mp hmk⟩⟩
            left_inv := fun ⟨c, q⟩ => by
              have hmk : ((rep c * q.1 : SG) : SG ⧸ SAB) = c := by
                have hq_eq : ((rep c * q.1 : SG) : SG ⧸ SAB) = (rep c : SG ⧸ SAB) := by
                  rw [QuotientGroup.eq]
                  have hsimp : (rep c * q.1)⁻¹ * rep c = q.1⁻¹ := by group
                  rw [hsimp]
                  exact SAB.inv_mem q.2
                exact hq_eq.trans (hrep_mk c)
              refine Prod.ext hmk ?_
              apply Subtype.ext
              dsimp only
              rw [hmk]
              group
            right_inv := fun g => by simp }
        calc
          (Fintype.card SAB : ℤ) * (∑ c : SG ⧸ SAB, F (rep c) u)
              = ∑ c : SG ⧸ SAB, ∑ _ : SAB, F (rep c) u := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun c _ => by simp
          _ = ∑ p : (SG ⧸ SAB) × SAB, F (e p) u := by
                rw [Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun q _ => ?_
                exact (congrFun (hF_coset (rep c) q) u).symm
          _ = ∑ g : SG, F g u := Equiv.sum_comp e (fun g => F g u)
          _ = 0 := hgarnir_zero u
      exact (mul_eq_zero.mp hprod).resolve_left hcard_pos.ne'
    -- Express col_ℤ(w) in terms of non-identity cosets
    have hw_eq : (fun u => schurMap ℤ lam r u w) =
        - ∑ c ∈ Finset.univ.erase c₁, F (rep c) := by
      funext u
      have h0 := hcoset_sum u
      rw [← Finset.add_sum_erase Finset.univ (fun c => F (rep c) u) (Finset.mem_univ c₁)] at h0
      have h1 : F (rep c₁) u = schurMap ℤ lam r u w := by
        simp [rep, F]
      simp only [Pi.neg_apply, Finset.sum_apply]
      omega
    -- Every g ∈ SG \ SAB strictly decreases colSum w in lexicographic order
    have hdec : ∀ g : SG, g ∉ SAB →
        finLex (colSum (w ∘ g.1)) (colSum w) := by
      intro g hg_not
      refine ⟨⟨c₀, hc₀_lt⟩, ?_, ?_⟩
      · intro c hc
        simp only [colSum]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hbc : b.2.val = c.val := (Finset.mem_filter.mp hb).2
        have hlt : c.val < c₀ := hc
        have hbnotG : b ∉ G := by
          intro hbG
          rcases Finset.mem_union.mp hbG with hbA | hbB
          · have := (Finset.mem_filter.mp hbA).2.1; omega
          · have := (Finset.mem_filter.mp hbB).2.1; omega
        simp [g.2 b hbnotG]
      · -- At column c₀, g swaps at least one element of A with an element of B
        simp only [colSum]
        have hA_sub : A ⊆ Finset.univ.filter (fun b : Box lam => b.2.val = c₀) := by
          intro b hb
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.1⟩
        have hfix_rest : ∀ b ∈ Finset.univ.filter (fun b : Box lam => b.2.val = c₀) \ A,
            g.1 b = b := by
          intro b hb
          have hb1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2
          have hbnotA := (Finset.mem_sdiff.mp hb).2
          apply g.2 b
          intro hbG
          rcases Finset.mem_union.mp hbG with hbA | hbB
          · exact hbnotA hbA
          · have := (Finset.mem_filter.mp hbB).2.1; omega
        have hsplit : ∀ f : Box lam → ℕ,
            ∑ b ∈ Finset.univ.filter (fun b : Box lam => b.2.val = c₀), f b =
              (∑ b ∈ A, f b) + ∑ b ∈ Finset.univ.filter (fun b : Box lam => b.2.val = c₀) \ A, f b := by
          intro f
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hA_sub]
        rw [hsplit (fun b => ((w ∘ g.1) b).val), hsplit (fun b => (w b).val)]
        have hrest_eq : ∑ b ∈ Finset.univ.filter (fun b : Box lam => b.2.val = c₀) \ A, ((w ∘ g.1) b).val =
            ∑ b ∈ Finset.univ.filter (fun b : Box lam => b.2.val = c₀) \ A, (w b).val :=
          Finset.sum_congr rfl fun b hb => by simp [hfix_rest b hb]
        rw [hrest_eq]
        suffices hAlt : ∑ b ∈ A, (w (g.1 b)).val < ∑ b ∈ A, (w b).val from
          Nat.add_lt_add_right hAlt _
        -- Compare ∑_{b ∈ A} w(g b) vs ∑_{b ∈ A} w(b) via the image A' = g(A) ⊆ A ∪ B
        have hg_maps_G : ∀ b ∈ G, g.1 b ∈ G := by
          intro b hb
          by_contra hnot
          have hfix := g.2 (g.1 b) hnot
          have heq := g.1.injective hfix
          exact hnot (heq.symm ▸ hb)
        let A1 : Finset (Box lam) := A.filter (fun b => g.1 b ∈ A)
        let A2 : Finset (Box lam) := A.filter (fun b => g.1 b ∈ B)
        have hA_part : A = A1 ∪ A2 := by
          ext b
          simp only [A1, A2, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hbA
            rcases Finset.mem_union.mp (hg_maps_G b (Finset.mem_union_left B hbA)) with h1 | h2
            · exact Or.inl ⟨hbA, h1⟩
            · exact Or.inr ⟨hbA, h2⟩
          · rintro (⟨hbA, _⟩ | ⟨hbA, _⟩) <;> exact hbA
        have hA12_disj : Disjoint A1 A2 := by
          refine Finset.disjoint_left.mpr fun b h1 h2 =>
            Finset.disjoint_left.mp hAB_disj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        let imA1 : Finset (Box lam) := A1.image g.1
        have himA1_sub : imA1 ⊆ A := by
          intro y hy
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
          exact (Finset.mem_filter.mp hb).2
        have himA1_card : imA1.card = A1.card := Finset.card_image_of_injective A1 g.1.injective
        have hA2_ne : A2.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          apply hg_not
          intro b
          by_cases hbG : b ∈ G
          · rcases Finset.mem_union.mp hbG with hbA | hbB
            · have hbA1 : b ∈ A1 := by
                have := hA_part ▸ hbA
                rw [hemp, Finset.union_empty] at this
                exact this
              have h1 := (Finset.mem_filter.mp hbA).2.1
              have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hbA1).2).2.1
              exact h2.trans h1.symm
            · have hgbB : g.1 b ∈ B := by
                rcases Finset.mem_union.mp (hg_maps_G b hbG) with hgbA | hgbB
                · -- If g b ∈ A, then g(A) ⊆ A and |g(A)| = |A| so g(A) = A, contradicting injectivity
                  have hA1_eq : A1 = A := by rw [hA_part, hemp, Finset.union_empty]
                  have him_eq : imA1 = A :=
                    Finset.eq_of_subset_of_card_le himA1_sub (by rw [himA1_card, hA1_eq])
                  have hmem : g.1 b ∈ imA1 := him_eq.symm ▸ hgbA
                  obtain ⟨a, haA1, haeq⟩ := Finset.mem_image.mp hmem
                  have : a = b := g.1.injective haeq
                  exact absurd hbB (Finset.disjoint_left.mp hAB_disj (this ▸ (Finset.mem_filter.mp haA1).1))
                · exact hgbB
              have h1 := (Finset.mem_filter.mp hbB).2.1
              have h2 := (Finset.mem_filter.mp hgbB).2.1
              exact h2.trans h1.symm
          · rw [g.2 b hbG]
        have hA2_card : (A \ imA1).card = A2.card := by
          have h1 := Finset.card_sdiff_add_card_eq_card himA1_sub
          have h2 : A.card = A1.card + A2.card := by
            rw [hA_part, Finset.card_union_of_disjoint hA12_disj]
          omega
        have hsum_lhs : ∑ b ∈ A, (w (g.1 b)).val =
            (∑ y ∈ imA1, (w y).val) + ∑ b ∈ A2, (w (g.1 b)).val := by
          conv_lhs => rw [hA_part]
          rw [Finset.sum_union hA12_disj, Finset.sum_image (fun x _ y _ h => g.1.injective h)]
        have hsum_rhs : ∑ b ∈ A, (w b).val =
            (∑ y ∈ imA1, (w y).val) + ∑ y ∈ A \ imA1, (w y).val := by
          conv_lhs => rw [← Finset.union_sdiff_of_subset himA1_sub]
          rw [Finset.sum_union Finset.disjoint_sdiff]
        rw [hsum_lhs, hsum_rhs]
        -- Every b ∈ B has w b < w ⟨i, j₁⟩, and every a ∈ A has w ⟨i, j₁⟩ ≤ w a
        have hB_lt : ∀ b ∈ B, (w b).val < (w ⟨i, j₁⟩).val := by
          intro b hbB
          obtain ⟨hcolB, hrowB⟩ := (Finset.mem_filter.mp hbB).2
          have hle_j2 : w b ≤ w ⟨i, j₂⟩ := by
            rcases eq_or_lt_of_le hrowB with heq | hlt
            · have : b = ⟨i, j₂⟩ := by
                rcases b with ⟨i', k'⟩; dsimp only at heq hcolB
                subst heq; congr 1; exact Fin.ext (hcolB.trans hj_succ)
              rw [this]
            · exact (hcol_strict b.1 i b.2 j₂ hlt (hcolB.trans hj_succ)).le
          exact lt_of_le_of_lt hle_j2 hw_viol
        have hA_ge : ∀ a ∈ A, (w ⟨i, j₁⟩).val ≤ (w a).val := by
          intro a haA
          obtain ⟨hcolA, hrowA⟩ := (Finset.mem_filter.mp haA).2
          rcases eq_or_lt_of_le hrowA with heq | hlt
          · have : a = ⟨i, j₁⟩ := by
              rcases a with ⟨i', k'⟩; dsimp only at heq hcolA
              subst heq; congr 1; exact Fin.ext hcolA
            rw [this]
          · exact (hcol_strict i a.1 j₁ a.2 hlt hcolA.symm).le
        have hlt_A2 : ∑ b ∈ A2, (w (g.1 b)).val < A2.card * (w ⟨i, j₁⟩).val := by
          calc
            ∑ b ∈ A2, (w (g.1 b)).val < ∑ _ ∈ A2, (w ⟨i, j₁⟩).val :=
              Finset.sum_lt_sum_of_nonempty hA2_ne fun b hb => hB_lt (g.1 b) (Finset.mem_filter.mp hb).2
            _ = A2.card * (w ⟨i, j₁⟩).val := by simp
        have hge_diff : A2.card * (w ⟨i, j₁⟩).val ≤ ∑ y ∈ A \ imA1, (w y).val := by
          calc
            A2.card * (w ⟨i, j₁⟩).val = ∑ _ ∈ A \ imA1, (w ⟨i, j₁⟩).val := by
              rw [Finset.sum_const, smul_eq_mul, hA2_card]
            _ ≤ ∑ y ∈ A \ imA1, (w y).val :=
              Finset.sum_le_sum fun y hy => hA_ge y (Finset.mem_sdiff.mp hy).1
        omega
    -- Close Case 3 by applying IH to each non-identity coset representative
    rw [hw_eq]
    refine V.neg_mem (V.sum_mem fun c hc => ?_)
    have hc1 : c ≠ c₁ := (Finset.mem_erase.mp hc).1
    have hnotSAB : rep c ∉ SAB := by
      intro hmem
      apply hc1
      rw [← hrep_mk c]
      exact QuotientGroup.eq.mpr (by simpa using SAB.inv_mem hmem)
    have hmeas_lt : R (meas (w ∘ (rep c).1)) m := by
      rw [← hm]
      exact Prod.Lex.left _ _ (hdec (rep c) hnotSAB)
    have hmem := ih (meas (w ∘ (rep c).1)) hmeas_lt (w ∘ (rep c).1) rfl
    change (Equiv.Perm.sign (rep c).1 : ℤ) • (fun u => schurMap ℤ lam r u (w ∘ (rep c).1)) ∈ V
    exact V.smul_mem _ hmem

private lemma rank_schurMap_eq_card_ssyt (K : Type) [Field K] {s r : ℕ}
    (lam : Fin s → ℕ) (hlam : Antitone lam) :
    (schurMap K lam r).rank = Fintype.card (SSYT lam r) := by
  classical
  let Y := schurMap K lam r
  let colK : Word lam r → (RowCount lam r → K) := fun w => Y.mulVec (Pi.single w 1)
  have hcolK_apply : ∀ w u, colK w u = Y u w := by
    intro w u
    simp [colK]
  -- Lower bound from linear independence
  have hge : Fintype.card (SSYT lam r) ≤ Y.rank := by
    let f : SSYT lam r → LinearMap.range Y.mulVecLin :=
      fun T => ⟨colK T.1, ⟨Pi.single T.1 1, rfl⟩⟩
    have hli : LinearIndependent K f := by
      have hli0 := linearIndependent_ssyt_cols K (r := r) lam
      have hinj : Function.Injective (LinearMap.range Y.mulVecLin).subtype := Subtype.val_injective
      exact LinearIndependent.of_comp (LinearMap.range Y.mulVecLin).subtype hli0
    exact hli.fintype_card_le_finrank
  -- Upper bound from Garnir straightening over ℤ via surjective linear map from (SSYT lam r → K)
  have hle : Y.rank ≤ Fintype.card (SSYT lam r) := by
    let Φ : (SSYT lam r → K) →ₗ[K] LinearMap.range Y.mulVecLin :=
      { toFun := fun c =>
          ∑ T : SSYT lam r, c T • (⟨colK T.1, ⟨Pi.single T.1 1, rfl⟩⟩ : LinearMap.range Y.mulVecLin)
        map_add' := fun c₁ c₂ => by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun a c => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
    have hΦ_surj : Function.Surjective Φ := by
      rintro ⟨y, ⟨v, rfl⟩⟩
      have hcol_hit : ∀ w : Word lam r, ∃ c : SSYT lam r → K,
          Φ c = (⟨colK w, ⟨Pi.single w 1, rfl⟩⟩ : LinearMap.range Y.mulVecLin) := by
        intro w
        have hZ := garnir_span_int (r := r) lam hlam w
        rw [Submodule.mem_span_range_iff_exists_fun] at hZ
        obtain ⟨c, hc⟩ := hZ
        refine ⟨fun T => (c T : K), ?_⟩
        apply Subtype.ext
        funext u
        have hcu := congrFun hc u
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcu
        have hmap := congrArg (Int.castRingHom K) hcu
        simp only [map_sum, map_mul, eq_intCast] at hmap
        have hY : ∀ w' : Word lam r, ((schurMap ℤ lam r u w' : ℤ) : K) = Y u w' := fun w' =>
          congrFun (congrFun (map_schur (Int.castRingHom K) lam r) u) w'
        simp only [hY] at hmap
        simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, AddSubmonoidClass.coe_finsetSum,
          Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, hcolK_apply]
        exact hmap
      choose cw hcw using hcol_hit
      refine ⟨fun T => ∑ w : Word lam r, v w * cw w T, ?_⟩
      apply Subtype.ext
      have hv_eq : v = ∑ w : Word lam r, v w • Pi.single w (1 : K) := by
        funext w; simp [Pi.single_apply]
      have hΦ_eq : Φ (fun T => ∑ w : Word lam r, v w * cw w T) =
          ∑ w : Word lam r, v w • Φ (cw w) := by
        have hfun : (fun T : SSYT lam r => ∑ w : Word lam r, v w * cw w T) =
            ∑ w : Word lam r, v w • cw w := by
          funext T; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [hfun, map_sum]
        refine Finset.sum_congr rfl fun w _ => map_smul Φ (v w) (cw w)
      rw [hΦ_eq]
      simp_rw [hcw]
      calc
        ((∑ w : Word lam r, v w • (⟨colK w, ⟨Pi.single w 1, rfl⟩⟩ : LinearMap.range Y.mulVecLin) :
            LinearMap.range Y.mulVecLin) : RowCount lam r → K)
            = ∑ w : Word lam r, v w • colK w := by
              simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
        _ = Y.mulVecLin (∑ w : Word lam r, v w • Pi.single w 1) := by
              simp only [colK, map_sum, map_smul]; rfl
        _ = Y.mulVecLin v := by rw [← hv_eq]
    have hfin := LinearMap.finrank_le_finrank_of_surjective hΦ_surj
    change Module.finrank K (LinearMap.range Y.mulVecLin) ≤ Fintype.card (SSYT lam r)
    simpa [Module.finrank_pi] using hfin
  exact le_antisymm hle hge

/-! ### Part 2: Hook-content formula for `Fintype.card (SSYT lam r)` -/

private lemma sum_range_choose_eq (N d : ℕ) :
    ∑ k ∈ Finset.range N, Nat.choose k d = Nat.choose N (d + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]
    ring

private lemma sum_Ico_choose_int {a b : ℕ} (hab : a ≤ b) (d : ℕ) :
    ∑ k ∈ Finset.Ico a b, (Nat.choose k d : ℤ) =
      (Nat.choose b (d + 1) : ℤ) - (Nat.choose a (d + 1) : ℤ) := by
  have hnat : (∑ k ∈ Finset.range a, Nat.choose k d) + (∑ k ∈ Finset.Ico a b, Nat.choose k d) =
      ∑ k ∈ Finset.range b, Nat.choose k d := by
    rw [← Finset.sum_union]
    · congr 1
      ext k
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    · exact Finset.disjoint_left.mpr fun k h1 h2 => by
        have := Finset.mem_range.mp h1
        have := (Finset.mem_Ico.mp h2).1
        omega
  rw [sum_range_choose_eq a d, sum_range_choose_eq b d] at hnat
  have hint : (Nat.choose a (d + 1) : ℤ) + ∑ k ∈ Finset.Ico a b, (Nat.choose k d : ℤ) =
      (Nat.choose b (d + 1) : ℤ) := by
    exact_mod_cast hnat
  linarith

private def binomMat (r : ℕ) (μ : Fin r → ℕ) : Matrix (Fin r) (Fin r) ℤ :=
  fun a b => (Nat.choose (μ a) b.val : ℤ)

private def signedBinomDet (r : ℕ) (μ : Fin r → ℕ) : ℤ :=
  ((-1 : ℤ) ^ (r * (r - 1) / 2)) * (binomMat r μ).det

private lemma signedBinomDet_branching (r : ℕ) (μ : Fin (r + 1) → ℕ)
    (hμ : ∀ i : Fin r, μ i.succ ≤ μ i.castSucc) :
    ∑ η ∈ Fintype.piFinset (fun i : Fin r => Finset.Ico (μ i.succ) (μ i.castSucc)),
      signedBinomDet r η = signedBinomDet (r + 1) μ := by
  classical
  -- Step 1: Row-multilinearity of det over the product finset
  let S : Finset (Fin r → ℕ) :=
    Fintype.piFinset (fun i : Fin r => Finset.Ico (μ i.succ) (μ i.castSucc))
  let D : Matrix (Fin r) (Fin r) ℤ :=
    fun a b => (Nat.choose (μ a.castSucc) (b.val + 1) : ℤ) - (Nat.choose (μ a.succ) (b.val + 1) : ℤ)
  have hsum_det : ∑ η ∈ S, (binomMat r η).det = D.det := by
    simp only [Matrix.det_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.smul_sum]
    congr 1
    calc
      ∑ η ∈ S, ∏ i : Fin r, binomMat r η (σ i) i
          = ∑ η ∈ S, ∏ a : Fin r, binomMat r η a (σ.symm a) := by
            refine Finset.sum_congr rfl fun η _ => ?_
            rw [← Equiv.prod_comp σ.symm (fun i => binomMat r η (σ i) i)]
            refine Finset.prod_congr rfl fun a _ => by simp
      _ = ∏ a : Fin r, ∑ k ∈ Finset.Ico (μ a.succ) (μ a.castSucc), (Nat.choose k (σ.symm a).val : ℤ) := by
            symm
            exact Finset.prod_univ_sum (fun a => Finset.Ico (μ a.succ) (μ a.castSucc))
              (fun a k => (Nat.choose k (σ.symm a).val : ℤ))
      _ = ∏ a : Fin r, D a (σ.symm a) := by
            refine Finset.prod_congr rfl fun a _ => sum_Ico_choose_int (hμ a) (σ.symm a).val
      _ = ∏ i : Fin r, D (σ i) i := by
            rw [← Equiv.prod_comp σ (fun a => D a (σ.symm a))]
            refine Finset.prod_congr rfl fun i _ => by simp
  -- Step 2: Upper-bidiagonal row reduction on binomMat (r + 1) μ
  let U : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
    fun a b => if a = b then 1 else if a.val + 1 = b.val then -1 else 0
  have hU_tri : U.BlockTriangular id := by
    intro a b hab
    have hne : a ≠ b := ne_of_gt hab
    have hne1 : a.val + 1 ≠ b.val := by
      have : b.val < a.val := hab
      omega
    simp [U, hne, hne1]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    simp [U]
  let M := U * binomMat (r + 1) μ
  have hM_castSucc : ∀ (a : Fin r) (j : Fin (r + 1)),
      M a.castSucc j = binomMat (r + 1) μ a.castSucc j - binomMat (r + 1) μ a.succ j := by
    intro a j
    change ∑ x : Fin (r + 1), U a.castSucc x * binomMat (r + 1) μ x j = _
    have hne : a.castSucc ≠ a.succ := by
      intro h; have := congrArg Fin.val h; simp at this
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a.castSucc),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ a.succ⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase a.castSucc).erase a.succ,
        U a.castSucc x * binomMat (r + 1) μ x j = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx1 : x ≠ a.succ := (Finset.mem_erase.mp hx).1
      have hx0 : x ≠ a.castSucc := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have hval : a.val + 1 ≠ x.val := fun h => hx1 (Fin.ext (by simpa using h.symm))
      simp [U, Ne.symm hx0, hval]
    rw [hrest, add_zero]
    simp [U, hne]
    ring
  have hM_last : ∀ j : Fin (r + 1), M (Fin.last r) j = binomMat (r + 1) μ (Fin.last r) j := by
    intro j
    change ∑ x : Fin (r + 1), U (Fin.last r) x * binomMat (r + 1) μ x j = _
    rw [Finset.sum_eq_single (Fin.last r)]
    · simp [U]
    · intro x _ hx
      have hne : Fin.last r ≠ x := hx.symm
      have hval : r + 1 ≠ x.val := by
        have := x.isLt; omega
      simp [U, hne, hval]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hM_det : M.det = (-1 : ℤ) ^ r * D.det := by
    rw [Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single (Fin.last r)]
    · have h0 : M (Fin.last r) 0 = 1 := by simp [hM_last, binomMat]
      have hsub : M.submatrix (Fin.last r).succAbove Fin.succ = D := by
        ext a b
        simp only [Matrix.submatrix_apply, Fin.succAbove_last, hM_castSucc, binomMat, D,
          Fin.val_succ]
      rw [h0, hsub, Fin.val_last, mul_one]
    · intro a _ ha
      obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.mpr ha
      have h0 : M a'.castSucc 0 = 0 := by
        simp [hM_castSucc, binomMat]
      simp [h0]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdet_eq : (binomMat (r + 1) μ).det = (-1 : ℤ) ^ r * D.det := by
    calc
      (binomMat (r + 1) μ).det = U.det * (binomMat (r + 1) μ).det := by rw [hU_det, one_mul]
      _ = M.det := (Matrix.det_mul U (binomMat (r + 1) μ)).symm
      _ = (-1 : ℤ) ^ r * D.det := hM_det
  have hexp : (r + 1) * r / 2 = r * (r - 1) / 2 + r := by
    cases r with
    | zero => simp
    | succ k =>
      have h1 : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
      rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      simp only [Nat.add_sub_cancel]
  have hsign : (-1 : ℤ) ^ ((r + 1) * r / 2) * (-1 : ℤ) ^ r = (-1 : ℤ) ^ (r * (r - 1) / 2) := by
    rw [hexp, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    ∑ η ∈ S, signedBinomDet r η
        = (-1 : ℤ) ^ (r * (r - 1) / 2) * ∑ η ∈ S, (binomMat r η).det := by
          simp only [signedBinomDet, Finset.mul_sum]
    _ = (-1 : ℤ) ^ (r * (r - 1) / 2) * D.det := by rw [hsum_det]
    _ = (-1 : ℤ) ^ ((r + 1) * r / 2) * ((-1 : ℤ) ^ r * D.det) := by
          rw [← mul_assoc, hsign]
    _ = signedBinomDet (r + 1) μ := by
          simp only [signedBinomDet, Nat.add_sub_cancel, hdet_eq]

private lemma ssyt_heq_of_eq {s r : ℕ} {ν₁ ν₂ : Fin s → ℕ} (hν : ν₁ = ν₂)
    (T₁ : SSYT ν₁ r) (T₂ : SSYT ν₂ r)
    (hval : ∀ (i : Fin s) (j₁ : Fin (ν₁ i)) (j₂ : Fin (ν₂ i)), j₁.val = j₂.val → T₁.1 ⟨i, j₁⟩ = T₂.1 ⟨i, j₂⟩) :
    HEq T₁ T₂ := by
  subst hν
  rw [heq_eq_eq]
  apply Subtype.ext
  funext ⟨i, j⟩
  exact hval i j j rfl

private lemma card_ssyt_eq_signedBinomDet :
    ∀ (r : ℕ), 0 < r → ∀ (lam : Fin r → ℕ), Antitone lam →
      (Fintype.card (SSYT lam r) : ℤ) =
        signedBinomDet r (fun i : Fin r => lam i + r - 1 - i.val) := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ r ih =>
    intro _ lam hlam
    cases r with
    | zero =>
      -- Base case r = 1
      have : Unique (SSYT lam 1) :=
        { default := ⟨fun _ => 0, ⟨fun _ _ _ _ => le_rfl, fun i₁ i₂ _ _ hlt _ => by omega⟩⟩
          uniq := fun ⟨w, _⟩ => Subtype.ext (funext fun b => Fin.eq_zero (w b)) }
      simp [Fintype.card_unique, signedBinomDet, binomMat]
    | succ m =>
      classical
      let r' := m + 1
      have hr' : 0 < r' := Nat.succ_pos m
      let μ : Fin (r' + 1) → ℕ := fun i => lam i + r' - i.val
      have hμ_strict : ∀ i : Fin r', μ i.succ < μ i.castSucc := by
        intro i
        have hle : lam i.succ ≤ lam i.castSucc := hlam (Fin.castSucc_lt_succ (i := i)).le
        have hi : i.val < r' := i.isLt
        dsimp only [μ]
        simp only [Fin.val_succ, Fin.val_castSucc]
        omega
      let S_η : Finset (Fin r' → ℕ) :=
        Fintype.piFinset (fun i : Fin r' => Finset.Ico (μ i.succ) (μ i.castSucc))
      let ν_of : (Fin r' → ℕ) → Fin r' → ℕ := fun η i => η i + i.val - m
      have hν_props : ∀ η ∈ S_η,
          (∀ i : Fin r', lam i.succ ≤ ν_of η i ∧ ν_of η i ≤ lam i.castSucc) ∧
          Antitone (ν_of η) ∧
          (fun i : Fin r' => ν_of η i + r' - 1 - i.val) = η := by
        intro η hη
        have hmem := Fintype.mem_piFinset.mp hη
        have hbd : ∀ i : Fin r', lam i.succ ≤ ν_of η i ∧ ν_of η i ≤ lam i.castSucc := by
          intro i
          obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp (hmem i)
          have hi : i.val ≤ m := Nat.lt_succ_iff.mp i.isLt
          dsimp only [μ, ν_of, r'] at hlo hhi ⊢
          simp only [Fin.val_succ, Fin.val_castSucc] at hlo hhi
          omega
        refine ⟨hbd, ?_, ?_⟩
        · intro i₁ i₂ hle
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact le_rfl
          · have h1 : ν_of η i₂ ≤ lam i₂.castSucc := (hbd i₂).2
            have h2 : lam i₂.castSucc ≤ lam i₁.succ :=
              hlam (show i₁.succ ≤ i₂.castSucc from Nat.succ_le_of_lt hlt)
            have h3 : lam i₁.succ ≤ ν_of η i₁ := (hbd i₁).1
            exact h1.trans (h2.trans h3)
        · funext i
          obtain ⟨hlo, _⟩ := Finset.mem_Ico.mp (hmem i)
          have hi : i.val ≤ m := Nat.lt_succ_iff.mp i.isLt
          dsimp only [μ, ν_of, r'] at hlo ⊢
          simp only [Fin.val_succ] at hlo
          omega
      -- Bijection between SSYT lam (r' + 1) and Σ η : S_η, SSYT (ν_of η) r'
      have hlast_eq : ∀ (T : SSYT lam (r' + 1)) (j : Fin (lam (Fin.last r'))),
          (T.1 ⟨Fin.last r', j⟩).val = r' := by
        intro T j
        have hge : ∀ k : Fin (r' + 1), k.val ≤ (T.1 ⟨k, ⟨j.val, lt_of_lt_of_le j.isLt (hlam (Fin.le_last k))⟩⟩).val := by
          intro k
          induction k using Fin.induction with
          | zero => simp
          | succ k ihk =>
            have hlt := T.2.2 k.castSucc k.succ
              ⟨j.val, lt_of_lt_of_le j.isLt (hlam (Fin.le_last k.castSucc))⟩
              ⟨j.val, lt_of_lt_of_le j.isLt (hlam (Fin.le_last k.succ))⟩
              (Fin.castSucc_lt_succ (i := k)) rfl
            have hlt' : (T.1 ⟨k.castSucc, ⟨j.val, lt_of_lt_of_le j.isLt (hlam (Fin.le_last k.castSucc))⟩⟩).val <
                (T.1 ⟨k.succ, ⟨j.val, lt_of_lt_of_le j.isLt (hlam (Fin.le_last k.succ))⟩⟩).val := hlt
            simp only [Fin.val_succ, Fin.val_castSucc] at ihk ⊢
            omega
        have h1 := hge (Fin.last r')
        have hbox : (⟨Fin.last r', ⟨j.val, lt_of_lt_of_le j.isLt (hlam (Fin.le_last (Fin.last r')))⟩⟩ : Box lam) =
            ⟨Fin.last r', j⟩ := rfl
        rw [hbox] at h1
        have h2 := (T.1 ⟨Fin.last r', j⟩).isLt
        simp only [Fin.val_last] at h1
        omega
      let toEta : SSYT lam (r' + 1) → Fin r' → ℕ := fun T i =>
        (Finset.univ.filter (fun j : Fin (lam i.castSucc) => (T.1 ⟨i.castSucc, j⟩).val < r')).card + m - i.val
      have htoEta_mem : ∀ T : SSYT lam (r' + 1), toEta T ∈ S_η := by
        intro T
        rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_Ico]
        have hi : i.val ≤ m := Nat.lt_succ_iff.mp i.isLt
        let cnt := (Finset.univ.filter (fun j : Fin (lam i.castSucc) => (T.1 ⟨i.castSucc, j⟩).val < r')).card
        have hcnt_le : cnt ≤ lam i.castSucc := by
          simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (lam i.castSucc))) _
        have hcnt_ge : lam i.succ ≤ cnt := by
          have hsub : (Finset.univ.filter (fun j : Fin (lam i.castSucc) => j.val < lam i.succ)) ⊆
              Finset.univ.filter (fun j : Fin (lam i.castSucc) => (T.1 ⟨i.castSucc, j⟩).val < r') := by
            intro j hj
            have hjlt : j.val < lam i.succ := (Finset.mem_filter.mp hj).2
            have hstrict := T.2.2 i.castSucc i.succ j ⟨j.val, hjlt⟩ (Fin.castSucc_lt_succ (i := i)) rfl
            have hlt_r' : (T.1 ⟨i.castSucc, j⟩).val < r' := by
              have h1 : (T.1 ⟨i.castSucc, j⟩).val < (T.1 ⟨i.succ, ⟨j.val, hjlt⟩⟩).val := hstrict
              have h2 := (T.1 ⟨i.succ, ⟨j.val, hjlt⟩⟩).isLt
              omega
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_r'⟩
          have hcard_left : (Finset.univ.filter (fun j : Fin (lam i.castSucc) => j.val < lam i.succ)).card =
              lam i.succ := by
            have hbij : (Finset.univ.filter (fun j : Fin (lam i.castSucc) => j.val < lam i.succ)).card =
                (Finset.range (lam i.succ)).card := by
              refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
              · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
              · intro j₁ _ j₂ _ h; exact Fin.ext h
              · intro k hk
                have hk' : k < lam i.succ := Finset.mem_range.mp hk
                exact ⟨⟨k, lt_of_lt_of_le hk' (hlam (Fin.castSucc_lt_succ (i := i)).le)⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩
            rw [hbij, Finset.card_range]
          calc
            lam i.succ = (Finset.univ.filter (fun j : Fin (lam i.castSucc) => j.val < lam i.succ)).card :=
              hcard_left.symm
            _ ≤ cnt := Finset.card_le_card hsub
        dsimp only [toEta, μ, r']
        simp only [Fin.val_succ, Fin.val_castSucc]
        change lam i.succ + (m + 1) - (i.val + 1) ≤ cnt + m - i.val ∧
          cnt + m - i.val < lam i.castSucc + (m + 1) - i.val
        omega
      have hprefix_lt : ∀ (T : SSYT lam (r' + 1)) (i : Fin r') (j : Fin (lam i.castSucc)),
          (T.1 ⟨i.castSucc, j⟩).val < r' ↔ j.val < ν_of (toEta T) i := by
        intro T i j
        have hi : i.val ≤ m := Nat.lt_succ_iff.mp i.isLt
        have hν_eq : ν_of (toEta T) i =
            (Finset.univ.filter (fun k : Fin (lam i.castSucc) => (T.1 ⟨i.castSucc, k⟩).val < r')).card := by
          dsimp only [ν_of, toEta]
          omega
        rw [hν_eq]
        constructor
        · intro hlt
          have hsub : Finset.univ.filter (fun k : Fin (lam i.castSucc) => k ≤ j) ⊆
              Finset.univ.filter (fun k : Fin (lam i.castSucc) => (T.1 ⟨i.castSucc, k⟩).val < r') := by
            intro k hk
            have hle : (T.1 ⟨i.castSucc, k⟩).val ≤ (T.1 ⟨i.castSucc, j⟩).val :=
              T.2.1 i.castSucc k j (Finset.mem_filter.mp hk).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt hle hlt⟩
          have hc : (Finset.univ.filter (fun k : Fin (lam i.castSucc) => k ≤ j)).card = j.val + 1 := by
            have hbij : (Finset.univ.filter (fun k : Fin (lam i.castSucc) => k ≤ j)).card =
                (Finset.range (j.val + 1)).card := by
              refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
              · intro k hk; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2)
              · intro k₁ _ k₂ _ h; exact Fin.ext h
              · intro t ht
                have ht' : t ≤ j.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
                exact ⟨⟨t, lt_of_le_of_lt ht' j.isLt⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'⟩, rfl⟩
            rw [hbij, Finset.card_range]
          have := Finset.card_le_card hsub
          omega
        · intro hlt
          by_contra hge
          have hsub : Finset.univ.filter (fun k : Fin (lam i.castSucc) => (T.1 ⟨i.castSucc, k⟩).val < r') ⊆
              Finset.univ.filter (fun k : Fin (lam i.castSucc) => k < j) := by
            intro k hk
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            by_contra hkj
            have hle : (T.1 ⟨i.castSucc, j⟩).val ≤ (T.1 ⟨i.castSucc, k⟩).val :=
              T.2.1 i.castSucc j k (le_of_not_gt hkj)
            have hklt := (Finset.mem_filter.mp hk).2
            omega
          have hc : (Finset.univ.filter (fun k : Fin (lam i.castSucc) => k < j)).card = j.val := by
            have hbij : (Finset.univ.filter (fun k : Fin (lam i.castSucc) => k < j)).card =
                (Finset.range j.val).card := by
              refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
              · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
              · intro k₁ _ k₂ _ h; exact Fin.ext h
              · intro t ht
                have ht' : t < j.val := Finset.mem_range.mp ht
                exact ⟨⟨t, lt_trans ht' j.isLt⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'⟩, rfl⟩
            rw [hbij, Finset.card_range]
          have := Finset.card_le_card hsub
          omega
      let mkSSYT : ∀ (η : Fin r' → ℕ), η ∈ S_η → SSYT (ν_of η) r' → SSYT lam (r' + 1) :=
        fun η hη T' =>
          let w : Word lam (r' + 1) := fun ⟨i, j⟩ =>
            if hi : i.val < r' then
              let i' : Fin r' := ⟨i.val, hi⟩
              if hj : j.val < ν_of η i' then
                Fin.castSucc (T'.1 ⟨i', ⟨j.val, hj⟩⟩)
              else Fin.last r'
            else Fin.last r'
          have hw_ssyt : IsSSYT w := by
            constructor
            · intro i j₁ j₂ hj
              dsimp only [w]
              by_cases hi : i.val < r'
              · rw [dif_pos hi, dif_pos hi]
                by_cases hj1 : j₁.val < ν_of η ⟨i.val, hi⟩
                · rw [dif_pos hj1]
                  by_cases hj2 : j₂.val < ν_of η ⟨i.val, hi⟩
                  · rw [dif_pos hj2]
                    exact T'.2.1 ⟨i.val, hi⟩ ⟨j₁.val, hj1⟩ ⟨j₂.val, hj2⟩ hj
                  · rw [dif_neg hj2]
                    exact Fin.le_last _
                · rw [dif_neg hj1, dif_neg (by omega : ¬ j₂.val < ν_of η ⟨i.val, hi⟩)]
              · rw [dif_neg hi, dif_neg hi]
            · intro i₁ i₂ j₁ j₂ hi hj
              have hi1 : i₁.val < r' := by
                have h2 := i₂.isLt
                have h12 : i₁.val < i₂.val := hi
                omega
              let i₁' : Fin r' := ⟨i₁.val, hi1⟩
              have hj1 : j₁.val < ν_of η i₁' := by
                have hle1 : i₁'.succ ≤ i₂ := Nat.succ_le_of_lt hi
                have hlam_le : lam i₂ ≤ lam i₁'.succ := hlam hle1
                have hν_ge : lam i₁'.succ ≤ ν_of η i₁' := ((hν_props η hη).1 i₁').1
                have hj2 := j₂.isLt
                omega
              dsimp only [w]
              rw [dif_pos hi1, dif_pos hj1]
              by_cases hi2 : i₂.val < r'
              · rw [dif_pos hi2]
                by_cases hj2 : j₂.val < ν_of η ⟨i₂.val, hi2⟩
                · rw [dif_pos hj2]
                  exact T'.2.2 i₁' ⟨i₂.val, hi2⟩ ⟨j₁.val, hj1⟩ ⟨j₂.val, hj2⟩ hi hj
                · rw [dif_neg hj2]
                  exact Fin.castSucc_lt_last _
              · rw [dif_neg hi2]
                exact Fin.castSucc_lt_last _
          ⟨w, hw_ssyt⟩
      let e : SSYT lam (r' + 1) ≃ Σ η : {η // η ∈ S_η}, SSYT (ν_of η.1) r' :=
        { toFun := fun T =>
            let η : {η // η ∈ S_η} := ⟨toEta T, htoEta_mem T⟩
            have hle : ∀ i : Fin r', ν_of η.1 i ≤ lam i.castSucc := fun i => (hν_props η.1 η.2).1 i |>.2
            let w' : Word (ν_of η.1) r' := fun ⟨i, j⟩ =>
              ⟨(T.1 ⟨i.castSucc, ⟨j.val, lt_of_lt_of_le j.isLt (hle i)⟩⟩).val,
                (hprefix_lt T i ⟨j.val, lt_of_lt_of_le j.isLt (hle i)⟩).mpr j.isLt⟩
            ⟨η, ⟨w',
              ⟨fun i j₁ j₂ hj => T.2.1 i.castSucc ⟨j₁.val, lt_of_lt_of_le j₁.isLt (hle i)⟩
                ⟨j₂.val, lt_of_lt_of_le j₂.isLt (hle i)⟩ hj,
               fun i₁ i₂ j₁ j₂ hi hj => T.2.2 i₁.castSucc i₂.castSucc
                ⟨j₁.val, lt_of_lt_of_le j₁.isLt (hle i₁)⟩
                ⟨j₂.val, lt_of_lt_of_le j₂.isLt (hle i₂)⟩ hi hj⟩⟩⟩
          invFun := fun ⟨⟨η, hη⟩, T'⟩ => mkSSYT η hη T'
          left_inv := fun T => by
            apply Subtype.ext
            funext ⟨i, j⟩
            dsimp only [mkSSYT]
            by_cases hi : i.val < r'
            · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr
                (show i ≠ Fin.last r' from fun h => by subst h; simp at hi)
              rw [dif_pos hi]
              have hi_eq : (⟨i'.castSucc.val, hi⟩ : Fin r') = i' := Fin.ext rfl
              by_cases hj : j.val < ν_of (toEta T) ⟨i'.castSucc.val, hi⟩
              · rw [dif_pos hj]
                apply Fin.ext
                simp only [Fin.val_castSucc]
                congr 2
              · rw [dif_neg hj]
                have hj' : ¬ j.val < ν_of (toEta T) i' := by simpa [hi_eq] using hj
                have hnotlt : ¬ (T.1 ⟨i'.castSucc, j⟩).val < r' :=
                  fun h => hj' ((hprefix_lt T i' j).mp h)
                have hlt_top := (T.1 ⟨i'.castSucc, j⟩).isLt
                apply Fin.ext
                simp only [Fin.val_last]
                omega
            · rw [dif_neg hi]
              have hi_last : i = Fin.last r' := Fin.ext (by have := i.isLt; simp; omega)
              subst hi_last
              exact Fin.ext (hlast_eq T j).symm
          right_inv := fun ⟨⟨η, hη⟩, T'⟩ => by
            have hη_eq : toEta (mkSSYT η hη T') = η := by
              funext i
              have hν_le : ν_of η i ≤ lam i.castSucc := ((hν_props η hη).1 i).2
              have hfilt : (Finset.univ.filter (fun j : Fin (lam i.castSucc) =>
                  ((mkSSYT η hη T').1 ⟨i.castSucc, j⟩).val < r')).card = ν_of η i := by
                have hset : Finset.univ.filter (fun j : Fin (lam i.castSucc) =>
                    ((mkSSYT η hη T').1 ⟨i.castSucc, j⟩).val < r') =
                    Finset.univ.filter (fun j : Fin (lam i.castSucc) => j.val < ν_of η i) := by
                  ext j
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkSSYT]
                  have hi' : i.castSucc.val < r' := i.isLt
                  rw [dif_pos hi']
                  have heq_i : (⟨i.castSucc.val, hi'⟩ : Fin r') = i := Fin.ext rfl
                  by_cases hj : j.val < ν_of η i
                  · have hj' : j.val < ν_of η ⟨i.castSucc.val, hi'⟩ := by simpa [heq_i] using hj
                    rw [dif_pos hj']
                    simp [hj]
                  · have hj' : ¬ j.val < ν_of η ⟨i.castSucc.val, hi'⟩ := by simpa [heq_i] using hj
                    rw [dif_neg hj']
                    simp [hj]
                rw [hset]
                have hbij : (Finset.univ.filter (fun j : Fin (lam i.castSucc) => j.val < ν_of η i)).card =
                    (Finset.range (ν_of η i)).card := by
                  refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
                  · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
                  · intro j₁ _ j₂ _ h; exact Fin.ext h
                  · intro k hk
                    have hk' : k < ν_of η i := Finset.mem_range.mp hk
                    exact ⟨⟨k, lt_of_lt_of_le hk' hν_le⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩
                rw [hbij, Finset.card_range]
              dsimp only [toEta]
              rw [hfilt]
              have hback := congrFun (hν_props η hη).2.2 i
              have hi_le : i.val ≤ m := Nat.lt_succ_iff.mp i.isLt
              dsimp only [r'] at hback
              omega
            refine Sigma.ext (Subtype.ext hη_eq) ?_
            refine ssyt_heq_of_eq (congrArg ν_of hη_eq) _ T' fun i j₁ j₂ hj => ?_
            apply Fin.ext
            dsimp only [mkSSYT]
            have hi' : i.castSucc.val < r' := i.isLt
            rw [dif_pos hi']
            have hj' : j₁.val < ν_of η ⟨i.castSucc.val, hi'⟩ := hj ▸ j₂.isLt
            rw [dif_pos hj']
            simp only [Fin.val_castSucc]
            have hbox : (⟨⟨i.castSucc.val, hi'⟩, ⟨j₁.val, hj'⟩⟩ : Box (ν_of η)) = ⟨i, j₂⟩ :=
              Sigma.ext (Fin.ext rfl) (heq_of_eq (Fin.ext hj))
            exact congrArg (fun b => (T'.1 b).val) hbox }
      have hcard_eq : (Fintype.card (SSYT lam (r' + 1)) : ℤ) =
          ∑ η ∈ S_η, (Fintype.card (SSYT (ν_of η) r') : ℤ) := by
        rw [Fintype.card_congr e, Fintype.card_sigma, Nat.cast_sum]
        rw [← Finset.sum_coe_sort S_η (fun η => (Fintype.card (SSYT (ν_of η) r') : ℤ))]
      rw [hcard_eq]
      calc
        ∑ η ∈ S_η, (Fintype.card (SSYT (ν_of η) r') : ℤ)
            = ∑ η ∈ S_η, signedBinomDet r' η := by
              refine Finset.sum_congr rfl fun η hη => ?_
              rw [ih hr' (ν_of η) (hν_props η hη).2.1, (hν_props η hη).2.2]
        _ = signedBinomDet (r' + 1) μ :=
              signedBinomDet_branching r' μ (fun i => (hμ_strict i).le)

/-! ### Vandermonde evaluation of `signedBinomDet` and hook-length bijection -/

private def descPoly (k : ℕ) : Polynomial ℚ :=
  ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (j : ℚ))

private lemma descPoly_monic (k : ℕ) : (descPoly k).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (j : ℚ)

private lemma descPoly_natDegree (k : ℕ) : (descPoly k).natDegree = k := by
  induction k with
  | zero => simp [descPoly]
  | succ k ih =>
    have hsplit : descPoly (k + 1) = descPoly k * (Polynomial.X - Polynomial.C (k : ℚ)) := by
      unfold descPoly
      exact Finset.prod_range_succ _ k
    rw [hsplit, Polynomial.natDegree_mul (descPoly_monic k).ne_zero
      (Polynomial.monic_X_sub_C (k : ℚ)).ne_zero, ih, Polynomial.natDegree_X_sub_C]

private lemma descPoly_eval_nat (n k : ℕ) :
    (descPoly k).eval (n : ℚ) = (Nat.descFactorial n k : ℚ) := by
  induction k with
  | zero => simp [descPoly]
  | succ k ih =>
    unfold descPoly at ih ⊢
    rw [Finset.prod_range_succ, Polynomial.eval_mul, ih, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Nat.descFactorial_succ]
    by_cases hkn : k ≤ n
    · rw [Nat.cast_mul, Nat.cast_sub hkn, mul_comm]
    · have hgt : n < k := lt_of_not_ge hkn
      have hz : Nat.descFactorial n k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hgt
      rw [hz]
      simp

private lemma sum_card_Ioi (r : ℕ) :
    ∑ i : Fin r, (Finset.Ioi i).card = r * (r - 1) / 2 := by
  have h1 : ∀ n : ℕ, ∀ i : Fin n, (Finset.Ioi i).card = n - 1 - i.val := by
    intro n i
    have hbij : (Finset.Ioi i).card = (Finset.Ioo i.val n).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj
        have hlt : i < j := Finset.mem_Ioi.mp hj
        exact Finset.mem_Ioo.mpr ⟨hlt, j.isLt⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro k hk
        obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hk
        exact ⟨⟨k, h2⟩, Finset.mem_Ioi.mpr h1, rfl⟩
    rw [hbij, Nat.card_Ioo]
    omega
  simp_rw [h1]
  clear h1
  induction r with
  | zero => simp
  | succ r ihr =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ]
    have hshift : ∀ i : Fin r, r - (i.val + 1) = r - 1 - i.val := fun i => by omega
    simp_rw [hshift]
    rw [ihr]
    cases r with
    | zero => simp
    | succ k =>
      have h2 : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
      rw [h2, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      simp only [Nat.add_sub_cancel]
      omega

private lemma signedBinomDet_mul_fact (r : ℕ) (μ : Fin r → ℕ) :
    (∏ b : Fin r, (b.val.factorial : ℚ)) * (signedBinomDet r μ : ℚ) =
      ∏ i : Fin r, ∏ j ∈ Finset.Ioi i, ((μ i : ℚ) - (μ j : ℚ)) := by
  -- Factor b! out of column b of binomMat
  let B : Matrix (Fin r) (Fin r) ℚ := fun a b => (Nat.choose (μ a) b.val : ℚ)
  let D : Matrix (Fin r) (Fin r) ℚ := fun a b => (Nat.descFactorial (μ a) b.val : ℚ)
  let diagF : Matrix (Fin r) (Fin r) ℚ := Matrix.diagonal (fun b : Fin r => (b.val.factorial : ℚ))
  have hBD : B * diagF = D := by
    ext a b
    change ∑ x : Fin r, B a x * diagF x b = D a b
    simp only [B, diagF, Matrix.diagonal_apply, D, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ b]
    simp only [Finset.mem_univ, ite_true]
    have hnat : Nat.choose (μ a) b.val * b.val.factorial = Nat.descFactorial (μ a) b.val := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact_mod_cast hnat
  have hD_det : D.det = (∏ b : Fin r, (b.val.factorial : ℚ)) * ((binomMat r μ).det : ℚ) := by
    have hmap : B = (binomMat r μ).map (Int.castRingHom ℚ) := by
      ext a b; simp [B, binomMat]
    have hdetB : B.det = ((binomMat r μ).det : ℚ) := by
      rw [hmap]
      exact ((Int.castRingHom ℚ).map_det (binomMat r μ)).symm
    rw [← hBD, Matrix.det_mul, Matrix.det_diagonal, hdetB, mul_comm]
  -- Express D = vandermonde (μ) * T with T upper triangular and 1s on diagonal
  let V : Matrix (Fin r) (Fin r) ℚ := Matrix.vandermonde (fun a => (μ a : ℚ))
  let T : Matrix (Fin r) (Fin r) ℚ := fun j k => (descPoly k.val).coeff j.val
  have hVT : V * T = D := by
    ext a k
    change ∑ j : Fin r, V a j * T j k = D a k
    simp only [V, Matrix.vandermonde_apply, T, D]
    rw [← descPoly_eval_nat (μ a) k.val, Polynomial.eval_eq_sum_range' (n := r)
      (by rw [descPoly_natDegree]; exact k.isLt)]
    rw [← Fin.sum_univ_eq_sum_range (fun j => (descPoly k.val).coeff j * (μ a : ℚ) ^ j)]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hT_tri : T.BlockTriangular id := by
    intro j k hjk
    dsimp only [T]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [descPoly_natDegree]; exact hjk)
  have hT_det : T.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hT_tri]
    refine Finset.prod_eq_one fun k _ => ?_
    change (descPoly k.val).coeff k.val = 1
    have hmon := (descPoly_monic k.val).leadingCoeff
    rwa [Polynomial.leadingCoeff, descPoly_natDegree] at hmon
  have hD_vand : D.det = ∏ i : Fin r, ∏ j ∈ Finset.Ioi i, ((μ j : ℚ) - (μ i : ℚ)) := by
    rw [← hVT, Matrix.det_mul, hT_det, mul_one, Matrix.det_vandermonde]
  have hflip : (-1 : ℚ) ^ (r * (r - 1) / 2) *
      ∏ i : Fin r, ∏ j ∈ Finset.Ioi i, ((μ j : ℚ) - (μ i : ℚ)) =
      ∏ i : Fin r, ∏ j ∈ Finset.Ioi i, ((μ i : ℚ) - (μ j : ℚ)) := by
    rw [← sum_card_Ioi r, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_const (-1 : ℚ), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => by ring
  calc
    (∏ b : Fin r, (b.val.factorial : ℚ)) * (signedBinomDet r μ : ℚ)
        = (-1 : ℚ) ^ (r * (r - 1) / 2) *
            ((∏ b : Fin r, (b.val.factorial : ℚ)) * ((binomMat r μ).det : ℚ)) := by
          simp only [signedBinomDet, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
          ring
    _ = (-1 : ℚ) ^ (r * (r - 1) / 2) * D.det := by rw [← hD_det]
    _ = (-1 : ℚ) ^ (r * (r - 1) / 2) *
          ∏ i : Fin r, ∏ j ∈ Finset.Ioi i, ((μ j : ℚ) - (μ i : ℚ)) := by rw [hD_vand]
    _ = ∏ i : Fin r, ∏ j ∈ Finset.Ioi i, ((μ i : ℚ) - (μ j : ℚ)) := hflip

private lemma prod_Icc_one_eq_factorial (m : ℕ) :
    ∏ x ∈ Finset.Icc 1 m, x = m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hset : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hset, Finset.prod_insert (by simp), ih, Nat.factorial_succ]

private lemma row_hook_mul_diff_eq_factorial {r : ℕ} (lam : Fin r → ℕ) (hlam : Antitone lam)
    (i : Fin r) :
    let μ := fun k : Fin r => lam k + r - 1 - k.val
    (∏ j : Fin (lam i), hook lam ⟨i, j⟩) * (∏ k ∈ Finset.Ioi i, (μ i - μ k)) = (μ i).factorial := by
  classical
  intro μ
  have hμ_val : ∀ k : Fin r, μ k + k.val + 1 = lam k + r := fun k => by
    have hk := k.isLt; dsimp only [μ]; omega
  -- For each j < lam i, let lastRow j be the largest row m ≥ i with j < lam m
  have hlast_ex : ∀ j : Fin (lam i), (Finset.univ.filter (fun m : Fin r => i ≤ m ∧ j.val < lam m)).Nonempty :=
    fun j => ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, j.isLt⟩⟩
  let lastRow : Fin (lam i) → Fin r := fun j =>
    (Finset.univ.filter (fun m : Fin r => i ≤ m ∧ j.val < lam m)).max' (hlast_ex j)
  have hlast_mem : ∀ j : Fin (lam i), i ≤ lastRow j ∧ j.val < lam (lastRow j) := fun j =>
    (Finset.mem_filter.mp (Finset.max'_mem _ (hlast_ex j))).2
  have hlast_max : ∀ (j : Fin (lam i)) (m : Fin r), i ≤ m → j.val < lam m → m ≤ lastRow j :=
    fun j m him hjm => Finset.le_max' _ m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, him, hjm⟩)
  have hhook_eq : ∀ j : Fin (lam i), hook lam ⟨i, j⟩ = lam i - j.val + (lastRow j).val - i.val := by
    intro j
    have hfilt_eq : (Finset.univ.filter (fun m : Fin r => i < m ∧ j.val < lam m)).card =
        (lastRow j).val - i.val := by
      have hbij : (Finset.univ.filter (fun m : Fin r => i < m ∧ j.val < lam m)).card =
          (Finset.Ioc i.val (lastRow j).val).card := by
        refine Finset.card_bij (fun m _ => m.val) ?_ ?_ ?_
        · intro m hm
          obtain ⟨him, hjm⟩ := (Finset.mem_filter.mp hm).2
          exact Finset.mem_Ioc.mpr ⟨him, hlast_max j m him.le hjm⟩
        · intro m₁ _ m₂ _ h; exact Fin.ext h
        · intro t ht
          obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp ht
          let m : Fin r := ⟨t, lt_of_le_of_lt h2 (lastRow j).isLt⟩
          have hjm : j.val < lam m :=
            lt_of_lt_of_le (hlast_mem j).2 (hlam (show m ≤ lastRow j from h2))
          exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hjm⟩, rfl⟩
      rw [hbij, Nat.card_Ioc]
    unfold hook
    dsimp only
    rw [hfilt_eq]
    have h1 := (hlast_mem j).1
    have h2 := j.isLt
    omega
  -- Hook values are strictly decreasing in j, hence injective
  have hhook_anti : StrictAnti (fun j : Fin (lam i) => hook lam ⟨i, j⟩) := by
    intro j₁ j₂ hlt
    dsimp only
    rw [hhook_eq j₁, hhook_eq j₂]
    have hlast_le : lastRow j₂ ≤ lastRow j₁ :=
      hlast_max j₁ (lastRow j₂) (hlast_mem j₂).1 (lt_trans hlt (hlast_mem j₂).2)
    have h1 : (lastRow j₂).val ≤ (lastRow j₁).val := hlast_le
    have h2 : i.val ≤ (lastRow j₂).val := (hlast_mem j₂).1
    have h3 : j₁.val < j₂.val := hlt
    have h4 : j₂.val < lam i := j₂.isLt
    omega
  -- Differences μ i - μ k are strictly increasing in k > i, hence injective
  have hdiff_mono : ∀ k₁ ∈ Finset.Ioi i, ∀ k₂ ∈ Finset.Ioi i, k₁ < k₂ →
      μ i - μ k₁ < μ i - μ k₂ := by
    intro k₁ hk₁ k₂ _ hlt
    have hik1 : i < k₁ := Finset.mem_Ioi.mp hk₁
    have hlam_i1 : lam k₁ ≤ lam i := hlam hik1.le
    have hlam_le : lam k₂ ≤ lam k₁ := hlam hlt.le
    have h1 := hμ_val i; have h2 := hμ_val k₁; have h3 := hμ_val k₂
    have hi1 : i.val < k₁.val := hik1
    have hk1 : k₁.val < k₂.val := hlt
    omega
  let H : Finset ℕ := Finset.univ.image (fun j : Fin (lam i) => hook lam ⟨i, j⟩)
  let D : Finset ℕ := (Finset.Ioi i).image (fun k => μ i - μ k)
  have hH_sub : H ⊆ Finset.Icc 1 (μ i) := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    rw [hhook_eq j, Finset.mem_Icc]
    have h1 := hμ_val i
    have h2 := (hlast_mem j).1
    have h3 := (lastRow j).isLt
    have h4 := j.isLt
    omega
  have hD_sub : D ⊆ Finset.Icc 1 (μ i) := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    have hik : i < k := Finset.mem_Ioi.mp hk
    have hlam_le : lam k ≤ lam i := hlam hik.le
    have h1 := hμ_val i; have h2 := hμ_val k
    have hi_lt : i.val < k.val := hik
    rw [Finset.mem_Icc]
    omega
  have hHD_disj : Disjoint H D := by
    refine Finset.disjoint_left.mpr fun x hxH hxD => ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxH
    obtain ⟨k, hk, hEq⟩ := Finset.mem_image.mp hxD
    have hik : i < k := Finset.mem_Ioi.mp hk
    rw [hhook_eq j] at hEq
    have h1 := hμ_val i; have h2 := hμ_val k
    have hlam_le : lam k ≤ lam i := hlam hik.le
    have hlast_ge : i.val ≤ (lastRow j).val := (hlast_mem j).1
    have hj_lt : j.val < lam i := j.isLt
    -- hEq gives: lastRow j + lam k = k + j
    by_cases hkm : k ≤ lastRow j
    · have hj_lt_k : j.val < lam k := lt_of_lt_of_le (hlast_mem j).2 (hlam hkm)
      have hkm' : k.val ≤ (lastRow j).val := hkm
      omega
    · have hmk : lastRow j < k := lt_of_not_ge hkm
      have hlam_k_le : lam k ≤ j.val := by
        by_contra hgt
        exact absurd (hlast_max j k hik.le (lt_of_not_ge hgt)) (not_le_of_gt hmk)
      have hmk' : (lastRow j).val < k.val := hmk
      omega
  have hH_card : H.card = lam i := by
    rw [Finset.card_image_of_injective _ hhook_anti.injective, Finset.card_univ, Fintype.card_fin]
  have hD_inj : Set.InjOn (fun k => μ i - μ k) (Finset.Ioi i) := by
    intro k₁ hk₁ k₂ hk₂ heq
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact absurd heq (ne_of_lt (hdiff_mono k₁ hk₁ k₂ hk₂ hlt))
    · rfl
    · exact absurd heq.symm (ne_of_lt (hdiff_mono k₂ hk₂ k₁ hk₁ hgt))
  have hD_card : D.card = r - 1 - i.val := by
    rw [Finset.card_image_of_injOn hD_inj]
    have hbij : (Finset.Ioi i).card = (Finset.Ioo i.val r).card := by
      refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
      · intro k hk
        have hlt : i < k := Finset.mem_Ioi.mp hk
        exact Finset.mem_Ioo.mpr ⟨hlt, k.isLt⟩
      · intro k₁ _ k₂ _ h; exact Fin.ext h
      · intro t ht
        obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp ht
        exact ⟨⟨t, h2⟩, Finset.mem_Ioi.mpr h1, rfl⟩
    rw [hbij, Nat.card_Ioo]
    omega
  have hHD_eq : H ∪ D = Finset.Icc 1 (μ i) := by
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset hH_sub hD_sub)
    rw [Finset.card_union_of_disjoint hHD_disj, hH_card, hD_card, Nat.card_Icc]
    have := hμ_val i
    omega
  calc
    (∏ j : Fin (lam i), hook lam ⟨i, j⟩) * (∏ k ∈ Finset.Ioi i, (μ i - μ k))
        = (∏ x ∈ H, x) * (∏ x ∈ D, x) := by
          rw [Finset.prod_image (fun a _ b _ h => hhook_anti.injective h),
            Finset.prod_image hD_inj]
    _ = ∏ x ∈ H ∪ D, x := (Finset.prod_union hHD_disj).symm
    _ = ∏ x ∈ Finset.Icc 1 (μ i), x := by rw [hHD_eq]
    _ = (μ i).factorial := prod_Icc_one_eq_factorial (μ i)

private lemma row_content_mul_fact (r m i_val : ℕ) (hi : i_val < r) :
    (∏ j : Fin m, (r + j.val - i_val)) * (r - 1 - i_val).factorial =
      (m + r - 1 - i_val).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hmul : (∏ x : Fin m, (r + x.val - i_val)) * (r + m - i_val) * (r - 1 - i_val).factorial =
        (r + m - i_val) * ((∏ x : Fin m, (r + x.val - i_val)) * (r - 1 - i_val).factorial) := by ring
    rw [hmul, ih]
    have hsucc : m + 1 + r - 1 - i_val = (m + r - 1 - i_val) + 1 := by omega
    have hval : r + m - i_val = (m + r - 1 - i_val) + 1 := by omega
    rw [hsucc, hval, Nat.factorial_succ]

private lemma hook_content_for_fin_r (r : ℕ) (hr : 0 < r) (lam : Fin r → ℕ) (hlam : Antitone lam) :
    (Fintype.card (SSYT lam r) : ℤ) * (∏ b : Box lam, (hook lam b : ℤ)) =
      ∏ b : Box lam, ((r : ℤ) + (b.2.val : ℤ) - (b.1.val : ℤ)) := by
  let μ : Fin r → ℕ := fun i => lam i + r - 1 - i.val
  have h1 : (Fintype.card (SSYT lam r) : ℤ) = signedBinomDet r μ :=
    card_ssyt_eq_signedBinomDet r hr lam hlam
  -- Work in ℚ and cast back to ℤ
  suffices hQ : ((Fintype.card (SSYT lam r) : ℚ) * ∏ b : Box lam, (hook lam b : ℚ)) =
      ∏ b : Box lam, ((r : ℚ) + (b.2.val : ℚ) - (b.1.val : ℚ)) by
    exact_mod_cast hQ
  have hfact_pos : (∏ b : Fin r, (b.val.factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun b _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b.val)
  have hfact_rev : (∏ b : Fin r, (b.val.factorial : ℚ)) =
      ∏ i : Fin r, ((r - 1 - i.val).factorial : ℚ) := by
    rw [← Equiv.prod_comp Fin.revPerm (fun b : Fin r => (b.val.factorial : ℚ))]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]
    have hsub : r - (i.val + 1) = r - 1 - i.val := by omega
    rw [hsub]
  have hvand := signedBinomDet_mul_fact r μ
  have hhook_prod : (∏ b : Box lam, (hook lam b : ℚ)) *
      (∏ i : Fin r, ∏ k ∈ Finset.Ioi i, ((μ i : ℚ) - (μ k : ℚ))) =
      ∏ i : Fin r, ((μ i).factorial : ℚ) := by
    have hsigma : (∏ b : Box lam, (hook lam b : ℚ)) =
        ∏ i : Fin r, ∏ j : Fin (lam i), (hook lam ⟨i, j⟩ : ℚ) :=
      Fintype.prod_sigma (fun b : Box lam => (hook lam b : ℚ))
    rw [hsigma, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hrow := row_hook_mul_diff_eq_factorial lam hlam i
    have hrowQ : (∏ j : Fin (lam i), (hook lam ⟨i, j⟩ : ℚ)) *
        (∏ k ∈ Finset.Ioi i, ((μ i - μ k : ℕ) : ℚ)) = ((μ i).factorial : ℚ) := by
      exact_mod_cast hrow
    have hsubQ : ∏ k ∈ Finset.Ioi i, ((μ i - μ k : ℕ) : ℚ) =
        ∏ k ∈ Finset.Ioi i, ((μ i : ℚ) - (μ k : ℚ)) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hik : i < k := Finset.mem_Ioi.mp hk
      have hlam_le : lam k ≤ lam i := hlam hik.le
      have hle : μ k ≤ μ i := by
        have hk1 := k.isLt; have hi1 := i.isLt; have hlt : i.val < k.val := hik
        dsimp only [μ]; omega
      exact Nat.cast_sub hle
    rw [← hsubQ]
    exact hrowQ
  have hcontent_prod : (∏ b : Box lam, ((r : ℚ) + (b.2.val : ℚ) - (b.1.val : ℚ))) *
      (∏ i : Fin r, ((r - 1 - i.val).factorial : ℚ)) =
      ∏ i : Fin r, ((μ i).factorial : ℚ) := by
    have hsigma : (∏ b : Box lam, ((r : ℚ) + (b.2.val : ℚ) - (b.1.val : ℚ))) =
        ∏ i : Fin r, ∏ j : Fin (lam i), ((r : ℚ) + (j.val : ℚ) - (i.val : ℚ)) :=
      Fintype.prod_sigma (fun b : Box lam => ((r : ℚ) + (b.2.val : ℚ) - (b.1.val : ℚ)))
    rw [hsigma, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hrow := row_content_mul_fact r (lam i) i.val i.isLt
    have hrowQ : (∏ j : Fin (lam i), ((r + j.val - i.val : ℕ) : ℚ)) *
        ((r - 1 - i.val).factorial : ℚ) = ((μ i).factorial : ℚ) := by
      exact_mod_cast hrow
    have hcast : ∏ j : Fin (lam i), ((r + j.val - i.val : ℕ) : ℚ) =
        ∏ j : Fin (lam i), ((r : ℚ) + (j.val : ℚ) - (i.val : ℚ)) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      have hle : i.val ≤ r + j.val := by have := i.isLt; omega
      rw [Nat.cast_sub hle, Nat.cast_add]
    rw [← hcast]
    exact hrowQ
  have hmul_eq : (∏ b : Fin r, (b.val.factorial : ℚ)) *
      ((Fintype.card (SSYT lam r) : ℚ) * ∏ b : Box lam, (hook lam b : ℚ)) =
      (∏ b : Fin r, (b.val.factorial : ℚ)) *
        (∏ b : Box lam, ((r : ℚ) + (b.2.val : ℚ) - (b.1.val : ℚ))) := by
    have h1Q : (Fintype.card (SSYT lam r) : ℚ) = (signedBinomDet r μ : ℚ) := by exact_mod_cast h1
    calc
      (∏ b : Fin r, (b.val.factorial : ℚ)) *
          ((Fintype.card (SSYT lam r) : ℚ) * ∏ b : Box lam, (hook lam b : ℚ))
          = ((∏ b : Fin r, (b.val.factorial : ℚ)) * (signedBinomDet r μ : ℚ)) *
              ∏ b : Box lam, (hook lam b : ℚ) := by rw [h1Q]; ring
      _ = (∏ i : Fin r, ∏ k ∈ Finset.Ioi i, ((μ i : ℚ) - (μ k : ℚ))) *
            ∏ b : Box lam, (hook lam b : ℚ) := by rw [hvand]
      _ = ∏ i : Fin r, ((μ i).factorial : ℚ) := by rw [mul_comm, hhook_prod]
      _ = (∏ b : Box lam, ((r : ℚ) + (b.2.val : ℚ) - (b.1.val : ℚ))) *
            (∏ i : Fin r, ((r - 1 - i.val).factorial : ℚ)) := hcontent_prod.symm
      _ = (∏ b : Fin r, (b.val.factorial : ℚ)) *
            (∏ b : Box lam, ((r : ℚ) + (b.2.val : ℚ) - (b.1.val : ℚ))) := by
          rw [← hfact_rev, mul_comm]
  exact mul_left_cancel₀ hfact_pos hmul_eq

/-! ### Part 3: Truncate `lam : Fin s → ℕ` to `Fin r → ℕ` and assemble -/

private def truncLam (r : ℕ) {s : ℕ} (lam : Fin s → ℕ) : Fin r → ℕ :=
  fun i => if h : i.val < s then lam ⟨i.val, h⟩ else 0

private lemma antitone_truncLam (r : ℕ) {s : ℕ} (lam : Fin s → ℕ) (hlam : Antitone lam) :
    Antitone (truncLam r lam) := by
  intro i₁ i₂ hle
  dsimp only [truncLam]
  by_cases h2 : i₂.val < s
  · have h1 : i₁.val < s := lt_of_le_of_lt hle h2
    rw [dif_pos h1, dif_pos h2]
    exact hlam hle
  · rw [dif_neg h2]
    exact Nat.zero_le _

private lemma hook_content_general (r s : ℕ) (hr : 0 < r) (lam : Fin s → ℕ)
    (hlam : Antitone lam) (hfit : ∀ i : Fin s, r ≤ i.val → lam i = 0) :
    (Fintype.card (SSYT lam r) : ℤ) * (∏ b : Box lam, (hook lam b : ℤ)) =
      ∏ b : Box lam, ((r : ℤ) + (b.2.val : ℤ) - (b.1.val : ℤ)) := by
  let lam' : Fin r → ℕ := truncLam r lam
  have hlam' : Antitone lam' := antitone_truncLam r lam hlam
  let eBox : Box lam ≃ Box lam' :=
    { toFun := fun ⟨i, j⟩ =>
        have hi : i.val < r := by
          by_contra hge
          have h0 := hfit i (le_of_not_gt hge)
          have := j.isLt
          omega
        ⟨⟨i.val, hi⟩, ⟨j.val, by dsimp only [lam', truncLam]; rw [dif_pos i.isLt]; exact j.isLt⟩⟩
      invFun := fun ⟨i, j⟩ =>
        have hi : i.val < s := by
          by_contra hge
          have h0 : lam' i = 0 := by dsimp only [lam', truncLam]; rw [dif_neg hge]
          have := j.isLt
          omega
        ⟨⟨i.val, hi⟩, ⟨j.val, by
          have hj : j.val < lam' i := j.isLt
          have hlam'_eq : lam' i = lam ⟨i.val, hi⟩ := by
            dsimp only [lam', truncLam]
            rw [dif_pos hi]
          exact hlam'_eq ▸ hj⟩⟩
      left_inv := fun ⟨i, j⟩ => rfl
      right_inv := fun ⟨i, j⟩ => rfl }
  let eSSYT : SSYT lam r ≃ SSYT lam' r :=
    { toFun := fun ⟨w, hw⟩ =>
        ⟨w ∘ eBox.symm,
          ⟨fun i j₁ j₂ hj => by
              have hi : i.val < s := by
                by_contra hge
                have h0 : lam' i = 0 := by dsimp only [lam', truncLam]; rw [dif_neg hge]
                have := j₁.isLt; omega
              exact hw.1 ⟨i.val, hi⟩ _ _ hj,
           fun i₁ i₂ j₁ j₂ hi hj => hw.2 _ _ _ _ hi hj⟩⟩
      invFun := fun ⟨w', hw'⟩ =>
        ⟨w' ∘ eBox,
          ⟨fun i j₁ j₂ hj => hw'.1 _ _ _ hj,
           fun i₁ i₂ j₁ j₂ hi hj => hw'.2 _ _ _ _ hi hj⟩⟩
      left_inv := fun ⟨w, _⟩ => Subtype.ext (funext fun b => by simp [eBox])
      right_inv := fun ⟨w', _⟩ => Subtype.ext (funext fun b => by simp [eBox]) }
  have hhook_pres : ∀ b : Box lam, hook lam b = hook lam' (eBox b) := by
    intro ⟨i, j⟩
    have hi : i.val < r := by
      by_contra hge; have := hfit i (le_of_not_gt hge); have := j.isLt; omega
    unfold hook
    simp only [eBox, Equiv.coe_fn_mk]
    have hrow_eq : lam' ⟨i.val, hi⟩ = lam i := by
      dsimp only [lam', truncLam]; rw [dif_pos i.isLt]
    rw [hrow_eq]
    congr 1
    refine Finset.card_bij (fun k hk => ⟨k.val, by
        by_contra hge
        have h0 := hfit k (le_of_not_gt hge)
        have := (Finset.mem_filter.mp hk).2.2
        omega⟩) ?_ ?_ ?_
    · intro k hk
      obtain ⟨hik, hjk⟩ := (Finset.mem_filter.mp hk).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik, ?_⟩
      dsimp only [lam', truncLam]
      rw [dif_pos k.isLt]
      exact hjk
    · intro k₁ _ k₂ _ heq
      exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) heq)
    · intro k' hk'
      obtain ⟨hik', hjk'⟩ := (Finset.mem_filter.mp hk').2
      have hks : k'.val < s := by
        by_contra hge
        have h0 : lam' k' = 0 := by dsimp only [lam', truncLam]; rw [dif_neg hge]
        omega
      refine ⟨⟨k'.val, hks⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik', ?_⟩, rfl⟩
      dsimp only [lam', truncLam] at hjk'
      rw [dif_pos hks] at hjk'
      exact hjk'
  have hcard : Fintype.card (SSYT lam r) = Fintype.card (SSYT lam' r) := Fintype.card_congr eSSYT
  have hprod_hook : ∏ b : Box lam, (hook lam b : ℤ) = ∏ b' : Box lam', (hook lam' b' : ℤ) := by
    rw [← Equiv.prod_comp eBox (fun b' : Box lam' => (hook lam' b' : ℤ))]
    exact Finset.prod_congr rfl fun b _ => by rw [hhook_pres b]
  have hprod_cont : ∏ b : Box lam, ((r : ℤ) + (b.2.val : ℤ) - (b.1.val : ℤ)) =
      ∏ b' : Box lam', ((r : ℤ) + (b'.2.val : ℤ) - (b'.1.val : ℤ)) := by
    rw [← Equiv.prod_comp eBox (fun b' : Box lam' => ((r : ℤ) + (b'.2.val : ℤ) - (b'.1.val : ℤ)))]
    exact Finset.prod_congr rfl fun ⟨i, j⟩ _ => rfl
  rw [hcard, hprod_hook, hprod_cont]
  exact hook_content_for_fin_r r hr lam' hlam'

end

end OMA_mo_459941_R1_H1

theorem OMA.solution : OMA.R_mo_459941_R1.H1 := by
  intro K _ r s hr lam hlam hfit
  rw [OMA_mo_459941_R1_H1.rank_schurMap_eq_card_ssyt K lam hlam]
  exact OMA_mo_459941_R1_H1.hook_content_general r s hr lam hlam hfit

import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H1.R1`

Bipartite H-BRE reduction for all even `n = 2m >= 10` (`m >= 5`):
Partition `Fin (8m - 3)` into a left part of size `4m - 1` and a right part of size `4m - 2`.
By pigeonhole over 3 colours, one colour induces a bipartite subgraph `B` of `K_{4m-1, 4m-2}`
with `3 * e(B) >= (4m - 1)(4m - 2)`. Assuming no monochromatic `C_{2m}`:
* `H1` (`br(C_{2m}, C_{2m}) <= 2m`) forces `B` to have no empty `K_{2m, 2m}`.
* `H2` eliminates the `C_{>= 2m}`-free case (`r = 0`).
* `H3` eliminates the case where the shortest cycle of length `>= 2m` has length `>= 2m + 16` (`d >= 8`).
* `H4` eliminates the remaining case where `B` contains `C_{2(m + d)}` for some `1 <= d <= 7`.
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1

open SimpleGraph
open scoped Classical

private def bipSlice {a b N : ℕ} (f : (Fin a ⊕ Fin b) ↪ Fin N) (G : SimpleGraph (Fin N)) :
    SimpleGraph (Fin a ⊕ Fin b) where
  Adj u v :=
    ((u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) ∧ G.Adj (f u) (f v)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨hbp, hadj⟩
    refine ⟨?_, hadj.symm⟩
    rcases hbp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

private lemma bipSlice_adj_inl_inr {a b N : ℕ} (f : (Fin a ⊕ Fin b) ↪ Fin N)
    (G : SimpleGraph (Fin N)) (x : Fin a) (y : Fin b)
    (h : G.Adj (f (Sum.inl x)) (f (Sum.inr y))) :
    (bipSlice f G).Adj (Sum.inl x) (Sum.inr y) :=
  ⟨Or.inl ⟨rfl, rfl⟩, h⟩

private lemma bipSlice_isContained {a b N : ℕ} (f : (Fin a ⊕ Fin b) ↪ Fin N)
    (G : SimpleGraph (Fin N)) : bipSlice f G ⊑ G :=
  ⟨⟨⟨f, fun h => h.2⟩, f.injective⟩⟩

private def partEmb (m : ℕ) (hm : 5 ≤ m) :
    (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)) ↪ Fin (4 * (2 * m) - 3) where
  toFun
    | Sum.inl x => ⟨x.val, by omega⟩
    | Sum.inr y => ⟨(4 * m - 1) + y.val, by omega⟩
  inj' u v h := by
    cases u <;> cases v <;> simp only [Fin.mk.injEq] at h
    · exact congrArg Sum.inl (Fin.ext h)
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))

private lemma fin3_other_colors (i₀ : Fin 3) :
    ∃ i₁ i₂ : Fin 3, i₁ ≠ i₀ ∧ i₂ ≠ i₀ ∧ ∀ j : Fin 3, j = i₀ ∨ j = i₁ ∨ j = i₂ := by
  fin_cases i₀
  · exact ⟨1, 2, by decide, by decide, fun j => by fin_cases j <;> decide⟩
  · exact ⟨0, 2, by decide, by decide, fun j => by fin_cases j <;> decide⟩
  · exact ⟨0, 1, by decide, by decide, fun j => by fin_cases j <;> decide⟩

/-- H1: Bipartite Ramsey bound `br(C_{2m}, C_{2m}) <= 2m` for all `m >= 5`.
Any two graphs on `Fin (2m) ⊕ Fin (2m)` whose cross-edges cover `K_{2m, 2m}` contain `C_{2m}`
in one of the two graphs. -/
def H1 : Prop :=
  ∀ m : ℕ, 5 ≤ m →
    ∀ R B : SimpleGraph (Fin (2 * m) ⊕ Fin (2 * m)),
      (∀ x : Fin (2 * m), ∀ y : Fin (2 * m),
        R.Adj (Sum.inl x) (Sum.inr y) ∨ B.Adj (Sum.inl x) (Sum.inr y)) →
      cycleGraph (2 * m) ⊑ R ∨ cycleGraph (2 * m) ⊑ B

/-- H2: Case `r = 0` (`C_{>= 2m}`-free). Every `C_{>= 2m}`-free bipartite graph on `(4m-1, 4m-2)`
with no empty `K_{2m, 2m}` has strictly fewer than `(4m-1)(4m-2)/3` edges. -/
def H2 : Prop :=
  ∀ m : ℕ, 5 ≤ m →
    ∀ B : SimpleGraph (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)),
      (∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (¬ ∃ (S : Finset (Fin (4 * m - 1))) (T : Finset (Fin (4 * m - 2))),
        S.card = 2 * m ∧ T.card = 2 * m ∧
          ∀ x ∈ S, ∀ y ∈ T, ¬ B.Adj (Sum.inl x) (Sum.inr y)) →
      (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ B)) →
      3 * (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        B.Adj (Sum.inl p.1) (Sum.inr p.2)).card < (4 * m - 1) * (4 * m - 2)

/-- H3: Case `d >= 8`. Every `C_{2m}`-free bipartite graph on `(4m-1, 4m-2)` having no cycle
of length `2(m+1), ..., 2(m+7)` and at least one cycle of length `>= 2(m+8)` has strictly fewer
than `(4m-1)(4m-2)/3` edges. -/
def H3 : Prop :=
  ∀ m : ℕ, 5 ≤ m →
    ∀ B : SimpleGraph (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)),
      (∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ¬ (cycleGraph (2 * m) ⊑ B) →
      (∀ d : ℕ, 1 ≤ d → d ≤ 7 → ¬ (cycleGraph (2 * (m + d)) ⊑ B)) →
      (∃ k : ℕ, m + 8 ≤ k ∧ cycleGraph (2 * k) ⊑ B) →
      3 * (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        B.Adj (Sum.inl p.1) (Sum.inr p.2)).card < (4 * m - 1) * (4 * m - 2)

/-- H4: Case `1 <= d <= 7`. Every `C_{2m}`-free bipartite graph on `(4m-1, 4m-2)` with no empty
`K_{2m, 2m}` containing `C_{2(m+d)}` for some `1 <= d <= 7` has strictly fewer than
`(4m-1)(4m-2)/3` edges. -/
def H4 : Prop :=
  ∀ m : ℕ, 5 ≤ m →
    ∀ B : SimpleGraph (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)),
      (∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (¬ ∃ (S : Finset (Fin (4 * m - 1))) (T : Finset (Fin (4 * m - 2))),
        S.card = 2 * m ∧ T.card = 2 * m ∧
          ∀ x ∈ S, ∀ y ∈ T, ¬ B.Adj (Sum.inl x) (Sum.inr y)) →
      ¬ (cycleGraph (2 * m) ⊑ B) →
      (∃ d : ℕ, 1 ≤ d ∧ d ≤ 7 ∧ cycleGraph (2 * (m + d)) ⊑ B) →
      3 * (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        B.Adj (Sum.inl p.1) (Sum.inr p.2)).card < (4 * m - 1) * (4 * m - 2)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos556_erdos_556_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 n hn heven c hc
  obtain ⟨m, hm_eq⟩ := heven
  have hm : 5 ≤ m := by omega
  have hnm : n = 2 * m := by omega
  subst hnm
  by_contra hno
  have hno' : ∀ i : Fin 3, ¬ (cycleGraph (2 * m) ⊑ c i) := fun i hi => hno ⟨i, hi⟩
  let f := partEmb m hm
  have hcover : ∀ p : Fin (4 * m - 1) × Fin (4 * m - 2),
      ∃ i : Fin 3, (bipSlice f (c i)).Adj (Sum.inl p.1) (Sum.inr p.2) := by
    intro p
    have hne : f (Sum.inl p.1) ≠ f (Sum.inr p.2) := by
      intro h
      cases f.injective h
    have htop : (⊤ : SimpleGraph (Fin (4 * (2 * m) - 3))).Adj (f (Sum.inl p.1)) (f (Sum.inr p.2)) :=
      hne
    rw [hc.1, SimpleGraph.iSup_adj] at htop
    obtain ⟨i, hi⟩ := htop
    exact ⟨i, bipSlice_adj_inl_inr f (c i) p.1 p.2 hi⟩
  have hsum : (4 * m - 1) * (4 * m - 2) ≤
      ∑ i : Fin 3, (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        (bipSlice f (c i)).Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
    have hsub : (Finset.univ : Finset (Fin (4 * m - 1) × Fin (4 * m - 2))) ⊆
        Finset.univ.biUnion (fun i : Fin 3 =>
          Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
            (bipSlice f (c i)).Adj (Sum.inl p.1) (Sum.inr p.2)) := by
      intro p _
      obtain ⟨i, hi⟩ := hcover p
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hi⟩⟩
    calc (4 * m - 1) * (4 * m - 2)
        = (Finset.univ : Finset (Fin (4 * m - 1) × Fin (4 * m - 2))).card := by
            simp [Fintype.card_prod]
      _ ≤ (Finset.univ.biUnion (fun i : Fin 3 =>
            Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
              (bipSlice f (c i)).Adj (Sum.inl p.1) (Sum.inr p.2))).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ i : Fin 3, (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
            (bipSlice f (c i)).Adj (Sum.inl p.1) (Sum.inr p.2)).card :=
            Finset.card_biUnion_le
  have hex : ∃ i₀ : Fin 3, (4 * m - 1) * (4 * m - 2) ≤
      3 * (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        (bipSlice f (c i₀)).Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
    by_contra hall
    have hlt : ∀ i : Fin 3, 3 * (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        (bipSlice f (c i)).Adj (Sum.inl p.1) (Sum.inr p.2)).card < (4 * m - 1) * (4 * m - 2) := by
      intro i
      by_contra hge
      exact hall ⟨i, Nat.le_of_not_lt hge⟩
    rw [Fin.sum_univ_three] at hsum
    have h0 := hlt 0
    have h1' := hlt 1
    have h2' := hlt 2
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  set B := bipSlice f (c i₀) with hB_def
  have hB_bip : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
    intro u v h
    rw [hB_def] at h
    exact h.1
  have hB_noC : ¬ (cycleGraph (2 * m) ⊑ B) := fun hC =>
    hno' i₀ (hC.trans (bipSlice_isContained f (c i₀)))
  have hB_noEmpty : ¬ ∃ (S : Finset (Fin (4 * m - 1))) (T : Finset (Fin (4 * m - 2))),
      S.card = 2 * m ∧ T.card = 2 * m ∧
        ∀ x ∈ S, ∀ y ∈ T, ¬ B.Adj (Sum.inl x) (Sum.inr y) := by
    rintro ⟨S, T, hS, hT, hempty⟩
    obtain ⟨i₁, i₂, _, _, htot⟩ := fin3_other_colors i₀
    let eS : Fin (2 * m) ≃ {x // x ∈ S} := (S.equivFinOfCardEq hS).symm
    let eT : Fin (2 * m) ≃ {y // y ∈ T} := (T.equivFinOfCardEq hT).symm
    let g : (Fin (2 * m) ⊕ Fin (2 * m)) ↪ Fin (4 * (2 * m) - 3) :=
      { toFun := fun
          | Sum.inl x => f (Sum.inl (eS x).1)
          | Sum.inr y => f (Sum.inr (eT y).1)
        inj' := fun u v huv => by
          cases u <;> cases v
          · have hfv := f.injective huv
            injection hfv with hxy
            exact congrArg Sum.inl (eS.injective (Subtype.ext hxy))
          · cases f.injective huv
          · cases f.injective huv
          · have hfv := f.injective huv
            injection hfv with hxy
            exact congrArg Sum.inr (eT.injective (Subtype.ext hxy)) }
    let R := bipSlice g (c i₁)
    let Bl := bipSlice g (c i₂)
    have hRB : ∀ x : Fin (2 * m), ∀ y : Fin (2 * m),
        R.Adj (Sum.inl x) (Sum.inr y) ∨ Bl.Adj (Sum.inl x) (Sum.inr y) := by
      intro x y
      have hne : g (Sum.inl x) ≠ g (Sum.inr y) := by
        intro h
        cases g.injective h
      have htop : (⊤ : SimpleGraph (Fin (4 * (2 * m) - 3))).Adj (g (Sum.inl x)) (g (Sum.inr y)) :=
        hne
      rw [hc.1, SimpleGraph.iSup_adj] at htop
      obtain ⟨j, hj⟩ := htop
      rcases htot j with hj0 | hj1 | hj2
      · exfalso
        rw [hj0] at hj
        exact hempty (eS x).1 (eS x).2 (eT y).1 (eT y).2
          (hB_def ▸ bipSlice_adj_inl_inr f (c i₀) (eS x).1 (eT y).1 hj)
      · rw [hj1] at hj
        exact Or.inl (bipSlice_adj_inl_inr g (c i₁) x y hj)
      · rw [hj2] at hj
        exact Or.inr (bipSlice_adj_inl_inr g (c i₂) x y hj)
    rcases h1 m hm R Bl hRB with hR | hBl
    · exact hno' i₁ (hR.trans (bipSlice_isContained g (c i₁)))
    · exact hno' i₂ (hBl.trans (bipSlice_isContained g (c i₂)))
  by_cases hCase2 : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ B)
  · have hlt := h2 m hm B hB_bip hB_noEmpty hCase2
    omega
  · by_cases hCase4 : ∃ d : ℕ, 1 ≤ d ∧ d ≤ 7 ∧ cycleGraph (2 * (m + d)) ⊑ B
    · have hlt := h4 m hm B hB_bip hB_noEmpty hB_noC hCase4
      omega
    · have hnoMid : ∀ d : ℕ, 1 ≤ d → d ≤ 7 → ¬ (cycleGraph (2 * (m + d)) ⊑ B) :=
        fun d hd1 hd7 hcd => hCase4 ⟨d, hd1, hd7, hcd⟩
      have hexk : ∃ k : ℕ, m ≤ k ∧ cycleGraph (2 * k) ⊑ B := by
        by_contra hnone
        exact hCase2 (fun k hkm hck => hnone ⟨k, hkm, hck⟩)
      obtain ⟨k, hkm, hk⟩ := hexk
      have hk8 : m + 8 ≤ k := by
        by_contra hlt8
        by_cases hkeq : k = m
        · subst hkeq
          exact hB_noC hk
        · have hd1 : 1 ≤ k - m := by omega
          have hd7 : k - m ≤ 7 := by omega
          have hkeq2 : 2 * (m + (k - m)) = 2 * k := by omega
          rw [← hkeq2] at hk
          exact hnoMid (k - m) hd1 hd7 hk
      have hlt := h3 m hm B hB_bip hB_noC hnoMid ⟨k, hk8, hk⟩
      omega

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1

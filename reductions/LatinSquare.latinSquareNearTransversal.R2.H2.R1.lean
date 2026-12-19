import OMAReductions.R_LatinSquare_latinSquareNearTransversal_R2

/-! Two-edit repairs for full transversals, and their implications for the
distance to squares with a decomposition into full transversals. -/

open Finset
open scoped BigOperators

namespace OMA.R_LatinSquare_latinSquareNearTransversal_R2_H2_R1

private theorem near_of_cells {n : ℕ} (L : LatinSquare n) (s : Finset (Fin n × Fin n))
    (hcard : n - 1 ≤ s.card)
    (hind : ∀ x ∈ s, ∀ y ∈ s,
      x.1 = y.1 ∨ x.2 = y.2 ∨ L.mat x.1 x.2 = L.mat y.1 y.2 → x = y) :
    ∃ ρ σ, IsNearTransversal L ρ σ := by
  have hc : Fintype.card (Fin (n - 1)) ≤ Fintype.card ↥s := by
    simpa using hcard
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨fun i ↦ (e i).val.1, fun i ↦ (e i).val.2, ?_, ?_, ?_⟩
  · intro i j h
    apply e.injective
    exact Subtype.ext (hind _ (e i).property _ (e j).property (Or.inl h))
  · intro i j h
    apply e.injective
    exact Subtype.ext (hind _ (e i).property _ (e j).property (Or.inr (Or.inl h)))
  · intro i j h
    apply e.injective
    exact Subtype.ext (hind _ (e i).property _ (e j).property (Or.inr (Or.inr h)))

/-- In a counterexample, a damaged full transversal has at least two edits.
With two edits, every cell meets a surviving row, column, or symbol. -/
private theorem retained_conflicts {n : ℕ} (L T : LatinSquare n)
    (s : Finset (Fin n × Fin n)) (hsize : s.card = n)
    (hind : Function.Injective (fun x : s ↦ x.val.1) ∧
      Function.Injective (fun x : s ↦ x.val.2) ∧
      Function.Injective (fun x : s ↦ T.mat x.val.1 x.val.2))
    (hnone : ¬ ∃ ρ σ, IsNearTransversal L ρ σ) :
    let D := univ.filter (fun x : Fin n × Fin n ↦ L.mat x.1 x.2 ≠ T.mat x.1 x.2)
    2 ≤ (s ∩ D).card ∧ ((s ∩ D).card = 2 →
      ∀ x : Fin n × Fin n, ∃ y ∈ s \ D,
        x.1 = y.1 ∨ x.2 = y.2 ∨ L.mat x.1 x.2 = L.mat y.1 y.2) := by
  intro D
  let good := s \ D
  have htotal : good.card + (s ∩ D).card = n :=
    (card_sdiff_add_card_inter s D).trans hsize
  have ha (x : Fin n × Fin n) (hx : x ∈ good) :
      L.mat x.1 x.2 = T.mat x.1 x.2 := by
    simpa [D] using (mem_sdiff.mp hx).2
  have hpair x (hx : x ∈ good) y (hy : y ∈ good)
      (he : x.1 = y.1 ∨ x.2 = y.2 ∨ L.mat x.1 x.2 = L.mat y.1 y.2) : x = y := by
    let a : s := ⟨x, (mem_sdiff.mp hx).1⟩
    let b : s := ⟨y, (mem_sdiff.mp hy).1⟩
    rcases he with hr | hc | hs
    · exact congrArg (fun z : s ↦ z.val) (hind.1 (a₁ := a) (a₂ := b) hr)
    · exact congrArg (fun z : s ↦ z.val) (hind.2.1 (a₁ := a) (a₂ := b) hc)
    · exact congrArg (fun z : s ↦ z.val)
        (hind.2.2 (a₁ := a) (a₂ := b) ((ha _ hx).symm.trans (hs.trans (ha _ hy))))
  constructor
  · by_contra! h
    exact hnone (near_of_cells L good (by omega) hpair)
  · intro htwo x
    by_contra h
    have hx : x ∉ good := fun he ↦ h ⟨x, he, Or.inl rfl⟩
    apply hnone
    apply near_of_cells L (insert x good)
    · rw [card_insert_of_notMem hx]
      omega
    · intro y hy z hz he
      rcases mem_insert.mp hy with hxy | hy
      · subst y
        rcases mem_insert.mp hz with hxz | hz
        · exact hxz.symm
        · exact False.elim (h ⟨z, hz, he⟩)
      · rcases mem_insert.mp hz with hxz | hz
        · subst z
          have reverse : x.1 = y.1 ∨ x.2 = y.2 ∨ L.mat x.1 x.2 = L.mat y.1 y.2 :=
            he.elim (fun hh ↦ Or.inl hh.symm) (fun hh ↦
              hh.elim (fun h₁ ↦ Or.inr (Or.inl h₁.symm)) (fun h₂ ↦ Or.inr (Or.inr h₂.symm)))
          exact False.elim (h ⟨y, hy, reverse⟩)
        · exact hpair y hy z hz he

private theorem count_two {n : ℕ} (D : Finset (Fin n × Fin n))
    (s : Fin n → Finset (Fin n × Fin n))
    (hcap : ∀ x, (∑ b : Fin n, if x ∈ s b then 1 else 0) ≤ 1)
    (hlow : ∀ b, 2 ≤ (s b ∩ D).card) :
    3 * n - D.card ≤ ((univ : Finset (Fin n)).filter fun b ↦ (s b ∩ D).card = 2).card := by
  classical
  let hit (b : Fin n) := (s b ∩ D).card
  let bad := (univ : Finset (Fin n)).filter fun b ↦ hit b ≠ 2
  have hsum : (∑ b, hit b) ≤ D.card := by
    have interchange (b : Fin n) : hit b = ∑ x ∈ D, if x ∈ s b then 1 else 0 := by
      rw [← card_filter]
      dsimp [hit]
      congr 1
      ext x
      simp [and_comm]
    simp_rw [interchange]
    rw [sum_comm]
    exact (sum_le_sum (fun x _ ↦ hcap x)).trans_eq (by simp)
  have hbelow : 2 * n + bad.card ≤ ∑ b, hit b := by
    have hpoint (b : Fin n) : 2 + (if hit b ≠ 2 then 1 else 0) ≤ hit b := by
      have h := hlow b
      change 2 ≤ hit b at h
      split <;> omega
    have ht := sum_le_sum (s := (univ : Finset (Fin n))) (fun b _ ↦ hpoint b)
    rw [sum_add_distrib, ← card_filter] at ht
    simpa [bad, Nat.mul_comm] using ht
  have hpartition := card_filter_add_card_filter_not
    (s := (univ : Finset (Fin n))) (fun b ↦ hit b = 2)
  simp only [card_univ, Fintype.card_fin] at hpartition
  change ((univ : Finset (Fin n)).filter fun b ↦ (s b ∩ D).card = 2).card + bad.card = n at hpartition
  omega

/-- A Latin trade confined to two rows of a template with a full transversal
always preserves a near transversal. -/
theorem two_rows {n : ℕ} (L T : LatinSquare n) (s : Finset (Fin n × Fin n))
    (hsize : s.card = n)
    (hind : Function.Injective (fun x : s ↦ x.val.1) ∧
      Function.Injective (fun x : s ↦ x.val.2) ∧
      Function.Injective (fun x : s ↦ T.mat x.val.1 x.val.2))
    (r t : Fin n)
    (hsupport : ∀ x : Fin n × Fin n, L.mat x.1 x.2 ≠ T.mat x.1 x.2 → x.1 = r ∨ x.1 = t) :
    ∃ ρ σ, IsNearTransversal L ρ σ := by
  classical
  by_contra hnone
  let D := univ.filter (fun x : Fin n × Fin n ↦ L.mat x.1 x.2 ≠ T.mat x.1 x.2)
  have hlocal := retained_conflicts L T s hsize hind hnone
  have hchange x : x ∈ D ↔ L.mat x.1 x.2 ≠ T.mat x.1 x.2 := by simp [D]
  have hrow x y (hx : x ∈ s) (hy : y ∈ s) (h : x.1 = y.1) : x = y := by
    exact congrArg (fun z : s ↦ z.val) (hind.1 (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) h)
  have hcol x y (hx : x ∈ s) (hy : y ∈ s) (h : x.2 = y.2) : x = y := by
    exact congrArg (fun z : s ↦ z.val) (hind.2.1 (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) h)
  have hsym x y (hx : x ∈ s) (hy : y ∈ s) (h : T.mat x.1 x.2 = T.mat y.1 y.2) : x = y := by
    exact congrArg (fun z : s ↦ z.val) (hind.2.2 (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) h)
  have hbound : (s ∩ D).card ≤ 2 := by
    have hi : (↑(s ∩ D) : Set (Fin n × Fin n)).InjOn Prod.fst := by
      intro x hx y hy he
      exact hrow x y (mem_inter.mp hx).1 (mem_inter.mp hy).1 he
    rw [← card_image_of_injOn hi]
    have hsub : (s ∩ D).image Prod.fst ⊆ {r, t} := by
      intro i hi
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
      simpa using hsupport x ((hchange x).mp (mem_inter.mp hx).2)
    exact (card_le_card hsub).trans (by
      by_cases ht : r = t <;> simp [ht])
  have htwo : (s ∩ D).card = 2 := le_antisymm hbound hlocal.1
  obtain ⟨x, y, hxy, hcells⟩ := card_eq_two.mp htwo
  have hx : x ∈ s ∩ D := by simp [hcells]
  have hy : y ∈ s ∩ D := by simp [hcells]
  have hx' := mem_inter.mp hx
  have hy' := mem_inter.mp hy
  have hne : x.1 ≠ y.1 := fun h ↦ hxy (hrow x y hx'.1 hy'.1 h)
  obtain ⟨v, hv⟩ := Finite.surjective_of_injective (L.col_injective x.2) (T.mat x.1 x.2)
  change L.mat v x.2 = T.mat x.1 x.2 at hv
  have hd : L.mat v x.2 ≠ T.mat v x.2 := by
    intro h
    have hrow' : v = x.1 := T.col_injective x.2 (h.symm.trans hv)
    exact (hchange x).mp hx'.2 (hrow' ▸ h)
  have hdest : v = x.1 ∨ v = y.1 := by
    rcases hsupport x ((hchange x).mp hx'.2) with hxrow | hxrow <;>
      rcases hsupport y ((hchange y).mp hy'.2) with hyrow | hyrow
    · exact False.elim (hne (hxrow.trans hyrow.symm))
    · simpa [hxrow, hyrow] using hsupport (v, x.2) hd
    · simpa [hxrow, hyrow, or_comm] using hsupport (v, x.2) hd
    · exact False.elim (hne (hxrow.trans hyrow.symm))
  obtain ⟨z, hz, hconflict⟩ := hlocal.2 htwo (v, x.2)
  have hz' := mem_sdiff.mp hz
  have nx : x ≠ z := fun h ↦ hz'.2 (h ▸ hx'.2)
  have ny : y ≠ z := fun h ↦ hz'.2 (h ▸ hy'.2)
  rcases hconflict with hr | hc | hs
  · change v = z.1 at hr
    rcases hdest with h | h
    · exact nx (hrow x z hx'.1 hz'.1 (h.symm.trans hr))
    · exact ny (hrow y z hy'.1 hz'.1 (h.symm.trans hr))
  · exact nx (hcol x z hx'.1 hz'.1 hc)
  · have hagree : L.mat z.1 z.2 = T.mat z.1 z.2 := by simpa [D] using hz'.2
    exact nx (hsym x z hx'.1 hz'.1 (hv.symm.trans (hs.trans hagree)))

/-- Close to a template with disjoint full transversals, at least `3n-d`
members have exactly two edits when every member has at least two.
The surviving cells in each such member are maximal. -/
def H1 : Prop :=
  ∀ (n : ℕ) (L T : LatinSquare n) (s : Fin n → Finset (Fin n × Fin n)), 2 ≤ n →
    let D := univ.filter (fun x : Fin n × Fin n ↦ L.mat x.1 x.2 ≠ T.mat x.1 x.2)
    (∀ b, (s b).card = n ∧ Function.Injective (fun x : s b ↦ x.val.1) ∧
      Function.Injective (fun x : s b ↦ x.val.2) ∧
      Function.Injective (fun x : s b ↦ T.mat x.val.1 x.val.2)) →
    (∀ x, (∑ b : Fin n, if x ∈ s b then 1 else 0) ≤ 1) →
    (∀ b, 2 ≤ (s b ∩ D).card) → D.card < 3 * n →
    (∀ r t : Fin n, ¬ ∀ x ∈ D, x.1 = r ∨ x.1 = t) →
    3 * n - D.card ≤ ((univ : Finset (Fin n)).filter fun b ↦ (s b ∩ D).card = 2).card →
    (∀ b, (s b ∩ D).card = 2 → ∀ x : Fin n × Fin n, ∃ y ∈ s b \ D,
      x.1 = y.1 ∨ x.2 = y.2 ∨ L.mat x.1 x.2 = L.mat y.1 y.2) →
    ∃ ρ σ, IsNearTransversal L ρ σ

/-- Squares at distance at least `3n` from every template decomposed into
full transversals still obey the other template-distance constraints. -/
def H2 : Prop :=
  ∀ (n : ℕ) (L : LatinSquare n), 2 ≤ n →
    let D (T : LatinSquare n) := univ.filter (fun x : Fin n × Fin n ↦ L.mat x.1 x.2 ≠ T.mat x.1 x.2)
    (∀ T : LatinSquare n, (∃ (G : Type) (_ : Group G) (f g h : Fin n ≃ G),
      ∀ i j, h (T.mat i j) = f i * g j) → n + 1 < (D T).card) →
    (∀ (T : LatinSquare n) (s : Fin n → Finset (Fin n × Fin n)),
      (∀ b, (s b).card = n ∧ Function.Injective (fun x : s b ↦ x.val.1) ∧
        Function.Injective (fun x : s b ↦ x.val.2) ∧
        Function.Injective (fun x : s b ↦ T.mat x.val.1 x.val.2)) →
      (∀ x, (∑ b : Fin n, if x ∈ s b then 1 else 0) ≤ 1) → 3 * n ≤ (D T).card) →
    (∀ (T : LatinSquare n) (m : ℕ), (∃ label : Fin n × Fin n → Fin m,
      ∀ g : Fin m, ∃ (B cap : ℕ) (s : Fin B → Finset (Fin n × Fin n)),
        cap * 2 < B ∧ (∀ b, (s b).card = n - 1 ∧ Function.Injective (fun x : s b ↦ x.val.1) ∧
          Function.Injective (fun x : s b ↦ x.val.2) ∧
          Function.Injective (fun x : s b ↦ T.mat x.val.1 x.val.2)) ∧
        (∀ x, (∑ b : Fin B, if x ∈ s b then 1 else 0) ≤ cap) ∧
        (∀ b, ∀ x ∈ s b, label x = g)) → 3 * m ≤ (D T).card) →
    ∃ ρ σ, IsNearTransversal L ρ σ

theorem main : H1 → H2 → OMA.R_LatinSquare_latinSquareNearTransversal_R2.H2 := by
  intro close far n L hn group _ _ blocks
  by_contra hnone
  apply hnone
  apply far n L hn group ?_ blocks
  intro T s hsize hcap
  by_contra! hd
  have hlocal b := retained_conflicts L T (s b) (hsize b).1 (hsize b).2 hnone
  have hrows (r t : Fin n) (h : ∀ x ∈ univ.filter
      (fun x : Fin n × Fin n ↦ L.mat x.1 x.2 ≠ T.mat x.1 x.2), x.1 = r ∨ x.1 = t) : False := by
    let b : Fin n := ⟨0, by omega⟩
    exact hnone (two_rows L T (s b) (hsize b).1 (hsize b).2 r t
      (fun x hx ↦ h x (mem_filter.mpr ⟨mem_univ _, hx⟩)))
  exact hnone (close n L T s hn hsize hcap (fun b ↦ (hlocal b).1) hd hrows
    (count_two _ s hcap (fun b ↦ (hlocal b).1)) (fun b ↦ (hlocal b).2))

end OMA.R_LatinSquare_latinSquareNearTransversal_R2_H2_R1

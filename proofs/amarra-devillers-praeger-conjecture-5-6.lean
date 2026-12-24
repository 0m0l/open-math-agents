import OMAStatements.S_amarra_devillers_praeger_conjecture_5_6

open Finset

namespace Proof_amarra_devillers_praeger_conjecture_5_6

open OMA.S_amarra_devillers_praeger_conjecture_5_6

private lemma image_symm_image {P : Type*} [DecidableEq P] (π : Equiv.Perm P) (B : Finset P) :
    (B.image π).image π.symm = B := by
  rw [Finset.image_image]
  ext u
  simp

private lemma image_image_symm {P : Type*} [DecidableEq P] (π : Equiv.Perm P) (B : Finset P) :
    (B.image π.symm).image π = B := by
  rw [Finset.image_image]
  ext u
  simp

private lemma designAut_inv {P : Type*} [DecidableEq P] {ℬ : Set (Finset P)}
    {π : Equiv.Perm P} (hπ : π ∈ designAut ℬ) : π.symm ∈ designAut ℬ := by
  change (fun B : Finset P => B.image π.symm) '' ℬ = ℬ
  have hπ' : (fun B : Finset P => B.image π) '' ℬ = ℬ := hπ
  ext B
  constructor
  · rintro ⟨B', hB', rfl⟩
    rw [← hπ'] at hB'
    rcases hB' with ⟨B0, hB0, rfl⟩
    dsimp only
    rw [image_symm_image]
    exact hB0
  · intro hB
    refine ⟨B.image π, ?_, image_symm_image π B⟩
    rw [← hπ']
    exact ⟨B, hB, rfl⟩

private lemma exists_isMToOne_with {e1 e2 : ℕ} (_he1 : 3 ≤ e1) (_he2 : 2 ≤ e2)
    (hdvd : (e1 - 1) ∣ (e2 - 1)) (i : Fin e1) (j : Fin e2)
    (y0 : {y : Fin e2 // y ≠ j}) (x0 : {x : Fin e1 // x ≠ i}) :
    ∃ Φ : {y : Fin e2 // y ≠ j} → {x : Fin e1 // x ≠ i},
      IsMToOne ((e2 - 1) / (e1 - 1)) Φ ∧ Φ y0 = x0 := by
  set m := (e2 - 1) / (e1 - 1)
  have hm_mul : (e1 - 1) * m = e2 - 1 := Nat.mul_div_cancel' hdvd
  have hcardY : Fintype.card {y : Fin e2 // y ≠ j} = e2 - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  have hcardX : Fintype.card {x : Fin e1 // x ≠ i} = e1 - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  have hcardProd : Fintype.card ({x : Fin e1 // x ≠ i} × Fin m) = e2 - 1 := by
    rw [Fintype.card_prod, hcardX, Fintype.card_fin, hm_mul]
  let e : {y : Fin e2 // y ≠ j} ≃ {x : Fin e1 // x ≠ i} × Fin m :=
    Fintype.equivOfCardEq (by rw [hcardY, hcardProd])
  let Φ0 : {y : Fin e2 // y ≠ j} → {x : Fin e1 // x ≠ i} := fun y => (e y).1
  have hΦ0 : IsMToOne m Φ0 := by
    intro x
    have hbij : (Finset.univ.filter (fun y => Φ0 y = x)).card = (Finset.univ : Finset (Fin m)).card := by
      refine Finset.card_bij (fun y _ => (e y).2) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro y1 hy1 y2 hy2 hEq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
        apply e.injective
        exact Prod.ext (hy1.trans hy2.symm) hEq
      · intro k _
        refine ⟨e.symm (x, k), ?_, ?_⟩
        · simp [Φ0]
        · simp
    rw [hbij, Finset.card_fin]
  let sw := Equiv.swap (Φ0 y0) x0
  refine ⟨fun y => sw (Φ0 y), ?_, by simp [sw]⟩
  intro x
  have hfilt : Finset.univ.filter (fun y => sw (Φ0 y) = x) =
      Finset.univ.filter (fun y => Φ0 y = sw x) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; rw [← h]; simp [sw]
    · intro h; rw [h]; simp [sw]
  rw [hfilt]
  exact hΦ0 (sw x)

private lemma exists_isMToOne {e1 e2 : ℕ} (he1 : 3 ≤ e1) (he2 : 2 ≤ e2)
    (hdvd : (e1 - 1) ∣ (e2 - 1)) (i : Fin e1) (j : Fin e2) :
    ∃ Φ : {y : Fin e2 // y ≠ j} → {x : Fin e1 // x ≠ i},
      IsMToOne ((e2 - 1) / (e1 - 1)) Φ := by
  have hy : ∃ y : Fin e2, y ≠ j := by
    by_contra h
    push Not at h
    have hcard := Fintype.card_le_one_iff.mpr (fun a b => (h a).trans (h b).symm)
    rw [Fintype.card_fin] at hcard
    omega
  have hx : ∃ x : Fin e1, x ≠ i := by
    by_contra h
    push Not at h
    have hcard := Fintype.card_le_one_iff.mpr (fun a b => (h a).trans (h b).symm)
    rw [Fintype.card_fin] at hcard
    omega
  rcases hy with ⟨y0, hy0⟩
  rcases hx with ⟨x0, hx0⟩
  rcases exists_isMToOne_with he1 he2 hdvd i j ⟨y0, hy0⟩ ⟨x0, hx0⟩ with ⟨Φ, hΦ, _⟩
  exact ⟨Φ, hΦ⟩

private lemma exists_isMToOne_ne {e1 e2 : ℕ} (he1 : 3 ≤ e1) (he2 : 2 ≤ e2)
    (hdvd : (e1 - 1) ∣ (e2 - 1)) (i : Fin e1) (j : Fin e2)
    (y0 : {y : Fin e2 // y ≠ j}) (x0 : {x : Fin e1 // x ≠ i}) :
    ∃ Φ : {y : Fin e2 // y ≠ j} → {x : Fin e1 // x ≠ i},
      IsMToOne ((e2 - 1) / (e1 - 1)) Φ ∧ Φ y0 ≠ x0 := by
  have hcardX : 2 ≤ Fintype.card {x : Fin e1 // x ≠ i} := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
    omega
  have hne : ∃ x1 : {x : Fin e1 // x ≠ i}, x1 ≠ x0 := by
    by_contra h
    push Not at h
    have h1 := Fintype.card_le_one_iff.mpr (fun a b => (h a).trans (h b).symm)
    omega
  rcases hne with ⟨x1, hx1⟩
  rcases exists_isMToOne_with he1 he2 hdvd i j y0 x1 with ⟨Φ, hΦ, hval⟩
  exact ⟨Φ, hΦ, by rw [hval]; exact hx1⟩

private def mkBlock {α : Type*} [Fintype α] [DecidableEq α] {e1 e2 : ℕ}
    (i : Fin e1) (j : Fin e2)
    (Φ : {y : Fin e2 // y ≠ j} → {x : Fin e1 // x ≠ i})
    (B0 : Finset α)
    (fcol : {x : Fin e1 // x ≠ i} → α)
    (frest : {y : Fin e2 // y ≠ j} → α) : Finset (α × Fin e1 × Fin e2) :=
  Finset.univ.filter fun u =>
    (u.2.1 = i ∧ u.2.2 = j ∧ u.1 ∈ B0) ∨
    (∃ hx : u.2.1 ≠ i, u.2.2 = j ∧ u.1 = fcol ⟨u.2.1, hx⟩) ∨
    (∃ hy : u.2.2 ≠ j, u.2.1 = (Φ ⟨u.2.2, hy⟩).1 ∧ u.1 = frest ⟨u.2.2, hy⟩)

private lemma cellTrace_mkBlock_ij {α : Type*} [Fintype α] [DecidableEq α] {e1 e2 : ℕ}
    (i : Fin e1) (j : Fin e2)
    (Φ : {y : Fin e2 // y ≠ j} → {x : Fin e1 // x ≠ i})
    (B0 : Finset α) (fcol : {x : Fin e1 // x ≠ i} → α) (frest : {y : Fin e2 // y ≠ j} → α) :
    cellTrace (mkBlock i j Φ B0 fcol frest) i j = B0 := by
  ext p
  simp [cellTrace, mkBlock]

private lemma cellTrace_mkBlock_col {α : Type*} [Fintype α] [DecidableEq α] {e1 e2 : ℕ}
    (i : Fin e1) (j : Fin e2)
    (Φ : {y : Fin e2 // y ≠ j} → {x : Fin e1 // x ≠ i})
    (B0 : Finset α) (fcol : {x : Fin e1 // x ≠ i} → α) (frest : {y : Fin e2 // y ≠ j} → α)
    {x : Fin e1} (hx : x ≠ i) :
    cellTrace (mkBlock i j Φ B0 fcol frest) x j = {fcol ⟨x, hx⟩} := by
  ext p
  simp [cellTrace, mkBlock, hx]

private lemma cellTrace_mkBlock_rest {α : Type*} [Fintype α] [DecidableEq α] {e1 e2 : ℕ}
    (i : Fin e1) (j : Fin e2)
    (Φ : {y : Fin e2 // y ≠ j} → {x : Fin e1 // x ≠ i})
    (B0 : Finset α) (fcol : {x : Fin e1 // x ≠ i} → α) (frest : {y : Fin e2 // y ≠ j} → α)
    (y : {y : Fin e2 // y ≠ j}) :
    cellTrace (mkBlock i j Φ B0 fcol frest) (Φ y).1 y.1 = {frest y} := by
  ext p
  simp [cellTrace, mkBlock, y.2]

private lemma cellTrace_mkBlock_empty {α : Type*} [Fintype α] [DecidableEq α] {e1 e2 : ℕ}
    (i : Fin e1) (j : Fin e2)
    (Φ : {y : Fin e2 // y ≠ j} → {x : Fin e1 // x ≠ i})
    (B0 : Finset α) (fcol : {x : Fin e1 // x ≠ i} → α) (frest : {y : Fin e2 // y ≠ j} → α)
    (y : {y : Fin e2 // y ≠ j}) {x : Fin e1} (hx : x ≠ (Φ y).1) :
    cellTrace (mkBlock i j Φ B0 fcol frest) x y.1 = ∅ := by
  ext p
  simp [cellTrace, mkBlock, y.2, hx]

private lemma mkBlock_mem_blocksAt {α : Type*} [Fintype α] [DecidableEq α]
    {Bt : Finset (Finset α)} {e1 e2 : ℕ}
    (i : Fin e1) (j : Fin e2)
    {Φ : {y : Fin e2 // y ≠ j} → {x : Fin e1 // x ≠ i}}
    (hΦ : IsMToOne ((e2 - 1) / (e1 - 1)) Φ)
    {B0 : Finset α} (hB0 : B0 ∈ Bt)
    (fcol : {x : Fin e1 // x ≠ i} → α) (frest : {y : Fin e2 // y ≠ j} → α) :
    mkBlock i j Φ B0 fcol frest ∈ blocksAt Bt e1 e2 i j := by
  refine ⟨Φ, hΦ, ?_, ?_, ?_, ?_⟩
  · rw [cellTrace_mkBlock_ij]; exact hB0
  · intro x hx; rw [cellTrace_mkBlock_col _ _ _ _ _ _ hx, Finset.card_singleton]
  · intro y; rw [cellTrace_mkBlock_rest, Finset.card_singleton]
  · intro y x hx; exact cellTrace_mkBlock_empty _ _ _ _ _ _ y hx

private lemma cellTrace_image_wreath {α : Type*} [Fintype α] [DecidableEq α] {e1 e2 : ℕ}
    {π : Equiv.Perm (α × Fin e1 × Fin e2)}
    {σ : Equiv.Perm (Fin e1)} {τ : Equiv.Perm (Fin e2)}
    {g : Fin e1 → Fin e2 → Equiv.Perm α}
    (hπ : ∀ p x y, π (p, x, y) = (g x y p, σ x, τ y))
    (B : Finset (α × Fin e1 × Fin e2)) (x : Fin e1) (y : Fin e2) :
    cellTrace (B.image π) (σ x) (τ y) = (cellTrace B x y).image (g x y) := by
  ext p'
  simp only [cellTrace, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨⟨p, x0, y0⟩, hmem, heq⟩
    rw [hπ] at heq
    have hx : x0 = x := σ.injective (congrArg (fun t => t.2.1) heq)
    have hy : y0 = y := τ.injective (congrArg (fun t => t.2.2) heq)
    subst hx; subst hy
    exact ⟨p, hmem, congrArg Prod.fst heq⟩
  · rintro ⟨p, hmem, rfl⟩
    exact ⟨(p, x, y), hmem, hπ p x y⟩

private lemma wreathAut_image_mem_blocks {α : Type*} [Fintype α] [DecidableEq α]
    {Bt : Finset (Finset α)} {e1 e2 : ℕ}
    {π : Equiv.Perm (α × Fin e1 × Fin e2)} (hπ : π ∈ wreathAut Bt e1 e2)
    {B : Finset (α × Fin e1 × Fin e2)} (hB : B ∈ blocks Bt e1 e2) :
    B.image π ∈ blocks Bt e1 e2 := by
  rcases hπ with ⟨σ, τ, g, hg, hπeq⟩
  simp only [blocks, Set.mem_iUnion] at hB ⊢
  rcases hB with ⟨i, j, Φ, hΦ, hBij, hcol, hrest, hemp⟩
  refine ⟨σ i, τ j, ?_⟩
  let toY : {y' : Fin e2 // y' ≠ τ j} → {y : Fin e2 // y ≠ j} :=
    fun y' => ⟨τ.symm y'.1, fun h => y'.2 ((τ.symm_apply_eq).mp h)⟩
  let Φ' : {y' : Fin e2 // y' ≠ τ j} → {x' : Fin e1 // x' ≠ σ i} :=
    fun y' => ⟨σ (Φ (toY y')).1, fun h => (Φ (toY y')).2 (σ.injective h)⟩
  refine ⟨Φ', ?_, ?_, ?_, ?_, ?_⟩
  · intro x'
    let x : {x : Fin e1 // x ≠ i} := ⟨σ.symm x'.1, fun h => x'.2 ((σ.symm_apply_eq).mp h)⟩
    have hbij : (Finset.univ.filter (fun y' => Φ' y' = x')).card =
        (Finset.univ.filter (fun y => Φ y = x)).card := by
      refine Finset.card_bij (fun y' _ => toY y') ?_ ?_ ?_
      · intro y' hy'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy' ⊢
        apply Subtype.ext
        have h1 : σ (Φ (toY y')).1 = x'.1 := congrArg Subtype.val hy'
        calc (Φ (toY y')).1 = σ.symm (σ (Φ (toY y')).1) := (σ.symm_apply_apply _).symm
          _ = σ.symm x'.1 := by rw [h1]
      · intro a _ b _ heq
        apply Subtype.ext
        exact τ.symm.injective (congrArg Subtype.val heq)
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨⟨τ y.1, fun h => y.2 (τ.injective h)⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          apply Subtype.ext
          dsimp [Φ']
          have hy' : toY ⟨τ y.1, fun h => y.2 (τ.injective h)⟩ = y := by
            apply Subtype.ext; exact τ.symm_apply_apply y.1
          rw [hy', hy]
          exact σ.apply_symm_apply x'.1
        · apply Subtype.ext; exact τ.symm_apply_apply y.1
    rw [hbij]
    exact hΦ x
  · rw [cellTrace_image_wreath hπeq]
    have hgi : (fun b : Finset α => b.image (g i j)) '' (Bt : Set (Finset α)) = (Bt : Set (Finset α)) := hg i j
    have hmem : (cellTrace B i j).image (g i j) ∈ (Bt : Set (Finset α)) := by
      rw [← hgi]
      exact ⟨cellTrace B i j, hBij, rfl⟩
    exact hmem
  · intro x' hx'
    have hxs : σ.symm x' ≠ i := fun h => hx' ((σ.symm_apply_eq).mp h)
    have hx'eq : x' = σ (σ.symm x') := (σ.apply_symm_apply x').symm
    rw [hx'eq, cellTrace_image_wreath hπeq, Finset.card_image_of_injective _ (g (σ.symm x') j).injective]
    exact hcol (σ.symm x') hxs
  · intro y'
    let y := toY y'
    have hy'eq : y'.1 = τ y.1 := (τ.apply_symm_apply y'.1).symm
    have hval : (Φ' y').1 = σ (Φ y).1 := rfl
    rw [hval, hy'eq, cellTrace_image_wreath hπeq, Finset.card_image_of_injective _ (g (Φ y).1 y.1).injective]
    exact hrest y
  · intro y' x' hx'
    let y := toY y'
    have hy'eq : y'.1 = τ y.1 := (τ.apply_symm_apply y'.1).symm
    have hx'eq : x' = σ (σ.symm x') := (σ.apply_symm_apply x').symm
    have hne : σ.symm x' ≠ (Φ y).1 := fun h => hx' ((σ.symm_apply_eq).mp h)
    rw [hx'eq, hy'eq, cellTrace_image_wreath hπeq, hemp y (σ.symm x') hne, Finset.image_empty]

private lemma wreathAut_inv {α : Type*} [Fintype α] [DecidableEq α]
    {Bt : Finset (Finset α)} {e1 e2 : ℕ}
    {π : Equiv.Perm (α × Fin e1 × Fin e2)} (hπ : π ∈ wreathAut Bt e1 e2) :
    π.symm ∈ wreathAut Bt e1 e2 := by
  rcases hπ with ⟨σ, τ, g, hg, hπeq⟩
  refine ⟨σ.symm, τ.symm, fun x y => (g (σ.symm x) (τ.symm y)).symm, ?_, ?_⟩
  · intro x y
    exact designAut_inv (hg (σ.symm x) (τ.symm y))
  · intro p x y
    apply π.injective
    rw [π.apply_symm_apply, hπeq]
    simp

private lemma wreathAut_subset_designAut {α : Type*} [Fintype α] [DecidableEq α]
    {Bt : Finset (Finset α)} {e1 e2 : ℕ} :
    wreathAut Bt e1 e2 ⊆ designAut (blocks Bt e1 e2) := by
  intro π hπ
  change (fun B => B.image π) '' blocks Bt e1 e2 = blocks Bt e1 e2
  ext B
  constructor
  · rintro ⟨B', hB', rfl⟩
    exact wreathAut_image_mem_blocks hπ hB'
  · intro hB
    exact ⟨B.image π.symm, wreathAut_image_mem_blocks (wreathAut_inv hπ) hB, image_image_symm π B⟩

-- Column and row-outside-col slice helpers
private def colSlice {α : Type*} [Fintype α] [DecidableEq α] {e1 e2 : ℕ}
    (B : Finset (α × Fin e1 × Fin e2)) (y : Fin e2) : Finset (α × Fin e1 × Fin e2) :=
  B.filter (fun u => u.2.2 = y)

private def rowOutSlice {α : Type*} [Fintype α] [DecidableEq α] {e1 e2 : ℕ}
    (B : Finset (α × Fin e1 × Fin e2)) (x : Fin e1) (j : Fin e2) : Finset (α × Fin e1 × Fin e2) :=
  B.filter (fun u => u.2.1 = x ∧ u.2.2 ≠ j)

private lemma card_colSlice {α : Type*} [Fintype α] [DecidableEq α] {e1 e2 : ℕ}
    (B : Finset (α × Fin e1 × Fin e2)) (y : Fin e2) :
    (colSlice B y).card = ∑ x : Fin e1, (cellTrace B x y).card := by
  have hbi : colSlice B y = Finset.univ.biUnion (fun x : Fin e1 => (colSlice B y).filter (fun u => u.2.1 = x)) := by
    ext u
    simp [colSlice]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin e1)) : Set (Fin e1))
      (fun x : Fin e1 => (colSlice B y).filter (fun u => u.2.1 = x)) := by
    intro x1 _ x2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  rw [hbi, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
  · intro u hu
    simp only [colSlice, cellTrace, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rcases hu with ⟨⟨hB, hy⟩, hx⟩
    rcases u with ⟨p, ux, uy⟩
    dsimp at hx hy
    subst hx; subst hy
    exact hB
  · intro u1 hu1 u2 hu2 h1
    simp only [colSlice, Finset.mem_filter] at hu1 hu2
    rcases u1 with ⟨p1, x1, y1⟩
    rcases u2 with ⟨p2, x2, y2⟩
    dsimp at h1 hu1 hu2
    subst h1
    rw [hu1.2, hu2.2, hu1.1.2, hu2.1.2]
  · intro p hp
    simp only [cellTrace, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨(p, x, y), by simp [colSlice, hp], rfl⟩

private lemma card_rowOutSlice {α : Type*} [Fintype α] [DecidableEq α] {e1 e2 : ℕ}
    (B : Finset (α × Fin e1 × Fin e2)) (x : Fin e1) (j : Fin e2) :
    (rowOutSlice B x j).card = ∑ y : {y : Fin e2 // y ≠ j}, (cellTrace B x y.1).card := by
  have hbi : rowOutSlice B x j =
      Finset.univ.biUnion (fun y : {y : Fin e2 // y ≠ j} => (rowOutSlice B x j).filter (fun u => u.2.2 = y.1)) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, rowOutSlice]
    constructor
    · rintro ⟨hB, hx, hy⟩
      exact ⟨⟨u.2.2, hy⟩, ⟨hB, hx, hy⟩, rfl⟩
    · rintro ⟨y, ⟨hB, hx, hy⟩, _⟩
      exact ⟨hB, hx, hy⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset {y : Fin e2 // y ≠ j}) : Set {y : Fin e2 // y ≠ j})
      (fun y : {y : Fin e2 // y ≠ j} => (rowOutSlice B x j).filter (fun u => u.2.2 = y.1)) := by
    intro y1 _ y2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (Subtype.ext (h1.2.symm.trans h2.2))
  rw [hbi, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
  · intro u hu
    simp only [rowOutSlice, cellTrace, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rcases hu with ⟨⟨hB, hx, _⟩, hy⟩
    rcases u with ⟨p, ux, uy⟩
    dsimp at hx hy
    subst hx; subst hy
    exact hB
  · intro u1 hu1 u2 hu2 h1
    simp only [rowOutSlice, Finset.mem_filter] at hu1 hu2
    rcases u1 with ⟨p1, x1, y1⟩
    rcases u2 with ⟨p2, x2, y2⟩
    dsimp at h1 hu1 hu2
    subst h1
    rw [hu1.1.2.1, hu2.1.2.1, hu1.2, hu2.2]
  · intro p hp
    simp only [cellTrace, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨(p, x, y.1), by simp [rowOutSlice, hp, y.2], rfl⟩

private lemma card_colSlice_eq_j {α : Type*} [Fintype α] [DecidableEq α]
    {Bt : Finset (Finset α)} {e1 e2 k : ℕ} (hk : ∀ b ∈ Bt, b.card = k)
    {i : Fin e1} {j : Fin e2} {B : Finset (α × Fin e1 × Fin e2)}
    (hB : B ∈ blocksAt Bt e1 e2 i j) :
    (colSlice B j).card = k + (e1 - 1) := by
  rcases hB with ⟨Φ, _, hBij, hcol, _, _⟩
  rw [card_colSlice]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [hk _ hBij]
  have hsum : ∑ x ∈ Finset.univ.erase i, (cellTrace B x j).card =
      ∑ _x ∈ Finset.univ.erase i, 1 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    exact hcol x (Finset.mem_erase.mp hx).1
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_fin]

private lemma card_colSlice_ne_j {α : Type*} [Fintype α] [DecidableEq α]
    {Bt : Finset (Finset α)} {e1 e2 : ℕ}
    {i : Fin e1} {j : Fin e2} {B : Finset (α × Fin e1 × Fin e2)}
    (hB : B ∈ blocksAt Bt e1 e2 i j) {y : Fin e2} (hy : y ≠ j) :
    (colSlice B y).card = 1 := by
  rcases hB with ⟨Φ, _, _, _, hrest, hemp⟩
  rw [card_colSlice]
  let x0 := (Φ ⟨y, hy⟩).1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x0)]
  rw [hrest ⟨y, hy⟩]
  have hsum : ∑ x ∈ Finset.univ.erase x0, (cellTrace B x y).card = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [hemp ⟨y, hy⟩ x (Finset.mem_erase.mp hx).1, Finset.card_empty]
  rw [hsum, add_zero]

private lemma card_rowOutSlice_eq_i {α : Type*} [Fintype α] [DecidableEq α]
    {Bt : Finset (Finset α)} {e1 e2 : ℕ}
    {i : Fin e1} {j : Fin e2} {B : Finset (α × Fin e1 × Fin e2)}
    (hB : B ∈ blocksAt Bt e1 e2 i j) :
    (rowOutSlice B i j).card = 0 := by
  rcases hB with ⟨Φ, _, _, _, _, hemp⟩
  rw [card_rowOutSlice]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [hemp y i (Φ y).2.symm, Finset.card_empty]

private lemma card_rowOutSlice_ne_i {α : Type*} [Fintype α] [DecidableEq α]
    {Bt : Finset (Finset α)} {e1 e2 : ℕ}
    {i : Fin e1} {j : Fin e2} {B : Finset (α × Fin e1 × Fin e2)}
    (hB : B ∈ blocksAt Bt e1 e2 i j) {x : Fin e1} (hx : x ≠ i) :
    (rowOutSlice B x j).card = (e2 - 1) / (e1 - 1) := by
  rcases hB with ⟨Φ, hΦ, _, _, hrest, hemp⟩
  rw [card_rowOutSlice]
  have hsum : ∑ y : {y : Fin e2 // y ≠ j}, (cellTrace B x y.1).card =
      ∑ y : {y : Fin e2 // y ≠ j}, (if Φ y = ⟨x, hx⟩ then 1 else 0) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : Φ y = ⟨x, hx⟩
    · rw [if_pos h]
      have hx' : x = (Φ y).1 := (congrArg Subtype.val h).symm
      rw [hx']
      exact hrest y
    · rw [if_neg h]
      have hne : x ≠ (Φ y).1 := fun heq => h (Subtype.ext heq.symm)
      rw [hemp y x hne, Finset.card_empty]
  rw [hsum, Finset.sum_boole, Nat.cast_id]
  exact hΦ ⟨x, hx⟩

private lemma blocksAt_unique_center {α : Type*} [Fintype α] [DecidableEq α]
    {Bt : Finset (Finset α)} {e1 e2 : ℕ}
    {B : Finset (α × Fin e1 × Fin e2)} {i j_x : Fin e1} {j j_y : Fin e2}
    (hB : B ∈ blocksAt Bt e1 e2 i j)
    (hcard : 2 ≤ (cellTrace B j_x j_y).card) :
    (j_x, j_y) = (i, j) := by
  rcases hB with ⟨Φ, _, _, hcol, hrest, hemp⟩
  by_cases hj : j_y = j
  · subst hj
    by_cases hi : j_x = i
    · exact Prod.ext hi rfl
    · have h1 := hcol j_x hi
      omega
  · by_cases hφ : j_x = (Φ ⟨j_y, hj⟩).1
    · have h1 := hrest ⟨j_y, hj⟩
      dsimp at h1
      rw [← hφ] at h1
      omega
    · have h0 := hemp ⟨j_y, hj⟩ j_x hφ
      dsimp at h0
      rw [h0, Finset.card_empty] at hcard
      omega

private def Adjacent {α : Type*} [Fintype α] [DecidableEq α]
    (Bt : Finset (Finset α)) (e1 e2 : ℕ) (u v : α × Fin e1 × Fin e2) : Prop :=
  ∃ B ∈ blocks Bt e1 e2, u ∈ B ∧ v ∉ B ∧ insert v (B.erase u) ∈ blocks Bt e1 e2

private lemma adjacent_iff {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {Bt : Finset (Finset α)} (hD : IsOneDesign Bt)
    {e1 e2 : ℕ} (he1 : 3 ≤ e1) (he2 : 2 ≤ e2) (hdvd : (e1 - 1) ∣ (e2 - 1))
    (u v : α × Fin e1 × Fin e2) :
    Adjacent Bt e1 e2 u v ↔ u ≠ v ∧ u.2 = v.2 := by
  rcases hD with ⟨⟨k, hk2, hk⟩, ⟨r, hr1, hr⟩⟩
  set m := (e2 - 1) / (e1 - 1)
  have hm_pos : 1 ≤ m := by
    have hmul : (e1 - 1) * m = e2 - 1 := Nat.mul_div_cancel' hdvd
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0, mul_zero] at hmul; omega
    · exact hpos
  constructor
  · rintro ⟨B, hB, hu, hv, hB'⟩
    have huv : u ≠ v := fun h => hv (h ▸ hu)
    refine ⟨huv, ?_⟩
    set B' := insert v (B.erase u)
    simp only [blocks, Set.mem_iUnion] at hB hB'
    rcases hB with ⟨i, j, hBij⟩
    rcases hB' with ⟨i', j', hB'ij⟩
    -- Step 1: j' = j
    have hj : j' = j := by
      by_contra hne
      have h1 : (colSlice B j').card = 1 := card_colSlice_ne_j hBij hne
      have h2 : (colSlice B' j').card = k + (e1 - 1) := card_colSlice_eq_j hk hB'ij
      have hsub : colSlice B' j' ⊆ insert v (colSlice B j') := by
        intro w hw
        simp only [colSlice, B', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase] at hw ⊢
        rcases hw.1 with rfl | ⟨_, hB⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hB, hw.2⟩
      have hle : (colSlice B' j').card ≤ (colSlice B j').card + 1 :=
        (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      rw [h1, h2] at hle
      omega
    subst j'
    -- Step 2: u.2.2 = v.2.2
    have hcol_eq : u.2.2 = v.2.2 := by
      by_contra hne
      by_cases hvj : v.2.2 = j
      · have huj : u.2.2 ≠ j := fun h => hne (h.trans hvj.symm)
        have h1 : (colSlice B u.2.2).card = 1 := card_colSlice_ne_j hBij huj
        have h2 : (colSlice B' u.2.2).card = 1 := card_colSlice_ne_j hB'ij huj
        have heq : colSlice B' u.2.2 = (colSlice B u.2.2).erase u := by
          ext w
          simp only [colSlice, B', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨hne', hBw⟩, hwy⟩
            · exact (hne hwy.symm).elim
            · exact ⟨hne', hBw, hwy⟩
          · rintro ⟨hne', hBw, hwy⟩
            exact ⟨Or.inr ⟨hne', hBw⟩, hwy⟩
        have hmem : u ∈ colSlice B u.2.2 := by simp [colSlice, hu]
        rw [heq, Finset.card_erase_of_mem hmem] at h2
        omega
      · have h1 : (colSlice B v.2.2).card = 1 := card_colSlice_ne_j hBij hvj
        have h2 : (colSlice B' v.2.2).card = 1 := card_colSlice_ne_j hB'ij hvj
        have heq : colSlice B' v.2.2 = insert v (colSlice B v.2.2) := by
          ext w
          simp only [colSlice, B', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨_, hBw⟩, hwy⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hBw, hwy⟩
          · rintro (rfl | ⟨hBw, hwy⟩)
            · exact ⟨Or.inl rfl, rfl⟩
            · exact ⟨Or.inr ⟨fun h => hne (h ▸ hwy), hBw⟩, hwy⟩
        have hnmem : v ∉ colSlice B v.2.2 := by simp [colSlice, hv]
        rw [heq, Finset.card_insert_of_notMem hnmem] at h2
        omega
    -- Step 3: i' = i
    have hi : i' = i := by
      by_cases huj : u.2.2 = j
      · have hvj : v.2.2 = j := hcol_eq.symm.trans huj
        have hrow : rowOutSlice B' i j = rowOutSlice B i j := by
          ext w
          simp only [rowOutSlice, B', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨_, hBw⟩, hwx, hwy⟩
            · exact (hwy hvj).elim
            · exact ⟨hBw, hwx, hwy⟩
          · rintro ⟨hBw, hwx, hwy⟩
            exact ⟨Or.inr ⟨fun h => hwy (h ▸ huj), hBw⟩, hwx, hwy⟩
        have h0 : (rowOutSlice B' i j).card = 0 := by
          rw [hrow]; exact card_rowOutSlice_eq_i hBij
        by_contra hne
        have hm' : (rowOutSlice B' i j).card = m := card_rowOutSlice_ne_i hB'ij (Ne.symm hne)
        omega
      · have hvj : v.2.2 ≠ j := fun h => huj (hcol_eq.trans h)
        have htr : cellTrace B' i' j = cellTrace B i' j := by
          ext p
          simp only [cellTrace, B', Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (heq | ⟨_, hB⟩)
            · exact (hvj (congrArg (fun t => t.2.2) heq).symm).elim
            · exact hB
          · intro hB
            exact Or.inr ⟨fun heq => huj (congrArg (fun t => t.2.2) heq).symm, hB⟩
        rcases hB'ij with ⟨_, _, hB'i'j, _, _, _⟩
        rcases hBij with ⟨_, _, _, hcolB, _, _⟩
        by_contra hne
        have h1 : (cellTrace B i' j).card = 1 := hcolB i' hne
        have h2 : (cellTrace B' i' j).card = k := hk _ hB'i'j
        rw [htr, h1] at h2
        omega
    subst i'
    -- Step 4: u.2.1 = v.2.1
    have hrow_eq : u.2.1 = v.2.1 := by
      by_contra hne
      by_cases huj : u.2.2 = j
      · have hvj : v.2.2 = j := hcol_eq.symm.trans huj
        have htr : cellTrace B' u.2.1 j = (cellTrace B u.2.1 j).erase u.1 := by
          ext p
          simp only [cellTrace, B', Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (heq | ⟨hne', hB⟩)
            · exact (hne (congrArg (fun t => t.2.1) heq)).elim
            · refine ⟨fun hp => hne' ?_, hB⟩
              rcases u with ⟨up, ux, uy⟩
              dsimp at hp huj
              rw [hp, huj]
          · rintro ⟨hp, hB⟩
            exact Or.inr ⟨fun heq => hp (congrArg Prod.fst heq), hB⟩
        have hmem : u.1 ∈ cellTrace B u.2.1 j := by
          simp only [cellTrace, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases u with ⟨up, ux, uy⟩
          dsimp at huj ⊢
          rwa [← huj]
        rcases hBij with ⟨_, _, hBij0, hcolB, _, _⟩
        rcases hB'ij with ⟨_, _, hB'ij0, hcolB', _, _⟩
        by_cases hui : u.2.1 = i
        · rw [hui] at htr hmem
          have h1 : (cellTrace B i j).card = k := hk _ hBij0
          have h2 : (cellTrace B' i j).card = k := hk _ hB'ij0
          rw [htr, Finset.card_erase_of_mem hmem, h1] at h2
          omega
        · have h1 : (cellTrace B u.2.1 j).card = 1 := hcolB u.2.1 hui
          have h2 : (cellTrace B' u.2.1 j).card = 1 := hcolB' u.2.1 hui
          rw [htr, Finset.card_erase_of_mem hmem, h1] at h2
          omega
      · have hui : u.2.1 ≠ i := by
          intro h
          have h0 : (rowOutSlice B i j).card = 0 := card_rowOutSlice_eq_i hBij
          have hmem : u ∈ rowOutSlice B i j := by simp [rowOutSlice, hu, h, huj]
          exact Finset.card_ne_zero_of_mem hmem h0
        have heq : rowOutSlice B' u.2.1 j = (rowOutSlice B u.2.1 j).erase u := by
          ext w
          simp only [rowOutSlice, B', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨hne', hBw⟩, hwx, hwy⟩
            · exact (hne hwx.symm).elim
            · exact ⟨hne', hBw, hwx, hwy⟩
          · rintro ⟨hne', hBw, hwx, hwy⟩
            exact ⟨Or.inr ⟨hne', hBw⟩, hwx, hwy⟩
        have hmem : u ∈ rowOutSlice B u.2.1 j := by simp [rowOutSlice, hu, huj]
        have h1 : (rowOutSlice B u.2.1 j).card = m := card_rowOutSlice_ne_i hBij hui
        have h2 : (rowOutSlice B' u.2.1 j).card = m := card_rowOutSlice_ne_i hB'ij hui
        rw [heq, Finset.card_erase_of_mem hmem, h1] at h2
        omega
    exact Prod.ext hrow_eq hcol_eq
  · rintro ⟨huv, hcell⟩
    rcases u with ⟨p, x, y⟩
    rcases v with ⟨q, x', y'⟩
    dsimp at hcell
    have hx' : x = x' := congrArg Prod.fst hcell
    have hy' : y = y' := congrArg Prod.snd hcell
    subst hx'; subst hy'
    have hpq : p ≠ q := fun h => huv (by rw [h])
    have hi : ∃ i : Fin e1, i ≠ x := by
      by_contra h
      push Not at h
      have h1 := Fintype.card_le_one_iff.mpr (fun a b => (h a).trans (h b).symm)
      rw [Fintype.card_fin] at h1
      omega
    rcases hi with ⟨i, hi⟩
    have hxi : x ≠ i := hi.symm
    have hBt_ne : ∃ B0, B0 ∈ Bt := by
      have hcard := hr p
      have hne : (Bt.filter (fun b => p ∈ b)).Nonempty :=
        Finset.card_pos.mp (by omega)
      rcases hne with ⟨B0, hB0⟩
      exact ⟨B0, (Finset.mem_filter.mp hB0).1⟩
    rcases hBt_ne with ⟨B0, hB0⟩
    rcases exists_isMToOne he1 he2 hdvd i y with ⟨Φ, hΦ⟩
    let B := mkBlock i y Φ B0 (fun _ => p) (fun _ => p)
    let B' := mkBlock i y Φ B0 (fun z => if z.1 = x then q else p) (fun _ => p)
    refine ⟨B, ?_, ?_, ?_, ?_⟩
    · simp only [blocks, Set.mem_iUnion]
      exact ⟨i, y, mkBlock_mem_blocksAt i y hΦ hB0 _ _⟩
    · simp [B, mkBlock, hxi]
    · simp [B, mkBlock, hxi, hpq.symm]
    · have hBeq : insert (q, x, y) (B.erase (p, x, y)) = B' := by
        ext ⟨w, wx, wy⟩
        simp only [B, B', mkBlock, Finset.mem_insert, Finset.mem_erase, Finset.mem_filter,
          Finset.mem_univ, true_and]
        by_cases hwx : wx = x
        · subst hwx
          by_cases hwy : wy = y
          · subst hwy
            simp [hxi]
          · simp [hwy]
        · simp [hwx]
      rw [hBeq]
      simp only [blocks, Set.mem_iUnion]
      exact ⟨i, y, mkBlock_mem_blocksAt i y hΦ hB0 _ _⟩

private lemma designAut_subset_wreathAut {α : Type*} [Fintype α] [DecidableEq α]
    {Bt : Finset (Finset α)} (hD : IsOneDesign Bt)
    {e1 e2 : ℕ} (he1 : 3 ≤ e1) (he2 : 2 ≤ e2) (hdvd : (e1 - 1) ∣ (e2 - 1)) :
    designAut (blocks Bt e1 e2) ⊆ wreathAut Bt e1 e2 := by
  intro π hπ
  by_cases hα : IsEmpty α
  · have hpi : π = Equiv.refl _ := Subsingleton.elim _ _
    subst hpi
    refine ⟨Equiv.refl _, Equiv.refl _, fun _ _ => Equiv.refl _, ?_, fun _ _ _ => rfl⟩
    intro _ _
    change (fun b : Finset α => b.image (Equiv.refl α)) '' (Bt : Set (Finset α)) = (Bt : Set (Finset α))
    ext b
    simp
  have : Nonempty α := not_isEmpty_iff.mp hα
  have hπ_inv : π.symm ∈ designAut (blocks Bt e1 e2) := designAut_inv hπ
  have hπ_mem : ∀ B, B ∈ blocks Bt e1 e2 ↔ B.image π ∈ blocks Bt e1 e2 := by
    intro B
    have h1 : (fun B => B.image π) '' blocks Bt e1 e2 = blocks Bt e1 e2 := hπ
    constructor
    · intro hB; rw [← h1]; exact ⟨B, hB, rfl⟩
    · intro hB
      have h2 : (fun B => B.image π.symm) '' blocks Bt e1 e2 = blocks Bt e1 e2 := hπ_inv
      have h3 : (B.image π).image π.symm ∈ blocks Bt e1 e2 := by
        rw [← h2]; exact ⟨B.image π, hB, rfl⟩
      rwa [image_symm_image] at h3
  have hπsymm_mem : ∀ B, B ∈ blocks Bt e1 e2 → B.image π.symm ∈ blocks Bt e1 e2 := by
    intro B hB
    exact (hπ_mem (B.image π.symm)).mpr (by rw [image_image_symm]; exact hB)
  -- π preserves Adjacent
  have hadj_π : ∀ u v, Adjacent Bt e1 e2 (π u) (π v) ↔ Adjacent Bt e1 e2 u v := by
    intro u v
    constructor
    · rintro ⟨B', hB', hu, hv, hB''⟩
      refine ⟨B'.image π.symm, hπsymm_mem B' hB', ?_, ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨π u, hu, π.symm_apply_apply u⟩
      · intro h
        rcases Finset.mem_image.mp h with ⟨w, hw, hwv⟩
        have hw' : w = π v := by rw [← hwv, π.apply_symm_apply]
        exact hv (hw' ▸ hw)
      · have heq : insert v ((B'.image π.symm).erase u) = (insert (π v) (B'.erase (π u))).image π.symm := by
          ext w
          simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_image]
          constructor
          · rintro (hw | ⟨hwu, w', hw', hw⟩)
            · exact ⟨π v, Or.inl rfl, by rw [hw, π.symm_apply_apply]⟩
            · exact ⟨w', Or.inr ⟨fun h => hwu (by rw [← hw, h, π.symm_apply_apply]), hw'⟩, hw⟩
          · rintro ⟨w', hw' | ⟨hwu, hw'⟩, hw⟩
            · exact Or.inl (by rw [← hw, hw', π.symm_apply_apply])
            · exact Or.inr ⟨fun h => hwu (π.symm.injective (by rw [hw, h, π.symm_apply_apply])),
                ⟨w', hw', hw⟩⟩
        rw [heq]
        exact hπsymm_mem _ hB''
    · rintro ⟨B, hB, hu, hv, hB'⟩
      refine ⟨B.image π, (hπ_mem B).mp hB, Finset.mem_image_of_mem π hu, ?_, ?_⟩
      · intro h
        rcases Finset.mem_image.mp h with ⟨w, hw, hwv⟩
        exact hv (π.injective hwv ▸ hw)
      · have heq : insert (π v) ((B.image π).erase (π u)) = (insert v (B.erase u)).image π := by
          ext w
          simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_image]
          constructor
          · rintro (rfl | ⟨hwu, w', hw', rfl⟩)
            · exact ⟨v, Or.inl rfl, rfl⟩
            · exact ⟨w', Or.inr ⟨fun h => hwu (by rw [h]), hw'⟩, rfl⟩
          · rintro ⟨w', rfl | ⟨hwu, hw'⟩, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨fun h => hwu (π.injective h), ⟨w', hw', rfl⟩⟩
        rw [heq]
        exact (hπ_mem _).mp hB'
  -- π preserves cells
  have hcell_π : ∀ u v, (π u).2 = (π v).2 ↔ u.2 = v.2 := by
    intro u v
    by_cases huv : u = v
    · subst huv; simp
    · have hpuv : π u ≠ π v := fun h => huv (π.injective h)
      have h1 := adjacent_iff hD he1 he2 hdvd (π u) (π v)
      have h2 := adjacent_iff hD he1 he2 hdvd u v
      rw [hadj_π] at h1
      tauto
  -- Define cell permutation ψ and cell maps g
  let p0 : α := Classical.arbitrary α
  let ψ_toFun : Fin e1 × Fin e2 → Fin e1 × Fin e2 := fun c => (π (p0, c)).2
  let ψ_invFun : Fin e1 × Fin e2 → Fin e1 × Fin e2 := fun c => (π.symm (p0, c)).2
  have hπ_snd : ∀ p x y, (π (p, x, y)).2 = ψ_toFun (x, y) := fun p x y =>
    (hcell_π (p, x, y) (p0, x, y)).mpr rfl
  have hπsymm_snd : ∀ p x y, (π.symm (p, x, y)).2 = ψ_invFun (x, y) := fun p x y =>
    (hcell_π (π.symm (p, x, y)) (π.symm (p0, x, y))).mp (by simp)
  let ψ : Equiv.Perm (Fin e1 × Fin e2) :=
    { toFun := ψ_toFun
      invFun := ψ_invFun
      left_inv := fun ⟨x, y⟩ => by
        dsimp [ψ_toFun, ψ_invFun]
        have h := hπsymm_snd (π (p0, x, y)).1 (π (p0, x, y)).2.1 (π (p0, x, y)).2.2
        have heq : ((π (p0, x, y)).1, (π (p0, x, y)).2.1, (π (p0, x, y)).2.2) = π (p0, x, y) := rfl
        rw [heq, π.symm_apply_apply] at h
        exact h.symm
      right_inv := fun ⟨x, y⟩ => by
        dsimp [ψ_toFun, ψ_invFun]
        have h := hπ_snd (π.symm (p0, x, y)).1 (π.symm (p0, x, y)).2.1 (π.symm (p0, x, y)).2.2
        have heq : ((π.symm (p0, x, y)).1, (π.symm (p0, x, y)).2.1, (π.symm (p0, x, y)).2.2) =
            π.symm (p0, x, y) := rfl
        rw [heq, π.apply_symm_apply] at h
        exact h.symm }
  let g : Fin e1 → Fin e2 → Equiv.Perm α := fun x y =>
    { toFun := fun p => (π (p, x, y)).1
      invFun := fun q => (π.symm (q, (ψ (x, y)).1, (ψ (x, y)).2)).1
      left_inv := fun p => by
        have hsnd := hπ_snd p x y
        have heq : ((π (p, x, y)).1, (ψ (x, y)).1, (ψ (x, y)).2) = π (p, x, y) :=
          Prod.ext rfl (Prod.ext (congrArg Prod.fst hsnd).symm (congrArg Prod.snd hsnd).symm)
        dsimp only
        rw [heq, π.symm_apply_apply]
      right_inv := fun q => by
        have hsnd := hπsymm_snd q (ψ (x, y)).1 (ψ (x, y)).2
        have hinv : ψ_invFun (ψ (x, y)) = (x, y) := ψ.symm_apply_apply (x, y)
        rw [hinv] at hsnd
        have heq : ((π.symm (q, (ψ (x, y)).1, (ψ (x, y)).2)).1, x, y) =
            π.symm (q, (ψ (x, y)).1, (ψ (x, y)).2) :=
          Prod.ext rfl (Prod.ext (congrArg Prod.fst hsnd).symm (congrArg Prod.snd hsnd).symm)
        dsimp only
        rw [heq, π.apply_symm_apply] }
  have hπ_form : ∀ p x y, π (p, x, y) = (g x y p, (ψ (x, y)).1, (ψ (x, y)).2) := fun p x y =>
    Prod.ext rfl (Prod.ext (congrArg Prod.fst (hπ_snd p x y)) (congrArg Prod.snd (hπ_snd p x y)))
  have htrace_π : ∀ B x y, cellTrace (B.image π) (ψ (x, y)).1 (ψ (x, y)).2 =
      (cellTrace B x y).image (g x y) := by
    intro B x y
    ext p'
    simp only [cellTrace, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨⟨p, x0, y0⟩, hmem, heq⟩
      rw [hπ_form] at heq
      have hc : ψ (x0, y0) = ψ (x, y) := Prod.ext (congrArg (fun t => t.2.1) heq) (congrArg (fun t => t.2.2) heq)
      have hxy := ψ.injective hc
      have hx : x0 = x := congrArg Prod.fst hxy
      have hy : y0 = y := congrArg Prod.snd hxy
      subst hx; subst hy
      exact ⟨p, hmem, congrArg Prod.fst heq⟩
    · rintro ⟨p, hmem, rfl⟩
      exact ⟨(p, x, y), hmem, hπ_form p x y⟩
  rcases hD with ⟨⟨k, hk2, hk⟩, ⟨r, hr1, hr⟩⟩
  have hBt_ne : ∃ B0, B0 ∈ Bt := by
    have hcard := hr p0
    rcases Finset.card_pos.mp (by omega : 0 < (Bt.filter (fun b => p0 ∈ b)).card) with ⟨B0, hB0⟩
    exact ⟨B0, (Finset.mem_filter.mp hB0).1⟩
  rcases hBt_ne with ⟨B0_wit, hB0_wit⟩
  -- π maps blocksAt i j into blocksAt (ψ (i, j)).1 (ψ (i, j)).2
  have hblocksAt_map : ∀ i j B, B ∈ blocksAt Bt e1 e2 i j →
      B.image π ∈ blocksAt Bt e1 e2 (ψ (i, j)).1 (ψ (i, j)).2 := by
    intro i j B hB
    have hBmem : B.image π ∈ blocks Bt e1 e2 := (hπ_mem B).mp (by
      simp only [blocks, Set.mem_iUnion]; exact ⟨i, j, hB⟩)
    simp only [blocks, Set.mem_iUnion] at hBmem
    rcases hBmem with ⟨i', j', hB'⟩
    have hcard_ge : 2 ≤ (cellTrace (B.image π) (ψ (i, j)).1 (ψ (i, j)).2).card := by
      rw [htrace_π, Finset.card_image_of_injective _ (g i j).injective]
      rcases hB with ⟨_, _, hBij, _, _, _⟩
      rw [hk _ hBij]; exact hk2
    have hψeq := blocksAt_unique_center hB' hcard_ge
    rw [congrArg Prod.fst hψeq, congrArg Prod.snd hψeq]
    exact hB'
  -- And π.symm maps blocksAt (ψ (i, j)).1 (ψ (i, j)).2 back into blocksAt i j
  have hblocksAt_inv : ∀ i j B', B' ∈ blocksAt Bt e1 e2 (ψ (i, j)).1 (ψ (i, j)).2 →
      B'.image π.symm ∈ blocksAt Bt e1 e2 i j := by
    intro i j B' hB'
    have hBmem : B'.image π.symm ∈ blocks Bt e1 e2 :=
      hπsymm_mem B' (by simp only [blocks, Set.mem_iUnion]; exact ⟨_, _, hB'⟩)
    simp only [blocks, Set.mem_iUnion] at hBmem
    rcases hBmem with ⟨i0, j0, hB0⟩
    have hmap := hblocksAt_map i0 j0 (B'.image π.symm) hB0
    rw [image_image_symm] at hmap
    have hcard_ge : 2 ≤ (cellTrace B' (ψ (i0, j0)).1 (ψ (i0, j0)).2).card := by
      rcases hmap with ⟨_, _, hBij0, _, _, _⟩
      rw [hk _ hBij0]; exact hk2
    have hψeq : ψ (i0, j0) = ψ (i, j) := blocksAt_unique_center hB' hcard_ge
    have h0eq := ψ.injective hψeq
    have hi0 : i0 = i := congrArg Prod.fst h0eq
    have hj0 : j0 = j := congrArg Prod.snd h0eq
    subst i0; subst j0
    exact hB0
  -- Characterization of column j: (∀ B ∈ blocksAt i j, cellTrace B x y ≠ ∅) ↔ y = j
  have hcol_char : ∀ i j x y, (∀ B ∈ blocksAt Bt e1 e2 i j, cellTrace B x y ≠ ∅) ↔ y = j := by
    intro i j x y
    constructor
    · intro hall
      by_contra hy
      by_cases hxi : x = i
      · rcases exists_isMToOne he1 he2 hdvd i j with ⟨Φ, hΦ⟩
        let B := mkBlock i j Φ B0_wit (fun _ => p0) (fun _ => p0)
        have hB := mkBlock_mem_blocksAt i j hΦ hB0_wit (fun _ => p0) (fun _ => p0)
        have hne_i : x ≠ (Φ ⟨y, hy⟩).1 := by rw [hxi]; exact (Φ ⟨y, hy⟩).2.symm
        have hemp := cellTrace_mkBlock_empty i j Φ B0_wit (fun _ => p0) (fun _ => p0) ⟨y, hy⟩ hne_i
        exact hall B hB hemp
      · rcases exists_isMToOne_ne he1 he2 hdvd i j ⟨y, hy⟩ ⟨x, hxi⟩ with ⟨Φ, hΦ, hne⟩
        let B := mkBlock i j Φ B0_wit (fun _ => p0) (fun _ => p0)
        have hB := mkBlock_mem_blocksAt i j hΦ hB0_wit (fun _ => p0) (fun _ => p0)
        have hne' : x ≠ (Φ ⟨y, hy⟩).1 := fun h => hne (Subtype.ext h.symm)
        have hemp := cellTrace_mkBlock_empty i j Φ B0_wit (fun _ => p0) (fun _ => p0) ⟨y, hy⟩ hne'
        exact hall B hB hemp
    · rintro rfl B hB
      rcases hB with ⟨_, _, hBij, hcol, _, _⟩
      by_cases hxi : x = i
      · subst hxi
        intro hemp
        have := hk _ hBij
        rw [hemp, Finset.card_empty] at this
        omega
      · intro hemp
        have := hcol x hxi
        rw [hemp, Finset.card_empty] at this
        omega
  -- Characterization of row i  {(i, j)}: (∀ B ∈ blocksAt i j, cellTrace B x y = ∅) ↔ x = i ∧ y ≠ j
  have hrow_char : ∀ i j x y, (∀ B ∈ blocksAt Bt e1 e2 i j, cellTrace B x y = ∅) ↔ x = i ∧ y ≠ j := by
    intro i j x y
    constructor
    · intro hall
      have hy : y ≠ j := by
        intro hyj
        rcases exists_isMToOne he1 he2 hdvd i j with ⟨Φ, hΦ⟩
        let B := mkBlock i j Φ B0_wit (fun _ => p0) (fun _ => p0)
        have hB := mkBlock_mem_blocksAt i j hΦ hB0_wit (fun _ => p0) (fun _ => p0)
        exact (hcol_char i j x y).mpr hyj B hB (hall B hB)
      refine ⟨?_, hy⟩
      by_contra hxi
      rcases exists_isMToOne_with he1 he2 hdvd i j ⟨y, hy⟩ ⟨x, hxi⟩ with ⟨Φ, hΦ, hval⟩
      let B := mkBlock i j Φ B0_wit (fun _ => p0) (fun _ => p0)
      have hB := mkBlock_mem_blocksAt i j hΦ hB0_wit (fun _ => p0) (fun _ => p0)
      have htr := cellTrace_mkBlock_rest i j Φ B0_wit (fun _ => p0) (fun _ => p0) ⟨y, hy⟩
      rw [hval] at htr
      have := hall B hB
      rw [htr] at this
      exact Finset.singleton_ne_empty p0 this
    · rintro ⟨rfl, hy⟩ B hB
      rcases hB with ⟨Φ, _, _, _, _, hemp⟩
      exact hemp ⟨y, hy⟩ x (Φ ⟨y, hy⟩).2.symm
  -- ψ preserves columns and rows
  have hψ_col : ∀ i j x, (ψ (x, j)).2 = (ψ (i, j)).2 := by
    intro i j x
    rw [← hcol_char (ψ (i, j)).1 (ψ (i, j)).2 (ψ (x, j)).1 (ψ (x, j)).2]
    intro B' hB'
    have hB := hblocksAt_inv i j B' hB'
    have hne := (hcol_char i j x j).mpr rfl (B'.image π.symm) hB
    rw [← image_image_symm π B', htrace_π]
    exact (Finset.image_nonempty.mpr (Finset.nonempty_iff_ne_empty.mpr hne)).ne_empty
  have hψ_row : ∀ i j y, (ψ (i, y)).1 = (ψ (i, j)).1 := by
    intro i j y
    by_cases hy : y = j
    · rw [hy]
    · have hall : ∀ B' ∈ blocksAt Bt e1 e2 (ψ (i, j)).1 (ψ (i, j)).2,
          cellTrace B' (ψ (i, y)).1 (ψ (i, y)).2 = ∅ := by
        intro B' hB'
        have hB := hblocksAt_inv i j B' hB'
        have hemp := (hrow_char i j i y).mpr ⟨rfl, hy⟩ (B'.image π.symm) hB
        rw [← image_image_symm π B', htrace_π, hemp, Finset.image_empty]
      exact ((hrow_char (ψ (i, j)).1 (ψ (i, j)).2 (ψ (i, y)).1 (ψ (i, y)).2).mp hall).1
  -- Construct σ and τ
  let x_zero : Fin e1 := ⟨0, by omega⟩
  let y_zero : Fin e2 := ⟨0, by omega⟩
  have hσ_inj : Function.Injective (fun x : Fin e1 => (ψ (x, y_zero)).1) := by
    intro x1 x2 h
    have hc : ψ (x1, y_zero) = ψ (x2, y_zero) := Prod.ext h (hψ_col x2 y_zero x1)
    exact congrArg Prod.fst (ψ.injective hc)
  have hτ_inj : Function.Injective (fun y : Fin e2 => (ψ (x_zero, y)).2) := by
    intro y1 y2 h
    have hc : ψ (x_zero, y1) = ψ (x_zero, y2) := Prod.ext (hψ_row x_zero y2 y1) h
    exact congrArg Prod.snd (ψ.injective hc)
  let σ : Equiv.Perm (Fin e1) := Equiv.ofBijective _ ((Finite.injective_iff_bijective).mp hσ_inj)
  let τ : Equiv.Perm (Fin e2) := Equiv.ofBijective _ ((Finite.injective_iff_bijective).mp hτ_inj)
  refine ⟨σ, τ, g, ?_, ?_⟩
  · intro i j
    change (fun b : Finset α => b.image (g i j)) '' (Bt : Set (Finset α)) = (Bt : Set (Finset α))
    ext b
    constructor
    · rintro ⟨b0, hb0, rfl⟩
      rcases exists_isMToOne he1 he2 hdvd i j with ⟨Φ, hΦ⟩
      let B := mkBlock i j Φ b0 (fun _ => p0) (fun _ => p0)
      have hB := mkBlock_mem_blocksAt i j hΦ hb0 (fun _ => p0) (fun _ => p0)
      have hB' := hblocksAt_map i j B hB
      rcases hB' with ⟨_, _, hBij', _, _, _⟩
      rw [htrace_π, cellTrace_mkBlock_ij] at hBij'
      exact hBij'
    · intro hb
      rcases exists_isMToOne he1 he2 hdvd (ψ (i, j)).1 (ψ (i, j)).2 with ⟨Φ', hΦ'⟩
      let B' := mkBlock (ψ (i, j)).1 (ψ (i, j)).2 Φ' b (fun _ => p0) (fun _ => p0)
      have hB' := mkBlock_mem_blocksAt (ψ (i, j)).1 (ψ (i, j)).2 hΦ' hb (fun _ => p0) (fun _ => p0)
      have hB0 := hblocksAt_inv i j B' hB'
      rcases hB0 with ⟨_, _, hB0ij, _, _, _⟩
      refine ⟨cellTrace (B'.image π.symm) i j, hB0ij, ?_⟩
      dsimp only; rw [← htrace_π, image_image_symm, cellTrace_mkBlock_ij]
  · intro p x y
    rw [hπ_form]
    exact Prod.ext rfl (Prod.ext (hψ_row x y_zero y) (hψ_col x_zero y x))

theorem main_proof : type_of% @OMA.S_amarra_devillers_praeger_conjecture_5_6.main := by
  intro α _ _ Bt hD e1 e2 he1 he2 hdvd
  exact Set.Subset.antisymm
    (designAut_subset_wreathAut hD he1 he2 hdvd)
    wreathAut_subset_designAut

end Proof_amarra_devillers_praeger_conjecture_5_6

theorem OMA.solution : type_of% @OMA.S_amarra_devillers_praeger_conjecture_5_6.main :=
  Proof_amarra_devillers_praeger_conjecture_5_6.main_proof

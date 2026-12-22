import OMAReductions.R_opg_mso_alternation_hierarchy_over_pictures_R1

-- Credit: @dynamicwebpaige

/-!
# Proof of `H1` for `opg-mso-alternation-hierarchy-over-pictures.R1`

Proves strictness of the first two levels of the MSO quantifier alternation hierarchy over
nonempty square pictures (`OMA.R_opg_mso_alternation_hierarchy_over_pictures_R1.H1`):

1. **Level `k = 0` (`Σ₁ ⊋ FO`, monochrome pictures `colors = 1`)**:
   * Constructs an explicit `Σ₁` sentence `upper0` (with one existential monadic predicate)
     expressing `Even side` on nonempty monochrome square pictures.
   * Proves via a 1D-factored Ehrenfeucht-Fraisse game (`AxisEquiv` lifted to `GridEquiv`) that
     every first-order sentence of quantifier depth `r` agrees on `m × m` and `(m + 1) × (m + 1)`
     monochrome squares once `m ≥ 2 * 3 ^ r + 2`, separating `Even m` from `Odd (m + 1)`.
2. **Level `k = 1` (`Σ₂ ⊋ Σ₁`, binary pictures `colors = 2`)**:
   * Constructs an explicit `Π₁ ⊆ Σ₂` sentence `upper1` (`widths = [0, 7]`) expressing that
     `side` is even and the top half and bottom half of the `side × side` square picture are
     identical.
   * Proves a self-contained Hanf locality theorem for finite marked grids: if two marked
     `n × n` pictures have a bijection preserving `4 ^ r`-neighborhood profiles, then they
     satisfy the same first-order sentences of quantifier depth at most `r`.
   * Applies pigeonhole (`Fintype.exists_ne_map_eq_of_card_lt`) over the `2 ^ (2 * m ^ 2)`
     symmetric `(2 * m) × (2 * m)` pictures against the `2 ^ O(m)` pairs of middle-band
     configurations and bottom-half `4 ^ r`-profile histograms to glue two distinct halves into
     a non-symmetric picture still accepted by any candidate `Σ₁` sentence.
-/

namespace OMAProof.MSOPictures

open OMA.S_opg_mso_alternation_hierarchy_over_pictures
open FirstOrder FirstOrder.Language

/-! ### Section 1: First-order building blocks over `pixelLanguage` -/

private abbrev PVar {colors marks l : ℕ} (i : Fin l) :
    (pixelLanguage colors marks).Term (Empty ⊕ Fin l) :=
  Term.var (.inr i)

private def termIdx {colors marks l : ℕ} :
    (pixelLanguage colors marks).Term (Empty ⊕ Fin l) → Fin l
  | .var (.inl e) => nomatch e
  | .var (.inr i) => i
  | .func f _ => nomatch f

private lemma term_realize_eq {side colors marks l : ℕ}
    {P : Picture side colors} {marking : Fin marks → Set (Pixel side)}
    (t : (pixelLanguage colors marks).Term (Empty ⊕ Fin l))
    (v : Empty → Pixel side) (xs : Fin l → Pixel side) :
    let _ := pixelStructure P marking
    t.realize (Sum.elim v xs) = xs (termIdx t) := by
  let _ := pixelStructure P marking
  cases t with
  | var u =>
    cases u with
    | inl e => exact Empty.elim e
    | inr i => rfl
  | func f _ => exact Empty.elim f

private def qdepth {colors marks : ℕ} :
    ∀ {l : ℕ}, (pixelLanguage colors marks).BoundedFormula Empty l → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp f₁ f₂ => max (qdepth f₁) (qdepth f₂)
  | _, .all f => qdepth f + 1

private def fHoriz {c m l : ℕ} (i j : Fin l) :
    (pixelLanguage c m).BoundedFormula Empty l :=
  BoundedFormula.rel (L := pixelLanguage c m) PixelRelation.horizontal ![PVar i, PVar j]

private def fVert {c m l : ℕ} (i j : Fin l) :
    (pixelLanguage c m).BoundedFormula Empty l :=
  BoundedFormula.rel (L := pixelLanguage c m) PixelRelation.vertical ![PVar i, PVar j]

private def fColor {c m l : ℕ} (col : Fin c) (i : Fin l) :
    (pixelLanguage c m).BoundedFormula Empty l :=
  BoundedFormula.rel (L := pixelLanguage c m) (PixelRelation.color col) ![PVar i]

private def fMark {c m l : ℕ} (idx : Fin m) (i : Fin l) :
    (pixelLanguage c m).BoundedFormula Empty l :=
  BoundedFormula.rel (L := pixelLanguage c m) (PixelRelation.mark idx) ![PVar i]

private def fEq {c m l : ℕ} (i j : Fin l) :
    (pixelLanguage c m).BoundedFormula Empty l :=
  (PVar i).bdEqual (PVar j)

private lemma realize_fHoriz {side c m l : ℕ} {P : Picture side c}
    {marking : Fin m → Set (Pixel side)} {v : Empty → Pixel side} {xs : Fin l → Pixel side}
    (i j : Fin l) :
    let _ := pixelStructure P marking
    (fHoriz (c := c) (m := m) i j).Realize v xs ↔
      (xs i).1 = (xs j).1 ∧ (xs i).2.val + 1 = (xs j).2.val :=
  Iff.rfl

private lemma realize_fVert {side c m l : ℕ} {P : Picture side c}
    {marking : Fin m → Set (Pixel side)} {v : Empty → Pixel side} {xs : Fin l → Pixel side}
    (i j : Fin l) :
    let _ := pixelStructure P marking
    (fVert (c := c) (m := m) i j).Realize v xs ↔
      (xs i).2 = (xs j).2 ∧ (xs i).1.val + 1 = (xs j).1.val :=
  Iff.rfl

private lemma realize_fColor {side c m l : ℕ} {P : Picture side c}
    {marking : Fin m → Set (Pixel side)} {v : Empty → Pixel side} {xs : Fin l → Pixel side}
    (col : Fin c) (i : Fin l) :
    let _ := pixelStructure P marking
    (fColor (c := c) (m := m) col i).Realize v xs ↔ P (xs i) = col :=
  Iff.rfl

private lemma realize_fMark {side c m l : ℕ} {P : Picture side c}
    {marking : Fin m → Set (Pixel side)} {v : Empty → Pixel side} {xs : Fin l → Pixel side}
    (idx : Fin m) (i : Fin l) :
    let _ := pixelStructure P marking
    (fMark (c := c) (m := m) idx i).Realize v xs ↔ xs i ∈ marking idx :=
  Iff.rfl

private lemma realize_fEq {side c m l : ℕ} {P : Picture side c}
    {marking : Fin m → Set (Pixel side)} {v : Empty → Pixel side} {xs : Fin l → Pixel side}
    (i j : Fin l) :
    let _ := pixelStructure P marking
    (fEq (c := c) (m := m) i j).Realize v xs ↔ xs i = xs j :=
  Iff.rfl

private def fTopRow {c m l : ℕ} (i : Fin l) :
    (pixelLanguage c m).BoundedFormula Empty l :=
  (fVert (Fin.last l) i.castSucc).ex.not

private def fBotRow {c m l : ℕ} (i : Fin l) :
    (pixelLanguage c m).BoundedFormula Empty l :=
  (fVert i.castSucc (Fin.last l)).ex.not

private def fLeftCol {c m l : ℕ} (i : Fin l) :
    (pixelLanguage c m).BoundedFormula Empty l :=
  (fHoriz (Fin.last l) i.castSucc).ex.not

private def fRightCol {c m l : ℕ} (i : Fin l) :
    (pixelLanguage c m).BoundedFormula Empty l :=
  (fHoriz i.castSucc (Fin.last l)).ex.not

private def fDiagDR {c m l : ℕ} (i j : Fin l) :
    (pixelLanguage c m).BoundedFormula Empty l :=
  (fVert i.castSucc (Fin.last l) ⊓ fHoriz (Fin.last l) j.castSucc).ex

private def fDiagDL {c m l : ℕ} (i j : Fin l) :
    (pixelLanguage c m).BoundedFormula Empty l :=
  (fVert i.castSucc (Fin.last l) ⊓ fHoriz j.castSucc (Fin.last l)).ex

private lemma realize_fTopRow {side c m l : ℕ} {P : Picture side c}
    {marking : Fin m → Set (Pixel side)} {v : Empty → Pixel side} {xs : Fin l → Pixel side}
    (i : Fin l) :
    let _ := pixelStructure P marking
    (fTopRow (c := c) (m := m) i).Realize v xs ↔ (xs i).1.val = 0 := by
  let _ := pixelStructure P marking
  simp only [fTopRow, BoundedFormula.realize_not, BoundedFormula.realize_ex, realize_fVert,
    Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · intro h
    by_contra hne
    apply h
    refine ⟨(⟨(xs i).1.val - 1, by omega⟩, (xs i).2), rfl, ?_⟩
    dsimp only
    omega
  · rintro h ⟨y, _, hy⟩
    omega

private lemma realize_fBotRow {side c m l : ℕ} {P : Picture side c}
    {marking : Fin m → Set (Pixel side)} {v : Empty → Pixel side} {xs : Fin l → Pixel side}
    (i : Fin l) :
    let _ := pixelStructure P marking
    (fBotRow (c := c) (m := m) i).Realize v xs ↔ (xs i).1.val + 1 = side := by
  let _ := pixelStructure P marking
  simp only [fBotRow, BoundedFormula.realize_not, BoundedFormula.realize_ex, realize_fVert,
    Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · intro h
    by_contra hne
    apply h
    refine ⟨(⟨(xs i).1.val + 1, by omega⟩, (xs i).2), rfl, rfl⟩
  · rintro h ⟨y, _, hy⟩
    omega

private lemma realize_fLeftCol {side c m l : ℕ} {P : Picture side c}
    {marking : Fin m → Set (Pixel side)} {v : Empty → Pixel side} {xs : Fin l → Pixel side}
    (i : Fin l) :
    let _ := pixelStructure P marking
    (fLeftCol (c := c) (m := m) i).Realize v xs ↔ (xs i).2.val = 0 := by
  let _ := pixelStructure P marking
  simp only [fLeftCol, BoundedFormula.realize_not, BoundedFormula.realize_ex, realize_fHoriz,
    Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · intro h
    by_contra hne
    apply h
    refine ⟨((xs i).1, ⟨(xs i).2.val - 1, by omega⟩), rfl, ?_⟩
    dsimp only
    omega
  · rintro h ⟨y, _, hy⟩
    omega

private lemma realize_fRightCol {side c m l : ℕ} {P : Picture side c}
    {marking : Fin m → Set (Pixel side)} {v : Empty → Pixel side} {xs : Fin l → Pixel side}
    (i : Fin l) :
    let _ := pixelStructure P marking
    (fRightCol (c := c) (m := m) i).Realize v xs ↔ (xs i).2.val + 1 = side := by
  let _ := pixelStructure P marking
  simp only [fRightCol, BoundedFormula.realize_not, BoundedFormula.realize_ex, realize_fHoriz,
    Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · intro h
    by_contra hne
    apply h
    refine ⟨((xs i).1, ⟨(xs i).2.val + 1, by omega⟩), rfl, rfl⟩
  · rintro h ⟨y, _, hy⟩
    omega

private lemma realize_fDiagDR {side c m l : ℕ} {P : Picture side c}
    {marking : Fin m → Set (Pixel side)} {v : Empty → Pixel side} {xs : Fin l → Pixel side}
    (i j : Fin l) :
    let _ := pixelStructure P marking
    (fDiagDR (c := c) (m := m) i j).Realize v xs ↔
      (xs i).1.val + 1 = (xs j).1.val ∧ (xs i).2.val + 1 = (xs j).2.val := by
  let _ := pixelStructure P marking
  simp only [fDiagDR, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_fVert,
    realize_fHoriz, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨u, ⟨hu2, hu1⟩, ⟨hu1', hu2'⟩⟩
    exact ⟨by rw [← hu1']; exact hu1, by rw [hu2]; exact hu2'⟩
  · rintro ⟨h1, h2⟩
    exact ⟨((xs j).1, (xs i).2), ⟨rfl, h1⟩, ⟨rfl, h2⟩⟩

private lemma realize_fDiagDL {side c m l : ℕ} {P : Picture side c}
    {marking : Fin m → Set (Pixel side)} {v : Empty → Pixel side} {xs : Fin l → Pixel side}
    (i j : Fin l) :
    let _ := pixelStructure P marking
    (fDiagDL (c := c) (m := m) i j).Realize v xs ↔
      (xs i).1.val + 1 = (xs j).1.val ∧ (xs j).2.val + 1 = (xs i).2.val := by
  let _ := pixelStructure P marking
  simp only [fDiagDL, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_fVert,
    realize_fHoriz, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨u, ⟨hu2, hu1⟩, ⟨hu1', hu2'⟩⟩
    exact ⟨by rw [hu1']; exact hu1, by rw [hu2]; exact hu2'⟩
  · rintro ⟨h1, h2⟩
    exact ⟨((xs j).1, (xs i).2), ⟨rfl, h1⟩, ⟨rfl, h2⟩⟩

private lemma snoc1_zero {α : Type*} (xs : Fin 0 → α) (x : α) :
    (Fin.snoc xs x : Fin 1 → α) (0 : Fin 1) = x := by
  have h0 : (0 : Fin 1) = Fin.last 0 := rfl
  rw [h0, Fin.snoc_last]

private lemma snoc2_zero {α : Type*} (xs : Fin 0 → α) (x y : α) :
    (Fin.snoc (Fin.snoc xs x : Fin 1 → α) y : Fin 2 → α) (0 : Fin 2) = x := by
  have h0 : (0 : Fin 2) = Fin.castSucc (0 : Fin 1) := rfl
  rw [h0, Fin.snoc_castSucc, snoc1_zero]

private lemma snoc2_one {α : Type*} (xs : Fin 0 → α) (x y : α) :
    (Fin.snoc (Fin.snoc xs x : Fin 1 → α) y : Fin 2 → α) (1 : Fin 2) = y := by
  have h1 : (1 : Fin 2) = Fin.last 1 := rfl
  rw [h1, Fin.snoc_last]

/-! ### Section 2: Level `k = 0` (`Σ₁ ⊋ FO` over monochrome square pictures) -/

private def upper0Matrix : (pixelLanguage 1 1).Sentence :=
  (((fTopRow (0 : Fin 1) ⊓ fLeftCol (0 : Fin 1)).imp (fMark (0 : Fin 1) (0 : Fin 1))).all) ⊓
  (((fVert (0 : Fin 2) (1 : Fin 2)).imp
      ((fMark (0 : Fin 1) (0 : Fin 2)).iff (fMark (0 : Fin 1) (1 : Fin 2)).not)).all.all) ⊓
  (((fBotRow (0 : Fin 1)).imp (fMark (0 : Fin 1) (0 : Fin 1)).not).all)

private def upper0 : SigmaSentence 1 1 where
  widths := [1]
  blockCount := rfl
  matrix := upper0Matrix

private lemma upper0_holds_iff {side : ℕ} (hside : 0 < side) (P : Picture side 1) :
    upper0.Holds P ↔ Even side := by
  unfold SigmaSentence.Holds upper0 realizePrefix
  dsimp only [List.sum_cons, List.sum_nil, add_zero, Bool.not_true, ↓reduceIte]
  constructor
  · rintro ⟨sets, hmat⟩
    let _ := pixelStructure P (Fin.addCases sets Fin.elim0)
    change upper0Matrix.Realize (Pixel side) at hmat
    simp only [Sentence.Realize, Formula.Realize, upper0Matrix, BoundedFormula.realize_inf,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_iff,
      BoundedFormula.realize_not, realize_fTopRow, realize_fLeftCol, realize_fBotRow,
      realize_fVert, realize_fMark, snoc1_zero, snoc2_zero, snoc2_one] at hmat
    have h1 : ∀ x : Pixel side, x.1.val = 0 ∧ x.2.val = 0 → x ∈ sets 0 := by
      intro x hx
      simpa [Fin.addCases] using hmat.1.1 x hx
    have h2 : ∀ x y : Pixel side,
        x.2 = y.2 ∧ x.1.val + 1 = y.1.val → (x ∈ sets 0 ↔ y ∉ sets 0) := by
      intro x y hxy
      simpa [Fin.addCases] using hmat.1.2 x y hxy
    have h3 : ∀ x : Pixel side, x.1.val + 1 = side → x ∉ sets 0 := by
      intro x hx
      simpa [Fin.addCases] using hmat.2 x hx
    let c0 : Fin side := ⟨0, hside⟩
    have hrow : ∀ r : ℕ, (hr : r < side) → ((⟨r, hr⟩, c0) ∈ sets 0 ↔ Even r) := by
      intro r
      induction r with
      | zero =>
        intro hr
        exact ⟨fun _ => Even.zero, fun _ => h1 (⟨0, hr⟩, c0) ⟨rfl, rfl⟩⟩
      | succ r ih =>
        intro hr
        have hstep := h2 (⟨r, by omega⟩, c0) (⟨r + 1, hr⟩, c0) ⟨rfl, rfl⟩
        have ihr := ih (by omega)
        rw [Nat.even_add_one]
        tauto
    have hlast := h3 (⟨side - 1, by omega⟩, c0) (by dsimp only; omega)
    have hne : ¬ Even (side - 1) := by
      rwa [← hrow (side - 1) (by omega)]
    rw [Nat.even_iff] at hne ⊢
    omega
  · intro heven
    refine ⟨fun _ => {p : Pixel side | Even p.1.val}, ?_⟩
    let _ := pixelStructure P (Fin.addCases (fun _ : Fin 1 => {p : Pixel side | Even p.1.val}) Fin.elim0)
    change upper0Matrix.Realize (Pixel side)
    simp only [Sentence.Realize, Formula.Realize, upper0Matrix, BoundedFormula.realize_inf,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_iff,
      BoundedFormula.realize_not, realize_fTopRow, realize_fLeftCol, realize_fBotRow,
      realize_fVert, realize_fMark, snoc1_zero, snoc2_zero, snoc2_one]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx
      simp [Fin.addCases, hx.1]
    · intro x y hxy
      have hflip : Even x.1.val ↔ ¬ Even y.1.val := by
        rw [← hxy.2, Nat.even_add_one, not_not]
      simpa [Fin.addCases] using hflip
    · intro x hx
      have hodd : ¬ Even x.1.val := by
        rw [Nat.even_iff] at heven ⊢
        omega
      simpa [Fin.addCases] using hodd

/-- 1D threshold-distance Ehrenfeucht-Fraisse equivalence up to radius `3 ^ k` (inclusive) on
`Fin m` and `Fin n`, matching exact distances to both endpoints and pairwise order/differences. -/
private def AxisEquiv (m n k : ℕ) {l : ℕ} (a : Fin l → Fin m) (b : Fin l → Fin n) : Prop :=
  (∀ i : Fin l, ((a i).val ≤ 3 ^ k ∨ (b i).val ≤ 3 ^ k) → (a i).val = (b i).val) ∧
  (∀ i : Fin l, (m - 1 - (a i).val ≤ 3 ^ k ∨ n - 1 - (b i).val ≤ 3 ^ k) →
    m - 1 - (a i).val = n - 1 - (b i).val) ∧
  (∀ i j : Fin l,
    ((a i).val ≤ (a j).val ↔ (b i).val ≤ (b j).val) ∧
    (((a i).val ≤ (a j).val ∧ (a j).val - (a i).val ≤ 3 ^ k) ∨
     ((b i).val ≤ (b j).val ∧ (b j).val - (b i).val ≤ 3 ^ k) →
      (a j).val - (a i).val = (b j).val - (b i).val))

private lemma axisEquiv_symm {m n k l : ℕ} {a : Fin l → Fin m} {b : Fin l → Fin n}
    (h : AxisEquiv m n k a b) : AxisEquiv n m k b a := by
  rcases h with ⟨hl, hr, hp⟩
  refine ⟨fun i hi => (hl i hi.symm).symm, fun i hi => (hr i hi.symm).symm, fun i j => ?_⟩
  rcases hp i j with ⟨ho, hd⟩
  exact ⟨ho.symm, fun h' => (hd h'.symm).symm⟩

private lemma axisEquiv_step {m n k l : ℕ} {a : Fin l → Fin m} {b : Fin l → Fin n}
    (hm : 2 * 3 ^ (k + 1) + 2 ≤ m) (hn : 2 * 3 ^ (k + 1) + 2 ≤ n)
    (heq : AxisEquiv m n (k + 1) a b) (x : Fin m) :
    ∃ y : Fin n, AxisEquiv m n k (Fin.snoc a x) (Fin.snoc b y) := by
  set D : ℕ := 3 ^ k
  have hD : 1 ≤ D := Nat.one_le_pow k 3 (by omega)
  have h3D : 3 ^ (k + 1) = 3 * D := by rw [pow_succ]; ring
  rcases heq with ⟨hl, hr, hp⟩
  rw [h3D] at hl hr hp hm hn
  -- Helper packaging the verification of `AxisEquiv m n k (Fin.snoc a x) (Fin.snoc b y)`
  have build : ∀ y : Fin n,
      ((x.val ≤ D ∨ y.val ≤ D) → x.val = y.val) →
      ((m - 1 - x.val ≤ D ∨ n - 1 - y.val ≤ D) → m - 1 - x.val = n - 1 - y.val) →
      (∀ i : Fin l,
        ((a i).val ≤ x.val ↔ (b i).val ≤ y.val) ∧
        (x.val ≤ (a i).val ↔ y.val ≤ (b i).val) ∧
        (((a i).val ≤ x.val ∧ x.val - (a i).val ≤ D) ∨
         ((b i).val ≤ y.val ∧ y.val - (b i).val ≤ D) →
          x.val - (a i).val = y.val - (b i).val) ∧
        ((x.val ≤ (a i).val ∧ (a i).val - x.val ≤ D) ∨
         (y.val ≤ (b i).val ∧ (b i).val - y.val ≤ D) →
          (a i).val - x.val = (b i).val - y.val)) →
      AxisEquiv m n k (Fin.snoc a x) (Fin.snoc b y) := by
    intro y hyl hyr hyp
    refine ⟨?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · intro hi
        simp only [Fin.snoc_last] at hi ⊢
        exact hyl hi
      · intro hi
        simp only [Fin.snoc_castSucc] at hi ⊢
        exact hl j (by rcases hi with h | h <;> [left; right] <;> omega)
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · intro hi
        simp only [Fin.snoc_last] at hi ⊢
        exact hyr hi
      · intro hi
        simp only [Fin.snoc_castSucc] at hi ⊢
        exact hr j (by rcases hi with h | h <;> [left; right] <;> omega)
    · intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp only [Fin.snoc_last, le_refl, Nat.sub_self, implies_true, and_self]
        · simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact ⟨(hyp j').2.1, (hyp j').2.2.2⟩
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact ⟨(hyp i').1, (hyp i').2.2.1⟩
        · simp only [Fin.snoc_castSucc]
          rcases hp i' j' with ⟨ho, hd⟩
          exact ⟨ho, fun h' => hd (by rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [left; right] <;> omega)⟩
  -- Case A: close to left boundary
  by_cases hA : x.val ≤ D
  · refine ⟨⟨x.val, by omega⟩, build ⟨x.val, by omega⟩ ?_ ?_ ?_⟩
    · intro _; rfl
    · intro h; exfalso; dsimp only at h; omega
    · intro i
      by_cases hi : (a i).val ≤ 3 * D ∨ (b i).val ≤ 3 * D
      · have hia := hl i hi
        dsimp only
        refine ⟨by omega, by omega, by omega, by omega⟩
      · dsimp only
        refine ⟨by omega, by omega, by omega, by omega⟩
  -- Case B: close to right boundary
  by_cases hB : m - 1 - x.val ≤ D
  · refine ⟨⟨n - 1 - (m - 1 - x.val), by omega⟩, build ⟨n - 1 - (m - 1 - x.val), by omega⟩ ?_ ?_ ?_⟩
    · intro h; exfalso; dsimp only at h; omega
    · intro _; dsimp only; omega
    · intro i
      by_cases hi : m - 1 - (a i).val ≤ 3 * D ∨ n - 1 - (b i).val ≤ 3 * D
      · have hia := hr i hi
        dsimp only
        refine ⟨by omega, by omega, by omega, by omega⟩
      · dsimp only
        refine ⟨by omega, by omega, by omega, by omega⟩
  -- Case C: close on the right of some `a i₀`
  by_cases hC : ∃ i₀ : Fin l, (a i₀).val ≤ x.val ∧ x.val - (a i₀).val ≤ D
  · rcases hC with ⟨i₀, hle, hdiff⟩
    have hy_lt : (b i₀).val + (x.val - (a i₀).val) < n := by
      by_cases hrb : n - 1 - (b i₀).val ≤ 3 * D
      · have := hr i₀ (Or.inr hrb); omega
      · omega
    let y : Fin n := ⟨(b i₀).val + (x.val - (a i₀).val), hy_lt⟩
    refine ⟨y, build y ?_ ?_ ?_⟩
    · intro h
      have hbi : (b i₀).val ≤ 3 * D := by dsimp only [y] at h; omega
      have := hl i₀ (Or.inr hbi)
      dsimp only [y]; omega
    · intro h
      have hrb : n - 1 - (b i₀).val ≤ 3 * D := by dsimp only [y] at h; omega
      have := hr i₀ (Or.inr hrb)
      dsimp only [y]; omega
    · intro i
      rcases hp i₀ i with ⟨ho1, hd1⟩
      rcases hp i i₀ with ⟨ho2, hd2⟩
      by_cases hnear :
          ((a i₀).val ≤ (a i).val ∧ (a i).val - (a i₀).val ≤ 3 * D) ∨
          ((b i₀).val ≤ (b i).val ∧ (b i).val - (b i₀).val ≤ 3 * D)
      · have := hd1 hnear
        dsimp only [y]
        refine ⟨by omega, by omega, by omega, by omega⟩
      · by_cases hnear2 :
            ((a i).val ≤ (a i₀).val ∧ (a i₀).val - (a i).val ≤ 3 * D) ∨
            ((b i).val ≤ (b i₀).val ∧ (b i₀).val - (b i).val ≤ 3 * D)
        · have := hd2 hnear2
          dsimp only [y]
          refine ⟨by omega, by omega, by omega, by omega⟩
        · dsimp only [y]
          refine ⟨by omega, by omega, by omega, by omega⟩
  -- Case D: close on the left of some `a i₀`
  by_cases hDcase : ∃ i₀ : Fin l, x.val ≤ (a i₀).val ∧ (a i₀).val - x.val ≤ D
  · rcases hDcase with ⟨i₀, hle, hdiff⟩
    have hbi_ge : (a i₀).val - x.val ≤ (b i₀).val := by
      by_cases hlb : (b i₀).val ≤ 3 * D
      · have := hl i₀ (Or.inr hlb); omega
      · omega
    let y : Fin n := ⟨(b i₀).val - ((a i₀).val - x.val), by omega⟩
    refine ⟨y, build y ?_ ?_ ?_⟩
    · intro h
      have hbi : (b i₀).val ≤ 3 * D := by dsimp only [y] at h; omega
      have := hl i₀ (Or.inr hbi)
      dsimp only [y]; omega
    · intro h
      have hrb : n - 1 - (b i₀).val ≤ 3 * D := by dsimp only [y] at h; omega
      have := hr i₀ (Or.inr hrb)
      dsimp only [y]; omega
    · intro i
      rcases hp i₀ i with ⟨ho1, hd1⟩
      rcases hp i i₀ with ⟨ho2, hd2⟩
      by_cases hnear :
          ((a i₀).val ≤ (a i).val ∧ (a i).val - (a i₀).val ≤ 3 * D) ∨
          ((b i₀).val ≤ (b i).val ∧ (b i).val - (b i₀).val ≤ 3 * D)
      · have := hd1 hnear
        dsimp only [y]
        refine ⟨by omega, by omega, by omega, by omega⟩
      · by_cases hnear2 :
            ((a i).val ≤ (a i₀).val ∧ (a i₀).val - (a i).val ≤ 3 * D) ∨
            ((b i).val ≤ (b i₀).val ∧ (b i₀).val - (b i).val ≤ 3 * D)
        · have := hd2 hnear2
          dsimp only [y]
          refine ⟨by omega, by omega, by omega, by omega⟩
        · dsimp only [y]
          refine ⟨by omega, by omega, by omega, by omega⟩
  -- Case E: far from both boundaries and from every `a i`
  · have hfar : ∀ i : Fin l, ((a i).val + D < x.val) ∨ (x.val + D < (a i).val) := by
      intro i
      push Not at hC hDcase
      by_cases hle : (a i).val ≤ x.val
      · left; have := hC i hle; omega
      · right; have := hDcase i (by omega); omega
    let loIdx : Finset (Fin l) := Finset.univ.filter (fun i => (a i).val < x.val)
    let lo : ℕ := loIdx.sup (fun i => (b i).val)
    have hlo_bound : ∀ i : Fin l, (a i).val < x.val → (b i).val ≤ lo := by
      intro i hi
      exact Finset.le_sup (f := fun j => (b j).val) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    have hlo_witness : lo = 0 ∨ ∃ i₀ : Fin l, (a i₀).val < x.val ∧ (b i₀).val = lo := by
      by_cases hne : loIdx.Nonempty
      · rcases Finset.exists_mem_eq_sup loIdx hne (fun i => (b i).val) with ⟨i₀, hi₀, heq0⟩
        right
        exact ⟨i₀, (Finset.mem_filter.mp hi₀).2, heq0.symm⟩
      · left
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp [lo, hne]
    have hlo_right : lo + 2 * D + 2 ≤ n - 1 := by
      rcases hlo_witness with h0 | ⟨i₀, hi₀, heq0⟩
      · omega
      · have hf := hfar i₀
        have hgap : 2 * D + 2 ≤ m - 1 - (a i₀).val := by omega
        by_cases hrb : n - 1 - (b i₀).val ≤ 3 * D
        · have := hr i₀ (Or.inr hrb); omega
        · omega
    let y : Fin n := ⟨lo + D + 1, by omega⟩
    refine ⟨y, build y ?_ ?_ ?_⟩
    · intro h; exfalso; dsimp only [y] at h; omega
    · intro h; exfalso; dsimp only [y] at h; omega
    · intro i
      rcases hfar i with hlt | hgt
      · have hbi : (b i).val ≤ lo := hlo_bound i (by omega)
        dsimp only [y]
        refine ⟨by omega, by omega, by omega, by omega⟩
      · have hbi_gt : lo + 2 * D + 2 ≤ (b i).val := by
          rcases hlo_witness with h0 | ⟨i₀, hi₀, heq0⟩
          · by_cases hlb : (b i).val ≤ 3 * D
            · have := hl i (Or.inr hlb); omega
            · omega
          · have hf₀ := hfar i₀
            rcases hp i₀ i with ⟨ho, hd⟩
            have hbi₀_lt : (b i₀).val ≤ (b i).val := ho.mp (by omega)
            by_cases hdiff : (b i).val - (b i₀).val ≤ 3 * D
            · have := hd (Or.inr ⟨hbi₀_lt, hdiff⟩); omega
            · omega
        dsimp only [y]
        refine ⟨by omega, by omega, by omega, by omega⟩

private def GridEquiv (m n k : ℕ) {l : ℕ} (p : Fin l → Pixel m) (q : Fin l → Pixel n) : Prop :=
  AxisEquiv m n k (fun i => (p i).1) (fun i => (q i).1) ∧
  AxisEquiv m n k (fun i => (p i).2) (fun i => (q i).2)

private lemma gridEquiv_step {m n k l : ℕ} {p : Fin l → Pixel m} {q : Fin l → Pixel n}
    (hm : 2 * 3 ^ (k + 1) + 2 ≤ m) (hn : 2 * 3 ^ (k + 1) + 2 ≤ n)
    (heq : GridEquiv m n (k + 1) p q) (x : Pixel m) :
    ∃ y : Pixel n, GridEquiv m n k (Fin.snoc p x) (Fin.snoc q y) := by
  rcases axisEquiv_step hm hn heq.1 x.1 with ⟨y1, hy1⟩
  rcases axisEquiv_step hm hn heq.2 x.2 with ⟨y2, hy2⟩
  refine ⟨(y1, y2), ?_, ?_⟩
  · convert hy1 using 1 <;>
      · ext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  · convert hy2 using 1 <;>
      · ext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

private lemma gridEquiv_symm {m n k l : ℕ} {p : Fin l → Pixel m} {q : Fin l → Pixel n}
    (h : GridEquiv m n k p q) : GridEquiv n m k q p :=
  ⟨axisEquiv_symm h.1, axisEquiv_symm h.2⟩

private lemma axisEquiv_eq_iff {m n k l : ℕ} {a : Fin l → Fin m} {b : Fin l → Fin n}
    (h : AxisEquiv m n k a b) (i j : Fin l) :
    a i = a j ↔ b i = b j := by
  rcases h.2.2 i j with ⟨ho1, _⟩
  rcases h.2.2 j i with ⟨ho2, _⟩
  constructor <;> intro heq <;> apply Fin.ext
  · have h1 : (b i).val ≤ (b j).val := ho1.mp (by rw [heq])
    have h2 : (b j).val ≤ (b i).val := ho2.mp (by rw [heq])
    omega
  · have h1 : (a i).val ≤ (a j).val := ho1.mpr (by rw [heq])
    have h2 : (a j).val ≤ (a i).val := ho2.mpr (by rw [heq])
    omega

private lemma axisEquiv_succ_iff {m n k l : ℕ} {a : Fin l → Fin m} {b : Fin l → Fin n}
    (h : AxisEquiv m n k a b) (i j : Fin l) :
    (a i).val + 1 = (a j).val ↔ (b i).val + 1 = (b j).val := by
  have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
  rcases h.2.2 i j with ⟨ho, hd⟩
  constructor
  · intro hs
    have hle : (b i).val ≤ (b j).val := ho.mp (by omega)
    have hdiff := hd (Or.inl ⟨by omega, by omega⟩)
    omega
  · intro hs
    have hle : (a i).val ≤ (a j).val := ho.mpr (by omega)
    have hdiff := hd (Or.inr ⟨by omega, by omega⟩)
    omega

private lemma gridEquiv_realize {m n l : ℕ}
    (φ : (pixelLanguage 1 0).BoundedFormula Empty l)
    {k : ℕ} (hk : qdepth φ ≤ k)
    (hm : 2 * 3 ^ k + 2 ≤ m) (hn : 2 * 3 ^ k + 2 ≤ n)
    (P₁ : Picture m 1) (P₂ : Picture n 1)
    {p : Fin l → Pixel m} {q : Fin l → Pixel n}
    (heq : GridEquiv m n k p q)
    (v₁ : Empty → Pixel m) (v₂ : Empty → Pixel n) :
    (letI := pixelStructure P₁ Fin.elim0; φ.Realize v₁ p) ↔
    (letI := pixelStructure P₂ Fin.elim0; φ.Realize v₂ q) := by
  induction φ generalizing k with
  | falsum => rfl
  | equal t₁ t₂ =>
    change (letI := pixelStructure P₁ Fin.elim0; t₁.realize (Sum.elim v₁ p) = t₂.realize (Sum.elim v₁ p)) ↔
      (letI := pixelStructure P₂ Fin.elim0; t₁.realize (Sum.elim v₂ q) = t₂.realize (Sum.elim v₂ q))
    rw [term_realize_eq t₁ v₁ p, term_realize_eq t₂ v₁ p,
      term_realize_eq t₁ v₂ q, term_realize_eq t₂ v₂ q]
    simp only [Prod.ext_iff, axisEquiv_eq_iff heq.1, axisEquiv_eq_iff heq.2]
  | rel R ts =>
    cases R with
    | horizontal =>
      change (letI := pixelStructure P₁ Fin.elim0;
          ((ts 0).realize (Sum.elim v₁ p)).1 = ((ts 1).realize (Sum.elim v₁ p)).1 ∧
          ((ts 0).realize (Sum.elim v₁ p)).2.val + 1 = ((ts 1).realize (Sum.elim v₁ p)).2.val) ↔
        (letI := pixelStructure P₂ Fin.elim0;
          ((ts 0).realize (Sum.elim v₂ q)).1 = ((ts 1).realize (Sum.elim v₂ q)).1 ∧
          ((ts 0).realize (Sum.elim v₂ q)).2.val + 1 = ((ts 1).realize (Sum.elim v₂ q)).2.val)
      rw [term_realize_eq (ts 0) v₁ p, term_realize_eq (ts 1) v₁ p,
        term_realize_eq (ts 0) v₂ q, term_realize_eq (ts 1) v₂ q]
      exact and_congr (axisEquiv_eq_iff heq.1 _ _) (axisEquiv_succ_iff heq.2 _ _)
    | vertical =>
      change (letI := pixelStructure P₁ Fin.elim0;
          ((ts 0).realize (Sum.elim v₁ p)).2 = ((ts 1).realize (Sum.elim v₁ p)).2 ∧
          ((ts 0).realize (Sum.elim v₁ p)).1.val + 1 = ((ts 1).realize (Sum.elim v₁ p)).1.val) ↔
        (letI := pixelStructure P₂ Fin.elim0;
          ((ts 0).realize (Sum.elim v₂ q)).2 = ((ts 1).realize (Sum.elim v₂ q)).2 ∧
          ((ts 0).realize (Sum.elim v₂ q)).1.val + 1 = ((ts 1).realize (Sum.elim v₂ q)).1.val)
      rw [term_realize_eq (ts 0) v₁ p, term_realize_eq (ts 1) v₁ p,
        term_realize_eq (ts 0) v₂ q, term_realize_eq (ts 1) v₂ q]
      exact and_congr (axisEquiv_eq_iff heq.2 _ _) (axisEquiv_succ_iff heq.1 _ _)
    | color c =>
      change (letI := pixelStructure P₁ Fin.elim0; P₁ ((ts 0).realize (Sum.elim v₁ p)) = c) ↔
        (letI := pixelStructure P₂ Fin.elim0; P₂ ((ts 0).realize (Sum.elim v₂ q)) = c)
      exact ⟨fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
    | mark idx => exact Fin.elim0 idx
  | imp f₁ f₂ ih₁ ih₂ =>
    simp only [qdepth, max_le_iff] at hk
    exact imp_congr (ih₁ hk.1 hm hn heq) (ih₂ hk.2 hm hn heq)
  | all f ih =>
    cases k with
    | zero => simp [qdepth] at hk
    | succ k' =>
      simp only [qdepth, Nat.succ_le_succ_iff] at hk
      have hpow : 3 ^ k' ≤ 3 ^ (k' + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k')
      have hm' : 2 * 3 ^ k' + 2 ≤ m := by omega
      have hn' : 2 * 3 ^ k' + 2 ≤ n := by omega
      constructor
      · intro h y
        rcases gridEquiv_step hn hm (gridEquiv_symm heq) y with ⟨x, hxy⟩
        exact (ih hk hm' hn' (gridEquiv_symm hxy)).mp (h x)
      · intro h x
        rcases gridEquiv_step hm hn heq x with ⟨y, hxy⟩
        exact (ih hk hm' hn' hxy).mpr (h y)

private lemma gridEquiv_sentence_iff {m n : ℕ}
    (φ : (pixelLanguage 1 0).Sentence)
    (hm : 2 * 3 ^ qdepth φ + 2 ≤ m) (hn : 2 * 3 ^ qdepth φ + 2 ≤ n)
    (P₁ : Picture m 1) (P₂ : Picture n 1) :
    (letI := pixelStructure P₁ Fin.elim0; φ.Realize (Pixel m)) ↔
    (letI := pixelStructure P₂ Fin.elim0; φ.Realize (Pixel n)) := by
  have h0 : GridEquiv m n (qdepth φ) default default :=
    ⟨⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
     ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
  exact gridEquiv_realize φ le_rfl hm hn P₁ P₂ h0 default default

private lemma level_zero :
    ∃ colors : ℕ, 0 < colors ∧
      ∃ upper : SigmaSentence colors 1, ∀ lower : SigmaSentence colors 0,
        ∃ side : ℕ, 0 < side ∧ ∃ P : Picture side colors,
          ¬ (upper.Holds P ↔ lower.Holds P) := by
  refine ⟨1, by omega, upper0, ?_⟩
  intro lower
  rcases lower with ⟨widths, hlen, matrix⟩
  cases widths with
  | cons _ _ => simp at hlen
  | nil =>
    let matrix0 : (pixelLanguage 1 0).Sentence := matrix
    set r : ℕ := qdepth matrix0
    let m : ℕ := 2 * 3 ^ r + 2
    let n : ℕ := m + 1
    let Pm : Picture m 1 := fun _ => 0
    let Pn : Picture n 1 := fun _ => 0
    have hlower :
        (⟨[], hlen, matrix⟩ : SigmaSentence 1 0).Holds Pm ↔
        (⟨[], hlen, matrix⟩ : SigmaSentence 1 0).Holds Pn := by
      unfold SigmaSentence.Holds realizePrefix
      exact gridEquiv_sentence_iff matrix0 (le_refl m) (Nat.le_succ m) Pm Pn
    have hm_even : Even m := ⟨3 ^ r + 1, by dsimp only [m]; ring⟩
    have hn_odd : ¬ Even n := by
      dsimp only [n]
      rw [Nat.even_add_one]
      exact not_not.mpr hm_even
    have hum : upper0.Holds Pm := (upper0_holds_iff (by omega) Pm).mpr hm_even
    have hun : ¬ upper0.Holds Pn := by
      rw [upper0_holds_iff (by omega) Pn]
      exact hn_odd
    by_cases hlm : (⟨[], hlen, matrix⟩ : SigmaSentence 1 0).Holds Pm
    · exact ⟨n, by omega, Pn, fun hiff => hun (hiff.mpr (hlower.mp hlm))⟩
    · exact ⟨m, by omega, Pm, fun hiff => hlm (hiff.mp hum)⟩

/-! ### Section 3: Level `k = 1` (`Σ₂ ⊋ Σ₁` over binary square pictures) -/

/-! #### Section 3A: Explicit `Π₁ ⊆ Σ₂` sentence for symmetric even-sided square pictures -/

private abbrev mD1 : Fin 7 := 0
private abbrev mD2 : Fin 7 := 1
private abbrev mCm : Fin 7 := 2
private abbrev mD3 : Fin 7 := 3
private abbrev mR1 : Fin 7 := 4
private abbrev mR2 : Fin 7 := 5
private abbrev mC  : Fin 7 := 6

private def fIsMainDiag : (pixelLanguage 2 7).Sentence :=
  (((fTopRow (0 : Fin 1) ⊔ fLeftCol (0 : Fin 1)).imp
      ((fMark mD1 (0 : Fin 1)).iff (fTopRow (0 : Fin 1) ⊓ fLeftCol (0 : Fin 1)))).all) ⊓
  (((fDiagDR (0 : Fin 2) (1 : Fin 2)).imp
      ((fMark mD1 (0 : Fin 2)).iff (fMark mD1 (1 : Fin 2)))).all.all)

private def fIsAntiDiag : (pixelLanguage 2 7).Sentence :=
  (((fTopRow (0 : Fin 1) ⊔ fRightCol (0 : Fin 1)).imp
      ((fMark mD2 (0 : Fin 1)).iff (fTopRow (0 : Fin 1) ⊓ fRightCol (0 : Fin 1)))).all) ⊓
  (((fDiagDL (0 : Fin 2) (1 : Fin 2)).imp
      ((fMark mD2 (0 : Fin 2)).iff (fMark mD2 (1 : Fin 2)))).all.all)

private def fOddSide : (pixelLanguage 2 7).Sentence :=
  (fMark mD1 (0 : Fin 1) ⊓ fMark mD2 (0 : Fin 1)).ex

private def fMidMeet : (pixelLanguage 2 7).Sentence :=
  (fMark mD1 (0 : Fin 2) ⊓ fMark mD2 (1 : Fin 2) ⊓
    fHoriz (0 : Fin 2) (1 : Fin 2) ⊓ fMark mCm (1 : Fin 2)).ex.ex

private def fIsSingleCol (idx : Fin 7) : (pixelLanguage 2 7).Sentence :=
  ((fTopRow (0 : Fin 1) ⊓ fMark idx (0 : Fin 1)).ex) ⊓
  (((fTopRow (0 : Fin 2) ⊓ fTopRow (1 : Fin 2) ⊓
      fMark idx (0 : Fin 2) ⊓ fMark idx (1 : Fin 2)).imp (fEq (0 : Fin 2) (1 : Fin 2))).all.all) ⊓
  (((fVert (0 : Fin 2) (1 : Fin 2)).imp
      ((fMark idx (0 : Fin 2)).iff (fMark idx (1 : Fin 2)))).all.all)

private def fIsShiftedDiag : (pixelLanguage 2 7).Sentence :=
  ((fLeftCol (0 : Fin 1) ⊓ fMark mD3 (0 : Fin 1)).ex) ⊓
  (((fLeftCol (0 : Fin 2) ⊓ fLeftCol (1 : Fin 2) ⊓
      fMark mD3 (0 : Fin 2) ⊓ fMark mD3 (1 : Fin 2)).imp (fEq (0 : Fin 2) (1 : Fin 2))).all.all) ⊓
  (((fTopRow (0 : Fin 1) ⊓ (fLeftCol (0 : Fin 1)).not).imp (fMark mD3 (0 : Fin 1)).not).all) ⊓
  (((fDiagDR (0 : Fin 2) (1 : Fin 2)).imp
      ((fMark mD3 (0 : Fin 2)).iff (fMark mD3 (1 : Fin 2)))).all.all)

private def fIsRowFromLeft : (pixelLanguage 2 7).Sentence :=
  (((fLeftCol (0 : Fin 1)).imp ((fMark mR1 (0 : Fin 1)).iff (fMark mD3 (0 : Fin 1)))).all) ⊓
  (((fHoriz (0 : Fin 2) (1 : Fin 2)).imp
      ((fMark mR1 (0 : Fin 2)).iff (fMark mR1 (1 : Fin 2)))).all.all)

private def fIsRowFromMid : (pixelLanguage 2 7).Sentence :=
  ((fMark mD3 (0 : Fin 1) ⊓ fMark mCm (0 : Fin 1)).ex) ⊓
  (((fMark mCm (0 : Fin 1)).imp ((fMark mR2 (0 : Fin 1)).iff (fMark mD3 (0 : Fin 1)))).all) ⊓
  (((fHoriz (0 : Fin 2) (1 : Fin 2)).imp
      ((fMark mR2 (0 : Fin 2)).iff (fMark mR2 (1 : Fin 2)))).all.all)

private def fMismatch : (pixelLanguage 2 7).Sentence :=
  (fMark mR1 (0 : Fin 2) ⊓ fMark mC (0 : Fin 2) ⊓
    fMark mR2 (1 : Fin 2) ⊓ fMark mC (1 : Fin 2) ⊓
    ((fColor (0 : Fin 2) (0 : Fin 2) ⊓ fColor (1 : Fin 2) (1 : Fin 2)) ⊔
     (fColor (1 : Fin 2) (0 : Fin 2) ⊓ fColor (0 : Fin 2) (1 : Fin 2)))).ex.ex

private def badHalfMatrix : (pixelLanguage 2 7).Sentence :=
  fIsMainDiag ⊓ fIsAntiDiag ⊓
  (fOddSide ⊔ (fMidMeet ⊓ fIsSingleCol mCm ⊓ fIsShiftedDiag ⊓
    fIsRowFromLeft ⊓ fIsRowFromMid ⊓ fIsSingleCol mC ⊓ fMismatch))

private def upper1 : SigmaSentence 2 2 where
  widths := [0, 7]
  blockCount := rfl
  matrix := badHalfMatrix.not

private lemma horiz_const {side : ℕ} {S : Set (Pixel side)}
    (hstep : ∀ x y : Pixel side, x.1 = y.1 ∧ x.2.val + 1 = y.2.val → (x ∈ S ↔ y ∈ S))
    (r c₁ c₂ : Fin side) : (r, c₁) ∈ S ↔ (r, c₂) ∈ S := by
  have hzero : ∀ c : ℕ, (hc : c < side) → ((r, ⟨c, hc⟩) ∈ S ↔ (r, ⟨0, by omega⟩) ∈ S) := by
    intro c
    induction c with
    | zero => intro _; rfl
    | succ c ih =>
      intro hc
      have hs := hstep (r, ⟨c, by omega⟩) (r, ⟨c + 1, hc⟩) ⟨rfl, rfl⟩
      exact hs.symm.trans (ih (by omega))
  exact (hzero c₁.val c₁.isLt).trans (hzero c₂.val c₂.isLt).symm

private lemma vert_const {side : ℕ} {S : Set (Pixel side)}
    (hstep : ∀ x y : Pixel side, x.2 = y.2 ∧ x.1.val + 1 = y.1.val → (x ∈ S ↔ y ∈ S))
    (r₁ r₂ c : Fin side) : (r₁, c) ∈ S ↔ (r₂, c) ∈ S := by
  have hzero : ∀ r : ℕ, (hr : r < side) → ((⟨r, hr⟩, c) ∈ S ↔ (⟨0, by omega⟩, c) ∈ S) := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      have hs := hstep (⟨r, by omega⟩, c) (⟨r + 1, hr⟩, c) ⟨rfl, rfl⟩
      exact hs.symm.trans (ih (by omega))
  exact (hzero r₁.val r₁.isLt).trans (hzero r₂.val r₂.isLt).symm

private lemma mainDiag_char {side : ℕ} {P : Picture side 2} {M : Fin 7 → Set (Pixel side)}
    (h : letI := pixelStructure P M; fIsMainDiag.Realize (Pixel side)) :
    ∀ p : Pixel side, p ∈ M mD1 ↔ p.1.val = p.2.val := by
  let _ := pixelStructure P M
  simp only [Sentence.Realize, Formula.Realize, fIsMainDiag, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_sup,
    BoundedFormula.realize_iff, realize_fTopRow, realize_fLeftCol, realize_fMark, realize_fDiagDR,
    snoc1_zero, snoc2_zero, snoc2_one] at h
  rcases h with ⟨hborder, hdiag⟩
  intro ⟨r, c⟩
  have hgen : ∀ k : ℕ, ∀ r c : Fin side, r.val = k → ((r, c) ∈ M mD1 ↔ r.val = c.val) := by
    intro k
    induction k with
    | zero =>
      intro r c hr
      have hb := hborder (r, c) (Or.inl hr)
      simpa [hr, eq_comm] using hb
    | succ k ih =>
      intro r c hr
      by_cases hc : c.val = 0
      · have hb := hborder (r, c) (Or.inr hc)
        simpa [hr, hc] using hb
      · have hd := hdiag (⟨k, by omega⟩, ⟨c.val - 1, by omega⟩) (r, c)
          ⟨by dsimp only; omega, by dsimp only; omega⟩
        rw [← hd, ih ⟨k, by omega⟩ ⟨c.val - 1, by omega⟩ rfl]
        dsimp only; omega
  exact hgen r.val r c rfl

private lemma antiDiag_char {side : ℕ} {P : Picture side 2} {M : Fin 7 → Set (Pixel side)}
    (h : letI := pixelStructure P M; fIsAntiDiag.Realize (Pixel side)) :
    ∀ p : Pixel side, p ∈ M mD2 ↔ p.1.val + p.2.val + 1 = side := by
  let _ := pixelStructure P M
  simp only [Sentence.Realize, Formula.Realize, fIsAntiDiag, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_sup,
    BoundedFormula.realize_iff, realize_fTopRow, realize_fRightCol, realize_fMark, realize_fDiagDL,
    snoc1_zero, snoc2_zero, snoc2_one] at h
  rcases h with ⟨hborder, hdiag⟩
  intro ⟨r, c⟩
  have hgen : ∀ k : ℕ, ∀ r c : Fin side, r.val = k → ((r, c) ∈ M mD2 ↔ r.val + c.val + 1 = side) := by
    intro k
    induction k with
    | zero =>
      intro r c hr
      have hb := hborder (r, c) (Or.inl hr)
      simpa [hr] using hb
    | succ k ih =>
      intro r c hr
      by_cases hc : c.val + 1 = side
      · have hb := hborder (r, c) (Or.inr hc)
        have hfalse : ¬ (r.val + c.val + 1 = side) := by omega
        have htop : ¬ (r.val = 0) := by omega
        tauto
      · have hd := hdiag (⟨k, by omega⟩, ⟨c.val + 1, by omega⟩) (r, c)
          ⟨by dsimp only; omega, rfl⟩
        rw [← hd, ih ⟨k, by omega⟩ ⟨c.val + 1, by omega⟩ rfl]
        dsimp only; omega
  exact hgen r.val r c rfl

private lemma singleCol_char {side : ℕ} {P : Picture side 2} {M : Fin 7 → Set (Pixel side)}
    (idx : Fin 7) (h : letI := pixelStructure P M; (fIsSingleCol idx).Realize (Pixel side)) :
    ∃ c₀ : Fin side, ∀ p : Pixel side, p ∈ M idx ↔ p.2 = c₀ := by
  let _ := pixelStructure P M
  simp only [Sentence.Realize, Formula.Realize, fIsSingleCol, BoundedFormula.realize_inf,
    BoundedFormula.realize_ex, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_iff, realize_fTopRow, realize_fMark, realize_fEq, realize_fVert,
    snoc1_zero, snoc2_zero, snoc2_one] at h
  rcases h with ⟨⟨⟨x, hx0, hxM⟩, huniq⟩, hstep⟩
  refine ⟨x.2, fun p => ?_⟩
  have hv := vert_const hstep p.1 x.1 p.2
  rw [hv]
  constructor
  · intro hp
    have heq := huniq (x.1, p.2) x ⟨⟨⟨hx0, hx0⟩, hp⟩, hxM⟩
    simpa using congrArg Prod.snd heq
  · intro hcol
    rw [hcol]
    exact hxM

private lemma shiftedDiag_char {side : ℕ} {P : Picture side 2} {M : Fin 7 → Set (Pixel side)}
    (h : letI := pixelStructure P M; fIsShiftedDiag.Realize (Pixel side)) :
    ∃ i₀ : Fin side, ∀ p : Pixel side, p ∈ M mD3 ↔ p.1.val = i₀.val + p.2.val := by
  let _ := pixelStructure P M
  simp only [Sentence.Realize, Formula.Realize, fIsShiftedDiag, BoundedFormula.realize_inf,
    BoundedFormula.realize_ex, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_not, BoundedFormula.realize_iff, realize_fLeftCol, realize_fTopRow,
    realize_fMark, realize_fEq, realize_fDiagDR, snoc1_zero, snoc2_zero, snoc2_one] at h
  rcases h with ⟨⟨⟨⟨x, hx0, hxM⟩, huniq⟩, htop⟩, hdiag⟩
  refine ⟨x.1, fun ⟨r, c⟩ => ?_⟩
  have hgen : ∀ k : ℕ, ∀ r c : Fin side, c.val = k → ((r, c) ∈ M mD3 ↔ r.val = x.1.val + c.val) := by
    intro k
    induction k with
    | zero =>
      intro r c hc
      constructor
      · intro hr
        have heq := huniq (r, c) x ⟨⟨⟨hc, hx0⟩, hr⟩, hxM⟩
        have h1 : r = x.1 := congrArg Prod.fst heq
        omega
      · intro hr
        have heq : (r, c) = x :=
          Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
        rwa [heq]
    | succ k ih =>
      intro r c hc
      by_cases hr0 : r.val = 0
      · have hn := htop (r, c) ⟨hr0, by dsimp only; omega⟩
        constructor
        · intro hmem; exact (hn hmem).elim
        · intro heq; omega
      · have hd := hdiag (⟨r.val - 1, by omega⟩, ⟨k, by omega⟩) (r, c)
          ⟨by dsimp only; omega, by dsimp only; omega⟩
        rw [← hd, ih ⟨r.val - 1, by omega⟩ ⟨k, by omega⟩ rfl]
        dsimp only; omega
  exact hgen c.val r c rfl

private lemma realizePrefix_singleton {α : Type} {w : ℕ}
    (body : (Fin ([w].sum) → Set α) → Prop) :
    realizePrefix true [w] body ↔ ∃ sets : Fin w → Set α, body sets := by
  simp only [realizePrefix, ↓reduceIte]
  constructor
  · rintro ⟨sets, h⟩
    have heq : (fun i : Fin w =>
        Fin.addCases (motive := fun _ => Set α) sets Fin.elim0 i) = sets := by
      funext ⟨v, hv⟩
      simp [Fin.addCases, hv]
    exact ⟨sets, by simpa [heq] using h⟩
  · rintro ⟨sets, h⟩
    have heq : (fun i : Fin w =>
        Fin.addCases (motive := fun _ => Set α) sets Fin.elim0 i) = sets := by
      funext ⟨v, hv⟩
      simp [Fin.addCases, hv]
    exact ⟨sets, by simpa [heq] using h⟩

private lemma realizePrefix_zero_seven {α : Type} (body : (Fin ([0, 7].sum) → Set α) → Prop) :
    realizePrefix true [0, 7] body ↔
      ∀ sets : Fin 7 → Set α, body sets := by
  simp only [realizePrefix, Bool.not_true, ↓reduceIte]
  constructor
  · rintro ⟨s0, h⟩ sets
    have heq : (fun i : Fin 7 =>
        Fin.addCases (motive := fun _ => Set α) s0
          (fun j : Fin 7 => Fin.addCases (motive := fun _ => Set α) sets Fin.elim0 j) i) =
        sets := by
      funext ⟨v, hv⟩
      simp [Fin.addCases, hv]
    simpa [heq] using h sets
  · intro h
    refine ⟨Fin.elim0, fun sets => ?_⟩
    have heq : (fun i : Fin 7 =>
        Fin.addCases (motive := fun _ => Set α) (Fin.elim0 : Fin 0 → Set α)
          (fun j : Fin 7 => Fin.addCases (motive := fun _ => Set α) sets Fin.elim0 j) i) =
        sets := by
      funext ⟨v, hv⟩
      simp [Fin.addCases, hv]
    simpa [heq] using h sets

private def IsHalfSymmetric {side : ℕ} (P : Picture side 2) : Prop :=
  Even side ∧ ∀ (r : Fin (side / 2)) (c : Fin side),
    P (⟨r.val, by omega⟩, c) = P (⟨r.val + side / 2, by omega⟩, c)

private lemma upper1_holds_iff {side : ℕ} (hside : 0 < side) (P : Picture side 2) :
    upper1.Holds P ↔ IsHalfSymmetric P := by
  unfold SigmaSentence.Holds upper1
  rw [realizePrefix_zero_seven]
  constructor
  · intro hnot
    -- First show `Even side`
    have heven : Even side := by
      by_contra hodd
      let M : Fin 7 → Set (Pixel side) := fun idx =>
        if idx = mD1 then {p | p.1.val = p.2.val}
        else if idx = mD2 then {p | p.1.val + p.2.val + 1 = side}
        else ∅
      have hbad := hnot M
      let _ := pixelStructure P M
      apply hbad
      change badHalfMatrix.Realize (Pixel side)
      simp only [Sentence.Realize, Formula.Realize, badHalfMatrix, fIsMainDiag, fIsAntiDiag,
        fOddSide, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
        BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_imp,
        BoundedFormula.realize_iff, realize_fTopRow, realize_fLeftCol, realize_fRightCol,
        realize_fMark, realize_fDiagDR, realize_fDiagDL, snoc1_zero, snoc2_zero, snoc2_one]
      refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, Or.inl ?_⟩
      · intro x hx; dsimp only [M]; simp only [↓reduceIte, Set.mem_ofPred_eq]; omega
      · intro x y hxy; dsimp only [M]; simp only [↓reduceIte, Set.mem_ofPred_eq]; omega
      · intro x hx; dsimp only [M]; simp only [show mD2 ≠ mD1 by decide, ↓reduceIte,
          Set.mem_ofPred_eq]; omega
      · intro x y hxy; dsimp only [M]; simp only [show mD2 ≠ mD1 by decide, ↓reduceIte,
          Set.mem_ofPred_eq]; omega
      · have hhalf : 2 * (side / 2) + 1 = side := by rw [Nat.even_iff] at hodd; omega
        refine ⟨(⟨side / 2, by omega⟩, ⟨side / 2, by omega⟩), ?_, ?_⟩
        · dsimp only [M]; simp only [↓reduceIte, Set.mem_ofPred_eq]
        · dsimp only [M]; simp only [show mD2 ≠ mD1 by decide, ↓reduceIte, Set.mem_ofPred_eq]
          omega
    refine ⟨heven, ?_⟩
    intro r0 c0
    by_contra hneq
    have h2m : 2 * (side / 2) = side := by rcases heven with ⟨t, ht⟩; omega
    let M : Fin 7 → Set (Pixel side) := fun idx =>
      match idx.val with
      | 0 => {p | p.1.val = p.2.val}
      | 1 => {p | p.1.val + p.2.val + 1 = side}
      | 2 => {p | p.2.val = side / 2}
      | 3 => {p | p.1.val = r0.val + p.2.val}
      | 4 => {p | p.1.val = r0.val}
      | 5 => {p | p.1.val = r0.val + side / 2}
      | _ => {p | p.2.val = c0.val}
    have hbad := hnot M
    let _ := pixelStructure P M
    apply hbad
    change badHalfMatrix.Realize (Pixel side)
    simp only [Sentence.Realize, Formula.Realize, badHalfMatrix, fIsMainDiag, fIsAntiDiag,
      fMidMeet, fIsSingleCol, fIsShiftedDiag, fIsRowFromLeft, fIsRowFromMid, fMismatch,
      BoundedFormula.realize_inf, BoundedFormula.realize_sup, BoundedFormula.realize_all,
      BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_iff,
      BoundedFormula.realize_not, realize_fTopRow, realize_fLeftCol, realize_fRightCol,
      realize_fHoriz, realize_fVert, realize_fMark, realize_fColor, realize_fEq,
      realize_fDiagDR, realize_fDiagDL, snoc1_zero, snoc2_zero, snoc2_one]
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, Or.inr ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
    · intro x hx; dsimp only [M]; change x.1.val = x.2.val ↔ x.1.val = 0 ∧ x.2.val = 0; omega
    · intro x y hxy; dsimp only [M]; change x.1.val = x.2.val ↔ y.1.val = y.2.val; omega
    · intro x hx; dsimp only [M]
      change x.1.val + x.2.val + 1 = side ↔ x.1.val = 0 ∧ x.2.val + 1 = side; omega
    · intro x y hxy; dsimp only [M]
      change x.1.val + x.2.val + 1 = side ↔ y.1.val + y.2.val + 1 = side; omega
    · -- fMidMeet
      refine ⟨(⟨side / 2 - 1, by omega⟩, ⟨side / 2 - 1, by omega⟩),
              (⟨side / 2 - 1, by omega⟩, ⟨side / 2, by omega⟩), ?_⟩
      dsimp only [M]
      refine ⟨⟨⟨rfl, ?_⟩, ⟨rfl, by omega⟩⟩, rfl⟩
      change (side / 2 - 1) + side / 2 + 1 = side
      omega
    · -- fIsSingleCol mCm
      refine ⟨⟨⟨(⟨0, hside⟩, ⟨side / 2, by omega⟩), rfl, rfl⟩, ?_⟩, ?_⟩
      · intro x y ⟨⟨⟨hx0, hy0⟩, hxm⟩, hym⟩
        dsimp only [M] at hxm hym
        change x.2.val = side / 2 at hxm
        change y.2.val = side / 2 at hym
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro x y hxy; dsimp only [M]; change x.2.val = side / 2 ↔ y.2.val = side / 2
        rw [hxy.1]
    · -- fIsShiftedDiag
      refine ⟨⟨⟨⟨(⟨r0.val, by omega⟩, ⟨0, hside⟩), rfl, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · dsimp only [M]; change r0.val = r0.val + 0; omega
      · intro x y ⟨⟨⟨hx0, hy0⟩, hxm⟩, hym⟩
        dsimp only [M] at hxm hym
        change x.1.val = r0.val + x.2.val at hxm
        change y.1.val = r0.val + y.2.val at hym
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro x ⟨hx1, hx2⟩; dsimp only [M]; change ¬ (x.1.val = r0.val + x.2.val); omega
      · intro x y hxy; dsimp only [M]
        change x.1.val = r0.val + x.2.val ↔ y.1.val = r0.val + y.2.val; omega
    · -- fIsRowFromLeft
      refine ⟨?_, ?_⟩
      · intro x hx; dsimp only [M]
        change x.1.val = r0.val ↔ x.1.val = r0.val + x.2.val; omega
      · intro x y hxy; dsimp only [M]
        change x.1.val = r0.val ↔ y.1.val = r0.val; rw [hxy.1]
    · -- fIsRowFromMid
      refine ⟨⟨⟨(⟨r0.val + side / 2, by omega⟩, ⟨side / 2, by omega⟩), rfl, rfl⟩, ?_⟩, ?_⟩
      · intro x hx; dsimp only [M] at hx ⊢
        change x.2.val = side / 2 at hx
        change x.1.val = r0.val + side / 2 ↔ x.1.val = r0.val + x.2.val; rw [hx]
      · intro x y hxy; dsimp only [M]
        change x.1.val = r0.val + side / 2 ↔ y.1.val = r0.val + side / 2; rw [hxy.1]
    · -- fIsSingleCol mC
      refine ⟨⟨⟨(⟨0, hside⟩, c0), rfl, rfl⟩, ?_⟩, ?_⟩
      · intro x y ⟨⟨⟨hx0, hy0⟩, hxm⟩, hym⟩
        dsimp only [M] at hxm hym
        change x.2.val = c0.val at hxm; change y.2.val = c0.val at hym
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro x y hxy; dsimp only [M]
        change x.2.val = c0.val ↔ y.2.val = c0.val; rw [hxy.1]
    · -- fMismatch
      refine ⟨(⟨r0.val, by omega⟩, c0), (⟨r0.val + side / 2, by omega⟩, c0), ?_⟩
      dsimp only [M]
      refine ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, ?_⟩
      generalize h1 : P (⟨r0.val, by omega⟩, c0) = col1
      generalize h2 : P (⟨r0.val + side / 2, by omega⟩, c0) = col2
      fin_cases col1 <;> fin_cases col2
      · exact (hneq (h1.trans h2.symm)).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (hneq (h1.trans h2.symm)).elim
  · rintro ⟨heven, hsym⟩ M hbad
    let _ := pixelStructure P M
    change badHalfMatrix.Realize (Pixel side) at hbad
    simp only [Sentence.Realize, Formula.Realize, badHalfMatrix, BoundedFormula.realize_inf,
      BoundedFormula.realize_sup] at hbad
    have h2m : 2 * (side / 2) = side := by rcases heven with ⟨t, ht⟩; omega
    have hD1 : ∀ p : Pixel side, p ∈ M mD1 ↔ p.1.val = p.2.val :=
      mainDiag_char hbad.1.1
    have hD2 : ∀ p : Pixel side, p ∈ M mD2 ↔ p.1.val + p.2.val + 1 = side :=
      antiDiag_char hbad.1.2
    rcases hbad.2 with hodd | ⟨⟨⟨⟨⟨⟨hmid, hCm⟩, hD3⟩, hR1⟩, hR2⟩, hC⟩, hmis⟩
    · simp only [fOddSide, BoundedFormula.realize_ex,
        BoundedFormula.realize_inf, realize_fMark, snoc1_zero] at hodd
      rcases hodd with ⟨p, hp1, hp2⟩
      rw [hD1] at hp1
      rw [hD2] at hp2
      omega
    · rcases singleCol_char mCm hCm with ⟨cm, hcm⟩
      simp only [fMidMeet, BoundedFormula.realize_ex,
        BoundedFormula.realize_inf, realize_fMark, realize_fHoriz, snoc2_zero, snoc2_one] at hmid
      rcases hmid with ⟨p, q, ⟨⟨⟨hp1, hq2⟩, hpq⟩, hqm⟩⟩
      rw [hD1] at hp1
      rw [hD2] at hq2
      rw [hcm] at hqm
      have hcm_val : cm.val = side / 2 := by
        have hpq1 : p.1.val = q.1.val := congrArg Fin.val hpq.1
        omega
      rcases shiftedDiag_char hD3 with ⟨i0, hi0⟩
      simp only [fIsRowFromLeft, BoundedFormula.realize_inf,
        BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_iff,
        realize_fLeftCol, realize_fHoriz, realize_fMark, snoc1_zero, snoc2_zero, snoc2_one] at hR1
      have hR1_char : ∀ p : Pixel side, p ∈ M mR1 ↔ p.1 = i0 := by
        intro p
        rw [horiz_const hR1.2 p.1 p.2 ⟨0, hside⟩, hR1.1 (p.1, ⟨0, hside⟩) rfl, hi0]
        dsimp only
        exact ⟨fun h => Fin.ext (by omega), fun h => by rw [h]; omega⟩
      simp only [fIsRowFromMid, BoundedFormula.realize_inf,
        BoundedFormula.realize_ex, BoundedFormula.realize_all, BoundedFormula.realize_imp,
        BoundedFormula.realize_iff, realize_fHoriz, realize_fMark, snoc1_zero, snoc2_zero,
        snoc2_one] at hR2
      rcases hR2 with ⟨⟨⟨w, hwD3, hwCm⟩, hR2mid⟩, hR2step⟩
      rw [hi0] at hwD3
      rw [hcm] at hwCm
      have hi0_lt : i0.val < side / 2 := by omega
      have hR2_char : ∀ p : Pixel side, p ∈ M mR2 ↔ p.1.val = i0.val + side / 2 := by
        intro p
        rw [horiz_const hR2step p.1 p.2 cm, hR2mid (p.1, cm) ((hcm (p.1, cm)).mpr rfl), hi0]
        dsimp only
        omega
      rcases singleCol_char mC hC with ⟨c0, hc0⟩
      simp only [fMismatch, BoundedFormula.realize_ex,
        BoundedFormula.realize_inf, BoundedFormula.realize_sup, realize_fMark, realize_fColor,
        snoc2_zero, snoc2_one] at hmis
      rcases hmis with ⟨p1, p2, ⟨⟨⟨⟨hp1R, hp1C⟩, hp2R⟩, hp2C⟩, hcol⟩⟩
      rw [hR1_char] at hp1R
      rw [hc0] at hp1C
      rw [hR2_char] at hp2R
      rw [hc0] at hp2C
      have hp1_eq : p1 = (⟨i0.val, by omega⟩, c0) :=
        Prod.ext (Fin.ext (by rw [hp1R])) hp1C
      have hp2_eq : p2 = (⟨i0.val + side / 2, by omega⟩, c0) :=
        Prod.ext (Fin.ext hp2R) hp2C
      have hsame := hsym ⟨i0.val, hi0_lt⟩ c0
      rw [← hp1_eq, ← hp2_eq] at hsame
      rcases hcol with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · rw [hsame, h1] at h0; exact absurd h0 (by decide)
      · rw [hsame, h0] at h1; exact absurd h1 (by decide)

/-! #### Section 3B: Hanf locality theorem for finite marked grids -/

private abbrev PixelLabel (colors marks : ℕ) := Fin colors × (Fin marks → Bool)

private abbrev Profile (colors marks R : ℕ) :=
  (Fin (2 * R + 1) × Fin (2 * R + 1)) → Option (PixelLabel colors marks)

private noncomputable def pixelLabel {side colors marks : ℕ}
    (P : Picture side colors) (M : Fin marks → Set (Pixel side))
    (x : Pixel side) : PixelLabel colors marks :=
  open Classical in (P x, fun i => decide (x ∈ M i))

private noncomputable def gridProfile {side colors marks : ℕ}
    (P : Picture side colors) (M : Fin marks → Set (Pixel side))
    (R : ℕ) (x : Pixel side) : Profile colors marks R :=
  fun off =>
    if h : R ≤ x.1.val + off.1.val ∧ x.1.val + off.1.val - R < side ∧
           R ≤ x.2.val + off.2.val ∧ x.2.val + off.2.val - R < side
    then some (pixelLabel P M (⟨x.1.val + off.1.val - R, h.2.1⟩,
                               ⟨x.2.val + off.2.val - R, h.2.2.2⟩))
    else none

private def distInf {side : ℕ} (p q : Pixel side) : ℕ :=
  max (Int.natAbs ((p.1.val : ℤ) - q.1.val)) (Int.natAbs ((p.2.val : ℤ) - q.2.val))

private lemma distInf_comm {side : ℕ} (p q : Pixel side) : distInf p q = distInf q p := by
  unfold distInf
  have h1 : Int.natAbs ((p.1.val : ℤ) - q.1.val) = Int.natAbs ((q.1.val : ℤ) - p.1.val) := by
    rw [← Int.natAbs_neg, neg_sub]
  have h2 : Int.natAbs ((p.2.val : ℤ) - q.2.val) = Int.natAbs ((q.2.val : ℤ) - p.2.val) := by
    rw [← Int.natAbs_neg, neg_sub]
  rw [h1, h2]

private lemma distInf_triangle {side : ℕ} (p q r : Pixel side) :
    distInf p r ≤ distInf p q + distInf q r := by
  unfold distInf
  have h1 : Int.natAbs ((p.1.val : ℤ) - r.1.val) ≤
      Int.natAbs ((p.1.val : ℤ) - q.1.val) + Int.natAbs ((q.1.val : ℤ) - r.1.val) := by
    have : (p.1.val : ℤ) - r.1.val = ((p.1.val : ℤ) - q.1.val) + ((q.1.val : ℤ) - r.1.val) := by
      ring
    rw [this]
    exact Int.natAbs_add_le _ _
  have h2 : Int.natAbs ((p.2.val : ℤ) - r.2.val) ≤
      Int.natAbs ((p.2.val : ℤ) - q.2.val) + Int.natAbs ((q.2.val : ℤ) - r.2.val) := by
    have : (p.2.val : ℤ) - r.2.val = ((p.2.val : ℤ) - q.2.val) + ((q.2.val : ℤ) - r.2.val) := by
      ring
    rw [this]
    exact Int.natAbs_add_le _ _
  omega

private lemma gridProfile_center {side colors marks : ℕ}
    {P : Picture side colors} {M : Fin marks → Set (Pixel side)} {R : ℕ} (x : Pixel side) :
    gridProfile P M R x (⟨R, by omega⟩, ⟨R, by omega⟩) = some (pixelLabel P M x) := by
  unfold gridProfile
  have hcond : R ≤ x.1.val + R ∧ x.1.val + R - R < side ∧
      R ≤ x.2.val + R ∧ x.2.val + R - R < side := by omega
  rw [dif_pos hcond]
  congr 1
  congr 1
  exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))

private lemma gridProfile_mono {side colors marks : ℕ}
    {P₁ P₂ : Picture side colors} {M₁ M₂ : Fin marks → Set (Pixel side)}
    {R₁ R₂ : ℕ} (hR : R₁ ≤ R₂) {x y : Pixel side}
    (h : gridProfile P₁ M₁ R₂ x = gridProfile P₂ M₂ R₂ y) :
    gridProfile P₁ M₁ R₁ x = gridProfile P₂ M₂ R₁ y := by
  funext ⟨dr, dc⟩
  let off' : Fin (2 * R₂ + 1) × Fin (2 * R₂ + 1) :=
    (⟨dr.val + (R₂ - R₁), by omega⟩, ⟨dc.val + (R₂ - R₁), by omega⟩)
  have h' := congrFun h off'
  unfold gridProfile at h' ⊢
  dsimp only [off'] at h'
  by_cases hc1 : R₁ ≤ x.1.val + dr.val ∧ x.1.val + dr.val - R₁ < side ∧
      R₁ ≤ x.2.val + dc.val ∧ x.2.val + dc.val - R₁ < side
  · have hc1' : R₂ ≤ x.1.val + (dr.val + (R₂ - R₁)) ∧
        x.1.val + (dr.val + (R₂ - R₁)) - R₂ < side ∧
        R₂ ≤ x.2.val + (dc.val + (R₂ - R₁)) ∧
        x.2.val + (dc.val + (R₂ - R₁)) - R₂ < side := by omega
    rw [dif_pos hc1]
    rw [dif_pos hc1'] at h'
    by_cases hc2 : R₁ ≤ y.1.val + dr.val ∧ y.1.val + dr.val - R₁ < side ∧
        R₁ ≤ y.2.val + dc.val ∧ y.2.val + dc.val - R₁ < side
    · have hc2' : R₂ ≤ y.1.val + (dr.val + (R₂ - R₁)) ∧
          y.1.val + (dr.val + (R₂ - R₁)) - R₂ < side ∧
          R₂ ≤ y.2.val + (dc.val + (R₂ - R₁)) ∧
          y.2.val + (dc.val + (R₂ - R₁)) - R₂ < side := by omega
      rw [dif_pos hc2]
      rw [dif_pos hc2'] at h'
      refine Eq.trans ?_ (h'.trans ?_)
      · congr 2; exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
      · congr 2; exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
    · have hc2' : ¬ (R₂ ≤ y.1.val + (dr.val + (R₂ - R₁)) ∧
          y.1.val + (dr.val + (R₂ - R₁)) - R₂ < side ∧
          R₂ ≤ y.2.val + (dc.val + (R₂ - R₁)) ∧
          y.2.val + (dc.val + (R₂ - R₁)) - R₂ < side) := by omega
      rw [dif_neg hc2'] at h'
      exact absurd h' (by simp)
  · have hc1' : ¬ (R₂ ≤ x.1.val + (dr.val + (R₂ - R₁)) ∧
        x.1.val + (dr.val + (R₂ - R₁)) - R₂ < side ∧
        R₂ ≤ x.2.val + (dc.val + (R₂ - R₁)) ∧
        x.2.val + (dc.val + (R₂ - R₁)) - R₂ < side) := by omega
    rw [dif_neg hc1]
    rw [dif_neg hc1'] at h'
    by_cases hc2 : R₁ ≤ y.1.val + dr.val ∧ y.1.val + dr.val - R₁ < side ∧
        R₁ ≤ y.2.val + dc.val ∧ y.2.val + dc.val - R₁ < side
    · have hc2' : R₂ ≤ y.1.val + (dr.val + (R₂ - R₁)) ∧
          y.1.val + (dr.val + (R₂ - R₁)) - R₂ < side ∧
          R₂ ≤ y.2.val + (dc.val + (R₂ - R₁)) ∧
          y.2.val + (dc.val + (R₂ - R₁)) - R₂ < side := by omega
      rw [dif_pos hc2'] at h'
      exact absurd h' (by simp)
    · rw [dif_neg hc2]

private lemma gridProfile_translate {side colors marks : ℕ}
    {P₁ P₂ : Picture side colors} {M₁ M₂ : Fin marks → Set (Pixel side)}
    {d₁ d₂ R₂ : ℕ} (hR : d₁ + d₂ ≤ R₂) {a b x : Pixel side}
    (hprof : gridProfile P₁ M₁ R₂ a = gridProfile P₂ M₂ R₂ b)
    (hdist : distInf a x ≤ d₁) :
    ∃ y : Pixel side,
      ((y.1.val : ℤ) - b.1.val = (x.1.val : ℤ) - a.1.val) ∧
      ((y.2.val : ℤ) - b.2.val = (x.2.val : ℤ) - a.2.val) ∧
      gridProfile P₁ M₁ d₂ x = gridProfile P₂ M₂ d₂ y := by
  have hd1 : Int.natAbs ((a.1.val : ℤ) - x.1.val) ≤ d₁ := le_trans (le_max_left _ _) hdist
  have hd2 : Int.natAbs ((a.2.val : ℤ) - x.2.val) ≤ d₁ := le_trans (le_max_right _ _) hdist
  let o1 : ℕ := Int.toNat ((R₂ : ℤ) + x.1.val - a.1.val)
  let o2 : ℕ := Int.toNat ((R₂ : ℤ) + x.2.val - a.2.val)
  have ho1_eq : (o1 : ℤ) = (R₂ : ℤ) + x.1.val - a.1.val := by
    dsimp only [o1]; omega
  have ho2_eq : (o2 : ℤ) = (R₂ : ℤ) + x.2.val - a.2.val := by
    dsimp only [o2]; omega
  have ho1_lt : o1 < 2 * R₂ + 1 := by omega
  have ho2_lt : o2 < 2 * R₂ + 1 := by omega
  have hstep := congrFun hprof (⟨o1, ho1_lt⟩, ⟨o2, ho2_lt⟩)
  unfold gridProfile at hstep
  have hcond_a : R₂ ≤ a.1.val + o1 ∧ a.1.val + o1 - R₂ < side ∧
      R₂ ≤ a.2.val + o2 ∧ a.2.val + o2 - R₂ < side := by omega
  rw [dif_pos hcond_a] at hstep
  have hcond_b : R₂ ≤ b.1.val + o1 ∧ b.1.val + o1 - R₂ < side ∧
      R₂ ≤ b.2.val + o2 ∧ b.2.val + o2 - R₂ < side := by
    by_contra hneg
    rw [dif_neg hneg] at hstep
    exact absurd hstep (by simp)
  let y : Pixel side := (⟨b.1.val + o1 - R₂, hcond_b.2.1⟩, ⟨b.2.val + o2 - R₂, hcond_b.2.2.2⟩)
  have hy1 : (y.1.val : ℤ) - b.1.val = (x.1.val : ℤ) - a.1.val := by
    dsimp only [y]; omega
  have hy2 : (y.2.val : ℤ) - b.2.val = (x.2.val : ℤ) - a.2.val := by
    dsimp only [y]; omega
  refine ⟨y, hy1, hy2, ?_⟩
  funext ⟨dr, dc⟩
  let c1 : ℕ := Int.toNat ((R₂ : ℤ) + (x.1.val : ℤ) - a.1.val + dr.val - d₂)
  let c2 : ℕ := Int.toNat ((R₂ : ℤ) + (x.2.val : ℤ) - a.2.val + dc.val - d₂)
  have hc1_eq : (c1 : ℤ) = (R₂ : ℤ) + x.1.val - a.1.val + dr.val - d₂ := by
    dsimp only [c1]; omega
  have hc2_eq : (c2 : ℤ) = (R₂ : ℤ) + x.2.val - a.2.val + dc.val - d₂ := by
    dsimp only [c2]; omega
  have hcomp := congrFun hprof (⟨c1, by omega⟩, ⟨c2, by omega⟩)
  unfold gridProfile at hcomp ⊢
  by_cases hcx : d₂ ≤ x.1.val + dr.val ∧ x.1.val + dr.val - d₂ < side ∧
      d₂ ≤ x.2.val + dc.val ∧ x.2.val + dc.val - d₂ < side
  · have hca : R₂ ≤ a.1.val + c1 ∧ a.1.val + c1 - R₂ < side ∧
        R₂ ≤ a.2.val + c2 ∧ a.2.val + c2 - R₂ < side := by omega
    rw [dif_pos hcx]
    rw [dif_pos hca] at hcomp
    by_cases hcy : d₂ ≤ y.1.val + dr.val ∧ y.1.val + dr.val - d₂ < side ∧
        d₂ ≤ y.2.val + dc.val ∧ y.2.val + dc.val - d₂ < side
    · have hcb : R₂ ≤ b.1.val + c1 ∧ b.1.val + c1 - R₂ < side ∧
          R₂ ≤ b.2.val + c2 ∧ b.2.val + c2 - R₂ < side := by omega
      rw [dif_pos hcy]
      rw [dif_pos hcb] at hcomp
      refine Eq.trans ?_ (hcomp.trans ?_)
      · congr 2; exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
      · congr 2; exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
    · have hcb : ¬ (R₂ ≤ b.1.val + c1 ∧ b.1.val + c1 - R₂ < side ∧
          R₂ ≤ b.2.val + c2 ∧ b.2.val + c2 - R₂ < side) := by omega
      rw [dif_neg hcb] at hcomp
      exact absurd hcomp (by simp)
  · have hca : ¬ (R₂ ≤ a.1.val + c1 ∧ a.1.val + c1 - R₂ < side ∧
        R₂ ≤ a.2.val + c2 ∧ a.2.val + c2 - R₂ < side) := by omega
    rw [dif_neg hcx]
    rw [dif_neg hca] at hcomp
    by_cases hcy : d₂ ≤ y.1.val + dr.val ∧ y.1.val + dr.val - d₂ < side ∧
        d₂ ≤ y.2.val + dc.val ∧ y.2.val + dc.val - d₂ < side
    · have hcb : R₂ ≤ b.1.val + c1 ∧ b.1.val + c1 - R₂ < side ∧
          R₂ ≤ b.2.val + c2 ∧ b.2.val + c2 - R₂ < side := by omega
      rw [dif_pos hcb] at hcomp
      exact absurd hcomp (by simp)
    · rw [dif_neg hcy]

private def HanfEquiv {side colors marks : ℕ}
    (P₁ P₂ : Picture side colors) (M₁ M₂ : Fin marks → Set (Pixel side))
    (k : ℕ) {l : ℕ} (a b : Fin l → Pixel side) : Prop :=
  (∀ i : Fin l, gridProfile P₁ M₁ (4 ^ k) (a i) = gridProfile P₂ M₂ (4 ^ k) (b i)) ∧
  (∀ i j : Fin l, (distInf (a i) (a j) ≤ 2 * 4 ^ k ∨ distInf (b i) (b j) ≤ 2 * 4 ^ k) →
    ((a j).1.val : ℤ) - (a i).1.val = ((b j).1.val : ℤ) - (b i).1.val ∧
    ((a j).2.val : ℤ) - (a i).2.val = ((b j).2.val : ℤ) - (b i).2.val)

private lemma hanfEquiv_symm {side colors marks k l : ℕ}
    {P₁ P₂ : Picture side colors} {M₁ M₂ : Fin marks → Set (Pixel side)}
    {a b : Fin l → Pixel side} (h : HanfEquiv P₁ P₂ M₁ M₂ k a b) :
    HanfEquiv P₂ P₁ M₂ M₁ k b a := by
  refine ⟨fun i => (h.1 i).symm, fun i j hd => ?_⟩
  rcases h.2 i j hd.symm with ⟨h1, h2⟩
  exact ⟨h1.symm, h2.symm⟩

private lemma hanfEquiv_step {side colors marks r k l : ℕ}
    {P₁ P₂ : Picture side colors} {M₁ M₂ : Fin marks → Set (Pixel side)}
    (e : Pixel side ≃ Pixel side)
    (he : ∀ x : Pixel side, gridProfile P₁ M₁ (4 ^ r) x = gridProfile P₂ M₂ (4 ^ r) (e x))
    (hkr : k ≤ r) {a b : Fin l → Pixel side}
    (heq : HanfEquiv P₁ P₂ M₁ M₂ (k + 1) a b) (x : Pixel side) :
    ∃ y : Pixel side, HanfEquiv P₁ P₂ M₁ M₂ k (Fin.snoc a x) (Fin.snoc b y) := by
  open Classical in
  have h4pow : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ]; ring
  have hle_rad : 2 * 4 ^ k + 4 ^ k ≤ 4 ^ (k + 1) := by omega
  have hle_rk : 4 ^ k ≤ 4 ^ r := Nat.pow_le_pow_right (by omega) hkr
  have build : ∀ y : Pixel side,
      gridProfile P₁ M₁ (4 ^ k) x = gridProfile P₂ M₂ (4 ^ k) y →
      (∀ i : Fin l, (distInf (a i) x ≤ 2 * 4 ^ k ∨ distInf (b i) y ≤ 2 * 4 ^ k) →
        ((x.1.val : ℤ) - (a i).1.val = (y.1.val : ℤ) - (b i).1.val) ∧
        ((x.2.val : ℤ) - (a i).2.val = (y.2.val : ℤ) - (b i).2.val)) →
      HanfEquiv P₁ P₂ M₁ M₂ k (Fin.snoc a x) (Fin.snoc b y) := by
    intro y hyprof hypair
    refine ⟨?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hyprof
      · simp only [Fin.snoc_castSucc]
        exact gridProfile_mono (by omega) (heq.1 j)
    · intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro _; simp
        · intro hd
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at hd ⊢
          rw [distInf_comm x (a j'), distInf_comm y (b j')] at hd
          rcases hypair j' hd with ⟨h1, h2⟩
          exact ⟨by omega, by omega⟩
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro hd
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at hd ⊢
          exact hypair i' hd
        · intro hd
          simp only [Fin.snoc_castSucc] at hd ⊢
          exact heq.2 i' j' (by rcases hd with h | h <;> [left; right] <;> omega)
  by_cases hclose : ∃ i₀ : Fin l, distInf (a i₀) x ≤ 2 * 4 ^ k
  · rcases hclose with ⟨i₀, hi₀⟩
    rcases gridProfile_translate hle_rad (heq.1 i₀) hi₀ with ⟨y, hy1, hy2, hyprof⟩
    refine ⟨y, build y hyprof ?_⟩
    intro i hd
    have hdi_y : distInf (b i₀) y = distInf (a i₀) x := by
      unfold distInf
      have h1 : (b i₀).1.val - (y.1.val : ℤ) = (a i₀).1.val - (x.1.val : ℤ) := by omega
      have h2 : (b i₀).2.val - (y.2.val : ℤ) = (a i₀).2.val - (x.2.val : ℤ) := by omega
      rw [h1, h2]
    have htri : distInf (a i₀) (a i) ≤ 2 * 4 ^ (k + 1) ∨
        distInf (b i₀) (b i) ≤ 2 * 4 ^ (k + 1) := by
      rcases hd with h | h
      · left
        have := distInf_triangle (a i₀) x (a i)
        rw [distInf_comm x (a i)] at this
        omega
      · right
        have := distInf_triangle (b i₀) y (b i)
        rw [distInf_comm y (b i)] at this
        omega
    rcases heq.2 i₀ i htri with ⟨h1, h2⟩
    exact ⟨by omega, by omega⟩
  · push Not at hclose
    let τ : Profile colors marks (4 ^ k) := gridProfile P₁ M₁ (4 ^ k) x
    let S₁ : Finset (Pixel side) :=
      Finset.univ.filter (fun u => gridProfile P₁ M₁ (4 ^ k) u = τ)
    let S₂ : Finset (Pixel side) :=
      Finset.univ.filter (fun v => gridProfile P₂ M₂ (4 ^ k) v = τ)
    let B₁ : Finset (Pixel side) :=
      Finset.univ.filter (fun u => ∃ i : Fin l, distInf (a i) u ≤ 2 * 4 ^ k)
    let B₂ : Finset (Pixel side) :=
      Finset.univ.filter (fun v => ∃ i : Fin l, distInf (b i) v ≤ 2 * 4 ^ k)
    have hS_card : S₁.card = S₂.card := by
      refine Finset.card_bij (fun u _ => e u) ?_ ?_ ?_
      · intro u hu
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        rw [← gridProfile_mono hle_rk (he u), hu]
      · intro u₁ _ u₂ _ h; exact e.injective h
      · intro v hv
        refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rw [gridProfile_mono hle_rk (he (e.symm v)), e.apply_symm_apply v, hv]
    have htrans_all : ∀ u ∈ S₁ ∩ B₁,
        ∃ v ∈ S₂ ∩ B₂, ∀ i : Fin l, distInf (a i) u ≤ 2 * 4 ^ k →
          ((v.1.val : ℤ) - (b i).1.val = (u.1.val : ℤ) - (a i).1.val) ∧
          ((v.2.val : ℤ) - (b i).2.val = (u.2.val : ℤ) - (a i).2.val) := by
      intro u hu
      rcases Finset.mem_inter.mp hu with ⟨huS, huB⟩
      have huτ : gridProfile P₁ M₁ (4 ^ k) u = τ := (Finset.mem_filter.mp huS).2
      rcases (Finset.mem_filter.mp huB).2 with ⟨i₀, hi₀⟩
      rcases gridProfile_translate hle_rad (heq.1 i₀) hi₀ with ⟨v, hv1, hv2, hvprof⟩
      refine ⟨v, Finset.mem_inter.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvprof.symm.trans huτ⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨i₀, ?_⟩⟩
        have hdv : distInf (b i₀) v = distInf (a i₀) u := by
          unfold distInf
          have h1 : (b i₀).1.val - (v.1.val : ℤ) = (a i₀).1.val - (u.1.val : ℤ) := by omega
          have h2 : (b i₀).2.val - (v.2.val : ℤ) = (a i₀).2.val - (u.2.val : ℤ) := by omega
          rw [h1, h2]
        omega
      · intro i hi
        have htri : distInf (a i₀) (a i) ≤ 2 * 4 ^ (k + 1) := by
          have := distInf_triangle (a i₀) u (a i)
          rw [distInf_comm u (a i)] at this
          omega
        rcases heq.2 i₀ i (Or.inl htri) with ⟨h1, h2⟩
        exact ⟨by omega, by omega⟩
    have hSB_card : (S₁ ∩ B₁).card = (S₂ ∩ B₂).card := by
      refine Finset.card_bij (fun u hu => (htrans_all u hu).choose) ?_ ?_ ?_
      · intro u hu; exact (htrans_all u hu).choose_spec.1
      · intro u₁ hu₁ u₂ hu₂ heqv
        set v := (htrans_all u₁ hu₁).choose
        have hv1_spec : ∀ i : Fin l, distInf (a i) u₁ ≤ 2 * 4 ^ k →
            ((v.1.val : ℤ) - (b i).1.val = (u₁.1.val : ℤ) - (a i).1.val) ∧
            ((v.2.val : ℤ) - (b i).2.val = (u₁.2.val : ℤ) - (a i).2.val) :=
          (htrans_all u₁ hu₁).choose_spec.2
        have hv2_spec : ∀ i : Fin l, distInf (a i) u₂ ≤ 2 * 4 ^ k →
            ((v.1.val : ℤ) - (b i).1.val = (u₂.1.val : ℤ) - (a i).1.val) ∧
            ((v.2.val : ℤ) - (b i).2.val = (u₂.2.val : ℤ) - (a i).2.val) := by
          simpa [v, heqv] using (htrans_all u₂ hu₂).choose_spec.2
        rcases (Finset.mem_filter.mp (Finset.mem_inter.mp hu₁).2).2 with ⟨i₁, hi₁⟩
        rcases (Finset.mem_filter.mp (Finset.mem_inter.mp hu₂).2).2 with ⟨i₂, hi₂⟩
        rcases hv1_spec i₁ hi₁ with ⟨ha1, ha2⟩
        rcases hv2_spec i₂ hi₂ with ⟨hb1, hb2⟩
        have hdb1 : distInf (b i₁) v = distInf (a i₁) u₁ := by
          unfold distInf
          have h1 : (b i₁).1.val - (v.1.val : ℤ) = (a i₁).1.val - (u₁.1.val : ℤ) := by omega
          have h2 : (b i₁).2.val - (v.2.val : ℤ) = (a i₁).2.val - (u₁.2.val : ℤ) := by omega
          rw [h1, h2]
        have hdb2 : distInf (b i₂) v = distInf (a i₂) u₂ := by
          unfold distInf
          have h1 : (b i₂).1.val - (v.1.val : ℤ) = (a i₂).1.val - (u₂.1.val : ℤ) := by omega
          have h2 : (b i₂).2.val - (v.2.val : ℤ) = (a i₂).2.val - (u₂.2.val : ℤ) := by omega
          rw [h1, h2]
        have htri : distInf (b i₁) (b i₂) ≤ 2 * 4 ^ (k + 1) := by
          have := distInf_triangle (b i₁) v (b i₂)
          rw [distInf_comm v (b i₂)] at this
          omega
        rcases heq.2 i₁ i₂ (Or.inr htri) with ⟨h1, h2⟩
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro v hv
        rcases Finset.mem_inter.mp hv with ⟨hvS, hvB⟩
        have hvτ : gridProfile P₂ M₂ (4 ^ k) v = τ := (Finset.mem_filter.mp hvS).2
        rcases (Finset.mem_filter.mp hvB).2 with ⟨j, hj⟩
        rcases gridProfile_translate hle_rad (heq.1 j).symm hj with ⟨u, hu1, hu2, huprof⟩
        have hdu : distInf (a j) u = distInf (b j) v := by
          unfold distInf
          have h1 : (a j).1.val - (u.1.val : ℤ) = (b j).1.val - (v.1.val : ℤ) := by omega
          have h2 : (a j).2.val - (u.2.val : ℤ) = (b j).2.val - (v.2.val : ℤ) := by omega
          rw [h1, h2]
        have hu_mem : u ∈ S₁ ∩ B₁ := Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, huprof.symm.trans hvτ⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨j, by omega⟩⟩⟩
        refine ⟨u, hu_mem, ?_⟩
        rcases (htrans_all u hu_mem).choose_spec.2 j (by omega) with ⟨h1, h2⟩
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    have hx_mem : x ∈ S₁ \ B₁ := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩, ?_⟩
      simp only [B₁, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_le]
      exact hclose
    have hpos1 : 0 < (S₁ \ B₁).card := Finset.card_pos.mpr ⟨x, hx_mem⟩
    have hdiff1 := Finset.card_sdiff_add_card_inter S₁ B₁
    have hdiff2 := Finset.card_sdiff_add_card_inter S₂ B₂
    have hpos2 : 0 < (S₂ \ B₂).card := by omega
    rcases Finset.card_pos.mp hpos2 with ⟨y, hy⟩
    rcases Finset.mem_sdiff.mp hy with ⟨hyS, hyB⟩
    have hyτ : gridProfile P₂ M₂ (4 ^ k) y = τ := (Finset.mem_filter.mp hyS).2
    have hyfar : ∀ i : Fin l, 2 * 4 ^ k < distInf (b i) y := by
      simpa [B₂] using hyB
    refine ⟨y, build y hyτ.symm ?_⟩
    intro i hd
    exfalso
    rcases hd with h | h
    · exact absurd h (not_le.mpr (hclose i))
    · exact absurd h (not_le.mpr (hyfar i))

private lemma hanfEquiv_realize {side colors marks r l : ℕ}
    {P₁ P₂ : Picture side colors} {M₁ M₂ : Fin marks → Set (Pixel side)}
    (e : Pixel side ≃ Pixel side)
    (he : ∀ x : Pixel side, gridProfile P₁ M₁ (4 ^ r) x = gridProfile P₂ M₂ (4 ^ r) (e x))
    (φ : (pixelLanguage colors marks).BoundedFormula Empty l)
    {k : ℕ} (hk : qdepth φ ≤ k) (hkr : k ≤ r)
    {a b : Fin l → Pixel side} (heq : HanfEquiv P₁ P₂ M₁ M₂ k a b)
    (v₁ v₂ : Empty → Pixel side) :
    (letI := pixelStructure P₁ M₁; φ.Realize v₁ a) ↔
    (letI := pixelStructure P₂ M₂; φ.Realize v₂ b) := by
  have h1le : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
  induction φ generalizing k with
  | falsum => rfl
  | equal t₁ t₂ =>
    change (letI := pixelStructure P₁ M₁; t₁.realize (Sum.elim v₁ a) = t₂.realize (Sum.elim v₁ a)) ↔
      (letI := pixelStructure P₂ M₂; t₁.realize (Sum.elim v₂ b) = t₂.realize (Sum.elim v₂ b))
    rw [term_realize_eq t₁ v₁ a, term_realize_eq t₂ v₁ a,
      term_realize_eq t₁ v₂ b, term_realize_eq t₂ v₂ b]
    set i := termIdx t₁
    set j := termIdx t₂
    constructor
    · intro h
      have hd : distInf (a i) (a j) ≤ 2 * 4 ^ k := by
        rw [h]; unfold distInf; simp
      rcases heq.2 i j (Or.inl hd) with ⟨h1, h2⟩
      exact Prod.ext (Fin.ext (by rw [h] at h1; omega)) (Fin.ext (by rw [h] at h2; omega))
    · intro h
      have hd : distInf (b i) (b j) ≤ 2 * 4 ^ k := by
        rw [h]; unfold distInf; simp
      rcases heq.2 i j (Or.inr hd) with ⟨h1, h2⟩
      exact Prod.ext (Fin.ext (by rw [h] at h1; omega)) (Fin.ext (by rw [h] at h2; omega))
  | rel R ts =>
    cases R with
    | horizontal =>
      change (letI := pixelStructure P₁ M₁;
          ((ts 0).realize (Sum.elim v₁ a)).1 = ((ts 1).realize (Sum.elim v₁ a)).1 ∧
          ((ts 0).realize (Sum.elim v₁ a)).2.val + 1 = ((ts 1).realize (Sum.elim v₁ a)).2.val) ↔
        (letI := pixelStructure P₂ M₂;
          ((ts 0).realize (Sum.elim v₂ b)).1 = ((ts 1).realize (Sum.elim v₂ b)).1 ∧
          ((ts 0).realize (Sum.elim v₂ b)).2.val + 1 = ((ts 1).realize (Sum.elim v₂ b)).2.val)
      rw [term_realize_eq (ts 0) v₁ a, term_realize_eq (ts 1) v₁ a,
        term_realize_eq (ts 0) v₂ b, term_realize_eq (ts 1) v₂ b]
      set i := termIdx (ts 0)
      set j := termIdx (ts 1)
      constructor
      · rintro ⟨h1, h2⟩
        have h1v : (a i).1.val = (a j).1.val := congrArg Fin.val h1
        have hd : distInf (a i) (a j) ≤ 2 * 4 ^ k := by
          unfold distInf
          have ha : Int.natAbs (((a i).1.val : ℤ) - (a j).1.val) = 0 := by omega
          have hb : Int.natAbs (((a i).2.val : ℤ) - (a j).2.val) = 1 := by omega
          omega
        rcases heq.2 i j (Or.inl hd) with ⟨hr, hc⟩
        exact ⟨Fin.ext (by omega), by omega⟩
      · rintro ⟨h1, h2⟩
        have h1v : (b i).1.val = (b j).1.val := congrArg Fin.val h1
        have hd : distInf (b i) (b j) ≤ 2 * 4 ^ k := by
          unfold distInf
          have ha : Int.natAbs (((b i).1.val : ℤ) - (b j).1.val) = 0 := by omega
          have hb : Int.natAbs (((b i).2.val : ℤ) - (b j).2.val) = 1 := by omega
          omega
        rcases heq.2 i j (Or.inr hd) with ⟨hr, hc⟩
        exact ⟨Fin.ext (by omega), by omega⟩
    | vertical =>
      change (letI := pixelStructure P₁ M₁;
          ((ts 0).realize (Sum.elim v₁ a)).2 = ((ts 1).realize (Sum.elim v₁ a)).2 ∧
          ((ts 0).realize (Sum.elim v₁ a)).1.val + 1 = ((ts 1).realize (Sum.elim v₁ a)).1.val) ↔
        (letI := pixelStructure P₂ M₂;
          ((ts 0).realize (Sum.elim v₂ b)).2 = ((ts 1).realize (Sum.elim v₂ b)).2 ∧
          ((ts 0).realize (Sum.elim v₂ b)).1.val + 1 = ((ts 1).realize (Sum.elim v₂ b)).1.val)
      rw [term_realize_eq (ts 0) v₁ a, term_realize_eq (ts 1) v₁ a,
        term_realize_eq (ts 0) v₂ b, term_realize_eq (ts 1) v₂ b]
      set i := termIdx (ts 0)
      set j := termIdx (ts 1)
      constructor
      · rintro ⟨h1, h2⟩
        have h1v : (a i).2.val = (a j).2.val := congrArg Fin.val h1
        have hd : distInf (a i) (a j) ≤ 2 * 4 ^ k := by
          unfold distInf
          have ha : Int.natAbs (((a i).1.val : ℤ) - (a j).1.val) = 1 := by omega
          have hb : Int.natAbs (((a i).2.val : ℤ) - (a j).2.val) = 0 := by omega
          omega
        rcases heq.2 i j (Or.inl hd) with ⟨hr, hc⟩
        exact ⟨Fin.ext (by omega), by omega⟩
      · rintro ⟨h1, h2⟩
        have h1v : (b i).2.val = (b j).2.val := congrArg Fin.val h1
        have hd : distInf (b i) (b j) ≤ 2 * 4 ^ k := by
          unfold distInf
          have ha : Int.natAbs (((b i).1.val : ℤ) - (b j).1.val) = 1 := by omega
          have hb : Int.natAbs (((b i).2.val : ℤ) - (b j).2.val) = 0 := by omega
          omega
        rcases heq.2 i j (Or.inr hd) with ⟨hr, hc⟩
        exact ⟨Fin.ext (by omega), by omega⟩
    | color c =>
      change (letI := pixelStructure P₁ M₁; P₁ ((ts 0).realize (Sum.elim v₁ a)) = c) ↔
        (letI := pixelStructure P₂ M₂; P₂ ((ts 0).realize (Sum.elim v₂ b)) = c)
      rw [term_realize_eq (ts 0) v₁ a, term_realize_eq (ts 0) v₂ b]
      set i := termIdx (ts 0)
      have hc := congrFun (heq.1 i) (⟨4 ^ k, by omega⟩, ⟨4 ^ k, by omega⟩)
      rw [gridProfile_center, gridProfile_center] at hc
      have hlab : pixelLabel P₁ M₁ (a i) = pixelLabel P₂ M₂ (b i) := Option.some.inj hc
      have hcol : P₁ (a i) = P₂ (b i) := congrArg Prod.fst hlab
      rw [hcol]
    | mark idx =>
      change (letI := pixelStructure P₁ M₁; (ts 0).realize (Sum.elim v₁ a) ∈ M₁ idx) ↔
        (letI := pixelStructure P₂ M₂; (ts 0).realize (Sum.elim v₂ b) ∈ M₂ idx)
      rw [term_realize_eq (ts 0) v₁ a, term_realize_eq (ts 0) v₂ b]
      set i := termIdx (ts 0)
      have hc := congrFun (heq.1 i) (⟨4 ^ k, by omega⟩, ⟨4 ^ k, by omega⟩)
      rw [gridProfile_center, gridProfile_center] at hc
      have hlab : pixelLabel P₁ M₁ (a i) = pixelLabel P₂ M₂ (b i) := Option.some.inj hc
      have hmk := congrFun (congrArg Prod.snd hlab) idx
      simpa [pixelLabel] using hmk
  | imp f₁ f₂ ih₁ ih₂ =>
    simp only [qdepth, max_le_iff] at hk
    exact imp_congr (ih₁ hk.1 hkr heq h1le) (ih₂ hk.2 hkr heq h1le)
  | all f ih =>
    cases k with
    | zero => simp [qdepth] at hk
    | succ k' =>
      simp only [qdepth, Nat.succ_le_succ_iff] at hk
      have hkr' : k' ≤ r := by omega
      have h1le' : 1 ≤ 4 ^ k' := Nat.one_le_pow k' 4 (by omega)
      have he_symm : ∀ y : Pixel side,
          gridProfile P₂ M₂ (4 ^ r) y = gridProfile P₁ M₁ (4 ^ r) (e.symm y) := by
        intro y
        simpa [e.apply_symm_apply y] using (he (e.symm y)).symm
      constructor
      · intro h y
        rcases hanfEquiv_step e.symm he_symm hkr' (hanfEquiv_symm heq) y with ⟨x, hxy⟩
        exact (ih hk hkr' (hanfEquiv_symm hxy) h1le').mp (h x)
      · intro h x
        rcases hanfEquiv_step e he hkr' heq x with ⟨y, hxy⟩
        exact (ih hk hkr' hxy h1le').mpr (h y)

private lemma hanf_sentence_iff {side colors marks : ℕ}
    {P₁ P₂ : Picture side colors} {M₁ M₂ : Fin marks → Set (Pixel side)}
    (φ : (pixelLanguage colors marks).Sentence)
    (e : Pixel side ≃ Pixel side)
    (he : ∀ x : Pixel side,
      gridProfile P₁ M₁ (4 ^ qdepth φ) x = gridProfile P₂ M₂ (4 ^ qdepth φ) (e x)) :
    (letI := pixelStructure P₁ M₁; φ.Realize (Pixel side)) ↔
    (letI := pixelStructure P₂ M₂; φ.Realize (Pixel side)) := by
  have h0 : HanfEquiv P₁ P₂ M₁ M₂ (qdepth φ) default default :=
    ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  exact hanfEquiv_realize e he φ le_rfl le_rfl h0 default default

/-! #### Section 3C: Pigeonhole fooling-set construction separating `Σ₂` from `Σ₁` -/

private abbrev TopHalf (m : ℕ) := (Fin m × Fin (2 * m)) → Fin 2

private def symPic {m : ℕ} (A : TopHalf m) : Picture (2 * m) 2 :=
  fun p =>
    if h : p.1.val < m then A (⟨p.1.val, h⟩, p.2)
    else A (⟨p.1.val - m, by omega⟩, p.2)

private def gluePic {m : ℕ} (A B : TopHalf m) : Picture (2 * m) 2 :=
  fun p =>
    if h : p.1.val < m then A (⟨p.1.val, h⟩, p.2)
    else B (⟨p.1.val - m, by omega⟩, p.2)

private def glueMark {m w : ℕ} (MA MB : Fin w → Set (Pixel (2 * m))) :
    Fin w → Set (Pixel (2 * m)) :=
  fun i => {p | if p.1.val < m then p ∈ MA i else p ∈ MB i}

private lemma two_mul_sq_add_one_le_pow {m : ℕ} (hm : 1 ≤ m) :
    2 * m ^ 2 + 1 ≤ 2 ^ (2 * m) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      ring
    rw [hpow]
    nlinarith

private noncomputable def equiv_of_fiber_card_eq {α β : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq β] (f₁ f₂ : α → β)
    (hcard : ∀ y : β,
      (Finset.univ.filter (fun x => f₁ x = y)).card =
      (Finset.univ.filter (fun x => f₂ x = y)).card) :
    {e : α ≃ α // ∀ x : α, f₁ x = f₂ (e x)} := by
  open Classical in
  have hsub : ∀ y : β,
      Fintype.card {x : α // f₁ x = y} = Fintype.card {x : α // f₂ x = y} := by
    intro y
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact hcard y
  let eFib : ∀ y : β, {x : α // f₁ x = y} ≃ {x : α // f₂ x = y} :=
    fun y => Fintype.equivOfCardEq (hsub y)
  let e : α ≃ α :=
    (Equiv.sigmaFiberEquiv f₁).symm.trans
      ((Equiv.sigmaCongrRight eFib).trans (Equiv.sigmaFiberEquiv f₂))
  refine ⟨e, fun x => ?_⟩
  have hprop := (eFib (f₁ x) ⟨x, rfl⟩).property
  change f₁ x = f₂ (eFib (f₁ x) ⟨x, rfl⟩).val
  exact hprop.symm

private lemma level_one :
    ∃ colors : ℕ, 0 < colors ∧
      ∃ upper : SigmaSentence colors 2, ∀ lower : SigmaSentence colors 1,
        ∃ side : ℕ, 0 < side ∧ ∃ P : Picture side colors,
          ¬ (upper.Holds P ↔ lower.Holds P) := by
  open Classical in
  refine ⟨2, by omega, upper1, ?_⟩
  intro lower
  rcases lower with ⟨widths, hlen, matrix⟩
  cases widths with
  | nil => simp at hlen
  | cons w tail =>
    cases tail with
    | cons _ _ => simp at hlen
    | nil =>
      by_contra hall
      push Not at hall
      let matrixW : (pixelLanguage 2 w).Sentence := matrix
      set r : ℕ := qdepth matrixW
      set R : ℕ := 4 ^ r
      obtain ⟨T, hT⟩ : ∃ T : ℕ, T = Fintype.card (Profile 2 w R) := ⟨_, rfl⟩
      obtain ⟨m, hm_pos, hm_R, hm_big⟩ :
          ∃ m : ℕ, 1 ≤ m ∧ R ≤ m ∧ 2 * R * (w + 1) + T + 1 ≤ m :=
        ⟨max R (2 * R * (w + 1) + T + 1),
          le_trans (by omega) (le_max_right _ _), le_max_left _ _, le_max_right _ _⟩
      have hside_pos : 0 < 2 * m := by omega
      -- Every symmetric picture satisfies `upper1`, hence satisfies `lower` with some marking
      have hex_mark : ∀ A : TopHalf m,
          ∃ M : Fin w → Set (Pixel (2 * m)),
            letI := pixelStructure (symPic A) M
            matrixW.Realize (Pixel (2 * m)) := by
        intro A
        have hup : upper1.Holds (symPic A) := by
          rw [upper1_holds_iff hside_pos]
          refine ⟨⟨m, by omega⟩, fun r0 c0 => ?_⟩
          have hr1 : r0.val < m := by omega
          have hr2 : ¬ (r0.val + 2 * m / 2 < m) := by omega
          unfold symPic
          rw [dif_pos hr1, dif_neg hr2]
          congr 1
          exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
        have hlo : (⟨[w], hlen, matrix⟩ : SigmaSentence 2 1).Holds (symPic A) :=
          (hall (2 * m) hside_pos (symPic A)).mp hup
        unfold SigmaSentence.Holds at hlo
        rwa [realizePrefix_singleton] at hlo
      let MA : TopHalf m → (Fin w → Set (Pixel (2 * m))) :=
        fun A => (hex_mark A).choose
      have hMA : ∀ A : TopHalf m,
          letI := pixelStructure (symPic A) (MA A)
          matrixW.Realize (Pixel (2 * m)) :=
        fun A => (hex_mark A).choose_spec
      -- Signature = (middle band of height 2R) × (bottom-half R-profile histogram)
      let Band := (Fin (2 * R) × Fin (2 * m)) → PixelLabel 2 w
      let Hist := Profile 2 w R → Fin (2 * m ^ 2 + 1)
      let BotPix := {p : Pixel (2 * m) // m ≤ p.1.val}
      have hBot_card : Fintype.card BotPix ≤ 2 * m ^ 2 := by
        have hle : Fintype.card BotPix = m * (2 * m) := by
          let eBot : BotPix ≃ Fin m × Fin (2 * m) :=
            { toFun := fun ⟨p, hp⟩ => (⟨p.1.val - m, by omega⟩, p.2)
              invFun := fun ⟨r0, c0⟩ => ⟨(⟨r0.val + m, by omega⟩, c0), by dsimp only; omega⟩
              left_inv := fun ⟨⟨r0, c0⟩, hp⟩ => by
                apply Subtype.ext
                dsimp only at hp
                exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
              right_inv := fun ⟨r0, c0⟩ => by
                exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl }
          rw [Fintype.card_congr eBot, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        rw [hle]; ring_nf; exact le_refl _
      let sig : TopHalf m → Band × Hist := fun A =>
        (fun ⟨dr, c⟩ => pixelLabel (symPic A) (MA A) (⟨m - R + dr.val, by omega⟩, c),
         fun τ => ⟨(Finset.univ.filter (fun p : BotPix =>
             gridProfile (symPic A) (MA A) R p.val = τ)).card, by
           have h1 := Finset.card_filter_le (s := (Finset.univ : Finset BotPix))
             (p := fun p : BotPix => gridProfile (symPic A) (MA A) R p.val = τ)
           rw [Finset.card_univ] at h1
           omega⟩)
      -- Cardinality comparison: `card (Band × Hist) < card (TopHalf m)`
      have hcard_lt : Fintype.card (Band × Hist) < Fintype.card (TopHalf m) := by
        have htop : Fintype.card (TopHalf m) = 2 ^ (2 * m ^ 2) := by
          simp only [TopHalf, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
          congr 1; ring
        have hband : Fintype.card Band = 2 ^ (4 * R * (w + 1) * m) := by
          simp only [Band, PixelLabel, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_bool]
          rw [show 2 * 2 ^ w = 2 ^ (w + 1) by rw [pow_succ]; ring, ← pow_mul]
          congr 1; ring
        have hhist : Fintype.card Hist ≤ 2 ^ (2 * T * m) := by
          change Fintype.card (Profile 2 w R → Fin (2 * m ^ 2 + 1)) ≤ 2 ^ (2 * T * m)
          rw [Fintype.card_fun, Fintype.card_fin, ← hT]
          calc (2 * m ^ 2 + 1) ^ T ≤ (2 ^ (2 * m)) ^ T :=
                Nat.pow_le_pow_left (two_mul_sq_add_one_le_pow hm_pos) T
            _ = 2 ^ (2 * T * m) := by rw [← pow_mul]; congr 1; ring
        rw [Fintype.card_prod, htop, hband]
        have hprod : 2 ^ (4 * R * (w + 1) * m) * Fintype.card Hist ≤
            2 ^ ((4 * R * (w + 1) + 2 * T) * m) := by
          calc 2 ^ (4 * R * (w + 1) * m) * Fintype.card Hist
              ≤ 2 ^ (4 * R * (w + 1) * m) * 2 ^ (2 * T * m) := Nat.mul_le_mul_left _ hhist
            _ = 2 ^ (4 * R * (w + 1) * m + 2 * T * m) := (pow_add 2 _ _).symm
            _ = 2 ^ ((4 * R * (w + 1) + 2 * T) * m) := by congr 1; ring
        have hexp : (4 * R * (w + 1) + 2 * T) * m < 2 * m ^ 2 := by
          nlinarith
        exact lt_of_le_of_lt hprod (Nat.pow_lt_pow_right (by omega) hexp)
      -- Pigeonhole gives two distinct top halves `A ≠ B` with identical signature
      rcases Fintype.exists_ne_map_eq_of_card_lt sig hcard_lt with ⟨A, B, hAB_ne, hsig⟩
      have hband_eq : ∀ p : Pixel (2 * m), m - R ≤ p.1.val → p.1.val < m + R →
          pixelLabel (symPic A) (MA A) p = pixelLabel (symPic B) (MA B) p := by
        intro p hlo hhi
        have h := congrFun (congrArg Prod.fst hsig) (⟨p.1.val - (m - R), by omega⟩, p.2)
        have hrow : (⟨m - R + (p.1.val - (m - R)), by omega⟩ : Fin (2 * m)) = p.1 :=
          Fin.ext (by dsimp only; omega)
        dsimp only [sig] at h
        rw [hrow] at h
        exact h
      have hhist_eq : ∀ τ : Profile 2 w R,
          (Finset.univ.filter (fun p : BotPix =>
            gridProfile (symPic A) (MA A) R p.val = τ)).card =
          (Finset.univ.filter (fun p : BotPix =>
            gridProfile (symPic B) (MA B) R p.val = τ)).card := by
        intro τ
        have h := congrFun (congrArg Prod.snd hsig) τ
        exact congrArg Fin.val h
      -- Glued structure `(Pglue, Mglue)` matches `A` on top-half profiles and `B` on bottom-half profiles
      let Pglue : Picture (2 * m) 2 := gluePic A B
      let Mglue : Fin w → Set (Pixel (2 * m)) := glueMark (MA A) (MA B)
      have hlab_top : ∀ p : Pixel (2 * m), p.1.val < m + R →
          pixelLabel Pglue Mglue p = pixelLabel (symPic A) (MA A) p := by
        intro p hp
        by_cases hlt : p.1.val < m
        · apply Prod.ext
          · simp [pixelLabel, Pglue, gluePic, symPic, hlt]
          · funext i
            simp [pixelLabel, Mglue, glueMark, hlt]
        · have htoB : pixelLabel Pglue Mglue p = pixelLabel (symPic B) (MA B) p := by
            apply Prod.ext
            · simp [pixelLabel, Pglue, gluePic, symPic, hlt]
            · funext i
              simp [pixelLabel, Mglue, glueMark, hlt]
          exact htoB.trans (hband_eq p (by omega) hp).symm
      have hlab_bot : ∀ p : Pixel (2 * m), m - R ≤ p.1.val →
          pixelLabel Pglue Mglue p = pixelLabel (symPic B) (MA B) p := by
        intro p hp
        by_cases hlt : p.1.val < m
        · have htoA : pixelLabel Pglue Mglue p = pixelLabel (symPic A) (MA A) p := by
            apply Prod.ext
            · simp [pixelLabel, Pglue, gluePic, symPic, hlt]
            · funext i
              simp [pixelLabel, Mglue, glueMark, hlt]
          exact htoA.trans (hband_eq p hp (by omega))
        · apply Prod.ext
          · simp [pixelLabel, Pglue, gluePic, symPic, hlt]
          · funext i
            simp [pixelLabel, Mglue, glueMark, hlt]
      have hprof_top : ∀ p : Pixel (2 * m), p.1.val < m →
          gridProfile (symPic A) (MA A) R p = gridProfile Pglue Mglue R p := by
        intro p hp
        funext ⟨dr, dc⟩
        unfold gridProfile
        split_ifs with h
        · congr 1
          exact (hlab_top _ (by dsimp only; omega)).symm
        · rfl
      have hprof_bot : ∀ p : Pixel (2 * m), m ≤ p.1.val →
          gridProfile (symPic B) (MA B) R p = gridProfile Pglue Mglue R p := by
        intro p hp
        funext ⟨dr, dc⟩
        unfold gridProfile
        split_ifs with h
        · congr 1
          exact (hlab_bot _ (by dsimp only; omega)).symm
        · rfl
      -- Build global `R`-profile-preserving bijection `e : Pixel (2 * m) ≃ Pixel (2 * m)`
      rcases equiv_of_fiber_card_eq
          (fun p : BotPix => gridProfile (symPic A) (MA A) R p.val)
          (fun p : BotPix => gridProfile (symPic B) (MA B) R p.val) hhist_eq with
        ⟨eBot, heBot⟩
      let e : Pixel (2 * m) ≃ Pixel (2 * m) :=
        { toFun := fun p => if h : m ≤ p.1.val then (eBot ⟨p, h⟩).val else p
          invFun := fun p => if h : m ≤ p.1.val then (eBot.symm ⟨p, h⟩).val else p
          left_inv := fun p => by
            by_cases h : m ≤ p.1.val
            · simp only [dif_pos h, (eBot ⟨p, h⟩).property, ↓reduceDIte, Subtype.coe_eta,
                Equiv.symm_apply_apply]
            · simp only [dif_neg h]
          right_inv := fun p => by
            by_cases h : m ≤ p.1.val
            · simp only [dif_pos h, (eBot.symm ⟨p, h⟩).property, ↓reduceDIte, Subtype.coe_eta,
                Equiv.apply_symm_apply]
            · simp only [dif_neg h] }
      have he_prof : ∀ x : Pixel (2 * m),
          gridProfile (symPic A) (MA A) R x =
          gridProfile Pglue Mglue R (e x) := by
        intro x
        by_cases h : m ≤ x.1.val
        · simp only [e, Equiv.coe_fn_mk, dif_pos h]
          exact (heBot ⟨x, h⟩).trans (hprof_bot (eBot ⟨x, h⟩).val (eBot ⟨x, h⟩).property)
        · simp only [e, Equiv.coe_fn_mk, dif_neg h]
          exact hprof_top x (by omega)
      -- By Hanf locality, `(Pglue, Mglue)` satisfies `matrix`, so `lower.Holds Pglue`
      have hglue_sat :
          letI := pixelStructure Pglue Mglue
          matrixW.Realize (Pixel (2 * m)) :=
        (hanf_sentence_iff matrixW e he_prof).mp (hMA A)
      have hglue_lower : (⟨[w], hlen, matrix⟩ : SigmaSentence 2 1).Holds Pglue := by
        unfold SigmaSentence.Holds
        rw [realizePrefix_singleton]
        exact ⟨Mglue, hglue_sat⟩
      -- Yet `A ≠ B`, so `Pglue` is NOT half-symmetric, contradicting `upper1 ↔ lower`
      have hglue_not_upper : ¬ upper1.Holds Pglue := by
        rw [upper1_holds_iff hside_pos]
        rintro ⟨_, hsym⟩
        apply hAB_ne
        funext ⟨r0, c0⟩
        have hs := hsym ⟨r0.val, by omega⟩ c0
        have hr1 : r0.val < m := r0.isLt
        have hr2 : ¬ (r0.val + 2 * m / 2 < m) := by omega
        dsimp only [Pglue, gluePic] at hs
        rw [dif_pos hr1, dif_neg hr2] at hs
        simpa [show r0.val + 2 * m / 2 - m = r0.val by omega] using hs
      exact hglue_not_upper ((hall (2 * m) hside_pos Pglue).mpr hglue_lower)

end OMAProof.MSOPictures

/-! ### Main theorem: proof of `H1` -/

theorem OMA.solution :
    OMA.R_opg_mso_alternation_hierarchy_over_pictures_R1.H1 := by
  intro k hk
  interval_cases k
  · exact OMAProof.MSOPictures.level_zero
  · exact OMAProof.MSOPictures.level_one

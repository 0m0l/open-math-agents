import OMAStatements.S_mo_340220

namespace OMA.S_mo_340220

open Finset MonoidAlgebra
open scoped BigOperators

private abbrev Perm (k : ℕ) := Equiv.Perm (Fin k)
private abbrev idxRow {k : ℕ} {μ : YoungDiagram} (T : Fin k ≃ μ.cells) (i : Fin k) := (T i).1.1
private abbrev idxCol {k : ℕ} {μ : YoungDiagram} (T : Fin k ≃ μ.cells) (i : Fin k) := (T i).1.2
private noncomputable abbrev basisElt {k : ℕ} (p : Perm k) : GroupAlg k := single p 1
private abbrev sg {k : ℕ} (p : Perm k) : ℂ := (((Equiv.Perm.sign p : ℤ) : ℂ))

variable {k : ℕ} {μ : YoungDiagram} (T : Fin k ≃ μ.cells)

private theorem mem_row {p : Perm k} : p ∈ rowGroup T ↔ ∀ i, idxRow T (p i) = idxRow T i := by
  simp [rowGroup]

private theorem mem_col {p : Perm k} : p ∈ colGroup T ↔ ∀ i, idxCol T (p i) = idxCol T i := by
  simp [colGroup]

private theorem preserve_mul (f : Fin k → ℕ) {p q : Perm k}
    (hp : ∀ i, f (p i) = f i) (hq : ∀ i, f (q i) = f i) : ∀ i, f ((p * q) i) = f i :=
  fun i => (hp (q i)).trans (hq i)

private theorem preserve_inv (f : Fin k → ℕ) {p : Perm k}
    (hp : ∀ i, f (p i) = f i) : ∀ i, f (p⁻¹ i) = f i := by
  intro i
  simpa using (hp (p⁻¹ i)).symm

private theorem preserve_swap (f : Fin k → ℕ) {i j : Fin k} (h : f i = f j) :
    ∀ x, f (Equiv.swap i j x) = f x := by
  intro x
  by_cases hi : x = i
  · subst x
    simpa using h.symm
  by_cases hj : x = j
  · subst x
    simpa using h
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

private theorem row_col_inter {p : Perm k} (hr : p ∈ rowGroup T) (hc : p ∈ colGroup T) : p = 1 := by
  apply Equiv.ext
  intro i
  apply T.injective
  apply Subtype.ext
  exact Prod.ext ((mem_row T).1 hr i) ((mem_col T).1 hc i)

private theorem sg_mul (p q : Perm k) : sg (p * q) = sg p * sg q := by
  simp [sg, Units.val_mul]

private theorem sg_inv (q : Perm k) : sg q⁻¹ = sg q := by
  have h := Equiv.Perm.sign_inv q
  exact congrArg (fun u : ℤˣ => ((u : ℤ) : ℂ)) h

private theorem sg_square (q : Perm k) : sg q * sg q = 1 := by
  calc
    sg q * sg q = sg q⁻¹ * sg q := congrArg (· * sg q) (sg_inv q).symm
    _ = 1 := by rw [← sg_mul, inv_mul_cancel]; simp

private theorem basis_mul (p q : Perm k) : basisElt p * basisElt q = basisElt (p * q) := by
  simp

private theorem coeff_sum {ι : Type} (s : Finset ι) (f : ι → GroupAlg k) (p : Perm k) :
    (∑ i ∈ s, f i).coeff p = ∑ i ∈ s, (f i).coeff p := by
  simp

private theorem row_coeff (p : Perm k) : (rowSymmetrizer T).coeff p = if p ∈ rowGroup T then 1 else 0 := by
  classical
  rw [rowSymmetrizer, coeff_sum]
  simp [Finsupp.single_apply, Finset.sum_ite_eq']

private theorem col_coeff (p : Perm k) :
    (colAntisymmetrizer T).coeff p = if p ∈ colGroup T then sg p else 0 := by
  classical
  rw [colAntisymmetrizer, coeff_sum]
  simp [Finsupp.single_apply, Finset.sum_ite_eq']

private theorem row_left {p : Perm k} (hp : p ∈ rowGroup T) :
    basisElt p * rowSymmetrizer T = rowSymmetrizer T := by
  classical
  ext g
  simp only [coeff_single_mul_apply, one_mul, row_coeff]
  have he : p⁻¹ * g ∈ rowGroup T ↔ g ∈ rowGroup T := by
    constructor
    · intro h
      have h' := preserve_mul (idxRow T) ((mem_row T).1 hp) ((mem_row T).1 h)
      exact (mem_row T).2 (by simpa [mul_assoc] using h')
    · intro h
      exact (mem_row T).2 (preserve_mul (idxRow T) (preserve_inv _ ((mem_row T).1 hp)) ((mem_row T).1 h))
  simp only [he]

private theorem col_right {q : Perm k} (hq : q ∈ colGroup T) :
    colAntisymmetrizer T * basisElt q = sg q • colAntisymmetrizer T := by
  classical
  ext g
  simp only [coeff_mul_single_apply, mul_one, coeff_smul_apply, smul_eq_mul, col_coeff]
  have he : g * q⁻¹ ∈ colGroup T ↔ g ∈ colGroup T := by
    constructor
    · intro h
      have h' := preserve_mul (idxCol T) ((mem_col T).1 h) ((mem_col T).1 hq)
      exact (mem_col T).2 (by simpa [mul_assoc] using h')
    · intro h
      exact (mem_col T).2 (preserve_mul (idxCol T) ((mem_col T).1 h) (preserve_inv _ ((mem_col T).1 hq)))
  simp only [he]
  split
  · rw [sg_mul, sg_inv, mul_comm]
  · simp

private theorem young_coeff_one : (youngSymmetrizer T).coeff 1 = 1 := by
  classical
  unfold youngSymmetrizer rowSymmetrizer
  rw [Finset.sum_mul, coeff_sum]
  calc
    _ = ∑ p ∈ rowGroup T, (if p = 1 then (1 : ℂ) else 0) := by
      apply Finset.sum_congr rfl
      intro p hp
      simp only [coeff_single_mul_apply, one_mul, mul_one]
      by_cases h : p = 1
      · subst p
        simp [col_coeff, mem_col]
      · have hc : p⁻¹ ∉ colGroup T := by
          intro hq
          apply h
          exact row_col_inter T hp ((mem_col T).2 (by simpa using preserve_inv (idxCol T) ((mem_col T).1 hq)))
        simp [col_coeff, hc, h]
    _ = _ := by simp [Finset.sum_ite_eq', mem_row]

private theorem young_symmetry {p q : Perm k} (hp : p ∈ rowGroup T) (hq : q ∈ colGroup T) :
    basisElt p * youngSymmetrizer T * basisElt q = sg q • youngSymmetrizer T := by
  unfold youngSymmetrizer
  rw [← mul_assoc (basisElt p), row_left T hp, mul_assoc, col_right T hq, mul_smul_comm]

private theorem cell_bound (i : Fin k) : idxCol T i < μ.rowLen (idxRow T i) :=
  YoungDiagram.mem_iff_lt_rowLen.mp (show (T i).1 ∈ μ from (T i).2)

private theorem actual_slice_card (r t : ℕ) :
    ((univ.filter fun i : Fin k => idxCol T i < t).filter fun i => idxRow T i = r).card =
      min (μ.rowLen r) t := by
  classical
  rw [← card_range (min (μ.rowLen r) t)]
  refine card_bij (fun i _ => idxCol T i) ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    apply mem_range.2
    exact lt_min (hi.2 ▸ cell_bound T i) hi.1
  · intro i hi j hj hij
    simp only [mem_filter, mem_univ, true_and] at hi hj
    exact T.injective (Subtype.ext (Prod.ext (hi.2.trans hj.2.symm) hij))
  · intro j hj
    have hb := lt_min_iff.mp (mem_range.mp hj)
    let x : μ.cells := ⟨(r, j), YoungDiagram.mem_iff_lt_rowLen.mpr hb.1⟩
    refine ⟨T.symm x, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and, idxCol, idxRow, T.apply_symm_apply]
      exact ⟨hb.2, rfl⟩
    · simp only [idxCol, T.apply_symm_apply, x]

private theorem actual_row_card (r : ℕ) :
    (univ.filter fun i : Fin k => idxRow T i = r).card = μ.rowLen r := by
  have h := actual_slice_card T r (μ.rowLen r)
  rw [min_self] at h
  have hs : ((univ.filter fun i : Fin k => idxCol T i < μ.rowLen r).filter fun i => idxRow T i = r) =
      univ.filter (fun i : Fin k => idxRow T i = r) := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun hi => ⟨hi ▸ cell_bound T i, hi⟩⟩
  rwa [hs] at h

private theorem assigned_cell (g : Perm k) (f : Fin k → ℕ)
    (hf : ∀ i, f i = idxCol T (g⁻¹ i))
    (hinj : ∀ i j, idxRow T i = idxRow T j → f i = f j → i = j) (i : Fin k) :
    f i < μ.rowLen (idxRow T i) := by
  classical
  let r := idxRow T i
  let t := μ.rowLen r
  let rows := univ.image (idxRow T)
  let A := univ.filter (fun j : Fin k => f j < t)
  let B := univ.filter (fun j : Fin k => idxCol T j < t)
  let Ac (j : ℕ) := (A.filter fun x => idxRow T x = j).card
  let Bc (j : ℕ) := (B.filter fun x => idxRow T x = j).card
  have hB (j : ℕ) : Bc j = min (μ.rowLen j) t := actual_slice_card T j t
  have hA (j : ℕ) : Ac j ≤ Bc j := by
    rw [hB]
    apply le_min
    · rw [← actual_row_card T j]
      apply card_le_card
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
    · rw [← card_range t]
      apply card_le_card_of_injOn f
      · intro x hx
        exact mem_range.mpr (mem_filter.mp (mem_filter.mp hx).1).2
      · intro x hx y hy he
        exact hinj x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
  have hcard : A.card = B.card := by
    refine card_bij (fun x _ => g⁻¹ x) ?_ ?_ ?_
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _, by simpa [hf x] using (mem_filter.mp hx).2⟩
    · intro x _ y _ hxy
      exact g.symm.injective hxy
    · intro x hx
      refine ⟨g x, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
      simpa [hf] using (mem_filter.mp hx).2
  have hAs : A.card = ∑ j ∈ rows, Ac j := card_eq_sum_card_fiberwise (fun x _ => mem_image_of_mem _ (mem_univ _))
  have hBs : B.card = ∑ j ∈ rows, Bc j := card_eq_sum_card_fiberwise (fun x _ => mem_image_of_mem _ (mem_univ _))
  have hr : r ∈ rows := mem_image_of_mem _ (mem_univ i)
  have hre : Ac r = Bc r := (sum_eq_sum_iff_of_le fun j _ => hA j).1
    (hAs.symm.trans (hcard.trans hBs)) r hr
  have hfull : A.filter (fun x => idxRow T x = r) = univ.filter (fun x : Fin k => idxRow T x = r) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
    · rw [actual_row_card T r]
      change μ.rowLen r ≤ Ac r
      rw [hre, hB, show t = μ.rowLen r from rfl, min_self]
  have hi : i ∈ A.filter (fun x => idxRow T x = r) := by rw [hfull]; simp [r]
  exact (mem_filter.mp (mem_filter.mp hi).1).2

private theorem dichotomy (g : Perm k) :
    (∃ p ∈ rowGroup T, ∃ q ∈ colGroup T, g = p * q) ∨
    ∃ t ∈ rowGroup T, ∃ s ∈ colGroup T, t * g * s = g ∧ sg s = -1 := by
  classical
  let f (i : Fin k) := idxCol T (g⁻¹ i)
  by_cases h : ∀ i j, idxRow T i = idxRow T j → f i = f j → i = j
  · left
    let cell (i : Fin k) : μ.cells := ⟨(idxRow T i, f i),
      YoungDiagram.mem_iff_lt_rowLen.mpr (assigned_cell T g f (fun _ => rfl) h i)⟩
    let e (i : Fin k) := T.symm (cell i)
    have he : Function.Injective e := by
      intro i j hij
      have hc := T.symm.injective hij
      have hrow := congrArg (fun c : μ.cells => c.1.1) hc
      have hcol := congrArg (fun c : μ.cells => c.1.2) hc
      exact h i j hrow hcol
    let p : Perm k := Equiv.ofBijective e ⟨he, Finite.injective_iff_surjective.mp he⟩
    have hr : ∀ i, idxRow T (p i) = idxRow T i := by
      intro i
      change idxRow T (T.symm (cell i)) = _
      unfold idxRow
      rw [T.apply_symm_apply]
    have hc : ∀ i, idxCol T ((p * g) i) = idxCol T i := by
      intro i
      change idxCol T (T.symm (cell (g i))) = _
      unfold idxCol
      rw [T.apply_symm_apply]
      change idxCol T (g⁻¹ (g i)) = idxCol T i
      simp
    exact ⟨p⁻¹, (mem_row T).2 (preserve_inv (idxRow T) hr), p * g,
      (mem_col T).2 hc, by simp⟩
  · right
    push Not at h
    obtain ⟨i, j, hr, hc, hne⟩ := h
    let t := Equiv.swap i j
    let s := Equiv.swap (g⁻¹ i) (g⁻¹ j)
    have hs : g⁻¹ * t * g = s := by
      apply Equiv.ext
      intro x
      simp only [Equiv.Perm.mul_apply]
      by_cases hi : x = g⁻¹ i
      · subst x
        simp [s, t]
      by_cases hj : x = g⁻¹ j
      · subst x
        simp [s, t]
      have hi' : g x ≠ i := fun e => hi (by rw [← e]; simp)
      have hj' : g x ≠ j := fun e => hj (by rw [← e]; simp)
      have hx : s x = x := Equiv.swap_apply_of_ne_of_ne hi hj
      change g⁻¹ (t (g x)) = s x
      rw [hx, show t (g x) = g x from Equiv.swap_apply_of_ne_of_ne hi' hj']
      simp
    refine ⟨t, (mem_row T).2 (preserve_swap _ hr), s, (mem_col T).2 (preserve_swap _ hc), ?_, ?_⟩
    · calc
        t * g * s = t * t * g := by rw [← hs]; group
        _ = g := by simp [t, Equiv.swap_mul_self]
    · have hne' : g⁻¹ i ≠ g⁻¹ j := fun e => hne (g.symm.injective e)
      have hsign : Equiv.Perm.sign s = -1 := Equiv.Perm.sign_swap hne'
      change ((Equiv.Perm.sign s : ℤ) : ℂ) = -1
      rw [hsign]
      simp

private theorem scaled_coeff {x : GroupAlg k}
    (hx : ∀ p ∈ rowGroup T, ∀ q ∈ colGroup T,
      basisElt p * x * basisElt q = sg q • x)
    {p q : Perm k} (hp : p ∈ rowGroup T) (hq : q ∈ colGroup T) (g : Perm k) :
    x.coeff g = sg q * x.coeff (p * g * q) := by
  have h := congrArg (fun y : GroupAlg k => y.coeff (p * g * q)) (hx p hp q hq)
  simpa [mul_assoc] using h

private theorem sandwich_line (x : GroupAlg k)
    (hx : ∀ p ∈ rowGroup T, ∀ q ∈ colGroup T,
      basisElt p * x * basisElt q = sg q • x) :
    x = x.coeff 1 • youngSymmetrizer T := by
  classical
  ext g
  simp only [coeff_smul_apply, smul_eq_mul]
  rcases dichotomy T g with ⟨p, hp, q, hq, rfl⟩ | ⟨t, ht, s, hs, hfix, hneg⟩
  · have h1 := scaled_coeff T hx hp hq 1
    have h2 := scaled_coeff T (fun _ hp _ hq => young_symmetry T hp hq) hp hq 1
    simp only [mul_one, young_coeff_one] at h1 h2
    have hsquare := sg_square q
    calc
      x.coeff (p * q) = sg q * x.coeff 1 := by
        rw [h1, ← mul_assoc, hsquare, one_mul]
      _ = x.coeff 1 * (youngSymmetrizer T).coeff (p * q) := by
        have he : (youngSymmetrizer T).coeff (p * q) = sg q := by
          calc
            _ = (sg q * sg q) * (youngSymmetrizer T).coeff (p * q) := by rw [hsquare, one_mul]
            _ = sg q := by rw [mul_assoc, ← h2, mul_one]
        rw [he, mul_comm]
  · have h1 := scaled_coeff T hx ht hs g
    have h2 := scaled_coeff T (fun _ hp _ hq => young_symmetry T hp hq) ht hs g
    rw [hfix, hneg, neg_one_mul] at h1 h2
    have hzero : x.coeff g = 0 := by linear_combination h1 / 2
    have hzero' : (youngSymmetrizer T).coeff g = 0 := by linear_combination h2 / 2
    simp [hzero, hzero']

private theorem sandwich (y : GroupAlg k) :
    youngSymmetrizer T * y * youngSymmetrizer T =
      (youngSymmetrizer T * y * youngSymmetrizer T).coeff 1 • youngSymmetrizer T := by
  apply sandwich_line T
  intro p hp q hq
  unfold youngSymmetrizer
  rw [show basisElt p * ((rowSymmetrizer T * colAntisymmetrizer T) * y *
      (rowSymmetrizer T * colAntisymmetrizer T)) * basisElt q =
      (((basisElt p * rowSymmetrizer T) * colAntisymmetrizer T) * y * rowSymmetrizer T) *
        (colAntisymmetrizer T * basisElt q) by simp only [mul_assoc]]
  rw [row_left T hp, col_right T hq, mul_smul_comm]
  simp only [mul_assoc]

private theorem trace_lmul (x : GroupAlg k) :
    LinearMap.trace ℂ (GroupAlg k) (Algebra.lmul ℂ (GroupAlg k) x) =
      (Fintype.card (Perm k) : ℂ) * x.coeff 1 := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ (MonoidAlgebra.basis (Perm k) ℂ), Matrix.trace]
  have he (p : Perm k) : (Algebra.lmul ℂ (GroupAlg k) x).toMatrix
      (MonoidAlgebra.basis (Perm k) ℂ) (MonoidAlgebra.basis (Perm k) ℂ) p p = x.coeff 1 := by
    rw [LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply]
    change (x * single p 1).coeff p = _
    simp
  change (∑ p : Perm k, (Algebra.lmul ℂ (GroupAlg k) x).toMatrix
    (MonoidAlgebra.basis (Perm k) ℂ) (MonoidAlgebra.basis (Perm k) ℂ) p p) = _
  simp_rw [he]
  simp [nsmul_eq_mul]

private theorem coeff_nonzero_not_square_zero {x : GroupAlg k} (h : x.coeff 1 ≠ 0) :
    x * x ≠ 0 := by
  intro hx
  have hn : IsNilpotent (Algebra.lmul ℂ (GroupAlg k) x) := by
    refine ⟨2, ?_⟩
    rw [← map_pow, pow_two, hx, map_zero]
  have he := LinearMap.isNilpotent_trace_of_isNilpotent hn
  rw [trace_lmul] at he
  have hc : (Fintype.card (Perm k) : ℂ) ≠ 0 := by simp
  exact (mul_ne_zero hc h) he.eq_zero

private theorem average_coeff_one : (omega T).coeff 1 = (Fintype.card (Perm k) : ℂ) := by
  unfold omega
  rw [coeff_sum]
  simp [young_coeff_one, nsmul_eq_mul]

private theorem average_ne_zero : omega T ≠ 0 := by
  intro h
  have e := average_coeff_one T
  rw [h] at e
  exact (by simp : (Fintype.card (Perm k) : ℂ) ≠ 0) (by simpa using e.symm)

private theorem average_conj (g : Perm k) :
    basisElt g * omega T * basisElt g⁻¹ = omega T := by
  classical
  unfold omega
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Fintype.sum_equiv (Equiv.mulLeft g)
  intro p
  change basisElt g * (basisElt p * youngSymmetrizer T * basisElt p⁻¹) * basisElt g⁻¹ =
    basisElt (g * p) * youngSymmetrizer T * basisElt (g * p)⁻¹
  simp only [mul_inv_rev, ← basis_mul, mul_assoc]

private theorem average_central (x : GroupAlg k) : x * omega T = omega T * x := by
  apply MonoidAlgebra.induction_on (motive := fun x => x * omega T = omega T * x) x
  · intro g
    have h := congrArg (· * basisElt g) (average_conj T g)
    have ho : basisElt (1 : Perm k) = (1 : GroupAlg k) := MonoidAlgebra.one_def.symm
    change basisElt g * omega T = omega T * basisElt g
    simpa only [mul_assoc, basis_mul, inv_mul_cancel, ho, mul_one] using h
  · intro x y hx hy
    rw [add_mul, mul_add, hx, hy]
  · intro r x hx
    rw [smul_mul_assoc, mul_smul_comm, hx]

private noncomputable def conjCoeffs (k : ℕ) : GroupAlg k →+* GroupAlg k :=
  MonoidAlgebra.mapRingHom (Perm k) (starRingEnd ℂ)

private theorem conj_young : conjCoeffs k (youngSymmetrizer T) = youngSymmetrizer T := by
  simp [conjCoeffs, youngSymmetrizer, rowSymmetrizer, colAntisymmetrizer, map_sum,
    MonoidAlgebra.mapRingHom_single]

private theorem conj_average : conjCoeffs k (omega T) = omega T := by
  simp [omega, map_sum, map_mul, conj_young, show ∀ p : Perm k, conjCoeffs k (basisElt p) = basisElt p by
    intro p; simp [conjCoeffs, MonoidAlgebra.mapRingHom_single]]

private theorem average_scaled : ∃ a : ℂ,
    omega T * youngSymmetrizer T = a • youngSymmetrizer T ∧
      omega T * omega T = a • omega T := by
  let c := youngSymmetrizer T
  let m := (c * c).coeff 1
  have hc2 : c * c = m • c := by simpa [c, m] using sandwich T 1
  have hm : m ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at hc2
    exact coeff_nonzero_not_square_zero (by simp [c, young_coeff_one]) hc2
  let a := (c * omega T * c).coeff 1 / m
  have hscale : omega T * c = a • c := by
    have hs : m • (omega T * c) = (c * omega T * c).coeff 1 • c := by
      calc
        _ = omega T * (c * c) := by rw [hc2, mul_smul_comm]
        _ = (c * omega T) * c := by rw [← mul_assoc, average_central T c]
        _ = _ := sandwich T (omega T)
    calc
      _ = m⁻¹ • (m • (omega T * c)) := by rw [smul_smul, inv_mul_cancel₀ hm, one_smul]
      _ = _ := by rw [hs, smul_smul, mul_comm, ← div_eq_mul_inv]
  refine ⟨a, hscale, ?_⟩
  conv_lhs => arg 2; unfold omega
  rw [Finset.mul_sum]
  conv_rhs => unfold omega; rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  change omega T * (basisElt p * c * basisElt p⁻¹) = a • (basisElt p * c * basisElt p⁻¹)
  rw [← mul_assoc, ← mul_assoc, ← average_central T (basisElt p), mul_assoc (basisElt p), hscale,
    mul_smul_comm, smul_mul_assoc]

end OMA.S_mo_340220

open OMA.S_mo_340220 in
theorem OMA.solution : type_of% @OMA.S_mo_340220.main := by
  intro k μ T
  refine ⟨average_ne_zero T, ?_⟩
  obtain ⟨a, hc, ha⟩ := average_scaled T
  have hne : a ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at ha
    exact coeff_nonzero_not_square_zero (by rw [average_coeff_one]; simp) ha
  have hcoeff : (omega T * youngSymmetrizer T).coeff 1 = a := by
    rw [hc, MonoidAlgebra.coeff_smul_apply, smul_eq_mul, young_coeff_one, mul_one]
  have hreal : (starRingEnd ℂ) a = a := by
    rw [← hcoeff, ← MonoidAlgebra.coeff_mapRingHom]
    change (conjCoeffs k (omega T * youngSymmetrizer T)).coeff 1 = _
    rw [map_mul, conj_average, conj_young]
  obtain ⟨n, hn⟩ := Complex.conj_eq_iff_real.1 hreal
  exact ⟨n, fun hz => hne (by simp [hn, hz]), hn ▸ ha⟩

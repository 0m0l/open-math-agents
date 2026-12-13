import OMAStatements.S_mo_25118

open OMA.S_mo_25118
open scoped BigOperators Matrix Pointwise

noncomputable section

private abbrev C := AddMonoidAlgebra ℂ Exp
private abbrev LexExp := ℤ ×ₗ ℤ

private def signed (s : Bool) (x : ℤ) : ℤ := if s then x else -x

private def key (s t : Bool) : Exp →+ LexExp where
  toFun e := toLex (signed s e.1, signed t e.2)
  map_zero' := by cases s <;> cases t <;> rfl
  map_add' := by
    intro a b
    apply ofLex.injective
    cases s <;> cases t <;>
      simp [signed, Prod.add_def, add_comm]

private theorem key_inj (s t : Bool) : Function.Injective (key s t) := by
  intro a b h
  have e := congrArg ofLex h
  apply Prod.ext
  · have h1 := congrArg Prod.fst e
    cases s <;> simpa [key, signed] using h1
  · have h2 := congrArg Prod.snd e
    cases t <;> simpa [key, signed] using h2

private structure AtTop {R : Type} [Semiring R]
    (d : Exp →+ LexExp) (a : AddMonoidAlgebra R Exp) (e : Exp) : Prop where
  nonzero : a.coeff e ≠ 0
  upper : ∀ f, a.coeff f ≠ 0 → d f ≤ d e

private theorem top_single {R : Type} [Semiring R] (d : Exp →+ LexExp)
    (e : Exp) (r : R) (hr : r ≠ 0) : AtTop d (AddMonoidAlgebra.single e r) e := by
  classical
  refine ⟨by simpa using hr, ?_⟩
  intro f h
  by_cases hf : f = e
  · simp [hf]
  · simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hf, Ne.symm hf] at h

private theorem exponent_unique {R : Type} [Semiring R] {d : Exp →+ LexExp}
    (hd : Function.Injective d) {a : AddMonoidAlgebra R Exp} {e f : Exp}
    (he : AtTop d a e) (hf : AtTop d a f) : e = f :=
  hd (le_antisymm (hf.upper e he.nonzero) (he.upper f hf.nonzero))

private theorem top_exists {R : Type} [Semiring R] (d : Exp →+ LexExp)
    (a : AddMonoidAlgebra R Exp) (ha : a ≠ 0) : ∃ e, AtTop d a e := by
  classical
  have hs := Finsupp.support_nonempty_iff.mpr
    (show a.coeff ≠ 0 from fun h => ha (AddMonoidAlgebra.coeff_injective h))
  let s := a.coeff.support.image d
  have hn : s.Nonempty := hs.image d
  obtain ⟨e, he, ee⟩ := Finset.mem_image.mp (Finset.max'_mem s hn)
  refine ⟨e, Finsupp.mem_support_iff.mp he, fun f hf => ?_⟩
  rw [ee]
  exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨f, Finsupp.mem_support_iff.mpr hf, rfl⟩)

private theorem product_top_coefficient {R : Type} [Semiring R]
    {d : Exp →+ LexExp} (hd : Function.Injective d)
    {a b : AddMonoidAlgebra R Exp} {e f : Exp}
    (he : AtTop d a e) (hf : AtTop d b f) :
    (a * b).coeff (e + f) = a.coeff e * b.coeff f := by
  classical
  rw [AddMonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum]
  have unique (i j : Exp) (hi : i ∈ a.coeff.support) (hj : j ∈ b.coeff.support)
      (hij : i + j = e + f) : i = e ∧ j = f := by
    have h₁ := he.upper i (Finsupp.mem_support_iff.mp hi)
    have h₂ := hf.upper j (Finsupp.mem_support_iff.mp hj)
    have h := congrArg d hij
    simp only [map_add] at h
    constructor
    · by_contra hn
      have hlt : d i < d e := lt_of_le_of_ne h₁ (fun h => hn (hd h))
      exact (ne_of_lt (add_lt_add_of_lt_of_le hlt h₂)) h
    · by_contra hn
      have hlt : d j < d f := lt_of_le_of_ne h₂ (fun h => hn (hd h))
      exact (ne_of_lt (add_lt_add_of_le_of_lt h₁ hlt)) h
  rw [Finset.sum_eq_single e]
  · rw [Finset.sum_eq_single f, if_pos rfl]
    · intro j hj hne
      apply if_neg
      exact fun h => hne ((unique e j (Finsupp.mem_support_iff.mpr he.nonzero) hj h).2)
    · intro h
      exact (h (Finsupp.mem_support_iff.mpr hf.nonzero)).elim
  · intro i hi hne
    apply Finset.sum_eq_zero
    intro j hj
    apply if_neg
    exact fun h => hne ((unique i j hi hj h).1)
  · intro h
    exact (h (Finsupp.mem_support_iff.mpr he.nonzero)).elim

private theorem product_top {R : Type} [Semiring R]
    {d : Exp →+ LexExp} (hd : Function.Injective d)
    {a b : AddMonoidAlgebra R Exp} {e f : Exp}
    (he : AtTop d a e) (hf : AtTop d b f)
    (hn : a.coeff e * b.coeff f ≠ 0) : AtTop d (a * b) (e + f) := by
  refine ⟨(product_top_coefficient hd he hf).trans_ne hn, ?_⟩
  intro g hg
  obtain ⟨i, hi, j, hj, rfl⟩ := Finset.mem_add.mp
    (AddMonoidAlgebra.support_coeff_mul_subset a b (Finsupp.mem_support_iff.mpr hg))
  simpa only [map_add] using add_le_add
    (he.upper i (Finsupp.mem_support_iff.mp hi)) (hf.upper j (Finsupp.mem_support_iff.mp hj))

private theorem adjoint_coeff (a : LaurentMatrix) (e : Exp) :
    (adjoint a).coeff e = (a.coeff (-e)).conjTranspose := by
  classical
  simp only [adjoint, Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : -e ∈ a.coeff.support
  · rw [Finset.sum_eq_single (-e)]
    · simp
    · intro f hf hne
      apply if_neg
      exact fun h => hne (by simpa using congrArg Neg.neg h)
    · intro he
      exact (he h).elim
  · rw [Finsupp.notMem_support_iff.mp h, Matrix.conjTranspose_zero]
    apply Finset.sum_eq_zero
    intro f hf
    have hfne : f ≠ -e := fun hh => h (hh ▸ hf)
    apply if_neg
    exact fun h => hfne (by simpa using congrArg Neg.neg h)

private noncomputable def entry (a : LaurentMatrix) (i j : Fin 2) : C :=
  AddMonoidAlgebra.ofCoeff (a.coeff.mapRange (fun c => c i j) (by simp))

private theorem entry_coeff (a : LaurentMatrix) (i j : Fin 2) (e : Exp) :
    (entry a i j).coeff e = a.coeff e i j := rfl

private theorem entry_mul_coeff (a b : LaurentMatrix) (i j : Fin 2) (e : Exp) :
    (a * b).coeff e i j = ∑ k, (entry a i k * entry b k j).coeff e := by
  classical
  have ha {i k : Fin 2} : (entry a i k).coeff.support ⊆ a.coeff.support := by
    intro p hp
    simp only [Finsupp.mem_support_iff, entry_coeff] at hp ⊢
    exact fun h => hp (by simp [h])
  have hb {k j : Fin 2} : (entry b k j).coeff.support ⊆ b.coeff.support := by
    intro p hp
    simp only [Finsupp.mem_support_iff, entry_coeff] at hp ⊢
    exact fun h => hp (by simp [h])
  have expand (k : Fin 2) :
      (entry a i k * entry b k j).coeff e =
        ∑ p ∈ a.coeff.support, ∑ q ∈ b.coeff.support,
          if p + q = e then a.coeff p i k * b.coeff q k j else 0 := by
    rw [AddMonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum, entry_coeff]
    calc
      _ = ∑ p ∈ a.coeff.support, ∑ q ∈ (entry b k j).coeff.support,
          if p + q = e then a.coeff p i k * b.coeff q k j else 0 := by
        apply Finset.sum_subset ha
        intro p _ hp
        have hz := Finsupp.notMem_support_iff.mp hp
        rw [entry_coeff] at hz
        simp [hz]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_subset hb
        intro q _ hq
        have hz := Finsupp.notMem_support_iff.mp hq
        rw [entry_coeff] at hz
        simp [hz]
  simp only [expand, AddMonoidAlgebra.coeff_mul, Finsupp.sum, Matrix.sum_apply]
  rw [Finset.sum_comm (s := Finset.univ) (t := a.coeff.support)]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm (s := Finset.univ) (t := b.coeff.support)]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : p + q = e <;> simp [h, Matrix.mul_apply]

private noncomputable def adScalar (a : C) : C :=
  a.coeff.sum (fun e c => AddMonoidAlgebra.single (-e) (star c))

private theorem adScalar_coeff (a : C) (e : Exp) :
    (adScalar a).coeff e = star (a.coeff (-e)) := by
  classical
  simp only [adScalar, Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : -e ∈ a.coeff.support
  · rw [Finset.sum_eq_single (-e)]
    · simp
    · intro f hf hne
      apply if_neg
      exact fun h => hne (by simpa using congrArg Neg.neg h)
    · intro he
      exact (he h).elim
  · rw [Finsupp.notMem_support_iff.mp h, star_zero]
    apply Finset.sum_eq_zero
    intro f hf
    have hfne : f ≠ -e := fun hh => h (hh ▸ hf)
    apply if_neg
    exact fun h => hfne (by simpa using congrArg Neg.neg h)

private theorem scalar_from_diag (a : LaurentMatrix) (ha : Diagonal a) (hu : Paraunitary a)
    (i : Fin 2) : adScalar (entry a i i) * entry a i i = 1 := by
  ext e
  have hentry (k : Fin 2) (hk : k ≠ i) : entry a k i = 0 := by
    ext f
    simp [entry_coeff, ha _ _ _ hk]
  have had : entry (adjoint a) i i = adScalar (entry a i i) := by
    ext f
    simp [entry_coeff, adjoint_coeff, adScalar_coeff, Matrix.conjTranspose_apply]
  have h := entry_mul_coeff (adjoint a) a i i e
  rw [show adjoint a * a = 1 from hu, Finset.sum_eq_single i, had] at h
  · rw [← h]
    by_cases he : e = 0 <;> simp [he, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
  · intro k _ hk
    rw [hentry k hk, mul_zero]
    simp
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private theorem scalar_monomial (a : C) (h : adScalar a * a = 1) :
    ∃ e : Exp, ∃ c : ℂ, star c * c = 1 ∧ a = AddMonoidAlgebra.single e c := by
  let d := key true true
  have hd : Function.Injective d := key_inj _ _
  have ha : a ≠ 0 := by
    intro ha
    rw [ha, mul_zero] at h
    exact zero_ne_one h
  have hb : adScalar a ≠ 0 := by
    intro hb
    rw [hb, zero_mul] at h
    exact zero_ne_one h
  obtain ⟨e, he⟩ := top_exists d a ha
  obtain ⟨f, hf⟩ := top_exists d (adScalar a) hb
  have hprod : (adScalar a).coeff f * a.coeff e ≠ 0 := mul_ne_zero hf.nonzero he.nonzero
  have ht := product_top hd hf he hprod
  rw [h] at ht
  have h1 : AtTop d (1 : C) 0 := by simpa only [← AddMonoidAlgebra.one_def] using top_single d 0 (1 : ℂ) one_ne_zero
  have ef : f + e = 0 := exponent_unique hd ht h1
  have fe : f = -e := eq_neg_of_add_eq_zero_left ef
  have eq (g : Exp) (hg : a.coeff g ≠ 0) : g = e := by
    have hanti : (adScalar a).coeff (-g) ≠ 0 := by simpa [adScalar_coeff] using hg
    have h₁ := he.upper g hg
    have h₂ := hf.upper (-g) hanti
    rw [fe, map_neg, map_neg] at h₂
    exact hd (le_antisymm h₁ (neg_le_neg_iff.mp h₂))
  refine ⟨e, a.coeff e, ?_, ?_⟩
  · have hprod := product_top_coefficient hd hf he
    rw [h, ef, fe, adScalar_coeff, neg_neg] at hprod
    simpa using hprod.symm
  · ext g
    by_cases hg : g = e
    · simp [hg]
    · have hzero : a.coeff g = 0 := by by_contra hn; exact hg (eq g hn)
      simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hg, Ne.symm hg, hzero]

private def constant (u : Mat) : LaurentMatrix := AddMonoidAlgebra.single 0 u
private def shift (e : Exp) : LaurentMatrix := AddMonoidAlgebra.single e 1
private def proj (i : Fin 2) : Mat := Matrix.diagonal (fun j => if j = i then 1 else 0)
private def delay (e : Exp) : LaurentMatrix := constant (proj 0) + AddMonoidAlgebra.single e (proj 1)
private def U (c : Mat) : Prop := cᴴ * c = 1

private theorem shift_zero : shift 0 = 1 := AddMonoidAlgebra.one_def.symm

private theorem shift_mul (a b : Exp) : shift a * shift b = shift (a + b) := by
  simp [shift]

private theorem shift_comm (a : Exp) (b : LaurentMatrix) : shift a * b = b * shift a := by
  classical
  simp [shift, AddMonoidAlgebra.mul_def, add_comm]

private theorem const_mul (a b : Mat) : constant a * constant b = constant (a * b) := by
  simp [constant]

private theorem const_one : constant 1 = 1 := AddMonoidAlgebra.one_def.symm

private theorem unit_one : U 1 := by simp [U]
private theorem unit_mul {a b : Mat} (ha : U a) (hb : U b) : U (a * b) := by
  change (a * b)ᴴ * (a * b) = 1
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ a b, ha, one_mul, hb]

private theorem unit_nonzero {a : Mat} (h : U a) : a ≠ 0 := by
  intro e
  simp [U, e] at h

private theorem projection_product (i j : Fin 2) :
    proj i * proj j = if i = j then proj i else 0 := by
  fin_cases i <;> fin_cases j <;>
    ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [proj, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]

private theorem projections_sum : proj 0 + proj 1 = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [proj, Matrix.diagonal, Matrix.one_apply]

private theorem delay_zero : delay 0 = 1 := by
  rw [delay, constant, ← AddMonoidAlgebra.single_add, projections_sum, ← AddMonoidAlgebra.one_def]

private theorem delay_mul (a b : Exp) : delay a * delay b = delay (a + b) := by
  simp [delay, constant, add_mul, mul_add, AddMonoidAlgebra.single_mul_single, projection_product]

private theorem diagUnit (a b : ℂ) (ha : star a * a = 1) (hb : star b * b = 1) :
    U (Matrix.diagonal ![a, b]) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.diagonal, Matrix.conjTranspose_apply, ha, hb]
  all_goals first | exact ha | exact hb

private theorem diag_form (a : LaurentMatrix) (ha : Diagonal a) (hu : Paraunitary a) :
    ∃ z d c, U c ∧ a = shift z * (constant c * delay d) := by
  obtain ⟨e, p, hp, he⟩ := scalar_monomial _ (scalar_from_diag a ha hu 0)
  obtain ⟨f, q, hq, hf⟩ := scalar_monomial _ (scalar_from_diag a ha hu 1)
  refine ⟨e, f - e, Matrix.diagonal ![p, q], diagUnit p q hp hq, ?_⟩
  have h0 : ∀ g, a.coeff g 0 0 = (AddMonoidAlgebra.single e p).coeff g := by
    intro g
    rw [← he, entry_coeff]
  have h1 : ∀ g, a.coeff g 1 1 = (AddMonoidAlgebra.single f q).coeff g := by
    intro g
    rw [← hf, entry_coeff]
  ext g i j
  rw [delay, mul_add, mul_add]
  have hdeg : e + (f - e) = f := by abel
  simp only [shift, constant, AddMonoidAlgebra.single_mul_single, zero_add, add_zero, one_mul, hdeg,
    AddMonoidAlgebra.coeff_add]
  fin_cases i <;> fin_cases j <;> by_cases ee : e = g <;> by_cases ef : f = g <;>
    simp [h0, h1, ha, ee, ef, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, proj,
      Matrix.diagonal, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals apply ha <;> decide

private def run : List (Mat × Exp) → Mat → LaurentMatrix
  | [], u => constant u
  | (c, e) :: l, u => constant c * delay e * run l u

private theorem rebase_head (c u : Mat) (l : List (Mat × Exp)) :
    ∃ l' u', (∀ p ∈ l, U p.1) → U u → U c →
      (∀ p ∈ l', U p.1) ∧ U u' ∧ constant c * run l u = run l' u' := by
  cases l with
  | nil =>
    exact ⟨[], c * u, fun _ hu hc => ⟨by simp, unit_mul hc hu, by simp [run, const_mul]⟩⟩
  | cons p l =>
    rcases p with ⟨c', e⟩
    refine ⟨(c * c', e) :: l, u, fun h hu hc => ⟨?_, hu, by simp [run, ← const_mul, mul_assoc]⟩⟩
    simp only [List.mem_cons, Prod.fst, forall_eq_or_imp] at h ⊢
    exact ⟨unit_mul hc h.1, h.2⟩

private theorem raw_form (l : List LaurentMatrix) (h : ∀ a ∈ l, Factor a) :
    ∃ (z : Exp) (word : List (Mat × Exp)) (u : Mat), U u ∧ (∀ p ∈ word, U p.1) ∧
      l.prod = shift z * run word u := by
  induction l with
  | nil =>
    exact ⟨0, [], 1, unit_one, by simp, by simp [run, shift_zero, const_one]⟩
  | cons a l ih =>
    obtain ⟨z, w, u, hu, hw, hl⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rcases h a List.mem_cons_self with ⟨hd, hp⟩ | ⟨c, hc, rfl⟩
    · obtain ⟨e, d, c, hc, ha⟩ := diag_form a hd hp
      refine ⟨e + z, (c, d) :: w, u, hu, ?_, ?_⟩
      · intro p hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact hc
        · exact hw p hmem
      · rw [List.prod_cons, ha, hl, run]
        have move := (shift_comm z (constant c * delay d)).symm
        calc
          _ = shift e * ((constant c * delay d) * shift z) * run w u := by simp [mul_assoc]
          _ = _ := by rw [move]; simp [← mul_assoc, shift_mul]
    · obtain ⟨w', u', he⟩ := rebase_head c u w
      obtain ⟨hw', hu', hh⟩ := he hw hu hc
      refine ⟨z, w', u', hu', hw', ?_⟩
      change constant c * l.prod = _
      rw [hl, ← mul_assoc, ← shift_comm z (constant c), mul_assoc, hh]

private def FullEntries (c : Mat) : Prop := ∀ i j, c i j ≠ 0

private theorem unit_eqs {c : Mat} (h : U c) :
    star (c 0 0) * c 0 0 + star (c 1 0) * c 1 0 = 1 ∧
    star (c 0 1) * c 0 1 + star (c 1 1) * c 1 1 = 1 ∧
    star (c 0 0) * c 0 1 + star (c 1 0) * c 1 1 = 0 := by
  have apply (i j : Fin 2) := congrFun (congrFun h i) j
  exact ⟨by simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using apply 0 0,
    by simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using apply 1 1,
    by simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply]
      using apply 0 1⟩

private theorem zero_pattern {c : Mat} (h : U c) (hz : ¬ FullEntries c) :
    (c 0 1 = 0 ∧ c 1 0 = 0) ∨ (c 0 0 = 0 ∧ c 1 1 = 0) := by
  classical
  have hz' : ∃ i j, c i j = 0 := by
    by_contra! hn
    exact hz hn
  obtain ⟨i, j, hz'⟩ := hz'
  obtain ⟨h₀, h₁, h₂⟩ := unit_eqs h
  fin_cases i <;> fin_cases j
  · change c 0 0 = 0 at hz'
    have hn : c 1 0 ≠ 0 := by
      intro e
      simp [hz', e] at h₀
    exact Or.inr ⟨hz', by simpa [hz', hn] using h₂⟩
  · change c 0 1 = 0 at hz'
    have hn : c 1 1 ≠ 0 := by
      intro e
      simp [hz', e] at h₁
    exact Or.inl ⟨hz', by simpa [hz', hn] using h₂⟩
  · change c 1 0 = 0 at hz'
    have hn : c 0 0 ≠ 0 := by
      intro e
      simp [hz', e] at h₀
    exact Or.inl ⟨by simpa [hz', hn] using h₂, hz'⟩
  · change c 1 1 = 0 at hz'
    have hn : c 0 1 ≠ 0 := by
      intro e
      simp [hz', e] at h₁
    exact Or.inr ⟨by simpa [hz', hn] using h₂, hz'⟩

private theorem moveDiagonal (c : Mat) (h01 : c 0 1 = 0) (h10 : c 1 0 = 0) (e : Exp) :
    delay e * constant c = constant c * delay e := by
  have commute (k : Fin 2) : proj k * c = c * proj k := by
    ext i j
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [proj, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, h01, h10]
  simp [delay, constant, add_mul, mul_add, commute]

private theorem moveAnti (c : Mat) (h00 : c 0 0 = 0) (h11 : c 1 1 = 0) (e : Exp) :
    delay e * constant c = shift e * (constant c * delay (-e)) := by
  have h₀ : proj 0 * c = c * proj 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [proj, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, h00, h11]
  have h₁ : proj 1 * c = c * proj 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [proj, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, h00, h11]
  simp [delay, constant, shift, add_mul, mul_add, h₀, h₁, add_comm]

private def Good (l : List (Mat × Exp)) : Prop :=
  (∀ p ∈ l, U p.1 ∧ p.2 ≠ 0) ∧ (∀ p ∈ l.tail, FullEntries p.1)

private theorem good_nil : Good [] := by simp [Good]

private theorem good_tail {p : Mat × Exp} {l : List (Mat × Exp)} (h : Good (p :: l)) :
    Good l := ⟨fun p hp => h.1 p (List.mem_cons_of_mem _ hp),
      fun p hp => h.2 p (List.mem_of_mem_tail hp)⟩

private theorem prepend_ready (c : Mat) (e : Exp) (w : List (Mat × Exp)) (u : Mat)
    (hc : U c) (hu : U u) (hw : Good w) (hd : ∀ p ∈ w, FullEntries p.1) :
    ∃ w' u', U u' ∧ Good w' ∧ constant c * delay e * run w u = run w' u' := by
  by_cases he : e = 0
  · rw [he, delay_zero, mul_one]
    cases w with
    | nil =>
      exact ⟨[], c * u, unit_mul hc hu, good_nil, by simp [run, const_mul]⟩
    | cons p l =>
      rcases p with ⟨v, f⟩
      refine ⟨(c * v, f) :: l, u, hu, ⟨?_, hw.2⟩, by simp [run, ← const_mul, mul_assoc]⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨unit_mul hc (hw.1 _ List.mem_cons_self).1, (hw.1 _ List.mem_cons_self).2⟩
      · exact hw.1 p (List.mem_cons_of_mem _ hp)
  · refine ⟨(c, e) :: w, u, hu, ⟨?_, hd⟩, rfl⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨hc, he⟩
    · exact hw.1 p hp

private theorem prepend_normal (c : Mat) (e : Exp) (w : List (Mat × Exp)) (u : Mat)
    (hc : U c) (hu : U u) (hw : Good w) :
    ∃ z w' u', U u' ∧ Good w' ∧ constant c * delay e * run w u = shift z * run w' u' := by
  by_cases hd : ∀ p ∈ w, FullEntries p.1
  · obtain ⟨w', u', hu', hw', he⟩ := prepend_ready c e w u hc hu hw hd
    exact ⟨0, w', u', hu', hw', by simpa [shift_zero] using he⟩
  cases w with
  | nil => simp at hd
  | cons p l =>
    rcases p with ⟨v, f⟩
    have hdl : ∀ p ∈ l, FullEntries p.1 := hw.2
    have hv : U v := (hw.1 _ List.mem_cons_self).1
    have hbad : ¬ FullEntries v := fun h => hd (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h
      · exact hdl p hp)
    rcases zero_pattern hv hbad with ⟨h01, h10⟩ | ⟨h00, h11⟩
    · obtain ⟨w', u', hu', hw', he⟩ :=
        prepend_ready (c * v) (e + f) l u (unit_mul hc hv) hu (good_tail hw) hdl
      refine ⟨0, w', u', hu', hw', ?_⟩
      rw [shift_zero, one_mul, ← he]
      simp only [run, ← mul_assoc]
      rw [mul_assoc (constant c) (delay e) (constant v), moveDiagonal v h01 h10,
        ← mul_assoc, const_mul, mul_assoc (constant (c * v)), delay_mul]
    · obtain ⟨w', u', hu', hw', he⟩ :=
        prepend_ready (c * v) (-e + f) l u (unit_mul hc hv) hu (good_tail hw) hdl
      refine ⟨e, w', u', hu', hw', ?_⟩
      rw [← he]
      simp only [run, ← mul_assoc]
      rw [mul_assoc (constant c) (delay e) (constant v), moveAnti v h00 h11,
        ← mul_assoc (constant c), ← shift_comm e (constant c)]
      have he' := delay_mul (-e) f
      rw [← const_mul] at he
      simp only [← mul_assoc, ← const_mul, ← he']

private theorem normalize_word (w : List (Mat × Exp)) (u : Mat)
    (hu : U u) (hw : ∀ p ∈ w, U p.1) :
    ∃ z w' u', U u' ∧ Good w' ∧ run w u = shift z * run w' u' := by
  induction w with
  | nil => exact ⟨0, [], u, hu, good_nil, by simp [shift_zero]⟩
  | cons p w ih =>
    rcases p with ⟨c, e⟩
    obtain ⟨z, w', u', hu', hw', he⟩ := ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
    obtain ⟨s, w'', u'', hu'', hw'', hs⟩ :=
      prepend_normal c e w' u' (hw _ List.mem_cons_self) hu' hw'
    refine ⟨z + s, w'', u'', hu'', hw'', ?_⟩
    rw [run, he, ← mul_assoc, ← shift_comm z (constant c * delay e), mul_assoc, hs,
      ← mul_assoc, shift_mul]

private def outer (u v : Fin 2 → ℂ) : Mat := Matrix.of (fun i j => u i * v j)

private theorem outer_ne {u v : Fin 2 → ℂ} (hu : ∃ i, u i ≠ 0) (hv : ∃ j, v j ≠ 0) :
    outer u v ≠ 0 := by
  obtain ⟨i, hi⟩ := hu
  obtain ⟨j, hj⟩ := hv
  intro e
  exact mul_ne_zero hi hj (congrFun (congrFun e i) j)

private theorem unit_col {c : Mat} (h : U c) (j : Fin 2) : ∃ i, c i j ≠ 0 := by
  by_contra! e
  have h' := congrFun (congrFun h j) j
  simpa [U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, e] using h'

private theorem unit_row {c : Mat} (h : U c) (i : Fin 2) : ∃ j, c i j ≠ 0 := by
  by_contra! e
  have h' : c * cᴴ = 1 := (mul_eq_one_comm).mp h
  have hh := congrFun (congrFun h' i) i
  simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, e] using hh

private theorem select_prod (c b : Mat) (i : Fin 2) :
    c * proj i * b = outer (fun j => c j i) (b i) := by
  ext j k
  fin_cases i <;>
    simp [proj, outer, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_two]

private theorem leading_delay (d : Exp →+ LexExp) (hd : Function.Injective d)
    {e : Exp} (he : e ≠ 0) :
    ∃ p i, AtTop d (delay e) p ∧ (delay e).coeff p = proj i := by
  have hz : d e ≠ 0 := by intro h; exact he (hd (h.trans d.map_zero.symm))
  have pn (i : Fin 2) : proj i ≠ 0 := by
    intro h
    have eq := congrFun (congrFun h i) i
    simpa [proj, Matrix.diagonal] using eq
  have c0 : (delay e).coeff 0 = proj 0 := by
    simp [delay, constant, he, AddMonoidAlgebra.coeff_single]
  have ce : (delay e).coeff e = proj 1 := by
    simp [delay, constant, he, Ne.symm he, AddMonoidAlgebra.coeff_single]
  have support (p : Exp) (hp : (delay e).coeff p ≠ 0) : p = 0 ∨ p = e := by
    by_contra! h
    exact hp (by simp [delay, constant, h.1, h.2, Ne.symm h.1, Ne.symm h.2,
      AddMonoidAlgebra.coeff_single])
  rcases lt_or_gt_of_ne hz with h | h
  · refine ⟨0, 0, ⟨c0.trans_ne (pn 0), fun p hp => ?_⟩, c0⟩
    rcases support p hp with rfl | rfl
    · rfl
    · simpa using h.le
  · refine ⟨e, 1, ⟨ce.trans_ne (pn 1), fun p hp => ?_⟩, ce⟩
    rcases support p hp with rfl | rfl
    · simpa using h.le
    · rfl

private theorem leading_run (d : Exp →+ LexExp) (hd : Function.Injective d)
    (w : List (Mat × Exp)) (u : Mat) (hw : Good w) (hu : U u) :
    ∃ p, AtTop d (run w u) p ∧
      match w with
      | [] => (run w u).coeff p = u
      | (c, _) :: _ => ∃ i v, (∃ j, v j ≠ 0) ∧ (run w u).coeff p = outer (fun j => c j i) v := by
  induction w with
  | nil => exact ⟨0, top_single d 0 u (unit_nonzero hu), by simp [run, constant]⟩
  | cons p w ih =>
    rcases p with ⟨c, e⟩
    have hc : U c := (hw.1 _ List.mem_cons_self).1
    have he : e ≠ 0 := (hw.1 _ List.mem_cons_self).2
    obtain ⟨p, i, htopD, hD⟩ := leading_delay d hd he
    obtain ⟨q, htopR, hR⟩ := ih (good_tail hw)
    have hcTop := top_single d 0 c (unit_nonzero hc)
    have hcP : c * proj i ≠ 0 := by
      rw [← mul_one (c * proj i), select_prod]
      exact outer_ne (unit_col hc i) ⟨i, by simp⟩
    have hpTop : AtTop d (constant c * delay e) p := by
      have n : (constant c).coeff 0 * (delay e).coeff p ≠ 0 := by
        simpa [constant, hD] using hcP
      simpa only [constant, zero_add] using product_top hd hcTop htopD n
    have hpCoeff : (constant c * delay e).coeff p = c * proj i := by
      simpa [constant, hD] using product_top_coefficient hd hcTop htopD
    have row : ∃ j, (run w u).coeff q i j ≠ 0 := by
      cases w with
      | nil =>
        change (run [] u).coeff q = u at hR
        rw [hR]
        exact unit_row hu i
      | cons a l =>
        rcases a with ⟨b, f⟩
        obtain ⟨k, v, ⟨j, hj⟩, hv⟩ := hR
        have hb : FullEntries b := hw.2 _ List.mem_cons_self
        exact ⟨j, by rw [hv]; exact mul_ne_zero (hb i k) hj⟩
    have heq : (constant c * delay e).coeff p * (run w u).coeff q =
        outer (fun j => c j i) ((run w u).coeff q i) := by
      rw [hpCoeff, select_prod]
    have hn : (constant c * delay e).coeff p * (run w u).coeff q ≠ 0 := by
      rw [heq]
      exact outer_ne (unit_col hc i) row
    exact ⟨p + q, product_top hd hpTop htopR hn,
      i, (run w u).coeff q i, row, (product_top_coefficient hd hpTop htopR).trans heq⟩

private theorem leading_shift {a : LaurentMatrix} {d : Exp →+ LexExp}
    (hd : Function.Injective d) {p : Exp} (h : AtTop d a p) (z : Exp) :
    AtTop d (shift z * a) (z + p) ∧ (shift z * a).coeff (z + p) = a.coeff p := by
  have htop := top_single d z (1 : Mat) one_ne_zero
  have hn : (shift z).coeff z * a.coeff p ≠ 0 := by simpa [shift] using h.nonzero
  exact ⟨product_top hd htop h hn, by
    simpa [shift] using product_top_coefficient hd htop h⟩

-- Park's degree-(2,2) column, scaled to use only integers and sqrt 35.
private def column (s : ℂ) : Exp → ℂ × ℂ
  | (0, 0) => (0, 12 * s)
  | (1, 0) => (-30, 72)
  | (2, 0) => (-3 * s, 3 * s)
  | (0, 1) => (-2 * s, 16 * s)
  | (1, 1) => (-132, -122)
  | (2, 1) => (22 * s, -4 * s)
  | (0, 2) => (-3 * s, -3 * s)
  | (1, 2) => (-102, -60)
  | (2, 2) => (-24 * s, 0)
  | _ => (0, 0)

private def box : Finset Exp := (Finset.Icc (0 : ℤ) 2) ×ˢ (Finset.Icc 0 2)

private def rawCoefficient (s : ℂ) (e : Exp) : Mat :=
  if e ∈ box then
    let v := column s e
    let w := column s ((2, 2) - e)
    !![v.1, -w.2; v.2, w.1]
  else 0

private def unscaled (s : ℂ) : LaurentMatrix :=
  AddMonoidAlgebra.ofCoeff (Finsupp.onFinset box (rawCoefficient s) (by
    intro e h
    by_contra hn
    exact h (if_neg hn)))

private theorem unscaled_coeff (s : ℂ) (e : Exp) :
    (unscaled s).coeff e = rawCoefficient s e := rfl

private theorem raw_product (s : ℂ) (e : Exp) :
    (adjoint (unscaled s) * unscaled s).coeff e =
      ∑ g ∈ box, (rawCoefficient s (g - e)).conjTranspose * rawCoefficient s g := by
  classical
  rw [AddMonoidAlgebra.coeff_mul_apply_right]
  simp only [Finsupp.sum, adjoint_coeff, neg_add, neg_neg, unscaled_coeff, sub_eq_add_neg, add_comm]
  apply Finset.sum_subset
  · intro g h
    by_contra hn
    exact (Finsupp.mem_support_iff.mp h) (by simp [unscaled_coeff, rawCoefficient, hn])
  · intro g _ hg
    have h := Finsupp.notMem_support_iff.mp hg
    rw [unscaled_coeff] at h
    simp [h]

private theorem box_mem (e : Exp) :
    e ∈ box ↔ (0 ≤ e.1 ∧ e.1 ≤ 2) ∧ (0 ≤ e.2 ∧ e.2 ≤ 2) := by
  simp [box, Finset.mem_product, Finset.mem_Icc]

private theorem int_triplet : Finset.Icc (0 : ℤ) 2 = {0, 1, 2} := by
  ext i
  simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  omega

private theorem one_coefficient (e : Exp) :
    (1 : LaurentMatrix).coeff e = if e = 0 then 1 else 0 := by
  change Finsupp.single (0 : Exp) (1 : Mat) e = _
  rw [Finsupp.single_apply]
  by_cases h : e = 0
  · simp [h]
  · simp [h, Ne.symm h]

set_option maxHeartbeats 10000000 in
private theorem unscaled_norm (s : ℂ) (hs : star s = s) (hsq : s ^ 2 = 35) :
    adjoint (unscaled s) * unscaled s = (105456 : ℂ) • (1 : LaurentMatrix) := by
  classical
  ext ⟨x, y⟩ i j
  rw [raw_product, AddMonoidAlgebra.coeff_smul_apply, one_coefficient]
  by_cases he : (-2 ≤ x ∧ x ≤ 2) ∧ (-2 ≤ y ∧ y ≤ 2)
  · obtain ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩ := he
    have hs' : (starRingEnd ℂ) s = s := hs
    interval_cases x <;> interval_cases y <;> fin_cases i <;> fin_cases j <;>
      norm_num [box, int_triplet, Finset.sum_product, rawCoefficient, column, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Finset.mem_product,
        Matrix.one_apply, hs', hs, map_natCast, map_ofNat, map_intCast, Fin.sum_univ_two] <;>
      ring_nf <;> norm_num [hsq, map_natCast, map_ofNat, map_intCast]
  · have e0 : (x, y) ≠ (0 : Exp) := by
      intro h
      have hx : x = 0 := congrArg Prod.fst h
      have hy : y = 0 := congrArg Prod.snd h
      subst x
      subst y
      simp at he
    have hz : ∑ g ∈ box, (rawCoefficient s (g - (x, y)))ᴴ * rawCoefficient s g = 0 := by
      apply Finset.sum_eq_zero
      intro g hg
      have hg' := (box_mem g).mp hg
      have hneg : g - (x, y) ∉ box := by
        intro h
        have hh := (box_mem _).mp h
        simp only [Prod.fst_sub, Prod.snd_sub] at hh
        exact he ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      simp [rawCoefficient, hneg]
    rw [hz]
    simp [e0]

private def rho : ℂ := (Real.sqrt 35 : ℝ)
private def scale : ℂ := ((Real.sqrt 105456)⁻¹ : ℝ)

private theorem rho_ne : rho ≠ 0 := by
  unfold rho
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 35)).ne'

private theorem scale_ne : scale ≠ 0 := by
  unfold scale
  exact_mod_cast inv_ne_zero (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 105456)).ne'

private theorem scale_norm : (star scale * scale) * 105456 = 1 := by
  have h : (Real.sqrt 105456) ^ 2 = (105456 : ℝ) := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 105456 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hr : (Real.sqrt 105456)⁻¹ * (Real.sqrt 105456)⁻¹ * 105456 = (1 : ℝ) := by
    calc
      _ = (Real.sqrt 105456)⁻¹ * (Real.sqrt 105456)⁻¹ * (Real.sqrt 105456)^2 := by
        rw [h]
      _ = 1 := by field_simp
  simp only [scale, Complex.star_def, Complex.conj_ofReal]
  exact_mod_cast hr

private theorem adjoint_smul (c : ℂ) (a : LaurentMatrix) :
    adjoint (c • a) = star c • adjoint a := by
  ext e i j
  simp [adjoint_coeff, AddMonoidAlgebra.coeff_smul_apply, Matrix.conjTranspose_apply,
    Matrix.smul_apply, smul_eq_mul, mul_comm]

private def exampleMatrix : LaurentMatrix := scale • unscaled rho

private theorem example_paraunitary : Paraunitary exampleMatrix := by
  have hs : star rho = rho := by simp [rho, Complex.star_def]
  have hs' : rho ^ 2 = 35 := by
    unfold rho
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 35)
  unfold Paraunitary exampleMatrix
  rw [adjoint_smul, smul_mul_assoc, mul_smul_comm, smul_smul, unscaled_norm rho hs hs',
    smul_smul, scale_norm, one_smul]

private theorem example_coeff (e : Exp) (i j : Fin 2) :
    exampleMatrix.coeff e i j = scale * rawCoefficient rho e i j := rfl

private theorem example_support (e : Exp) (h : exampleMatrix.coeff e ≠ 0) : e ∈ box := by
  by_contra hn
  apply h
  ext i j
  simp [example_coeff, rawCoefficient, hn]

private theorem isCorner (sx sy : Bool) (e : Exp)
    (hx : e.1 = if sx then 2 else 0) (hy : e.2 = if sy then 2 else 0)
    (hn : exampleMatrix.coeff e ≠ 0) :
    AtTop (key sx sy) exampleMatrix e := by
  refine ⟨hn, ?_⟩
  intro f hf
  have hb := (box_mem f).mp (example_support f hf)
  change toLex (signed sx f.1, signed sy f.2) ≤ toLex (signed sx e.1, signed sy e.2)
  rw [Prod.Lex.toLex_le_toLex']
  cases sx <;> cases sy <;> simp [signed] at hx hy ⊢ <;> omega

private theorem corner_00 : AtTop (key false false) exampleMatrix (0, 0) := by
  apply isCorner false false _ rfl rfl
  intro h
  have hz := congrFun (congrFun h 1) 0
  norm_num [example_coeff, rawCoefficient, box_mem, column, scale_ne, rho_ne] at hz

private theorem corner_20 : AtTop (key true false) exampleMatrix (2, 0) := by
  apply isCorner true false _ rfl rfl
  intro h
  have hz := congrFun (congrFun h 1) 0
  norm_num [example_coeff, rawCoefficient, box_mem, column, scale_ne, rho_ne] at hz

private theorem corner_22 : AtTop (key true true) exampleMatrix (2, 2) := by
  apply isCorner true true _ rfl rfl
  intro h
  have hz := congrFun (congrFun h 0) 0
  norm_num [example_coeff, rawCoefficient, box_mem, column, scale_ne, rho_ne] at hz

private def firstDet (a b : Mat) : ℂ := a 0 0 * b 1 0 - a 1 0 * b 0 0

private theorem same_column (c : Mat) (i : Fin 2) (v w : Fin 2 → ℂ) :
    firstDet (outer (fun j => c j i) v) (outer (fun j => c j i) w) = 0 := by
  simp only [firstDet, outer, Matrix.of_apply]
  ring

private theorem corner_00_20 :
    firstDet (exampleMatrix.coeff (0, 0)) (exampleMatrix.coeff (2, 0)) ≠ 0 := by
  norm_num [firstDet, example_coeff, rawCoefficient, box_mem, column, scale_ne, rho_ne]

private theorem corner_00_22 :
    firstDet (exampleMatrix.coeff (0, 0)) (exampleMatrix.coeff (2, 2)) ≠ 0 := by
  norm_num [firstDet, example_coeff, rawCoefficient, box_mem, column, scale_ne, rho_ne]

private theorem corner_20_22 :
    firstDet (exampleMatrix.coeff (2, 0)) (exampleMatrix.coeff (2, 2)) ≠ 0 := by
  norm_num [firstDet, example_coeff, rawCoefficient, box_mem, column, scale_ne, rho_ne]

theorem OMA.solution : type_of% @OMA.S_mo_25118.main := by
  refine ⟨exampleMatrix, example_paraunitary, ?_⟩
  rintro ⟨l, hl, he⟩
  obtain ⟨z, w, u, hu, hw, hr⟩ := raw_form l hl
  obtain ⟨s, w', u', hu', hw', hn⟩ := normalize_word w u hu hw
  have ha : exampleMatrix = shift (z + s) * run w' u' := by
    rw [← he, hr, hn, ← mul_assoc, shift_mul]
  cases w' with
  | nil =>
    have h : exampleMatrix = AddMonoidAlgebra.single (z + s) u' := by
      simpa [run, shift, constant] using ha
    have h00 : (0,0) = z + s := exponent_unique (key_inj false false) corner_00
      (by rw [h]; exact top_single _ _ _ (unit_nonzero hu'))
    have h22 : (2,2) = z + s := exponent_unique (key_inj true true) corner_22
      (by rw [h]; exact top_single _ _ _ (unit_nonzero hu'))
    have bad : ((0,0) : Exp) = (2,2) := h00.trans h22.symm
    exact (by decide : ((0,0) : Exp) ≠ (2,2)) bad
  | cons p w =>
    rcases p with ⟨c, d⟩
    have shape (sx sy : Bool) (p : Exp) (hp : AtTop (key sx sy) exampleMatrix p) :
        ∃ i v, exampleMatrix.coeff p = outer (fun j => c j i) v := by
      obtain ⟨q, hq, i, v, _, hv⟩ :=
        leading_run _ (key_inj sx sy) ((c, d) :: w) u' hw' hu'
      obtain ⟨ht, ht'⟩ := leading_shift (key_inj sx sy) hq (z + s)
      rw [← ha] at ht ht'
      have e := exponent_unique (key_inj sx sy) hp ht
      exact ⟨i, v, by rw [e, ht', hv]⟩
    obtain ⟨i, v, hv⟩ := shape false false (0,0) corner_00
    obtain ⟨j, wv, hwv⟩ := shape true false (2,0) corner_20
    obtain ⟨k, tv, htv⟩ := shape true true (2,2) corner_22
    have cl : i = j ∨ i = k ∨ j = k := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
    rcases cl with rfl | rfl | rfl
    · exact corner_00_20 (by simpa [hv, hwv] using same_column c i v wv)
    · exact corner_00_22 (by simpa [hv, htv] using same_column c i v tv)
    · exact corner_20_22 (by simpa [hwv, htv] using same_column c j wv tv)

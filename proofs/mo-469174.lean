import OMAStatements.S_mo_469174

-- Problem: Word maps from $\mathrm{Cl}^{n+1}$ to $G^n$: quasi-injectivity?
-- Upstream: formal-conjectures statements/mo-469174.lean:0 (declaration OMA.S_mo_469174.main)
-- Credit: @magician-blue

namespace OMA.Mo469174

open Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

private def rowNil (index : ι) : Matrix ι ι R :=
  Matrix.of fun row col => if row = index ∧ col ≠ index then 1 else 0

private lemma rowNil_mul_of_ne (index row col : ι) (h : row ≠ index) (A : Matrix ι ι R) :
    (rowNil index * A : Matrix ι ι R) row col = 0 := by
  simp [Matrix.mul_apply, rowNil, h]

private lemma mul_rowNil (index row col : ι) (A : Matrix ι ι R) :
    (A * rowNil index : Matrix ι ι R) row col = if col = index then 0 else A row index := by
  by_cases h : col = index <;> simp [Matrix.mul_apply, rowNil, h]

private lemma rowNil_mul_self (index : ι) :
    (rowNil index : Matrix ι ι R) * rowNil index = 0 := by
  ext row col
  rw [mul_rowNil]
  simp [rowNil]

private lemma one_add_rowNil_mul_sub (index : ι) :
    (1 + rowNil index : Matrix ι ι R) * (1 - rowNil index) = 1 := by
  simp [add_mul, mul_sub, rowNil_mul_self]

private lemma one_sub_rowNil_mul_add (index : ι) :
    (1 - rowNil index : Matrix ι ι R) * (1 + rowNil index) = 1 := by
  simp [sub_mul, mul_add, rowNil_mul_self]

private def shear (index : ι) : (Matrix ι ι R)ˣ where
  val := 1 + rowNil index
  inv := 1 - rowNil index
  val_inv := one_add_rowNil_mul_sub index
  inv_val := one_sub_rowNil_mul_add index

private lemma shear_diag_entry (index row : ι) (h : row ≠ index) (A : Matrix ι ι R) :
    (((shear (R := R) index)⁻¹).val * A * (shear (R := R) index).val : Matrix ι ι R) row row =
      A row row + A row index := by
  change (((1 - rowNil index) * A) * (1 + rowNil index) : Matrix ι ι R) row row = _
  rw [mul_add, Matrix.add_apply, mul_one, mul_rowNil, if_neg h]
  simp only [sub_mul, one_mul, Matrix.sub_apply, rowNil_mul_of_ne index row _ h, sub_zero]

private lemma zero_of_diag_and_shear (A : Matrix ι ι R) (hA : ∀ row, A row row = 0)
    (hS : ∀ index row,
      (((shear (R := R) index)⁻¹).val * A * (shear (R := R) index).val : Matrix ι ι R) row row = 0) :
    A = 0 := by
  ext row col
  change A row col = 0
  by_cases h : row = col
  · simpa [h] using hA col
  · have hh := hS col row
    rwa [shear_diag_entry col row h, hA row, zero_add] at hh

private def shearAt : Option ι → (Matrix ι ι R)ˣ
  | none => 1
  | some index => shear index

private lemma zero_of_conj_diag (A : Matrix ι ι R)
    (h : ∀ index : Option ι, ∀ row,
      (((shearAt (R := R) index)⁻¹).val * A * (shearAt (R := R) index).val : Matrix ι ι R)
        row row = 0) :
    A = 0 := by
  apply zero_of_diag_and_shear A
  · simpa [shearAt] using h none
  · exact fun index => h (some index)

section Tangent

variable {K : Type*} [Field K]

private def logVelocity (eigen : ι → K) (A : Matrix ι ι K) : Matrix ι ι K :=
  A - diagonal (fun row => (eigen row)⁻¹) * A * diagonal eigen

private lemma logVelocity_apply (eigen : ι → K) (A : Matrix ι ι K) (row col : ι) :
    logVelocity eigen A row col = A row col * (1 - (eigen row)⁻¹ * eigen col) := by
  simp only [logVelocity, Matrix.sub_apply, mul_diagonal, diagonal_mul]
  ring

private lemma logVelocity_diag (eigen : ι → K) (heigen : ∀ row, eigen row ≠ 0)
    (A : Matrix ι ι K) (row : ι) : logVelocity eigen A row row = 0 := by
  simp [logVelocity_apply, inv_mul_cancel₀ (heigen row)]

private lemma zero_of_logVelocity (eigen : ι → K) (heigen : ∀ row, eigen row ≠ 0)
    (hinj : Function.Injective eigen) (A : Matrix ι ι K) (hdiag : ∀ row, A row row = 0)
    (hA : logVelocity eigen A = 0) : A = 0 := by
  ext row col
  change A row col = 0
  by_cases h : row = col
  · simpa [h] using hdiag col
  · have hh := congrArg (fun M : Matrix ι ι K => M row col) hA
    change logVelocity eigen A row col = 0 at hh
    rw [logVelocity_apply] at hh
    refine (mul_eq_zero.mp hh).resolve_right fun he => h (hinj ?_)
    have he' : (eigen row)⁻¹ * eigen col = 1 := (sub_eq_zero.mp he).symm
    calc
      eigen row = eigen row * ((eigen row)⁻¹ * eigen col) := by rw [he', mul_one]
      _ = eigen col := by rw [← mul_assoc, mul_inv_cancel₀ (heigen row), one_mul]

private def transportedVelocity (eigen : ι → K) (index : Option ι) (A : Matrix ι ι K) :
    Matrix ι ι K :=
  (shearAt index).val * logVelocity eigen A * ((shearAt index)⁻¹).val

private lemma transport_cancel (eigen : ι → K) (index : Option ι) (A : Matrix ι ι K) :
    ((shearAt (R := K) index)⁻¹).val * transportedVelocity eigen index A *
      (shearAt (R := K) index).val = logVelocity eigen A := by
  let S : (Matrix ι ι K)ˣ := shearAt index
  change S.inv * (S.val * logVelocity eigen A * S.inv) * S.val = _
  rw [← mul_assoc, ← mul_assoc, S.inv_val, one_mul, mul_assoc, S.inv_val, mul_one]

private theorem zero_of_ratio_velocity (eigen : ι → K) (heigen : ∀ row, eigen row ≠ 0)
    (hinj : Function.Injective eigen) (A : Option ι → Matrix ι ι K)
    (hdiag : ∀ index row, A index row row = 0)
    (h : ∀ index : ι, transportedVelocity eigen (some index) (A (some index)) =
      transportedVelocity eigen none (A none)) : A = 0 := by
  let H := transportedVelocity eigen none (A none)
  have heq : ∀ index : Option ι, transportedVelocity eigen index (A index) = H := by
    intro index
    cases index with
    | none => rfl
    | some index => exact h index
  have hH : H = 0 := by
    apply zero_of_conj_diag
    intro index row
    rw [← heq index, transport_cancel, logVelocity_diag eigen heigen]
  funext index
  change A index = 0
  apply zero_of_logVelocity eigen heigen hinj (A index) (hdiag index)
  rw [← transport_cancel eigen index, heq index, hH, mul_zero, zero_mul]

end Tangent

section Perron

open MvPolynomial

-- Source: https://github.com/openai/math/blob/main/lean/OAI/Computability/VPVNP/PerronSimplex.lean
private abbrev Simplex (m d : ℕ) := {e : Fin m → Fin (d + 1) // ∑ i, (e i).val ≤ d}

private def perronRadius (m D : ℕ) : ℕ := (2 * (D + 1)) ^ m

private def perronSimplexBound (m D : ℕ) : ℕ := 2 * perronRadius m D

private def divideSimplex {m d B q : ℕ} (hq : 0 < q) (hd : d ≤ B * q) :
    Simplex m d ↪ Simplex m B × (Fin m → Fin q) where
  toFun e := by
    have hsum : (∑ i, (e.val i).val / q) ≤ B := by
      apply Nat.le_of_mul_le_mul_right _ hq
      rw [Finset.sum_mul]
      exact (Finset.sum_le_sum fun i _ ↦ Nat.div_mul_le_self (e.val i).val q).trans
        (e.prop.trans hd)
    let quotient (i : Fin m) : Fin (B + 1) := ⟨(e.val i).val / q, Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun j _ ↦ Nat.zero_le ((e.val j).val / q))
        (Finset.mem_univ i)).trans hsum)⟩
    exact (⟨quotient, hsum⟩, fun i ↦ ⟨(e.val i).val % q, Nat.mod_lt _ hq⟩)
  inj' := by
    intro e f h
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hdiv : (e.val i).val / q = (f.val i).val / q :=
      congrArg (fun x : Simplex m B × (Fin m → Fin q) ↦ (x.1.val i).val) h
    have hmod : (e.val i).val % q = (f.val i).val % q :=
      congrArg (fun x : Simplex m B × (Fin m → Fin q) ↦ (x.2 i).val) h
    calc
      _ = (e.val i).val % q + q * ((e.val i).val / q) := (Nat.mod_add_div _ _).symm
      _ = _ := by rw [hmod, hdiv, Nat.mod_add_div]

private theorem perron_simplex_card_lt (m D : ℕ) :
    Fintype.card (Simplex m (perronSimplexBound m D * D)) <
      Fintype.card (Fin (perronRadius m D + 1) × Simplex m (perronRadius m D)) := by
  let B := perronRadius m D
  let q := 2 * (D + 1)
  have hq : 0 < q := Nat.mul_pos Nat.zero_lt_two (Nat.succ_pos D)
  have hd : perronSimplexBound m D * D ≤ B * q := by
    change 2 * B * D ≤ B * (2 * (D + 1))
    rw [Nat.mul_comm 2 B, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
  have hle := Fintype.card_le_of_embedding (divideSimplex (m := m) hq hd)
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hle ⊢
  change _ ≤ Fintype.card (Simplex m B) * B at hle
  have : Nonempty (Simplex m B) := ⟨⟨fun _ ↦ 0, by simp⟩⟩
  exact hle.trans_lt (by rw [Nat.mul_comm]; exact
    Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self B) Fintype.card_pos)

-- Source: https://github.com/openai/math/blob/main/lean/OAI/Computability/VPVNP/PerronRelation.lean
variable {E : Type*} [Field E]

private theorem relation_of_count {X Y I J : Type*}
    [Fintype X] [Fintype I] [Fintype J] (g : X → MvPolynomial Y E)
    {D b : ℕ} (hg : ∀ i, (g i).totalDegree ≤ D)
    (s : I → X →₀ ℕ) (hinj : Function.Injective s)
    (hdeg : ∀ i, ∑ x, s i x ≤ b) (t : J → Y →₀ ℕ)
    (hcovers : ∀ d : Y →₀ ℕ, d.sum (fun _ n => n) ≤ b * D → ∃ j, t j = d)
    (hcard : Fintype.card J < Fintype.card I) :
    ∃ W : MvPolynomial X E, W ≠ 0 ∧ W.totalDegree ≤ b ∧ aeval g W = 0 := by
  classical
  let image (i : I) : MvPolynomial Y E := ∏ x, g x ^ s i x
  have image_deg (i : I) : (image i).totalDegree ≤ b * D := calc
    _ ≤ ∑ x, (g x ^ s i x).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ x, s i x * D := Finset.sum_le_sum fun x _ =>
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hg x))
    _ ≤ b * D := by rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ (hdeg i)
  let vectors (i : I) (j : J) := (image i).coeff (t j)
  have hdep : ¬ LinearIndependent E vectors := by
    intro h
    exact hcard.not_ge (by simpa only [Module.finrank_pi] using h.fintype_card_le_finrank)
  obtain ⟨a, ha, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let W : MvPolynomial X E := ∑ u, monomial (s u) (a u)
  have nonzero : W ≠ 0 := by
    intro hz
    have h := congrArg (fun p : MvPolynomial X E => p.coeff (s i)) hz
    exact hi (by simpa [W, coeff_sum, coeff_monomial, hinj.eq_iff] using h)
  refine ⟨W, nonzero, ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro u _
    refine (totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact hdeg u
  · have him : aeval g W = ∑ u, a u • image u := by
      simp only [W, map_sum, aeval_monomial, smul_eq_C_mul, algebraMap_eq]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finsupp.prod_fintype _ _ (by simp)]
    rw [him]
    let p := ∑ u, a u • image u
    change p = 0
    have hp : p.totalDegree ≤ b * D := totalDegree_finsetSum_le fun u _ =>
      (totalDegree_smul_le (a u) (image u)).trans (image_deg u)
    apply MvPolynomial.ext
    intro d
    by_cases hmem : d ∈ p.support
    · obtain ⟨j, rfl⟩ := hcovers d ((le_totalDegree hmem).trans hp)
      simpa [p, vectors, coeff_sum, coeff_smul, Finset.sum_apply] using congrFun ha j
    · simpa using not_ne_iff.mp (mt mem_support_iff.mpr hmem)

private noncomputable def sourceDegree {m b : ℕ} (u : Fin (b + 1) × Simplex m b) :
    Fin (m + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons u.1.val fun i => (u.2.val i).val)

private theorem sourceDegree_injective {m b : ℕ} :
    Function.Injective (sourceDegree (m := m) (b := b)) := by
  intro u v h
  apply Prod.ext
  · exact Fin.ext (DFunLike.congr_fun h 0)
  · apply Subtype.ext
    funext i
    exact Fin.ext (DFunLike.congr_fun h i.succ)

private theorem sum_sourceDegree_le {m b : ℕ} (u : Fin (b + 1) × Simplex m b) :
    ∑ x, sourceDegree u x ≤ 2 * b := by
  rw [Fin.sum_univ_succ, two_mul]
  exact Nat.add_le_add (Nat.le_of_lt_succ u.1.isLt) u.2.property

private noncomputable def targetDegree {m T : ℕ} (v : Simplex m T) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (v.val i).val

private theorem targetDegree_covers {m T : ℕ} (d : Fin m →₀ ℕ)
    (h : d.sum (fun _ n => n) ≤ T) : ∃ v : Simplex m T, targetDegree v = d := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  have hb (i : Fin m) : d i ≤ T :=
    (Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)).trans h
  refine ⟨⟨fun i => ⟨d i, Nat.lt_succ_of_le (hb i)⟩, h⟩, ?_⟩
  ext i
  rfl

private theorem perron_relation {m D : ℕ} (g : Fin (m + 1) → MvPolynomial (Fin m) E)
    (hg : ∀ i, (g i).totalDegree ≤ D) :
    ∃ W : MvPolynomial (Fin (m + 1)) E,
      W ≠ 0 ∧ W.totalDegree ≤ perronSimplexBound m D ∧ aeval g W = 0 :=
  relation_of_count g hg (sourceDegree (b := perronRadius m D)) sourceDegree_injective
    sum_sourceDegree_le targetDegree targetDegree_covers (perron_simplex_card_lt m D)

-- Source: https://github.com/openai/math/blob/main/lean/OAI/Computability/BorderVNP/BranchDegreeGraph.lean
private theorem substitute_degree {V W : Type*} {b : ℕ} (f : V → MvPolynomial W E)
    (hf : ∀ i, (f i).totalDegree ≤ b) (q : MvPolynomial V E) :
    (aeval f q).totalDegree ≤ b * q.totalDegree := by
  classical
  conv_lhs => rw [q.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro a ha
  rw [aeval_monomial, algebraMap_eq]
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C, zero_add]
  calc
    _ ≤ ∑ i ∈ a.support, (f i ^ a i).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ a.support, a i * b := Finset.sum_le_sum fun i _ =>
      (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (hf i))
    _ ≤ b * q.totalDegree := by
      rw [← Finset.sum_mul, Nat.mul_comm b]
      exact Nat.mul_le_mul_right _ (le_totalDegree ha)

-- Source: https://github.com/openai/math/blob/main/lean/OAI/Computability/BorderVNP/BranchDegreeRational.lean
private theorem rational_perron_relation [Infinite E] {m d : ℕ}
    (den : MvPolynomial (Fin m) E) (num : Fin (m + 1) → MvPolynomial (Fin m) E)
    (hd : den.totalDegree ≤ d) (hn : ∀ i, (num i).totalDegree ≤ d) :
    ∃ P : MvPolynomial (Fin (m + 1)) E, P ≠ 0 ∧
      P.totalDegree ≤ perronSimplexBound (m + 1) (d + 1) ∧
      ∀ (L : Type*) [Field L] [Algebra E L] (x : Fin m → L) (g : Fin (m + 1) → L),
        aeval x den ≠ 0 →
        (∀ i, g i * aeval x den = aeval x (num i)) → aeval g P = 0 := by
  classical
  let scale (p : MvPolynomial (Fin m) E) : MvPolynomial (Fin (m + 1)) E :=
    X 0 * rename Fin.succ p
  let cone : Fin ((m + 1) + 1) → MvPolynomial (Fin (m + 1)) E :=
    Fin.cons (scale den) (scale ∘ num)
  have hdeg (p : MvPolynomial (Fin m) E) (hp : p.totalDegree ≤ d) :
      (scale p).totalDegree ≤ d + 1 := by
    apply (totalDegree_mul ..).trans
    rw [totalDegree_X, Nat.add_comm]
    exact Nat.add_le_add_right ((totalDegree_rename_le Fin.succ p).trans hp) 1
  obtain ⟨W, hW, hWd, hWzero⟩ := perron_relation cone
    (fun i => Fin.cases (hdeg den hd) (fun j => hdeg (num j) (hn j)) i)
  have hpoint : ∃ y : Fin ((m + 1) + 1) → E, eval y (W * X 0) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero hW (X_ne_zero 0) (MvPolynomial.funext fun y => by simpa using h y)
  obtain ⟨y, hy⟩ := hpoint
  rw [map_mul, eval_X, mul_ne_zero_iff] at hy
  let k := y 0
  let slice : Fin ((m + 1) + 1) → MvPolynomial (Fin (m + 1)) E :=
    Fin.cons (C k) (fun i => C k * X i)
  let P := aeval slice W
  have hval : aeval (fun i : Fin (m + 1) => y i.succ / k) P = eval y W := by
    let ev := aeval (R := E) (fun i : Fin (m + 1) => y i.succ / k)
    have he : (fun i => ev (slice i)) = y := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [ev, slice, k]
      · simp [ev, slice, k, mul_comm (y 0), hy.2]
    change ev (aeval slice W) = _
    rw [← AlgHom.comp_apply, comp_aeval, he, aeval_eq_eval]
  have hP : P ≠ 0 := by
    intro h
    exact hy.1 (by rwa [h, map_zero, eq_comm] at hval)
  have hPd : P.totalDegree ≤ W.totalDegree := by
    have hs (i) : (slice i).totalDegree ≤ 1 := by
      refine Fin.cases (by simp [slice]) (fun j => ?_) i
      exact (totalDegree_mul ..).trans (by simp)
    change (aeval slice W).totalDegree ≤ W.totalDegree
    simpa using substitute_degree slice hs W
  refine ⟨P, hP, hPd.trans hWd, ?_⟩
  intro L _ _ x g hden hfrac
  let k' := algebraMap E L k
  let arg : Fin (m + 1) → L := Fin.cons (k' / aeval x den) x
  have hscale (p : MvPolynomial (Fin m) E) :
      aeval arg (scale p) = k' / aeval x den * aeval x p := by
    simp only [scale, map_mul, aeval_X, aeval_rename]
    rfl
  have hs (i : Fin ((m + 1) + 1)) : aeval g (slice i) = aeval arg (cone i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [slice, cone, hscale, k', hden]
    · simp only [slice, cone, Fin.cons_succ, map_mul, aeval_C, aeval_X, Function.comp_apply,
        hscale, ← hfrac]
      field_simp [hden]
      exact mul_comm _ _
  change aeval g (aeval slice W) = 0
  rw [← AlgHom.comp_apply, comp_aeval, funext hs, ← comp_aeval, AlgHom.comp_apply, hWzero, map_zero]

end Perron

section Conjugacy

open OMA.S_mo_469174

variable {K : Type*} [Field K] [IsAlgClosed K]

private theorem diagonalize_squarefree (A : Matrix ι ι K) (hA : Squarefree A.charpoly)
    (hdet : A.det ≠ 0) :
    ∃ (eigen : ι → K) (S : (Matrix ι ι K)ˣ), Function.Injective eigen ∧
      (∀ j, eigen j ≠ 0) ∧ A = S.val * diagonal eigen * S.inv := by
  classical
  let f : Module.End K (ι → K) := Matrix.toLin' A
  have hr : A.charpoly.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro root
    rw [Polynomial.count_roots]
    by_contra! h
    have htwo : 2 ≤ A.charpoly.rootMultiplicity root := by omega
    have hdvd := (Polynomial.le_rootMultiplicity_iff hA.ne_zero).mp htwo
    exact Polynomial.not_isUnit_X_sub_C root (hA _ (by simpa [pow_two] using hdvd))
  have hcard : Fintype.card (↥A.charpoly.roots.toFinset) = Fintype.card ι := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup hr,
      IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim]
  let e := (Fintype.equivOfCardEq hcard).symm
  let eigen (j : ι) : K := (e j).val
  have heigen : Function.Injective eigen := Subtype.val_injective.comp e.injective
  have hroot (j : ι) : A.charpoly.IsRoot (eigen j) := by
    apply (Polynomial.mem_roots hA.ne_zero).mp
    exact Multiset.mem_toFinset.mp (e j).property
  have hev (j : ι) : f.HasEigenvalue (eigen j) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact hroot j
  choose v hv using fun j => (hev j).exists_hasEigenvector
  have hLI := f.eigenvectors_linearIndependent' eigen heigen v hv
  let b := basisOfLinearIndependentOfCardEqFinrank' v hLI
    (Module.finrank_pi (R := K)).symm
  have hb : ∀ j, f.HasEigenvector (eigen j) (b j) := by
    intro j
    simpa only [b, coe_basisOfLinearIndependentOfCardEqFinrank'] using hv j
  let std := Pi.basisFun K ι
  let S : (Matrix ι ι K)ˣ :=
    ⟨std.toMatrix b, b.toMatrix std, std.toMatrix_mul_toMatrix_flip b,
      b.toMatrix_mul_toMatrix_flip std⟩
  have hdiag : LinearMap.toMatrix b b f = diagonal eigen := by
    ext row col
    rw [LinearMap.toMatrix_apply, (hb col).apply_eq_smul, map_smul,
      Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
    by_cases h : row = col
    · simp [h]
    · simp [h, Matrix.diagonal_apply_ne]
  have hsim : A = S.val * diagonal eigen * S.inv := by
    change A = std.toMatrix b * diagonal eigen * b.toMatrix std
    rw [← hdiag, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
    simp [f, std]
  have hD : (diagonal eigen).det ≠ 0 := by
    intro hz
    apply hdet
    rw [hsim, det_mul, det_mul, hz, mul_zero, zero_mul]
  exact ⟨eigen, S, heigen, fun j => fun hz => hD (by
    rw [det_diagonal]
    exact Finset.prod_eq_zero (Finset.mem_univ j) hz), hsim⟩

private def slConjBy {n : ℕ} (U : (Matrix (Fin n) (Fin n) K)ˣ) (g : SL n K) : SL n K :=
  ⟨U.val * (g : Matrix (Fin n) (Fin n) K) * U.inv, by
    rw [det_mul, det_mul, g.property, mul_one, ← det_mul, U.val_inv, det_one]⟩

private lemma slConjBy_isConj {n : ℕ} (hn : 0 < n)
    (U : (Matrix (Fin n) (Fin n) K)ˣ) (g : SL n K) : IsConj (slConjBy U g) g := by
  obtain ⟨scale, hscale⟩ := IsAlgClosed.exists_pow_nat_eq (U.val.det)⁻¹ hn
  have hd : U.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det U.val).mp U.isUnit |>.ne_zero
  let S : SL n K := ⟨scale • U.val, by
    rw [det_smul, Fintype.card_fin, hscale, inv_mul_cancel₀ hd]⟩
  apply IsConj.symm
  rw [isConj_iff]
  refine ⟨S, ?_⟩
  apply (mul_inv_eq_iff_eq_mul).mpr
  apply Subtype.ext
  change (scale • U.val) * (g : Matrix (Fin n) (Fin n) K) =
    (U.val * (g : Matrix (Fin n) (Fin n) K) * U.inv) * (scale • U.val)
  rw [Matrix.smul_mul, Matrix.mul_smul, mul_assoc (U.val * _), U.inv_val, mul_one]

end Conjugacy

section Fiber

open OMA.S_mo_469174

private def ratioWords (n : ℕ) : Fin n → FreeGroup (Fin (n + 1)) :=
  fun j => FreeGroup.of j.succ * (FreeGroup.of 0)⁻¹

private lemma wordMap_ratioWords {n : ℕ} {K : Type*} [Field K]
    (x : Fin (n + 1) → SL n K) (j : Fin n) :
    wordMap (ratioWords n) x j = x j.succ * (x 0)⁻¹ := by
  simp [wordMap, ratioWords]

private lemma ratio_fiber_injective {n : ℕ} {K : Type*} [Field K]
    {x x' : Fin (n + 1) → SL n K} (h : wordMap (ratioWords n) x = wordMap (ratioWords n) x')
    (hbase : x 0 = x' 0) : x = x' := by
  funext j
  refine Fin.cases hbase (fun index => ?_) j
  have hh := congrFun h index
  rw [wordMap_ratioWords, wordMap_ratioWords, hbase] at hh
  exact mul_right_cancel hh

private theorem encard_le_of_coordinate_roots {α σ K : Type*} [Field K] [Fintype σ]
    (fiber : Set α) (coords : α → σ → K) (hinj : Set.InjOn coords fiber)
    (polys : σ → Polynomial K) (degreeBound : ℕ)
    (hnz : ∀ i, polys i ≠ 0) (hdeg : ∀ i, (polys i).natDegree ≤ degreeBound)
    (hzero : ∀ x ∈ fiber, ∀ i, (polys i).IsRoot (coords x i)) :
    fiber.encard ≤ (degreeBound ^ Fintype.card σ : ℕ) := by
  classical
  let choices (i : σ) := (polys i).roots.toFinset
  let f (x : fiber) (i : σ) : choices i :=
    ⟨coords x.val i, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hnz i)).mpr
      (hzero x.val x.property i))⟩
  have hfinj : Function.Injective f := by
    intro x x' h
    apply Subtype.ext
    apply hinj x.property x'.property
    funext i
    exact congrArg Subtype.val (congrFun h i)
  have hcard : Fintype.card (∀ i, choices i) ≤ degreeBound ^ Fintype.card σ := by
    rw [Fintype.card_pi, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod' fun i _ => by
      rw [Fintype.card_coe]
      exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (hdeg i))
  exact (ENat.card_le_card_of_injective hfinj).trans (by
    rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast hcard)

private theorem ratio_fiber_certificate {n degreeBound : ℕ} {K : Type*} [Field K]
    (g : SL n K)
    (polys : Fin n × Fin n → Polynomial (MvPolynomial (Fin n × Fin n × Fin n) K))
    (hdeg : ∀ i, (polys i).natDegree ≤ degreeBound)
    (hrel : ∀ x : Fin (n + 1) → SL n K, (∀ j, IsConj (x j) g) → ∀ i : Fin n × Fin n,
      ((polys i).map (MvPolynomial.eval (entries (wordMap (ratioWords n) x)))).IsRoot
        ((x 0 : Matrix (Fin n) (Fin n) K) i.1 i.2))
    (hwit : ∃ x : Fin (n + 1) → SL n K, (∀ j, IsConj (x j) g) ∧
      ∀ i, MvPolynomial.eval (entries (wordMap (ratioWords n) x)) (polys i).leadingCoeff ≠ 0) :
    ∃ P : MvPolynomial (Fin n × Fin n × Fin n) K,
      (∃ x : Fin (n + 1) → SL n K,
        (∀ i, IsConj (x i) g) ∧ MvPolynomial.eval (entries (wordMap (ratioWords n) x)) P ≠ 0) ∧
      ∀ y : Fin n → SL n K, MvPolynomial.eval (entries y) P ≠ 0 →
        ({x : Fin (n + 1) → SL n K | (∀ i, IsConj (x i) g) ∧ wordMap (ratioWords n) x = y} :
          Set _).encard ≤ (degreeBound ^ (n * n) : ℕ) := by
  classical
  let P := ∏ i, (polys i).leadingCoeff
  refine ⟨P, ?_, ?_⟩
  · obtain ⟨x, hx, hnz⟩ := hwit
    refine ⟨x, hx, ?_⟩
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hnz i
  · intro y hy
    let specialized (i : Fin n × Fin n) := (polys i).map (MvPolynomial.eval (entries y))
    have hnz (i : Fin n × Fin n) : specialized i ≠ 0 := by
      have hlc : MvPolynomial.eval (entries y) (polys i).leadingCoeff ≠ 0 := by
        rw [map_prod, Finset.prod_ne_zero_iff] at hy
        exact hy i (Finset.mem_univ _)
      intro hz
      apply hlc
      rw [← Polynomial.coeff_natDegree, ← Polynomial.coeff_map]
      change (specialized i).coeff _ = 0
      rw [hz, Polynomial.coeff_zero]
    have hb := encard_le_of_coordinate_roots
      {x : Fin (n + 1) → SL n K | (∀ j, IsConj (x j) g) ∧ wordMap (ratioWords n) x = y}
      (fun x (i : Fin n × Fin n) => (x 0 : Matrix (Fin n) (Fin n) K) i.1 i.2)
      (fun x hx x' hx' heq => ratio_fiber_injective (hx.2.trans hx'.2.symm) (Subtype.ext (by
        ext row col
        exact congrFun heq (row, col))))
      specialized degreeBound hnz (fun i => Polynomial.natDegree_map_le.trans (hdeg i))
      (fun x hx i => by simpa only [specialized, hx.2] using hrel x hx.1 i)
    simpa only [Fintype.card_prod, Fintype.card_fin] using hb

end Fiber

section Density

open MvPolynomial

variable {σ K A : Type*} [Field K] [CommRing A] [Algebra K A]

private noncomputable def clearEval (d : A) (nums : σ → A) (q : MvPolynomial σ K) : A :=
  ∑ e ∈ q.support, algebraMap K A (q.coeff e) *
    (∏ i ∈ e.support, nums i ^ e i) * d ^ (q.totalDegree - e.degree)

private lemma clearEval_eq (d : A) (nums values : σ → A) (q : MvPolynomial σ K)
    (h : ∀ i, nums i = values i * d) :
    clearEval d nums q = aeval values q * d ^ q.totalDegree := by
  classical
  unfold clearEval
  conv_rhs => rw [aeval_def, eval₂_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e he => ?_
  simp_rw [h, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← mul_assoc, mul_assoc (algebraMap K A (q.coeff e) * _), ← pow_add]
  change _ * d ^ (e.degree + (q.totalDegree - e.degree)) = _
  have hdeg : e.degree ≤ q.totalDegree := le_totalDegree he
  rw [Nat.add_sub_of_le hdeg]

private lemma clearEval_map {B : Type*} [CommRing B] [Algebra K B]
    (f : A →ₐ[K] B) (d : A) (nums : σ → A) (q : MvPolynomial σ K) :
    f (clearEval d nums q) = clearEval (f d) (fun i => f (nums i)) q := by
  simp only [clearEval, map_sum, map_mul, AlgHom.commutes, map_prod, map_pow]

private theorem lowest_part_at (q : MvPolynomial σ K) (hq : q ≠ 0) :
    ∃ k : ℕ, (∀ e ∈ q.support, k ≤ e.degree) ∧ homogeneousComponent k q ≠ 0 := by
  classical
  let degrees := q.support.image Finsupp.degree
  have hdegrees : degrees.Nonempty := (MvPolynomial.support_nonempty.mpr hq).image _
  let k := degrees.min' hdegrees
  have hk : k ∈ degrees := Finset.min'_mem _ _
  obtain ⟨e, he, hke⟩ := Finset.mem_image.mp hk
  refine ⟨k, fun exp hexp => Finset.min'_le _ _ (Finset.mem_image_of_mem _ hexp), ?_⟩
  intro hz
  have hh := congrArg (MvPolynomial.coeff e) hz
  rw [coeff_homogeneousComponent, if_pos hke, coeff_zero] at hh
  exact (mem_support_iff.mp he) hh

private lemma clearEval_coeff_lowest (d : Polynomial K) (nums : σ → Polynomial K)
    (q : MvPolynomial σ K) (k : ℕ) (hk : ∀ e ∈ q.support, k ≤ e.degree)
    (hd : d.coeff 0 = 1) (hn : ∀ i, (nums i).coeff 0 = 0) :
    (clearEval d nums q).coeff k =
      eval (fun i => (nums i).coeff 1) (homogeneousComponent k q) := by
  classical
  have hx (i : σ) : nums i = Polynomial.X * (nums i).divX := by
    simpa [hn i] using (Polynomial.X_mul_divX_add (nums i)).symm
  rw [clearEval, Polynomial.finsetSum_coeff, eval_eq, support_homogeneousComponent]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun e he => ?_
  simp only [coeff_homogeneousComponent, eq_comm (a := e.degree)]
  have factor : (∏ i ∈ e.support, nums i ^ e i) =
      Polynomial.X ^ e.degree * (∏ i ∈ e.support, (nums i).divX ^ e i) := by
    conv_lhs => arg 2; ext i; rw [hx i]
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  rw [factor, Polynomial.algebraMap_apply, mul_assoc, Polynomial.coeff_C_mul, mul_assoc,
    Polynomial.coeff_X_pow_mul']
  by_cases hh : e.degree = k
  · have hd' : d.eval 0 = 1 := (Polynomial.coeff_zero_eq_eval_zero _).symm.trans hd
    simp only [hh, le_refl, Nat.sub_self, if_true, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_pow, hd', one_pow, mul_one]
    simp only [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX, zero_add,
      Algebra.algebraMap_self, RingHom.id_apply]
  · have hlt : k < e.degree := lt_of_le_of_ne (hk e he) (Ne.symm hh)
    simp [Ne.symm hh, not_le.mpr hlt]

private theorem rational_nonvanishing {m : ℕ} [Infinite K]
    (d : MvPolynomial (Fin m) K) (nums : Fin m → MvPolynomial (Fin m) K)
    (hjet : ∀ v : Fin m → K,
      let line := aeval (R := K) (fun i => Polynomial.C (v i) * Polynomial.X)
      (line d).coeff 0 = 1 ∧ (∀ i, (line (nums i)).coeff 0 = 0) ∧
        (∀ i, (line (nums i)).coeff 1 = v i))
    (q : MvPolynomial (Fin m) K) (hq : q ≠ 0) :
    ∃ atPoint : Fin m → K, eval atPoint d ≠ 0 ∧
      eval (fun i => eval atPoint (nums i) / eval atPoint d) q ≠ 0 := by
  obtain ⟨k, hk, hpart⟩ := lowest_part_at q hq
  have hv : ∃ v, eval v (homogeneousComponent k q) ≠ 0 := by
    by_contra! h
    exact hpart (MvPolynomial.funext fun v => by simpa using h v)
  obtain ⟨v, hv⟩ := hv
  let line := aeval (R := K) (fun i => Polynomial.C (v i) * Polynomial.X)
  obtain ⟨hd, hn, hlinear⟩ := hjet v
  have hd' : line d ≠ 0 := by
    intro hz
    change (line d).coeff 0 = 1 at hd
    simp [hz] at hd
  have hc : line (clearEval d nums q) ≠ 0 := by
    intro hz
    have hh := clearEval_coeff_lowest (line d) (fun i => line (nums i)) q k hk hd hn
    rw [← clearEval_map line, hz, Polynomial.coeff_zero, funext hlinear] at hh
    exact hv hh.symm
  have ht : ∃ t, ((line d) * line (clearEval d nums q)).eval t ≠ 0 := by
    by_contra! h
    exact mul_ne_zero hd' hc (Polynomial.funext fun t => by simpa using h t)
  obtain ⟨t, ht⟩ := ht
  let atPoint (i : Fin m) := v i * t
  have hval (p : MvPolynomial (Fin m) K) : (line p).eval t = eval atPoint p := by
    change (Polynomial.aeval t) (line p) = _
    rw [← AlgHom.comp_apply, comp_aeval, ← aeval_eq_eval]
    congr 2
    funext j
    simp [atPoint]
  rw [Polynomial.eval_mul, hval, hval, mul_ne_zero_iff] at ht
  change aeval atPoint d ≠ 0 ∧ aeval atPoint (clearEval d nums q) ≠ 0 at ht
  rw [clearEval_map (aeval atPoint)] at ht
  rw [clearEval_eq _ _ (fun i => aeval atPoint (nums i) / aeval atPoint d) _
    (fun i => (div_mul_cancel₀ _ ht.1).symm)] at ht
  exact ⟨atPoint, ht.1, by simpa only [aeval_eq_eval] using (mul_ne_zero_iff.mp ht.2).1⟩

end Density

section Chart

variable {n : ℕ} {K A : Type*} [Field K] [CommRing A]

private abbrev Sq (n : ℕ) (A : Type*) := Matrix (Fin n) (Fin n) A

private abbrev Family (n : ℕ) (A : Type*) := Option (Fin n) → Sq n A

private abbrev Out (n : ℕ) := Fin n × Fin n × Fin n

private abbrev Keys (n : ℕ) := Option (Fin n) × {p : Fin n × Fin n // p.1 ≠ p.2}

private abbrev dim (n : ℕ) := Fintype.card (Keys n)

private noncomputable def keyEquiv (n : ℕ) : Keys n ≃ Fin (dim n) := Fintype.equivFin _

private noncomputable def offDiag (v : Fin (dim n) → A) : Family n A :=
  fun index row col => if h : row ≠ col then v (keyEquiv n (index, ⟨(row, col), h⟩)) else 0

private lemma offDiag_injective : Function.Injective (offDiag (n := n) (A := A)) := by
  intro v w h
  funext j
  obtain ⟨⟨index, ⟨⟨row, col⟩, hne⟩⟩, rfl⟩ := (keyEquiv n).surjective j
  simpa [offDiag, hne] using congrFun (congrFun (congrFun h index) row) col

private def conjugateMatrix (U : (Sq n A)ˣ) (Z : Sq n A) : Sq n A :=
  U.val * Z * U.inv

private def chartδ (Q : Family n A) : A := ∏ i, (Q i).det

private def chartDen (Q : Family n A) : A := chartδ Q ^ 2

private def chartNumer (Z : Sq n A) (Q : Family n A) (index : Option (Fin n)) : Sq n A :=
  (∏ i ∈ Finset.univ.erase index, (Q i).det) •
    conjugateMatrix (shearAt index) (Q index * Z * (Q index).adjugate)

private def chartRatio (Z W : Sq n A) (Q : Family n A) (j : Fin n) : Sq n A :=
  chartNumer Z Q (some j) * chartNumer W Q none

private def chartBase (Z : Sq n A) (Q : Family n A) : Sq n A :=
  chartδ Q • chartNumer Z Q none

private lemma map_shearAt (f : A →+* R) (index : Option (Fin n)) :
    Units.map f.mapMatrix.toMonoidHom (shearAt index) = shearAt index := by
  apply Units.ext
  cases index with
  | none => exact map_one f.mapMatrix
  | some index =>
    ext row col
    by_cases h : row = index ∧ col ≠ index <;>
      simp [shearAt, shear, rowNil, h, Matrix.one_apply]

private lemma map_conjugateMatrix (f : A →+* R) (U : (Sq n A)ˣ) (Z : Sq n A) :
    f.mapMatrix (conjugateMatrix U Z) =
      conjugateMatrix (Units.map f.mapMatrix.toMonoidHom U) (f.mapMatrix Z) := by
  simp only [conjugateMatrix, map_mul, Units.coe_map]
  rfl

private lemma map_chartδ (f : A →+* R) (Q : Family n A) :
    f (chartδ Q) = chartδ (fun i => f.mapMatrix (Q i)) := by
  simp only [chartδ, map_prod, f.map_det]

private lemma map_chartDen (f : A →+* R) (Q : Family n A) :
    f (chartDen Q) = chartDen (fun i => f.mapMatrix (Q i)) := by
  simp only [chartDen, map_pow, map_chartδ]

private lemma map_chartNumer (f : A →+* R) (Z : Sq n A) (Q : Family n A) (index : Option (Fin n)) :
    f.mapMatrix (chartNumer Z Q index) =
      chartNumer (f.mapMatrix Z) (fun i => f.mapMatrix (Q i)) index := by
  change (chartNumer Z Q index).map f = _
  rw [chartNumer, Matrix.map_smul' f _ _ (fun _ _ => map_mul f _ _)]
  change _ • f.mapMatrix (conjugateMatrix _ _) = _
  simp only [map_conjugateMatrix, map_shearAt, map_mul, ← f.map_adjugate, map_prod,
    f.map_det, chartNumer]

private lemma map_chartRatio (f : A →+* R) (Z W : Sq n A) (Q : Family n A) (j : Fin n) :
    f.mapMatrix (chartRatio Z W Q j) =
      chartRatio (f.mapMatrix Z) (f.mapMatrix W) (fun i => f.mapMatrix (Q i)) j := by
  simp only [chartRatio, map_mul, map_chartNumer]

private lemma map_chartBase (f : A →+* R) (Z : Sq n A) (Q : Family n A) :
    f.mapMatrix (chartBase Z Q) = chartBase (f.mapMatrix Z) (fun i => f.mapMatrix (Q i)) := by
  change (chartBase Z Q).map f = _
  rw [chartBase, Matrix.map_smul' f _ _ (fun _ _ => map_mul f _ _)]
  change _ • f.mapMatrix (chartNumer Z Q none) = _
  rw [map_chartδ, map_chartNumer, chartBase]

private lemma adjugate_unit (U : (Sq n A)ˣ) : U.val.adjugate = U.val.det • U.inv := by
  calc
    _ = U.inv * (U.val * U.val.adjugate) := by rw [← mul_assoc, U.inv_val, one_mul]
    _ = _ := by rw [mul_adjugate, Matrix.mul_smul, mul_one]

private lemma chartNumer_units (Z : Sq n A) (U : Option (Fin n) → (Sq n A)ˣ)
    (index : Option (Fin n)) : chartNumer Z (fun i => (U i).val) index =
      chartδ (fun i => (U i).val) • conjugateMatrix (shearAt index * U index) Z := by
  unfold chartNumer conjugateMatrix
  rw [adjugate_unit, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  congr 1
  · exact Finset.prod_erase_mul _ _ (Finset.mem_univ _)
  · simp only [Units.val_mul]
    noncomm_ring

private lemma chartRatio_units (Z W : Sq n A) (U : Option (Fin n) → (Sq n A)ˣ) (j : Fin n) :
    chartRatio Z W (fun i => (U i).val) j =
      chartDen (fun i => (U i).val) •
        (conjugateMatrix (shearAt (some j) * U (some j)) Z *
          conjugateMatrix (shearAt none * U none) W) := by
  simp only [chartRatio, chartNumer_units, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    chartDen, pow_two]

private lemma chartBase_units (Z : Sq n A) (U : Option (Fin n) → (Sq n A)ˣ) :
    chartBase Z (fun i => (U i).val) = chartDen (fun i => (U i).val) •
      conjugateMatrix (shearAt none * U none) Z := by
  simp only [chartBase, chartNumer_units, smul_smul, chartDen, pow_two]

private lemma chartDen_ne_zero (U : Option (Fin n) → (Sq n K)ˣ) :
    chartDen (fun i => (U i).val) ≠ 0 := by
  apply pow_ne_zero
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    ((Matrix.isUnit_iff_isUnit_det (U i).val).mp (U i).isUnit).ne_zero

private def linCombo [Algebra K A] (weight : Fin (dim n) → Out n → K) (v : Out n → A)
    (i : Fin (dim n)) : A := ∑ coord, algebraMap K A (weight i coord) * v coord

private def compressedNum [Algebra K A] (weight : Fin (dim n) → Out n → K) (origin : Out n → K)
    (Z W : Sq n A) (Q : Family n A) : Fin (dim n) → A :=
  linCombo weight fun coord => chartRatio Z W Q coord.1 coord.2.1 coord.2.2 -
    algebraMap K A (origin coord) * chartDen Q

private lemma map_compressedNum [Algebra K A] [Algebra K R] (f : A →ₐ[K] R)
    (weight : Fin (dim n) → Out n → K) (origin : Out n → K) (Z W : Sq n A) (Q : Family n A)
    (i : Fin (dim n)) : f (compressedNum weight origin Z W Q i) =
      compressedNum weight origin (f.toRingHom.mapMatrix Z) (f.toRingHom.mapMatrix W)
        (fun j => f.toRingHom.mapMatrix (Q j)) i := by
  simp only [compressedNum, linCombo, map_sum, map_mul, map_sub, AlgHom.commutes]
  apply Finset.sum_congr rfl
  intro coord _
  have hr := congrArg (fun M : Sq n R => M coord.2.1 coord.2.2)
    (map_chartRatio f.toRingHom Z W Q coord.1)
  change f (chartRatio Z W Q coord.1 coord.2.1 coord.2.2) = _ at hr
  rw [hr]
  exact congrArg (fun v => algebraMap K R (weight i coord) *
    (_ - algebraMap K R (origin coord) * v)) (map_chartDen f.toRingHom Q)

private lemma compressedNum_units [Algebra K A] (weight : Fin (dim n) → Out n → K)
    (origin : Out n → K) (Z W : Sq n A) (U : Option (Fin n) → (Sq n A)ˣ) (i : Fin (dim n)) :
    compressedNum weight origin Z W (fun j => (U j).val) i =
      linCombo weight (fun coord =>
        (conjugateMatrix (shearAt (some coord.1) * U (some coord.1)) Z *
          conjugateMatrix (shearAt none * U none) W) coord.2.1 coord.2.2 -
          algebraMap K A (origin coord)) i * chartDen (fun j => (U j).val) := by
  simp only [compressedNum, linCombo, chartRatio_units, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro coord _
  ring

private def chartBound (n : ℕ) := 2 * ((n + 1) * n + n + 1)

private abbrev ChartPol (n : ℕ) (K : Type*) [Field K] := MvPolynomial (Fin (dim n)) K

private noncomputable def universalQ : Family n (ChartPol n K) :=
  fun i => 1 + offDiag MvPolynomial.X i

private lemma map_universalQ [Algebra K A] (values : Fin (dim n) → A) (i : Option (Fin n)) :
    (MvPolynomial.aeval values).toRingHom.mapMatrix (universalQ i : Sq n (ChartPol n K)) =
      1 + offDiag values i := by
  rw [universalQ, map_add, map_one]
  congr 1
  ext row col
  by_cases h : row ≠ col <;> simp [offDiag, h]

open MvPolynomial in
private lemma degree_det {σ : Type*} (M : Sq n (MvPolynomial σ K)) (bound : ℕ)
    (h : ∀ row col, (M row col).totalDegree ≤ bound) : M.det.totalDegree ≤ n * bound := by
  classical
  rw [Matrix.det_apply']
  apply (totalDegree_finsetSum ..).trans
  apply Finset.sup_le
  intro perm _
  have hs : ((↑(Equiv.Perm.sign perm) : ℤ) : MvPolynomial σ K).totalDegree = 0 := by
    rw [← map_intCast (C : K →+* MvPolynomial σ K), totalDegree_C]
  apply (totalDegree_mul ..).trans
  rw [hs, zero_add]
  apply (totalDegree_finsetProd ..).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h (perm i) i)

private abbrev DegreeLE {σ : Type*} (M : Sq n (MvPolynomial σ K)) (bound : ℕ) :=
  ∀ row col, (M row col).totalDegree ≤ bound

open MvPolynomial in
private lemma degree_const {σ : Type*} (M : Sq n K) :
    DegreeLE ((C : K →+* MvPolynomial σ K).mapMatrix M) 0 := fun _ _ => by
  exact (totalDegree_C _).le

open MvPolynomial in
private lemma degree_mul {σ : Type*} {M N : Sq n (MvPolynomial σ K)} {boundM boundN : ℕ}
    (hM : DegreeLE M boundM) (hN : DegreeLE N boundN) : DegreeLE (M * N) (boundM + boundN) := by
  intro row col
  rw [Matrix.mul_apply]
  exact (totalDegree_finsetSum ..).trans (Finset.sup_le fun i _ =>
    (totalDegree_mul ..).trans (Nat.add_le_add (hM row i) (hN i col)))

open MvPolynomial in
private lemma degree_Q (i : Option (Fin n)) : DegreeLE (universalQ i : Sq n (ChartPol n K)) 1 := by
  intro row col
  by_cases h : row = col <;> simp [universalQ, offDiag, h]

open MvPolynomial in
private lemma degree_δ (s : Finset (Option (Fin n))) :
    (∏ i ∈ s, (universalQ i : Sq n (ChartPol n K)).det).totalDegree ≤ (n + 1) * n := by
  apply (totalDegree_finsetProd ..).trans
  calc
    _ ≤ ∑ _ ∈ s, n := Finset.sum_le_sum fun i _ => by simpa using degree_det _ 1 (degree_Q i)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      apply Nat.mul_le_mul_right
      simpa using (Finset.card_le_univ s)

open MvPolynomial in
private lemma degree_chartNumer (Z : Sq n K) (i : Option (Fin n)) :
    DegreeLE (chartNumer ((C : K →+* ChartPol n K).mapMatrix Z) universalQ i)
      ((n + 1) * n + n + 1) := by
  have hadj : DegreeLE (universalQ i : Sq n (ChartPol n K)).adjugate n := by
    intro row col
    rw [adjugate_apply]
    refine (degree_det _ 1 fun row' col' => ?_).trans (by omega)
    by_cases h : row' = col
    · subst row'
      by_cases hh : col' = row <;> simp [Matrix.updateRow_apply, hh]
    · simpa only [Matrix.updateRow_apply, if_neg h] using degree_Q (K := K) i row' col'
  let F : K →+* ChartPol n K := C
  have hs := map_shearAt (n := n) F i
  intro row col
  change ((∏ j ∈ Finset.univ.erase i, (universalQ j : Sq n (ChartPol n K)).det) *
    conjugateMatrix (shearAt i) (universalQ i * F.mapMatrix Z * (universalQ i).adjugate)
      row col).totalDegree ≤ _
  rw [← hs]
  have hmid := degree_mul (degree_mul (degree_mul (degree_mul
    (degree_const (σ := Fin (dim n)) (shearAt (R := K) i).val) (degree_Q (K := K) i))
      (degree_const (σ := Fin (dim n)) Z)) hadj)
      (degree_const (σ := Fin (dim n)) (shearAt (R := K) i).inv)
  have hmid' : (conjugateMatrix (Units.map F.mapMatrix.toMonoidHom (shearAt i))
      (universalQ i * F.mapMatrix Z * (universalQ i).adjugate) row col).totalDegree ≤ n + 1 := by
    unfold conjugateMatrix
    rw [← mul_assoc, ← mul_assoc]
    exact (hmid row col).trans (by omega)
  exact (totalDegree_mul ..).trans (by
    have := degree_δ (K := K) (Finset.univ.erase i)
    omega)

open MvPolynomial in
private lemma degree_chartDen :
    (chartDen (universalQ : Family n (ChartPol n K))).totalDegree ≤ chartBound n := by
  apply (totalDegree_pow ..).trans
  have := degree_δ (K := K) (n := n) Finset.univ
  unfold chartδ chartBound
  omega

open MvPolynomial in
private lemma degree_chartBase (Z : Sq n K) :
    DegreeLE (chartBase ((C : K →+* ChartPol n K).mapMatrix Z) universalQ) (chartBound n) := by
  intro row col
  apply (totalDegree_mul ..).trans
  have hd := degree_δ (K := K) (n := n) Finset.univ
  have hn := degree_chartNumer Z none row col
  unfold chartBound chartδ
  omega

open MvPolynomial in
private lemma degree_compressedNum (weight : Fin (dim n) → Out n → K) (origin : Out n → K)
    (Z W : Sq n K) (i : Fin (dim n)) :
    (compressedNum weight origin ((C : K →+* ChartPol n K).mapMatrix Z)
      ((C : K →+* ChartPol n K).mapMatrix W) universalQ i).totalDegree ≤ chartBound n := by
  apply (totalDegree_finsetSum ..).trans
  apply Finset.sup_le
  intro coord _
  apply (totalDegree_mul ..).trans
  rw [algebraMap_eq, totalDegree_C, zero_add]
  apply (totalDegree_sub ..).trans
  apply max_le
  · have h := degree_mul (degree_chartNumer Z (some coord.1)) (degree_chartNumer W none)
      coord.2.1 coord.2.2
    exact h.trans (by unfold chartBound; omega)
  · apply (totalDegree_mul ..).trans
    simpa only [algebraMap_eq, totalDegree_C, zero_add] using degree_chartDen (K := K) (n := n)

end Chart

section Jet

open TrivSqZeroExt

variable {n : ℕ} {K : Type*} [Field K]

private def polyJet : Polynomial K →ₐ[K] DualNumber K where
  toFun p := ⟨p.coeff 0, p.coeff 1⟩
  map_one' := by ext <;> simp [Polynomial.coeff_one]
  map_zero' := by ext <;> simp
  map_add' p q := by
    apply TrivSqZeroExt.ext
    · exact Polynomial.coeff_add p q 0
    · exact Polynomial.coeff_add p q 1
  map_mul' p q := by
    apply TrivSqZeroExt.ext
    · change (p * q).coeff 0 = p.coeff 0 * q.coeff 0
      simp [Polynomial.coeff_mul]
    · change (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0
      simp [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]
  commutes' r := by ext <;> simp [TrivSqZeroExt.algebraMap_eq_inlHom]

private def matJet (Z V : Sq n K) : Sq n (DualNumber K) := fun row col => ⟨Z row col, V row col⟩

private lemma matJet_mul (Z V W Y : Sq n K) :
    matJet Z V * matJet W Y = matJet (Z * W) (Z * Y + V * W) := by
  apply Matrix.ext
  intro row col
  apply TrivSqZeroExt.ext
  · simp only [Matrix.mul_apply, TrivSqZeroExt.fst_sum]
    rfl
  · simp only [Matrix.mul_apply, TrivSqZeroExt.snd_sum, matJet, Matrix.add_apply, snd_mk]
    change (∑ i, (Z row i * Y i col + V row i * W i col)) = _
    rw [Finset.sum_add_distrib]

private lemma matJet_one : matJet (1 : Sq n K) 0 = 1 := by
  apply Matrix.ext
  intro row col
  by_cases h : row = col <;>
    simp only [matJet, Matrix.one_apply, h, if_true, if_false, Matrix.zero_apply] <;> rfl

private lemma map_matJet (Z : Sq n K) :
    (algebraMap K (DualNumber K)).mapMatrix Z = matJet Z 0 := rfl

private def jetUnit (V : Sq n K) : (Sq n (DualNumber K))ˣ where
  val := matJet 1 V
  inv := matJet 1 (-V)
  val_inv := by rw [matJet_mul]; simp [matJet_one]
  inv_val := by rw [matJet_mul]; simp [matJet_one]

private lemma conjugate_jet (S : (Sq n K)ˣ) (Z V : Sq n K) :
    conjugateMatrix (Units.map (algebraMap K (DualNumber K)).mapMatrix.toMonoidHom S * jetUnit V)
        (matJet Z 0) = matJet (conjugateMatrix S Z) (conjugateMatrix S (V * Z - Z * V)) := by
  simp only [conjugateMatrix, Units.val_mul, Units.coe_map]
  change (matJet S.val 0 * matJet 1 V) * matJet Z 0 * (matJet 1 (-V) * matJet S.inv 0) = _
  simp only [matJet_mul, mul_one, one_mul, mul_zero, add_zero, zero_add,
    Matrix.neg_mul, mul_neg, mul_sub, sub_mul]
  congr 1
  noncomm_ring

private def originRatio (Z W : Sq n K) : Out n → K := fun coord =>
  (conjugateMatrix (shearAt (some coord.1)) Z * conjugateMatrix (shearAt none) W) coord.2.1 coord.2.2

private def derivRatio (Z W : Sq n K) (V : Family n K) (j : Fin n) : Sq n K :=
  conjugateMatrix (shearAt (some j)) Z *
      conjugateMatrix (shearAt none) (V none * W - W * V none) +
    conjugateMatrix (shearAt (some j)) (V (some j) * Z - Z * V (some j)) *
      conjugateMatrix (shearAt none) W

private lemma offDiag_add (v w : Fin (dim n) → K) (i : Option (Fin n)) :
    offDiag (v + w) i = offDiag v i + offDiag w i := by
  ext row col
  by_cases h : row ≠ col <;> simp [offDiag, h]

private lemma offDiag_smul (c : K) (v : Fin (dim n) → K) (i : Option (Fin n)) :
    offDiag (c • v) i = c • offDiag v i := by
  ext row col
  by_cases h : row ≠ col <;> simp [offDiag, h]

private noncomputable def diffRatio (Z W : Sq n K) : (Fin (dim n) → K) →ₗ[K] (Out n → K) where
  toFun v coord := derivRatio Z W (offDiag v) coord.1 coord.2.1 coord.2.2
  map_add' v w := by
    funext coord
    simp only [Pi.add_apply, derivRatio, conjugateMatrix, offDiag_add, add_mul, mul_add,
      add_sub_add_comm, Matrix.add_apply]
    abel
  map_smul' c v := by
    funext coord
    simp only [RingHom.id_apply, Pi.smul_apply, derivRatio, conjugateMatrix, offDiag_smul,
      Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, ← smul_add, Matrix.smul_apply]

private lemma conjugate_mul (S : (Sq n K)ˣ) (Z W : Sq n K) :
    conjugateMatrix S (Z * W) = conjugateMatrix S Z * conjugateMatrix S W := by
  unfold conjugateMatrix
  simp only [mul_assoc, ← mul_assoc S.inv S.val, S.inv_val, one_mul]

private lemma conjugate_sub (S : (Sq n K)ˣ) (Z W : Sq n K) :
    conjugateMatrix S (Z - W) = conjugateMatrix S Z - conjugateMatrix S W := by
  simp only [conjugateMatrix, mul_sub, sub_mul]

private lemma conjugate_none (Z : Sq n K) : conjugateMatrix (shearAt none) Z = Z := by
  simp [conjugateMatrix, shearAt]

private lemma diagonal_mul_inv (eigen : Fin n → K) (h : ∀ i, eigen i ≠ 0) :
    diagonal eigen * diagonal (fun i => (eigen i)⁻¹) = 1 := by
  rw [diagonal_mul_diagonal]
  simp [h]

private lemma diagonal_inv_mul (eigen : Fin n → K) (h : ∀ i, eigen i ≠ 0) :
    diagonal (fun i => (eigen i)⁻¹) * diagonal eigen = 1 := by
  rw [diagonal_mul_diagonal]
  simp [h]

private lemma diffRatio_injective (eigen : Fin n → K) (he : ∀ i, eigen i ≠ 0)
    (hi : Function.Injective eigen) : Function.Injective
      (diffRatio (diagonal eigen) (diagonal fun i => (eigen i)⁻¹)) := by
  let Z := diagonal eigen
  let W := diagonal fun i => (eigen i)⁻¹
  have hZW : Z * W = 1 := diagonal_mul_inv eigen he
  have hWZ : W * Z = 1 := diagonal_inv_mul eigen he
  apply (injective_iff_map_eq_zero (diffRatio Z W)).mpr
  intro v hv
  let V := offDiag v
  have hV : V = 0 := by
    apply zero_of_ratio_velocity eigen he hi V (fun i row => by simp [V, offDiag])
    intro j
    let S : (Sq n K)ˣ := shearAt (some j)
    have hh : derivRatio Z W V j = 0 := by
      ext row col
      exact congrFun hv (j, row, col)
    simp only [derivRatio, conjugate_none] at hh
    change (conjugateMatrix S Z * (V none * W - W * V none) +
      conjugateMatrix S (V (some j) * Z - Z * V (some j)) * W) = 0 at hh
    have hzero := congrArg (fun M => conjugateMatrix S W * M * Z) hh
    have hc : conjugateMatrix S W * conjugateMatrix S Z = 1 := by
      rw [← conjugate_mul, hWZ]
      simp [conjugateMatrix]
    simp only [mul_add, add_mul, ← mul_assoc (conjugateMatrix S W), hc, one_mul,
      ← conjugate_mul, zero_mul, mul_zero] at hzero
    have hfirst : (V none * W - W * V none) * Z = V none - W * V none * Z := by
      rw [sub_mul, mul_assoc (V none), hWZ, mul_one]
    have hsecond : W * (V (some j) * Z - Z * V (some j)) =
        W * V (some j) * Z - V (some j) := by
      rw [mul_sub, ← mul_assoc W Z, hWZ, one_mul, mul_assoc]
    rw [hfirst, mul_assoc (conjugateMatrix S _), hWZ, mul_one, hsecond] at hzero
    change conjugateMatrix S (V (some j) - W * V (some j) * Z) =
      conjugateMatrix (shearAt none) (V none - W * V none * Z)
    rw [conjugate_none]
    rw [conjugate_sub]
    rw [conjugate_sub] at hzero
    apply sub_eq_zero.mp
    calc
      _ = -(V none - W * V none * Z +
        (conjugateMatrix S (W * V (some j) * Z) - conjugateMatrix S (V (some j)))) := by abel
      _ = 0 := by rw [hzero, neg_zero]
  apply offDiag_injective (n := n) (A := K)
  simpa only [V, show offDiag (0 : Fin (dim n) → K) = 0 by
    funext i row col; simp [offDiag]] using hV

private noncomputable def weightsOf (L : (Out n → K) →ₗ[K] (Fin (dim n) → K)) :
    Fin (dim n) → Out n → K := fun i coord => L (Pi.single coord 1) i

private lemma linCombo_weights (L : (Out n → K) →ₗ[K] (Fin (dim n) → K))
    (y : Out n → K) (i : Fin (dim n)) : linCombo (weightsOf L) y i = L y i := by
  classical
  have hy : (∑ coord, y coord • Pi.single coord (1 : K)) = y := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← hy] at ⊢
  nth_rw 1 [hy]
  simp only [linCombo, weightsOf, Algebra.algebraMap_self, RingHom.id_apply, map_sum,
    map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

open MvPolynomial in
private lemma chart_jets (Z W : Sq n K)
    (L : (Out n → K) →ₗ[K] (Fin (dim n) → K)) (hL : L.comp (diffRatio Z W) = LinearMap.id)
    (v : Fin (dim n) → K) :
    let line := aeval (R := K) (fun i => Polynomial.C (v i) * Polynomial.X)
    let F : K →+* ChartPol n K := C
    let d := chartDen (universalQ : Family n (ChartPol n K))
    let nums := compressedNum (weightsOf L) (originRatio Z W) (F.mapMatrix Z) (F.mapMatrix W) universalQ
    (line d).coeff 0 = 1 ∧ (∀ i, (line (nums i)).coeff 0 = 0) ∧
      (∀ i, (line (nums i)).coeff 1 = v i) := by
  let line := aeval (R := K) (fun i => Polynomial.C (v i) * Polynomial.X)
  let f := polyJet.comp line
  let U (i : Option (Fin n)) := jetUnit (offDiag v i)
  have hf : f = aeval (R := K) (fun i => TrivSqZeroExt.inr (R := K) (v i)) := by
    apply MvPolynomial.algHom_ext
    intro i
    change polyJet (line (X i)) = _
    rw [show line (X i) = Polynomial.C (v i) * Polynomial.X by simp [line], aeval_X]
    apply TrivSqZeroExt.ext
    · change (Polynomial.C (v i) * Polynomial.X).coeff 0 = 0
      simp
    · change (Polynomial.C (v i) * Polynomial.X).coeff 1 = v i
      simp
  have hQ : (fun i => f.toRingHom.mapMatrix (universalQ i)) = fun i => (U i).val := by
    rw [hf]
    funext i
    rw [map_universalQ]
    apply Matrix.ext
    intro row col
    change (1 : Sq n (DualNumber K)) row col + offDiag (fun j => inr (R := K) (v j)) i row col =
      matJet 1 (offDiag v i) row col
    by_cases h : row = col
    · subst col
      rw [show offDiag (fun j => inr (R := K) (v j)) i row row = 0 by simp [offDiag], add_zero,
        Matrix.one_apply, if_pos rfl]
      change (1 : DualNumber K) = (⟨(1 : Sq n K) row row, offDiag v i row row⟩ : DualNumber K)
      rw [Matrix.one_apply, if_pos rfl, show offDiag v i row row = 0 by simp [offDiag]]
      rfl
    · rw [Matrix.one_apply, if_neg h, zero_add]
      change offDiag (fun j => inr (R := K) (v j)) i row col =
        (⟨(1 : Sq n K) row col, offDiag v i row col⟩ : DualNumber K)
      rw [Matrix.one_apply, if_neg h]
      simp only [offDiag, dif_pos h]
      rfl
  have hZ (M : Sq n K) : f.toRingHom.mapMatrix ((C : K →+* ChartPol n K).mapMatrix M) = matJet M 0 := by
    apply Matrix.ext
    intro row col
    change f (C (M row col)) = _
    rw [← algebraMap_eq, AlgHom.commutes]
    rfl
  let fd := (TrivSqZeroExt.fstHom K K K).toRingHom
  have hden : (chartDen fun i => (U i).val).fst = 1 := by
    change fd (chartDen fun i => (U i).val) = 1
    rw [map_chartDen]
    simp [U, chartDen, chartδ, show ∀ i, fd.mapMatrix (jetUnit (offDiag v i)).val = 1 from fun _ => rfl]
  have hden' : (line (chartDen (universalQ : Family n (ChartPol n K)))).coeff 0 = 1 := by
    change (f (chartDen (universalQ : Family n (ChartPol n K)))).fst = 1
    rw [show f (chartDen (universalQ : Family n (ChartPol n K))) = _ from
      map_chartDen f.toRingHom _, hQ]
    exact hden
  let nums := compressedNum (weightsOf L) (originRatio Z W)
    ((C : K →+* ChartPol n K).mapMatrix Z) ((C : K →+* ChartPol n K).mapMatrix W) universalQ
  have hnum (i : Fin (dim n)) : f (nums i) = ⟨0, v i⟩ := by
    rw [show f (nums i) = _ from map_compressedNum f _ _ _ _ _ _, hQ, hZ, hZ,
      compressedNum_units]
    have hmat (coord : Out n) :
        conjugateMatrix (shearAt (some coord.1) * U (some coord.1)) (matJet Z 0) *
          conjugateMatrix (shearAt none * U none) (matJet W 0) =
        matJet (conjugateMatrix (shearAt (some coord.1)) Z * conjugateMatrix (shearAt none) W)
          (derivRatio Z W (offDiag v) coord.1) := by
      simp only [U, ← map_shearAt (algebraMap K (DualNumber K)), conjugate_jet, matJet_mul, derivRatio]
    have hterm (coord : Out n) :
        (matJet (conjugateMatrix (shearAt (some coord.1)) Z * conjugateMatrix (shearAt none) W)
          (derivRatio Z W (offDiag v) coord.1)) coord.2.1 coord.2.2 -
          algebraMap K (DualNumber K) (originRatio Z W coord) =
          inr (R := K) (diffRatio Z W v coord) := by
      apply TrivSqZeroExt.ext
      · change originRatio Z W coord - originRatio Z W coord = 0
        exact sub_self _
      · change diffRatio Z W v coord - 0 = diffRatio Z W v coord
        exact sub_zero _
    simp only [linCombo, hmat, hterm]
    simp only [TrivSqZeroExt.algebraMap_eq_inl]
    apply TrivSqZeroExt.ext
    · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sum, fst_mk, fst_inr, fst_inl,
        mul_zero, Finset.sum_const_zero, zero_mul]
    · simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum,
        TrivSqZeroExt.fst_mul, fst_inr, fst_inl, snd_mk, snd_inr, snd_inl, mul_zero, zero_mul, add_zero, zero_add,
        Finset.sum_const_zero, hden, mul_one]
      change linCombo (weightsOf L) (diffRatio Z W v) i = v i
      rw [linCombo_weights]
      exact congrFun (DFunLike.congr_fun hL v) i
  exact ⟨hden', fun i => congrArg TrivSqZeroExt.fst (hnum i),
    fun i => congrArg TrivSqZeroExt.snd (hnum i)⟩

end Jet

section Extension

open MvPolynomial

variable {n : ℕ} {K A : Type*} [Field K] [CommRing A] [Algebra K A]

private abbrev Conjugators (n : ℕ) (A : Type*) [CommRing A] := Option (Fin n) → (Sq n A)ˣ

private def rawInput (Z : Sq n A) (U : Conjugators n A) (i : Option (Fin n)) : Sq n A :=
  conjugateMatrix (shearAt i * U i) Z

private def rawOutput (Z W : Sq n A) (U : Conjugators n A) (coord : Out n) : A :=
  (rawInput Z U (some coord.1) * rawInput W U none) coord.2.1 coord.2.2

private def actualArgs (weight : Fin (dim n) → Out n → K) (origin : Out n → K) (Z W : Sq n A)
    (U : Conjugators n A) (coord : Fin n × Fin n) : Fin (dim n + 1) → A :=
  Fin.cons (rawInput Z U none coord.1 coord.2)
    (linCombo weight fun j => rawOutput Z W U j - algebraMap K A (origin j))

private def chartArgs (weight : Fin (dim n) → Out n → K) (origin : Out n → K) (Z W : Sq n A)
    (Q : Family n A) (coord : Fin n × Fin n) : Fin (dim n + 1) → A :=
  Fin.cons (chartBase Z Q coord.1 coord.2) (compressedNum weight origin Z W Q)

private lemma map_chartArgs [Algebra K R] (f : A →ₐ[K] R) (weight : Fin (dim n) → Out n → K)
    (origin : Out n → K) (Z W : Sq n A) (Q : Family n A) (coord : Fin n × Fin n) (i : Fin (dim n + 1)) :
    f (chartArgs weight origin Z W Q coord i) =
      chartArgs weight origin (f.toRingHom.mapMatrix Z) (f.toRingHom.mapMatrix W)
        (fun j => f.toRingHom.mapMatrix (Q j)) coord i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact congrArg (fun M : Sq n R => M coord.1 coord.2) (map_chartBase f.toRingHom Z Q)
  · exact map_compressedNum f weight origin Z W Q j

private lemma chartArgs_units (weight : Fin (dim n) → Out n → K) (origin : Out n → K)
    (Z W : Sq n A) (U : Conjugators n A) (coord : Fin n × Fin n) (i : Fin (dim n + 1)) :
    chartArgs weight origin Z W (fun j => (U j).val) coord i =
      actualArgs weight origin Z W U coord i * chartDen (fun j => (U j).val) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [chartArgs, actualArgs, rawInput, chartBase_units, Matrix.smul_apply, smul_eq_mul, mul_comm]
  · exact compressedNum_units weight origin Z W U j

private lemma chartArgs_degree (weight : Fin (dim n) → Out n → K) (origin : Out n → K)
    (Z W : Sq n K) (coord : Fin n × Fin n) (i : Fin (dim n + 1)) :
    (chartArgs weight origin ((C : K →+* ChartPol n K).mapMatrix Z)
      ((C : K →+* ChartPol n K).mapMatrix W) universalQ coord i).totalDegree ≤ chartBound n :=
  Fin.cases (degree_chartBase Z coord.1 coord.2) (degree_compressedNum weight origin Z W) i

private lemma exists_chart_params (Q : Family n K) (hdiag : ∀ i j, Q i j j = 1) :
    ∃ x : Fin (dim n) → K, ∀ i, 1 + offDiag x i = Q i := by
  let x (j : Fin (dim n)) :=
    Q ((keyEquiv n).symm j).1 ((keyEquiv n).symm j).2.val.1 ((keyEquiv n).symm j).2.val.2
  refine ⟨x, fun i => ?_⟩
  ext row col
  by_cases h : row = col
  · subst col
    simp [offDiag, hdiag]
  · simp [offDiag, h, x]

private def diagUnit (z : Fin n → K) (hz : ∀ i, z i ≠ 0) : (Sq n K)ˣ where
  val := diagonal z
  inv := diagonal fun i => (z i)⁻¹
  val_inv := diagonal_mul_inv z hz
  inv_val := diagonal_inv_mul z hz

private lemma conjugate_composition (U V : (Sq n K)ˣ) (Z : Sq n K) :
    conjugateMatrix (U * V) Z = conjugateMatrix U (conjugateMatrix V Z) := by
  simp only [conjugateMatrix, Units.val_mul]
  change U.val * V.val * Z * (V.inv * U.inv) = _
  noncomm_ring

private lemma diagUnit_conjugate (z : Fin n → K) (hz : ∀ i, z i ≠ 0) (e : Fin n → K) :
    conjugateMatrix (diagUnit z hz) (diagonal e) = diagonal e := by
  change diagonal z * diagonal e * (diagUnit z hz).inv = _
  rw [(commute_diagonal z e).eq, mul_assoc]
  change diagonal e * ((diagUnit z hz).val * (diagUnit z hz).inv) = _
  rw [(diagUnit z hz).val_inv, mul_one]

private lemma normalize_conjugators (U : Conjugators n K) (h : ∀ i j, (U i).val j j ≠ 0) :
    ∃ V : Conjugators n K, (∀ i j, (V i).val j j = 1) ∧
      ∀ e i, rawInput (diagonal e) V i = rawInput (diagonal e) U i := by
  let H (i : Option (Fin n)) := diagUnit (fun j => ((U i).val j j)⁻¹)
    (fun j => inv_ne_zero (h i j))
  refine ⟨fun i => U i * H i, fun i j => ?_, fun e i => ?_⟩
  · change ((U i).val * diagonal fun j => ((U i).val j j)⁻¹) j j = 1
    rw [mul_diagonal, mul_inv_cancel₀ (h i j)]
  · simp only [rawInput, ← mul_assoc, conjugate_composition (shearAt i * U i), H, diagUnit_conjugate]

private noncomputable def interp (U : Conjugators n K) : Family n (Polynomial K) := fun i =>
  ((1 : Polynomial K) - Polynomial.X) • Polynomial.C.mapMatrix (U i).val +
    (Polynomial.X : Polynomial K) • 1

private lemma eval_interp (U : Conjugators n K) (t : K) (i : Option (Fin n)) :
    (Polynomial.aeval t).toRingHom.mapMatrix (interp U i) = (1 - t) • (U i).val + t • 1 := by
  ext row col
  change (Polynomial.aeval t) ((interp U i) row col) = _
  by_cases h : row = col <;>
    simp [interp, Matrix.smul_apply, smul_eq_mul, h]

private theorem extend_chart_relation [Infinite K] (weight : Fin (dim n) → Out n → K)
    (origin : Out n → K) (e e' : Fin n → K) (coord : Fin n × Fin n)
    (P : MvPolynomial (Fin (dim n + 1)) K)
    (hP : ∀ U : Conjugators n K, (∀ i j, (U i).val j j = 1) →
      eval (actualArgs weight origin (diagonal e) (diagonal e') U coord) P = 0)
    (U : Conjugators n K) : eval (actualArgs weight origin (diagonal e) (diagonal e') U coord) P = 0 := by
  let Q := interp U
  let Z := diagonal e
  let W := diagonal e'
  let F : K →+* Polynomial K := Polynomial.C
  let cleared := clearEval (chartDen Q) (chartArgs weight origin (F.mapMatrix Z) (F.mapMatrix W) Q coord) P
  have hcleared (t : K) (V : Conjugators n K)
      (hV : (fun i => (Polynomial.aeval t).toRingHom.mapMatrix (Q i)) = fun i => (V i).val) :
      cleared.eval t = eval (actualArgs weight origin Z W V coord) P *
        chartDen (fun i => (V i).val) ^ P.totalDegree := by
    change (Polynomial.aeval t) (clearEval _ _ _) = _
    rw [clearEval_map, show (Polynomial.aeval t) (chartDen Q) = _ from
      map_chartDen (Polynomial.aeval t).toRingHom Q, hV]
    have hc (M : Sq n K) : (Polynomial.aeval t).toRingHom.mapMatrix (F.mapMatrix M) = M := by
      ext row col
      exact Polynomial.aeval_C _ _
    simp only [map_chartArgs, hV, hc]
    rw [clearEval_eq _ _ _ _ (chartArgs_units weight origin Z W V coord), aeval_eq_eval]
  let goodDiag : Polynomial K := ∏ i : Option (Fin n), ∏ j : Fin n, Q i j j
  have hdiag : goodDiag ≠ 0 := by
    have hone : goodDiag.eval 1 = 1 := by
      change (Polynomial.aeval (1 : K)) goodDiag = _
      simp only [goodDiag, map_prod]
      have hh (i : Option (Fin n)) := eval_interp U 1 i
      simp only [sub_self, zero_smul, one_smul, zero_add] at hh
      have hentry (i : Option (Fin n)) (j : Fin n) : (Polynomial.aeval (1 : K)) (Q i j j) = 1 := by
        simpa using congrArg (fun M : Sq n K => M j j) (hh i)
      simp only [hentry, Finset.prod_const_one]
    intro hz
    simp [hz] at hone
  have h0 : (fun i => (Polynomial.aeval (0 : K)).toRingHom.mapMatrix (Q i)) = fun i => (U i).val := by
    funext i
    simpa [Q] using eval_interp U 0 i
  have hdet : chartDen Q ≠ 0 := by
    intro hz
    have hh := map_chartDen (Polynomial.aeval (0 : K)).toRingHom Q
    rw [h0, hz, map_zero] at hh
    exact chartDen_ne_zero U hh.symm
  have hprod : chartDen Q * goodDiag * cleared = 0 := by
    apply Polynomial.funext
    intro t
    let M i := (Polynomial.aeval t).toRingHom.mapMatrix (Q i)
    change (Polynomial.aeval t) (chartDen Q * goodDiag * cleared) = _
    rw [map_mul, map_mul, show (Polynomial.aeval t) (chartDen Q) = chartDen M from
      map_chartDen (Polynomial.aeval t).toRingHom Q, Polynomial.eval_zero]
    by_cases hD : chartDen M = 0
    · simp [hD]
    by_cases hG : (Polynomial.aeval t) goodDiag = 0
    · simp [hG]
    have hD' (i : Option (Fin n)) : (M i).det ≠ 0 := by
      have hh : chartδ M ≠ 0 := fun hz => hD (by rw [chartDen, hz, zero_pow (by decide)])
      exact Finset.prod_ne_zero_iff.mp hh i (Finset.mem_univ _)
    let V (i : Option (Fin n)) := Matrix.GeneralLinearGroup.mkOfDetNeZero (M i) (hD' i)
    have hG' (i : Option (Fin n)) (j : Fin n) : (V i).val j j ≠ 0 := by
      simp only [goodDiag, map_prod, Finset.prod_ne_zero_iff] at hG
      exact hG i (Finset.mem_univ _) j (Finset.mem_univ _)
    obtain ⟨V', hV', heq⟩ := normalize_conjugators V hG'
    have hargs : actualArgs weight origin Z W V' coord = actualArgs weight origin Z W V coord := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [actualArgs, Fin.cons_zero, Z, heq]
      · simp only [actualArgs, Fin.cons_succ, linCombo, rawOutput, Z, W, heq]
    have hz := hP V' hV'
    change eval (actualArgs weight origin Z W V' coord) P = 0 at hz
    rw [hargs] at hz
    change chartDen M * (Polynomial.aeval t) goodDiag * cleared.eval t = 0
    rw [hcleared t V rfl, hz, zero_mul, mul_zero]
  have hz : cleared = 0 := (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hdet hdiag)
  have hout := hcleared 0 U h0
  rwa [hz, Polynomial.eval_zero, eq_comm, mul_eq_zero, or_iff_left
    (pow_ne_zero _ (chartDen_ne_zero U))] at hout

end Extension

section Assembly

open MvPolynomial OMA.S_mo_469174

variable {n : ℕ} {K : Type*} [Field K] [IsAlgClosed K]

private def parametrized (D : SL n K) (U : Conjugators n K) : Fin (n + 1) → SL n K :=
  Fin.cases (slConjBy (shearAt none * U none) D)
    (fun j => slConjBy (shearAt (some j) * U (some j)) D)

private lemma parametrized_isConj (hn : 0 < n) (D : SL n K) (U : Conjugators n K) (i : Fin (n + 1)) :
    IsConj (parametrized D U i) D :=
  Fin.cases (slConjBy_isConj hn _ D) (fun _ => slConjBy_isConj hn _ D) i

omit [IsAlgClosed K] in
private lemma exists_parametrized (D : SL n K) (x : Fin (n + 1) → SL n K)
    (hx : ∀ i, IsConj (x i) D) : ∃ U, parametrized D U = x := by
  have h (i : Fin (n + 1)) := isConj_iff.mp (hx i).symm
  choose V hV using h
  let U (i : Option (Fin n)) := (shearAt i)⁻¹ * (V (i.elim 0 Fin.succ)).toGL
  refine ⟨U, ?_⟩
  have heq (i : Option (Fin n)) : slConjBy (shearAt i * U i) D = x (i.elim 0 Fin.succ) := by
    simp only [U, mul_inv_cancel_left]
    apply Subtype.ext
    exact congrArg Subtype.val (hV (i.elim 0 Fin.succ))
  funext i
  exact Fin.cases (heq none) (fun j => heq (some j)) i

private lemma slConjBy_inv (U : (Sq n K)ˣ) (D : SL n K) :
    ((slConjBy U D)⁻¹ : SL n K).val = conjugateMatrix U D⁻¹.val := by
  have h : (slConjBy U D).toGL = U * D.toGL * U⁻¹ := Units.ext rfl
  have hh := congrArg (fun Q : (Sq n K)ˣ => (Q⁻¹).val) h
  change ((slConjBy U D).toGL⁻¹).val = ((U * D.toGL * U⁻¹)⁻¹).val at hh
  rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv] at hh
  change ((slConjBy U D)⁻¹ : SL n K).val = U.val * (D⁻¹.val * U.inv) at hh
  change _ = U.val * D⁻¹.val * U.inv
  rw [mul_assoc]
  exact hh

private lemma parametrized_output (D : SL n K) (U : Conjugators n K) :
    entries (wordMap (ratioWords n) (parametrized D U)) = rawOutput D.val D⁻¹.val U := by
  funext coord
  have h0 : parametrized D U 0 = slConjBy (shearAt none * U none) D := rfl
  have hs : parametrized D U coord.1.succ = slConjBy (shearAt (some coord.1) * U (some coord.1)) D := by
    simp only [parametrized, Fin.cases_succ]
  rw [entries, wordMap_ratioWords, h0, hs, Matrix.SpecialLinearGroup.coe_mul, slConjBy_inv]
  rfl

omit [IsAlgClosed K] in
private lemma diagonal_sl_inv (D : SL n K) (e : Fin n → K) (hD : D.val = diagonal e)
    (he : ∀ i, e i ≠ 0) : D⁻¹.val = diagonal (fun i => (e i)⁻¹) := by
  let U := diagUnit e he
  have h : D.toGL = U := Units.ext hD
  exact congrArg (fun M : (Sq n K)ˣ => M.inv) h

private noncomputable def compressedPolys (weight : Fin (dim n) → Out n → K) (origin : Out n → K) :
    Fin (dim n) → MvPolynomial (Out n) K := linCombo weight (fun j => X j - C (origin j))

omit [IsAlgClosed K] in
private lemma eval_compressed (weight : Fin (dim n) → Out n → K) (origin y : Out n → K)
    (q : ChartPol n K) :
    eval y (aeval (compressedPolys weight origin) q) =
      eval (linCombo weight fun j => y j - origin j) q := by
  rw [← aeval_eq_eval, ← AlgHom.comp_apply, comp_aeval, ← aeval_eq_eval]
  congr 2
  funext i
  simp [compressedPolys, linCombo]

omit [IsAlgClosed K] in
private lemma eval_coeffMap (weight : Fin (dim n) → Out n → K) (origin y : Out n → K)
    (P : MvPolynomial (Fin (dim n + 1)) K) (base : K) :
    ((finSuccEquiv K (dim n) P).map (aeval (compressedPolys weight origin)).toRingHom |>.map (eval y)).eval base =
      eval (Fin.cons base (linCombo weight fun j => y j - origin j)) P := by
  have hh : (eval y).comp (aeval (compressedPolys weight origin)).toRingHom =
      eval (linCombo weight fun j => y j - origin j) := RingHom.ext (eval_compressed weight origin y)
  rw [eval_eq_eval_mv_eval', Polynomial.map_map, hh]

private def relationBound (n : ℕ) := perronSimplexBound (dim n + 1) (chartBound n + 1)

private theorem chartPerron (weight : Fin (dim n) → Out n → K) (origin : Out n → K)
    (e e' : Fin n → K) (coord : Fin n × Fin n) :
    ∃ P : MvPolynomial (Fin (dim n + 1)) K,
      P ≠ 0 ∧ P.totalDegree ≤ relationBound n ∧ ∀ U : Conjugators n K,
        eval (actualArgs weight origin (diagonal e) (diagonal e') U coord) P = 0 := by
  let Z := diagonal e
  let W := diagonal e'
  let F : K →+* ChartPol n K := C
  let d := chartDen (universalQ : Family n (ChartPol n K))
  let nums := chartArgs weight origin (F.mapMatrix Z) (F.mapMatrix W) universalQ coord
  obtain ⟨P, hnz, hdegree, hrel⟩ := rational_perron_relation d nums degree_chartDen
    (chartArgs_degree weight origin Z W coord)
  refine ⟨P, hnz, hdegree, extend_chart_relation weight origin e e' coord P ?_⟩
  intro U hU
  obtain ⟨x, hx⟩ := exists_chart_params (fun i => (U i).val) hU
  have hQ : (fun i => (aeval (R := K) x).toRingHom.mapMatrix (universalQ i)) = fun i => (U i).val :=
    funext fun i => (map_universalQ x i).trans (hx i)
  have hden : aeval x d = chartDen (fun i => (U i).val) := by
    change (aeval (R := K) x).toRingHom (chartDen universalQ) = _
    rw [map_chartDen, hQ]
  rw [← aeval_eq_eval]
  apply hrel K x _ (hden.symm ▸ chartDen_ne_zero U)
  intro j
  rw [hden, ← chartArgs_units]
  have hconst (M : Sq n K) : (aeval (R := K) x).toRingHom.mapMatrix (F.mapMatrix M) = M := by
    ext row col
    exact (aeval_C _ _).trans (by simp)
  simpa only [nums, hconst, hQ] using
    (map_chartArgs (aeval (R := K) x) weight origin (F.mapMatrix Z) (F.mapMatrix W) universalQ coord j).symm

private theorem compressed_witness (D : SL n K) (Z W : Sq n K) (hZ : D.val = Z) (hW : D⁻¹.val = W)
    (L : (Out n → K) →ₗ[K] (Fin (dim n) → K)) (hL : L.comp (diffRatio Z W) = LinearMap.id)
    (q : ChartPol n K) (hq : q ≠ 0) : ∃ U : Conjugators n K,
      eval (linCombo (weightsOf L) fun j => entries (wordMap (ratioWords n) (parametrized D U)) j -
        originRatio Z W j) q ≠ 0 := by
  let F : K →+* ChartPol n K := C
  let d := chartDen (universalQ : Family n (ChartPol n K))
  let nums := compressedNum (weightsOf L) (originRatio Z W) (F.mapMatrix Z) (F.mapMatrix W) universalQ
  obtain ⟨x, hden, hq'⟩ := rational_nonvanishing d nums (chart_jets Z W L hL) q hq
  let ev := aeval (R := K) x
  let Q : Family n K := fun i => ev.toRingHom.mapMatrix (universalQ i)
  have hden' : ev d = chartDen Q := map_chartDen ev.toRingHom _
  rw [← aeval_eq_eval, hden'] at hden
  have hdet (i : Option (Fin n)) : (Q i).det ≠ 0 := by
    have h : chartδ Q ≠ 0 := fun hz => hden (by rw [chartDen, hz, zero_pow (by decide)])
    exact Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ _)
  let U (i : Option (Fin n)) := Matrix.GeneralLinearGroup.mkOfDetNeZero (Q i) (hdet i)
  refine ⟨U, ?_⟩
  rw [parametrized_output, hZ, hW]
  have hconst (M : Sq n K) : ev.toRingHom.mapMatrix (F.mapMatrix M) = M := by
    ext row col
    exact (aeval_C _ _).trans (by simp)
  have hvals (i : Fin (dim n)) : eval x (nums i) / eval x d =
      linCombo (weightsOf L) (fun j => rawOutput Z W U j - originRatio Z W j) i := by
    change ev (nums i) / ev d = _
    rw [hden', show ev (nums i) = _ from map_compressedNum ev _ _ _ _ _ _, hconst, hconst]
    change compressedNum _ _ _ _ (fun j => (U j).val) i / chartDen Q = _
    rw [compressedNum_units]
    change linCombo _ _ i * chartDen Q / chartDen Q = _
    rw [mul_div_cancel_right₀ _ hden]
    simp only [rawOutput, rawInput, Algebra.algebraMap_self, RingHom.id_apply]
  rwa [funext hvals] at hq'

private theorem mainAtSize (hn : 0 < n) (g : SL n K) (hg : Squarefree g.val.charpoly) :
    ∃ P : MvPolynomial (Out n) K,
      (∃ x : Fin (n + 1) → SL n K,
        (∀ i, IsConj (x i) g) ∧ eval (entries (wordMap (ratioWords n) x)) P ≠ 0) ∧
      ∀ y : Fin n → SL n K, eval (entries y) P ≠ 0 →
        ({x : Fin (n + 1) → SL n K | (∀ i, IsConj (x i) g) ∧ wordMap (ratioWords n) x = y} :
          Set _).encard ≤ (relationBound n ^ (n * n) : ℕ) := by
  classical
  obtain ⟨e, S, heinj, he, hsimilar⟩ := diagonalize_squarefree g.val hg (by rw [g.property]; exact one_ne_zero)
  let Z := diagonal e
  let W := diagonal fun i => (e i)⁻¹
  have hdet : Z.det = 1 := by
    have h := g.property
    rw [hsimilar, det_mul, det_mul, mul_right_comm, ← det_mul, S.val_inv, det_one, one_mul] at h
    exact h
  let D : SL n K := ⟨Z, hdet⟩
  have hD : D⁻¹.val = W := diagonal_sl_inv D e rfl he
  have hgD : IsConj g D := by
    rw [show g = slConjBy S D from Subtype.ext hsimilar]
    exact slConjBy_isConj hn S D
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (diffRatio Z W)
    (LinearMap.ker_eq_bot.mpr (diffRatio_injective e he heinj))
  let weight := weightsOf L
  let origin := originRatio Z W
  choose P hP hdeg hrel using chartPerron (K := K) weight origin e (fun i => (e i)⁻¹)
  let f := aeval (R := K) (compressedPolys weight origin)
  let polys (coord : Fin n × Fin n) := (finSuccEquiv K (dim n) (P coord)).map f.toRingHom
  let leading (coord : Fin n × Fin n) := (finSuccEquiv K (dim n) (P coord)).leadingCoeff
  have hlead (coord : Fin n × Fin n) : leading coord ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr fun hz => hP coord ((finSuccEquiv K (dim n)).injective
      (hz.trans (map_zero _).symm))
  obtain ⟨U, hU⟩ := compressed_witness D Z W rfl hD L hL (∏ coord, leading coord)
    (Finset.prod_ne_zero_iff.mpr fun coord _ => hlead coord)
  let x := parametrized D U
  let y := entries (wordMap (ratioWords n) x)
  have hUL (coord : Fin n × Fin n) : eval y (f (leading coord)) ≠ 0 := by
    rw [show eval y (f (leading coord)) = _ from eval_compressed weight origin y (leading coord)]
    rw [map_prod, Finset.prod_ne_zero_iff] at hU
    exact hU coord (Finset.mem_univ _)
  apply ratio_fiber_certificate g polys
  · intro coord
    apply Polynomial.natDegree_map_le.trans
    exact (natDegree_finSuccEquiv (P coord)).trans_le
      ((degreeOf_le_totalDegree _ _).trans (hdeg coord))
  · intro x' hx coord
    obtain ⟨V, rfl⟩ := exists_parametrized D x' (fun i => (hx i).trans hgD)
    unfold Polynomial.IsRoot
    rw [show _ = _ from eval_coeffMap weight origin _ (P coord) _]
    rw [parametrized_output, hD]
    exact hrel coord V
  · refine ⟨x, fun i => (parametrized_isConj hn D U i).trans hgD.symm, fun coord => ?_⟩
    dsimp only [polys]
    rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ (fun hz =>
      hUL coord (by rw [show f (leading coord) = 0 from hz, map_zero]))]
    exact hUL coord

end Assembly

end OMA.Mo469174

open OMA.Mo469174 in
theorem OMA.solution : type_of% @OMA.S_mo_469174.main := by
  intro n hn
  refine ⟨relationBound n ^ (n * n), ?_⟩
  intro K _ _ g hg
  obtain ⟨P, hP⟩ := mainAtSize (by omega) g hg
  exact ⟨ratioWords n, P, hP⟩


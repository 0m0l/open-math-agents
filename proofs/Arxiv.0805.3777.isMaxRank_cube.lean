import FormalConjectures.Arxiv.«0805.3777».TensorRank

/-!
# Maximum complex cubic tensor rank by iterated integer minors

For each r from 0 to n²−1 start with the n³ formal cubic equations
Yᵢⱼₖ − ∑ₐ Uₐᵢ Vₐⱼ Wₐₖ = 0 with r summands. The following recurrence
only uses integer polynomials and finite sets. A pair (F,g) passes when
every member of F vanishes and g is nonzero. A family passes if any
pair passes. Initially there is one pair with the cubics in F and g = 1.

For a variable X transform every pair separately, taking the union.
Let D = 1 + deg g + max deg F for degrees in X (0 for an empty maximum),
B = D²+2D. Form M with columns the coefficients of Xʲ f, 0 ≤ j ≤ B,
f ∈ F, in degrees 0,...,B+D. Append the column of g^D to obtain M'.
For each size t ≤ B+D+1, emit (all t-minors of M, h) for every
t-minor h of M'. The new family eliminates X over ℂ. Indeed at a
specialization, the span of M contains the extra column precisely
when every common root of F is a root of g. This uses root
multiplicities and reduction of Bézout coefficients modulo one
nonzero f. The case F = 0 is included.

Transform all 3nr factor variables. Negate by distributing alternatives
over the pairs, then transform the n³ entry variables. Add 1 to the
answer if a resulting pair has only zero constant terms in F and
nonzero constant term in g. Sum these indicators over r.

This gives an exact, very expensive integer recurrence. One step uses
B+D+1 rows and (B+1)|F|+1 columns in the augmented matrix and forms all
minors. The number of pairs can grow extremely quickly. No simple
expression or new numerical value in an individual format is claimed.
Lean's polynomial infrastructure here is noncomputable.
-/

noncomputable section
namespace CubeFormula
open Matrix Finset Submodule

variable {m n σ : Type} [Fintype m] [Fintype n]

lemma independent_rows (A : Matrix m n ℂ) {t : ℕ} (ht : t ≤ A.rank) :
    ∃ r : Fin t → m, LinearIndependent ℂ (A.row ∘ r) := by
  rw [A.rank_eq_finrank_span_row] at ht
  obtain ⟨f,hf,_,hl⟩ := exists_fun_fin_finrank_span_eq ℂ (Set.range A.row)
  choose idx hidx using hf
  have he : f = A.row ∘ idx := funext fun i => (hidx i).symm
  rw [he] at hl
  exact ⟨idx ∘ Fin.castLE ht, hl.comp _ (Fin.castLE_injective ht)⟩

lemma rank_minor_iff (A : Matrix m n ℂ) (t : ℕ) :
    t ≤ A.rank ↔ ∃ r : Fin t → m, ∃ c : Fin t → n, (A.submatrix r c).det ≠ 0 := by
  constructor
  · intro ht
    obtain ⟨c,hc⟩ := independent_rows Aᵀ (show t ≤ Aᵀ.rank by rwa [rank_transpose])
    let B := A.submatrix id c
    have ht' : t ≤ B.rank := by
      have hl : LinearIndependent ℂ Bᵀ.row := hc
      rw [← rank_transpose, hl.rank_matrix, Fintype.card_fin]
    obtain ⟨r,hr⟩ := independent_rows B ht'
    refine ⟨r,c,?_⟩
    rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← linearIndependent_rows_iff_isUnit]
    exact hr
  · rintro ⟨r,c,h⟩
    have := A.rank_submatrix_le r c
    rwa [rank_of_det_ne_zero h, Fintype.card_fin] at this

def appendColumn {R : Type} (A : Matrix m n R) (b : m → R) : Matrix m (Option n) R :=
  Matrix.of fun i j => j.elim (b i) (A i)

lemma jump_iff (A : Matrix m n ℂ) (b : m → ℂ) :
    A.rank < (appendColumn A b).rank ↔ b ∉ span ℂ (Set.range A.col) := by
  rw [rank_eq_finrank_span_cols, rank_eq_finrank_span_cols]
  constructor
  · intro ht hb
    apply ht.not_ge
    apply Submodule.finrank_mono
    rw [span_le]
    rintro _ ⟨(_ | i), rfl⟩
    · exact hb
    · exact subset_span (Set.mem_range_self i)
  · intro h
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_not_ge (Submodule.span_mono ?_) ?_
    · rintro _ ⟨i, rfl⟩
      exact ⟨some i, rfl⟩
    · intro hle
      exact h (hle (subset_span ⟨none, rfl⟩))

abbrev Poly (σ : Type) := MvPolynomial σ ℤ
abbrev Clause (σ : Type) := Finset (Poly σ) × Poly σ
abbrev Family (σ : Type) := Finset (Clause σ)

def Holds (x : σ → ℂ) (C : Clause σ) : Prop :=
  (∀ p ∈ C.1, MvPolynomial.aeval x p = 0) ∧ MvPolynomial.aeval x C.2 ≠ 0

def TrueAt (x : σ → ℂ) (F : Family σ) : Prop := ∃ C ∈ F, Holds x C

variable [DecidableEq σ]

def minors (A : Matrix m n (Poly σ)) (t : ℕ) : Finset (Poly σ) :=
  (univ : Finset ((Fin t → m) × (Fin t → n))).image fun rc => (A.submatrix rc.1 rc.2).det

def jump (A : Matrix m n (Poly σ)) (b : m → Poly σ) : Family σ :=
  (range (Fintype.card m + 1)).biUnion fun t =>
    (minors (appendColumn A b) t).image fun p => (minors A t, p)

def atPoint (x : σ → ℂ) (A : Matrix m n (Poly σ)) : Matrix m n ℂ :=
  A.map (MvPolynomial.aeval x)

lemma minor_test (x : σ → ℂ) (A : Matrix m n (Poly σ)) (t : ℕ) :
    t ≤ (atPoint x A).rank ↔ ∃ p ∈ minors A t, MvPolynomial.aeval x p ≠ 0 := by
  have h (r : Fin t → m) (c : Fin t → n) :
      MvPolynomial.aeval x (A.submatrix r c).det =
        ((atPoint x A).submatrix r c).det :=
    (MvPolynomial.aeval x : Poly σ →ₐ[ℤ] ℂ).toRingHom.map_det (A.submatrix r c)
  rw [rank_minor_iff]
  constructor
  · rintro ⟨r,c,hr⟩
    exact ⟨_, mem_image.mpr ⟨(r,c),mem_univ _,rfl⟩, (h r c).trans_ne hr⟩
  · rintro ⟨p,hp,he⟩
    obtain ⟨⟨r,c⟩,_,rfl⟩ := mem_image.mp hp
    exact ⟨r,c,(h r c).symm.trans_ne he⟩

lemma jump_test (x : σ → ℂ) (A : Matrix m n (Poly σ)) (b : m → Poly σ) :
    TrueAt x (jump A b) ↔
      (fun i => MvPolynomial.aeval x (b i)) ∉ span ℂ (Set.range (atPoint x A).col) := by
  have he : appendColumn (atPoint x A) (fun i => MvPolynomial.aeval x (b i)) =
      atPoint x (appendColumn A b) := by
    ext i j : 2
    cases j <;> rfl
  rw [← jump_iff, he]
  constructor
  · rintro ⟨C,hC,hp,hq⟩
    obtain ⟨t,_,ht⟩ := mem_biUnion.mp hC
    obtain ⟨q,hq',rfl⟩ := mem_image.mp ht
    apply lt_of_lt_of_le _ ((minor_test x _ t).mpr ⟨q,hq',hq⟩)
    by_contra! h
    obtain ⟨p,hp',hn⟩ := (minor_test x A t).mp h
    exact hn (hp p hp')
  · intro hl
    let t := (atPoint x (appendColumn A b)).rank
    have ht : t ∈ range (Fintype.card m + 1) := mem_range.mpr
      (Nat.lt_succ_of_le (rank_le_card_height _))
    obtain ⟨q,hq,hne⟩ := (minor_test x (appendColumn A b) t).mp le_rfl
    refine ⟨(minors A t,q), mem_biUnion.mpr ⟨t,ht,mem_image.mpr ⟨q,hq,rfl⟩⟩, ?_, hne⟩
    intro p hp
    by_contra h
    exact hl.not_ge ((minor_test x A t).mpr ⟨p,hp,h⟩)

end CubeFormula
end

/- One-variable certificates with a uniform degree bound. -/

noncomputable section
namespace CubeFormula
open Polynomial Finset

variable {ι : Type} [Fintype ι] {D : ℕ}

lemma root_test (f : ι → ℂ[X]) (g : ℂ[X]) (hD : 0 < D)
    (hf : ∀ i, (f i).natDegree ≤ D) :
    g^D ∉ Ideal.span (Set.range f) ↔
      ∃ z : ℂ, (∀ i, (f i).eval z = 0) ∧ g.eval z ≠ 0 := by
  classical
  let I := Ideal.span (Set.range f)
  constructor
  · intro h
    have hg : g ≠ 0 := by
      intro hg
      apply h
      rw [hg, zero_pow hD.ne']
      exact I.zero_mem
    by_cases hs : ∀ i, f i = 0
    · have hz : ∃ z, g.eval z ≠ 0 := by
        by_contra! hh
        exact hg (Polynomial.funext fun r => by simp [hh r])
      obtain ⟨z,hz⟩ := hz
      exact ⟨z, by simp [hs], hz⟩
    push Not at hs
    obtain ⟨i,hi⟩ := hs
    let q := Submodule.IsPrincipal.generator I
    have hI : Ideal.span {q} = I := Ideal.span_singleton_generator I
    have hd (j) : q ∣ f j := by
      rw [← Ideal.mem_span_singleton, hI]
      exact Ideal.subset_span (Set.mem_range_self j)
    have hq : q ≠ 0 := by
      intro hh
      exact hi (zero_dvd_iff.mp (hh ▸ hd i))
    have hdeg := (natDegree_le_of_dvd (hd i) hi).trans (hf i)
    by_contra! no
    apply h
    change g^D ∈ I
    rw [← hI, Ideal.mem_span_singleton, IsAlgClosed.dvd_iff_roots_le_roots hq (pow_ne_zero _ hg),
      roots_pow, Multiset.le_iff_count]
    intro z
    rw [Multiset.count_nsmul]
    by_cases hz : z ∈ q.roots
    · have hall (j) : (f j).eval z = 0 := by
        obtain ⟨p,hp⟩ := hd j
        rw [hp, eval_mul, show q.eval z = 0 from (mem_roots hq).mp hz, zero_mul]
      have hgz : z ∈ g.roots := (mem_roots hg).mpr (no z hall)
      have hc : 0 < g.roots.count z := Multiset.count_pos.mpr hgz
      exact ((Multiset.count_le_card z q.roots).trans ((card_roots' q).trans hdeg)).trans
        (Nat.le_mul_of_pos_right D hc)
    · simp [Multiset.count_eq_zero_of_notMem hz]
  · rintro ⟨z,hz,hg⟩ h
    obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
    apply pow_ne_zero D hg
    rw [← eval_pow, ← hc, eval_finsetSum]
    simp [eval_mul, hz]

def budget (D : ℕ) := D * D + D + D

lemma bounded_combination (f : ι → ℂ[X]) {p : ℂ[X]}
    (hf : ∀ i, (f i).natDegree ≤ D) (hp : p.natDegree ≤ budget D)
    (h : p ∈ Ideal.span (Set.range f)) :
    ∃ c : ι → ℂ[X], (∀ i, (c i).natDegree ≤ budget D) ∧ ∑ i, c i * f i = p := by
  classical
  obtain ⟨a,ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  by_cases hz : ∀ i, f i = 0
  · refine ⟨fun _ => 0, by simp, ?_⟩
    simp [← ha, hz]
  push Not at hz
  obtain ⟨j,hj⟩ := hz
  let r (i) := a i % f j
  have hr (i) : (r i).natDegree ≤ D :=
    (natDegree_le_natDegree (degree_mod_lt (a i) hj).le).trans (hf j)
  let E := p - ∑ i, r i * f i
  have hE : E.natDegree ≤ budget D := by
    apply (natDegree_sub_le _ _).trans
    apply max_le hp
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_mul_le).trans ((Nat.add_le_add (hr i) (hf i)).trans
      (by unfold budget; omega))
  have hd : f j ∣ E := by
    unfold E
    rw [← ha, ← sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    rw [← sub_mul]
    have he : a i - r i = f j * (a i / f j) := by
      exact sub_eq_of_eq_add ((EuclideanDomain.mod_add_div (a i) (f j)).symm.trans (add_comm _ _))
    rw [he, mul_assoc]
    exact dvd_mul_right _ _
  obtain ⟨q,hq⟩ := hd
  have hq' : q.natDegree ≤ budget D := by
    by_cases he : E = 0
    · have hq0 := (mul_eq_zero.mp (hq.symm.trans he)).resolve_left hj
      simp [hq0]
    exact (natDegree_le_of_dvd (show q ∣ E from ⟨f j,hq.trans (mul_comm _ _)⟩) he).trans hE
  refine ⟨fun i => r i + if i = j then q else 0, ?_, ?_⟩
  · intro i
    apply (natDegree_add_le _ _).trans
    refine max_le ((hr i).trans (by unfold budget; omega)) ?_
    split <;> simp [hq']
  · simp only [add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
    rw [mul_comm q, ← hq]
    unfold E
    ring

end CubeFormula
end

/- Macaulay columns for univariate ideal membership. -/

noncomputable section
namespace CubeFormula
open Polynomial Finset Submodule

variable {ι R : Type} [Fintype ι] [CommRing R] {D : ℕ}

abbrev Shifts (ι : Type) (D : ℕ) := ι × Fin (budget D + 1)
abbrev Rows (D : ℕ) := Fin (budget D + D + 1)

def shifted (f : ι → R[X]) (s : Shifts ι D) : R[X] := X ^ s.2.val * f s.1

def macaulay (D : ℕ) (f : ι → R[X]) : Matrix (Rows D) (Shifts ι D) R :=
  Matrix.of fun i s => (shifted f s).coeff i.val

def extra (D : ℕ) (g : R[X]) : Rows D → R := fun i => (g ^ D).coeff i.val

omit [Fintype ι] in
lemma shifted_degree (f : ι → ℂ[X]) (hf : ∀ i, (f i).natDegree ≤ D)
    (s : Shifts ι D) : (shifted f s).natDegree ≤ budget D + D := by
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow]
  exact Nat.add_le_add (Nat.lt_succ_iff.mp s.2.isLt) (hf _)

lemma vector_poly (f : ι → ℂ[X]) (g : ℂ[X]) (hf : ∀ i, (f i).natDegree ≤ D)
    (hg : g.natDegree ≤ D) (w : Shifts ι D → ℂ) :
    (∑ s, w s • (macaulay D f).col s = extra D g) ↔
      (∑ s, w s • shifted f s = g ^ D) := by
  constructor
  · intro he
    ext i
    by_cases hi : i < budget D + D + 1
    · have h := congrFun he (⟨i,hi⟩ : Rows D)
      simpa only [finsetSum_coeff, coeff_smul, Finset.sum_apply, Pi.smul_apply, macaulay, extra,
        Matrix.col, Matrix.transpose_apply, Matrix.of_apply] using h
    · have hl : (∑ s, w s • shifted f s).natDegree ≤ budget D + D :=
        natDegree_sum_le_of_forall_le _ _ fun s _ =>
          (natDegree_smul_le _ _).trans (shifted_degree f hf s)
      have hr : (g ^ D).natDegree ≤ budget D + D := by
        rw [natDegree_pow]
        exact (Nat.mul_le_mul_left _ hg).trans (by unfold budget; omega)
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hl (by omega)),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr (by omega))]
  · intro he
    funext i
    have h := congrArg (fun p : ℂ[X] => p.coeff i.val) he
    simpa only [finsetSum_coeff, coeff_smul, Finset.sum_apply, Pi.smul_apply, macaulay, extra,
      Matrix.col, Matrix.transpose_apply, Matrix.of_apply] using h

lemma span_test (f : ι → ℂ[X]) (g : ℂ[X]) (hf : ∀ i, (f i).natDegree ≤ D)
    (hg : g.natDegree ≤ D) :
    extra D g ∈ span ℂ (Set.range (macaulay D f).col) ↔ g^D ∈ Ideal.span (Set.range f) := by
  rw [mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨w,hw⟩
    rw [← (vector_poly f g hf hg w).mp hw]
    apply Ideal.sum_mem
    intro s _
    rw [smul_eq_C_mul, shifted, ← mul_assoc]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self s.1))
  · intro h
    have hd : (g ^ D).natDegree ≤ budget D := by
      rw [natDegree_pow]
      exact (Nat.mul_le_mul_left _ hg).trans (by unfold budget; omega)
    obtain ⟨c,hc,he⟩ := bounded_combination f hf hd h
    refine ⟨fun s => (c s.1).coeff s.2.val, (vector_poly f g hf hg _).mpr ?_⟩
    rw [Fintype.sum_prod_type, ← he]
    apply sum_congr rfl
    intro i _
    simp only [shifted, smul_eq_C_mul, ← mul_assoc, ← sum_mul]
    have he' := (c i).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (hc i))
    rw [← Fin.sum_univ_eq_sum_range] at he'
    rw [← he']

theorem column_test (f : ι → ℂ[X]) (g : ℂ[X]) (hD : 0 < D)
    (hf : ∀ i, (f i).natDegree ≤ D) (hg : g.natDegree ≤ D) :
    extra D g ∉ span ℂ (Set.range (macaulay D f).col) ↔
      ∃ z : ℂ, (∀ i, (f i).eval z = 0) ∧ g.eval z ≠ 0 := by
  rw [← root_test f g hD hf, not_congr (span_test f g hf hg)]

end CubeFormula
end

/- The integer-minor transform, iterated projection and negation. -/

noncomputable section
namespace CubeFormula
open Polynomial Finset

variable {σ ι : Type} [DecidableEq σ]

def focus (i : σ) (p : Poly σ) : Polynomial (Poly σ) :=
  MvPolynomial.aeval (fun j => if j = i then X else C (MvPolynomial.X j)) p

def specialize (x : σ → ℂ) (p : Polynomial (Poly σ)) : ℂ[X] :=
  p.map (MvPolynomial.aeval x : Poly σ →ₐ[ℤ] ℂ).toRingHom

lemma focus_spec (x : σ → ℂ) (i : σ) (p : Poly σ) (z : ℂ) :
    (specialize x (focus i p)).eval z = MvPolynomial.aeval (Function.update x i z) p := by
  unfold specialize focus
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Polynomial.map_add, eval_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, Polynomial.map_mul, eval_mul, hp, MvPolynomial.aeval_X]
    by_cases he : j = i
    · subst j; simp
    · simp [he, Function.update_of_ne]

omit [DecidableEq σ] in
lemma specialize_mac (x : σ → ℂ) (D : ℕ) (f : ι → Polynomial (Poly σ)) :
    atPoint x (macaulay D f) = macaulay D (fun i => specialize x (f i)) := by
  ext i j : 2
  simp only [atPoint, macaulay, shifted, Matrix.map_apply, Matrix.of_apply, specialize]
  rw [← map_X (f := (MvPolynomial.aeval x : Poly σ →ₐ[ℤ] ℂ).toRingHom),
    ← Polynomial.map_pow, ← Polynomial.map_mul, coeff_map]
  rfl

omit [DecidableEq σ] in
lemma specialize_extra (x : σ → ℂ) (D : ℕ) (g : Polynomial (Poly σ)) :
    (fun i => MvPolynomial.aeval x (extra D g i)) = extra D (specialize x g) := by
  funext i
  unfold extra specialize
  rw [← Polynomial.map_pow, coeff_map]
  rfl

def depth (i : σ) (c : Clause σ) : ℕ :=
  1 + (focus i c.2).natDegree + c.1.sup (fun p => (focus i p).natDegree)

def projectClause (i : σ) (c : Clause σ) : Family σ :=
  jump (macaulay (depth i c) (fun p : ↥c.1 => focus i p)) (extra (depth i c) (focus i c.2))

lemma projectClause_spec (i : σ) (c : Clause σ) (x : σ → ℂ) :
    TrueAt x (projectClause i c) ↔ ∃ z, Holds (Function.update x i z) c := by
  have hf (p : ↥c.1) : (specialize x (focus i p)).natDegree ≤ depth i c := by
    apply natDegree_map_le.trans
    exact (Finset.le_sup (s := c.1) (f := fun q => (focus i q).natDegree) p.property).trans
      (Nat.le_add_left _ _)
  have hg : (specialize x (focus i c.2)).natDegree ≤ depth i c := by
    apply natDegree_map_le.trans
    unfold depth; omega
  rw [projectClause, jump_test, specialize_mac, specialize_extra,
    column_test _ _ (by unfold depth; omega) hf hg]
  simp only [focus_spec, Holds, Subtype.forall]

def project (i : σ) (F : Family σ) : Family σ := F.biUnion (projectClause i)

lemma project_spec (i : σ) (F : Family σ) (x : σ → ℂ) :
    TrueAt x (project i F) ↔ ∃ z, TrueAt (Function.update x i z) F := by
  constructor
  · rintro ⟨c,hc,h⟩
    obtain ⟨q,hq,hq'⟩ := mem_biUnion.mp hc
    obtain ⟨z,hz⟩ := (projectClause_spec i q x).mp ⟨c,hq',h⟩
    exact ⟨z,q,hq,hz⟩
  · rintro ⟨z,q,hq,hz⟩
    obtain ⟨c,hc,h⟩ := (projectClause_spec i q x).mpr ⟨z,hz⟩
    exact ⟨c,mem_biUnion.mpr ⟨q,hq,hc⟩,h⟩

def eliminate (L : List σ) (F : Family σ) : Family σ := L.foldr project F

lemma eliminate_spec (L : List σ) (F : Family σ) (x : σ → ℂ) :
    TrueAt x (eliminate L F) ↔ ∃ y : σ → ℂ, (∀ j, j ∉ L → y j = x j) ∧ TrueAt y F := by
  induction L generalizing x with
  | nil =>
    constructor
    · exact fun h => ⟨x,by simp,h⟩
    · rintro ⟨y,hy,h⟩
      rwa [show x = y from (funext fun j => hy j (by simp)).symm]
  | cons i L ih =>
    change TrueAt x (project i (eliminate L F)) ↔ _
    rw [project_spec]
    constructor
    · rintro ⟨z,hz⟩
      obtain ⟨y,hy,h⟩ := (ih _).mp hz
      refine ⟨y,fun j hj => ?_,h⟩
      simp only [List.mem_cons, not_or] at hj
      rw [hy j hj.2, Function.update_of_ne hj.1]
    · rintro ⟨y,hy,h⟩
      refine ⟨y i, (ih _).mpr ⟨y,?_,h⟩⟩
      intro j hj
      by_cases he : j = i
      · subst j; simp
      rw [Function.update_of_ne he]
      exact hy j (by simp [he,hj])

def negateClause (c : Clause σ) : Family σ :=
  insert ({c.2},1) (c.1.image fun p => (∅,p))

lemma negateClause_spec (x : σ → ℂ) (c : Clause σ) :
    TrueAt x (negateClause c) ↔ ¬Holds x c := by
  simp [TrueAt, Holds, negateClause]
  rw [imp_iff_not_or]
  push Not
  exact or_comm

def combine [Fintype ι] (w : ι → Clause σ) : Clause σ :=
  (univ.biUnion fun j => (w j).1, ∏ j, (w j).2)

lemma combine_spec [Fintype ι] (x : σ → ℂ) (w : ι → Clause σ) :
    Holds x (combine w) ↔ ∀ j, Holds x (w j) := by
  simp only [Holds, combine, mem_biUnion, mem_univ, true_and, map_prod, prod_ne_zero_iff]
  grind

local instance clauseDec (F : Family σ) : DecidableEq ↥F :=
  fun a b => decidable_of_iff (a.val = b.val) Subtype.ext_iff.symm

def negate (F : Family σ) : Family σ :=
  (Fintype.piFinset (fun c : ↥F => negateClause c.val)).image combine

lemma negate_spec (x : σ → ℂ) (F : Family σ) :
    TrueAt x (negate F) ↔ ¬TrueAt x F := by
  constructor
  · rintro ⟨d,hd,h⟩ ⟨c,hc,hc'⟩
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hd
    exact (negateClause_spec x c).mp
      ⟨w ⟨c,hc⟩,Fintype.mem_piFinset.mp hw ⟨c,hc⟩,(combine_spec x w).mp h _⟩ hc'
  · intro h
    have ht (c : ↥F) : TrueAt x (negateClause c.val) :=
      (negateClause_spec x c.val).mpr fun hc => h ⟨c.val,c.property,hc⟩
    unfold TrueAt at ht
    choose w hw hs using ht
    exact ⟨combine w,mem_image.mpr ⟨w,Fintype.mem_piFinset.mpr hw,rfl⟩,
      (combine_spec x w).mpr hs⟩

def hit (F : Family σ) : ℕ :=
  (F.filter fun c =>
    (∀ p ∈ c.1, MvPolynomial.constantCoeff p = 0) ∧ MvPolynomial.constantCoeff c.2 ≠ 0).card

omit [DecidableEq σ] in
lemma hit_spec (F : Family σ) : 0 < hit F ↔ TrueAt (fun _ => 0) F := by
  simp [hit, card_pos, Finset.Nonempty, TrueAt, Holds]

end CubeFormula
end

/- Relating ordinary holor rank to the cubic coordinate parametrization.
The decomposition lemmas in the merged generic-rank proof
Arxiv.0805.3777.isGenericRank_cube.R1.H1 provide useful background.
-/

noncomputable section
namespace CubeFormula
open Finset

abbrev Cell (n : ℕ) := Fin n × Fin n × Fin n
abbrev Factor (n : ℕ) := Fin 3 → Fin n → ℂ
abbrev Tensor (n : ℕ) := Holor ℂ [n,n,n]

variable {n r : ℕ}

def index (v : Cell n) : HolorIndex [n,n,n] :=
  ⟨[v.1.val,v.2.1.val,v.2.2.val],
    .cons v.1.isLt (.cons v.2.1.isLt (.cons v.2.2.isLt .nil))⟩

def front {m : ℕ} {ds : List ℕ} (v : HolorIndex (m :: ds)) : Fin m × HolorIndex ds := by
  obtain ⟨l,h⟩ := v
  cases l with
  | nil => exact False.elim (by cases h)
  | cons i is =>
    have hi : i < m ∧ List.Forall₂ (· < ·) is ds := by
      cases h with | cons h1 h2 => exact ⟨h1,h2⟩
    exact (⟨i,hi.1⟩,⟨is,hi.2⟩)

def cell (v : HolorIndex [n,n,n]) : Cell n :=
  ((front v).1, (front (front v).2).1, (front (front (front v).2).2).1)

lemma cell_index (v : Cell n) : cell (index v) = v := rfl

lemma index_cell (v : HolorIndex [n,n,n]) : index (cell v) = v := by
  obtain ⟨_,h⟩ := v
  cases h with | cons _ h =>
    cases h with | cons _ h =>
      cases h with | cons _ h =>
        cases h
        rfl

def vec (x : Fin n → ℂ) : Holor ℂ [n] := fun v => x (front v).1

def single (a : Factor n) : Tensor n :=
  Holor.mul (vec (a 0)) (Holor.mul (vec (a 1))
    (Holor.mul (vec (a 2)) (fun _ : HolorIndex [] => (1 : ℂ))))

def weight (a : Factor n) (v : Cell n) := a 0 v.1 * (a 1 v.2.1 * a 2 v.2.2)

lemma single_apply (a : Factor n) (v : Cell n) : single a (index v) = weight a v := by
  change a 0 v.1 * (a 1 v.2.1 * (a 2 v.2.2 * 1)) = _
  rw [mul_one]
  rfl

lemma simple (a : Factor n) : Holor.CPRankMax1 (single a) :=
  .cons _ _ (.cons _ _ (.cons _ _ (.nil _)))

lemma get_factor {T : Tensor n} (h : Holor.CPRankMax1 T) : ∃ a : Factor n, single a = T := by
  cases h with
  | cons u t ht =>
    cases ht with
    | cons v s hs =>
      cases hs with
      | cons w z _ =>
        let read (x : Holor ℂ [n]) (i : Fin n) := x ⟨[i.val],.cons i.isLt .nil⟩
        let a : Factor n := ![read u, read v, fun i => read w i * z ⟨[],.nil⟩]
        refine ⟨a, ?_⟩
        funext b
        rw [← index_cell b, single_apply]
        rfl

lemma sum_at {ι : Type} [Fintype ι] (a : ι → Factor n) (v : Cell n) :
    (∑ t, single (a t)) (index v) = ∑ t, weight (a t) v := by
  refine (Finset.sum_apply (index v) univ
    (fun t => (single (a t) : HolorIndex [n,n,n] → ℂ))).trans ?_
  exact sum_congr rfl fun i _ => single_apply _ _

lemma rank_sum {ι : Type} [Fintype ι] (a : ι → Factor n) :
    (∑ t, single (a t)).cprank ≤ Fintype.card ι := by
  classical
  apply Nat.find_min' (p := fun k => Holor.CPRankMax k (∑ t, single (a t)))
  simpa using Holor.cprankMax_sum (n := 1) univ (fun t => single (a t))
    (fun t _ => Holor.cprankMax_1 (simple _))

lemma decompose {T : Tensor n} (h : Holor.CPRankMax r T) :
    ∃ a : Fin r → Factor n, ∑ t, single (a t) = T := by
  induction r generalizing T with
  | zero => cases h; exact ⟨Fin.elim0, by simp⟩
  | succ r ih =>
    cases h with
    | succ _ U V hu hv =>
      obtain ⟨a,rfl⟩ := get_factor hu
      obtain ⟨b,rfl⟩ := ih hv
      exact ⟨Fin.cons a b, by simp [Fin.sum_univ_succ]⟩

lemma rank_iff (T : Tensor n) (r : ℕ) :
    T.cprank ≤ r ↔ ∃ a : Fin r → Factor n, ∀ v, T (index v) = ∑ t, weight (a t) v := by
  classical
  constructor
  · intro h
    have hmin : Holor.CPRankMax T.cprank T := Nat.find_spec
      (p := fun k => Holor.CPRankMax k T) ⟨_,Holor.cprankMax_upper_bound T⟩
    have hz : Holor.CPRankMax1 (0 : Tensor n) := by
      have h0 : single (0 : Factor n) = 0 := by
        funext v
        rw [← index_cell v, single_apply]
        simp [weight]
        rfl
      exact h0 ▸ simple _
    have hr : Holor.CPRankMax r T := by
      induction r,h using Nat.le_induction with
      | base => exact hmin
      | succ k _ ih => simpa using Holor.CPRankMax.succ k 0 T hz ih
    obtain ⟨a,ha⟩ := decompose hr
    exact ⟨a,fun v => by rw [← ha, sum_at]⟩
  · rintro ⟨a,ha⟩
    have he : T = ∑ t, single (a t) := by
      funext v
      rw [← index_cell v, sum_at, ha]
    rw [he]
    simpa using rank_sum a

theorem square_cap (T : Tensor n) : T.cprank ≤ n*n := by
  let a (p : Fin n × Fin n) : Factor n :=
    ![fun i => if p.1 = i then 1 else 0, fun j => if p.2 = j then 1 else 0,
      fun k => T (index (p.1,p.2,k))]
  have he : T = ∑ p, single (a p) := by
    funext u
    rw [← index_cell u, sum_at, Fintype.sum_prod_type]
    generalize cell u = v
    obtain ⟨i,j,k⟩ := v
    simp [weight, a, ite_mul]
  rw [he]
  simpa using rank_sum a

end CubeFormula
end

/- Apply the two projection blocks and count the failed rank thresholds. -/

noncomputable section
namespace CubeFormula
open Finset MvPolynomial

abbrev Idx (n r : ℕ) := Cell n ⊕ (Fin r × Fin 3 × Fin n)
variable {n r : ℕ}

def tensorVars (n r : ℕ) : List (Idx n r) :=
  (List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j =>
    (List.finRange n).map fun k => .inl (i,j,k)

def factorVars (n r : ℕ) : List (Idx n r) :=
  (List.finRange r).flatMap fun t => (List.finRange 3).flatMap fun q =>
    (List.finRange n).map fun j => .inr (t,q,j)

def equation (n r : ℕ) (v : Cell n) : Poly (Idx n r) :=
  X (.inl v) - ∑ t : Fin r,
    X (.inr (t,0,v.1)) * (X (.inr (t,1,v.2.1)) * X (.inr (t,2,v.2.2)))

def system {σ θ : Type} [DecidableEq σ] [Fintype θ] (E : θ → Poly σ) : Family σ :=
  {(univ.image E,1)}

def graph (n r : ℕ) : Family (Idx n r) := system (equation n r)

def test (n r : ℕ) : ℕ :=
  hit (eliminate (tensorVars n r) (negate (eliminate (factorVars n r) (graph n r))))

def value (n : ℕ) : ℕ := ((range (n*n)).filter fun r => 0 < test n r).card

def entries (x : Idx n r → ℂ) : Tensor n := fun i => x (.inl (cell i))

def read (x : Idx n r → ℂ) (t : Fin r) : Factor n := fun q j => x (.inr (t,q,j))

lemma graph_spec (x : Idx n r → ℂ) :
    TrueAt x (graph n r) ↔ ∀ v, x (.inl v) = ∑ t, weight (read x t) v := by
  simp only [TrueAt, graph, system, Finset.mem_singleton, exists_eq_left, Holds, Finset.forall_mem_image]
  simp [equation, weight, read, sub_eq_zero]

lemma first_block (x : Idx n r → ℂ) :
    TrueAt x (eliminate (factorVars n r) (graph n r)) ↔ (entries x).cprank ≤ r := by
  rw [eliminate_spec, rank_iff]
  constructor
  · rintro ⟨y,hy,h⟩
    refine ⟨read y, fun v => ?_⟩
    rw [entries, cell_index, ← hy (.inl v) (by simp [factorVars])]
    exact (graph_spec y).mp h v
  · rintro ⟨a,ha⟩
    let y : Idx n r → ℂ := Sum.elim (fun v => x (.inl v)) (fun p => a p.1 p.2.1 p.2.2)
    refine ⟨y, ?_, (graph_spec y).mpr ?_⟩
    · rintro (v|⟨t,q,j⟩) hj
      · rfl
      · simp [factorVars] at hj
    · intro v
      change x (.inl v) = ∑ t, weight (a t) v
      simpa only [entries,cell_index] using ha v

lemma test_spec (n r : ℕ) : 0 < test n r ↔ ∃ T : Tensor n, r < T.cprank := by
  rw [test, hit_spec, eliminate_spec]
  constructor
  · rintro ⟨x,_,h⟩
    exact ⟨entries x,lt_of_not_ge fun hle => (negate_spec x _).mp h ((first_block x).mpr hle)⟩
  · rintro ⟨T,hT⟩
    let x : Idx n r → ℂ := Sum.elim (fun v => T (index v)) (fun _ => 0)
    have he : entries x = T := by
      funext i
      change T (index (cell i)) = T i
      rw [index_cell]
    refine ⟨x, ?_, (negate_spec x _).mpr ?_⟩
    · rintro (⟨i,j,k⟩|p) hj
      · simp [tensorVars] at hj
      · rfl
    · rw [first_block,he]
      exact hT.not_ge

theorem value_spec (n : ℕ) : Arxiv.«0805.3777».IsMaxRank [n,n,n] (value n) := by
  let S := Set.range fun T : Tensor n => T.cprank
  have hn : S.Nonempty := ⟨_, (0 : Tensor n), rfl⟩
  have hb : BddAbove S := by
    refine ⟨n*n,?_⟩
    rintro _ ⟨T,rfl⟩
    exact square_cap T
  obtain ⟨T,hT⟩ := Nat.sSup_mem hn hb
  have hu (U : Tensor n) : U.cprank ≤ T.cprank := by
    change T.cprank = sSup S at hT
    rw [hT]
    exact le_csSup hb (show U.cprank ∈ S from ⟨U,rfl⟩)
  have he : ((range (n*n)).filter fun r => 0 < test n r) = range T.cprank := by
    ext i
    rw [mem_filter,mem_range,mem_range,test_spec]
    constructor
    · rintro ⟨_,U,h⟩
      exact h.trans_le (hu U)
    · intro h
      exact ⟨h.trans_le (square_cap T),T,h⟩
  rw [value, he, card_range]
  refine ⟨⟨T,rfl⟩,?_⟩
  rintro _ ⟨U,rfl⟩
  exact hu U

end CubeFormula
end

noncomputable def OMA.answer : ℕ → ℕ := CubeFormula.value

theorem OMA.solution : Arxiv.«0805.3777».isMaxRank_cube.answer = OMA.answer →
    type_of% @Arxiv.«0805.3777».isMaxRank_cube := by
  intro h
  rw [h]
  intro n _
  exact CubeFormula.value_spec n

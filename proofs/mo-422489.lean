import OMAStatements.S_mo_422489

/-! Proof of mo-422489 (partial sums of the unitary Weingarten function over Young subgroups).

The Gram matrix is left multiplication by the central element theta = sum d^cyc(g) g of Q[S_k].
For each partition, a Young symmetrizer c = a b gives a central idempotent E = H^-2 sum_h h c h^-1;
distinct shapes are orthogonal (dominance lemma), the E sum to 1 (dimension of the centre),
theta E = C(d) E with C(d) = trace of c on words = prod (d + content), and the hook product H
is the scalar of c^2 = H c (comparison of leading coefficients with the hook-content formula).
The pseudo-inverse is W = L(y), y = sum C^-1 E over C != 0, and the block sums are traces of c
on words of fixed letter counts, i.e. hook-weighted Kostka numbers. -/

namespace OMA.P_mo_422489

open OMA.S_mo_422489 Finset
open scoped BigOperators

abbrev G (k : ℕ) := Equiv.Perm (Fin k)
abbrev A (k : ℕ) := MonoidAlgebra ℚ (G k)

variable {k : ℕ}

theorem perm_apply_inv_self {α : Type*} (σ : Equiv.Perm α) (x : α) : σ (σ⁻¹ x) = x :=
  σ.apply_symm_apply x

theorem perm_inv_apply_self {α : Type*} (σ : Equiv.Perm α) (x : α) : σ⁻¹ (σ x) = x :=
  σ.symm_apply_apply x

theorem coeff_single' (a a' : G k) (b : ℚ) :
    (MonoidAlgebra.single a b : A k).coeff a' = if a = a' then b else 0 :=
  Finsupp.single_apply

theorem ext' {x y : A k} (h : ∀ g, x.coeff g = y.coeff g) : x = y :=
  MonoidAlgebra.ext (Finsupp.ext h)

theorem coeff_mul_sum (x y : A k) (g : G k) :
    (x * y).coeff g = ∑ h : G k, x.coeff h * y.coeff (h⁻¹ * g) := by
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype]
  intro h; simp

theorem coeff_add' (x y : A k) (g : G k) : (x + y).coeff g = x.coeff g + y.coeff g := rfl

theorem coeff_smul' (c : ℚ) (x : A k) (g : G k) : (c • x).coeff g = c * x.coeff g := rfl

theorem coeff_sub' (x y : A k) (g : G k) : (x - y).coeff g = x.coeff g - y.coeff g := by
  have h : x - y = x + (-1 : ℚ) • y := by rw [neg_one_smul, sub_eq_add_neg]
  rw [h, coeff_add', coeff_smul']; ring

theorem coeff_zero' (g : G k) : (0 : A k).coeff g = 0 := rfl

theorem coeff_finsum {ι : Type*} (s : Finset ι) (f : ι → A k) (g : G k) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_zero']
  | insert a s ha ih => rw [Finset.sum_insert ha, coeff_add', ih, Finset.sum_insert ha]

theorem coeff_one' (g : G k) : (1 : A k).coeff g = if g = 1 then 1 else 0 := by
  rw [MonoidAlgebra.one_def, coeff_single']
  by_cases h : g = 1 <;> simp [h, eq_comm]

/-- coefficient at the identity -/
def tau (x : A k) : ℚ := x.coeff 1

theorem tau_mul_comm (x y : A k) : tau (x * y) = tau (y * x) := by
  simp only [tau, coeff_mul_sum, mul_one]
  rw [← Equiv.sum_comp (Equiv.inv (G k))]
  apply Finset.sum_congr rfl
  intro h _
  simp [mul_comm]

/-! ### star involution -/

noncomputable def st (x : A k) : A k := ∑ g : G k, MonoidAlgebra.single g⁻¹ (x.coeff g)

theorem st_coeff (x : A k) (g : G k) : (st x).coeff g = x.coeff g⁻¹ := by
  unfold st
  rw [coeff_finsum]
  simp only [coeff_single']
  rw [Finset.sum_eq_single g⁻¹]
  · simp
  · intro h _ hne
    have : h⁻¹ ≠ g := fun heq => hne (by rw [← heq, inv_inv])
    simp [this]
  · intro h; exact False.elim (h (Finset.mem_univ _))

theorem st_st (x : A k) : st (st x) = x := ext' fun g => by simp [st_coeff]

theorem st_add (x y : A k) : st (x + y) = st x + st y :=
  ext' fun g => by simp [st_coeff, coeff_add']

theorem st_smul (c : ℚ) (x : A k) : st (c • x) = c • st x :=
  ext' fun g => by simp [st_coeff, coeff_smul']

theorem st_mul (x y : A k) : st (x * y) = st y * st x := by
  apply ext'
  intro g
  rw [st_coeff, coeff_mul_sum, coeff_mul_sum]
  simp only [st_coeff]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft g)]
  apply Finset.sum_congr rfl
  intro u _
  simp only [Equiv.coe_mulLeft]
  rw [mul_comm]
  congr 2 <;> group

theorem st_one : st (1 : A k) = 1 := ext' fun g => by
  rw [st_coeff, coeff_one', coeff_one']
  simp [inv_eq_one]

theorem st_finsum {ι : Type*} (s : Finset ι) (f : ι → A k) :
    st (∑ i ∈ s, f i) = ∑ i ∈ s, st (f i) := ext' fun g => by
  rw [st_coeff, coeff_finsum, coeff_finsum]
  simp [st_coeff]

theorem st_single (g : G k) (c : ℚ) :
    st (MonoidAlgebra.single g c : A k) = MonoidAlgebra.single g⁻¹ c := ext' fun h => by
  rw [st_coeff, coeff_single', coeff_single']
  by_cases hgh : g = h⁻¹
  · subst hgh; simp
  · have : g⁻¹ ≠ h := fun heq => hgh (by rw [← heq, inv_inv])
    simp [hgh, this]

theorem tau_st_mul_self (x : A k) : tau (st x * x) = ∑ g : G k, x.coeff g * x.coeff g := by
  simp only [tau, coeff_mul_sum, st_coeff, mul_one]
  rw [← Equiv.sum_comp (Equiv.inv (G k))]
  apply Finset.sum_congr rfl
  intro h _
  simp

theorem eq_zero_of_st_mul_self {x : A k} (h : st x * x = 0) : x = 0 := by
  have h0 := tau_st_mul_self x
  rw [h] at h0
  simp only [tau, coeff_zero'] at h0
  have hterm : ∀ g ∈ (Finset.univ : Finset (G k)), x.coeff g * x.coeff g = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun g _ => mul_self_nonneg (x.coeff g)).mp h0.symm
  exact ext' fun g => by rw [coeff_zero']; exact mul_self_eq_zero.mp (hterm g (Finset.mem_univ g))

theorem st_eq_zero {x : A k} (h : st x = 0) : x = 0 := by
  rw [← st_st x, h]; exact ext' fun g => by simp [st_coeff, coeff_zero']

/-! ### class functions -/

def IsCls (z : A k) : Prop := ∀ h g : G k, z.coeff (h⁻¹ * g * h) = z.coeff g

theorem IsCls.comm {z : A k} (hz : IsCls z) (x : A k) : z * x = x * z := by
  apply ext'
  intro g
  rw [coeff_mul_sum, coeff_mul_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft g)]
  rw [← Equiv.sum_comp (Equiv.inv (G k))]
  apply Finset.sum_congr rfl
  intro h _
  simp only [Equiv.coe_mulLeft, Equiv.inv_apply, mul_inv_rev, inv_inv]
  rw [mul_comm]
  congr 1
  · congr 1; group
  · have := hz h (g * h⁻¹)
    rw [← this]; congr 1; group

theorem IsCls.add {z w : A k} (hz : IsCls z) (hw : IsCls w) : IsCls (z + w) := by
  intro h g; simp [coeff_add', hz h g, hw h g]

theorem IsCls.smul {z : A k} (c : ℚ) (hz : IsCls z) : IsCls (c • z) := by
  intro h g; simp [coeff_smul', hz h g]

theorem IsCls.finsum {ι : Type*} (s : Finset ι) (f : ι → A k) (hf : ∀ i ∈ s, IsCls (f i)) :
    IsCls (∑ i ∈ s, f i) := by
  intro h g
  rw [coeff_finsum, coeff_finsum]
  exact Finset.sum_congr rfl fun i hi => hf i hi h g

theorem isCls_one : IsCls (1 : A k) := by
  intro h g
  rw [coeff_one', coeff_one']
  have : h⁻¹ * g * h = 1 ↔ g = 1 := by
    constructor
    · intro e
      have : g = h * 1 * h⁻¹ := by rw [← e]; group
      simpa using this
    · rintro rfl; group
  simp [this]

theorem IsCls.sub {z w : A k} (hz : IsCls z) (hw : IsCls w) : IsCls (z - w) := by
  intro h g; simp [coeff_sub', hz h g, hw h g]

theorem IsCls.mul {z w : A k} (hz : IsCls z) (hw : IsCls w) : IsCls (z * w) := by
  intro h g
  rw [coeff_mul_sum, coeff_mul_sum]
  rw [← Equiv.sum_comp (MulAut.conj h⁻¹).toEquiv]
  apply Finset.sum_congr rfl
  intro v _
  simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply, inv_inv]
  rw [hz h v]
  congr 1
  rw [← hw h (v⁻¹ * g)]
  congr 1
  group

/-- conjugation average -/
noncomputable def cav (x : A k) : A k :=
  ∑ h : G k, MonoidAlgebra.single h 1 * x * MonoidAlgebra.single h⁻¹ 1

theorem cav_term_coeff (x : A k) (h g : G k) :
    (MonoidAlgebra.single h (1 : ℚ) * x * MonoidAlgebra.single h⁻¹ 1).coeff g =
      x.coeff (h⁻¹ * g * h) := by
  rw [MonoidAlgebra.coeff_mul_single_apply, MonoidAlgebra.coeff_single_mul_apply]
  simp [mul_assoc]

theorem cav_coeff (x : A k) (g : G k) : (cav x).coeff g = ∑ h : G k, x.coeff (h⁻¹ * g * h) := by
  unfold cav
  rw [coeff_finsum]
  exact Finset.sum_congr rfl fun h _ => cav_term_coeff x h g

theorem isCls_cav (x : A k) : IsCls (cav x) := by
  intro u g
  rw [cav_coeff, cav_coeff]
  rw [← Equiv.sum_comp (Equiv.mulLeft u⁻¹)]
  apply Finset.sum_congr rfl
  intro h _
  simp only [Equiv.coe_mulLeft]
  congr 1; group

theorem cav_add (x y : A k) : cav (x + y) = cav x + cav y := ext' fun g => by
  simp [cav_coeff, coeff_add', Finset.sum_add_distrib]

theorem cav_smul (c : ℚ) (x : A k) : cav (c • x) = c • cav x := ext' fun g => by
  simp [cav_coeff, coeff_smul', Finset.mul_sum]

theorem cav_mul_left_of_isCls {z : A k} (hz : IsCls z) (x : A k) : z * cav x = cav (z * x) := by
  unfold cav
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [← mul_assoc, ← mul_assoc, hz.comm, mul_assoc (MonoidAlgebra.single h 1) z x]

theorem tau_cav (x : A k) : tau (cav x) = (Fintype.card (G k) : ℚ) * tau x := by
  simp only [tau, cav_coeff]
  have : ∀ h : G k, h⁻¹ * 1 * h = 1 := fun h => by group
  simp [this]

theorem tau_cav_mul (x y : A k) :
    tau (cav x * y) = ∑ h : G k, tau (x * (MonoidAlgebra.single h⁻¹ 1 * y *
      MonoidAlgebra.single h 1)) := by
  unfold cav
  rw [Finset.sum_mul, tau, coeff_finsum]
  apply Finset.sum_congr rfl
  intro h _
  have e : MonoidAlgebra.single h (1 : ℚ) * x * MonoidAlgebra.single h⁻¹ 1 * y =
      MonoidAlgebra.single h 1 * (x * (MonoidAlgebra.single h⁻¹ 1 * y * MonoidAlgebra.single h 1)) *
        MonoidAlgebra.single h⁻¹ 1 := by
    simp only [mul_assoc, MonoidAlgebra.single_mul_single, mul_inv_cancel, one_mul,
      MonoidAlgebra.one_def.symm, mul_one]
  rw [e, cav_term_coeff]
  simp [tau]

/-! ### the left regular matrix -/

def Lm (x : A k) : Matrix (G k) (G k) ℚ := Matrix.of fun σ τ => x.coeff (σ * τ⁻¹)

theorem Lm_mul (x y : A k) : Lm (x * y) = Lm x * Lm y := by
  ext σ ρ
  simp only [Lm, Matrix.of_apply, Matrix.mul_apply, coeff_mul_sum]
  rw [← Equiv.sum_comp ((Equiv.inv (G k)).trans (Equiv.mulLeft σ))]
  apply Finset.sum_congr rfl
  intro τ _
  simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft, mul_inv_rev, inv_inv]
  congr 2 <;> group

theorem Lm_st (x : A k) : Lm (st x) = (Lm x).transpose := by
  ext σ τ
  simp [Lm, st_coeff]

/-! ### Moore-Penrose inverse from an orthogonal idempotent decomposition -/

section Penrose

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem comb_mul (E : ι → A k) (hE : ∀ i j, E i * E j = if i = j then E i else 0)
    (f g : ι → ℚ) :
    (∑ i, f i • E i) * (∑ i, g i • E i) = ∑ i, (f i * g i) • E i := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  rw [Finset.sum_eq_single i]
  · rw [smul_mul_smul_comm, hE i i, if_pos rfl]
  · intro j _ hji
    rw [smul_mul_smul_comm, hE i j, if_neg (Ne.symm hji), smul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem penrose (E : ι → A k) (hE : ∀ i j, E i * E j = if i = j then E i else 0)
    (hst : ∀ i, st (E i) = E i) (C : ι → ℚ) :
    let θ := ∑ i, C i • E i
    let y := ∑ i, (if C i = 0 then 0 else (C i)⁻¹) • E i
    θ * y * θ = θ ∧ y * θ * y = y ∧ st (θ * y) = θ * y ∧ st (y * θ) = y * θ := by
  intro θ y
  have h1 : θ * y = ∑ i, (C i * (if C i = 0 then 0 else (C i)⁻¹)) • E i := comb_mul E hE _ _
  have h2 : y * θ = ∑ i, ((if C i = 0 then 0 else (C i)⁻¹) * C i) • E i := comb_mul E hE _ _
  have hst' : ∀ f : ι → ℚ, st (∑ i, f i • E i) = ∑ i, f i • E i := by
    intro f
    rw [st_finsum]
    exact Finset.sum_congr rfl fun i _ => by rw [st_smul, hst]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, comb_mul E hE]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    by_cases hc : C i = 0 <;> simp [hc]
  · rw [h2, comb_mul E hE]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    by_cases hc : C i = 0 <;> simp [hc]
  · rw [h1, hst']
  · rw [h2, hst']

end Penrose

end OMA.P_mo_422489

namespace OMA.P_mo_422489

/-! Young symmetrizer basics. Definitions and Sections 1-3 below are copied (adapted: private removed, namespace) from the accepted proof of mo-194075 (lefttosolve, proofs/mo-194075.lean, OMA.P_mo_194075).
Credit: the authors of the accepted proof of mo-194075 on lefttosolve. -/

open scoped Classical

structure YoungTableau (n : ℕ) where
  numRows : ℕ
  rowLen : Fin numRows → ℕ
  antitone : Antitone rowLen
  toEquiv : {p : Fin numRows × ℕ // p.2 < rowLen p.1} ≃ Fin n

/-- The row index of `x : Fin n` in the Young tableau `T`. -/
def rowOf {n : ℕ} (T : YoungTableau n) (x : Fin n) : Fin T.numRows :=
  (T.toEquiv.symm x).1.1

/-- The column index of `x : Fin n` in the Young tableau `T`. -/
def colOf {n : ℕ} (T : YoungTableau n) (x : Fin n) : ℕ :=
  (T.toEquiv.symm x).1.2

/-- The row Young subgroup `R_T ≤ S_n` preserving the row of every element. -/
def rowSubgroup {n : ℕ} (T : YoungTableau n) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {g | ∀ x : Fin n, rowOf T (g x) = rowOf T x}
  mul_mem' := fun {g h} hg hh x => by
    change rowOf T (g (h x)) = rowOf T x
    exact (hg (h x)).trans (hh x)
  one_mem' := fun _ => rfl
  inv_mem' := fun {g} hg x => by
    have h := hg (g⁻¹ x)
    simpa using h.symm

/-- The column Young subgroup `C_T ≤ S_n` preserving the column of every element. -/
def colSubgroup {n : ℕ} (T : YoungTableau n) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {g | ∀ x : Fin n, colOf T (g x) = colOf T x}
  mul_mem' := fun {g h} hg hh x => by
    change colOf T (g (h x)) = colOf T x
    exact (hg (h x)).trans (hh x)
  one_mem' := fun _ => rfl
  inv_mem' := fun {g} hg x => by
    have h := hg (g⁻¹ x)
    simpa using h.symm

/-- The row symmetrizer `a_T = ∑_{p ∈ R_T} p` in `ℚ[S_n]`. -/
noncomputable def rowSymm {n : ℕ} (T : YoungTableau n) :
    MonoidAlgebra ℚ (Equiv.Perm (Fin n)) :=
  letI := Classical.decPred (fun g : Equiv.Perm (Fin n) => g ∈ rowSubgroup T)
  ∑ p ∈ Finset.univ.filter (fun g : Equiv.Perm (Fin n) => g ∈ rowSubgroup T),
    MonoidAlgebra.single p (1 : ℚ)

/-- The column antisymmetrizer `b_T = ∑_{q ∈ C_T} sgn(q) q` in `ℚ[S_n]`. -/
noncomputable def colAntiSymm {n : ℕ} (T : YoungTableau n) :
    MonoidAlgebra ℚ (Equiv.Perm (Fin n)) :=
  letI := Classical.decPred (fun g : Equiv.Perm (Fin n) => g ∈ colSubgroup T)
  ∑ q ∈ Finset.univ.filter (fun g : Equiv.Perm (Fin n) => g ∈ colSubgroup T),
    MonoidAlgebra.single q (Equiv.Perm.sign q : ℚ)

/-- The permutation module `M^λ = ℚ[S_n] a_T ≃ Ind_{1_{R_T}}^{S_n}`. -/

noncomputable def rowFinset {n : ℕ} (T : YoungTableau n) : Finset (G n) :=
  Finset.univ.filter (fun g : G n => g ∈ rowSubgroup T)

noncomputable def colFinset {n : ℕ} (T : YoungTableau n) : Finset (G n) :=
  Finset.univ.filter (fun g : G n => g ∈ colSubgroup T)

lemma mem_rowFinset {n : ℕ} (T : YoungTableau n) {g : G n} :
    g ∈ rowFinset T ↔ g ∈ rowSubgroup T := by
  simp [rowFinset]

lemma mem_colFinset {n : ℕ} (T : YoungTableau n) {g : G n} :
    g ∈ colFinset T ↔ g ∈ colSubgroup T := by
  simp [colFinset]

lemma rowSymm_eq {n : ℕ} (T : YoungTableau n) :
    rowSymm T = ∑ p ∈ rowFinset T, MonoidAlgebra.single p (1 : ℚ) := by
  unfold rowSymm rowFinset
  congr 1

lemma colAntiSymm_eq {n : ℕ} (T : YoungTableau n) :
    colAntiSymm T = ∑ q ∈ colFinset T, MonoidAlgebra.single q (Equiv.Perm.sign q : ℚ) := by
  unfold colAntiSymm colFinset
  congr 1

lemma single_coeff {n : ℕ} (a a' : G n) (b : ℚ) :
    (MonoidAlgebra.single a b).coeff a' = if a = a' then b else 0 :=
  Finsupp.single_apply

lemma sum_single_coeff {n : ℕ} (x : A n) :
    x = ∑ g : G n, MonoidAlgebra.single g (x.coeff g) := by
  apply MonoidAlgebra.coeff_injective
  ext h
  rw [MonoidAlgebra.coeff_sum]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, single_coeff]
  rw [Finset.sum_eq_single h]
  · simp
  · intro g _ hgh; simp [hgh]
  · intro hh; exact False.elim (hh (Finset.mem_univ h))

/-! ### Section 1: Basic identities for `rowSymm`, `colAntiSymm`, and `youngSymm` -/

lemma single_mul_rowSymm {n : ℕ} (T : YoungTableau n) {p : G n} (hp : p ∈ rowSubgroup T) :
    MonoidAlgebra.single p (1 : ℚ) * rowSymm T = rowSymm T := by
  rw [rowSymm_eq, Finset.mul_sum]
  simp_rw [MonoidAlgebra.single_mul_single, one_mul]
  refine Finset.sum_bij (fun r _ => p * r) ?_ ?_ ?_ ?_
  · intro r hr
    exact (mem_rowFinset T).mpr ((rowSubgroup T).mul_mem hp ((mem_rowFinset T).mp hr))
  · intro r₁ _ r₂ _ h
    exact mul_left_cancel h
  · intro r hr
    refine ⟨p⁻¹ * r, (mem_rowFinset T).mpr ((rowSubgroup T).mul_mem ((rowSubgroup T).inv_mem hp)
      ((mem_rowFinset T).mp hr)), by simp⟩
  · intro _ _; rfl

lemma rowSymm_mul_single {n : ℕ} (T : YoungTableau n) {p : G n} (hp : p ∈ rowSubgroup T) :
    rowSymm T * MonoidAlgebra.single p (1 : ℚ) = rowSymm T := by
  rw [rowSymm_eq, Finset.sum_mul]
  simp_rw [MonoidAlgebra.single_mul_single, one_mul]
  refine Finset.sum_bij (fun r _ => r * p) ?_ ?_ ?_ ?_
  · intro r hr
    exact (mem_rowFinset T).mpr ((rowSubgroup T).mul_mem ((mem_rowFinset T).mp hr) hp)
  · intro r₁ _ r₂ _ h
    exact mul_right_cancel h
  · intro r hr
    refine ⟨r * p⁻¹, (mem_rowFinset T).mpr ((rowSubgroup T).mul_mem ((mem_rowFinset T).mp hr)
      ((rowSubgroup T).inv_mem hp)), by simp⟩
  · intro _ _; rfl

lemma sign_mul_sign_self {n : ℕ} (q : G n) :
    ((Equiv.Perm.sign q : ℤ) : ℚ) * ((Equiv.Perm.sign q : ℤ) : ℚ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign q) with h | h <;> simp [h]

lemma single_mul_colAntiSymm {n : ℕ} (T : YoungTableau n) {q : G n} (hq : q ∈ colSubgroup T) :
    MonoidAlgebra.single q (1 : ℚ) * colAntiSymm T =
      ((Equiv.Perm.sign q : ℤ) : ℚ) • colAntiSymm T := by
  rw [colAntiSymm_eq, Finset.mul_sum, Finset.smul_sum]
  simp_rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.smul_single, smul_eq_mul]
  refine Finset.sum_bij (fun r _ => q * r) ?_ ?_ ?_ ?_
  · intro r hr
    exact (mem_colFinset T).mpr ((colSubgroup T).mul_mem hq ((mem_colFinset T).mp hr))
  · intro r₁ _ r₂ _ h
    exact mul_left_cancel h
  · intro r hr
    refine ⟨q⁻¹ * r, (mem_colFinset T).mpr ((colSubgroup T).mul_mem ((colSubgroup T).inv_mem hq)
      ((mem_colFinset T).mp hr)), by simp⟩
  · intro r _
    congr 1
    rw [map_mul, Units.val_mul, Int.cast_mul, ← mul_assoc, sign_mul_sign_self, one_mul]

lemma rowSymm_mul_rowSymm {n : ℕ} (T : YoungTableau n) :
    rowSymm T * rowSymm T = ((rowFinset T).card : ℚ) • rowSymm T := by
  conv_lhs => arg 1; rw [rowSymm_eq]
  rw [Finset.sum_mul]
  have hterm : ∀ p ∈ rowFinset T, MonoidAlgebra.single p (1 : ℚ) * rowSymm T = rowSymm T :=
    fun p hp => single_mul_rowSymm T ((mem_rowFinset T).mp hp)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ]

lemma rowFinset_card_pos {n : ℕ} (T : YoungTableau n) : 0 < (rowFinset T).card :=
  Finset.card_pos.mpr ⟨1, (mem_rowFinset T).mpr (rowSubgroup T).one_mem⟩

lemma eq_one_of_mem_row_and_col {n : ℕ} (T : YoungTableau n) {g : G n}
    (hr : g ∈ rowSubgroup T) (hc : g ∈ colSubgroup T) : g = 1 := by
  ext1 x
  apply T.toEquiv.symm.injective
  apply Subtype.ext
  exact Prod.ext (hr x) (hc x)

lemma youngSymm_coeff_one {n : ℕ} (T : YoungTableau n) :
    (rowSymm T * colAntiSymm T).coeff 1 = 1 := by
  rw [rowSymm_eq, colAntiSymm_eq, Finset.sum_mul]
  simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul]
  rw [MonoidAlgebra.coeff_sum]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, MonoidAlgebra.coeff_sum, single_coeff]
  rw [Finset.sum_eq_single (1 : G n)]
  · rw [Finset.sum_eq_single (1 : G n)]
    · simp
    · intro q _ hq1
      simp [hq1]
    · intro h1
      exact False.elim (h1 ((mem_colFinset T).mpr (colSubgroup T).one_mem))
  · intro p hp hp1
    refine Finset.sum_eq_zero fun q hq => ?_
    have hne : p * q ≠ 1 := by
      intro heq
      have hpq : p = q⁻¹ := eq_inv_of_mul_eq_one_left heq
      have hp_col : p ∈ colSubgroup T := hpq ▸ (colSubgroup T).inv_mem ((mem_colFinset T).mp hq)
      exact hp1 (eq_one_of_mem_row_and_col T ((mem_rowFinset T).mp hp) hp_col)
    simp [hne]
  · intro h1
    exact False.elim (h1 ((mem_rowFinset T).mpr (rowSubgroup T).one_mem))

lemma youngSymm_ne_zero {n : ℕ} (T : YoungTableau n) :
    rowSymm T * colAntiSymm T ≠ 0 := by
  intro h0
  have h1 := youngSymm_coeff_one T
  rw [h0, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
  norm_num at h1

/-! ### Section 2: Von Neumann / Young dichotomy lemma -/

lemma card_row_eq {n : ℕ} (T : YoungTableau n) (i : Fin T.numRows) :
    (Finset.univ.filter (fun x : Fin n => rowOf T x = i)).card = T.rowLen i := by
  let S := Finset.univ.filter (fun x : Fin n => rowOf T x = i)
  have hcard : S.card = (Finset.range (T.rowLen i)).card := by
    refine Finset.card_bij (fun x _ => colOf T x) ?_ ?_ ?_
    · intro x hx
      have hrow : rowOf T x = i := (Finset.mem_filter.mp hx).2
      rw [Finset.mem_range, ← hrow]
      exact (T.toEquiv.symm x).2
    · intro x₁ hx₁ x₂ hx₂ hcol
      have hr1 : rowOf T x₁ = i := (Finset.mem_filter.mp hx₁).2
      have hr2 : rowOf T x₂ = i := (Finset.mem_filter.mp hx₂).2
      apply T.toEquiv.symm.injective
      apply Subtype.ext
      exact Prod.ext (hr1.trans hr2.symm) hcol
    · intro j hj
      have hj' : j < T.rowLen i := Finset.mem_range.mp hj
      refine ⟨T.toEquiv ⟨(i, j), hj'⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [rowOf]⟩
      · simp [colOf]
  simpa using hcard

lemma young_dichotomy {n : ℕ} (T : YoungTableau n) (g : G n) :
    (∃ p ∈ rowSubgroup T, ∃ q ∈ colSubgroup T, g = p * q) ∨
    (∃ x y : Fin n, x ≠ y ∧ rowOf T x = rowOf T y ∧ colOf T (g⁻¹ x) = colOf T (g⁻¹ y)) := by
  by_cases hcoll : ∃ x y : Fin n, x ≠ y ∧ rowOf T x = rowOf T y ∧ colOf T (g⁻¹ x) = colOf T (g⁻¹ y)
  · exact Or.inr hcoll
  · left
    push Not at hcoll
    have hinj : ∀ x y : Fin n, rowOf T x = rowOf T y → colOf T (g⁻¹ x) = colOf T (g⁻¹ y) → x = y := by
      intro x y hr hc
      by_contra hne
      exact hcoll x y hne hr hc
    let Row : Fin T.numRows → Finset (Fin n) :=
      fun i => Finset.univ.filter (fun x : Fin n => rowOf T x = i)
    have hrow_img : ∀ (k : ℕ) (hk : k < T.numRows),
        (Row ⟨k, hk⟩).image (fun x => colOf T (g⁻¹ x)) = Finset.range (T.rowLen ⟨k, hk⟩) := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk
        let i : Fin T.numRows := ⟨k, hk⟩
        have hsub : (Row i).image (fun x => colOf T (g⁻¹ x)) ⊆ Finset.range (T.rowLen i) := by
          intro c hc
          rw [Finset.mem_range]
          rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
          by_contra hge
          push Not at hge
          set c := colOf T (g⁻¹ x)
          let Col_c : Finset (Fin n) := Finset.univ.filter (fun y : Fin n => colOf T y = c)
          let R_lt : Finset (Fin T.numRows) :=
            Finset.univ.filter (fun r : Fin T.numRows => r < i ∧ c < T.rowLen r)
          have hcol_card : Col_c.card = R_lt.card := by
            refine Finset.card_bij (fun y _ => rowOf T y) ?_ ?_ ?_
            · intro y hy
              have hyc : colOf T y = c := (Finset.mem_filter.mp hy).2
              have hclt : c < T.rowLen (rowOf T y) := hyc ▸ (T.toEquiv.symm y).2
              have hrlt : rowOf T y < i := by
                by_contra hnot
                push Not at hnot
                have hanti : T.rowLen (rowOf T y) ≤ T.rowLen i := T.antitone hnot
                omega
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrlt, hclt⟩
            · intro y₁ hy₁ y₂ hy₂ hreq
              have hc1 : colOf T y₁ = c := (Finset.mem_filter.mp hy₁).2
              have hc2 : colOf T y₂ = c := (Finset.mem_filter.mp hy₂).2
              apply T.toEquiv.symm.injective
              apply Subtype.ext
              exact Prod.ext hreq (hc1.trans hc2.symm)
            · intro r hr
              have hclt : c < T.rowLen r := (Finset.mem_filter.mp hr).2.2
              refine ⟨T.toEquiv ⟨(r, c), hclt⟩, ?_, ?_⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [colOf]⟩
              · simp [rowOf]
          have hex_z : ∀ r ∈ R_lt, ∃ z ∈ Row r, colOf T (g⁻¹ z) = c := by
            intro r hr
            have hlt : r.1 < k := (Finset.mem_filter.mp hr).2.1
            have hclt : c < T.rowLen r := (Finset.mem_filter.mp hr).2.2
            have himg_r := ih r.1 hlt r.2
            have hmem : c ∈ (Row r).image (fun z => colOf T (g⁻¹ z)) := by
              rw [show r = ⟨r.1, r.2⟩ from rfl, himg_r]
              exact Finset.mem_range.mpr hclt
            exact Finset.mem_image.mp hmem
          let zOf : Fin T.numRows → Fin n := fun r =>
            if hr : r ∈ R_lt then Classical.choose (hex_z r hr) else x
          have hz_mem : ∀ r (hr : r ∈ R_lt), zOf r ∈ Row r ∧ colOf T (g⁻¹ (zOf r)) = c := by
            intro r hr
            simp only [zOf, dif_pos hr]
            exact Classical.choose_spec (hex_z r hr)
          let S_img : Finset (Fin n) := R_lt.image (fun r => g⁻¹ (zOf r))
          have hS_card : S_img.card = R_lt.card := by
            refine Finset.card_image_of_injOn fun r₁ hr₁ r₂ hr₂ heq => ?_
            have hz_eq : zOf r₁ = zOf r₂ := g⁻¹.injective heq
            have hr1 : rowOf T (zOf r₁) = r₁ := (Finset.mem_filter.mp (hz_mem r₁ hr₁).1).2
            have hr2 : rowOf T (zOf r₂) = r₂ := (Finset.mem_filter.mp (hz_mem r₂ hr₂).1).2
            rw [← hr1, ← hr2, hz_eq]
          have hnot_mem : g⁻¹ x ∉ S_img := by
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨r, hr, heq⟩
            have hxz : zOf r = x := g⁻¹.injective heq
            have hrx : rowOf T x = i := (Finset.mem_filter.mp hx).2
            have hrz : rowOf T (zOf r) = r := (Finset.mem_filter.mp (hz_mem r hr).1).2
            have hrlt : r < i := (Finset.mem_filter.mp hr).2.1
            rw [hxz, hrx] at hrz
            exact hrlt.ne' hrz
          have hS_sub : insert (g⁻¹ x) S_img ⊆ Col_c := by
            intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hyS
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
            · rcases Finset.mem_image.mp hyS with ⟨r, hr, rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hz_mem r hr).2⟩
          have hle := Finset.card_le_card hS_sub
          rw [Finset.card_insert_of_notMem hnot_mem, hS_card, ← hcol_card] at hle
          omega
        have hcard_eq : ((Row i).image (fun x => colOf T (g⁻¹ x))).card =
            (Finset.range (T.rowLen i)).card := by
          rw [Finset.card_image_of_injOn, Finset.card_range]
          · exact card_row_eq T i
          · intro x₁ hx₁ x₂ hx₂ hcol
            have hr1 : rowOf T x₁ = i := (Finset.mem_filter.mp hx₁).2
            have hr2 : rowOf T x₂ = i := (Finset.mem_filter.mp hx₂).2
            exact hinj x₁ x₂ (hr1.trans hr2.symm) hcol
        exact Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    have hex_p : ∀ x : Fin n, ∃ z : Fin n, rowOf T z = rowOf T x ∧ colOf T (g⁻¹ z) = colOf T x := by
      intro x
      have hcol_lt : colOf T x < T.rowLen (rowOf T x) := (T.toEquiv.symm x).2
      have himg := hrow_img (rowOf T x).1 (rowOf T x).2
      have hmem : colOf T x ∈ (Row (rowOf T x)).image (fun z => colOf T (g⁻¹ z)) := by
        rw [show rowOf T x = ⟨(rowOf T x).1, (rowOf T x).2⟩ from rfl, himg]
        exact Finset.mem_range.mpr hcol_lt
      rcases Finset.mem_image.mp hmem with ⟨z, hz, hzc⟩
      exact ⟨z, (Finset.mem_filter.mp hz).2, hzc⟩
    choose pFun hp_row hp_col using hex_p
    have hp_inj : Function.Injective pFun := by
      intro x y hxy
      apply T.toEquiv.symm.injective
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · change rowOf T x = rowOf T y
        rw [← hp_row x, ← hp_row y, hxy]
      · change colOf T x = colOf T y
        rw [← hp_col x, ← hp_col y, hxy]
    let p : G n := Equiv.ofBijective pFun (Finite.injective_iff_bijective.mp hp_inj)
    have hp_mem : p ∈ rowSubgroup T := fun x => hp_row x
    let q : G n := p⁻¹ * g
    have hq_inv : q⁻¹ ∈ colSubgroup T := by
      intro x
      have hrew : q⁻¹ x = g⁻¹ (p x) := by simp [q]
      rw [hrew]
      exact hp_col x
    have hq_mem : q ∈ colSubgroup T := by
      simpa using (colSubgroup T).inv_mem hq_inv
    exact ⟨p, hp_mem, q, hq_mem, by simp [q]⟩

lemma rowSymm_mul_single_mul_colAntiSymm {n : ℕ} (T : YoungTableau n) (g : G n) :
    ∃ c : ℚ, rowSymm T * MonoidAlgebra.single g (1 : ℚ) * colAntiSymm T =
      c • (rowSymm T * colAntiSymm T) := by
  rcases young_dichotomy T g with ⟨p, hp, q, hq, rfl⟩ | ⟨x, y, hxy, hrow, hcol⟩
  · refine ⟨((Equiv.Perm.sign q : ℤ) : ℚ), ?_⟩
    have hsplit : MonoidAlgebra.single (p * q) (1 : ℚ) =
        MonoidAlgebra.single p (1 : ℚ) * MonoidAlgebra.single q (1 : ℚ) := by
      rw [MonoidAlgebra.single_mul_single, one_mul]
    rw [hsplit, ← mul_assoc, rowSymm_mul_single T hp, mul_assoc,
      single_mul_colAntiSymm T hq, mul_smul_comm]
  · refine ⟨0, ?_⟩
    rw [zero_smul]
    let t : G n := Equiv.swap x y
    let s : G n := Equiv.swap (g⁻¹ x) (g⁻¹ y)
    have ht_row : t ∈ rowSubgroup T := by
      intro z
      by_cases hzx : z = x
      · subst hzx; simp [t, hrow]
      · by_cases hzy : z = y
        · subst hzy; simp [t, hrow]
        · simp [t, Equiv.swap_apply_of_ne_of_ne hzx hzy]
    have hs_col : s ∈ colSubgroup T := by
      intro z
      by_cases hzx : z = g⁻¹ x
      · subst hzx; simp only [s, Equiv.swap_apply_left]; exact hcol.symm
      · by_cases hzy : z = g⁻¹ y
        · subst hzy; simp only [s, Equiv.swap_apply_right]; exact hcol
        · simp only [s, Equiv.swap_apply_of_ne_of_ne hzx hzy]
    have htg : t * g = g * s := by
      ext1 z
      change Equiv.swap x y (g z) = g (Equiv.swap (g⁻¹ x) (g⁻¹ y) z)
      by_cases h1 : z = g⁻¹ x
      · subst h1; simp
      · by_cases h2 : z = g⁻¹ y
        · subst h2; simp
        · have h1' : g z ≠ x := fun h => h1 (by simp [← h])
          have h2' : g z ≠ y := fun h => h2 (by simp [← h])
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2']
    have hs_sign : ((Equiv.Perm.sign s : ℤ) : ℚ) = -1 := by
      have hne : g⁻¹ x ≠ g⁻¹ y := fun h => hxy (g⁻¹.injective h)
      dsimp only [s]
      rw [Equiv.Perm.sign_swap hne]
      norm_num
    have hneg : rowSymm T * MonoidAlgebra.single g (1 : ℚ) * colAntiSymm T =
        -(rowSymm T * MonoidAlgebra.single g (1 : ℚ) * colAntiSymm T) := by
      have hgs : MonoidAlgebra.single (g * s) (1 : ℚ) =
          MonoidAlgebra.single g (1 : ℚ) * MonoidAlgebra.single s (1 : ℚ) := by
        rw [MonoidAlgebra.single_mul_single, one_mul]
      calc rowSymm T * MonoidAlgebra.single g (1 : ℚ) * colAntiSymm T
          = (rowSymm T * MonoidAlgebra.single t (1 : ℚ)) *
              MonoidAlgebra.single g (1 : ℚ) * colAntiSymm T := by
            rw [rowSymm_mul_single T ht_row]
        _ = rowSymm T * (MonoidAlgebra.single t (1 : ℚ) * MonoidAlgebra.single g (1 : ℚ)) *
              colAntiSymm T := by simp only [mul_assoc]
        _ = rowSymm T * MonoidAlgebra.single (t * g) (1 : ℚ) * colAntiSymm T := by
            rw [MonoidAlgebra.single_mul_single, one_mul]
        _ = rowSymm T * MonoidAlgebra.single (g * s) (1 : ℚ) * colAntiSymm T := by rw [htg]
        _ = rowSymm T * MonoidAlgebra.single g (1 : ℚ) *
              (MonoidAlgebra.single s (1 : ℚ) * colAntiSymm T) := by
            rw [hgs]; simp only [mul_assoc]
        _ = rowSymm T * MonoidAlgebra.single g (1 : ℚ) *
              ((-1 : ℚ) • colAntiSymm T) := by
            rw [single_mul_colAntiSymm T hs_col, hs_sign]
        _ = -(rowSymm T * MonoidAlgebra.single g (1 : ℚ) * colAntiSymm T) := by
            rw [mul_smul_comm, neg_one_smul]
    have h2 : (2 : ℚ) • (rowSymm T * MonoidAlgebra.single g (1 : ℚ) * colAntiSymm T) = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hneg
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

lemma rowSymm_mul_any_mul_colAntiSymm {n : ℕ} (T : YoungTableau n) (x : A n) :
    ∃ c : ℚ, rowSymm T * x * colAntiSymm T = c • (rowSymm T * colAntiSymm T) := by
  have hx : x = ∑ g : G n, (x.coeff g) • MonoidAlgebra.single g (1 : ℚ) := by
    conv_lhs => rw [sum_single_coeff x]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  choose coef hcoef using rowSymm_mul_single_mul_colAntiSymm T
  refine ⟨∑ g : G n, x.coeff g * coef g, ?_⟩
  conv_lhs => rw [hx]
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, hcoef g, smul_smul]

/-! ### Section 3: Nonzero idempotent `e_T` via trace -/

lemma youngSymm_sq_coeff_ne_zero {n : ℕ} (T : YoungTableau n) :
    ∃ κ : ℚ, κ ≠ 0 ∧ (rowSymm T * colAntiSymm T) * (rowSymm T * colAntiSymm T) =
      κ • (rowSymm T * colAntiSymm T) := by
  obtain ⟨κ, hκ⟩ := rowSymm_mul_any_mul_colAntiSymm T (colAntiSymm T * rowSymm T)
  have hsq : (rowSymm T * colAntiSymm T) * (rowSymm T * colAntiSymm T) =
      κ • (rowSymm T * colAntiSymm T) := by
    simpa only [mul_assoc] using hκ
  refine ⟨κ, ?_, hsq⟩
  intro hκ0
  rw [hκ0, zero_smul] at hsq
  let cT : A n := rowSymm T * colAntiSymm T
  let ρ : A n →ₗ[ℚ] A n :=
    { toFun := fun x => x * cT
      map_add' := fun x y => add_mul x y cT
      map_smul' := fun r x => by simp }
  have hnil : IsNilpotent ρ := by
    refine ⟨2, ?_⟩
    apply LinearMap.ext
    intro x
    change (x * cT) * cT = 0
    rw [mul_assoc, hsq, mul_zero]
  have htr0 : LinearMap.trace ℚ (A n) ρ = 0 :=
    (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  let b : Module.Basis (G n) ℚ (A n) := MonoidAlgebra.basis (G n) ℚ
  have htr_val : LinearMap.trace ℚ (A n) ρ = (Fintype.card (G n) : ℚ) := by
    rw [LinearMap.trace_eq_matrix_trace ℚ b ρ, Matrix.trace]
    have hdiag : ∀ g : G n, (LinearMap.toMatrix b b ρ) g g = 1 := by
      intro g
      rw [LinearMap.toMatrix_apply]
      have hbg : b g = MonoidAlgebra.single g (1 : ℚ) := rfl
      have hrepr : ∀ z : A n, b.repr z g = z.coeff g := fun _ => rfl
      rw [hrepr, hbg]
      change (MonoidAlgebra.single g (1 : ℚ) * cT).coeff g = 1
      rw [MonoidAlgebra.coeff_single_mul_apply, one_mul, inv_mul_cancel]
      exact youngSymm_coeff_one T
    simp only [Matrix.diag_apply, hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hcard_pos : (0 : ℚ) < (Fintype.card (G n) : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  linarith

/-! ### Section 4: Positive-definite involution and Maschke orthogonal complementation -/

end OMA.P_mo_422489

namespace OMA.P_mo_422489

open scoped Classical
open Finset

variable {n : ℕ}

/-! ### Vanishing of `a_T g b_U` across two tableaux (same argument as the dichotomy lemma) -/

theorem rowSymm_single_colAntiSymm_eq_zero (T U : YoungTableau n) (g : G n) (x y : Fin n)
    (hxy : x ≠ y) (hrow : rowOf T x = rowOf T y) (hcol : colOf U (g⁻¹ x) = colOf U (g⁻¹ y)) :
    rowSymm T * MonoidAlgebra.single g (1 : ℚ) * colAntiSymm U = 0 := by
  let t : G n := Equiv.swap x y
  let s : G n := Equiv.swap (g⁻¹ x) (g⁻¹ y)
  have ht_row : t ∈ rowSubgroup T := by
    intro z
    by_cases hzx : z = x
    · subst hzx; simp [t, hrow]
    · by_cases hzy : z = y
      · subst hzy; simp [t, hrow]
      · simp [t, Equiv.swap_apply_of_ne_of_ne hzx hzy]
  have hs_col : s ∈ colSubgroup U := by
    intro z
    by_cases hzx : z = g⁻¹ x
    · subst hzx; simp only [s, Equiv.swap_apply_left]; exact hcol.symm
    · by_cases hzy : z = g⁻¹ y
      · subst hzy; simp only [s, Equiv.swap_apply_right]; exact hcol
      · simp only [s, Equiv.swap_apply_of_ne_of_ne hzx hzy]
  have htg : t * g = g * s := by
    ext1 z
    change Equiv.swap x y (g z) = g (Equiv.swap (g⁻¹ x) (g⁻¹ y) z)
    by_cases h1 : z = g⁻¹ x
    · subst h1; simp
    · by_cases h2 : z = g⁻¹ y
      · subst h2; simp
      · have h1' : g z ≠ x := fun h => h1 (by simp [← h])
        have h2' : g z ≠ y := fun h => h2 (by simp [← h])
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2']
  have hs_sign : ((Equiv.Perm.sign s : ℤ) : ℚ) = -1 := by
    have hne : g⁻¹ x ≠ g⁻¹ y := fun h => hxy (g⁻¹.injective h)
    dsimp only [s]
    rw [Equiv.Perm.sign_swap hne]
    norm_num
  have hneg : rowSymm T * MonoidAlgebra.single g (1 : ℚ) * colAntiSymm U =
      -(rowSymm T * MonoidAlgebra.single g (1 : ℚ) * colAntiSymm U) := by
    have hgs : MonoidAlgebra.single (g * s) (1 : ℚ) =
        MonoidAlgebra.single g (1 : ℚ) * MonoidAlgebra.single s (1 : ℚ) := by
      rw [MonoidAlgebra.single_mul_single, one_mul]
    calc rowSymm T * MonoidAlgebra.single g (1 : ℚ) * colAntiSymm U
        = (rowSymm T * MonoidAlgebra.single t (1 : ℚ)) *
            MonoidAlgebra.single g (1 : ℚ) * colAntiSymm U := by
          rw [rowSymm_mul_single T ht_row]
      _ = rowSymm T * (MonoidAlgebra.single t (1 : ℚ) * MonoidAlgebra.single g (1 : ℚ)) *
            colAntiSymm U := by simp only [mul_assoc]
      _ = rowSymm T * MonoidAlgebra.single (t * g) (1 : ℚ) * colAntiSymm U := by
          rw [MonoidAlgebra.single_mul_single, one_mul]
      _ = rowSymm T * MonoidAlgebra.single (g * s) (1 : ℚ) * colAntiSymm U := by rw [htg]
      _ = rowSymm T * MonoidAlgebra.single g (1 : ℚ) *
            (MonoidAlgebra.single s (1 : ℚ) * colAntiSymm U) := by
          rw [hgs]; simp only [mul_assoc]
      _ = rowSymm T * MonoidAlgebra.single g (1 : ℚ) *
            ((-1 : ℚ) • colAntiSymm U) := by
          rw [single_mul_colAntiSymm U hs_col, hs_sign]
      _ = -(rowSymm T * MonoidAlgebra.single g (1 : ℚ) * colAntiSymm U) := by
          rw [mul_smul_comm, neg_one_smul]
  have h2 : (2 : ℚ) • (rowSymm T * MonoidAlgebra.single g (1 : ℚ) * colAntiSymm U) = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hneg
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-! ### Dominance lemma -/

theorem rowLen_le (T : YoungTableau n) (i : Fin T.numRows) : T.rowLen i ≤ n := by
  rw [← card_row_eq T i]
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem colOf_lt (T : YoungTableau n) (y : Fin n) : colOf T y < n :=
  lt_of_lt_of_le (T.toEquiv.symm y).2 (rowLen_le T _)

theorem colOf_lt_rowLen (T : YoungTableau n) (y : Fin n) : colOf T y < T.rowLen (rowOf T y) :=
  (T.toEquiv.symm y).2

/-- running sums of the row lengths -/
def PS (T : YoungTableau n) (m : ℕ) : ℕ :=
  ∑ i ∈ univ.filter (fun i : Fin T.numRows => i.val < m), T.rowLen i

theorem card_rows_lt (T : YoungTableau n) (m : ℕ) :
    (univ.filter (fun x : Fin n => (rowOf T x).val < m)).card = PS T m := by
  rw [Finset.card_eq_sum_card_fiberwise (f := rowOf T)
    (t := univ.filter (fun i : Fin T.numRows => i.val < m))]
  · unfold PS
    apply sum_congr rfl
    intro i hi
    rw [← card_row_eq T i]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hi, h⟩
  · intro x hx
    simpa using hx

theorem card_fin_val_lt_le (s m : ℕ) :
    (univ.filter (fun i : Fin s => i.val < m)).card ≤ m := by
  calc (univ.filter (fun i : Fin s => i.val < m)).card ≤ (range m).card := by
        apply card_le_card_of_injOn (fun i => i.val)
        · intro i hi
          simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hi
          simpa using hi
        · intro a _ b _ h; exact Fin.ext h
    _ = m := card_range m

theorem card_fin_val_lt_eq (s m : ℕ) (hm : m ≤ s) :
    (univ.filter (fun i : Fin s => i.val < m)).card = m := by
  have : (univ.filter (fun i : Fin s => i.val < m)).map Fin.valEmbedding = range m := by
    ext j
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hj; exact ⟨⟨j, by omega⟩, hj, rfl⟩
  rw [← card_map, this, card_range]

theorem dom (T U : YoungTableau n) (g : G n)
    (h : ∀ x y : Fin n, x ≠ y → rowOf T x = rowOf T y → colOf U (g⁻¹ x) ≠ colOf U (g⁻¹ y))
    (m : ℕ) : PS T m ≤ PS U m := by
  set X := univ.filter (fun x : Fin n => (rowOf T x).val < m) with hXdef
  have hX : X.card = ∑ j ∈ range n, (X.filter (fun x => colOf U (g⁻¹ x) = j)).card :=
    card_eq_sum_card_fiberwise (fun x _ => mem_range.mpr (colOf_lt U _))
  have hbound : ∀ j ∈ range n, (X.filter (fun x => colOf U (g⁻¹ x) = j)).card ≤
      (univ.filter (fun i' : Fin U.numRows => i'.val < m ∧ j < U.rowLen i')).card := by
    intro j _
    set S := X.filter (fun x => colOf U (g⁻¹ x) = j) with hSdef
    have hmemS : ∀ x, x ∈ S ↔ (rowOf T x).val < m ∧ colOf U (g⁻¹ x) = j := by
      intro x; simp [hSdef, hXdef]
    have hinjU : Set.InjOn (fun x => rowOf U (g⁻¹ x)) S := by
      intro x hx y hy hxy
      have hx' := (hmemS x).mp hx
      have hy' := (hmemS y).mp hy
      have : g⁻¹ x = g⁻¹ y := by
        apply U.toEquiv.symm.injective
        apply Subtype.ext
        exact Prod.ext hxy (hx'.2.trans hy'.2.symm)
      exact g⁻¹.injective this
    have hinjT : Set.InjOn (rowOf T) S := by
      intro x hx y hy hxy
      by_contra hne
      have hx' := (hmemS x).mp hx
      have hy' := (hmemS y).mp hy
      exact h x y hne hxy (hx'.2.trans hy'.2.symm)
    by_cases hall : ∀ i' : Fin U.numRows, j < U.rowLen i' → i'.val < m
    · calc S.card ≤ (univ.filter (fun i' : Fin U.numRows => j < U.rowLen i')).card := by
            apply card_le_card_of_injOn (fun x => rowOf U (g⁻¹ x))
            · intro x hx
              have hx' := (hmemS x).mp hx
              simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
              have := colOf_lt_rowLen U (g⁻¹ x)
              rw [hx'.2] at this
              exact this
            · exact hinjU
        _ = _ := by
            congr 1
            ext i'
            simp only [mem_filter, mem_univ, true_and]
            exact ⟨fun hj => ⟨hall i' hj, hj⟩, fun hj => hj.2⟩
    · simp only [not_forall] at hall
      obtain ⟨i0, hj0, hm0⟩ := hall
      have hm0' : m ≤ i0.val := Nat.le_of_not_lt hm0
      have hsub : univ.filter (fun i' : Fin U.numRows => i'.val < m ∧ j < U.rowLen i') =
          univ.filter (fun i' : Fin U.numRows => i'.val < m) := by
        ext i'
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · exact fun hh => hh.1
        · intro hi'
          refine ⟨hi', lt_of_lt_of_le hj0 (U.antitone ?_)⟩
          show i'.val ≤ i0.val
          omega
      rw [hsub, card_fin_val_lt_eq _ _ (by have := i0.isLt; omega)]
      calc S.card ≤ (univ.filter (fun i : Fin T.numRows => i.val < m)).card := by
            apply card_le_card_of_injOn (rowOf T)
            · intro x hx
              have hx' := (hmemS x).mp hx
              simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
              exact hx'.1
            · exact hinjT
        _ ≤ m := card_fin_val_lt_le _ _
  have hdc : ∑ j ∈ range n,
      (univ.filter (fun i' : Fin U.numRows => i'.val < m ∧ j < U.rowLen i')).card = PS U m := by
    unfold PS
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    rw [Finset.sum_filter]
    apply sum_congr rfl
    intro i' _
    by_cases hi' : i'.val < m
    · rw [if_pos hi']
      simp only [hi', true_and]
      rw [← Finset.card_filter]
      have : (range n).filter (fun j => j < U.rowLen i') = range (U.rowLen i') := by
        ext j
        simp only [mem_filter, mem_range]
        constructor
        · exact fun hh => hh.2
        · intro hj; exact ⟨lt_of_lt_of_le hj (rowLen_le U i'), hj⟩
      rw [this, card_range]
    · rw [if_neg hi']
      simp [hi']
  calc PS T m = X.card := (card_rows_lt T m).symm
    _ = _ := hX
    _ ≤ _ := Finset.sum_le_sum hbound
    _ = PS U m := hdc

/-! ### extended row lengths -/

def rl (T : YoungTableau n) (i : ℕ) : ℕ := if h : i < T.numRows then T.rowLen ⟨i, h⟩ else 0

theorem PS_succ (T : YoungTableau n) (m : ℕ) : PS T (m + 1) = PS T m + rl T m := by
  unfold PS rl
  by_cases hm : m < T.numRows
  · rw [dif_pos hm]
    have : univ.filter (fun i : Fin T.numRows => i.val < m + 1) =
        insert ⟨m, hm⟩ (univ.filter (fun i : Fin T.numRows => i.val < m)) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · intro hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
        · exact Or.inr h
        · exact Or.inl (Fin.ext h)
      · rintro (h | h)
        · rw [h]; simp
        · omega
    rw [this, sum_insert (by simp), add_comm]
  · rw [dif_neg hm, add_zero]
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hi
      have := i.isLt
      omega
    · intro hi; omega

theorem PS_zero (T : YoungTableau n) : PS T 0 = 0 := by
  unfold PS; simp

theorem rl_eq_of_PS (T U : YoungTableau n) (h : ∀ m, PS T m = PS U m) : rl T = rl U := by
  funext i
  have h1 := PS_succ T i
  have h2 := PS_succ U i
  rw [h (i + 1), h i] at h1
  omega

/-! ### star of the symmetrizers and cross vanishing -/

theorem rowSymm_coeff (T : YoungTableau n) (g : G n) :
    (rowSymm T).coeff g = if g ∈ rowSubgroup T then 1 else 0 := by
  rw [rowSymm_eq, coeff_finsum]
  simp only [coeff_single']
  rw [Finset.sum_ite_eq' (rowFinset T) g (fun _ => (1 : ℚ))]
  simp [mem_rowFinset]

theorem colAntiSymm_coeff (T : YoungTableau n) (g : G n) :
    (colAntiSymm T).coeff g =
      if g ∈ colSubgroup T then ((Equiv.Perm.sign g : ℤ) : ℚ) else 0 := by
  rw [colAntiSymm_eq, coeff_finsum]
  simp only [coeff_single']
  rw [Finset.sum_ite_eq' (colFinset T) g (fun q => ((Equiv.Perm.sign q : ℤ) : ℚ))]
  simp [mem_colFinset]

theorem st_rowSymm (T : YoungTableau n) : st (rowSymm T) = rowSymm T := ext' fun g => by
  rw [st_coeff, rowSymm_coeff, rowSymm_coeff]
  simp [Subgroup.inv_mem_iff]

theorem st_colAntiSymm (T : YoungTableau n) : st (colAntiSymm T) = colAntiSymm T := ext' fun g => by
  rw [st_coeff, colAntiSymm_coeff, colAntiSymm_coeff]
  simp [Subgroup.inv_mem_iff]

theorem rowSymm_mul_any_colAntiSymm_eq_zero (T U : YoungTableau n)
    (h : ∀ g : G n, rowSymm T * MonoidAlgebra.single g (1 : ℚ) * colAntiSymm U = 0) (x : A n) :
    rowSymm T * x * colAntiSymm U = 0 := by
  conv_lhs => rw [sum_single_coeff x]
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro g _
  have : MonoidAlgebra.single g (x.coeff g) = x.coeff g • MonoidAlgebra.single g (1 : ℚ) := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [this, mul_smul_comm, smul_mul_assoc, h g, smul_zero]

theorem vanish_of_PS_gt (T U : YoungTableau n) (m : ℕ) (hm : PS U m < PS T m) (x : A n) :
    rowSymm T * x * colAntiSymm U = 0 := by
  apply rowSymm_mul_any_colAntiSymm_eq_zero
  intro g
  by_contra hne
  have hgood : ∀ x y : Fin n, x ≠ y → rowOf T x = rowOf T y →
      colOf U (g⁻¹ x) ≠ colOf U (g⁻¹ y) := by
    intro x y hxy hr hc
    exact hne (rowSymm_single_colAntiSymm_eq_zero T U g x y hxy hr hc)
  have := dom T U g hgood m
  omega

theorem young_cross_zero (T U : YoungTableau n) (hne : rl T ≠ rl U) (x : A n) :
    rowSymm T * colAntiSymm T * x * (rowSymm U * colAntiSymm U) = 0 := by
  have hex : ∃ m, PS T m ≠ PS U m := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact hne (rl_eq_of_PS T U hall)
  obtain ⟨m, hm⟩ := hex
  rcases Nat.lt_or_gt_of_ne hm with hlt | hgt
  · -- PS U m > PS T m: use the star involution
    apply st_eq_zero
    have hv := vanish_of_PS_gt U T m hlt (st x)
    have e : st (rowSymm T * colAntiSymm T * x * (rowSymm U * colAntiSymm U)) =
        colAntiSymm U * (rowSymm U * st x * colAntiSymm T) * rowSymm T := by
      simp only [st_mul, st_rowSymm, st_colAntiSymm, mul_assoc]
    rw [e, hv, mul_zero, zero_mul]
  · have hv := vanish_of_PS_gt T U m hgt (colAntiSymm T * x * rowSymm U)
    calc rowSymm T * colAntiSymm T * x * (rowSymm U * colAntiSymm U)
        = rowSymm T * (colAntiSymm T * x * rowSymm U) * colAntiSymm U := by
          simp only [mul_assoc]
      _ = 0 := hv

end OMA.P_mo_422489

namespace OMA.P_mo_422489

open scoped Classical
open Finset

variable {n : ℕ}

/-! ### One Young symmetrizer -/

noncomputable def cY (T : YoungTableau n) : A n := rowSymm T * colAntiSymm T

theorem tau_cY (T : YoungTableau n) : tau (cY T) = 1 := youngSymm_coeff_one T

theorem cY_ne_zero (T : YoungTableau n) : cY T ≠ 0 := youngSymm_ne_zero T

theorem tau_smul (c : ℚ) (x : A n) : tau (c • x) = c * tau x := rfl

theorem tau_add (x y : A n) : tau (x + y) = tau x + tau y := rfl

theorem axb (T : YoungTableau n) (x : A n) :
    rowSymm T * x * colAntiSymm T = tau (rowSymm T * x * colAntiSymm T) • cY T := by
  obtain ⟨c, hc⟩ := rowSymm_mul_any_mul_colAntiSymm T x
  rw [hc, tau_smul]
  change c • cY T = (c * tau (cY T)) • cY T
  rw [tau_cY, mul_one]

noncomputable def kap (T : YoungTableau n) : ℚ := tau (cY T * cY T)

theorem cY_sq (T : YoungTableau n) : cY T * cY T = kap T • cY T := by
  have h := axb T (colAntiSymm T * rowSymm T)
  have e : rowSymm T * (colAntiSymm T * rowSymm T) * colAntiSymm T = cY T * cY T := by
    simp only [cY, mul_assoc]
  rw [e] at h
  exact h

theorem kap_ne_zero (T : YoungTableau n) : kap T ≠ 0 := by
  obtain ⟨κ, hκ, hsq⟩ := youngSymm_sq_coeff_ne_zero T
  intro h0
  have h1 := cY_sq T
  rw [h0, zero_smul] at h1
  change rowSymm T * colAntiSymm T * (rowSymm T * colAntiSymm T) = 0 at h1
  rw [h1] at hsq
  exact cY_ne_zero T ((smul_eq_zero.mp hsq.symm).resolve_left hκ)

theorem cxc (T : YoungTableau n) (x : A n) : cY T * x * cY T = tau (cY T * x * cY T) • cY T := by
  have h := axb T (colAntiSymm T * x * rowSymm T)
  have e : rowSymm T * (colAntiSymm T * x * rowSymm T) * colAntiSymm T = cY T * x * cY T := by
    simp only [cY, mul_assoc]
  rw [e] at h
  exact h

theorem tau_mul_single (x : A n) (h : G n) :
    tau (x * MonoidAlgebra.single h (1 : ℚ)) = x.coeff h⁻¹ := by
  simp [tau, MonoidAlgebra.coeff_mul_single_apply]

theorem sum_single_coeff_inv (x : A n) :
    ∑ h : G n, x.coeff h⁻¹ • MonoidAlgebra.single h⁻¹ (1 : ℚ) = x := by
  apply ext'
  intro g
  rw [coeff_finsum]
  rw [← Equiv.sum_comp (Equiv.inv (G n))]
  simp only [Equiv.inv_apply, inv_inv, coeff_smul', coeff_single']
  rw [Finset.sum_eq_single g]
  · simp
  · intro b _ hb; simp [hb]
  · intro hg; exact absurd (mem_univ g) hg

theorem tau_cav_cY_mul_cY (T : YoungTableau n) : tau (cav (cY T) * cY T) = kap T ^ 2 := by
  have step : ∀ h : G n,
      tau (MonoidAlgebra.single h (1 : ℚ) * cY T * MonoidAlgebra.single h⁻¹ 1 * cY T) =
        tau (cY T * MonoidAlgebra.single h⁻¹ 1 * cY T) * (cY T).coeff h⁻¹ := by
    intro h
    rw [show MonoidAlgebra.single h (1 : ℚ) * cY T * MonoidAlgebra.single h⁻¹ 1 * cY T =
        MonoidAlgebra.single h (1 : ℚ) * (cY T * MonoidAlgebra.single h⁻¹ 1 * cY T) by
          simp only [mul_assoc]]
    rw [tau_mul_comm]
    have e := cxc T (MonoidAlgebra.single h⁻¹ (1 : ℚ))
    conv_lhs => rw [e]
    rw [smul_mul_assoc, tau_smul, tau_mul_single]
  have hcav : tau (cav (cY T) * cY T) =
      ∑ h : G n, tau (MonoidAlgebra.single h (1 : ℚ) * cY T * MonoidAlgebra.single h⁻¹ 1 * cY T) := by
    unfold cav
    rw [Finset.sum_mul, tau, coeff_finsum]
    rfl
  rw [hcav, Finset.sum_congr rfl (fun h _ => step h)]
  have hlin : ∑ h : G n, tau (cY T * MonoidAlgebra.single h⁻¹ (1 : ℚ) * cY T) * (cY T).coeff h⁻¹ =
      tau (cY T * (∑ h : G n, (cY T).coeff h⁻¹ • MonoidAlgebra.single h⁻¹ (1 : ℚ)) * cY T) := by
    rw [Finset.mul_sum, Finset.sum_mul, tau, coeff_finsum]
    apply Finset.sum_congr rfl
    intro h _
    rw [mul_smul_comm, smul_mul_assoc, coeff_smul', mul_comm]
    rfl
  rw [hlin, sum_single_coeff_inv]
  rw [cY_sq, smul_mul_assoc, cY_sq, smul_smul, tau_smul, tau_cY]
  ring

/-! ### The central idempotent of a tableau -/

noncomputable def EY (T : YoungTableau n) : A n := (kap T ^ 2)⁻¹ • cav (cY T)

theorem isCls_EY (T : YoungTableau n) : IsCls (EY T) := (isCls_cav _).smul _

theorem tau_EY_mul_cY (T : YoungTableau n) : tau (EY T * cY T) = 1 := by
  rw [EY, smul_mul_assoc, tau_smul, tau_cav_cY_mul_cY]
  have := kap_ne_zero T
  field_simp

theorem EY_mul_cY (T : YoungTableau n) : EY T * cY T = cY T := by
  have hcomm := (isCls_EY T).comm (cY T)
  -- E c = κ⁻¹ (c E c)
  have h1 : EY T * cY T = (kap T)⁻¹ • (cY T * EY T * cY T) := by
    have e : EY T * (cY T * cY T) = kap T • (EY T * cY T) := by
      rw [cY_sq, mul_smul_comm]
    have e2 : EY T * (cY T * cY T) = cY T * EY T * cY T := by
      rw [← mul_assoc, hcomm]
    rw [← e2, e, smul_smul, inv_mul_cancel₀ (kap_ne_zero T), one_smul]
  rw [cxc T, smul_smul] at h1
  set s := (kap T)⁻¹ * tau (cY T * EY T * cY T)
  have hs : s = 1 := by
    have := congrArg tau h1
    rw [tau_EY_mul_cY, tau_smul, tau_cY, mul_one] at this
    exact this.symm
  rw [h1, hs, one_smul]

theorem mul_EY_of_isCls {z : A n} (hz : IsCls z) (T : YoungTableau n) :
    z * EY T = (kap T ^ 2)⁻¹ • cav (z * cY T) := by
  rw [EY, mul_smul_comm, cav_mul_left_of_isCls hz]

theorem EY_mul_EY (T : YoungTableau n) : EY T * EY T = EY T := by
  rw [mul_EY_of_isCls (isCls_EY T), EY_mul_cY]
  rfl

theorem EY_ne_zero (T : YoungTableau n) : EY T ≠ 0 := by
  intro h
  have := EY_mul_cY T
  rw [h, zero_mul] at this
  exact cY_ne_zero T this.symm

theorem EY_mul_cY_of_ne (T U : YoungTableau n) (hne : rl T ≠ rl U) : EY U * cY T = 0 := by
  rw [EY, smul_mul_assoc]
  unfold cav
  rw [Finset.sum_mul]
  have : ∀ h : G n, MonoidAlgebra.single h (1 : ℚ) * cY U * MonoidAlgebra.single h⁻¹ 1 * cY T = 0 := by
    intro h
    have hz := young_cross_zero U T (Ne.symm hne) (MonoidAlgebra.single h⁻¹ 1)
    rw [show MonoidAlgebra.single h (1 : ℚ) * cY U * MonoidAlgebra.single h⁻¹ 1 * cY T =
      MonoidAlgebra.single h (1 : ℚ) * (rowSymm U * colAntiSymm U * MonoidAlgebra.single h⁻¹ 1 *
        (rowSymm T * colAntiSymm T)) by simp only [cY, mul_assoc]]
    rw [hz, mul_zero]
  rw [Finset.sum_eq_zero (fun h _ => this h), smul_zero]

theorem EY_mul_EY_of_ne (T U : YoungTableau n) (hne : rl T ≠ rl U) : EY U * EY T = 0 := by
  rw [mul_EY_of_isCls (isCls_EY U), EY_mul_cY_of_ne T U hne]
  simp [cav]

/-! ### class functions are star-invariant (every permutation is conjugate to its inverse) -/

theorem isCls_coeff_inv {z : A n} (hz : IsCls z) (g : G n) : z.coeff g⁻¹ = z.coeff g := by
  have hc : IsConj g g⁻¹ := by
    rw [Equiv.Perm.isConj_iff_cycleType_eq, Equiv.Perm.cycleType_inv]
  obtain ⟨c, hc⟩ := isConj_iff.mp hc
  rw [← hc]
  have := hz c⁻¹ g
  rw [inv_inv] at this
  exact this

theorem st_of_isCls {z : A n} (hz : IsCls z) : st z = z :=
  ext' fun g => by rw [st_coeff, isCls_coeff_inv hz]

/-! ### completeness: the central idempotents of all shapes sum to `1` -/

theorem isCls_eq_zero_of_classes {z : A n} (hz : IsCls z)
    (h : ∀ C : ConjClasses (G n), z.coeff (Quotient.out C) = 0) : z = 0 := by
  apply ext'
  intro g
  rw [coeff_zero']
  have hconj : IsConj (Quotient.out (ConjClasses.mk g)) g := by
    rw [← ConjClasses.mk_eq_mk_iff_isConj]
    exact Quotient.out_eq _
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  rw [← hc]
  have := hz c⁻¹ (Quotient.out (ConjClasses.mk g))
  rw [inv_inv] at this
  rw [this]
  exact h _

theorem card_conjClasses_le :
    Fintype.card (ConjClasses (G n)) ≤ Fintype.card (Nat.Partition (Fintype.card (Fin n))) := by
  apply Fintype.card_le_of_injective (fun C : ConjClasses (G n) => (Quotient.out C).partition)
  intro C D hCD
  simp only at hCD
  rw [← Equiv.Perm.partition_eq_of_isConj] at hCD
  rw [← Quotient.out_eq C, ← Quotient.out_eq D]
  exact ConjClasses.mk_eq_mk_iff_isConj.mpr hCD

theorem complete {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ι → YoungTableau n)
    (hinj : ∀ i j, i ≠ j → rl (T i) ≠ rl (T j))
    (hcard : Fintype.card (Nat.Partition (Fintype.card (Fin n))) ≤ Fintype.card ι) :
    ∑ i, EY (T i) = 1 := by
  set v : A n := 1 - ∑ i, EY (T i) with hv
  have hvcls : IsCls v := isCls_one.sub (IsCls.finsum _ _ (fun i _ => isCls_EY (T i)))
  have horth : ∀ i j, EY (T i) * EY (T j) = if i = j then EY (T i) else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, EY_mul_EY]
    · rw [if_neg hij, EY_mul_EY_of_ne (T j) (T i) (hinj j i (Ne.symm hij))]
  have hvE : ∀ j, v * EY (T j) = 0 := by
    intro j
    rw [hv, sub_mul, one_mul, Finset.sum_mul]
    rw [Finset.sum_eq_single j]
    · rw [horth, if_pos rfl, sub_self]
    · intro i _ hij; rw [horth, if_neg hij]
    · intro hj; exact absurd (mem_univ j) hj
  have hvv : v * v = v := by
    conv_lhs => arg 2; rw [hv]
    rw [mul_sub, mul_one, Finset.mul_sum, Finset.sum_eq_zero (fun j _ => hvE j), sub_zero]
  by_contra hne
  have hv0 : v ≠ 0 := by
    intro h0; apply hne; rw [hv] at h0; exact (sub_eq_zero.mp h0).symm
  -- the family `v, E_i` of orthogonal nonzero idempotent class functions
  let F : Option ι → A n := fun o => match o with
    | none => v
    | some i => EY (T i)
  have hFcls : ∀ o, IsCls (F o) := by
    intro o; cases o with
    | none => exact hvcls
    | some i => exact isCls_EY (T i)
  have hFne : ∀ o, F o ≠ 0 := by
    intro o; cases o with
    | none => exact hv0
    | some i => exact EY_ne_zero (T i)
  have hForth : ∀ o o', F o * F o' = if o = o' then F o else 0 := by
    intro o o'
    cases o with
    | none =>
      cases o' with
      | none => simp only [F, if_pos rfl]; exact hvv
      | some j => simp only [F, reduceCtorEq, if_false]; exact hvE j
    | some i =>
      cases o' with
      | none =>
        simp only [F, reduceCtorEq, if_false]
        rw [← hvcls.comm (EY (T i))]
        exact hvE i
      | some j =>
        simp only [F, Option.some.injEq]
        exact horth i j
  -- evaluation at class representatives
  let Φ : A n →ₗ[ℚ] (ConjClasses (G n) → ℚ) :=
    { toFun := fun z C => z.coeff (Quotient.out C)
      map_add' := fun x y => by funext C; rfl
      map_smul' := fun c x => by funext C; rfl }
  have hli : LinearIndependent ℚ (fun o => Φ (F o)) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha o
    have hz : ∑ o, a o • F o = 0 := by
      apply isCls_eq_zero_of_classes (IsCls.finsum _ _ (fun o _ => (hFcls o).smul (a o)))
      intro C
      have := congrFun ha C
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [coeff_finsum]
      simp only [coeff_smul']
      exact this
    have := congrArg (fun z => z * F o) hz
    simp only [zero_mul, Finset.sum_mul, smul_mul_assoc, hForth] at this
    rw [Finset.sum_eq_single o] at this
    · rw [if_pos rfl] at this
      exact (smul_eq_zero.mp this).resolve_right (hFne o)
    · intro o' _ ho'; rw [if_neg ho', smul_zero]
    · intro ho; exact absurd (mem_univ o) ho
  have h1 := hli.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_option] at h1
  have h2 := card_conjClasses_le (n := n)
  omega

end OMA.P_mo_422489

namespace OMA.P_mo_422489

open OMA.S_mo_422489
open scoped Classical
open Finset

variable {n : ℕ}

/-! ### The Gram element `θ = ∑ d^{cyc g} g` -/

def cyc (g : G n) : ℕ := g.partition.parts.card

theorem cyc_conj (h g : G n) : cyc (h⁻¹ * g * h) = cyc g := by
  unfold cyc
  have : IsConj (h⁻¹ * g * h) g := by
    rw [isConj_iff]; exact ⟨h, by group⟩
  rw [Equiv.Perm.partition_eq_of_isConj.mp this]

theorem cyc_inv (g : G n) : cyc g⁻¹ = cyc g := by
  unfold cyc
  have : IsConj g⁻¹ g := by
    rw [Equiv.Perm.isConj_iff_cycleType_eq, Equiv.Perm.cycleType_inv]
  rw [Equiv.Perm.partition_eq_of_isConj.mp this]

noncomputable def theta (d : ℕ) : A n := ∑ g : G n, MonoidAlgebra.single g ((d : ℚ) ^ cyc g)

theorem theta_coeff (d : ℕ) (g : G n) : (theta d).coeff g = (d : ℚ) ^ cyc g := by
  unfold theta
  rw [coeff_finsum]
  simp only [coeff_single']
  rw [Finset.sum_eq_single g]
  · simp
  · intro b _ hb; simp [hb]
  · intro hg; exact absurd (mem_univ g) hg

theorem isCls_theta (d : ℕ) : IsCls (theta d : A n) := by
  intro h g
  rw [theta_coeff, theta_coeff, cyc_conj]

theorem gram_eq (d : ℕ) : weingartenGram d n = Lm (theta d) := by
  ext σ τ
  simp only [weingartenGram, Lm, Matrix.of_apply, theta_coeff]
  congr 1
  change cyc (σ⁻¹ * τ) = cyc (σ * τ⁻¹)
  have e : σ⁻¹ * τ = σ⁻¹ * (σ * τ⁻¹)⁻¹ * σ := by group
  rw [e, cyc_conj, cyc_inv]

theorem theta_mul_cY (d : ℕ) (T : YoungTableau n) :
    theta d * cY T = tau (theta d * cY T) • cY T := by
  have hc := (isCls_theta (n := n) d).comm (rowSymm T)
  have e : theta d * cY T = rowSymm T * theta d * colAntiSymm T := by
    unfold cY; rw [← mul_assoc, hc]
  rw [e]
  exact axb T (theta d)

theorem theta_mul_EY (d : ℕ) (T : YoungTableau n) :
    theta d * EY T = tau (theta d * cY T) • EY T := by
  have e := theta_mul_cY d T
  rw [mul_EY_of_isCls (isCls_theta d)]
  conv_lhs => rw [e]
  rw [cav_smul, smul_comm]
  rfl

/-! ### assembling the pseudo-inverse -/

theorem decomp_theta {ι : Type*} [Fintype ι] (T : ι → YoungTableau n)
    (hsum : ∑ i, EY (T i) = 1) (d : ℕ) :
    theta d = ∑ i, tau (theta d * cY (T i)) • EY (T i) := by
  conv_lhs => rw [← mul_one (theta d), ← hsum]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => theta_mul_EY d (T i)

theorem pseudo {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ι → YoungTableau n)
    (hinj : ∀ i j, i ≠ j → rl (T i) ≠ rl (T j)) (hsum : ∑ i, EY (T i) = 1) (d : ℕ) :
    let C : ι → ℚ := fun i => tau (theta d * cY (T i))
    let y : A n := ∑ i, (if C i = 0 then 0 else (C i)⁻¹) • EY (T i)
    IsPseudoinverse (weingartenGram d n) (Lm y) := by
  intro C y
  have horth : ∀ i j, EY (T i) * EY (T j) = if i = j then EY (T i) else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, EY_mul_EY]
    · rw [if_neg hij, EY_mul_EY_of_ne (T j) (T i) (hinj j i (Ne.symm hij))]
  have hst : ∀ i, st (EY (T i)) = EY (T i) := fun i => st_of_isCls (isCls_EY (T i))
  obtain ⟨h1, h2, h3, h4⟩ := penrose (fun i => EY (T i)) horth hst C
  have hθ : theta d = ∑ i, C i • EY (T i) := decomp_theta T hsum d
  rw [gram_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Lm_mul, ← Lm_mul, hθ]; exact congrArg Lm h1
  · rw [← Lm_mul, ← Lm_mul, hθ]; exact congrArg Lm h2
  · rw [← Lm_mul, ← Lm_st, hθ]; exact congrArg Lm h3
  · rw [← Lm_mul, ← Lm_st, hθ]; exact congrArg Lm h4

/-! ### reduction of the block sums to diagonal entries -/

/-- diagonal entry of the action of `x` on words: `∑_{σ, v ∘ σ = v} x_σ` -/
noncomputable def Dg {r : ℕ} (x : A n) (v : Fin n → Fin r) : ℚ :=
  ∑ σ ∈ univ.filter (fun σ : G n => v ∘ σ = v), x.coeff σ

theorem Dg_add {r : ℕ} (x y : A n) (v : Fin n → Fin r) : Dg (x + y) v = Dg x v + Dg y v := by
  simp [Dg, coeff_add', Finset.sum_add_distrib]

theorem Dg_smul {r : ℕ} (c : ℚ) (x : A n) (v : Fin n → Fin r) : Dg (c • x) v = c * Dg x v := by
  simp [Dg, coeff_smul', Finset.mul_sum]

theorem sum_stab_conj {r : ℕ} (x : A n) (B : Fin n → Fin r) (h : G n) :
    ∑ σ ∈ univ.filter (fun σ : G n => B ∘ σ = B), x.coeff (h⁻¹ * σ * h) = Dg x (B ∘ h) := by
  unfold Dg
  apply Finset.sum_nbij' (fun σ => h⁻¹ * σ * h) (fun σ => h * σ * h⁻¹)
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    funext i
    have := congrFun hσ (h i)
    simp only [Function.comp_apply, Equiv.Perm.coe_mul, perm_apply_inv_self] at this ⊢
    exact this
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    funext i
    have := congrFun hσ (h⁻¹ i)
    simp only [Function.comp_apply, Equiv.Perm.coe_mul, perm_apply_inv_self] at this ⊢
    exact this
  · intro σ _; group
  · intro σ _; group
  · intro σ _; rfl

theorem stab_sum_EY {r : ℕ} (T : YoungTableau n) (B : Fin n → Fin r) :
    ∑ σ ∈ univ.filter (fun σ : G n => B ∘ σ = B), (EY T).coeff σ =
      (kap T ^ 2)⁻¹ * ∑ h : G n, Dg (cY T) (B ∘ h) := by
  unfold EY
  simp only [coeff_smul', cav_coeff]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun h _ => sum_stab_conj (cY T) B h

theorem stab_sum_inv {r : ℕ} (y : A n) (B : Fin n → Fin r) :
    ∑ σ ∈ univ.filter (fun σ : G n => B ∘ σ = B), y.coeff σ⁻¹ =
      ∑ σ ∈ univ.filter (fun σ : G n => B ∘ σ = B), y.coeff σ := by
  apply Finset.sum_nbij' (fun σ => σ⁻¹) (fun σ => σ⁻¹)
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    funext i
    have := congrFun hσ (σ⁻¹ i)
    simp only [Function.comp_apply, perm_apply_inv_self] at this
    exact this.symm
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    funext i
    have := congrFun hσ (σ⁻¹ i)
    simp only [Function.comp_apply, perm_apply_inv_self] at this
    exact this.symm
  · intro σ _; simp
  · intro σ _; simp
  · intro σ _; rfl

end OMA.P_mo_422489

/-! Schur-module straightening, the semistandard minor and the hook-content formula: copied (namespace renamed,
determinant part omitted) from our accepted proof of mo-459941 (proofs/mo-459941.lean, worker wBQ, 5 Dec 2026);
its definitions Box, Word, RowCount, rowCount, schurMap, hook are those of the mo-459941 statement. -/

namespace OMA.P_mo_422489

noncomputable section

abbrev Box {s : ℕ} (lam : Fin s → ℕ) := (i : Fin s) × Fin (lam i)
abbrev Word {s : ℕ} (lam : Fin s → ℕ) (r : ℕ) := Box lam → Fin r
abbrev RowCount {s : ℕ} (lam : Fin s → ℕ) (r : ℕ) :=
  (i : Fin s) → Fin r → Fin (lam i + 1)

/-- The monomial in the row symmetric powers associated to a tensor basis word. -/
def rowCount {s r : ℕ} {lam : Fin s → ℕ} (w : Word lam r) : RowCount lam r :=
  fun i a => ⟨(Finset.univ.filter (fun j : Fin (lam i) => w ⟨i,j⟩ = a)).card, by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin (lam i)))
      (fun j => w ⟨i,j⟩ = a)
    simpa using Nat.lt_succ_of_le this⟩

/-- Antisymmetrize in the columns, then multiply within each row. -/
def schurMap (K : Type*) [CommRing K] {s : ℕ} (lam : Fin s → ℕ) (r : ℕ) :
    Matrix (RowCount lam r) (Word lam r) K := fun u w =>
  ∑ p : Equiv.Perm (Box lam),
    if (∀ b : Box lam, (p b).2.val = b.2.val) ∧ rowCount (w ∘ p) = u
    then ((Equiv.Perm.sign p : ℤ) : K) else 0

def tensor {K : Type*} [CommRing K] {s r : ℕ} (lam : Fin s → ℕ)
    (A : Matrix (Fin r) (Fin r) K) : Matrix (Word lam r) (Word lam r) K :=
  fun v w => ∏ b : Box lam, A (v b) (w b)

def hook {s : ℕ} (lam : Fin s → ℕ) (b : Box lam) : ℕ :=
  (lam b.1 - b.2.val) +
    (Finset.univ.filter (fun i : Fin s => b.1 < i ∧ b.2.val < lam i)).card


end

end OMA.P_mo_422489

namespace OMA.P_mo_422489

open Finset Equiv

variable {s r : ℕ} {lam : Fin s → ℕ}

theorem box_ext {b b' : Box lam} (h1 : b.1 = b'.1) (h2 : b.2.val = b'.2.val) : b = b' := by
  obtain ⟨i, j⟩ := b
  obtain ⟨i', j'⟩ := b'
  simp only at h1 h2
  subst h1
  have : j = j' := Fin.ext h2
  subst this
  rfl

theorem box_ext_iff {b b' : Box lam} : b = b' ↔ b.1 = b'.1 ∧ b.2.val = b'.2.val :=
  ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun h => box_ext h.1 h.2⟩

/-- column-preserving permutations -/
def ColPres (p : Perm (Box lam)) : Prop := ∀ b, (p b).2.val = b.2.val

theorem colPres_mul {p q : Perm (Box lam)} (hp : ColPres p) (hq : ColPres q) : ColPres (p * q) := by
  intro b; simp only [Perm.mul_apply]; rw [hp, hq]

theorem colPres_inv {p : Perm (Box lam)} (hp : ColPres p) : ColPres p⁻¹ := by
  intro b
  have := hp (p⁻¹ b)
  have e : p (p⁻¹ b) = b := by simp
  rw [e] at this
  exact this.symm

theorem rowCount_val (v : Word lam r) (i : Fin s) (a : Fin r) :
    (rowCount v i a).val = (univ.filter (fun b : Box lam => b.1 = i ∧ v b = a)).card := by
  simp only [rowCount]
  have : (univ.filter (fun b : Box lam => b.1 = i ∧ v b = a)) =
      (univ.filter (fun j : Fin (lam i) => v ⟨i, j⟩ = a)).map (Function.Embedding.sigmaMk i) := by
    ext ⟨i', j'⟩
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.sigmaMk_apply]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨j', h, rfl⟩
    · rintro ⟨j, h, he⟩
      cases he
      exact ⟨rfl, h⟩
  rw [this, card_map]

theorem rowCount_comp_rowPres (v : Word lam r) (q : Perm (Box lam)) (hq : ∀ b, (q b).1 = b.1) :
    rowCount (v ∘ q) = rowCount v := by
  funext i a
  apply Fin.ext
  rw [rowCount_val, rowCount_val]
  apply Finset.card_equiv q
  intro b
  simp only [mem_filter, mem_univ, true_and, Function.comp_apply, hq]

theorem sign_cast_mul {K : Type} [CommRing K] (p q : Perm (Box lam)) :
    (((Perm.sign (p * q) : ℤ) : K)) = ((Perm.sign p : ℤ) : K) * ((Perm.sign q : ℤ) : K) := by
  simp [Perm.sign_mul]

theorem sign_cast_sq {K : Type} [CommRing K] (p : Perm (Box lam)) :
    ((Perm.sign p : ℤ) : K) * ((Perm.sign p : ℤ) : K) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp

/-- the Schur map as a sum over a filtered set of column permutations -/
theorem schurMap_eq (K : Type) [CommRing K] (u : RowCount lam r) (w : Word lam r) :
    schurMap K lam r u w = ∑ p ∈ univ.filter (fun p : Perm (Box lam) =>
      (∀ b, (p b).2.val = b.2.val) ∧ rowCount (w ∘ ⇑p) = u), ((Perm.sign p : ℤ) : K) := by
  rw [Finset.sum_filter]; rfl

/-- the columns of the Schur map are alternating under column permutations -/
theorem schurMap_comp_colPres (K : Type) [CommRing K] (u : RowCount lam r) (w : Word lam r)
    (q : Perm (Box lam)) (hq : ColPres q) :
    schurMap K lam r u (w ∘ q) = ((Perm.sign q : ℤ) : K) * schurMap K lam r u w := by
  rw [schurMap_eq, schurMap_eq, Finset.mul_sum]
  apply Finset.sum_nbij' (fun p => q * p) (fun p => q⁻¹ * p)
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    refine ⟨colPres_mul hq hp.1, ?_⟩
    rw [← hp.2]; rfl
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    refine ⟨colPres_mul (colPres_inv hq) hp.1, ?_⟩
    rw [← hp.2]
    congr 1
    funext b
    simp
  · intro p _; simp
  · intro p _; simp
  · intro p _
    rw [sign_cast_mul, ← mul_assoc, sign_cast_sq, one_mul]

/-- a repeated letter in one column kills the column of the Schur map -/
theorem schurMap_eq_zero_of_rep (K : Type) [CommRing K] (u : RowCount lam r) (w : Word lam r)
    (b1 b2 : Box lam) (hne : b1 ≠ b2) (hcol : b1.2.val = b2.2.val) (hw : w b1 = w b2) :
    schurMap K lam r u w = 0 := by
  rw [schurMap_eq]
  have hsw : ColPres (swap b1 b2) := by
    intro b
    rcases eq_or_ne b b1 with rfl | h1
    · rw [swap_apply_left]; exact hcol.symm
    rcases eq_or_ne b b2 with rfl | h2
    · rw [swap_apply_right]; exact hcol
    rw [swap_apply_of_ne_of_ne h1 h2]
  have hwsw : w ∘ ⇑(swap b1 b2) = w := by
    funext b
    simp only [Function.comp_apply]
    rcases eq_or_ne b b1 with rfl | h1
    · rw [swap_apply_left, hw]
    rcases eq_or_ne b b2 with rfl | h2
    · rw [swap_apply_right, hw]
    rw [swap_apply_of_ne_of_ne h1 h2]
  have hcomp : ∀ p : Perm (Box lam), w ∘ ⇑(swap b1 b2 * p) = w ∘ ⇑p := by
    intro p
    rw [Perm.coe_mul, ← Function.comp_assoc, hwsw]
  refine Finset.sum_involution (fun p _ => swap b1 b2 * p) ?_ ?_ ?_ ?_
  · intro p _
    rw [sign_cast_mul, Perm.sign_swap hne]
    simp
  · intro p _ _ h
    have : swap b1 b2 = 1 := by
      have := congrArg (· * p⁻¹) h
      simpa using this
    have h2 := congrArg (fun f => f b1) this
    simp only [swap_apply_left, Perm.one_apply] at h2
    exact hne h2.symm
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨colPres_mul hsw hp.1, by rw [hcomp]; exact hp.2⟩
  · intro p _
    simp only [← mul_assoc, swap_mul_self, one_mul]

/-- Garnir relation: antisymmetrizing over `A ∪ B` kills the Schur map whenever every
column permutation brings a box of `A` and a box of `B` into one row. -/
theorem garnir (K : Type) [CommRing K] (A B : Finset (Box lam)) (w : Word lam r)
    (u : RowCount lam r)
    (hpig : ∀ p : Perm (Box lam), ColPres p →
      ∃ x y, p x ∈ A ∧ p y ∈ B ∧ x.1 = y.1 ∧ x ≠ y) (hAB : Disjoint A B) :
    ∑ σ ∈ univ.filter (fun σ : Perm (Box lam) => ∀ b, b ∉ A ∪ B → σ b = b),
      ((Perm.sign σ : ℤ) : K) * schurMap K lam r u (w ∘ σ) = 0 := by
  classical
  simp only [schurMap, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro p _
  by_cases hp : ColPres p
  · obtain ⟨x, y, hx, hy, hxy, hne⟩ := hpig p hp
    have hpne : p x ≠ p y := by
      intro h
      rw [h] at hx
      exact Finset.disjoint_left.mp hAB hx hy
    set τ := swap (p x) (p y) with hτ
    have hτp : τ * p = p * swap x y := by
      rw [hτ, Equiv.mul_swap_eq_swap_mul]
    have hrow : ∀ b, ((swap x y) b).1 = b.1 := by
      intro b
      rcases eq_or_ne b x with rfl | h1
      · rw [swap_apply_left]; exact hxy.symm
      rcases eq_or_ne b y with rfl | h2
      · rw [swap_apply_right]; exact hxy
      rw [swap_apply_of_ne_of_ne h1 h2]
    refine Finset.sum_involution (fun σ _ => σ * τ) ?_ ?_ ?_ ?_
    · intro σ _
      have hcomp : (w ∘ ⇑(σ * τ)) ∘ ⇑p = ((w ∘ ⇑σ) ∘ ⇑p) ∘ ⇑(swap x y) := by
        have : ⇑(σ * τ) ∘ ⇑p = ⇑σ ∘ ⇑p ∘ ⇑(swap x y) := by
          rw [Perm.coe_mul, Function.comp_assoc, ← Perm.coe_mul, hτp, Perm.coe_mul]
        funext b
        have := congrFun this b
        simp only [Function.comp_apply] at this ⊢
        rw [this]
      have hrc : rowCount ((w ∘ ⇑(σ * τ)) ∘ ⇑p) = rowCount ((w ∘ ⇑σ) ∘ ⇑p) := by
        rw [hcomp, rowCount_comp_rowPres _ _ hrow]
      rw [sign_cast_mul, hτ, Perm.sign_swap hpne]
      by_cases h2 : (∀ b, (p b).2.val = b.2.val) ∧ rowCount ((w ∘ ⇑σ) ∘ ⇑p) = u
      · have h1 : (∀ b, (p b).2.val = b.2.val) ∧ rowCount ((w ∘ ⇑(σ * τ)) ∘ ⇑p) = u :=
          ⟨h2.1, hrc.symm ▸ h2.2⟩
        rw [if_pos h1, if_pos h2]; simp
      · have h1 : ¬ ((∀ b, (p b).2.val = b.2.val) ∧ rowCount ((w ∘ ⇑(σ * τ)) ∘ ⇑p) = u) :=
          fun h => h2 ⟨h.1, hrc ▸ h.2⟩
        rw [if_neg h1, if_neg h2]; simp
    · intro σ _ _ h
      have : τ = 1 := by
        have := congrArg (σ⁻¹ * ·) h
        simpa using this
      have h2 := congrArg (fun f => f (p x)) this
      simp only [hτ, swap_apply_left, Perm.one_apply] at h2
      exact hpne h2.symm
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      intro b hb
      rw [Perm.mul_apply]
      have h1 : b ≠ p x := fun h => hb (by rw [h]; exact mem_union_left _ hx)
      have h2 : b ≠ p y := fun h => hb (by rw [h]; exact mem_union_right _ hy)
      rw [hτ, swap_apply_of_ne_of_ne h1 h2, hσ b hb]
    · intro σ _
      simp only [mul_assoc, hτ, swap_mul_self, mul_one]
  · apply Finset.sum_eq_zero
    intro σ _
    rw [if_neg (fun h => hp h.1), mul_zero]

end OMA.P_mo_422489

namespace OMA.P_mo_422489

open Finset Equiv

variable {s r : ℕ} {lam : Fin s → ℕ}

/-- semistandard fillings: rows weakly increasing, columns strictly increasing -/
def IsSSYT (w : Word lam r) : Prop :=
  (∀ b b' : Box lam, b.1 = b'.1 → b.2.val ≤ b'.2.val → w b ≤ w b') ∧
  (∀ b b' : Box lam, b.2.val = b'.2.val → b.1 < b'.1 → w b < w b')

/-- the column of the Schur map indexed by a word -/
def colv (K : Type) [CommRing K] (w : Word lam r) : RowCount lam r → K :=
  fun u => schurMap K lam r u w

theorem colv_comp_colPres (K : Type) [CommRing K] (w : Word lam r) (q : Perm (Box lam))
    (hq : ColPres q) : colv K (w ∘ q) = ((Perm.sign q : ℤ) : K) • colv K w := by
  funext u
  simp only [colv, Pi.smul_apply, smul_eq_mul]
  exact schurMap_comp_colPres K u w q hq

def colSum (N : ℕ) (w : Word lam r) : Fin N → ℕ :=
  fun j => ∑ b ∈ univ.filter (fun b : Box lam => b.2.val = j.val), (w b).val

def psi (w : Word lam r) : ℕ := ∑ b, (w b).val * (s - b.1.val)

def skey (w : Word lam r) : Lex (Lex (Fin (∑ i, lam i) → ℕ) × ℕ) :=
  toLex (toLex (colSum (∑ i, lam i) w), psi w)

theorem col_lt_N (b : Box lam) : b.2.val < ∑ i, lam i :=
  lt_of_lt_of_le b.2.isLt (Finset.single_le_sum (fun i _ => Nat.zero_le (lam i)) (mem_univ b.1))

/-- pigeonhole for the Garnir relation -/
theorem pig (A B : Finset (Box lam)) (j j' : ℕ) (hA : ∀ b ∈ A, b.2.val = j)
    (hB : ∀ b ∈ B, b.2.val = j') (hjj : j < j')
    (hcard : (univ.filter (fun i' : Fin s => j < lam i')).card < A.card + B.card) :
    ∀ p : Perm (Box lam), ColPres p → ∃ x y, p x ∈ A ∧ p y ∈ B ∧ x.1 = y.1 ∧ x ≠ y := by
  classical
  intro p hp
  set ZA := univ.filter (fun x => p x ∈ A)
  set ZB := univ.filter (fun x => p x ∈ B)
  have hZA : ZA.card = A.card := Finset.card_equiv p (fun x => by simp [ZA])
  have hZB : ZB.card = B.card := Finset.card_equiv p (fun x => by simp [ZB])
  have colA : ∀ x ∈ ZA, x.2.val = j := by
    intro x hx
    simp only [ZA, mem_filter, mem_univ, true_and] at hx
    rw [← hp x]; exact hA _ hx
  have colB : ∀ x ∈ ZB, x.2.val = j' := by
    intro x hx
    simp only [ZB, mem_filter, mem_univ, true_and] at hx
    rw [← hp x]; exact hB _ hx
  have injA : Set.InjOn Sigma.fst (ZA : Set (Box lam)) := by
    intro x hx y hy h
    exact box_ext h ((colA x hx).trans (colA y hy).symm)
  have injB : Set.InjOn Sigma.fst (ZB : Set (Box lam)) := by
    intro x hx y hy h
    exact box_ext h ((colB x hx).trans (colB y hy).symm)
  have h1 : ZA.image Sigma.fst ⊆ univ.filter (fun i' : Fin s => j < lam i') := by
    intro i hi
    simp only [mem_image] at hi
    obtain ⟨x, hx, rfl⟩ := hi
    simp only [mem_filter, mem_univ, true_and]
    have := x.2.isLt
    rw [colA x hx] at this
    exact this
  have h2 : ZB.image Sigma.fst ⊆ univ.filter (fun i' : Fin s => j < lam i') := by
    intro i hi
    simp only [mem_image] at hi
    obtain ⟨x, hx, rfl⟩ := hi
    simp only [mem_filter, mem_univ, true_and]
    have := x.2.isLt
    rw [colB x hx] at this
    omega
  have hc : (univ.filter (fun i' : Fin s => j < lam i')).card <
      (ZA.image Sigma.fst).card + (ZB.image Sigma.fst).card := by
    rw [card_image_of_injOn injA, card_image_of_injOn injB, hZA, hZB]; exact hcard
  obtain ⟨i, hi⟩ := Finset.inter_nonempty_of_card_lt_card_add_card h1 h2 hc
  simp only [mem_inter, mem_image] at hi
  obtain ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩ := hi
  refine ⟨x, y, ?_, ?_, hxy.symm, ?_⟩
  · simpa [ZA] using hx
  · simpa [ZB] using hy
  · intro h
    have e1 := colA x hx
    have e2 := colB y hy
    rw [h] at e1
    omega

theorem sum_lt_of_threshold (A X : Finset (Box lam)) (f : Box lam → ℕ) (c : ℕ)
    (hA : ∀ x ∈ A, c + 1 ≤ f x) (hXA : ∀ x ∈ X \ A, f x ≤ c) (hcard : X.card = A.card)
    (hne : X ≠ A) : ∑ x ∈ X, f x < ∑ x ∈ A, f x := by
  classical
  have e1 := Finset.sum_sdiff (f := f) (Finset.inter_subset_left : X ∩ A ⊆ X)
  have e2 := Finset.sum_sdiff (f := f) (Finset.inter_subset_left : A ∩ X ⊆ A)
  rw [Finset.sdiff_inter_self_left] at e1 e2
  rw [Finset.inter_comm] at e2
  have c1 := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : X ∩ A ⊆ X)
  have c2 := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : A ∩ X ⊆ A)
  rw [Finset.sdiff_inter_self_left] at c1 c2
  rw [Finset.inter_comm] at c2
  have hk : (X \ A).card = (A \ X).card := by omega
  have hpos : 0 < (A \ X).card := by
    rw [Finset.card_pos]
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    exact hne (Finset.eq_of_subset_of_card_le h (by omega)).symm
  have s1 : ∑ x ∈ X \ A, f x ≤ (X \ A).card * c := by
    have := Finset.sum_le_card_nsmul (X \ A) f c hXA
    simpa using this
  have s2 : (A \ X).card * (c + 1) ≤ ∑ x ∈ A \ X, f x := by
    have := Finset.card_nsmul_le_sum (A \ X) f (c + 1) (fun x hx => hA x (Finset.mem_sdiff.mp hx).1)
    simpa using this
  have : (X \ A).card * c < (A \ X).card * (c + 1) := by
    rw [hk]; nlinarith
  omega

theorem row_mono_of_adj (w : Word lam r)
    (h : ∀ (i : Fin s) (j : ℕ) (hj : j + 1 < lam i),
      w ⟨i, ⟨j, by omega⟩⟩ ≤ w ⟨i, ⟨j + 1, hj⟩⟩) :
    ∀ b b' : Box lam, b.1 = b'.1 → b.2.val ≤ b'.2.val → w b ≤ w b' := by
  have key : ∀ (i : Fin s) (j d : ℕ) (hj : j + d < lam i),
      w ⟨i, ⟨j, by omega⟩⟩ ≤ w ⟨i, ⟨j + d, hj⟩⟩ := by
    intro i j d
    induction d with
    | zero => intro hj; exact le_refl _
    | succ d ih => intro hj; exact le_trans (ih (by omega)) (h i (j + d) (by omega))
  rintro ⟨i, j⟩ ⟨i', j'⟩ h1 h2
  simp only at h1 h2
  subst h1
  obtain ⟨j, hj⟩ := j
  obtain ⟨j', hj'⟩ := j'
  simp only at h2
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h2
  exact key i j d hj'

end OMA.P_mo_422489

namespace OMA.P_mo_422489

open Finset Equiv

variable {s r : ℕ} {lam : Fin s → ℕ}

/-- the span of the semistandard columns over `ℚ` -/
def SSpan (lam : Fin s → ℕ) (r : ℕ) : Submodule ℚ (RowCount lam r → ℚ) :=
  Submodule.span ℚ (Set.range (fun t : {t : Word lam r // IsSSYT t} => colv ℚ t.1))

theorem colPres_swap {b1 b2 : Box lam} (hcol : b1.2.val = b2.2.val) : ColPres (swap b1 b2) := by
  intro b
  rcases eq_or_ne b b1 with rfl | h1
  · rw [swap_apply_left]; exact hcol.symm
  rcases eq_or_ne b b2 with rfl | h2
  · rw [swap_apply_right]; exact hcol
  rw [swap_apply_of_ne_of_ne h1 h2]

theorem colSum_comp_colPres (N : ℕ) (w : Word lam r) (q : Perm (Box lam)) (hq : ColPres q) :
    colSum N (w ∘ q) = colSum N w := by
  funext k
  simp only [colSum]
  apply Finset.sum_equiv q
  · intro b; simp only [mem_filter, mem_univ, true_and, hq b]
  · intro b _; rfl

theorem psi_swap_lt (w : Word lam r) (b1 b2 : Box lam) (hlt : b1.1 < b2.1) (hw : w b2 < w b1) :
    psi (w ∘ swap b1 b2) < psi w := by
  have hne : b1 ≠ b2 := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  have key : ∀ v : Word lam r, (psi v : ℤ) = ∑ b, ((v b).val : ℤ) * ((s : ℤ) - b.1.val) := by
    intro v
    simp only [psi]
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro b _
    rw [Nat.cast_mul, Nat.cast_sub (le_of_lt b.1.isLt)]
  have hd : (psi (w ∘ swap b1 b2) : ℤ) - psi w =
      ∑ b, (((w (swap b1 b2 b)).val : ℤ) - (w b).val) * ((s : ℤ) - b.1.val) := by
    rw [key, key, ← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro b _
    simp only [Function.comp_apply]
    ring
  rw [Fintype.sum_eq_add b1 b2 hne] at hd
  · rw [swap_apply_left, swap_apply_right] at hd
    have h1 : ((w b2).val : ℤ) < (w b1).val := by exact_mod_cast hw
    have h2 : (b1.1.val : ℤ) < b2.1.val := by exact_mod_cast hlt
    have : (psi (w ∘ swap b1 b2) : ℤ) - psi w < 0 := by
      rw [hd]; nlinarith
    omega
  · rintro b ⟨h1, h2⟩
    rw [swap_apply_of_ne_of_ne h1 h2]; ring

theorem skey_lt_of_psi (v w : Word lam r) (h1 : colSum (∑ i, lam i) v = colSum (∑ i, lam i) w)
    (h2 : psi v < psi w) : skey v < skey w := by
  simp only [skey]
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨by rw [h1], h2⟩)

theorem skey_lt_of_colSum (v w : Word lam r)
    (h : toLex (colSum (∑ i, lam i) v) < toLex (colSum (∑ i, lam i) w)) : skey v < skey w := by
  simp only [skey]
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)

theorem maps_union {A B : Finset (Box lam)} {σ : Perm (Box lam)}
    (hσ : ∀ b, b ∉ A ∪ B → σ b = b) {b : Box lam} (hb : b ∈ A ∪ B) : σ b ∈ A ∪ B := by
  by_contra h
  have := hσ (σ b) h
  have e : σ b = b := σ.injective this
  rw [e] at h
  exact h hb

theorem colPres_of_stab (A B : Finset (Box lam)) (j j' : ℕ) (hA : ∀ b ∈ A, b.2.val = j)
    (hB : ∀ b ∈ B, b.2.val = j') (hAB : Disjoint A B) (σ : Perm (Box lam))
    (hσ : ∀ b, b ∉ A ∪ B → σ b = b) (hσA : ∀ a ∈ A, σ a ∈ A) : ColPres σ := by
  classical
  intro b
  by_cases hb : b ∈ A
  · rw [hA _ (hσA b hb), hA b hb]
  by_cases hb' : b ∈ B
  · have h1 : σ b ∈ A ∪ B := maps_union hσ (mem_union_right _ hb')
    have himg : A.image σ = A := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [mem_image] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        exact hσA a ha
      · rw [card_image_of_injective _ σ.injective]
    have h2 : σ b ∉ A := by
      intro h
      rw [← himg] at h
      simp only [mem_image] at h
      obtain ⟨a, ha, he⟩ := h
      have := σ.injective he
      rw [this] at ha
      exact hb ha
    have h3 : σ b ∈ B := by
      rcases mem_union.mp h1 with h | h
      · exact absurd h h2
      · exact h
    rw [hB _ h3, hB b hb']
  · rw [hσ b (by simp [hb, hb'])]

theorem garnir_step (hlam : Antitone lam) (w : Word lam r)
    (hcs : ∀ b b' : Box lam, b.2.val = b'.2.val → b.1 < b'.1 → w b < w b')
    (i : Fin s) (j : ℕ) (hj : j + 1 < lam i)
    (hv : w ⟨i, ⟨j + 1, hj⟩⟩ < w ⟨i, ⟨j, by omega⟩⟩) :
    ∃ (S : Finset (Perm (Box lam))) (c : Perm (Box lam) → ℚ),
      colv ℚ w = ∑ σ ∈ S, c σ • colv ℚ (w ∘ σ) ∧ ∀ σ ∈ S, skey (w ∘ σ) < skey w := by
  classical
  set A := univ.filter (fun b : Box lam => b.2.val = j ∧ i ≤ b.1) with hAdef
  set B := univ.filter (fun b : Box lam => b.2.val = j + 1 ∧ b.1 ≤ i) with hBdef
  have hA : ∀ b ∈ A, b.2.val = j := fun b hb => (mem_filter.mp hb).2.1
  have hB : ∀ b ∈ B, b.2.val = j + 1 := fun b hb => (mem_filter.mp hb).2.1
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro b h1 h2
    have := (hA b h1).symm.trans (hB b h2)
    omega
  -- cardinality bound for the pigeonhole
  have hcardA : (univ.filter (fun i' : Fin s => j < lam i' ∧ i ≤ i')).card ≤ A.card := by
    refine le_trans (card_le_card ?_) (card_image_le (s := A) (f := Sigma.fst))
    intro i' hi'
    simp only [mem_filter, mem_univ, true_and] at hi'
    simp only [mem_image]
    exact ⟨⟨i', ⟨j, hi'.1⟩⟩, by simp [hAdef, hi'.2], rfl⟩
  have hcardB : (Iic i).card ≤ B.card := by
    refine le_trans (card_le_card ?_) (card_image_le (s := B) (f := Sigma.fst))
    intro i' hi'
    rw [mem_Iic] at hi'
    simp only [mem_image]
    have : j + 1 < lam i' := lt_of_lt_of_le hj (hlam hi')
    exact ⟨⟨i', ⟨j + 1, this⟩⟩, by simp [hBdef, hi'], rfl⟩
  have hU : (univ.filter (fun i' : Fin s => j < lam i')).card < A.card + B.card := by
    have hsub : univ.filter (fun i' : Fin s => j < lam i') ⊆
        Iio i ∪ univ.filter (fun i' : Fin s => j < lam i' ∧ i ≤ i') := by
      intro i' hi'
      simp only [mem_filter, mem_univ, true_and] at hi'
      rcases lt_or_ge i' i with h | h
      · exact mem_union_left _ (mem_Iio.mpr h)
      · exact mem_union_right _ (by simp [hi', h])
    have := (card_le_card hsub).trans (card_union_le _ _)
    rw [Fin.card_Iio] at this
    rw [Fin.card_Iic] at hcardB
    omega
  have hpig := pig A B j (j + 1) hA hB (by omega) hU
  have G : ∀ u, ∑ σ ∈ univ.filter (fun σ : Perm (Box lam) => ∀ b, b ∉ A ∪ B → σ b = b),
      ((Perm.sign σ : ℤ) : ℚ) * schurMap ℚ lam r u (w ∘ σ) = 0 :=
    fun u => garnir ℚ A B w u hpig hAB
  set SAB := univ.filter (fun σ : Perm (Box lam) => ∀ b, b ∉ A ∪ B → σ b = b) with hSAB
  have Gv : ∑ σ ∈ SAB, ((Perm.sign σ : ℤ) : ℚ) • colv ℚ (w ∘ σ) = 0 := by
    funext u
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, colv, Pi.zero_apply]
    exact G u
  set S1 := SAB.filter (fun σ => ∀ a ∈ A, σ a ∈ A) with hS1
  set S2 := SAB.filter (fun σ => ¬ ∀ a ∈ A, σ a ∈ A) with hS2
  rw [← Finset.sum_filter_add_sum_filter_not SAB (fun σ => ∀ a ∈ A, σ a ∈ A)] at Gv
  have hS1v : ∑ σ ∈ S1, ((Perm.sign σ : ℤ) : ℚ) • colv ℚ (w ∘ σ) = (S1.card : ℚ) • colv ℚ w := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_smul]
    apply sum_congr rfl
    intro σ hσ
    simp only [hS1, hSAB, mem_filter, mem_univ, true_and] at hσ
    have hcp := colPres_of_stab A B j (j + 1) hA hB hAB σ hσ.1 hσ.2
    rw [colv_comp_colPres ℚ w σ hcp, smul_smul, sign_cast_sq, Nat.cast_one]
  have h1mem : (1 : Perm (Box lam)) ∈ S1 := by
    simp [hS1, hSAB]
  have hcard1 : (S1.card : ℚ) ≠ 0 := by
    have : 0 < S1.card := Finset.card_pos.mpr ⟨1, h1mem⟩
    exact_mod_cast this.ne'
  refine ⟨S2, fun σ => -((S1.card : ℚ)⁻¹ * ((Perm.sign σ : ℤ) : ℚ)), ?_, ?_⟩
  · have e : (S1.card : ℚ) • colv ℚ w = -∑ σ ∈ S2, ((Perm.sign σ : ℤ) : ℚ) • colv ℚ (w ∘ σ) := by
      rw [← hS1v]; exact eq_neg_of_add_eq_zero_left Gv
    have : colv ℚ w = (S1.card : ℚ)⁻¹ • ((S1.card : ℚ) • colv ℚ w) := by
      rw [smul_smul, inv_mul_cancel₀ hcard1, one_smul]
    rw [this, e, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro σ _
    rw [smul_smul, neg_smul]
  · intro σ hσ
    simp only [hS2, hSAB, mem_filter, mem_univ, true_and] at hσ
    obtain ⟨hfix, hnot⟩ := hσ
    apply skey_lt_of_colSum
    have hjN : j < ∑ i, lam i := col_lt_N (⟨i, ⟨j, by omega⟩⟩ : Box lam)
    refine ⟨⟨j, hjN⟩, ?_, ?_⟩
    · intro k hk
      simp only [colSum]
      apply sum_congr rfl
      intro b hb
      simp only [mem_filter, mem_univ, true_and] at hb
      have hk' : k.val < j := hk
      have : b ∉ A ∪ B := by
        intro h
        rcases mem_union.mp h with h | h
        · have := hA b h; omega
        · have := hB b h; omega
      simp only [Function.comp_apply, hfix b this]
    · show colSum (∑ i, lam i) (w ∘ σ) ⟨j, hjN⟩ < colSum (∑ i, lam i) w ⟨j, hjN⟩
      simp only [colSum]
      set C := univ.filter (fun b : Box lam => b.2.val = j) with hC
      have hAC : A ⊆ C := by
        intro b hb; simp only [hC, mem_filter, mem_univ, true_and]; exact hA b hb
      rw [← Finset.sum_sdiff hAC, ← Finset.sum_sdiff hAC (f := fun b => (w b).val)]
      have e1 : ∑ x ∈ C \ A, ((w ∘ ⇑σ) x).val = ∑ x ∈ C \ A, (w x).val := by
        apply sum_congr rfl
        intro b hb
        rw [mem_sdiff] at hb
        have hbB : b ∉ B := by
          intro h
          have h1 := hB b h
          have h2 : b.2.val = j := by simpa [hC] using hb.1
          omega
        have : b ∉ A ∪ B := by
          intro h; rcases mem_union.mp h with h | h
          · exact hb.2 h
          · exact hbB h
        simp only [Function.comp_apply, hfix b this]
      rw [e1, add_lt_add_iff_left]
      have e2 : ∑ x ∈ A, ((w ∘ ⇑σ) x).val = ∑ x ∈ A.image σ, (w x).val := by
        rw [Finset.sum_image (fun x _ y _ h => σ.injective h)]
        rfl
      rw [e2]
      set c := (w ⟨i, ⟨j + 1, hj⟩⟩).val with hc
      have hv' : c < (w ⟨i, ⟨j, by omega⟩⟩).val := hv
      apply sum_lt_of_threshold A (A.image σ) (fun x => (w x).val) c
      · intro x hx
        have hx1 := hA x hx
        have hx2 : i ≤ x.1 := (mem_filter.mp hx).2.2
        rcases eq_or_lt_of_le hx2 with h | h
        · have : x = ⟨i, ⟨j, by omega⟩⟩ := box_ext h.symm hx1
          rw [this]; omega
        · have := hcs ⟨i, ⟨j, by omega⟩⟩ x hx1.symm h
          have : (w ⟨i, ⟨j, by omega⟩⟩).val < (w x).val := this
          omega
      · intro x hx
        rw [mem_sdiff, mem_image] at hx
        obtain ⟨⟨a, ha, rfl⟩, hnA⟩ := hx
        have hu := maps_union hfix (mem_union_left B ha)
        have hxB : σ a ∈ B := by
          rcases mem_union.mp hu with h | h
          · exact absurd h hnA
          · exact h
        have hx1 := hB _ hxB
        have hx2 : (σ a).1 ≤ i := (mem_filter.mp hxB).2.2
        rcases eq_or_lt_of_le hx2 with h | h
        · have : σ a = ⟨i, ⟨j + 1, hj⟩⟩ := box_ext h hx1
          simp only [this, hc, le_refl]
        · have := hcs (σ a) ⟨i, ⟨j + 1, hj⟩⟩ hx1 h
          have : (w (σ a)).val < c := this
          omega
      · exact card_image_of_injective _ σ.injective
      · intro h
        apply hnot
        intro a ha
        rw [← h]
        exact mem_image_of_mem σ ha

end OMA.P_mo_422489


namespace OMA.P_mo_422489

open Finset Equiv

variable {s r : ℕ} {lam : Fin s → ℕ}

/-- straightening over `ℚ`: every column lies in the span of the semistandard columns -/
theorem straighten (hlam : Antitone lam) (w : Word lam r) : colv ℚ w ∈ SSpan lam r := by
  suffices H : ∀ k, ∀ w : Word lam r, skey w = k → colv ℚ w ∈ SSpan lam r from H _ w rfl
  intro k
  induction k using WellFoundedLT.induction with
  | _ k ih =>
  intro w hk
  have IH : ∀ v : Word lam r, skey v < skey w → colv ℚ v ∈ SSpan lam r :=
    fun v hv => ih (skey v) (hk ▸ hv) v rfl
  by_cases hrep : ∃ b1 b2 : Box lam, b1 ≠ b2 ∧ b1.2.val = b2.2.val ∧ w b1 = w b2
  · obtain ⟨b1, b2, hne, hc, hw⟩ := hrep
    have : colv ℚ w = 0 := funext fun u => schurMap_eq_zero_of_rep ℚ u w b1 b2 hne hc hw
    rw [this]; exact Submodule.zero_mem _
  by_cases hinv : ∃ b1 b2 : Box lam, b1.2.val = b2.2.val ∧ b1.1 < b2.1 ∧ w b2 < w b1
  · obtain ⟨b1, b2, hc, hlt, hw⟩ := hinv
    have hne : b1 ≠ b2 := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have e := colv_comp_colPres ℚ w (swap b1 b2) (colPres_swap hc)
    rw [Perm.sign_swap hne] at e
    have : colv ℚ w = (-1 : ℚ) • colv ℚ (w ∘ swap b1 b2) := by
      rw [e, smul_smul]; simp
    rw [this]
    apply Submodule.smul_mem
    apply IH
    apply skey_lt_of_psi
    · exact colSum_comp_colPres _ w _ (colPres_swap hc)
    · exact psi_swap_lt w b1 b2 hlt hw
  have hcs : ∀ b b' : Box lam, b.2.val = b'.2.val → b.1 < b'.1 → w b < w b' := by
    intro b b' hc hlt
    rcases lt_trichotomy (w b) (w b') with h | h | h
    · exact h
    · exact absurd ⟨b, b', fun e => by rw [e] at hlt; exact lt_irrefl _ hlt, hc, h⟩ hrep
    · exact absurd ⟨b, b', hc, hlt, h⟩ hinv
  by_cases hss : IsSSYT w
  · exact Submodule.subset_span ⟨⟨w, hss⟩, rfl⟩
  have hadj : ∃ (i : Fin s) (j : ℕ) (hj : j + 1 < lam i),
      w ⟨i, ⟨j + 1, hj⟩⟩ < w ⟨i, ⟨j, by omega⟩⟩ := by
    by_contra hno
    apply hss
    refine ⟨row_mono_of_adj w (fun i j hj => not_lt.mp (fun h => hno ⟨i, j, hj, h⟩)), hcs⟩
  obtain ⟨i, j, hj, hv⟩ := hadj
  obtain ⟨S, c, he, hlt⟩ := garnir_step hlam w hcs i j hj hv
  rw [he]
  exact Submodule.sum_mem _ (fun σ hσ => Submodule.smul_mem _ _ (IH _ (hlt σ hσ)))

/-! ## The triangular minor -/

def rowSum (v : Word lam r) : Fin s → ℕ := fun i => ∑ j : Fin (lam i), (v ⟨i, j⟩).val

theorem rowSum_eq_of_rowCount (v v' : Word lam r) (h : rowCount v = rowCount v') :
    rowSum v = rowSum v' := by
  funext i
  simp only [rowSum]
  have key : ∀ x : Word lam r, ∑ j : Fin (lam i), (x ⟨i, j⟩).val =
      ∑ a : Fin r, (rowCount x i a).val * a.val := by
    intro x
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun j => x ⟨i, j⟩) (t := univ)
      (fun _ _ => mem_univ _)]
    apply sum_congr rfl
    intro a _
    rw [Finset.sum_congr rfl (fun j hj => by rw [(mem_filter.mp hj).2]), sum_const, smul_eq_mul]
    simp [rowCount]
  rw [key, key, h]

/-- for a semistandard `t` and a column permutation `p ≠ 1`, the row sums of `t ∘ p` are
lexicographically larger -/
theorem rowSum_lt (t : Word lam r) (ht : IsSSYT t) (p : Perm (Box lam)) (hp : ColPres p)
    (hne : p ≠ 1) : toLex (rowSum t) < toLex (rowSum (t ∘ p)) := by
  classical
  -- first row containing a moved box
  have hex : ∃ i : Fin s, ∃ j : Fin (lam i), p ⟨i, j⟩ ≠ ⟨i, j⟩ := by
    by_contra h
    apply hne
    apply Equiv.ext
    intro b
    obtain ⟨i, j⟩ := b
    by_contra h'
    exact h ⟨i, j, h'⟩
  let i0 := Finset.min' (univ.filter (fun i : Fin s => ∃ j : Fin (lam i), p ⟨i, j⟩ ≠ ⟨i, j⟩))
    (by obtain ⟨i, hi⟩ := hex; exact ⟨i, by simp [hi]⟩)
  have hi0 : ∃ j : Fin (lam i0), p ⟨i0, j⟩ ≠ ⟨i0, j⟩ := by
    have := Finset.min'_mem (univ.filter (fun i : Fin s => ∃ j : Fin (lam i), p ⟨i, j⟩ ≠ ⟨i, j⟩))
      (by obtain ⟨i, hi⟩ := hex; exact ⟨i, by simp [hi]⟩)
    simpa using this
  have hbelow : ∀ i < i0, ∀ j : Fin (lam i), p ⟨i, j⟩ = ⟨i, j⟩ := by
    intro i hi j
    by_contra h
    have := Finset.min'_le (univ.filter (fun i : Fin s => ∃ j : Fin (lam i), p ⟨i, j⟩ ≠ ⟨i, j⟩))
      i (by simp only [mem_filter, mem_univ, true_and]; exact ⟨j, h⟩)
    exact absurd hi (not_lt.mpr this)
  -- boxes in rows ≥ i0 are sent to rows ≥ i0
  have hge : ∀ b : Box lam, i0 ≤ b.1 → i0 ≤ (p b).1 := by
    intro b hb
    by_contra h
    rw [not_le] at h
    have hfix := hbelow (p b).1 h (p b).2
    have : p (p b) = p b := hfix
    have := p.injective this
    rw [this] at h
    exact absurd hb (not_le.mpr h)
  refine ⟨i0, ?_, ?_⟩
  · intro i hi
    show rowSum t i = rowSum (t ∘ p) i
    simp only [rowSum]
    apply sum_congr rfl
    intro j _
    simp only [Function.comp_apply, hbelow i hi j]
  · show rowSum t i0 < rowSum (t ∘ p) i0
    simp only [rowSum]
    obtain ⟨j0, hj0⟩ := hi0
    apply Finset.sum_lt_sum
    · intro j _
      have hrow : i0 ≤ (p ⟨i0, j⟩).1 := hge _ le_rfl
      have hcol : (p ⟨i0, j⟩).2.val = j.val := hp _
      rcases eq_or_lt_of_le hrow with h | h
      · have : p ⟨i0, j⟩ = ⟨i0, j⟩ := box_ext h.symm hcol
        simp [this]
      · have := ht.2 ⟨i0, j⟩ (p ⟨i0, j⟩) hcol.symm h
        exact le_of_lt this
    · refine ⟨j0, mem_univ _, ?_⟩
      have hrow : i0 ≤ (p ⟨i0, j0⟩).1 := hge _ le_rfl
      have hcol : (p ⟨i0, j0⟩).2.val = j0.val := hp _
      rcases eq_or_lt_of_le hrow with h | h
      · exact absurd (box_ext h.symm hcol) hj0
      · exact ht.2 ⟨i0, j0⟩ (p ⟨i0, j0⟩) hcol.symm h

end OMA.P_mo_422489

namespace OMA.P_mo_422489

open Finset Equiv

variable {s r : ℕ} {lam : Fin s → ℕ}

/-- monotone maps with equal fibre sizes are equal -/
theorem eq_of_monotone_fiber {m : ℕ} (f g : Fin m → Fin r) (hf : Monotone f) (hg : Monotone g)
    (h : ∀ a, (univ.filter (fun j => f j = a)).card = (univ.filter (fun j => g j = a)).card) :
    f = g := by
  classical
  have N : ∀ (F : Fin m → Fin r), Monotone F → ∀ j a, F j < a ↔
      j.val < (univ.filter (fun j' => F j' < a)).card := by
    intro F hF j a
    constructor
    · intro hj
      have hsub : Iic j ⊆ univ.filter (fun j' => F j' < a) := by
        intro j' hj'
        simp only [mem_filter, mem_univ, true_and]
        exact lt_of_le_of_lt (hF (mem_Iic.mp hj')) hj
      have := card_le_card hsub
      rw [Fin.card_Iic] at this
      omega
    · intro hj
      by_contra hc
      rw [not_lt] at hc
      have hsub : univ.filter (fun j' => F j' < a) ⊆ Iio j := by
        intro j' hj'
        simp only [mem_filter, mem_univ, true_and] at hj'
        rw [mem_Iio]
        by_contra h'
        rw [not_lt] at h'
        exact absurd (lt_of_lt_of_le hj' (le_trans hc (hF h'))) (lt_irrefl _)
      have := card_le_card hsub
      rw [Fin.card_Iio] at this
      omega
  have hN : ∀ a, (univ.filter (fun j' => f j' < a)).card = (univ.filter (fun j' => g j' < a)).card := by
    intro a
    rw [card_eq_sum_card_fiberwise (f := f) (t := Iio a) (fun j hj => by simpa using hj),
      card_eq_sum_card_fiberwise (f := g) (t := Iio a) (fun j hj => by simpa using hj)]
    apply sum_congr rfl
    intro a' ha'
    rw [mem_Iio] at ha'
    have e1 : (univ.filter (fun j' => f j' < a)).filter (fun j => f j = a') =
        univ.filter (fun j => f j = a') := by
      ext j; simp only [mem_filter, mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ ha', h⟩
    have e2 : (univ.filter (fun j' => g j' < a)).filter (fun j => g j = a') =
        univ.filter (fun j => g j = a') := by
      ext j; simp only [mem_filter, mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ ha', h⟩
    rw [e1, e2, h]
  funext j
  rcases lt_trichotomy (f j) (g j) with hlt | heq | hgt
  · have := (N f hf j (g j)).mp hlt
    rw [hN] at this
    exact absurd ((N g hg j (g j)).mpr this) (lt_irrefl _)
  · exact heq
  · have := (N g hg j (f j)).mp hgt
    rw [← hN] at this
    exact absurd ((N f hf j (f j)).mpr this) (lt_irrefl _)

instance (w : Word lam r) : Decidable (IsSSYT w) := by
  unfold IsSSYT; infer_instance

/-- the semistandard words -/
abbrev SS (lam : Fin s → ℕ) (r : ℕ) := {t : Word lam r // IsSSYT t}

theorem ssyt_eq_of_rowCount (a b : SS lam r) (h : rowCount a.1 = rowCount b.1) : a = b := by
  apply Subtype.ext
  funext x
  obtain ⟨i, j⟩ := x
  have := eq_of_monotone_fiber (fun j => a.1 ⟨i, j⟩) (fun j => b.1 ⟨i, j⟩)
    (fun j j' hjj => a.2.1 ⟨i, j⟩ ⟨i, j'⟩ rfl hjj) (fun j j' hjj => b.2.1 ⟨i, j⟩ ⟨i, j'⟩ rfl hjj)
    (fun c => by
      have := congrArg (fun F => (F i c).val) h
      simpa [rowCount] using this)
  exact congrFun this j

/-- the square minor on semistandard rows and columns -/
def Mtri (K : Type) [CommRing K] : Matrix (SS lam r) (SS lam r) K :=
  fun a b => schurMap K lam r (rowCount a.1) b.1

theorem Mtri_eq_zero (K : Type) [CommRing K] (a b : SS lam r)
    (h : toLex (rowSum a.1) < toLex (rowSum b.1)) : Mtri K a b = 0 := by
  simp only [Mtri]
  rw [schurMap_eq]
  apply Finset.sum_eq_zero
  intro p hp
  exfalso
  simp only [mem_filter, mem_univ, true_and] at hp
  have hrs := rowSum_eq_of_rowCount _ _ hp.2
  by_cases h1 : p = 1
  · subst h1
    have : rowCount b.1 = rowCount a.1 := by simpa using hp.2
    rw [ssyt_eq_of_rowCount b a this] at h
    exact lt_irrefl _ h
  · have := rowSum_lt b.1 b.2 p hp.1 h1
    rw [hrs] at this
    exact lt_asymm h this

theorem Mtri_diag (K : Type) [CommRing K] (a : SS lam r) : Mtri K a a = 1 := by
  simp only [Mtri]
  rw [schurMap_eq]
  have : univ.filter (fun p : Perm (Box lam) =>
      (∀ b, (p b).2.val = b.2.val) ∧ rowCount (a.1 ∘ ⇑p) = rowCount a.1) = {1} := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hp
      by_contra h1
      have := rowSum_lt a.1 a.2 p hp.1 h1
      rw [rowSum_eq_of_rowCount _ _ hp.2] at this
      exact lt_irrefl _ this
    · rintro rfl
      exact ⟨fun b => rfl, rfl⟩
  rw [this, sum_singleton]
  simp

theorem Mtri_offdiag (K : Type) [CommRing K] (a b : SS lam r) (hab : a ≠ b)
    (h : rowSum a.1 = rowSum b.1) : Mtri K a b = 0 := by
  simp only [Mtri]
  rw [schurMap_eq]
  apply Finset.sum_eq_zero
  intro p hp
  exfalso
  simp only [mem_filter, mem_univ, true_and] at hp
  have hrs := rowSum_eq_of_rowCount _ _ hp.2
  by_cases h1 : p = 1
  · subst h1
    have : rowCount b.1 = rowCount a.1 := by simpa using hp.2
    exact hab (ssyt_eq_of_rowCount b a this).symm
  · have := rowSum_lt b.1 b.2 p hp.1 h1
    rw [hrs, h] at this
    exact lt_irrefl _ this

theorem det_Mtri (K : Type) [CommRing K] : (@Mtri s r lam K _).det = 1 := by
  classical
  have hbt : (@Mtri s r lam K _).BlockTriangular
      (fun t : SS lam r => OrderDual.toDual (toLex (rowSum t.1))) := by
    intro a b hba
    exact Mtri_eq_zero K a b hba
  rw [hbt.det]
  apply Finset.prod_eq_one
  intro k _
  have : (@Mtri s r lam K _).toSquareBlock
      (fun t : SS lam r => OrderDual.toDual (toLex (rowSum t.1))) k = 1 := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    rw [Matrix.one_apply]
    show Mtri K a b = _
    by_cases hab : a = b
    · subst hab; rw [if_pos rfl]; exact Mtri_diag K a
    · have hne : (⟨a, ha⟩ : {t : SS lam r // OrderDual.toDual (toLex (rowSum t.1)) = k}) ≠
          ⟨b, hb⟩ := fun h => hab (congrArg Subtype.val h)
      rw [if_neg hne]
      apply Mtri_offdiag K a b hab
      have := ha.trans hb.symm
      simpa using this
  rw [this, Matrix.det_one]

end OMA.P_mo_422489

namespace OMA.P_mo_422489

open Finset Equiv Matrix

variable {s r : ℕ} {lam : Fin s → ℕ}

theorem schurMap_map (K : Type) [CommRing K] :
    schurMap K lam r = (schurMap ℤ lam r).map (Int.castRingHom K) := by
  ext u w
  simp only [Matrix.map_apply, schurMap, map_sum]
  apply sum_congr rfl
  intro p _
  split_ifs <;> simp

/-- semistandard rows of the Schur map -/
def Ysub (K : Type) [CommRing K] : Matrix (SS lam r) (Word lam r) K :=
  (schurMap K lam r).submatrix (fun t => rowCount t.1) id

/-- semistandard columns of the Schur map -/
def Ycol (K : Type) [CommRing K] : Matrix (RowCount lam r) (SS lam r) K :=
  (schurMap K lam r).submatrix id Subtype.val

/-- coordinates of all columns in the semistandard columns -/
def Cmat (K : Type) [CommRing K] : Matrix (SS lam r) (Word lam r) K :=
  fun t w => ∑ a, (@Mtri s r lam K _).adjugate t a * Ysub K a w

theorem adj_mul_Mtri (K : Type) [CommRing K] :
    (@Mtri s r lam K _).adjugate * Mtri K = 1 := by
  rw [Matrix.adjugate_mul, det_Mtri, one_smul]

theorem Cmat_ss (K : Type) [CommRing K] (t t' : SS lam r) :
    (@Cmat s r lam K _) t t'.1 = if t = t' then 1 else 0 := by
  have := congrFun (congrFun (adj_mul_Mtri (lam := lam) (r := r) K) t) t'
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  rw [← this]
  rfl

theorem Mtri_map (K : Type) [CommRing K] :
    (Mtri ℤ).map (Int.castRingHom K) = (@Mtri s r lam K _) := by
  ext a b
  simp only [Mtri, Matrix.map_apply]
  rw [schurMap_map K]
  rfl

theorem Cmat_map (K : Type) [CommRing K] (t : SS lam r) (w : Word lam r) :
    (@Cmat s r lam K _) t w = ((Cmat ℤ t w : ℤ) : K) := by
  have hadj := RingHom.map_adjugate (Int.castRingHom K) (@Mtri s r lam ℤ _)
  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Mtri_map K] at hadj
  simp only [Cmat, Int.cast_sum, Int.cast_mul]
  apply sum_congr rfl
  intro a _
  have e1 := congrFun (congrFun hadj t) a
  simp only [Matrix.map_apply, eq_intCast] at e1
  rw [← e1]
  congr 1
  simp only [Ysub, Matrix.submatrix_apply, id]
  rw [schurMap_map K]
  simp

theorem factor_Q (hlam : Antitone lam) (u : RowCount lam r) (w : Word lam r) :
    schurMap ℚ lam r u w = ∑ t : SS lam r, schurMap ℚ lam r u t.1 * Cmat ℚ t w := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp (straighten hlam w)
  have hrow : (Mtri ℚ) *ᵥ c = fun a => Ysub ℚ a w := by
    funext a
    have := congrFun hc (rowCount a.1)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, colv] at this
    simp only [Matrix.mulVec, dotProduct, Mtri, Ysub, Matrix.submatrix_apply, id]
    rw [← this]
    apply sum_congr rfl
    intro t _
    ring
  have hcv : c = (Mtri ℚ).adjugate *ᵥ (fun a => Ysub ℚ a w) := by
    rw [← hrow, Matrix.mulVec_mulVec, adj_mul_Mtri, Matrix.one_mulVec]
  have hu := congrFun hc u
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, colv] at hu
  rw [← hu]
  apply sum_congr rfl
  intro t _
  rw [hcv]
  simp only [Matrix.mulVec, dotProduct, Cmat]
  ring

theorem factor_Z (hlam : Antitone lam) (u : RowCount lam r) (w : Word lam r) :
    schurMap ℤ lam r u w = ∑ t : SS lam r, schurMap ℤ lam r u t.1 * Cmat ℤ t w := by
  have h := factor_Q (r := r) hlam u w
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_sum]
  simp only [Int.cast_mul]
  have e : ∀ v, ((schurMap ℤ lam r u v : ℤ) : ℚ) = schurMap ℚ lam r u v := by
    intro v; rw [schurMap_map ℚ]; simp
  rw [e, h]
  apply sum_congr rfl
  intro t _
  rw [e, Cmat_map ℚ]

theorem factor_K (hlam : Antitone lam) (K : Type) [CommRing K] (u : RowCount lam r)
    (w : Word lam r) :
    schurMap K lam r u w = ∑ t : SS lam r, schurMap K lam r u t.1 * Cmat K t w := by
  have e : ∀ v, schurMap K lam r u v = ((schurMap ℤ lam r u v : ℤ) : K) := by
    intro v; rw [schurMap_map K]; simp
  rw [e, factor_Z hlam, Int.cast_sum]
  apply sum_congr rfl
  intro t _
  rw [Int.cast_mul, e, Cmat_map K]

theorem Ycol_inj (K : Type) [CommRing K] (c : SS lam r → K) (h : Ycol K *ᵥ c = 0) : c = 0 := by
  have h2 : (Mtri K) *ᵥ c = 0 := by
    funext a
    have := congrFun h (rowCount a.1)
    simpa [Matrix.mulVec, dotProduct, Mtri, Ycol] using this
  rw [← Matrix.one_mulVec c, ← adj_mul_Mtri K, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_zero]

theorem Ycol_mul_Cmat (hlam : Antitone lam) (K : Type) [CommRing K] :
    @Ycol s r lam K _ * @Cmat s r lam K _ = schurMap K lam r := by
  ext u w
  rw [Matrix.mul_apply, factor_K hlam K]
  rfl

/-- inclusion of the semistandard words -/
def iota (K : Type) [CommRing K] : Matrix (Word lam r) (SS lam r) K :=
  Matrix.of fun w t => if w = t.1 then (1 : K) else 0

theorem schurMap_mul_iota (K : Type) [CommRing K] :
    schurMap K lam r * @iota s r lam K _ = Ycol K := by
  ext u t
  simp only [Ycol, Matrix.submatrix_apply, id, Matrix.mul_apply, iota, Matrix.of_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, if_true]

theorem rank_eq (hlam : Antitone lam) (K : Type) [Field K] :
    (schurMap K lam r).rank = Fintype.card (SS lam r) := by
  classical
  apply le_antisymm
  · rw [← Ycol_mul_Cmat hlam K]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width (@Ycol s r lam K _))
  · have hli : LinearIndependent K (Ycol (lam := lam) (r := r) K).col := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have : Ycol K *ᵥ g = 0 := by
        rw [← hg]
        funext u
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.col_apply]
        apply sum_congr rfl
        intro t _
        ring
      exact congrFun (Ycol_inj K g this)
    have h1 : (Ycol (lam := lam) (r := r) K).rank = Fintype.card (SS lam r) := by
      rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hli]
    rw [← h1, ← schurMap_mul_iota K]
    exact Matrix.rank_mul_le_left _ _

end OMA.P_mo_422489

namespace OMA.P_mo_422489

open Finset Equiv

variable {s r : ℕ} {lam : Fin s → ℕ}


/-- words with equal row counts differ by a row-preserving permutation -/
theorem exists_rowPerm (v v' : Word lam r) (h : rowCount v = rowCount v') :
    ∃ q : Perm (Box lam), (∀ b, (q b).1 = b.1) ∧ v' = v ∘ q := by
  classical
  have hc : ∀ c : Fin s × Fin r, Fintype.card {b : Box lam // (b.1, v' b) = c} =
      Fintype.card {b : Box lam // (b.1, v b) = c} := by
    rintro ⟨i, a⟩
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have e1 := rowCount_val v i a
    have e2 := rowCount_val v' i a
    rw [h] at e1
    simp only [Prod.mk.injEq]
    rw [← e1, ← e2]
  let q : Perm (Box lam) := Equiv.ofFiberEquiv (f := fun b : Box lam => (b.1, v' b))
    (g := fun b : Box lam => (b.1, v b)) (fun c => Fintype.equivOfCardEq (hc c))
  have hq : ∀ b, ((q b).1, v (q b)) = (b.1, v' b) := fun b =>
    Equiv.ofFiberEquiv_map (f := fun b : Box lam => (b.1, v' b)) (g := fun b : Box lam => (b.1, v b))
      (fun c => Fintype.equivOfCardEq (hc c)) b
  refine ⟨q, fun b => (Prod.mk.injEq _ _ _ _ ▸ hq b).1, ?_⟩
  funext b
  exact ((Prod.mk.injEq _ _ _ _ ▸ hq b).2).symm


end OMA.P_mo_422489

namespace OMA.P_mo_422489

open Finset Equiv

variable {s r : ℕ}

/-- for a monotone map, `F j < a` iff `j` lies below the number of values `< a` -/
theorem mono_lt_iff {m n : ℕ} (F : Fin m → Fin n) (hF : Monotone F) (j : Fin m) (a : Fin n) :
    F j < a ↔ j.val < (univ.filter (fun j' => F j' < a)).card := by
  classical
  constructor
  · intro hj
    have hsub : Iic j ⊆ univ.filter (fun j' => F j' < a) := by
      intro j' hj'
      simp only [mem_filter, mem_univ, true_and]
      exact lt_of_le_of_lt (hF (mem_Iic.mp hj')) hj
    have := card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  · intro hj
    by_contra hc
    rw [not_lt] at hc
    have hsub : univ.filter (fun j' => F j' < a) ⊆ Iio j := by
      intro j' hj'
      simp only [mem_filter, mem_univ, true_and] at hj'
      rw [mem_Iio]
      by_contra h'
      rw [not_lt] at h'
      exact absurd (lt_of_lt_of_le hj' (le_trans hc (hF h'))) (lt_irrefl _)
    have := card_le_card hsub
    rw [Fin.card_Iio] at this
    omega

theorem card_filter_val_lt {n m : ℕ} (h : m ≤ n) :
    (univ.filter (fun j : Fin n => j.val < m)).card = m := by
  have : (univ.filter (fun j : Fin n => j.val < m)).map Fin.valEmbedding = range m := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← card_map, this, card_range]

def lamNext (lam : Fin s → ℕ) (i : Fin s) : ℕ :=
  if h : i.val + 1 < s then lam ⟨i.val + 1, h⟩ else 0

/-- shapes obtained by removing a horizontal strip -/
def strip (lam : Fin s → ℕ) : Finset (Fin s → ℕ) :=
  Fintype.piFinset (fun i => Icc (lamNext lam i) (lam i))

theorem mem_strip {lam μ : Fin s → ℕ} :
    μ ∈ strip lam ↔ ∀ i, lamNext lam i ≤ μ i ∧ μ i ≤ lam i := by
  simp [strip, Fintype.mem_piFinset]

theorem lamNext_le {lam : Fin s → ℕ} (hlam : Antitone lam) (i i' : Fin s) (h : i < i') :
    lam i' ≤ lamNext lam i := by
  simp only [lamNext]
  have : i.val + 1 < s := by have := i'.isLt; have : i.val < i'.val := h; omega
  rw [dif_pos this]
  exact hlam (show (⟨i.val + 1, this⟩ : Fin s) ≤ i' from by
    show i.val + 1 ≤ i'.val; have : i.val < i'.val := h; omega)

theorem antitone_of_strip {lam μ : Fin s → ℕ} (hlam : Antitone lam) (hμ : μ ∈ strip lam) :
    Antitone μ := by
  rw [mem_strip] at hμ
  intro i i' h
  rcases eq_or_lt_of_le h with h | h
  · rw [h]
  · exact le_trans (hμ i').2 (le_trans (lamNext_le hlam i i' h) (hμ i).1)

/-- number of entries below the largest letter in row `i` -/
def lowCount {lam : Fin s → ℕ} (t : Word lam (r + 1)) (i : Fin s) : ℕ :=
  (univ.filter (fun j : Fin (lam i) => t ⟨i, j⟩ < Fin.last r)).card

theorem low_iff {lam : Fin s → ℕ} (t : Word lam (r + 1)) (ht : IsSSYT t) (i : Fin s)
    (j : Fin (lam i)) : (t ⟨i, j⟩).val < r ↔ j.val < lowCount t i := by
  have := mono_lt_iff (fun j => t ⟨i, j⟩) (fun j j' hjj => ht.1 ⟨i, j⟩ ⟨i, j'⟩ rfl hjj) j
    (Fin.last r)
  rw [show lowCount t i = (univ.filter (fun j' : Fin (lam i) => t ⟨i, j'⟩ < Fin.last r)).card
    from rfl, ← this, Fin.lt_iff_val_lt_val, Fin.val_last]

theorem card_SS_succ {lam : Fin s → ℕ} (hlam : Antitone lam) :
    Fintype.card (SS lam (r + 1)) = ∑ μ ∈ strip lam, Fintype.card (SS μ r) := by
  classical
  let F : SS lam (r + 1) → (Fin s → ℕ) := fun t i => lowCount t.1 i
  have hF : ∀ t ∈ (univ : Finset (SS lam (r + 1))), F t ∈ strip lam := by
    intro t _
    rw [mem_strip]
    intro i
    constructor
    · simp only [lamNext, F]
      split_ifs with h
      · let i1 : Fin s := ⟨i.val + 1, h⟩
        have hsub : univ.filter (fun j : Fin (lam i) => j.val < lam i1) ⊆
            univ.filter (fun j : Fin (lam i) => t.1 ⟨i, j⟩ < Fin.last r) := by
          intro j hj
          simp only [mem_filter, mem_univ, true_and] at hj ⊢
          have hlt : t.1 ⟨i, j⟩ < t.1 ⟨i1, ⟨j.val, hj⟩⟩ :=
            t.2.2 ⟨i, j⟩ ⟨i1, ⟨j.val, hj⟩⟩ rfl (show i.val < i.val + 1 by omega)
          exact lt_of_lt_of_le hlt (Fin.le_last _)
        have := card_le_card hsub
        rw [card_filter_val_lt (hlam (show i ≤ i1 from by show i.val ≤ i.val + 1; omega))] at this
        exact this
      · exact Nat.zero_le _
    · simp only [F, lowCount]
      exact le_trans (card_le_univ _) (by simp)
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hF]
  apply sum_congr rfl
  intro μ hμ
  have hμ' := mem_strip.mp hμ
  have hle : ∀ i, μ i ≤ lam i := fun i => (hμ' i).2
  have hμa : Antitone μ := antitone_of_strip hlam hμ
  rw [← Finset.card_univ (α := SS μ r)]
  refine Finset.card_bij' (fun t ht => (⟨fun b => ⟨(t.1 ⟨b.1, ⟨b.2.val,
      lt_of_lt_of_le b.2.isLt (hle b.1)⟩⟩).val, by
        have ht' : F t = μ := (mem_filter.mp ht).2
        have hc : lowCount t.1 b.1 = μ b.1 := congrFun ht' b.1
        rw [low_iff t.1 t.2, hc]
        exact b.2.isLt⟩, ?_⟩ : SS μ r))
    (fun v _ => (⟨fun b => if h : b.2.val < μ b.1 then (v.1 ⟨b.1, ⟨b.2.val, h⟩⟩).castSucc
      else Fin.last r, ?_⟩ : SS lam (r + 1))) ?_ ?_ ?_ ?_
  · -- the restriction is semistandard
    constructor
    · intro b b' h1 h2
      have := t.2.1 ⟨b.1, ⟨b.2.val, lt_of_lt_of_le b.2.isLt (hle b.1)⟩⟩
        ⟨b'.1, ⟨b'.2.val, lt_of_lt_of_le b'.2.isLt (hle b'.1)⟩⟩ h1 h2
      exact this
    · intro b b' h1 h2
      have := t.2.2 ⟨b.1, ⟨b.2.val, lt_of_lt_of_le b.2.isLt (hle b.1)⟩⟩
        ⟨b'.1, ⟨b'.2.val, lt_of_lt_of_le b'.2.isLt (hle b'.1)⟩⟩ h1 h2
      exact this
  · -- the extension is semistandard
    constructor
    · intro b b' h1 h2
      simp only
      split_ifs with ha hb hb
      · rw [Fin.castSucc_le_castSucc_iff]
        exact v.2.1 ⟨b.1, ⟨b.2.val, ha⟩⟩ ⟨b'.1, ⟨b'.2.val, hb⟩⟩ h1 h2
      · exact Fin.le_last _
      · exfalso
        have e : μ b.1 = μ b'.1 := congrArg μ h1
        omega
      · exact le_refl _
    · intro b b' h1 h2
      simp only
      have hb'lt : b'.2.val < lam b'.1 := b'.2.isLt
      have hbi : μ b'.1 ≤ μ b.1 := hμa (le_of_lt h2)
      have hbb : b.2.val < μ b.1 := by
        rw [h1]
        calc b'.2.val < lam b'.1 := hb'lt
          _ ≤ lamNext lam b.1 := lamNext_le hlam b.1 b'.1 h2
          _ ≤ μ b.1 := (hμ' b.1).1
      rw [dif_pos hbb]
      split_ifs with hb
      · rw [Fin.castSucc_lt_castSucc_iff]
        exact v.2.2 ⟨b.1, ⟨b.2.val, hbb⟩⟩ ⟨b'.1, ⟨b'.2.val, hb⟩⟩ h1 h2
      · exact Fin.castSucc_lt_last _
  · -- the restriction lands in the right fibre (trivial target)
    intro t ht
    exact mem_univ _
  · intro v _
    simp only [mem_filter, mem_univ, true_and]
    funext i
    simp only [F, lowCount]
    have : univ.filter (fun j : Fin (lam i) =>
        (if h : j.val < μ i then (v.1 ⟨i, ⟨j.val, h⟩⟩).castSucc else Fin.last r) < Fin.last r) =
        univ.filter (fun j : Fin (lam i) => j.val < μ i) := by
      ext j
      simp only [mem_filter, mem_univ, true_and]
      split_ifs with h
      · simp [h, Fin.castSucc_lt_last]
      · simp [h]
    rw [this, card_filter_val_lt (hle i)]
  · intro t ht
    have ht' : F t = μ := (mem_filter.mp ht).2
    apply Subtype.ext
    funext b
    simp only
    split_ifs with h
    · apply Fin.ext; simp
    · have hc : lowCount t.1 b.1 = μ b.1 := congrFun ht' b.1
      have h2 : ¬ (t.1 b).val < r := by
        intro h'
        have := (low_iff t.1 t.2 b.1 b.2).mp h'
        rw [hc] at this
        exact h this
      apply Fin.ext
      rw [Fin.val_last]
      have := (t.1 b).isLt
      omega
  · intro v _
    apply Subtype.ext
    funext b
    simp only [dif_pos b.2.isLt]
    rfl

theorem card_SS_zero {lam : Fin s → ℕ} :
    Fintype.card (SS lam 0) = if ∀ i, lam i = 0 then 1 else 0 := by
  classical
  split_ifs with h
  · haveI : IsEmpty (Box lam) := ⟨fun b => by have := b.2.isLt; have h0 := h b.1; omega⟩
    have hss : IsSSYT (fun b : Box lam => (isEmptyElim b : Fin 0)) :=
      ⟨fun b => isEmptyElim b, fun b => isEmptyElim b⟩
    haveI : Unique (SS lam 0) := ⟨⟨⟨_, hss⟩⟩, fun t => Subtype.ext (funext fun b => isEmptyElim b)⟩
    exact Fintype.card_unique
  · obtain ⟨i, hi⟩ : ∃ i, lam i ≠ 0 := by
      by_contra h'
      exact h (fun i => not_not.mp (fun hi => h' ⟨i, hi⟩))
    haveI : IsEmpty (SS lam 0) := ⟨fun t => (t.1 ⟨i, ⟨0, Nat.pos_of_ne_zero hi⟩⟩).elim0⟩
    exact Fintype.card_eq_zero

end OMA.P_mo_422489

namespace OMA.P_mo_422489

open Finset

/-! ## Hook-content products on `ℕ`-indexed shapes and the Weyl product -/

/-- product of differences `∏_{i<j<m} (l i - l j)` -/
def Vl (l : ℕ → ℚ) (m : ℕ) : ℚ := ∏ i ∈ range m, ∏ j ∈ Ico (i + 1) m, (l i - l j)

theorem Vl_zero (l : ℕ → ℚ) : Vl l 0 = 1 := by simp [Vl]

theorem Vl_succ (l : ℕ → ℚ) (m : ℕ) : Vl l (m + 1) = Vl l m * ∏ i ∈ range m, (l i - l m) := by
  simp only [Vl]
  rw [prod_range_succ, Ico_self, prod_empty, mul_one, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [Nat.Ico_succ_right_eq_insert_Ico (by omega), prod_insert (by simp), mul_comm]

theorem Vl_congr (l l' : ℕ → ℚ) (m : ℕ) (h : ∀ i < m, l i = l' i) : Vl l m = Vl l' m := by
  simp only [Vl]
  apply prod_congr rfl
  intro i hi
  apply prod_congr rfl
  intro j hj
  rw [mem_range] at hi
  rw [mem_Ico] at hj
  rw [h i hi, h j hj.2]

theorem Vl_add_const (l : ℕ → ℚ) (c : ℚ) (m : ℕ) : Vl (fun i => l i + c) m = Vl l m := by
  simp only [Vl]
  apply prod_congr rfl; intro i _; apply prod_congr rfl; intro j _; ring

/-- `∏_{i<j<m} (j - i)` -/
def sf (m : ℕ) : ℚ := Vl (fun i => -(i : ℚ)) m

theorem prod_sub_eq_factorial (m : ℕ) : ∏ i ∈ range m, ((m : ℚ) - i) = m.factorial := by
  rw [← prod_range_reflect]
  have : ∀ j ∈ range m, ((m : ℚ) - ((m - 1 - j : ℕ) : ℚ)) = ((j + 1 : ℕ) : ℚ) := by
    intro j hj
    rw [mem_range] at hj
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  rw [prod_congr rfl this, ← Nat.cast_prod, prod_range_add_one_eq_factorial]

theorem sf_succ (m : ℕ) : sf (m + 1) = sf m * m.factorial := by
  rw [sf, Vl_succ, ← sf]
  congr 1
  rw [← prod_sub_eq_factorial]
  apply prod_congr rfl; intro i _; ring

theorem sf_ne_zero (m : ℕ) : sf m ≠ 0 := by
  induction m with
  | zero => simp [sf, Vl]
  | succ m ih => rw [sf_succ]; exact mul_ne_zero ih (by exact_mod_cast m.factorial_ne_zero)

/-- content product of a shape `L` with rows `< S` and `m` letters -/
def CP (L : ℕ → ℕ) (S m : ℕ) : ℚ := ∏ i ∈ range S, ∏ j ∈ range (L i), ((m : ℚ) + j - i)

def hookN (L : ℕ → ℕ) (S i j : ℕ) : ℕ :=
  (L i - j) + ((range S).filter (fun i' => i < i' ∧ j < L i')).card

/-- hook product -/
def HP (L : ℕ → ℕ) (S : ℕ) : ℚ := ∏ i ∈ range S, ∏ j ∈ range (L i), (hookN L S i j : ℚ)

theorem HP_ne_zero (L : ℕ → ℕ) (S : ℕ) : HP L S ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _
  apply prod_ne_zero_iff.mpr
  intro j hj
  rw [mem_range] at hj
  have : 0 < hookN L S i j := by simp only [hookN]; omega
  exact_mod_cast this.ne'

def ell (L : ℕ → ℕ) (m : ℕ) : ℕ → ℚ := fun i => (L i : ℚ) + m - 1 - i

theorem prod_range_extend (F : ℕ → ℚ) (a b : ℕ) (hab : a ≤ b) (h : ∀ i, a ≤ i → i < b → F i = 1) :
    ∏ i ∈ range b, F i = ∏ i ∈ range a, F i := by
  symm
  apply prod_subset (Finset.range_mono hab)
  intro i hi hni
  rw [mem_range] at hi hni
  exact h i (by omega) hi

/-- rows beyond the support do not change the content product -/
theorem CP_eq_range (L : ℕ → ℕ) (S m T : ℕ) (hS : ∀ i, S ≤ i → L i = 0)
    (hT : ∀ i, T ≤ i → L i = 0) :
    CP L S m = ∏ i ∈ range T, ∏ j ∈ range (L i), ((m : ℚ) + j - i) := by
  simp only [CP]
  rw [← prod_range_extend _ S (S + T) (by omega), prod_range_extend _ T (S + T) (by omega)]
  · intro i h1 _
    rw [hT i h1, range_zero, prod_empty]
  · intro i h1 _
    rw [hS i h1, range_zero, prod_empty]

theorem HP_eq_range (L : ℕ → ℕ) (S T : ℕ) (hS : ∀ i, S ≤ i → L i = 0)
    (hT : ∀ i, T ≤ i → L i = 0) :
    HP L S = ∏ i ∈ range T, ∏ j ∈ range (L i), (hookN L S i j : ℚ) := by
  simp only [HP]
  rw [← prod_range_extend _ S (S + T) (by omega), prod_range_extend _ T (S + T) (by omega)]
  · intro i h1 _
    rw [hT i h1, range_zero, prod_empty]
  · intro i h1 _
    rw [hS i h1, range_zero, prod_empty]

theorem telescope (a : ℚ) (L : ℕ) :
    (∏ j ∈ range L, (a + 1 + j)) * a = (∏ j ∈ range L, (a + j)) * (a + L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [prod_range_succ, prod_range_succ]
    calc (∏ j ∈ range L, (a + 1 + j)) * (a + 1 + L) * a
        = ((∏ j ∈ range L, (a + 1 + j)) * a) * (a + 1 + L) := by ring
      _ = (∏ j ∈ range L, (a + j)) * (a + L) * (a + (L + 1 : ℕ)) := by rw [ih]; push_cast; ring

/-- the Weyl form of the hook-content product -/
theorem W1 (S : ℕ) : ∀ (n : ℕ) (L : ℕ → ℕ), (∑ i ∈ range S, L i) = n → Antitone L →
    (∀ i, S ≤ i → L i = 0) → ∀ m, (∀ i, m ≤ i → L i = 0) →
      CP L S m * sf m = HP L S * Vl (ell L m) m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L hn hL hS
  classical
  have hex : ∃ i, L i = 0 := ⟨S, hS S le_rfl⟩
  set k := Nat.find hex with hk
  have hpos : ∀ i, i < k → 0 < L i := by
    intro i hi
    exact Nat.pos_of_ne_zero (Nat.find_min hex hi)
  have hzero : ∀ i, k ≤ i → L i = 0 := by
    intro i hi
    have := hL hi
    rw [Nat.find_spec hex] at this
    omega
  have hkS : k ≤ S := Nat.find_min' hex (hS S le_rfl)
  -- claim at m = k
  have claimA : CP L S k * sf k = HP L S * Vl (ell L k) k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · have hL0 : ∀ i, L i = 0 := fun i => hzero i (by omega)
      rw [hk0]
      simp [CP, HP, hL0, sf, Vl]
    · set Lb : ℕ → ℕ := fun i => L i - 1 with hLb
      have hLbA : Antitone Lb := fun i j h => Nat.sub_le_sub_right (hL h) 1
      have hLbS : ∀ i, S ≤ i → Lb i = 0 := fun i h => by simp [hLb, hS i h]
      have hLbk : ∀ i, k ≤ i → Lb i = 0 := fun i h => by simp [hLb, hzero i h]
      have hsum : ∑ i ∈ range S, Lb i < n := by
        rw [← hn]
        apply sum_lt_sum
        · intro i _; exact Nat.sub_le _ _
        · exact ⟨0, mem_range.mpr (by omega), by have := hpos 0 hk0; simp only [hLb]; omega⟩
      have IH := ih _ hsum Lb rfl hLbA hLbS (k + 1) (fun i h => hLbk i (by omega))
      have hLi : ∀ i, i < k → L i = Lb i + 1 := by
        intro i h; have := hpos i h; simp only [hLb]; omega
      -- content product
      have hCP : CP L S k = (k.factorial : ℚ) * CP Lb S (k + 1) := by
        rw [CP_eq_range L S k k hS hzero, CP_eq_range Lb S (k + 1) k hLbS hLbk,
          ← prod_sub_eq_factorial k, ← prod_mul_distrib]
        apply prod_congr rfl
        intro i hi
        rw [mem_range] at hi
        rw [hLi i hi, prod_range_succ', mul_comm]
        push_cast
        congr 1
        · ring
        · apply prod_congr rfl; intro j _; ring
      -- hook product
      have hHP : HP L S = (∏ i ∈ range k, ell L k i) * HP Lb S := by
        rw [HP_eq_range L S k hS hzero, HP_eq_range Lb S k hLbS hLbk, ← prod_mul_distrib]
        apply prod_congr rfl
        intro i hi
        rw [mem_range] at hi
        rw [hLi i hi, prod_range_succ', mul_comm]
        congr 1
        · -- the first column
          have hf : (range S).filter (fun i' => i < i' ∧ 0 < L i') = Ioo i k := by
            ext i'
            simp only [mem_filter, mem_range, mem_Ioo]
            constructor
            · rintro ⟨_, h1, h2⟩
              refine ⟨h1, ?_⟩
              by_contra h3
              rw [hzero i' (by omega)] at h2
              exact lt_irrefl _ h2
            · rintro ⟨h1, h2⟩
              exact ⟨by omega, h1, hpos i' h2⟩
          simp only [hookN, Nat.sub_zero, hf, Nat.card_Ioo, ell]
          rw [Nat.cast_add, Nat.cast_sub (show 1 ≤ k - i by omega), Nat.cast_sub (le_of_lt hi)]
          push_cast
          ring
        · apply prod_congr rfl
          intro j _
          congr 1
          simp only [hookN]
          have hf : (range S).filter (fun i' => i < i' ∧ j + 1 < L i') =
              (range S).filter (fun i' => i < i' ∧ j < Lb i') := by
            ext i'
            simp only [mem_filter, mem_range, hLb]
            omega
          rw [hf]
          congr 1
          simp only [hLb]
          omega
      -- the Weyl product
      have hV : Vl (ell Lb (k + 1)) (k + 1) = Vl (ell L k) k * ∏ i ∈ range k, ell L k i := by
        rw [Vl_succ]
        have e1 : ∀ i < k, ell Lb (k + 1) i = ell L k i := by
          intro i hi
          simp only [ell, hLb]
          rw [Nat.cast_sub (by have := hpos i hi; omega)]
          push_cast; ring
        have e2 : ell Lb (k + 1) k = 0 := by
          simp only [ell, hLbk k le_rfl]; push_cast; ring
        rw [Vl_congr _ _ k e1]
        congr 1
        apply prod_congr rfl
        intro i hi
        rw [mem_range] at hi
        rw [e1 i hi, e2, sub_zero]
      rw [hCP, hHP]
      calc (k.factorial : ℚ) * CP Lb S (k + 1) * sf k = CP Lb S (k + 1) * sf (k + 1) := by
            rw [sf_succ]; ring
        _ = HP Lb S * Vl (ell Lb (k + 1)) (k + 1) := IH
        _ = (∏ i ∈ range k, ell L k i) * HP Lb S * Vl (ell L k) k := by rw [hV]; ring
  -- claim for m ≥ k
  have claimB : ∀ d, CP L S (k + d) * sf (k + d) = HP L S * Vl (ell L (k + d)) (k + d) := by
    intro d
    induction d with
    | zero => simpa using claimA
    | succ d ihd =>
      have hmz : ∀ i, k + d ≤ i → L i = 0 := fun i h => hzero i (by omega)
      rw [show k + (d + 1) = (k + d) + 1 by omega]
      generalize hm : k + d = m at ihd hmz ⊢
      have hc : CP L S (m + 1) * (m.factorial : ℚ) =
          CP L S m * ∏ i ∈ range m, ((m : ℚ) - i + L i) := by
        rw [CP_eq_range L S (m + 1) m hS hmz, CP_eq_range L S m m hS hmz,
          ← prod_sub_eq_factorial m, ← prod_mul_distrib, ← prod_mul_distrib]
        apply prod_congr rfl
        intro i _
        have := telescope ((m : ℚ) - i) (L i)
        push_cast
        calc (∏ j ∈ range (L i), ((m : ℚ) + 1 + j - i)) * ((m : ℚ) - i)
            = (∏ j ∈ range (L i), ((m : ℚ) - i + 1 + j)) * ((m : ℚ) - i) := by
              congr 1; apply prod_congr rfl; intro j _; ring
          _ = (∏ j ∈ range (L i), ((m : ℚ) - i + j)) * ((m : ℚ) - i + L i) := this
          _ = (∏ j ∈ range (L i), ((m : ℚ) + j - i)) * ((m : ℚ) - i + L i) := by
              congr 1; apply prod_congr rfl; intro j _; ring
      have hV : Vl (ell L (m + 1)) (m + 1) =
          Vl (ell L m) m * ∏ i ∈ range m, ((m : ℚ) - i + L i) := by
        rw [Vl_succ]
        have e1 : Vl (ell L (m + 1)) m = Vl (ell L m) m := by
          rw [← Vl_add_const (ell L m) 1 m]
          apply Vl_congr
          intro i _
          simp only [ell]; push_cast; ring
        rw [e1]
        congr 1
        apply prod_congr rfl
        intro i _
        simp only [ell, hmz m le_rfl]; push_cast; ring
      have hf : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
      apply mul_right_cancel₀ hf
      calc CP L S (m + 1) * sf (m + 1) * m.factorial
          = (CP L S (m + 1) * m.factorial) * sf (m + 1) := by ring
        _ = CP L S m * (∏ i ∈ range m, ((m : ℚ) - i + L i)) * (sf m * m.factorial) := by
            rw [hc, sf_succ]
        _ = (CP L S m * sf m) * (∏ i ∈ range m, ((m : ℚ) - i + L i)) * m.factorial := by ring
        _ = HP L S * Vl (ell L (m + 1)) (m + 1) * m.factorial := by rw [ihd, hV]; ring
  intro m hm
  have hkm : k ≤ m := by
    by_contra h
    have := hpos m (by omega)
    rw [hm m le_rfl] at this
    exact lt_irrefl _ this
  have := claimB (m - k)
  rwa [show k + (m - k) = m by omega] at this

end OMA.P_mo_422489

namespace OMA.P_mo_422489

open Finset Matrix

/-! ## Summing Vandermonde determinants over a box (Gelfand–Tsetlin branching) -/

theorem sum_descFactorial (j β : ℕ) :
    (j + 1) * ∑ c ∈ range β, c.descFactorial j = β.descFactorial (j + 1) := by
  induction β with
  | zero => simp
  | succ β ih =>
    rw [sum_range_succ, mul_add, ih, Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
    rcases le_or_gt j β with h | h
    · have : β - j + (j + 1) = β + 1 := by omega
      calc (β - j) * β.descFactorial j + (j + 1) * β.descFactorial j
          = (β - j + (j + 1)) * β.descFactorial j := by ring
        _ = (β + 1) * β.descFactorial j := by rw [this]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]; ring

theorem sum_Ico_descFactorial (j α β : ℕ) (h : α ≤ β) :
    ∑ c ∈ Ico α β, ((c.descFactorial j : ℕ) : ℚ) =
      (β.descFactorial (j + 1) : ℚ) / (j + 1) - (α.descFactorial (j + 1) : ℚ) / (j + 1) := by
  have e : ∀ x : ℕ, ((x.descFactorial (j + 1) : ℕ) : ℚ) / (j + 1) =
      ∑ c ∈ range x, ((c.descFactorial j : ℕ) : ℚ) := by
    intro x
    rw [← sum_descFactorial j x]
    push_cast
    field_simp
  rw [e, e, ← Finset.sum_range_add_sum_Ico _ h]
  ring

theorem det_vandermonde_eq_descFactorial {n : ℕ} (y : Fin n → ℕ) :
    (vandermonde (fun k => (y k : ℚ))).det =
      (Matrix.of fun i j : Fin n => ((y i).descFactorial j : ℚ)).det := by
  rw [det_eval_matrixOfPolynomials_eq_det_vandermonde (fun k => (y k : ℚ))
    (fun j => descPochhammer ℚ j) (fun j => descPochhammer_natDegree ℚ j)
    (fun j => monic_descPochhammer ℚ j)]
  congr 1
  ext i j
  simp [descPochhammer_eval_eq_descFactorial]

/-- the Vandermonde sum over the Gelfand–Tsetlin box -/
theorem VS (n : ℕ) (a : Fin (n + 1) → ℕ) (ha : StrictMono a) :
    ∑ y ∈ Fintype.piFinset (fun k : Fin n => Ico (a k.castSucc) (a k.succ)),
      (vandermonde (fun k => (y k : ℚ))).det =
        (vandermonde (fun k => (a k : ℚ))).det / n.factorial := by
  classical
  -- step 1 and 2: multilinearity in the rows
  have h12 : ∑ y ∈ Fintype.piFinset (fun k : Fin n => Ico (a k.castSucc) (a k.succ)),
      (vandermonde (fun k => (y k : ℚ))).det =
      (Matrix.of fun i j : Fin n =>
        ∑ c ∈ Ico (a i.castSucc) (a i.succ), ((c.descFactorial j : ℕ) : ℚ)).det := by
    simp only [det_vandermonde_eq_descFactorial]
    have := (Matrix.detRowAlternating (n := Fin n) (R := ℚ)).toMultilinearMap.map_sum_finset
      (fun (i : Fin n) (c : ℕ) => fun j : Fin n => ((c.descFactorial j : ℕ) : ℚ))
      (fun i => Ico (a i.castSucc) (a i.succ))
    symm
    convert this using 1
    · congr 1
      ext i j
      simp [Finset.sum_apply]
    · rfl
  rw [h12]
  -- step 3: the entries are differences
  set Q : ℕ → ℕ → ℚ := fun j x => (x.descFactorial (j + 1) : ℚ) / (j + 1) with hQ
  have h3 : (Matrix.of fun i j : Fin n =>
      ∑ c ∈ Ico (a i.castSucc) (a i.succ), ((c.descFactorial j : ℕ) : ℚ)) =
      Matrix.of fun i j : Fin n => Q j (a i.succ) - Q j (a i.castSucc) := by
    ext i j
    simp only [Matrix.of_apply, hQ]
    exact sum_Ico_descFactorial j _ _ (le_of_lt (ha Fin.castSucc_lt_succ))
  rw [h3]
  -- step 4: bordered determinant
  set c : Fin (n + 1) → ℚ := fun j => if j = 0 then 1 else 1 / (j.val : ℚ) with hc
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
    Matrix.of fun i j => ((a i).descFactorial j : ℚ) with hM
  set B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := M * diagonal c with hB
  have hB0 : ∀ i, B i 0 = 1 := by
    intro i
    simp [hB, hM, hc, Matrix.mul_diagonal]
  have hBs : ∀ i (j : Fin n), B i j.succ = Q j (a i) := by
    intro i j
    simp only [hB, hM, hc, Matrix.mul_diagonal, Matrix.of_apply, hQ, Fin.succ_ne_zero, if_false,
      Fin.val_succ]
    push_cast
    ring
  set Lm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
    Matrix.of fun i k => if k = i then 1 else if k.val + 1 = i.val then -1 else 0 with hLm
  have hLdet : Lm.det = 1 := by
    rw [Matrix.det_of_lowerTriangular]
    · simp [hLm]
    · intro i k hik
      simp only [hLm, Matrix.of_apply]
      have h1 : k ≠ i := ne_of_gt hik
      have h2 : k.val + 1 ≠ i.val := by have : i.val < k.val := hik; omega
      rw [if_neg h1, if_neg h2]
  have hLB0 : ∀ j, (Lm * B) 0 j = B 0 j := by
    intro j
    rw [Matrix.mul_apply, Finset.sum_eq_single 0]
    · simp [hLm]
    · intro k _ hk
      simp only [hLm, Matrix.of_apply, if_neg hk]
      have : k.val + 1 ≠ (0 : Fin (n + 1)).val := by simp
      rw [if_neg this, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  have hLBs : ∀ (i : Fin n) j, (Lm * B) i.succ j = B i.succ j - B i.castSucc j := by
    intro i j
    rw [Matrix.mul_apply, Fintype.sum_eq_add i.succ i.castSucc
      (ne_of_gt (Fin.castSucc_lt_succ (i := i)))]
    · have e1 : Lm i.succ i.succ = 1 := by simp [hLm]
      have e2 : Lm i.succ i.castSucc = -1 := by
        simp only [hLm, Matrix.of_apply]
        rw [if_neg (ne_of_lt (Fin.castSucc_lt_succ (i := i))), if_pos (by simp)]
      rw [e1, e2]; ring
    · rintro k ⟨h1, h2⟩
      simp only [hLm, Matrix.of_apply, if_neg h1]
      have : k.val + 1 ≠ i.succ.val := by
        intro h
        apply h2
        apply Fin.ext
        simp only [Fin.val_succ, Fin.coe_castSucc] at h ⊢
        omega
      rw [if_neg this, zero_mul]
  have hdetB : B.det = (Matrix.of fun i j : Fin n => Q j (a i.succ) - Q j (a i.castSucc)).det := by
    rw [← one_mul B.det, ← hLdet, ← Matrix.det_mul, Matrix.det_succ_column_zero,
      Fin.sum_univ_succ]
    have hrest : ∀ i : Fin n, (Lm * B) i.succ 0 = 0 := by
      intro i; rw [hLBs, hB0, hB0, sub_self]
    simp only [hrest, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
      one_mul, hLB0, hB0]
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.of_apply, hLBs, hBs]
  -- step 5
  have hdetM : B.det = (vandermonde (fun k => (a k : ℚ))).det / n.factorial := by
    rw [hB, Matrix.det_mul, Matrix.det_diagonal, hM, ← det_vandermonde_eq_descFactorial a,
      Fin.prod_univ_succ]
    have : ∏ j : Fin n, c j.succ = 1 / (n.factorial : ℚ) := by
      simp only [hc, Fin.succ_ne_zero, if_false, Fin.val_succ]
      rw [Fin.prod_univ_eq_prod_range (fun j => 1 / ((j + 1 : ℕ) : ℚ)) n]
      rw [prod_div_distrib, prod_const_one, ← Nat.cast_prod, prod_range_add_one_eq_factorial]
    rw [this]
    simp [hc]
    ring
  rw [← hdetB, hdetM]

/-- the product of differences as a Vandermonde determinant -/
theorem Vl_eq_det (l : ℕ → ℚ) (m : ℕ) :
    Vl l m = (vandermonde (fun k : Fin m => l (m - 1 - k))).det := by
  rw [det_vandermonde]
  have h2 : ∀ m : ℕ, Vl l m = ∏ b ∈ range m, ∏ a ∈ range b, (l a - l b) := by
    intro m
    induction m with
    | zero => simp [Vl]
    | succ m ih => rw [Vl_succ, ih, prod_range_succ (fun b => ∏ a ∈ range b, (l a - l b))]
  rw [h2, ← Fin.prod_univ_eq_prod_range (fun b => ∏ a ∈ range b, (l a - l b)) m]
  rw [← Fintype.prod_equiv Fin.revPerm (fun b : Fin m => ∏ j ∈ Ioi (Fin.rev b),
      (l (m - 1 - (j : ℕ)) - l (m - 1 - ((Fin.rev b : Fin m) : ℕ))))
    (fun i : Fin m => ∏ j ∈ Ioi i, (l (m - 1 - (j : ℕ)) - l (m - 1 - (i : ℕ)))) (fun _ => rfl)]
  apply Fintype.prod_congr
  intro b
  symm
  refine Finset.prod_bij' (fun a _ => ((Fin.rev a : Fin m) : ℕ))
    (fun a' ha' => Fin.rev (⟨a', by have := b.isLt; simp only [mem_range] at ha'; omega⟩ : Fin m))
    ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [mem_Ioi, Fin.lt_iff_val_lt_val, Fin.val_rev] at ha
    simp only [mem_range, Fin.val_rev]
    omega
  · intro a' ha'
    simp only [mem_range] at ha'
    simp only [mem_Ioi, Fin.lt_iff_val_lt_val, Fin.val_rev]
    omega
  · intro a _
    apply Fin.ext
    simp only [Fin.val_rev]
    have := a.isLt
    omega
  · intro a' _
    simp [Fin.val_rev]
  · intro a _
    simp only [Fin.val_rev]
    have hb := b.isLt
    have ha := a.isLt
    congr 2
    · omega
    · omega

end OMA.P_mo_422489

namespace OMA.P_mo_422489

open Finset Matrix

variable {s r : ℕ}

/-- a shape on `Fin s` as a function on `ℕ` -/
def Lext (lam : Fin s → ℕ) : ℕ → ℕ := fun i => if h : i < s then lam ⟨i, h⟩ else 0

theorem Lext_fin (lam : Fin s → ℕ) (i : Fin s) : Lext lam i.val = lam i := by
  simp [Lext]

theorem Lext_ge (lam : Fin s → ℕ) (i : ℕ) (h : s ≤ i) : Lext lam i = 0 := by
  simp only [Lext]; rw [dif_neg (by omega)]

theorem Lext_antitone {lam : Fin s → ℕ} (hlam : Antitone lam) : Antitone (Lext lam) := by
  intro i j hij
  simp only [Lext]
  split_ifs with h1 h2 h2
  · exact hlam (show (⟨i, h2⟩ : Fin s) ≤ ⟨j, h1⟩ from hij)
  · omega
  · exact Nat.zero_le _
  · exact le_refl _

theorem lamNext_eq (lam : Fin s → ℕ) (i : Fin s) : lamNext lam i = Lext lam (i.val + 1) := by
  simp only [lamNext, Lext]

theorem box_prod (lam : Fin s → ℕ) (f : ℕ → ℕ → ℚ) :
    ∏ b : Box lam, f b.1.val b.2.val = ∏ i ∈ range s, ∏ j ∈ range (Lext lam i), f i j := by
  rw [Fintype.prod_sigma, ← Fin.prod_univ_eq_prod_range (fun i => ∏ j ∈ range (Lext lam i), f i j) s]
  apply Fintype.prod_congr
  intro i
  rw [Lext_fin, ← Fin.prod_univ_eq_prod_range (fun j => f i.val j) (lam i)]

theorem hook_eq (lam : Fin s → ℕ) (b : Box lam) :
    hook lam b = hookN (Lext lam) s b.1.val b.2.val := by
  simp only [hook, hookN, Lext_fin]
  congr 1
  rw [← card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  constructor
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
    exact ⟨i.isLt, h1, by rw [Lext_fin]; exact h2⟩
  · rintro ⟨hx, h1, h2⟩
    refine ⟨⟨x, hx⟩, ⟨h1, ?_⟩, rfl⟩
    rw [← Lext_fin lam ⟨x, hx⟩]; exact h2

theorem CP_zero_of_row (L : ℕ → ℕ) (S i : ℕ) (hi : i < S) (hL : 0 < L i) : CP L S i = 0 := by
  apply prod_eq_zero (mem_range.mpr hi)
  apply prod_eq_zero (mem_range.mpr hL)
  simp

/-- the Gelfand–Tsetlin branching identity for hook-content quotients -/
theorem HC_rec {lam : Fin s → ℕ} (hlam : Antitone lam) (r : ℕ) :
    CP (Lext lam) s (r + 1) / HP (Lext lam) s =
      ∑ μ ∈ strip lam, CP (Lext μ) s r / HP (Lext μ) s := by
  classical
  set L := Lext lam with hLdef
  have hLA : Antitone L := Lext_antitone hlam
  have hLs : ∀ i, s ≤ i → L i = 0 := fun i h => Lext_ge lam i h
  by_cases hL : L (r + 1) = 0
  · have hLz : ∀ i, r + 1 ≤ i → L i = 0 := by
      intro i h; have := hLA h; rw [hL] at this; omega
    have W := W1 s _ L rfl hLA hLs (r + 1) hLz
    -- the terms of the sum
    have hterm : ∀ μ ∈ strip lam, CP (Lext μ) s r / HP (Lext μ) s =
        if Lext μ r = 0 then Vl (ell (Lext μ) r) r / sf r else 0 := by
      intro μ hμ
      have hμA : Antitone (Lext μ) := Lext_antitone (antitone_of_strip hlam hμ)
      split_ifs with h0
      · have hz : ∀ i, r ≤ i → Lext μ i = 0 := by
          intro i h; have := hμA h; rw [h0] at this; omega
        have W' := W1 s _ (Lext μ) rfl hμA (fun i h => Lext_ge μ i h) r hz
        have hH := HP_ne_zero (Lext μ) s
        have hsf := sf_ne_zero r
        field_simp
        linear_combination W'
      · have hrs : r < s := by
          by_contra h; exact h0 (Lext_ge μ r (by omega))
        rw [CP_zero_of_row _ s r hrs (Nat.pos_of_ne_zero h0), zero_div]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.sum_div]
    -- the Vandermonde sum
    set a : Fin (r + 1) → ℕ := fun k => L (r - k) + k with ha
    have haM : StrictMono a := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro k
      simp only [ha, Fin.coe_castSucc, Fin.val_succ]
      have : L (r - (k + 1)) ≥ L (r - k) := hLA (by omega)
      omega
    have hVS := VS r a haM
    have hVa : Vl (ell L (r + 1)) (r + 1) = (vandermonde (fun k => (a k : ℚ))).det := by
      rw [Vl_eq_det]
      congr 2
      funext k
      simp only [ell, ha]
      have := k.isLt
      rw [show r + 1 - 1 - (k : ℕ) = r - k by omega]
      push_cast [Nat.cast_sub (show (k : ℕ) ≤ r by omega)]
      ring
    have hsum : ∑ μ ∈ (strip lam).filter (fun μ => Lext μ r = 0), Vl (ell (Lext μ) r) r =
        ∑ y ∈ Fintype.piFinset (fun k : Fin r => Ico (a k.castSucc) (a k.succ)),
          (vandermonde (fun k => (y k : ℚ))).det := by
      apply Finset.sum_nbij' (fun μ => fun k : Fin r => Lext μ (r - 1 - k) + k)
        (fun y => fun i : Fin s => if h : i.val < r then y ⟨r - 1 - i.val, by omega⟩ - (r - 1 - i.val)
          else 0)
      · intro μ hμ
        simp only [mem_coe, mem_filter] at hμ
        have hμ' := mem_strip.mp hμ.1
        simp only [mem_coe, Fintype.mem_piFinset, mem_Ico, ha, Fin.coe_castSucc, Fin.val_succ]
        intro k
        have hk := k.isLt
        by_cases hi : r - 1 - k < s
        · have h1 := hμ' ⟨r - 1 - k, hi⟩
          rw [lamNext_eq] at h1
          have e1 : Lext μ (r - 1 - k) = μ ⟨r - 1 - k, hi⟩ := Lext_fin μ ⟨r - 1 - k, hi⟩
          have e2 : Lext lam (r - 1 - k) = lam ⟨r - 1 - k, hi⟩ := Lext_fin lam ⟨r - 1 - k, hi⟩
          simp only at h1
          rw [show r - 1 - (k : ℕ) + 1 = r - k by omega] at h1
          rw [show r - ((k : ℕ) + 1) = r - 1 - k by omega]
          rw [hLdef]
          omega
        · rw [Lext_ge μ _ (by omega), show r - ((k : ℕ) + 1) = r - 1 - k by omega,
            hLs _ (by omega), hLs _ (by omega)]
          omega
      · intro y hy
        simp only [mem_coe, Fintype.mem_piFinset, mem_Ico, ha, Fin.coe_castSucc,
          Fin.val_succ] at hy
        simp only [mem_coe, mem_filter, mem_strip]
        constructor
        · intro i
          rw [lamNext_eq, ← Lext_fin lam i]
          by_cases hir : i.val < r
          · rw [dif_pos hir]
            have h := hy ⟨r - 1 - i.val, by omega⟩
            simp only at h
            rw [show r - (r - 1 - (i : ℕ)) = i + 1 by omega,
              show r - (r - 1 - (i : ℕ) + 1) = i by omega] at h
            rw [hLdef] at h
            omega
          · rw [dif_neg hir]
            have h3 := hLz (i.val + 1) (by omega)
            rw [hLdef] at h3
            exact ⟨by omega, Nat.zero_le _⟩
        · by_cases hrs : r < s
          · have := Lext_fin (fun i : Fin s => if h : i.val < r then
              y ⟨r - 1 - i.val, by omega⟩ - (r - 1 - i.val) else 0) ⟨r, hrs⟩
            simp only at this
            rw [this, dif_neg (lt_irrefl r)]
          · exact Lext_ge _ r (by omega)
      · intro μ hμ
        simp only [mem_coe, mem_filter] at hμ
        have hμA : Antitone μ := antitone_of_strip hlam hμ.1
        funext i
        by_cases hir : i.val < r
        · rw [dif_pos hir]
          simp only
          rw [show r - 1 - (r - 1 - (i : ℕ)) = i by omega, Lext_fin]
          omega
        · rw [dif_neg hir]
          have hrs : r < s := by have := i.isLt; omega
          have h0 : μ ⟨r, hrs⟩ = 0 := by rw [← Lext_fin μ ⟨r, hrs⟩]; exact hμ.2
          have := hμA (show (⟨r, hrs⟩ : Fin s) ≤ i from by show r ≤ i.val; omega)
          omega
      · intro y hy
        simp only [mem_coe, Fintype.mem_piFinset, mem_Ico, ha, Fin.coe_castSucc,
          Fin.val_succ] at hy
        funext k
        have hk := k.isLt
        have h := hy k
        by_cases hi : r - 1 - (k : ℕ) < s
        · have := Lext_fin (fun i : Fin s => if h : i.val < r then
            y ⟨r - 1 - i.val, by omega⟩ - (r - 1 - i.val) else 0) ⟨r - 1 - k, hi⟩
          simp only at this
          rw [this, dif_pos (by omega)]
          have e : (⟨r - 1 - (r - 1 - (k : ℕ)), by omega⟩ : Fin r) = k := by
            apply Fin.ext; simp only; omega
          rw [e]
          rw [show r - 1 - (r - 1 - (k : ℕ)) = k by omega]
          omega
        · rw [Lext_ge _ _ (by omega)]
          rw [show r - ((k : ℕ) + 1) = r - 1 - k by omega, hLs (r - 1 - k) (by omega),
            hLs (r - k) (by omega)] at h
          omega
      · intro μ _
        rw [Vl_eq_det]
        congr 2
        funext k
        simp only [ell]
        have := k.isLt
        push_cast [Nat.cast_sub (show (k : ℕ) ≤ r - 1 by omega), Nat.cast_sub (show 1 ≤ r by omega)]
        ring
    rw [hsum, hVS, ← hVa]
    have hH := HP_ne_zero L s
    have hsf := sf_ne_zero r
    have hfac : (r.factorial : ℚ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
    rw [sf_succ] at W
    field_simp
    linear_combination W
  · -- a nonzero row at index `r + 1`: both sides vanish
    have hrs : r + 1 < s := by by_contra h; exact hL (hLs _ (by omega))
    rw [CP_zero_of_row L s (r + 1) hrs (Nat.pos_of_ne_zero hL), zero_div]
    symm
    apply Finset.sum_eq_zero
    intro μ hμ
    have hμ' := mem_strip.mp hμ
    have h1 := (hμ' ⟨r, by omega⟩).1
    rw [lamNext_eq] at h1
    have hpos : 0 < Lext μ r := by
      have e : Lext μ r = μ ⟨r, by omega⟩ := Lext_fin μ ⟨r, by omega⟩
      have h2 : Lext lam (r + 1) ≤ μ ⟨r, by omega⟩ := h1
      have h3 : Lext lam (r + 1) ≠ 0 := hL
      rw [e]
      omega
    rw [CP_zero_of_row _ s r (by omega) hpos, zero_div]

/-- the hook-content formula -/
theorem hook_content : ∀ (r : ℕ) (lam : Fin s → ℕ), Antitone lam →
    (Fintype.card (SS lam r) : ℚ) = CP (Lext lam) s r / HP (Lext lam) s := by
  intro r
  induction r with
  | zero =>
    intro lam hlam
    rw [card_SS_zero]
    split_ifs with h
    · have h0 : ∀ i, Lext lam i = 0 := by
        intro i; simp only [Lext]; split_ifs with hi
        · exact h _
        · rfl
      simp [CP, HP, h0]
    · obtain ⟨i, hi⟩ : ∃ i, lam i ≠ 0 := by
        by_contra h'
        exact h (fun i => not_not.mp (fun hi => h' ⟨i, hi⟩))
      have hs : 0 < s := by have := i.isLt; omega
      have h0 : 0 < Lext lam 0 := by
        have e : Lext lam 0 = lam ⟨0, hs⟩ := Lext_fin lam ⟨0, hs⟩
        rw [e]
        have := hlam (show (⟨0, hs⟩ : Fin s) ≤ i from Nat.zero_le _)
        omega
      rw [CP_zero_of_row _ s 0 hs h0, zero_div]
      simp
  | succ r ih =>
    intro lam hlam
    rw [card_SS_succ hlam, Nat.cast_sum, HC_rec hlam r]
    apply Finset.sum_congr rfl
    intro μ hμ
    exact ih μ (antitone_of_strip hlam hμ)

end OMA.P_mo_422489

namespace OMA.P_mo_422489

open Finset Equiv

variable {s r : ℕ} {lam : Fin s → ℕ}

/-! ### weight-preserving straightening (same induction as `straighten`, tracking letter counts) -/

/-- letter counts of a word on boxes -/
def cntB (w : Word lam r) (a : Fin r) : ℕ := (univ.filter (fun b => w b = a)).card

theorem cntB_comp (w : Word lam r) (σ : Perm (Box lam)) : cntB (w ∘ σ) = cntB w := by
  funext a
  unfold cntB
  apply Finset.card_bij (fun b _ => σ b)
  · intro b hb; simpa using hb
  · intro b1 _ b2 _ h; exact σ.injective h
  · intro b hb; refine ⟨σ.symm b, ?_, by simp⟩; simpa using hb

/-- the span of the semistandard columns with prescribed letter counts -/
def SSpanC (lam : Fin s → ℕ) (r : ℕ) (c : Fin r → ℕ) : Submodule ℚ (RowCount lam r → ℚ) :=
  Submodule.span ℚ (Set.range (fun t : {t : SS lam r // cntB t.1 = c} => colv ℚ t.1.1))

theorem straightenC (hlam : Antitone lam) (w : Word lam r) : colv ℚ w ∈ SSpanC lam r (cntB w) := by
  suffices H : ∀ k, ∀ w : Word lam r, skey w = k → colv ℚ w ∈ SSpanC lam r (cntB w) from H _ w rfl
  intro k
  induction k using WellFoundedLT.induction with
  | _ k ih =>
  intro w hk
  have IH : ∀ v : Word lam r, skey v < skey w → colv ℚ v ∈ SSpanC lam r (cntB v) :=
    fun v hv => ih (skey v) (hk ▸ hv) v rfl
  by_cases hrep : ∃ b1 b2 : Box lam, b1 ≠ b2 ∧ b1.2.val = b2.2.val ∧ w b1 = w b2
  · obtain ⟨b1, b2, hne, hc, hw⟩ := hrep
    have : colv ℚ w = 0 := funext fun u => schurMap_eq_zero_of_rep ℚ u w b1 b2 hne hc hw
    rw [this]; exact Submodule.zero_mem _
  by_cases hinv : ∃ b1 b2 : Box lam, b1.2.val = b2.2.val ∧ b1.1 < b2.1 ∧ w b2 < w b1
  · obtain ⟨b1, b2, hc, hlt, hw⟩ := hinv
    have hne : b1 ≠ b2 := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have e := colv_comp_colPres ℚ w (swap b1 b2) (colPres_swap hc)
    rw [Perm.sign_swap hne] at e
    have : colv ℚ w = (-1 : ℚ) • colv ℚ (w ∘ swap b1 b2) := by
      rw [e, smul_smul]; simp
    rw [this]
    apply Submodule.smul_mem
    have hk2 : skey (w ∘ swap b1 b2) < skey w :=
      skey_lt_of_psi _ _ (colSum_comp_colPres _ w _ (colPres_swap hc)) (psi_swap_lt w b1 b2 hlt hw)
    have := IH (w ∘ swap b1 b2) hk2
    rwa [cntB_comp] at this
  have hcs : ∀ b b' : Box lam, b.2.val = b'.2.val → b.1 < b'.1 → w b < w b' := by
    intro b b' hc hlt
    rcases lt_trichotomy (w b) (w b') with h | h | h
    · exact h
    · exact absurd ⟨b, b', fun e => by rw [e] at hlt; exact lt_irrefl _ hlt, hc, h⟩ hrep
    · exact absurd ⟨b, b', hc, hlt, h⟩ hinv
  by_cases hss : IsSSYT w
  · exact Submodule.subset_span ⟨⟨⟨w, hss⟩, rfl⟩, rfl⟩
  have hadj : ∃ (i : Fin s) (j : ℕ) (hj : j + 1 < lam i),
      w ⟨i, ⟨j + 1, hj⟩⟩ < w ⟨i, ⟨j, by omega⟩⟩ := by
    by_contra hno
    apply hss
    refine ⟨row_mono_of_adj w (fun i j hj => not_lt.mp (fun h => hno ⟨i, j, hj, h⟩)), hcs⟩
  obtain ⟨i, j, hj, hv⟩ := hadj
  obtain ⟨S, c, he, hlt⟩ := garnir_step hlam w hcs i j hj hv
  rw [he]
  refine Submodule.sum_mem _ (fun σ hσ => Submodule.smul_mem _ _ ?_)
  have := IH _ (hlt σ hσ)
  rwa [cntB_comp] at this

/-- coordinates of a column in the semistandard columns of the same letter counts -/
noncomputable def CmC (hlam : Antitone lam) (c : Fin r → ℕ) (t : {t : SS lam r // cntB t.1 = c})
    (w : Word lam r) : ℚ := by
  classical
  exact if hw : IsSSYT w ∧ cntB w = c then (if t.1.1 = w then 1 else 0)
    else if hc : cntB w = c then
      Classical.choose ((Submodule.mem_span_range_iff_exists_fun ℚ).mp (hc ▸ straightenC hlam w)) t
    else 0

theorem CmC_ss (hlam : Antitone lam) (c : Fin r → ℕ) (t t' : {t : SS lam r // cntB t.1 = c}) :
    CmC hlam c t t'.1.1 = if t = t' then 1 else 0 := by
  classical
  unfold CmC
  rw [dif_pos ⟨t'.1.2, t'.2⟩]
  by_cases h : t = t'
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro h2
    apply h
    exact Subtype.ext (Subtype.ext h2)

theorem CmC_factor (hlam : Antitone lam) (c : Fin r → ℕ) (w : Word lam r) (hw : cntB w = c)
    (u : RowCount lam r) :
    schurMap ℚ lam r u w = ∑ t : {t : SS lam r // cntB t.1 = c}, CmC hlam c t w *
      schurMap ℚ lam r u t.1.1 := by
  classical
  by_cases hss : IsSSYT w
  · have hdef : ∀ t : {t : SS lam r // cntB t.1 = c}, CmC hlam c t w = if t.1.1 = w then 1 else 0 := by
      intro t; unfold CmC; rw [dif_pos ⟨hss, hw⟩]
    simp only [hdef, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single ⟨⟨w, hss⟩, hw⟩]
    · simp
    · intro t _ ht
      rw [if_neg]
      intro h2; apply ht; exact Subtype.ext (Subtype.ext h2)
    · intro h; exact absurd (mem_univ _) h
  · have hdef : ∀ t : {t : SS lam r // cntB t.1 = c}, CmC hlam c t w =
        Classical.choose ((Submodule.mem_span_range_iff_exists_fun ℚ).mp (hw ▸ straightenC hlam w)) t := by
      intro t; unfold CmC; rw [dif_neg (fun h => hss h.1), dif_pos hw]
    simp only [hdef]
    have hspec := Classical.choose_spec
      ((Submodule.mem_span_range_iff_exists_fun ℚ).mp (hw ▸ straightenC hlam w))
    have := congrFun hspec u
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, colv] at this
    rw [← this]

end OMA.P_mo_422489

namespace OMA.P_mo_422489

open scoped Classical
open Finset Equiv

variable {n : ℕ}

/-! ### the action of the group algebra on words `Fin n → Fin r` -/

/-- matrix entry of the action of `x` on words -/
noncomputable def Rm {r : ℕ} (x : A n) (v v' : Fin n → Fin r) : ℚ :=
  ∑ π ∈ univ.filter (fun π : G n => v' ∘ ⇑π⁻¹ = v), x.coeff π

theorem Rm_eq_sum {r : ℕ} (x : A n) (v v' : Fin n → Fin r) :
    Rm x v v' = ∑ π : G n, if v' ∘ ⇑π⁻¹ = v then x.coeff π else 0 := by
  unfold Rm; rw [Finset.sum_filter]

theorem Rm_diag {r : ℕ} (x : A n) (v : Fin n → Fin r) : Rm x v v = Dg x v := by
  unfold Rm Dg
  congr 1
  ext π
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h
    funext i
    have := congrFun h (π i)
    simp only [Function.comp_apply, perm_inv_apply_self] at this
    exact this.symm
  · intro h
    funext i
    have := congrFun h (π⁻¹ i)
    simp only [Function.comp_apply, perm_apply_inv_self] at this
    exact this.symm

theorem Rm_mul {r : ℕ} (x y : A n) (v v'' : Fin n → Fin r) :
    Rm (x * y) v v'' = ∑ v' : Fin n → Fin r, Rm x v v' * Rm y v' v'' := by
  have rhs : ∑ v' : Fin n → Fin r, Rm x v v' * Rm y v' v'' =
      ∑ σ : G n, ∑ τ : G n, if v'' ∘ ⇑τ⁻¹ ∘ ⇑σ⁻¹ = v then x.coeff σ * y.coeff τ else 0 := by
    simp only [Rm_eq_sum, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro σ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro τ _
    rw [Finset.sum_eq_single (v'' ∘ ⇑τ⁻¹)]
    · rw [if_pos rfl]
      by_cases h : v'' ∘ ⇑τ⁻¹ ∘ ⇑σ⁻¹ = v
      · have h' : (v'' ∘ ⇑τ⁻¹) ∘ ⇑σ⁻¹ = v := h
        rw [if_pos h', if_pos h]
      · have h' : ¬ (v'' ∘ ⇑τ⁻¹) ∘ ⇑σ⁻¹ = v := h
        rw [if_neg h', if_neg h, zero_mul]
    · intro v' _ hv'
      rw [if_neg (Ne.symm hv'), mul_zero]
    · intro h; exact absurd (mem_univ _) h
  rw [rhs, Rm_eq_sum]
  simp only [coeff_mul_sum]
  have lhs : ∀ π : G n, (if v'' ∘ ⇑π⁻¹ = v then ∑ σ : G n, x.coeff σ * y.coeff (σ⁻¹ * π) else 0) =
      ∑ σ : G n, if v'' ∘ ⇑π⁻¹ = v then x.coeff σ * y.coeff (σ⁻¹ * π) else 0 := by
    intro π; split_ifs <;> simp
  simp only [lhs]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro σ _
  rw [← Equiv.sum_comp (Equiv.mulLeft σ)]
  apply Finset.sum_congr rfl; intro τ _
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left, mul_inv_rev, Equiv.Perm.coe_mul]
  try rfl

theorem Rm_ne_zero_imp {r : ℕ} (x : A n) (v v' : Fin n → Fin r) (h : Rm x v v' ≠ 0) :
    ∃ π : G n, v' ∘ ⇑π⁻¹ = v := by
  by_contra hno
  apply h
  unfold Rm
  apply Finset.sum_eq_zero
  intro π hπ
  simp only [mem_filter, mem_univ, true_and] at hπ
  exact absurd ⟨π, hπ⟩ hno

/-- letter counts of a word on `Fin n` -/
def cnt {r : ℕ} (v : Fin n → Fin r) (a : Fin r) : ℕ := (univ.filter (fun i => v i = a)).card

theorem cnt_comp {r : ℕ} (v : Fin n → Fin r) (σ : G n) : cnt (v ∘ ⇑σ) = cnt v := by
  funext a
  unfold cnt
  apply Finset.card_bij (fun i _ => σ i)
  · intro i hi; simpa using hi
  · intro i1 _ i2 _ h; exact σ.injective h
  · intro i hi; refine ⟨σ.symm i, ?_, by simp⟩; simpa using hi

/-! ### transport between `Fin n` and the boxes of a tableau -/

variable (T : YoungTableau n)

/-- the boxes of the tableau shape -/
abbrev BoxT := Box T.rowLen

def boxSub : BoxT T ≃ {p : Fin T.numRows × ℕ // p.2 < T.rowLen p.1} where
  toFun b := ⟨(b.1, b.2.val), b.2.isLt⟩
  invFun q := ⟨q.1.1, ⟨q.1.2, q.2⟩⟩
  left_inv b := rfl
  right_inv q := rfl

def bt : BoxT T ≃ Fin n := (boxSub T).trans T.toEquiv

theorem bt_symm_fst (x : Fin n) : ((bt T).symm x).1 = rowOf T x := rfl

theorem bt_symm_snd (x : Fin n) : ((bt T).symm x).2.val = colOf T x := rfl

theorem rowOf_bt (b : BoxT T) : rowOf T (bt T b) = b.1 :=
  congrArg Sigma.fst ((bt T).symm_apply_apply b)

theorem colOf_bt (b : BoxT T) : colOf T (bt T b) = b.2.val := by
  have := congrArg (fun b' : BoxT T => b'.2.val) ((bt T).symm_apply_apply b)
  exact this

/-- conjugate of a permutation of `Fin n` to the boxes -/
def toBox (q : G n) : Perm (BoxT T) := (bt T).symm.permCongr q

theorem toBox_apply (q : G n) (b : BoxT T) : toBox T q b = (bt T).symm (q (bt T b)) := rfl

theorem sign_toBox (q : G n) : Perm.sign (toBox T q) = Perm.sign q :=
  Perm.sign_permCongr _ _

theorem colPres_toBox_iff (q : G n) : ColPres (toBox T q) ↔ q ∈ colSubgroup T := by
  constructor
  · intro h x
    have := h ((bt T).symm x)
    rw [toBox_apply, Equiv.apply_symm_apply] at this
    exact this
  · intro h b
    rw [toBox_apply, bt_symm_snd, ← colOf_bt T b]
    exact h (bt T b)

theorem rowPres_toBox_iff (p : G n) : (∀ b, (toBox T p b).1 = b.1) ↔ p ∈ rowSubgroup T := by
  constructor
  · intro h x
    have := h ((bt T).symm x)
    rw [toBox_apply, Equiv.apply_symm_apply] at this
    exact this
  · intro h b
    rw [toBox_apply, bt_symm_fst, ← rowOf_bt T b]
    exact h (bt T b)

/-- row counts of a word on `Fin n`, read on the boxes -/
def rcT {r : ℕ} (v : Fin n → Fin r) : RowCount T.rowLen r := rowCount (v ∘ bt T)

/-- number of row-preserving permutations fixing a word -/
noncomputable def mT {r : ℕ} (v : Fin n → Fin r) : ℕ :=
  (univ.filter (fun p : G n => p ∈ rowSubgroup T ∧ v ∘ ⇑p = v)).card

theorem mT_pos {r : ℕ} (v : Fin n → Fin r) : 0 < mT T v := by
  apply Finset.card_pos.mpr
  exact ⟨1, by simp [Subgroup.one_mem]⟩

theorem exists_row_iff {r : ℕ} (u v : Fin n → Fin r) :
    (∃ p : G n, p ∈ rowSubgroup T ∧ u = v ∘ ⇑p) ↔ rcT T u = rcT T v := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    unfold rcT
    have e : v ∘ ⇑p ∘ ⇑(bt T) = (v ∘ ⇑(bt T)) ∘ ⇑(toBox T p) := by
      funext b; simp [toBox_apply]
    rw [show (v ∘ ⇑p) ∘ ⇑(bt T) = v ∘ ⇑p ∘ ⇑(bt T) from rfl, e]
    exact rowCount_comp_rowPres _ _ ((rowPres_toBox_iff T p).mpr hp)
  · intro h
    obtain ⟨Q, hQ, hv⟩ := exists_rowPerm (v ∘ bt T) (u ∘ bt T) h.symm
    refine ⟨(bt T).permCongr Q, ?_, ?_⟩
    · intro x
      simp only [Equiv.permCongr_apply]
      rw [rowOf_bt]
      exact hQ ((bt T).symm x)
    · funext x
      have := congrFun hv ((bt T).symm x)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
      simp only [Function.comp_apply, Equiv.permCongr_apply]
      exact this

theorem card_row_fiber {r : ℕ} (u v : Fin n → Fin r) :
    (univ.filter (fun p : G n => p ∈ rowSubgroup T ∧ u = v ∘ ⇑p)).card =
      if rcT T u = rcT T v then mT T v else 0 := by
  split_ifs with h
  · obtain ⟨p0, hp0, hu⟩ := (exists_row_iff T u v).mpr h
    unfold mT
    apply Finset.card_bij (fun p _ => p * p0⁻¹)
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      refine ⟨(rowSubgroup T).mul_mem hp.1 ((rowSubgroup T).inv_mem hp0), ?_⟩
      funext x
      have := congrFun hp.2 (p0⁻¹ x)
      rw [hu] at this
      simp only [Function.comp_apply, perm_apply_inv_self] at this
      simp only [Function.comp_apply, Equiv.Perm.coe_mul]
      exact this.symm
    · intro a _ b _ hab; exact mul_right_cancel hab
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      refine ⟨p * p0, ?_, by group⟩
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨(rowSubgroup T).mul_mem hp.1 hp0, ?_⟩
      rw [hu]
      funext x
      have := congrFun hp.2 (p0 x)
      simp only [Function.comp_apply, Equiv.Perm.coe_mul] at this ⊢
      exact this.symm
  · rw [Finset.card_eq_zero]
    ext p
    simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
    intro hp hu
    exact h ((exists_row_iff T u v).mp ⟨p, hp, hu⟩)

theorem cY_coeff (π : G n) : (cY T).coeff π =
    ∑ p ∈ rowFinset T, ∑ q ∈ colFinset T,
      if p * q = π then ((Perm.sign q : ℤ) : ℚ) else 0 := by
  unfold cY
  rw [rowSymm_eq, colAntiSymm_eq, Finset.sum_mul]
  simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul]
  rw [coeff_finsum]
  apply Finset.sum_congr rfl; intro p _
  rw [coeff_finsum]
  apply Finset.sum_congr rfl; intro q _
  rw [coeff_single']

theorem schur_as_col {r : ℕ} (u : RowCount T.rowLen r) (w' : Fin n → Fin r) :
    schurMap ℚ T.rowLen r u (w' ∘ bt T) =
      ∑ q ∈ colFinset T, ((Perm.sign q : ℤ) : ℚ) * (if rcT T (w' ∘ ⇑q⁻¹) = u then 1 else 0) := by
  unfold schurMap
  rw [← Equiv.sum_comp ((Equiv.inv (G n)).trans (bt T).symm.permCongr)]
  unfold colFinset
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q _
  have e1 : ((Equiv.inv (G n)).trans (bt T).symm.permCongr) q = toBox T q⁻¹ := rfl
  rw [e1]
  have hw : (w' ∘ ⇑(bt T)) ∘ ⇑(toBox T q⁻¹) = (w' ∘ ⇑q⁻¹) ∘ ⇑(bt T) := by
    funext b; simp [toBox_apply]
  rw [hw, sign_toBox, Perm.sign_inv]
  have hc : ColPres (toBox T q⁻¹) ↔ q ∈ colSubgroup T := by
    rw [colPres_toBox_iff]; exact (colSubgroup T).inv_mem_iff
  by_cases hq : q ∈ colSubgroup T
  · rw [if_pos hq]
    unfold rcT
    by_cases h : rowCount ((w' ∘ ⇑q⁻¹) ∘ ⇑(bt T)) = u
    · rw [if_pos ⟨hc.mpr hq, h⟩, if_pos h, mul_one]
    · rw [if_neg (fun hh => h hh.2), if_neg h, mul_zero]
  · rw [if_neg hq, if_neg (fun hh => hq (hc.mp hh.1))]

theorem Rm_cY {r : ℕ} (v v' : Fin n → Fin r) :
    Rm (cY T) v v' = (mT T v : ℚ) * schurMap ℚ T.rowLen r (rcT T v) (v' ∘ bt T) := by
  -- expand the coefficient and collapse the sum over π
  have h1 : Rm (cY T) v v' = ∑ p ∈ rowFinset T, ∑ q ∈ colFinset T,
      if v' ∘ ⇑(p * q)⁻¹ = v then ((Perm.sign q : ℤ) : ℚ) else 0 := by
    unfold Rm
    simp only [cY_coeff]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro q _
    rw [Finset.sum_ite_eq]
    simp only [mem_filter, mem_univ, true_and]
  -- count the row permutations
  have h2 : Rm (cY T) v v' = ∑ q ∈ colFinset T, ((Perm.sign q : ℤ) : ℚ) *
      (if rcT T (v' ∘ ⇑q⁻¹) = rcT T v then (mT T v : ℚ) else 0) := by
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro q _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have e : (rowFinset T).filter (fun p => v' ∘ ⇑(p * q)⁻¹ = v) =
        univ.filter (fun p : G n => p ∈ rowSubgroup T ∧ v' ∘ ⇑q⁻¹ = v ∘ ⇑p) := by
      ext p
      simp only [mem_filter, mem_rowFinset, mem_univ, true_and]
      apply and_congr_right
      intro _
      constructor
      · intro he
        funext x
        have := congrFun he (p x)
        simp only [Function.comp_apply, mul_inv_rev, Equiv.Perm.coe_mul,
          perm_inv_apply_self] at this
        simp only [Function.comp_apply]
        exact this
      · intro he
        funext x
        have := congrFun he (p⁻¹ x)
        simp only [Function.comp_apply, perm_apply_inv_self] at this
        simp only [Function.comp_apply, mul_inv_rev, Equiv.Perm.coe_mul]
        exact this
    rw [e, card_row_fiber T (v' ∘ ⇑q⁻¹) v]
    split_ifs <;> simp [mul_comm]
  rw [h2, schur_as_col T (rcT T v) v', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  split_ifs <;> ring

end OMA.P_mo_422489

namespace OMA.P_mo_422489

open scoped Classical
open Finset Equiv Matrix

/-! ### trace of a quasi-idempotent that factors through an injective map -/

theorem trace_of_factor {V J : Type*} [Fintype V] [Fintype J] [DecidableEq J]
    (R : V → V → ℚ) (Z : V → J → ℚ) (Cm : J → V → ℚ) (emb : J → V) (κ : ℚ)
    (h1 : ∀ v v', R v v' = ∑ t, Z v t * Cm t v')
    (h2 : ∀ t t', Cm t (emb t') = if t = t' then 1 else 0)
    (h3 : ∀ v v'', ∑ v', R v v' * R v' v'' = κ * R v v'')
    (h4 : ∀ x : J → ℚ, (∀ v, ∑ t, Z v t * x t = 0) → x = 0) :
    ∑ v, R v v = κ * Fintype.card J := by
  have hZ : ∀ v t', R v (emb t') = Z v t' := by
    intro v t'
    rw [h1]
    simp only [h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, if_true]
  have hN : ∀ t0 t', ∑ v, Cm t0 v * Z v t' = if t0 = t' then κ else 0 := by
    intro t0 t'
    have key : ∀ v, ∑ t, Z v t * ((∑ v', Cm t v' * Z v' t') - if t = t' then κ else 0) = 0 := by
      intro v
      have e3 := h3 v (emb t')
      simp only [hZ] at e3
      have e4 : ∑ v', R v v' * Z v' t' = ∑ t, Z v t * ∑ v', Cm t v' * Z v' t' := by
        simp only [h1, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro t _
        apply Finset.sum_congr rfl; intro v' _
        ring
      rw [e4] at e3
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ,
        if_true]
      rw [e3]; ring
    have := h4 _ key
    have := congrFun this t0
    simp only [Pi.zero_apply] at this
    linarith
  calc ∑ v, R v v = ∑ v, ∑ t, Z v t * Cm t v := by simp only [h1]
    _ = ∑ t, ∑ v, Cm t v * Z v t := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro t _
        apply Finset.sum_congr rfl; intro v _; ring
    _ = ∑ t : J, κ := by simp only [hN, eq_self_iff_true, if_true]
    _ = κ * Fintype.card J := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

variable {n : ℕ}

theorem Rm_smul {r : ℕ} (c : ℚ) (x : A n) (v v' : Fin n → Fin r) :
    Rm (c • x) v v' = c * Rm x v v' := by
  simp [Rm, coeff_smul', Finset.mul_sum]

theorem cnt_eq_of_Rm {r : ℕ} (x : A n) (v v' : Fin n → Fin r) (h : Rm x v v' ≠ 0) :
    cnt v = cnt v' := by
  obtain ⟨π, hπ⟩ := Rm_ne_zero_imp x v v' h
  rw [← hπ, cnt_comp]

variable (T : YoungTableau n)

theorem cnt_comp_bt_symm {r : ℕ} (w : Word T.rowLen r) : cnt (w ∘ (bt T).symm) = cntB w := by
  funext a
  unfold cnt cntB
  apply Finset.card_bij (fun i _ => (bt T).symm i)
  · intro i hi; simpa using hi
  · intro i1 _ i2 _ h; exact (bt T).symm.injective h
  · intro b hb; refine ⟨bt T b, ?_, by simp⟩; simpa using hb

theorem cntB_comp_bt {r : ℕ} (v : Fin n → Fin r) : cntB (v ∘ bt T) = cnt v := by
  have := cnt_comp_bt_symm T (v ∘ bt T)
  rw [← this]
  congr 1
  funext i; simp

/-- the weight-refined trace of a Young symmetrizer on words -/
theorem trace_weight (hlam : Antitone T.rowLen) {r : ℕ} (c0 : Fin r → ℕ) :
    ∑ v ∈ univ.filter (fun v : Fin n → Fin r => cnt v = c0), Dg (cY T) v =
      kap T * Fintype.card {t : SS T.rowLen r // cntB t.1 = c0} := by
  let V := {v : Fin n → Fin r // cnt v = c0}
  let J := {t : SS T.rowLen r // cntB t.1 = c0}
  let emb : J → V := fun t => ⟨t.1.1 ∘ (bt T).symm, by rw [cnt_comp_bt_symm]; exact t.2⟩
  have hemb : ∀ t : J, (emb t).1 ∘ bt T = t.1.1 := by
    intro t; funext b; simp [emb]
  let R : V → V → ℚ := fun v v' => Rm (cY T) v.1 v'.1
  let Z : V → J → ℚ := fun v t => Rm (cY T) v.1 (emb t).1
  let Cm : J → V → ℚ := fun t v => CmC hlam c0 t (v.1 ∘ bt T)
  have h1 : ∀ v v', R v v' = ∑ t, Z v t * Cm t v' := by
    intro v v'
    simp only [R, Z, Cm, Rm_cY, hemb]
    rw [CmC_factor hlam c0 (v'.1 ∘ bt T) (by rw [cntB_comp_bt]; exact v'.2), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro t _; ring
  have h2 : ∀ t t', Cm t (emb t') = if t = t' then 1 else 0 := by
    intro t t'
    simp only [Cm, hemb]
    exact CmC_ss hlam c0 t t'
  have h3 : ∀ v v'', ∑ v', R v v' * R v' v'' = kap T * R v v'' := by
    intro v v''
    simp only [R]
    rw [← Rm_smul, ← cY_sq, Rm_mul]
    -- restrict the full sum to `V`
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (univ.filter (fun v' : Fin n → Fin r => cnt v' = c0)))]
    · rw [Finset.sum_subtype (univ.filter (fun v' : Fin n → Fin r => cnt v' = c0))
        (p := fun v' => cnt v' = c0) (by intro x; simp)]
    · intro v' _ hv'
      simp only [mem_filter, mem_univ, true_and] at hv'
      by_contra hne
      have h0 : Rm (cY T) v.1 v' ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
      exact hv' ((cnt_eq_of_Rm _ _ _ h0).symm.trans v.2)
  have h4 : ∀ x : J → ℚ, (∀ v, ∑ t, Z v t * x t = 0) → x = 0 := by
    intro x hx
    let x' : SS T.rowLen r → ℚ := fun t => if h : cntB t.1 = c0 then x ⟨t, h⟩ else 0
    have hY : Ycol ℚ *ᵥ x' = 0 := by
      funext u
      simp only [Matrix.mulVec, dotProduct, Ycol, Matrix.submatrix_apply, id, Pi.zero_apply]
      have hsplit : ∑ t : SS T.rowLen r, schurMap ℚ T.rowLen r u t.1 * x' t =
          ∑ t : J, schurMap ℚ T.rowLen r u t.1.1 * x t := by
        rw [← Finset.sum_subset (Finset.subset_univ (univ.filter (fun t : SS T.rowLen r => cntB t.1 = c0)))]
        · rw [Finset.sum_subtype (univ.filter (fun t : SS T.rowLen r => cntB t.1 = c0))
            (p := fun t => cntB t.1 = c0) (by intro t; simp)]
          apply Finset.sum_congr rfl; intro t _
          simp only [x', dif_pos t.2]
        · intro t _ ht
          simp only [mem_filter, mem_univ, true_and] at ht
          simp only [x', dif_neg ht, mul_zero]
      rw [hsplit]
      by_cases hu : ∃ v : V, rcT T v.1 = u
      · obtain ⟨v, rfl⟩ := hu
        have := hx v
        simp only [Z, Rm_cY, hemb] at this
        have hm : (mT T v.1 : ℚ) ≠ 0 := by exact_mod_cast (mT_pos T v.1).ne'
        have e : ∑ t : J, (mT T v.1 : ℚ) * schurMap ℚ T.rowLen r (rcT T v.1) t.1.1 * x t =
            (mT T v.1 : ℚ) * ∑ t : J, schurMap ℚ T.rowLen r (rcT T v.1) t.1.1 * x t := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
        rw [e] at this
        exact (mul_eq_zero.mp this).resolve_left hm
      · apply Finset.sum_eq_zero
        intro t _
        have hz : schurMap ℚ T.rowLen r u t.1.1 = 0 := by
          unfold schurMap
          apply Finset.sum_eq_zero
          intro P _
          rw [if_neg]
          rintro ⟨_, hP⟩
          apply hu
          refine ⟨⟨(t.1.1 ∘ P) ∘ (bt T).symm, ?_⟩, ?_⟩
          · rw [cnt_comp_bt_symm, cntB_comp]; exact t.2
          · unfold rcT
            rw [← hP]
            congr 1
            funext b; simp
        rw [hz, zero_mul]
    have h0 := Ycol_inj ℚ x' hY
    funext t
    have := congrFun h0 t.1
    simp only [x', dif_pos t.2, Pi.zero_apply] at this
    exact this
  have main := trace_of_factor R Z Cm emb (kap T) h1 h2 h3 h4
  rw [Finset.sum_subtype (univ.filter (fun v : Fin n → Fin r => cnt v = c0))
    (p := fun v => cnt v = c0) (by intro x; simp)]
  simp only [R, Rm_diag] at main
  exact main

end OMA.P_mo_422489

/-! Counting words fixed by a permutation: copied (private removed) from the accepted proof of arxiv-2005.13566
(lefttosolve, proofs/arxiv-2005.13566.lean, OMA.P_arxiv_2005_13566), itself adapted from the-omega-institute/trureturing
(author Loning), Apache License 2.0. Credit: the authors named there. -/

namespace OMA.P_mo_422489

noncomputable section

/-- The number of cycles of a permutation, fixed points included. -/
def actualCycleCount {I : Type*} [Fintype I] (sigma : Equiv.Perm I) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid sigma))

variable {V : Type*} [Fintype V] [DecidableEq V]

def cycleTag (g : Equiv.Perm V) (v : V) :
    Function.fixedPoints g ⊕ (g.cycleFactorsFinset : Set (Equiv.Perm V)) := by
  classical
  exact if hv : g v = v then .inl ⟨v, hv⟩
    else .inr ⟨g.cycleOf v,
      Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
        (Equiv.Perm.mem_support.mpr hv)⟩

theorem cycleTag_eq_iff (g : Equiv.Perm V) (v w : V) :
    cycleTag g v = cycleTag g w ↔ g.SameCycle v w := by
  classical
  by_cases hv : g v = v <;> by_cases hw : g w = w
  · constructor
    · intro ht
      have e : (⟨v, hv⟩ : Function.fixedPoints g) = ⟨w, hw⟩ := by
        simpa [cycleTag, hv, hw] using ht
      have h : v = w := congrArg Subtype.val e
      subst w
      exact Equiv.Perm.SameCycle.refl g v
    · intro h
      have e : v = w := h.eq_of_left hv
      subst w
      rfl
  · simp only [cycleTag, hv, hw, dite_true, dite_false, Sum.inl_ne_inr, false_iff]
    intro h
    exact hw (h.apply_eq_self_iff.mp hv)
  · simp only [cycleTag, hv, hw, dite_true, dite_false, Sum.inr_ne_inl, false_iff]
    intro h
    exact hv (h.apply_eq_self_iff.mpr hw)
  · simp only [cycleTag, hv, hw, dite_false, Sum.inr.injEq, Subtype.mk.injEq]
    exact (Equiv.Perm.sameCycle_iff_cycleOf_eq_of_mem_support
      (Equiv.Perm.mem_support.mpr hv) (Equiv.Perm.mem_support.mpr hw)).symm

theorem cycleTag_surjective (g : Equiv.Perm V) : Function.Surjective (cycleTag g) := by
  classical
  intro q
  cases q with
  | inl v =>
    have hv : g v.val = v.val := v.prop
    exact ⟨v.val, by simp [cycleTag, hv]⟩
  | inr c =>
    obtain ⟨v, hv⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.prop).1.nonempty_support
    have hg : g v ≠ v := Equiv.Perm.mem_support.mp
      (Equiv.Perm.mem_cycleFactorsFinset_support_le c.prop hv)
    have hc : g.cycleOf v = c.val := (Equiv.Perm.cycle_is_cycleOf hv c.prop).symm
    exact ⟨v, by simp [cycleTag, hg, hc]⟩

theorem cycleCount_eq (g : Equiv.Perm V) :
    actualCycleCount g = Fintype.card (Function.fixedPoints g) + g.cycleType.card := by
  classical
  let tag : Quotient (Equiv.Perm.SameCycle.setoid g) →
      Function.fixedPoints g ⊕ (g.cycleFactorsFinset : Set (Equiv.Perm V)) :=
    Quotient.lift (cycleTag g) (fun v w h => (cycleTag_eq_iff g v w).mpr h)
  have hi : Function.Injective tag := by
    intro q r
    refine Quotient.inductionOn₂ q r ?_
    intro v w h
    exact Quotient.sound ((cycleTag_eq_iff g v w).mp h)
  have hs : Function.Surjective tag := by
    intro q
    obtain ⟨v, hv⟩ := cycleTag_surjective g q
    exact ⟨Quotient.mk _ v, hv⟩
  have h := Fintype.card_congr (Equiv.ofBijective tag ⟨hi, hs⟩)
  simpa [actualCycleCount, Nat.card_eq_fintype_card, Equiv.Perm.cycleType] using h


def allFixed (g : Equiv.Perm V) (c : ℕ) : Finset (V → Fin c) := by
  classical
  exact Finset.univ.filter (fun f => ∀ v, f (g v) = f v)

omit [Fintype V] [DecidableEq V] in
theorem fixed_sameCycle [Finite V] {B : Type*} (g : Equiv.Perm V) (f : V → B)
    (hf : ∀ v, f (g v) = f v) {v w : V} (h : g.SameCycle v w) : f v = f w := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  have hi := (show Function.Semiconj f g id from hf).iterate_right n v
  have hp : f ((g ^ n) v) = f v := by
    simpa only [Equiv.Perm.coe_pow, Function.iterate_id, id_eq] using hi
  exact (hn ▸ hp).symm

theorem allFixed_card (g : Equiv.Perm V) (c : ℕ) :
    (allFixed g c).card = c ^ actualCycleCount g := by
  classical
  have e : {f : V → Fin c // ∀ v, f (g v) = f v} ≃
      {f : V → Fin c // Equiv.Perm.SameCycle.setoid g ≤ Setoid.ker f} :=
    Equiv.subtypeEquivRight (fun f => ⟨
      fun hf _ _ h => fixed_sameCycle g f hf h,
      fun hf v => hf (Equiv.Perm.sameCycle_apply_right.mpr
        (Equiv.Perm.SameCycle.refl g v)).symm⟩)
  have h := Fintype.card_congr (e.trans (Setoid.liftEquiv (Equiv.Perm.SameCycle.setoid g)))
  simpa [Fintype.subtype_card, allFixed, Fintype.card_fun, actualCycleCount, Nat.card_eq_fintype_card] using h


end

end OMA.P_mo_422489

namespace OMA.P_mo_422489

open scoped Classical
open Finset Equiv

variable {n : ℕ}

theorem cyc_eq (σ : G n) : cyc σ = σ.cycleType.card + (n - σ.cycleType.sum) := by
  unfold cyc
  rw [Equiv.Perm.parts_partition, Multiset.card_add, Multiset.card_replicate,
    Equiv.Perm.sum_cycleType, Fintype.card_fin]

theorem actualCycleCount_eq (σ : G n) : actualCycleCount σ = cyc σ := by
  rw [cycleCount_eq, Equiv.Perm.card_fixedPoints, cyc_eq, Fintype.card_fin]
  omega

theorem card_fixed_words (d : ℕ) (σ : G n) :
    (univ.filter (fun v : Fin n → Fin d => v ∘ ⇑σ = v)).card = d ^ cyc σ := by
  rw [← actualCycleCount_eq, ← allFixed_card σ d]
  unfold allFixed
  congr 1
  ext v
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h x; exact congrFun h x
  · intro h; funext x; exact h x

theorem sum_Dg (d : ℕ) (x : A n) :
    ∑ v : Fin n → Fin d, Dg x v = ∑ σ : G n, x.coeff σ * (d : ℚ) ^ cyc σ := by
  unfold Dg
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_fixed_words, mul_comm]
  push_cast; ring

theorem tau_theta_mul (d : ℕ) (x : A n) :
    tau (theta d * x) = ∑ v : Fin n → Fin d, Dg x v := by
  rw [sum_Dg, tau, coeff_mul_sum]
  simp only [theta_coeff, mul_one]
  rw [← Equiv.sum_comp (Equiv.inv (G n))]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Equiv.inv_apply, inv_inv, cyc_inv]
  ring

variable (T : YoungTableau n)

theorem trace_total (hlam : Antitone T.rowLen) (r : ℕ) :
    ∑ v : Fin n → Fin r, Dg (cY T) v = kap T * Fintype.card (SS T.rowLen r) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ.image cnt) (g := cnt)
    (fun v _ => mem_image_of_mem cnt (mem_univ v))]
  have e1 : ∀ c0 ∈ univ.image (cnt (n := n) (r := r)),
      ∑ v ∈ univ.filter (fun v : Fin n → Fin r => cnt v = c0), Dg (cY T) v =
        kap T * Fintype.card {t : SS T.rowLen r // cntB t.1 = c0} := by
    intro c0 _
    exact trace_weight T hlam c0
  rw [Finset.sum_congr rfl e1, ← Finset.mul_sum]
  congr 1
  have hc : Fintype.card (SS T.rowLen r) = ∑ c0 ∈ univ.image (cnt (n := n) (r := r)),
      (univ.filter (fun t : SS T.rowLen r => cntB t.1 = c0)).card := by
    rw [← Finset.card_univ]
    apply Finset.card_eq_sum_card_fiberwise
    intro t _
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨t.1 ∘ (bt T).symm, mem_univ _,
      cnt_comp_bt_symm T t.1⟩)
  rw [hc, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro c0 _
  rw [Fintype.card_subtype]

end OMA.P_mo_422489

namespace OMA.P_mo_422489

open scoped Classical
open Finset Equiv Polynomial

variable {n : ℕ} (T : YoungTableau n)

/-- hook product of the shape of a tableau -/
noncomputable def HT : ℚ := ∏ b : BoxT T, (hook T.rowLen b : ℚ)

/-- content product of the shape of a tableau at `d` -/
noncomputable def CT (d : ℕ) : ℚ := ∏ b : BoxT T, ((d : ℚ) + (b.2.val : ℚ) - (b.1.val : ℚ))

theorem HT_eq : HT T = HP (Lext T.rowLen) T.numRows := by
  have := box_prod T.rowLen (fun i j => (hookN (Lext T.rowLen) T.numRows i j : ℚ))
  rw [HP, ← this]
  apply Finset.prod_congr rfl
  intro b _
  rw [hook_eq]

theorem HT_ne_zero : HT T ≠ 0 := by rw [HT_eq]; exact HP_ne_zero _ _

theorem card_SS_mul_HT (hlam : Antitone T.rowLen) (d : ℕ) :
    (Fintype.card (SS T.rowLen d) : ℚ) * HT T = CT T d := by
  rw [hook_content d T.rowLen hlam, HT_eq]
  have h2 : CT T d = CP (Lext T.rowLen) T.numRows d := by
    have := box_prod T.rowLen (fun i j => (d : ℚ) + j - i)
    unfold CT
    rw [this]
    rfl
  rw [h2, div_mul_cancel₀ _ (HP_ne_zero _ _)]

theorem card_BoxT : Fintype.card (BoxT T) = n := by
  rw [Fintype.card_congr (bt T), Fintype.card_fin]

theorem cyc_le (σ : G n) : cyc σ ≤ n := by
  rw [cyc_eq]
  have h1 := Equiv.Perm.sum_cycleType_le σ
  rw [Fintype.card_fin] at h1
  have h2 : 2 * σ.cycleType.card ≤ σ.cycleType.sum := by
    have := Multiset.card_nsmul_le_sum (s := σ.cycleType) (a := 2)
      (fun x hx => Equiv.Perm.two_le_of_mem_cycleType hx)
    simpa [nsmul_eq_mul, mul_comm] using this
  omega

theorem cyc_eq_n_iff (σ : G n) : cyc σ = n ↔ σ = 1 := by
  constructor
  · intro h
    rw [cyc_eq] at h
    have h1 := Equiv.Perm.sum_cycleType_le σ
    rw [Fintype.card_fin] at h1
    have h2 : 2 * σ.cycleType.card ≤ σ.cycleType.sum := by
      have := Multiset.card_nsmul_le_sum (s := σ.cycleType) (a := 2)
        (fun x hx => Equiv.Perm.two_le_of_mem_cycleType hx)
      simpa [nsmul_eq_mul, mul_comm] using this
    have h3 : σ.cycleType.card = 0 := by omega
    exact Equiv.Perm.card_cycleType_eq_zero.mp h3
  · rintro rfl
    rw [cyc_eq]
    simp

theorem tau_theta_cY (hlam : Antitone T.rowLen) (d : ℕ) :
    tau (theta d * cY T) = kap T * (Fintype.card (SS T.rowLen d) : ℚ) := by
  rw [tau_theta_mul, trace_total T hlam]

theorem kap_eq_HT (hlam : Antitone T.rowLen) : kap T = HT T := by
  let P : ℚ[X] := ∑ σ : G n, C ((cY T).coeff σ) * X ^ cyc σ
  let Q : ℚ[X] := C (kap T / HT T) *
    ∏ b : BoxT T, (X + C ((b.2.val : ℚ) - (b.1.val : ℚ)))
  have hev : ∀ d : ℕ, eval (d : ℚ) P = eval (d : ℚ) Q := by
    intro d
    have e1 : eval (d : ℚ) P = tau (theta d * cY T) := by
      rw [tau_theta_mul, sum_Dg]
      simp only [P, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]
    have e2 : eval (d : ℚ) Q = kap T / HT T * CT T d := by
      simp only [Q, eval_mul, eval_C, eval_prod, eval_add, eval_X, CT]
      congr 1
      apply Finset.prod_congr rfl; intro b _; ring
    rw [e1, e2, tau_theta_cY T hlam, ← card_SS_mul_HT T hlam]
    have := HT_ne_zero T
    first
    | (field_simp; ring)
    | field_simp
  have hPQ : P = Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_of_injective_forall_mem (f := fun d : ℕ => (d : ℚ)) Nat.cast_injective
    intro d
    exact hev d
  have hcP : P.coeff n = 1 := by
    simp only [P, finset_sum_coeff, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single 1]
    · rw [if_pos ((cyc_eq_n_iff 1).mpr rfl).symm, mul_one]
      exact tau_cY T
    · intro σ _ hσ
      rw [if_neg (fun h => hσ ((cyc_eq_n_iff σ).mp h.symm)), mul_zero]
    · intro h; exact absurd (mem_univ _) h
  have hmon : (∏ b : BoxT T, (X + C ((b.2.val : ℚ) - (b.1.val : ℚ)))).Monic :=
    monic_prod_of_monic _ _ (fun b _ => monic_X_add_C _)
  have hdeg : (∏ b : BoxT T, (X + C ((b.2.val : ℚ) - (b.1.val : ℚ)))).natDegree = n := by
    rw [natDegree_prod_of_monic _ _ (fun b _ => monic_X_add_C _)]
    simp only [natDegree_X_add_C, Finset.sum_const, Finset.card_univ, card_BoxT, smul_eq_mul,
      mul_one]
  have hcQ : Q.coeff n = kap T / HT T := by
    simp only [Q, coeff_C_mul]
    have h1 := hmon.coeff_natDegree
    rw [hdeg] at h1
    rw [h1, mul_one]
  rw [hPQ, hcQ] at hcP
  have := HT_ne_zero T
  field_simp at hcP
  linarith

theorem tau_theta_cY_eq (hlam : Antitone T.rowLen) (d : ℕ) :
    tau (theta d * cY T) = CT T d := by
  rw [tau_theta_cY T hlam, kap_eq_HT T hlam, ← card_SS_mul_HT T hlam, mul_comm]

end OMA.P_mo_422489

namespace OMA.P_mo_422489

open scoped Classical
open Finset Equiv

variable {n : ℕ}

theorem exists_perm_of_cnt {r : ℕ} (B v : Fin n → Fin r) (h : cnt v = cnt B) :
    ∃ h0 : G n, B ∘ ⇑h0 = v := by
  have hc : ∀ c : Fin r, Fintype.card {a // v a = c} = Fintype.card {b // B b = c} := by
    intro c
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact congrFun h c
  refine ⟨Equiv.ofFiberEquiv (f := v) (g := B) (fun c => Fintype.equivOfCardEq (hc c)), ?_⟩
  funext a
  exact Equiv.ofFiberEquiv_map (f := v) (g := B) (fun c => Fintype.equivOfCardEq (hc c)) a

theorem card_comp_fiber {r : ℕ} (B v : Fin n → Fin r) :
    (univ.filter (fun h : G n => B ∘ ⇑h = v)).card =
      if cnt v = cnt B then Fintype.card {g : G n // B ∘ ⇑g = B} else 0 := by
  split_ifs with hv
  · obtain ⟨h0, hh0⟩ := exists_perm_of_cnt B v hv
    rw [Fintype.card_subtype]
    apply Finset.card_bij (fun h _ => h * h0⁻¹)
    · intro h hh
      simp only [mem_filter, mem_univ, true_and] at hh ⊢
      funext i
      have := congrFun hh (h0⁻¹ i)
      have h2 := congrFun hh0 (h0⁻¹ i)
      simp only [Function.comp_apply, perm_apply_inv_self] at h2
      simp only [Function.comp_apply, Equiv.Perm.coe_mul] at this ⊢
      rw [this, ← h2]
    · intro a _ b _ hab; exact mul_right_cancel hab
    · intro g hg
      simp only [mem_filter, mem_univ, true_and] at hg
      refine ⟨g * h0, ?_, by group⟩
      simp only [mem_filter, mem_univ, true_and]
      funext i
      have := congrFun hg (h0 i)
      simp only [Function.comp_apply, Equiv.Perm.coe_mul] at this ⊢
      rw [this]
      exact congrFun hh0 i
  · rw [Finset.card_eq_zero]
    ext h
    simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hh
    apply hv
    rw [← hh, cnt_comp]

theorem sum_comp_perm {r : ℕ} (f : (Fin n → Fin r) → ℚ) (B : Fin n → Fin r) :
    ∑ h : G n, f (B ∘ ⇑h) = (Fintype.card {g : G n // B ∘ ⇑g = B} : ℚ) *
      ∑ v ∈ univ.filter (fun v : Fin n → Fin r => cnt v = cnt B), f v := by
  rw [← Finset.sum_fiberwise (s := univ) (g := fun h : G n => B ∘ ⇑h)]
  have e : ∀ v : Fin n → Fin r, ∑ h ∈ univ.filter (fun h : G n => B ∘ ⇑h = v), f (B ∘ ⇑h) =
      (if cnt v = cnt B then (Fintype.card {g : G n // B ∘ ⇑g = B} : ℚ) else 0) * f v := by
    intro v
    have hc : ∀ h ∈ univ.filter (fun h : G n => B ∘ ⇑h = v), f (B ∘ ⇑h) = f v := by
      intro h hh; simp only [mem_filter, mem_univ, true_and] at hh; rw [hh]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, card_comp_fiber]
    split_ifs <;> simp
  simp only [e]
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  split_ifs <;> simp

theorem stab_card {r : ℕ} (B : Fin n → Fin r) :
    (Fintype.card {g : G n // B ∘ ⇑g = B} : ℚ) =
      ∏ j : Fin r, (((univ.filter (fun i => B i = j)).card).factorial : ℚ) := by
  rw [DomMulAct.stabilizer_card B]
  push_cast
  apply Finset.prod_congr rfl
  intro j _
  rw [Fintype.card_subtype]

variable (T : YoungTableau n)

theorem stab_sum_EY_eq (hlam : Antitone T.rowLen) {r : ℕ} (B : Fin n → Fin r) :
    ∑ σ ∈ univ.filter (fun σ : G n => B ∘ ⇑σ = B), (EY T).coeff σ =
      (∏ j : Fin r, (((univ.filter (fun i => B i = j)).card).factorial : ℚ)) *
        (Fintype.card {t : SS T.rowLen r // cntB t.1 = cnt B} : ℚ) / HT T := by
  rw [stab_sum_EY, sum_comp_perm (Dg (cY T)) B, trace_weight T hlam, stab_card,
    kap_eq_HT T hlam]
  have := HT_ne_zero T
  first
  | (field_simp; ring)
  | field_simp

end OMA.P_mo_422489

namespace OMA.P_mo_422489

open OMA.S_mo_422489
open scoped Classical
open Finset

variable {k : ℕ}

/-! ### the tableau of a partition and the translation to the statement -/

/-- sorted parts of a partition -/
def pl (p : Nat.Partition k) : List ℕ := p.parts.sort (· ≥ ·)

theorem pl_sortedGE (p : Nat.Partition k) : (pl p).SortedGE := (Multiset.pairwise_sort _ _).sortedGE

theorem shapeOf_eq (p : Nat.Partition k) :
    shapeOf p = YoungDiagram.ofRowLens (pl p) (pl_sortedGE p) := rfl

theorem pl_coe (p : Nat.Partition k) : ((pl p : List ℕ) : Multiset ℕ) = p.parts :=
  Multiset.sort_eq _ _

theorem pl_pos (p : Nat.Partition k) : ∀ x ∈ pl p, 0 < x := by
  intro x hx
  apply p.parts_pos
  rw [← pl_coe p]
  exact Multiset.mem_coe.mpr hx

theorem pl_sum (p : Nat.Partition k) : (pl p).sum = k := by
  have h := p.parts_sum
  rw [← pl_coe p, Multiset.sum_coe] at h
  exact h

/-- row lengths -/
def plLen (p : Nat.Partition k) : Fin (pl p).length → ℕ := fun i => (pl p)[i.1]

theorem plLen_anti (p : Nat.Partition k) : Antitone (plLen p) :=
  fun _ _ hab => (pl_sortedGE p).getElem_ge_getElem_of_le hab

def sigEquiv (p : Nat.Partition k) :
    {q : Fin (pl p).length × ℕ // q.2 < plLen p q.1} ≃ ((i : Fin (pl p).length) × Fin (plLen p i)) where
  toFun q := ⟨q.1.1, ⟨q.1.2, q.2⟩⟩
  invFun x := ⟨(x.1, x.2.val), x.2.isLt⟩
  left_inv q := by rfl
  right_inv x := by rfl

theorem card_sig (p : Nat.Partition k) :
    Fintype.card ((i : Fin (pl p).length) × Fin (plLen p i)) = k := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact (Fin.sum_univ_getElem (pl p)).trans (pl_sum p)

noncomputable def ptab (p : Nat.Partition k) : YoungTableau k where
  numRows := (pl p).length
  rowLen := plLen p
  antitone := plLen_anti p
  toEquiv := (sigEquiv p).trans (Fintype.equivFinOfCardEq (card_sig p))

theorem rl_ptab (p : Nat.Partition k) (i : ℕ) :
    rl (ptab p) i = if h : i < (pl p).length then (pl p)[i] else 0 := rfl

theorem ptab_inj (p q : Nat.Partition k) (h : rl (ptab p) = rl (ptab q)) : p = q := by
  have hlen : (pl p).length = (pl q).length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := congrFun h (pl p).length
      rw [rl_ptab, rl_ptab, dif_neg (lt_irrefl _), dif_pos hlt] at this
      exact (pl_pos q _ (List.getElem_mem hlt)).ne this
    · have := congrFun h (pl q).length
      rw [rl_ptab, rl_ptab, dif_neg (lt_irrefl _), dif_pos hlt] at this
      exact (pl_pos p _ (List.getElem_mem hlt)).ne' this
  have hl : pl p = pl q := by
    apply List.ext_getElem hlen
    intro i h1 h2
    have := congrFun h i
    rw [rl_ptab, rl_ptab, dif_pos h1, dif_pos h2] at this
    exact this
  apply Nat.Partition.ext
  rw [← pl_coe p, ← pl_coe q, hl]

theorem card_partitions_le :
    Fintype.card (Nat.Partition (Fintype.card (Fin k))) ≤ Fintype.card (Nat.Partition k) := by
  simp

/-! ### boxes versus cells -/

theorem mem_shape_iff (p : Nat.Partition k) (i j : ℕ) :
    (i, j) ∈ shapeOf p ↔ ∃ h : i < (pl p).length, j < (pl p)[i] := by
  rw [shapeOf_eq, YoungDiagram.mem_ofRowLens]

theorem mem_of_box (p : Nat.Partition k) (b : Box (plLen p)) : (b.1.val, b.2.val) ∈ shapeOf p :=
  (mem_shape_iff p _ _).mpr ⟨b.1.isLt, b.2.isLt⟩

theorem mem_cells_of_box (p : Nat.Partition k) (b : Box (plLen p)) :
    (b.1.val, b.2.val) ∈ (shapeOf p).cells :=
  (YoungDiagram.mem_cells _).mpr (mem_of_box p b)

def bc (p : Nat.Partition k) : Box (plLen p) ≃ (shapeOf p).cells where
  toFun b := ⟨(b.1.val, b.2.val), mem_cells_of_box p b⟩
  invFun c := ⟨⟨c.1.1, ((mem_shape_iff p _ _).mp ((YoungDiagram.mem_cells _).mp c.2)).1⟩,
    ⟨c.1.2, ((mem_shape_iff p _ _).mp ((YoungDiagram.mem_cells _).mp c.2)).2⟩⟩
  left_inv b := by rfl
  right_inv c := by rfl

theorem rowLen_shape (p : Nat.Partition k) (i : Fin (pl p).length) :
    (shapeOf p).rowLen i.val = plLen p i := by
  rw [shapeOf_eq, YoungDiagram.rowLen_ofRowLens i]
  rfl

theorem hook_eq_hookLength (p : Nat.Partition k) (b : Box (plLen p)) :
    hook (plLen p) b = hookLength (shapeOf p) (b.1.val, b.2.val) := by
  unfold hook hookLength
  dsimp only
  rw [rowLen_shape]
  have hj := b.2.isLt
  have hmem : (b.1.val, b.2.val) ∈ shapeOf p := by
    rw [mem_shape_iff]; exact ⟨b.1.isLt, hj⟩
  have hcol := YoungDiagram.mem_iff_lt_colLen.mp hmem
  have hcard : (univ.filter (fun i : Fin (pl p).length => b.1 < i ∧ b.2.val < plLen p i)).card =
      (Finset.Ioo b.1.val ((shapeOf p).colLen b.2.val)).card := by
    apply Finset.card_bij (fun i _ => i.val)
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      rw [Finset.mem_Ioo]
      refine ⟨hi.1, ?_⟩
      apply YoungDiagram.mem_iff_lt_colLen.mp
      rw [mem_shape_iff]; exact ⟨i.isLt, hi.2⟩
    · intro a _ c _ h; exact Fin.ext h
    · intro m hm
      rw [Finset.mem_Ioo] at hm
      have hm2 : (m, b.2.val) ∈ shapeOf p := YoungDiagram.mem_iff_lt_colLen.mpr hm.2
      obtain ⟨hlt, hlt2⟩ := (mem_shape_iff p _ _).mp hm2
      refine ⟨⟨m, hlt⟩, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨hm.1, hlt2⟩
  rw [hcard, Nat.card_Ioo]
  omega

theorem prod_cells (p : Nat.Partition k) (f : ℕ × ℕ → ℚ) :
    ∏ c ∈ (shapeOf p).cells, f c = ∏ b : Box (plLen p), f (b.1.val, b.2.val) := by
  rw [← Finset.prod_coe_sort]
  exact (Fintype.prod_equiv (bc p) (fun b : Box (plLen p) => f (b.1.val, b.2.val))
    (fun c : (shapeOf p).cells => f c.1) (fun b => rfl)).symm

theorem hook_content_prod (p : Nat.Partition k) (d : ℕ) :
    ∏ c ∈ (shapeOf p).cells, (hookLength (shapeOf p) c : ℚ) * ((d : ℚ) + c.2 - c.1) =
      HT (ptab p) * CT (ptab p) d := by
  rw [prod_cells, HT, CT, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro b _
  rw [show hook (ptab p).rowLen b = hook (plLen p) b from rfl, hook_eq_hookLength]

theorem CT_ne_zero_iff (p : Nat.Partition k) (d : ℕ) :
    CT (ptab p) d ≠ 0 ↔ (shapeOf p).colLen 0 ≤ d := by
  unfold CT
  rw [Finset.prod_ne_zero_iff]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hmem : (d, 0) ∈ shapeOf p := YoungDiagram.mem_iff_lt_colLen.mpr hlt
    obtain ⟨h1, h2⟩ := (mem_shape_iff p _ _).mp hmem
    have := h ⟨⟨d, h1⟩, ⟨0, h2⟩⟩ (mem_univ _)
    apply this
    simp
  · intro h b _
    have hmem : (b.1.val, b.2.val) ∈ shapeOf p := by
      rw [mem_shape_iff]; exact ⟨b.1.isLt, b.2.isLt⟩
    have h1 := YoungDiagram.mem_iff_lt_colLen.mp hmem
    have h2 := (shapeOf p).colLen_anti 0 b.2.val (Nat.zero_le _)
    have h3 : (b.1.val : ℚ) < d := by exact_mod_cast (show b.1.val < d by omega)
    have h4 : (0 : ℚ) ≤ b.2.val := Nat.cast_nonneg _
    intro h0
    linarith

/-! ### semistandard words versus semistandard Young tableaux -/

noncomputable def toSSYT (p : Nat.Partition k) {r : ℕ} (t : SS (plLen p) r) :
    SemistandardYoungTableau (shapeOf p) where
  entry i j := if h : (i, j) ∈ shapeOf p then
    (t.1 ⟨⟨i, ((mem_shape_iff p i j).mp h).1⟩, ⟨j, ((mem_shape_iff p i j).mp h).2⟩⟩).val else 0
  row_weak' := by
    intro i j1 j2 hj h2
    have h1 : (i, j1) ∈ shapeOf p := (shapeOf p).up_left_mem (le_refl i) hj.le h2
    rw [dif_pos h1, dif_pos h2]
    exact t.2.1 _ _ rfl hj.le
  col_strict' := by
    intro i1 i2 j hi h2
    have h1 : (i1, j) ∈ shapeOf p := (shapeOf p).up_left_mem hi.le (le_refl j) h2
    rw [dif_pos h1, dif_pos h2]
    exact t.2.2 _ _ rfl hi
  zeros' := by
    intro i j h
    rw [dif_neg h]

theorem toSSYT_apply (p : Nat.Partition k) {r : ℕ} (t : SS (plLen p) r) (b : Box (plLen p)) :
    (toSSYT p t) b.1.val b.2.val = (t.1 b).val := by
  have hb : (b.1.val, b.2.val) ∈ shapeOf p := by
    rw [mem_shape_iff]; exact ⟨b.1.isLt, b.2.isLt⟩
  change (if h : (b.1.val, b.2.val) ∈ shapeOf p then _ else 0) = _
  rw [dif_pos hb]

noncomputable def ofSSYT (p : Nat.Partition k) {r : ℕ} (T : SemistandardYoungTableau (shapeOf p))
    (hT : ∀ c ∈ (shapeOf p).cells, T c.1 c.2 < r) : SS (plLen p) r :=
  ⟨fun b => ⟨T b.1.val b.2.val, hT (b.1.val, b.2.val) (mem_cells_of_box p b)⟩, by
    constructor
    · intro b b' h1 h2
      obtain ⟨i, j⟩ := b
      obtain ⟨i', j'⟩ := b'
      dsimp only at h1 h2
      subst h1
      show T i.val j.val ≤ T i.val j'.val
      exact T.row_weak_of_le h2 (mem_of_box p ⟨i, j'⟩)
    · intro b b' h1 h2
      show T b.1.val b.2.val < T b'.1.val b'.2.val
      rw [h1]
      exact T.col_strict (show b.1.val < b'.1.val from h2) (mem_of_box p b')⟩

theorem cnt_cells (p : Nat.Partition k) (T : SemistandardYoungTableau (shapeOf p)) (j : ℕ) :
    ((shapeOf p).cells.filter (fun c => T c.1 c.2 = j)).card =
      (univ.filter (fun b : Box (plLen p) => T b.1.val b.2.val = j)).card := by
  symm
  apply Finset.card_bij (fun b _ => (b.1.val, b.2.val))
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    simp only [mem_filter]
    exact ⟨mem_cells_of_box p b, hb⟩
  · intro a _ b _ h
    exact box_ext (Fin.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2
  · intro c hc
    simp only [mem_filter] at hc
    obtain ⟨h1, h2⟩ := (mem_shape_iff p _ _).mp ((YoungDiagram.mem_cells _).mp hc.1)
    refine ⟨⟨⟨c.1, h1⟩, ⟨c.2, h2⟩⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    exact hc.2

theorem card_J_eq_kostka (p : Nat.Partition k) {r : ℕ} (w : Fin r → ℕ) :
    Fintype.card {t : SS (ptab p).rowLen r // cntB t.1 = w} = kostka (shapeOf p) w := by
  change Fintype.card {t : SS (plLen p) r // cntB t.1 = w} = _
  unfold kostka
  rw [← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine
    { toFun := fun t => ⟨toSSYT p t.1, ?_, ?_⟩
      invFun := fun T => ⟨ofSSYT p T.1 T.2.1, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro c hc
    obtain ⟨h1, h2⟩ := (mem_shape_iff p _ _).mp ((YoungDiagram.mem_cells _).mp hc)
    change (toSSYT p t.1) (⟨⟨c.1, h1⟩, ⟨c.2, h2⟩⟩ : Box (plLen p)).1.val
      (⟨⟨c.1, h1⟩, ⟨c.2, h2⟩⟩ : Box (plLen p)).2.val < r
    rw [toSSYT_apply]; exact (t.1.1 _).isLt
  · intro j
    rw [cnt_cells]
    have e : cntB t.1.1 j = w j := congrFun t.2 j
    rw [← e]
    unfold cntB
    congr 1
    ext b
    simp only [mem_filter, mem_univ, true_and]
    rw [toSSYT_apply, Fin.val_inj]
  · funext j
    have := T.2.2 j
    rw [cnt_cells] at this
    rw [← this]
    unfold cntB ofSSYT
    congr 1
    ext b
    simp only [mem_filter, mem_univ, true_and]
    rw [Fin.ext_iff]
  · intro t
    apply Subtype.ext; apply Subtype.ext
    funext b
    apply Fin.ext
    change (toSSYT p t.1) b.1.val b.2.val = (t.1.1 b).val
    rw [toSSYT_apply]
  · intro T
    apply Subtype.ext
    apply SemistandardYoungTableau.ext
    intro i j
    by_cases h : (i, j) ∈ shapeOf p
    · change (if h' : (i, j) ∈ shapeOf p then _ else 0) = _
      rw [dif_pos h]
      rfl
    · change (if h' : (i, j) ∈ shapeOf p then _ else 0) = _
      rw [dif_neg h, T.1.zeros h]

end OMA.P_mo_422489

open OMA.P_mo_422489 OMA.S_mo_422489 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_422489.main := by
  intro d k _hd
  have hinj : ∀ i j : Nat.Partition k, i ≠ j → rl (ptab i) ≠ rl (ptab j) :=
    fun i j hij h => hij (ptab_inj i j h)
  have hsum := complete ptab hinj card_partitions_le
  let C : Nat.Partition k → ℚ := fun i => tau (theta d * cY (ptab i))
  let y : A k := ∑ i, (if C i = 0 then 0 else (C i)⁻¹) • EY (ptab i)
  refine ⟨Lm y, pseudo ptab hinj hsum d, ?_⟩
  intro r block
  simp only
  have hfilt : univ.filter (fun σ : Equiv.Perm (Fin k) => ∀ i, block (σ i) = block i) =
      univ.filter (fun σ : G k => block ∘ ⇑σ = block) := by
    ext σ
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => funext h, fun h i => congrFun h i⟩
  have hLm : ∀ σ : G k, Lm y 1 σ = y.coeff σ⁻¹ := by
    intro σ; simp [Lm]
  rw [hfilt]
  simp only [hLm]
  rw [stab_sum_inv y block]
  simp only [y, coeff_finsum, coeff_smul']
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  simp only [stab_sum_EY_eq (ptab _) (ptab _).antitone block]
  have hcnt : cnt block = fun j => (univ.filter (fun i => block i = j)).card := rfl
  rw [← hcnt]
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  have hC : C p = CT (ptab p) d := tau_theta_cY_eq (ptab p) (ptab p).antitone d
  have hJ := card_J_eq_kostka p (cnt block)
  rw [hook_content_prod]
  have hH := HT_ne_zero (ptab p)
  by_cases hz : C p = 0
  · rw [if_pos hz]
    have : ¬ (shapeOf p).colLen 0 ≤ d := by
      rw [← CT_ne_zero_iff, ← hC]; exact fun h => h hz
    rw [if_neg this]
    simp
  · rw [if_neg hz]
    have : (shapeOf p).colLen 0 ≤ d := by
      rw [← CT_ne_zero_iff, ← hC]; exact hz
    rw [if_pos this, hJ, ← hC]
    first
    | (field_simp; ring)
    | field_simp

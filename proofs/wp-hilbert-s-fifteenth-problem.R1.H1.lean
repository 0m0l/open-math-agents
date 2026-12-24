import OMAReductions.R_wp_hilbert_s_fifteenth_problem_R1

-- Credit: @longvvy

/-!
For lines and hyperplanes the incidence conditions give a system of linear
equations or a span of prescribed columns. A maximal minor certifies general
position. On the enumerative side, after multiplication by the alternant,
complete homogeneous functions of degree at least two contribute nothing
in the box of exponents bounded by k. This makes the column Jacobi–Trudi
determinants triangular for purposes of coefficient extraction.
-/

open scoped Matrix
open MvPolynomial Finset OMA.S_wp_hilbert_s_fifteenth_problem

namespace ProjectiveSchubert

noncomputable section

variable {k n m : ℕ}

abbrev Pol (k : ℕ) := MvPolynomial (Fin k) ℤ
abbrev Expn (k : ℕ) := Fin k →₀ ℕ

def stair (σ : Equiv.Perm (Fin k)) : Expn k :=
  Finsupp.equivFunOnFinite.symm fun i => (σ i).rev.val

lemma stair_apply (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    stair σ i = k - (σ i).val - 1 := by
  change (σ i).rev.val = _
  rw [Fin.val_rev]
  omega

lemma stair_sum (σ : Equiv.Perm (Fin k)) :
    ∑ i, stair σ i = ∑ i : Fin k, i.val :=
  Fintype.sum_equiv (σ.trans Fin.revPerm) _ _ (fun _ => rfl)

def altMatrix (k : ℕ) : Matrix (Fin k) (Fin k) (Pol k) :=
  Matrix.of fun i j => X j ^ i.rev.val

lemma alt_det (k : ℕ) : vandermonde k = (altMatrix k).det := by
  let v : Fin k → Pol k := fun i => X i.rev
  have he : altMatrix k =
      (Matrix.reindex Fin.revPerm Fin.revPerm (Matrix.vandermonde v))ᵀ := by
    ext i j : 1
    simp [altMatrix, Matrix.reindex_apply, Matrix.vandermonde_apply, v]
  rw [he, Matrix.det_transpose, Matrix.det_reindex_self, Matrix.det_vandermonde]
  have hf (i : Fin k) : Ioi i = univ.filter (fun j => i < j) := by ext; simp
  simp only [vandermonde, hf, prod_filter]
  rw [prod_comm]
  refine Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_
  refine Fintype.prod_equiv Fin.revPerm _ _ fun j => ?_
  simp [v]

lemma alt_sum (k : ℕ) :
    vandermonde k = ∑ σ : Equiv.Perm (Fin k),
      monomial (stair σ) (↑(Equiv.Perm.sign σ) : ℤ) := by
  rw [alt_det, Matrix.det_apply']
  refine sum_congr rfl fun σ _ => ?_
  have hs : (∑ i : Fin k, Finsupp.single i (σ i).rev.val) = stair σ := by
    ext i
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, sum_ite_eq', mem_univ, if_true]
    rfl
  simp only [altMatrix, Matrix.of_apply, X_pow_eq_monomial, ← monomial_sum_one, hs]
  rw [← map_intCast (C : ℤ →+* Pol k), C_mul_monomial, mul_one, Int.cast_id]

lemma coeff_stair (k : ℕ) : coeff (stair (1 : Equiv.Perm (Fin k))) (vandermonde k) = 1 := by
  rw [alt_sum, coeff_sum, sum_eq_single 1]
  · simp [coeff_monomial]
  · intro σ _ h
    have he : stair σ ≠ stair 1 := by
      intro he
      apply h
      apply Equiv.ext
      intro i
      apply Fin.revPerm.injective
      exact Fin.ext (DFunLike.congr_fun he i)
    simp [coeff_monomial, he]
  · simp

lemma prod_vars (s : Multiset (Fin k)) :
    (s.map (X : Fin k → Pol k)).prod = monomial s.toFinsupp 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons i s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, ih]
    rw [show (i ::ₘ s).toFinsupp = Finsupp.single i 1 + s.toFinsupp by
          rw [← Multiset.singleton_add, map_add]; simp]
    rw [X, monomial_mul, one_mul]

lemma hs_coeff (a : ℕ) (d : Expn k) :
    coeff d (hsymm (Fin k) ℤ a) = if (∑ i, d i) = a then 1 else 0 := by
  classical
  have hc : d.toMultiset.card = ∑ i, d i := by
    rw [Finsupp.card_toMultiset, Finsupp.sum_fintype _ _ (by simp)]
    rfl
  rw [hsymm, coeff_sum]
  simp only [prod_vars, coeff_monomial, Multiset.toFinsupp_eq_iff]
  split_ifs with h
  · let t : Sym (Fin k) a := ⟨d.toMultiset, hc.trans h⟩
    rw [sum_eq_single t]
    · simp [t]
    · intro u _ hu
      exact if_neg (fun he => hu (Sym.ext he))
    · simp
  · apply sum_eq_zero
    intro u _
    exact if_neg fun he => h (hc.symm.trans ((congrArg Multiset.card he).symm.trans u.2))

lemma term_coeff (a : ℕ) (d : Expn k) (σ : Equiv.Perm (Fin k)) :
    coeff d (monomial (stair σ) (↑(Equiv.Perm.sign σ) : ℤ) * hsymm (Fin k) ℤ a) =
      if stair σ ≤ d ∧ (∑ i, d i) = (∑ i : Fin k, i.val) + a
      then (↑(Equiv.Perm.sign σ) : ℤ) else 0 := by
  classical
  by_cases h : stair σ ≤ d
  · have hsum : ∑ i, d i = (∑ i : Fin k, i.val) + ∑ i, (d - stair σ) i := by
      rw [← stair_sum σ, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by
        rw [Finsupp.tsub_apply, Nat.add_sub_of_le (h i)]
    rw [coeff_monomial_mul', if_pos h, hs_coeff, hsum]
    simp only [h, true_and, Nat.add_left_cancel_iff]
    split <;> simp
  · rw [coeff_monomial_mul', if_neg h, if_neg (fun hh => h hh.1)]

/-- Two rows must coincide after clipping the exponents at k - 1. -/
lemma clip_collision (d : Expn k) (hd : ∀ i, d i ≤ k)
    (hs : (∑ i : Fin k, i.val) + 2 ≤ ∑ i, d i) :
    ∃ i j, i ≠ j ∧ min (d i) (k - 1) = min (d j) (k - 1) := by
  let f : Fin k → Fin k := fun i => ⟨min (d i) (k - 1), by have := i.isLt; omega⟩
  by_contra! h
  have hi : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact h i j hne (congrArg Fin.val hij)
  have hk : 0 < k := by
    by_contra! hn
    obtain rfl : k = 0 := by omega
    simp at hs
  let t : Fin k := ⟨k-1, by omega⟩
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
  have hle : ∑ i, d i ≤ ∑ i, ((e i).val + if e i = t then 1 else 0) := by
    apply sum_le_sum
    intro i _
    have hval : (e i).val = min (d i) (k - 1) := rfl
    have ht : t.val = k - 1 := rfl
    have := hd i
    split
    · omega
    · rename_i hne
      have := mt Fin.ext hne
      omega
  have he := e.sum_comp (fun j => j.val + if j = t then 1 else 0)
  simp only [he, sum_add_distrib, sum_ite_eq', mem_univ, if_true] at hle
  omega

/-- A transposition of the two clipped rows cancels terms of opposite signs. -/
lemma kill_high (a : ℕ) (ha : 2 ≤ a) (d : Expn k) (hd : ∀ i, d i ≤ k) :
    coeff d (vandermonde k * hsymm (Fin k) ℤ a) = 0 := by
  classical
  rw [alt_sum, sum_mul, coeff_sum]
  simp only [term_coeff]
  by_cases hs : (∑ i, d i) = (∑ i : Fin k, i.val) + a
  · obtain ⟨i, j, hne, he⟩ := clip_collision d hd (by omega)
    let τ := Equiv.swap i j
    have hfix (x : Fin k) : min (d (τ x)) (k - 1) = min (d x) (k - 1) := by
      by_cases hi : x = i
      · simpa [τ, hi] using he.symm
      by_cases hj : x = j
      · simpa [τ, hj] using he
      rw [show τ x = x from Equiv.swap_apply_of_ne_of_ne hi hj]
    have hle (σ : Equiv.Perm (Fin k)) (h : stair σ ≤ d) : stair (σ * τ) ≤ d := by
      intro x
      have hx := h (τ x)
      rw [stair_apply] at hx
      rw [stair_apply, Equiv.Perm.mul_apply]
      have := hfix x
      omega
    have hτ : τ * τ = 1 := Equiv.swap_mul_self i j
    have hiff (σ : Equiv.Perm (Fin k)) : stair (σ * τ) ≤ d ↔ stair σ ≤ d :=
      ⟨fun h => by simpa only [mul_assoc, hτ, mul_one] using hle _ h, hle _⟩
    refine sum_involution (fun σ _ => σ * τ) ?_ ?_ (fun _ _ => mem_univ _) ?_
    · intro σ _
      have ht : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hne
      simp only [hiff, Equiv.Perm.sign_mul, ht]
      split <;> simp
    · intro σ _ _ eq
      have ht : τ = 1 := mul_left_cancel (eq.trans (mul_one σ).symm)
      exact hne (by simpa [τ] using (DFunLike.congr_fun ht j))
    · intro σ _
      rw [mul_assoc, hτ, mul_one]
  · simp [hs]

/-- Computation modulo polynomials invisible in the relevant coefficient box. -/
def blind (k : ℕ) : Ideal (Pol k) where
  carrier := {p | ∀ d : Expn k, (∀ i, d i ≤ k) → coeff d (vandermonde k * p) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq d hd
    rw [mul_add, coeff_add, hp d hd, hq d hd, add_zero]
  smul_mem' := by
    intro p q hq d hd
    change coeff d (vandermonde k * (p * q)) = 0
    rw [mul_comm p, ← mul_assoc, coeff_mul]
    apply sum_eq_zero
    intro x hx
    have he : x.1 + x.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hx' (i : Fin k) : x.1 i ≤ k := by
      have hh := hd i
      rw [← he, Finsupp.add_apply] at hh
      omega
    rw [hq _ hx', zero_mul]

lemma schur_column (l : Fin k → ℕ) (hl : Antitone l) (hb : ∀ i, l i ≤ 1) :
    Ideal.Quotient.mk (blind k) (schur k l) =
    Ideal.Quotient.mk (blind k) (hsymm (Fin k) ℤ 1 ^ (∑ i, l i)) := by
  classical
  rw [schur, RingHom.map_det, Matrix.det_apply', sum_eq_single 1]
  · rw [map_one]
    simp only [Equiv.Perm.one_apply, Units.val_one, Int.cast_one, one_mul,
      RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Nat.le_add_left, if_true, Nat.add_sub_cancel]
    rw [← map_prod, ← Finset.prod_pow_eq_pow_sum]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    have := hb i
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with hi | hi <;> simp [hi]
  · intro σ _ hσ
    have hex : ∃ i, σ i ≠ i := by
      by_contra! h
      exact hσ (Equiv.ext h)
    have hbad : ∃ i, (l (σ i) + i.val < (σ i).val) ∨
        (σ i).val + 2 ≤ l (σ i) + i.val := by
      let S := univ.filter fun i => σ i ≠ i
      have hS : S.Nonempty := by
        obtain ⟨x,hx⟩ := hex
        exact ⟨x, mem_filter.mpr ⟨mem_univ _,hx⟩⟩
      let i := S.min' hS
      have hi : σ i ≠ i := (mem_filter.mp (S.min'_mem hS)).2
      have hu : i < σ i := lt_of_le_of_ne (S.min'_le _ (mem_filter.mpr
        ⟨mem_univ _, fun h => hi (σ.injective h)⟩)) hi.symm
      obtain ⟨j, hj⟩ := σ.surjective i
      have hn : i ≠ j := by rintro rfl; contradiction
      have hd : i < j := lt_of_le_of_ne (S.min'_le _ (mem_filter.mpr
        ⟨mem_univ _, fun h => hn (hj.symm.trans h)⟩)) hn
      have := hl hu.le
      by_cases hz : l (σ i) = 0
      · exact ⟨i, .inl (by omega)⟩
      · exact ⟨j, .inr (by rw [hj]; omega)⟩
    obtain ⟨i, hi⟩ := hbad
    apply mul_eq_zero_of_right
    apply prod_eq_zero (mem_univ i)
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    split
    · apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact kill_high _ (by omega)
    · exact map_zero _
  · simp

lemma coeff_repeat (d : Expn k) (r : ℕ) (i j : Fin k) (hne : i ≠ j)
    (he : d i = d j) :
    coeff d (vandermonde k * hsymm (Fin k) ℤ 1 ^ r) = 0 := by
  let τ := Equiv.swap i j
  have hd : Finsupp.mapDomain τ d = d := by
    ext x
    rw [Finsupp.mapDomain_equiv_apply]
    by_cases hi : x = i
    · simp [τ, hi, he]
    by_cases hj : x = j
    · simp [τ, hj, he]
    simp [τ, Equiv.swap_apply_of_ne_of_ne hi hj]
  have ha : rename τ (vandermonde k) = -vandermonde k := by
    rw [alt_det]
    let ψ := (rename (R := ℤ) τ).toRingHom
    have hm : ψ.mapMatrix (altMatrix k) = (altMatrix k).submatrix id τ := by
      ext x y : 1
      simp [ψ, altMatrix]
    change ψ _ = _
    rw [RingHom.map_det, hm, Matrix.det_permute',
      show Equiv.Perm.sign τ = -1 from Equiv.Perm.sign_swap hne]
    simp
  have h := coeff_rename_mapDomain τ τ.injective (vandermonde k * hsymm (Fin k) ℤ 1 ^ r) d
  rw [hd, map_mul, ha, map_pow, rename_hsymm, neg_mul, coeff_neg] at h
  omega

/-- Add one box to each of the first r rows of the staircase. -/
def raised (k r : ℕ) : Expn k :=
  Finsupp.equivFunOnFinite.symm fun i => k - 1 - i.val + if i.val < r then 1 else 0

lemma raised_apply (r : ℕ) (i : Fin k) :
    raised k r i = k - 1 - i.val + if i.val < r then 1 else 0 := rfl

lemma raised_coeff (r : ℕ) (hr : r ≤ k) :
    coeff (raised k r) (vandermonde k * hsymm (Fin k) ℤ 1 ^ r) = 1 := by
  induction r with
  | zero =>
    have he : raised k 0 = stair 1 := by
      ext i
      simp [raised_apply, stair_apply]
      omega
    simpa [he] using coeff_stair k
  | succ r ih =>
    let j : Fin k := ⟨r, hr⟩
    rw [pow_succ, ← mul_assoc]
    conv_lhs => arg 2; arg 2; rw [hsymm_one]
    rw [mul_sum, coeff_sum, sum_eq_single j]
    · have he : raised k (r+1) = raised k r + Finsupp.single j 1 := by
        ext i
        simp only [raised_apply, Finsupp.add_apply, Finsupp.single_apply, Fin.ext_iff, j]
        split_ifs <;> omega
      rw [he, coeff_mul_X, ih (by omega)]
    · intro i _ hij
      rw [coeff_mul_X']
      split
      · rename_i hi
        rw [Finsupp.mem_support_iff, raised_apply] at hi
        have hne : i.val ≠ r := fun h => hij (Fin.ext h)
        have hi' : i.val + 1 < k := by split at hi <;> omega
        let t : Fin k := ⟨i.val+1, hi'⟩
        have hit : i ≠ t := by simp [t, Fin.ext_iff]
        apply coeff_repeat _ _ i t hit
        simp only [Finsupp.tsub_apply, Finsupp.single_apply, if_neg hit, raised_apply, t]
        split_ifs <;> omega
      · rfl
    · simp

lemma number_column (lam : Fin m → Fin k → ℕ)
    (hl : ∀ j, InBox (k+1) k (lam j)) (hs : ∑ j, ∑ i, lam j i = k) :
    schubertNumber (k+1) k m lam = 1 := by
  let φ := Ideal.Quotient.mk (blind k)
  have he : φ (∏ j, schur k (lam j)) = φ (hsymm (Fin k) ℤ 1 ^ k) := by
    rw [map_prod]
    calc
      _ = ∏ j, φ (hsymm (Fin k) ℤ 1 ^ (∑ i, lam j i)) := by
        apply prod_congr rfl
        intro j _
        exact schur_column _ (hl j).1 (by simpa using (hl j).2)
      _ = _ := by rw [← map_prod, Finset.prod_pow_eq_pow_sum, hs]
  have hm := Ideal.Quotient.eq.mp he
  have hh : ∀ i, raised k k i ≤ k := by
    intro i
    rw [raised_apply, if_pos i.isLt]
    omega
  have hc := hm (raised k k) hh
  rw [mul_sub, coeff_sub, raised_coeff k le_rfl] at hc
  have ht : (Finsupp.equivFunOnFinite.symm fun i : Fin k => k+1-1-i.val) = raised k k := by
    ext i
    change k+1-1-i.val = _
    rw [raised_apply, if_pos i.isLt]
    omega
  rw [schubertNumber, ht]
  exact sub_eq_zero.mp hc

lemma number_point (lam : Fin m → Fin k → ℕ)
    (hz : ∀ j i, lam j i = 0) (hp : k = 0 ∨ k = n) :
    schubertNumber n k m lam = 1 := by
  have hschur (j : Fin m) : schur k (lam j) = 1 := by
    unfold schur
    rw [Matrix.det_of_isUpperTriangular]
    · simp [hz]
    · intro a b h
      have hh : ¬ a ≤ b := not_le.mpr h
      simp [hz, hh]
  have ht : (Finsupp.equivFunOnFinite.symm fun i : Fin k => n-1-i.val) = stair 1 := by
    ext i
    change n-1-i.val = _
    rw [stair_apply, Equiv.Perm.one_apply]
    omega
  simpa only [schubertNumber, ht, hschur, prod_const_one, mul_one] using coeff_stair k

lemma number_line (lam : Fin m → Fin 1 → ℕ) (hs : ∑ j, lam j 0 = n-1) :
    schubertNumber n 1 m lam = 1 := by
  have hh (a : ℕ) : hsymm (Fin 1) ℤ a = (X 0 : Pol 1) ^ a := by
    rw [X_pow_eq_monomial]
    ext d
    rw [hs_coeff, coeff_monomial]
    have he : Finsupp.single (0 : Fin 1) a = d ↔ d 0 = a := by
      constructor
      · intro h
        simp [← h]
      · intro h
        apply Finsupp.ext
        intro i
        fin_cases i
        simpa using h.symm
    simp [he]
  have he (j : Fin m) : schur 1 (lam j) = X 0 ^ lam j 0 := by
    simp [schur, hh]
  have ht : (Finsupp.equivFunOnFinite.symm fun i : Fin 1 => n-1-i.val) =
      Finsupp.single 0 (n-1) := by
    apply Finsupp.ext
    intro i
    fin_cases i
    simp
  have hv : vandermonde 1 = 1 := by simp [vandermonde]
  simp only [schubertNumber, he, hv, one_mul, ht]
  rw [prod_pow_eq_pow_sum, hs, X_pow_eq_monomial, coeff_monomial, if_pos rfl]

/-- Matrices of independent variables, one per flag. -/
abbrev Mat (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
abbrev Entries (m n : ℕ) := Fin m × Fin n × Fin n
abbrev Inputs (m n : ℕ) := Fin m → Mat n ℂ
abbrev Vec (n : ℕ) := Fin n → ℂ
abbrev Plane (n : ℕ) := Submodule ℂ (Vec n)
abbrev Slots (c : Fin m → ℕ) := Σ j, Fin (c j)

def entries (g : Inputs m n) (t : Entries m n) : ℂ := g t.1 t.2.1 t.2.2

def generic (j : Fin m) : Mat n (MvPolynomial (Entries m n) ℂ) :=
  Matrix.of fun r s => X (j,r,s)

/-- For ordinary incidence use columns; for dual incidence use rows of the
adjugate. The latter are polynomial even before imposing invertibility. -/
def vectors {R : Type} [CommRing R] (dual : Bool) (A : Mat n R) : Mat n R :=
  if dual then A.adjugate else Aᵀ

def rows {R : Type} [CommRing R] (dual : Bool) {c : Fin m → ℕ}
    (b : ∀ j, Fin (c j) → Fin n) (g : Fin m → Mat n R) :
    Matrix (Slots c) (Fin n) R :=
  Matrix.of fun i => vectors dual (g i.1) (b i.1 i.2)

lemma eval_rows (dual : Bool) {c : Fin m → ℕ} (b : ∀ j, Fin (c j) → Fin n)
    (g : Inputs m n) (i : Slots c) (a : Fin n) :
    eval (entries g) (rows dual b generic i a) = rows dual b g i a := by
  let ψ := eval (entries g)
  have h (j : Fin m) : ψ.mapMatrix (generic j) = g j := by
    ext u v : 1
    simp [ψ, generic, entries]
  have hv : ψ.mapMatrix (vectors dual (generic i.1)) = vectors dual (g i.1) := by
    cases dual
    · ext u v : 1
      exact congrArg (fun A : Mat n ℂ => A v u) (h i.1)
    · simp only [vectors, if_true, RingHom.map_adjugate, h]
  exact congrArg (fun A : Mat n ℂ => A (b i.1 i.2) a) hv

def perm (σ : Equiv.Perm (Fin n)) : Mat n ℂ :=
  (1 : Mat n ℂ).submatrix id σ

lemma perm_nonzero (σ : Equiv.Perm (Fin n)) : (perm σ).det ≠ 0 := by
  rw [perm, Matrix.det_permute', Matrix.det_one, mul_one]
  exact_mod_cast (Equiv.Perm.sign σ).ne_zero

lemma perm_vectors (dual : Bool) (σ : Equiv.Perm (Fin n)) (i a : Fin n) :
    vectors dual (perm σ) i a =
      if σ i = a then (if dual then (perm σ).det else 1) else 0 := by
  cases dual
  · simp [vectors, perm, Matrix.one_apply, eq_comm]
  · obtain ⟨j,rfl⟩ := σ.surjective a
    have h := congrArg (fun A : Mat n ℂ => A i j) (Matrix.adjugate_mul (perm σ))
    change ((perm σ).adjugate * perm σ) i j = _ at h
    have h' (u v : Fin n) : perm σ u v = if u = σ v then 1 else 0 := Matrix.one_apply
    simp only [Matrix.mul_apply, h', mul_ite, mul_one, mul_zero, sum_ite_eq',
      mem_univ, if_true, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
    simpa [vectors] using h

lemma slots_card (c : Fin m → ℕ) : Fintype.card (Slots c) = ∑ j, c j := by
  simp [Slots, Fintype.card_sigma]

/-- The witness below sends each selected column to a different coordinate
across all flags, making the chosen maximal minor diagonal. -/
lemma generic_rank (dual : Bool) (c : Fin m → ℕ) (hc : ∑ j, c j ≤ n)
    (b : ∀ j, Fin (c j) → Fin n) (hb : ∀ j, Function.Injective (b j)) :
    ∃ P : MvPolynomial (Entries m n) ℂ, P ≠ 0 ∧
      ∀ g : Inputs m n, eval (entries g) P ≠ 0 → (rows dual b g).rank = ∑ j, c j := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Slots c) ≤ Fintype.card (Fin n) by rwa [slots_card, Fintype.card_fin])
  let P := ((rows dual b generic).submatrix id e).det
  have he (g : Inputs m n) : eval (entries g) P = ((rows dual b g).submatrix id e).det := by
    unfold P
    rw [RingHom.map_det]
    congr 1
    ext i j : 1
    exact eval_rows dual b g i (e j)
  refine ⟨P, ?_, ?_⟩
  · have hx (j : Fin m) : ∃ σ : Equiv.Perm (Fin n), ∀ a, σ (b j a) = e ⟨j,a⟩ :=
      Equiv.Perm.exists_extending_pair _ _ (hb j)
        (fun _ _ h => by simpa using e.injective h)
    choose σ hσ using hx
    let g : Inputs m n := fun j => perm (σ j)
    let w (i : Slots c) : ℂ := if dual then (g i.1).det else 1
    have hd : (rows dual b g).submatrix id e = Matrix.diagonal w := by
      ext i j : 1
      change vectors dual (perm (σ i.1)) (b i.1 i.2) (e j) = _
      rw [perm_vectors, hσ, Matrix.diagonal_apply]
      simp [w,g]
    have hn : eval (entries g) P ≠ 0 := by
      rw [he, hd, Matrix.det_diagonal]
      apply prod_ne_zero_iff.mpr
      intro i _
      dsimp [w, g]
      split
      · exact perm_nonzero _
      · exact one_ne_zero
    exact fun h => hn (by rw [h, map_zero])
  · intro g hg
    rw [he] at hg
    have heq := finrank_span_eq_card (Matrix.linearIndependent_cols_of_det_ne_zero hg)
    rw [← Matrix.rank_eq_finrank_span_cols, slots_card] at heq
    exact le_antisymm (by simpa only [slots_card] using (rows dual b g).rank_le_card_height)
      (heq ▸ (rows dual b g).rank_submatrix_le id e)

open Module

lemma col_mem {g : Mat n ℂ} {a : Fin n} {d : ℕ} (ha : a.val < d) :
    g.col a ∈ flag g d :=
  Submodule.subset_span ⟨a, ha, rfl⟩

lemma flag_le_iff (g : Mat n ℂ) (d : ℕ) (V : Plane n) :
    flag g d ≤ V ↔ ∀ a : Fin n, a.val < d → g.col a ∈ V := by
  constructor
  · exact fun h _ ha => h (col_mem ha)
  · intro h
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    exact h a ha

lemma flag_dim {g : Mat n ℂ} (hg : g.det ≠ 0) (d : ℕ) (hd : d ≤ n) :
    finrank ℂ (flag g d) = d := by
  let ι := Fin.castLE hd
  have he : flag g d = Submodule.span ℂ (Set.range (g.col ∘ ι)) := by
    apply le_antisymm
    · rw [flag_le_iff]
      intro a ha
      exact Submodule.subset_span ⟨⟨a.val, ha⟩, rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      exact col_mem a.isLt
  rw [he, finrank_span_eq_card ((Matrix.linearIndependent_cols_of_det_ne_zero hg).comp
    ι (Fin.castLE_injective hd)), Fintype.card_fin]

lemma full_dim (n : ℕ) : finrank ℂ (Vec n) = n := by
  rw [Module.finrank_pi, Fintype.card_fin]

/-- The adjugate reads off the coordinates in the flag basis up to the common
factor det g. In particular only the last c coordinates need to vanish. -/
lemma in_flag {g : Mat n ℂ} (hg : g.det ≠ 0) {d : ℕ} (x : Vec n) :
    x ∈ flag g d ↔ ∀ a : Fin n, d ≤ a.val → (g.adjugate *ᵥ x) a = 0 := by
  constructor
  · intro hx a ha
    let f : Vec n →ₗ[ℂ] ℂ := (LinearMap.proj a).comp g.adjugate.mulVecLin
    have hl : flag g d ≤ LinearMap.ker f := by
      rw [flag_le_iff]
      intro b hb
      have hn : a ≠ b := by omega
      change (g.adjugate * g) a b = 0
      rw [Matrix.adjugate_mul]
      simp [hn]
    exact hl hx
  · intro h
    have hm : g *ᵥ (g.adjugate *ᵥ x) ∈ flag g d := by
      have hsum (y : Vec n) : g *ᵥ y = ∑ i, y i • g.col i := by
        funext i
        simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [hsum]
      apply Submodule.sum_mem
      intro a _
      by_cases ha : a.val < d
      · exact Submodule.smul_mem _ _ (col_mem ha)
      · rw [h a (by omega), zero_smul]
        exact Submodule.zero_mem _
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec] at hm
    simpa [smul_smul, hg] using (flag g d).smul_mem (g.det)⁻¹ hm

def UniqueMeet (n k m : ℕ) (lam : Fin m → Fin k → ℕ) : Prop :=
  ∃ P : MvPolynomial (Entries m n) ℂ, P ≠ 0 ∧
    ∀ g : Inputs m n, (∀ j, (g j).det ≠ 0) → eval (entries g) P ≠ 0 →
      ∃ W : Plane n, ∀ V : Plane n,
        (finrank ℂ V = k ∧ ∀ j, SchubertCond k (lam j) (g j) V) ↔ V = W

lemma meet_zero (lam : Fin m → Fin 0 → ℕ) : UniqueMeet n 0 m lam := by
  refine ⟨1, one_ne_zero, fun _ _ _ => ⟨⊥, ?_⟩⟩
  intro V
  constructor
  · rintro ⟨h, _⟩
    exact (Submodule.eq_of_le_of_finrank_eq bot_le (by simpa using h.symm)).symm
  · rintro rfl
    exact ⟨by simp, fun _ i => Fin.elim0 i⟩

lemma meet_top (lam : Fin m → Fin n → ℕ) (hl : ∀ j, InBox n n (lam j)) :
    UniqueMeet n n m lam := by
  refine ⟨1, one_ne_zero, fun g hg _ => ⟨⊤, ?_⟩⟩
  intro V
  constructor
  · rintro ⟨h, _⟩
    exact Submodule.eq_top_of_finrank_eq (h.trans (full_dim n).symm)
  · rintro rfl
    refine ⟨by rw [finrank_top, full_dim], ?_⟩
    intro j i
    have hi : lam j i = 0 := by simpa using (hl j).2 i
    rw [hi, Nat.sub_self, zero_add, Nat.sub_zero, top_inf_eq,
      flag_dim (hg j) _ i.isLt]

/-- In projective space a line has to be contained in every indicated flag
space. The stacked complementary rows of the adjugates have nullity one. -/
lemma meet_lines (hn : 1 ≤ n) (lam : Fin m → Fin 1 → ℕ)
    (hl : ∀ j, InBox n 1 (lam j)) (hs : ∑ j, lam j 0 = n-1) :
    UniqueMeet n 1 m lam := by
  let c : Fin m → ℕ := fun j => lam j 0
  have hc (j) : c j ≤ n := le_trans ((hl j).2 0) (Nat.sub_le ..)
  let b : ∀ j, Fin (c j) → Fin n := fun j a =>
    ⟨n - c j + a.val, by have := hc j; omega⟩
  have hb (j) : Function.Injective (b j) := by
    intro a a' he
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val he)
  obtain ⟨P,hP,hgen⟩ := generic_rank true c (hs.le.trans (Nat.sub_le ..)) b hb
  refine ⟨P, hP, ?_⟩
  intro g hg h
  let A := rows true b g
  let W := LinearMap.ker A.mulVecLin
  have hW : finrank ℂ W = 1 := by
    have hr : finrank ℂ (LinearMap.range A.mulVecLin) = n-1 :=
      (show A.rank = ∑ j, c j from hgen g h).trans hs
    have ht := A.mulVecLin.finrank_range_add_finrank_ker
    rw [hr, full_dim] at ht
    unfold W
    omega
  have hwiff (x : Vec n) : x ∈ W ↔ ∀ j, x ∈ flag (g j) (n - c j) := by
    change A *ᵥ x = 0 ↔ _
    constructor
    · intro hx j
      rw [in_flag (hg j)]
      intro a ha
      let t : Fin (c j) := ⟨a.val - (n - c j), by have := hc j; omega⟩
      have he : b j t = a := by
        apply Fin.ext
        exact Nat.add_sub_of_le ha
      have hz : ((g j).adjugate *ᵥ x) (b j t) = 0 :=
        congrFun hx (⟨j,t⟩ : Slots c)
      rwa [he] at hz
    · intro hx
      funext i
      exact (in_flag (hg i.1) x).mp (hx i.1) (b i.1 i.2) (Nat.le_add_right ..)
  have hcond (V : Plane n) (hV : finrank ℂ V = 1) (j : Fin m) :
      SchubertCond 1 (lam j) (g j) V ↔ V ≤ flag (g j) (n - c j) := by
    have he : n - 1 + ((0 : Fin 1).val + 1) - lam j 0 = n - c j := by
      change n - 1 + (0 + 1) - c j = n - c j
      omega
    constructor
    · intro hv
      have hi := hv 0
      rw [he] at hi
      have hl' : V ⊓ flag (g j) (n - c j) ≤ V := inf_le_left
      have hle := Submodule.finrank_mono hl'
      exact inf_eq_left.mp (Submodule.eq_of_le_of_finrank_eq hl'
        (le_antisymm hle (hV.le.trans hi)))
    · intro hv i
      fin_cases i
      change (0 : Fin 1).val + 1 ≤ finrank ℂ ↥(V ⊓ flag (g j)
        (n - 1 + ((0 : Fin 1).val + 1) - lam j 0))
      rw [he, inf_eq_left.mpr hv, hV]
      exact le_rfl
  refine ⟨W, fun V => ?_⟩
  constructor
  · rintro ⟨hV, hAll⟩
    exact Submodule.eq_of_le_of_finrank_eq
      (fun x hx => (hwiff x).mpr fun j => (hcond V hV j).mp (hAll j) hx)
      (hV.trans hW.symm)
  · rintro rfl
    exact ⟨hW, fun j => (hcond _ hW j).mpr fun x hx => (hwiff x).mp hx j⟩

lemma column_shape (l : Fin k → ℕ) (hl : Antitone l) (hb : ∀ i, l i ≤ 1)
    (i : Fin k) : l i = 1 ↔ i.val < ∑ j, l j := by
  constructor
  · intro hi
    have hle : ∑ j ∈ Iic i, (1 : ℕ) ≤ ∑ j ∈ Iic i, l j := by
      apply sum_le_sum
      intro j hj
      exact hi.ge.trans (hl (mem_Iic.mp hj))
    have ht := hle.trans (sum_le_sum_of_subset (subset_univ _))
    simpa [Fin.card_Iic] using ht
  · intro hi
    by_contra hn
    have hz : l i = 0 := by have := hb i; omega
    have he : ∑ j, l j = ∑ j ∈ Iio i, l j := by
      symm
      apply sum_subset (subset_univ _)
      intro j _ hj
      exact Nat.eq_zero_of_le_zero ((hl (le_of_not_gt (mt mem_Iio.mpr hj))).trans hz.le)
    have ht : ∑ j ∈ Iio i, l j ≤ ∑ _j ∈ Iio i, (1 : ℕ) := sum_le_sum fun j _ => hb j
    exact (not_le.mpr hi) (by simpa [← he, Fin.card_Iio] using ht)

/-- A column partition of length c asks exactly that the first c columns
belong to V. The other inequalities follow from the codimension of V. -/
lemma cond_hyper (l : Fin k → ℕ) (hl : InBox (k+1) k l)
    {g : Mat (k+1) ℂ} (hg : g.det ≠ 0) (V : Plane (k+1)) (hv : finrank ℂ V = k) :
    SchubertCond k l g V ↔ flag g (∑ i, l i) ≤ V := by
  have hb : ∀ i, l i ≤ 1 := by simpa using hl.2
  have hc : ∑ i, l i ≤ k := by simpa using (sum_le_sum (s := univ) fun i _ => hb i)
  have hd : k+1-k = 1 := by omega
  constructor
  · intro h
    rw [flag_le_iff]
    intro a ha
    let i : Fin k := ⟨a.val, ha.trans_le hc⟩
    have hi : l i = 1 := (column_shape l hl.1 hb i).mpr ha
    have hh := h i
    rw [hd, hi, Nat.add_sub_cancel_left] at hh
    have hle : V ⊓ flag g (i.val+1) ≤ flag g (i.val+1) := inf_le_right
    have he := Submodule.eq_of_le_of_finrank_eq hle
      (le_antisymm (Submodule.finrank_mono hle)
        ((flag_dim hg (i.val+1) (by omega)).le.trans hh))
    exact (inf_eq_right.mp he) (col_mem (show a.val < i.val+1 from Nat.lt_succ_self _))
  · intro h i
    rw [hd]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hb i) with hi | hi
    · rw [hi, Nat.sub_zero]
      let W := flag g (1+(i.val+1))
      have hw : finrank ℂ W = 1+(i.val+1) := flag_dim hg _ (by omega)
      have hr := V.finrank_sup_add_finrank_inf_eq W
      rw [hv, hw] at hr
      have ht := (V ⊔ W).finrank_le
      rw [full_dim] at ht
      change i.val+1 ≤ finrank ℂ ↥(V ⊓ W)
      omega
    · rw [hi, Nat.add_sub_cancel_left]
      have hc' := (column_shape l hl.1 hb i).mp hi
      have hle : flag g (i.val+1) ≤ V := by
        rw [flag_le_iff]
        exact fun _ ha => h (col_mem (lt_of_lt_of_le ha hc'))
      rw [inf_eq_right.mpr hle, flag_dim hg _ (by omega)]

lemma meet_hyper (lam : Fin m → Fin k → ℕ)
    (hl : ∀ j, InBox (k+1) k (lam j)) (hs : ∑ j, ∑ i, lam j i = k) :
    UniqueMeet (k+1) k m lam := by
  let c (j : Fin m) := ∑ i, lam j i
  have hc : ∑ j, c j = k := hs
  have hj (j : Fin m) : c j ≤ k+1 := by
    have := single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_univ j)
    omega
  let b : ∀ j, Fin (c j) → Fin (k+1) := fun j => Fin.castLE (hj j)
  obtain ⟨P,hP,hgen⟩ := generic_rank false c (hc.le.trans (Nat.le_succ _)) b
    (fun j => Fin.castLE_injective _)
  refine ⟨P, hP, ?_⟩
  intro g hg h
  let A := rows false b g
  let W := Submodule.span ℂ (Set.range Aᵀ.col)
  have hW : finrank ℂ W = k := by
    unfold W
    rw [← Matrix.rank_eq_finrank_span_cols, Matrix.rank_transpose, show A.rank = k from
      (hgen g h).trans hc]
  have hwiff (V : Plane (k+1)) : W ≤ V ↔ ∀ j, flag (g j) (c j) ≤ V := by
    constructor
    · intro hv j
      rw [flag_le_iff]
      intro a ha
      exact hv (Submodule.subset_span ⟨⟨j, ⟨a.val,ha⟩⟩, rfl⟩)
    · intro hv
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨j,a⟩,rfl⟩
      exact hv j (col_mem (g := g j) (a := b j a) a.isLt)
  refine ⟨W, fun V => ?_⟩
  constructor
  · rintro ⟨hV, hall⟩
    exact (Submodule.eq_of_le_of_finrank_eq ((hwiff V).mpr fun j =>
      (cond_hyper _ (hl j) (hg j) V hV).mp (hall j)) (hW.trans hV.symm)).symm
  · rintro rfl
    exact ⟨hW, fun j => (cond_hyper _ (hl j) (hg j) _ hW).mpr ((hwiff _).mp le_rfl j)⟩

lemma projective (hkn : k ≤ n) (ht : k ≤ 1 ∨ n ≤ k+1) (lam : Fin m → Fin k → ℕ)
    (hl : ∀ j, InBox n k (lam j)) (hs : ∑ j, ∑ i, lam j i = k*(n-k)) :
    UniqueMeet n k m lam ∧ schubertNumber n k m lam = 1 := by
  by_cases hz : k = 0
  · subst k
    exact ⟨meet_zero _, number_point _ (fun _ i => Fin.elim0 i) (.inl rfl)⟩
  by_cases he : k = n
  · subst k
    exact ⟨meet_top lam hl, number_point lam (fun j i => by simpa using (hl j).2 i) (.inr rfl)⟩
  by_cases ho : k = 1
  · subst k
    have hs' : ∑ j, lam j 0 = n-1 := by simpa using hs
    exact ⟨meet_lines hkn lam hl hs', number_line lam hs'⟩
  obtain rfl : n = k + 1 := by omega
  have hs' : ∑ j, ∑ i, lam j i = k := by simpa using hs
  exact ⟨meet_hyper lam hl hs', number_column lam hl hs'⟩

end

end ProjectiveSchubert

theorem OMA.solution : OMA.R_wp_hilbert_s_fifteenth_problem_R1.H1 := by
  intro n k m hkn ht lam hl hs
  obtain ⟨⟨P,hP,hg⟩, hnum⟩ := ProjectiveSchubert.projective hkn ht lam hl hs
  refine ⟨P, hP, ?_⟩
  intro g hdet hgen
  obtain ⟨W,hw⟩ := hg g hdet hgen
  have he : {V : Submodule ℂ (Fin n → ℂ) |
      Module.finrank ℂ V = k ∧ ∀ j, SchubertCond k (lam j) (g j) V} = {W} :=
    Set.ext hw
  dsimp only
  rw [he, hnum]
  exact ⟨Set.finite_singleton _, by simp⟩

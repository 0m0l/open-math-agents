import OMAStatements.S_mo_423860

noncomputable section
open Polynomial Finset
open scoped BigOperators Classical

namespace Mo423860

private def oneVar (a c : ℕ) : ℂ[X] := X ^ a * (X + 1) ^ c

private theorem coeff_oneVar (a c k : ℕ) :
    (oneVar a c).coeff k = if a ≤ k then (c.choose (k-a) : ℂ) else 0 := by
  rw [oneVar, coeff_X_pow_mul', coeff_X_add_one_pow]

private theorem coeff_reverse (a b c d k : ℕ) (hd : a+b+c = d) (hk : k ≤ d) :
    (oneVar b c).coeff (d-k) = (oneVar a c).coeff k := by
  rw [coeff_oneVar, coeff_oneVar]
  by_cases ha : a ≤ k <;> by_cases hb : b ≤ d-k
  · rw [if_pos hb, if_pos ha]
    congr 1
    exact Nat.choose_symm_of_eq_add (by omega)
  · rw [if_neg hb, if_pos ha, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  · rw [if_pos hb, if_neg ha, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  · simp [ha, hb]

private theorem coeff_oneVar_mul (a b c d e : ℕ) :
    (oneVar a c * oneVar b e).coeff d =
      if a+b ≤ d then ((c+e).choose (d-(a+b)) : ℂ) else 0 := by
  have h : oneVar a c * oneVar b e = oneVar (a+b) (c+e) := by
    simp only [oneVar, pow_add]
    ring
  rw [h, coeff_oneVar]

private theorem gramEntry (a a' b' c c' d : ℕ) (hd : a'+b'+c'=d) :
    (∑ i : Fin (d+1), (oneVar a c).coeff i * (oneVar a' c').coeff i) =
      if a+b' ≤ d then ((c+c').choose (d-(a+b')) : ℂ) else 0 := by
  rw [← coeff_oneVar_mul]
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Fin.sum_univ_eq_sum_range (fun i => (oneVar a c).coeff i * (oneVar a' c').coeff i)]
  apply sum_congr rfl
  intro i hi
  simp only [mem_range] at hi
  rw [coeff_reverse a' b' c' d i hd (by omega)]

private theorem homogenize_oneVar (a b c d : ℕ) (hd : a+b+c=d) :
    (oneVar a c).homogenize d = binary ⟨a, b, c, hd⟩ := by
  apply homogenize_eq_of_isHomogeneous
  · change ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ a * MvPolynomial.X 1 ^ b *
      (MvPolynomial.X 0 + MvPolynomial.X 1) ^ c).IsHomogeneous d
    rw [← hd]
    simpa using ((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).pow a |>.mul
      ((MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)).pow b)).mul
      (((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).add
        (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2))).pow c)
  · simp [binary, oneVar, MvPolynomial.aeval_X]

private theorem coeff_oneVar_conj (a c i : ℕ) :
    star ((oneVar a c).coeff i) = (oneVar a c).coeff i := by
  rw [coeff_oneVar]
  split <;> simp

private def vec (d a c : ℕ) : EuclideanSpace ℂ (Fin (d + 1)) :=
  WithLp.toLp 2 (fun i : Fin (d+1) => (oneVar a c).coeff i)

private theorem gram_vec {ι : Type*} (d : ℕ) (a b c : ι → ℕ)
    (h : ∀ i, a i + b i + c i = d) (i j : ι) :
    Matrix.gram ℂ (fun i => vec d (a i) (c i)) i j =
      if a i + b j ≤ d then (((c i+c j).choose (d-(a i+b j))) : ℂ) else 0 := by
  rw [Matrix.gram_apply, vec, vec, EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, Pi.star_apply, coeff_oneVar_conj]
  simp only [mul_comm ((oneVar (a j) (c j)).coeff _)]
  exact gramEntry _ _ _ _ _ _ (h j)

private theorem oneVar_natDegree_le (a c : ℕ) : (oneVar a c).natDegree ≤ a+c := by
  refine (natDegree_mul_le ..).trans (Nat.add_le_add ?_ ?_)
  · simp
  · have h : (X + 1 : ℂ[X]).natDegree = 1 := by
      simpa using (natDegree_X_add_C (1 : ℂ))
    simp [h]

private theorem linearIndependent_binary_iff {ι : Type*} [Fintype ι] (d : ℕ) (a b c : ι → ℕ)
    (h : ∀ i, a i + b i + c i = d) :
    LinearIndependent ℂ (fun i => binary ⟨a i, b i, c i, h i⟩) ↔
      LinearIndependent ℂ (fun i => vec d (a i) (c i)) := by
  classical
  let pol (i : ι) : ℂ[X] := oneVar (a i) (c i)
  have hbHom (i : ι) : (pol i).homogenize d = binary ⟨a i, b i, c i, h i⟩ :=
    homogenize_oneVar _ _ _ _ (h i)
  have hdeg (i : ι) : (pol i).natDegree ≤ d := (oneVar_natDegree_le _ _).trans (by have := h i; omega)
  have hHom (w : ι → ℂ) :
      (∑ i, w i • pol i).homogenize d = ∑ i, w i • binary ⟨a i, b i, c i, h i⟩ := by
    rw [homogenize_finsetSum]
    simp only [homogenize_smul, hbHom]
  have hDegSum (w : ι → ℂ) : (∑ i, w i • pol i).natDegree ≤ d := by
    have hs : ∀ i ∈ (univ : Finset ι), (w i • pol i).natDegree ≤ d := by
      intro i hi
      rw [← C_mul']
      exact (natDegree_C_mul_le _ _).trans (hdeg i)
    exact natDegree_sum_le_of_forall_le _ _ hs
  have h0 (w : ι → ℂ) :
      (∑ i, w i • pol i) = 0 ↔ (∑ i, w i • binary ⟨a i, b i, c i, h i⟩) = 0 := by
    rw [← hHom, homogenize_eq_zero_iff (hDegSum w)]
  have h1 (w : ι → ℂ) :
      (∑ i, w i • pol i) = 0 ↔ (∑ i, w i • vec d (a i) (c i)) = 0 := by
    have hc (k : Fin (d+1)) :
        (∑ i, w i • pol i).coeff k =
          (WithLp.ofLp (∑ i, w i • vec d (a i) (c i))) k := by
      simp [vec, pol]
    constructor
    · intro hh
      apply (WithLp.ofLp_injective ..)
      funext k
      rw [← hc, hh, coeff_zero]
      rfl
    · intro hh
      ext k
      rw [coeff_zero]
      by_cases hk : k < d+1
      · simpa [hh] using hc ⟨k, hk⟩
      · exact coeff_eq_zero_of_natDegree_lt ((hDegSum w).trans_lt (by omega))
  simp only [Fintype.linearIndependent_iff]
  constructor
  · intro hLI w hzero
    exact hLI w ((h0 w).mp ((h1 w).mpr hzero))
  · intro hLI w hzero
    exact hLI w ((h1 w).mp ((h0 w).mpr hzero))

private theorem matchingBalance_ne_zero_iff {d : ℕ} (t : Finset (Exponents d)) :
    matchingBalance t ≠ 0 ↔ LinearIndependent ℂ (fun i : t => binary i.val) := by
  classical
  let N : Matrix t t ℤ := fun i j => decorationCount i.val j.val
  let v (i : t) := vec d i.val.a i.val.c
  have hN : (N.map fun z => (z : ℂ)) = Matrix.gram ℂ v := by
    ext i j
    change ((decorationCount i.val j.val : ℤ) : ℂ) = _
    rw [gram_vec d (fun i : t => i.val.a) (fun i => i.val.b) (fun i => i.val.c)
      (fun i => i.val.total)]
    by_cases h : i.val.a + j.val.b ≤ d <;> simp [decorationCount, h]
  have hdet : N.det = matchingBalance t := by
    rw [Matrix.det_apply']
    rfl
  have hcomplex : (matchingBalance t : ℂ) = (Matrix.gram ℂ v).det := by
    rw [← hdet, Int.cast_det, hN]
  have hne : (matchingBalance t : ℂ) ≠ 0 ↔ matchingBalance t ≠ 0 := by
    norm_cast
  exact hne.symm.trans <| hcomplex ▸ Matrix.det_gram_ne_zero_iff_linearIndependent.trans
    (linearIndependent_binary_iff d (fun i : t => i.val.a) (fun i => i.val.b)
      (fun i => i.val.c) (fun i => i.val.total)).symm

private theorem rank_of_independent_subset {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    (v : ι → V) (t : Finset ι) (ht : LinearIndependent ℂ (fun i : t => v i)) :
    Module.finrank ℂ (Submodule.span ℂ (v '' (t : Set ι))) = t.card := by
  have hr : Set.range (fun i : t => v i) = v '' (t : Set ι) := by
    ext x
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  rw [← hr, finrank_span_eq_card ht, Fintype.card_coe]

private theorem span_finrank_eq_indep_sup {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    (v : ι → V) (s : Finset ι) :
    Module.finrank ℂ (Submodule.span ℂ (v '' (s : Set ι))) =
      s.powerset.sup (fun t => if LinearIndependent ℂ (fun i : t => v i) then t.card else 0) := by
  let : Module.Finite ℂ (Submodule.span ℂ (v '' (s : Set ι))) :=
    Module.Finite.span_of_finite ℂ (s.finite_toSet.image v)
  apply le_antisymm
  · have hEmpty : LinearIndepOn ℂ v (∅ : Set ι) := linearIndepOn_empty ℂ v
    obtain ⟨b, hb, _, hSpan, hInd⟩ := exists_linearIndepOn_extension hEmpty
      (Set.empty_subset (s : Set ι))
    let t := (s.finite_toSet.subset hb).toFinset
    have ht : (t : Set ι) = b := Set.Finite.coe_toFinset _
    have hSub : t ⊆ s := by
      intro i hi
      exact hb (by rwa [← ht])
    have hli : LinearIndependent ℂ (fun i : t => v i) := by
      have h : LinearIndepOn ℂ v (t : Set ι) := ht ▸ hInd
      exact h
    have hSpans : Submodule.span ℂ (v '' (s : Set ι)) =
        Submodule.span ℂ (v '' (t : Set ι)) := by
      rw [ht]
      exact le_antisymm (Submodule.span_le.mpr hSpan)
        (Submodule.span_mono (Set.image_mono hb))
    rw [hSpans, rank_of_independent_subset v t hli]
    simpa only [if_pos hli] using
      (Finset.le_sup (f := fun u : Finset ι => if LinearIndependent ℂ (fun i : u => v i) then
        u.card else 0) (Finset.mem_powerset.mpr hSub))
  · apply Finset.sup_le
    intro t ht
    by_cases hli : LinearIndependent ℂ (fun i : t => v i)
    · rw [if_pos hli, ← rank_of_independent_subset v t hli]
      exact Submodule.finrank_mono (Submodule.span_mono (Set.image_mono
        (Finset.mem_powerset.mp ht)))
    · rw [if_neg hli]
      exact Nat.zero_le _

end Mo423860

open Mo423860 in
theorem OMA.solution : type_of% @OMA.S_mo_423860.main := by
  intro d s
  classical
  rw [span_finrank_eq_indep_sup]
  congr 1
  funext t
  by_cases h : matchingBalance t = 0
  · have hli : ¬ LinearIndependent ℂ (fun i : t => binary i.val) :=
      fun hli => (matchingBalance_ne_zero_iff t).mpr hli h
    simp [h, hli]
  · have hli := (matchingBalance_ne_zero_iff t).mp h
    simp [h, hli]

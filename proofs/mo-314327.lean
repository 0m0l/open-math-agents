import OMAStatements.S_mo_314327

namespace TypeDSchurProof
open OMA.S_mo_314327 Matrix Finset
variable {m : ℕ} {R : Type} [CommRing R]
private lemma other {s : Finset (Fin (m+1))} (hs : s ⊆ univ.erase (Fin.last m))
    {i : Fin (m+1)} (hi : i ∈ s) : i.val < m := by
  have hn := (mem_erase.mp (hs hi)).1
  have hi' := i.isLt
  by_contra! h
  apply hn
  ext; simp; omega

private lemma index_lt {s : Finset (Fin (m+1))} {i j : Fin (m+1)} (hij : i < j) :
    beta s i < beta s j ↔ i ∉ s := by
  have hh : i.val < j.val := hij
  have := j.isLt
  simp only [beta]
  split_ifs <;> simp_all <;> omega

private lemma beta_inj (s : Finset (Fin (m+1))) : Function.Injective (beta s) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  ext
  unfold beta at h
  split_ifs at h <;> omega

private lemma sorting_sign (s : Finset (Fin (m+1))) :
    (Tuple.sort (beta s)).sign = (-1 : ℤˣ)^(halfSize s) := by
  classical
  let σ := Tuple.sort (beta s)
  have hinc : StrictMono (beta s ∘ σ) :=
    (Tuple.monotone_sort _).strictMono_of_injective ((beta_inj s).comp σ.injective)
  have hpair {i j : Fin (m+1)} (h : i < j) : σ.symm i < σ.symm j ↔ i ∉ s := by
    rw [← hinc.lt_iff_lt]
    simpa [Function.comp_def] using index_lt (s := s) h
  rw [← show σ.sign = (Tuple.sort (beta s)).sign from rfl, ← Equiv.Perm.sign_inv,
    Equiv.Perm.sign_eq_prod_prod_Ioi]
  calc _ = ∏ i : Fin (m+1), (if i ∈ s then (-1 : ℤˣ)^(m-i.val) else 1) := by
               apply prod_congr rfl
               intro i _
               by_cases hi : i ∈ s
               · simp only [hi,ite_true]
                 calc _ = ∏ _j ∈ Ioi i, (-1 : ℤˣ) := by
                           apply prod_congr rfl
                           intro j hj
                           simp [show ¬σ.symm i < σ.symm j from fun h => (hpair (mem_Ioi.mp hj)).mp h hi]
                      _ = _ := by simp [Fin.card_Ioi]
               · simp only [hi,ite_false]
                 apply prod_eq_one
                 intro j hj
                 simp [(hpair (mem_Ioi.mp hj)).mpr hi]
       _ = _ := by simp [halfSize,← prod_pow_eq_pow_sum,Finset.prod_ite_mem]

private lemma sorted_det (x : Fin (m+1) → R) (s : Finset (Fin (m+1))) :
    (Matrix.of (fun i j => x i ^ beta s j)).det =
      (-1:R)^(halfSize s) * (Matrix.of (fun i j => x i ^ increasing s j)).det := by
  let M := Matrix.of (fun (i j : Fin (m+1)) => x i ^ beta s j)
  let σ := Tuple.sort (beta s)
  change M.det = _ * (M.submatrix id σ).det
  rw [det_permute',sorting_sign]
  simp [mul_assoc,← mul_assoc,← mul_pow]

private lemma coordinates {s : Finset (Fin (m+1))} (hs : s ⊆ univ.erase (Fin.last m)) (d : ℕ) :
    (m+1+d ∈ Set.range (increasing s) ↔ ∃ j ∈ s, m-j.val = d+1) ∧
    ((d ≤ m ∧ m-d ∉ Set.range (increasing s)) ↔ ∃ j ∈ s, m-j.val = d) := by
  have ran : Set.range (increasing s) = Set.range (beta s) :=
    (Tuple.sort _).surjective.range_comp _
  rw [ran]
  constructor
  · constructor
    · rintro ⟨j,h⟩
      have := j.isLt
      unfold beta at h
      split at h <;> rename_i hj
      · exact ⟨j,hj,by omega⟩
      · omega
    · rintro ⟨j,hj,h⟩
      exact ⟨j,by simp only [beta,hj,ite_true]; omega⟩
  · constructor
    · rintro ⟨hd,hh⟩
      let j : Fin (m+1) := ⟨m-d,by omega⟩
      have hj : j ∈ s := by
        by_contra hz
        exact hh ⟨j,by simp [beta,hz,j]⟩
      exact ⟨j,hj,by dsimp [j]; omega⟩
    · rintro ⟨j,hj,h⟩
      have hlt := other hs hj
      refine ⟨by omega,?_⟩
      rintro ⟨i,hi⟩
      unfold beta at hi
      split at hi <;> rename_i him
      · have := other hs him; omega
      · exact him ((show i = j from Fin.ext (by omega)) ▸ hj)

private def column (x : R) (m j : ℕ) := if j = m then x^m else x^j + x^(2*m-j)

private lemma expand_columns (x : Fin (m+1) → R) :
    (Matrix.of (fun i j => column (x i) m j.val)).det =
      ∑ s ∈ (univ.erase (Fin.last m)).powerset, (Matrix.of (fun i j => x i ^ beta s j)).det := by
  classical
  let v (j i : Fin (m+1)) := x i ^ (2*m-j.val)
  let w (j i : Fin (m+1)) := x i ^ j.val
  let t := univ.erase (Fin.last m)
  have hh := (Matrix.detRowAlternating (R := R) (n := Fin (m+1))).toMultilinearMap.map_piecewise_add v w t
  change Matrix.det (t.piecewise (v+w) w) = ∑ s ∈ t.powerset, Matrix.det (s.piecewise v w) at hh
  rw [← det_transpose]
  calc _ = Matrix.det (t.piecewise (v+w) w) := by
            congr 1
            ext j i
            by_cases h : j = Fin.last m
            · subst j; simp [t,Finset.piecewise,w,column]
            · have hj : j.val ≠ m := fun he => h (Fin.ext he)
              simp [t,h,hj,Finset.piecewise,w,v,column,add_comm]
       _ = _ := hh
       _ = _ := by
            apply sum_congr rfl
            intro s hs
            rw [← det_transpose (Matrix.of _)]
            congr 1
            ext j i
            by_cases h : j ∈ s <;> simp [Finset.piecewise,h,beta,v,w]

private lemma paired_sum (f : ℕ → R) (d : ℕ) :
    ∑ k ∈ range (2*d+1), f k =
    (∑ k ∈ range d, (f k+f (2*d-k))) + f d := by
  have htail : ∑ k ∈ range d, f (d+1+k) = ∑ k ∈ range d, f (2*d-k) := by
    rw [← sum_range_reflect (fun k => f (2*d-k)) d]
    apply sum_congr rfl
    intro k hk
    have := mem_range.mp hk
    congr 1; omega
  rw [show 2*d+1 = (d+1)+d by omega, sum_range_add, sum_range_succ,htail,sum_add_distrib]
  abel

private lemma bin_column (x : R) (j d : ℕ) :
    x^j * (1+x)^(2*d) = ∑ k ∈ range (d+1),
      column x (j+d) (j+k) * ((2*d).choose k : R) := by
  let f (k : ℕ) := x^(j+k)*((2*d).choose k : R)
  have h : x^j * (1+x)^(2*d) = ∑ k ∈ range (2*d+1), f k := by
    rw [add_comm (1:R) x,add_pow,Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    simp [f,pow_add,mul_assoc]
  rw [h,paired_sum,sum_range_succ]
  congr 1
  · apply sum_congr rfl
    intro k hk
    have hk := mem_range.mp hk
    have hne : j+k ≠ j+d := by omega
    rw [column,if_neg hne,add_mul]
    dsimp [f]
    rw [Nat.choose_symm (show k ≤ 2*d by omega),show j+(2*d-k) = 2*(j+d)-(j+k) by omega]
  · simp [f,column]

private def changeMatrix (m : ℕ) : Matrix (Fin (m+1)) (Fin (m+1)) R :=
  Matrix.of (fun i j => if j ≤ i then ((2*(m-j.val)).choose (i.val-j.val) : R) else 0)

private lemma triangular (x : Fin (m+1) → R) :
    (Matrix.of (fun i j => column (x i) m j.val)) * changeMatrix m =
      projVandermonde x (fun i => (1+x i)^2) := by
  ext i j
  rw [mul_apply,projVandermonde_apply,← pow_mul]
  let d := m-j.val
  have hm : j.val+d = m := Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)
  change (∑ l : Fin (m+1), column (x i) m l.val *
    (if j ≤ l then ((2*d).choose (l.val-j.val):R) else 0)) = _
  have he : j.rev.val = d := by simp [Fin.rev,d]
  rw [he,bin_column]
  let F (l : ℕ) := column (x i) m l *
    (if j.val ≤ l then ((2*d).choose (l-j.val):R) else 0)
  change (∑ l : Fin (m+1), F l.val) = _
  rw [Fin.sum_univ_eq_sum_range F]
  have hsplit := sum_range_add F j.val (d+1)
  rw [show j.val+(d+1) = m+1 by omega] at hsplit
  rw [hsplit]
  have hz : ∑ l ∈ range j.val, F l = 0 := by
    apply sum_eq_zero
    intro l hl
    simp [F,not_le.mpr (mem_range.mp hl)]
  rw [hz,zero_add]
  apply sum_congr rfl
  intro l hl
  simp [F,hm]

private lemma denominator (x : Fin (m+1) → R) :
    (Matrix.of (fun i j => column (x i) m j.val)).det =
    (∏ i, ∏ j ∈ Ioi i, (1-x i*x j)) * (vandermonde x).det := by
  have htr : (changeMatrix m : Matrix _ _ R).IsLowerTriangular := by
    intro i j hij
    change (if j ≤ i then _ else (0:R)) = 0
    rw [if_neg (not_le.mpr (show i < j from hij))]
  have hdet : (changeMatrix m : Matrix _ _ R).det = 1 := by
    rw [det_of_isLowerTriangular _ htr]
    simp [changeMatrix]
  have h := congrArg Matrix.det (triangular x)
  rw [det_mul,hdet,mul_one,det_projVandermonde] at h
  rw [h,det_vandermonde,← Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  ring

end TypeDSchurProof

open TypeDSchurProof OMA.S_mo_314327 Finset Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_314327.main := by
  intro m R _ x
  constructor
  · rw [← denominator x,expand_columns]
    exact sum_congr rfl (fun s _ => sorted_det x s)
  · exact fun s hs d => coordinates (mem_powerset.mp hs) d

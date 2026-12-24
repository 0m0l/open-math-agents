import OMAStatements.S_arxiv_2601_04353
open OMA.S_arxiv_2601_04353 ExteriorAlgebra MvPolynomial
namespace OMA_Helpers
noncomputable section
variable {g s : ℕ}
abbrev V (g s : ℕ) := Fin (2*g*s) → ℚ
abbrev P (s : ℕ) := MvPolynomial (Sym2 (Fin s)) ℚ
abbrev Row (g s : ℕ) := Fin g × Fin s
def W (p : Row g s) (j : Fin s) := eGen g s p.1 p.2 * fGen g s p.1 j

lemma swapV (x y : V g s) : ι ℚ x * ι ℚ y = -(ι ℚ y * ι ℚ x) :=
  eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _)

lemma central (x y : V g s) (z : Cohom g s) : Commute (ι ℚ x * ι ℚ y) z := by
  induction z using ExteriorAlgebra.induction with
  | algebraMap r => exact (Algebra.commutes r _).symm
  | ι t =>
    show _ * _ = _ * _
    rw [mul_assoc (ι ℚ x), swapV y t, mul_neg, ← mul_assoc, swapV x t, neg_mul, neg_neg, mul_assoc (ι ℚ t)]
  | mul a b ha hb => exact ha.mul_right hb
  | add a b ha hb => exact ha.add_right hb

lemma same (p : Row g s) (i j : Fin s) : W p i * W p j = 0 := by
  unfold W eGen fGen
  rw [← mul_assoc (ι ℚ _ * ι ℚ _), mul_assoc (ι ℚ _) (ι ℚ _) (ι ℚ _), swapV (Pi.single (idxF g s p.1 i) 1) _,
    mul_neg, ← mul_assoc (ι ℚ _)]
  simp

def F : List (Row g s) → Cohom g s → P s
  | [], z => C (intForm g s z)
  | p :: l, z => F l z + ∑ j : Fin s, X s(p.2,j) * F l (z * W p j)

lemma evalF (x : Sym2 (Fin s) → ℚ) (l : List (Row g s)) (z : Cohom g s) :
    eval x (F l z) = intForm g s (z * (l.map fun p =>
      1 + ∑ j : Fin s, x s(p.2,j) • W p j).prod) := by
  induction l generalizing z with
  | nil => simp [F]
  | cons p l ih =>
    simp [F, ih, add_mul, Finset.sum_mul, Finset.mul_sum, mul_add, mul_assoc]

lemma addF (l : List (Row g s)) (a b : Cohom g s) :
    F l (a+b) = F l a + F l b := by
  apply MvPolynomial.funext
  intro x
  simp [evalF, add_mul]

lemma zeroF (l : List (Row g s)) : F l 0 = 0 := by
  apply MvPolynomial.funext
  intro x
  simp [evalF]

def D (I : Sym2 (Fin s)) (p : Row g s) : Cohom g s :=
  ∑ j : Fin s, if s(p.2,j) = I then W p j else 0

def T (I : Sym2 (Fin s)) (l : List (Row g s)) := (l.map (D I)).sum

lemma derF (I : Sym2 (Fin s)) (l : List (Row g s)) (z : Cohom g s) :
    pderiv I (F l z) = F l (z * T I l) := by
  induction l generalizing z with
  | nil => simp [F, T]
  | cons p l ih =>
    have h : F l (z * D I p) = ∑ j : Fin s, pderiv I (X s(p.2,j) : P s) * F l (z * W p j) := by
      apply MvPolynomial.funext
      intro x
      simp only [map_sum, map_mul, evalF, D, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      by_cases e : s(p.2,j) = I
      · simp [e]
      · simp [e, pderiv_X_of_ne e]
    have hz (j : Fin s) : D I p * W p j = 0 := by
      simp [D, Finset.sum_mul, ite_mul, same]
    rw [F, map_add, map_sum, ih, show T I (p::l) = D I p + T I l by simp [T],
      mul_add, addF, F, F, h]
    simp only [Derivation.leibniz, smul_eq_mul, ih, mul_assoc, hz, mul_zero, zeroF,
      Finset.sum_add_distrib, Finset.sum_const_zero, add_zero]
    have hc (j : Fin s) : W p j * T I l = T I l * W p j := central _ _ _
    simp_rw [hc, mul_comm (F _ _) (pderiv _ _)]
    ring

def rows (g s : ℕ) : List (Row g s) :=
  (List.finRange (g*s)).map finProdFinEquiv.symm

lemma total (I : Sym2 (Fin s)) : T I (rows g s) = eta g s I := by
  unfold T rows
  rw [List.map_map, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange,
    Function.comp_def, Equiv.sum_comp, Fintype.sum_prod_type]
  have pick (r : Fin g) (i j : Fin s) :
      (∑ k, ∑ t, if k = i ∧ t = j then W (r,k) t else 0) = W (r,i) j := by
    simpa [Fintype.sum_prod_type, Prod.ext_iff] using
      (Finset.sum_ite_eq' (Finset.univ : Finset (Fin s × Fin s)) (i,j)
        (fun q => W (r,q.1) q.2))
  induction I using Sym2.inductionOn with
  | _ i j =>
    simp only [eta, Sym2.lift_mk]
    split_ifs with h
    · subst j
      apply Finset.sum_congr rfl
      intro r _
      simpa [D, W] using pick r i i
    · apply Finset.sum_congr rfl
      intro r _
      have aux (k t : Fin s) :
          (if s(k,t) = s(i,j) then W (r,k) t else 0) =
          (if k = i ∧ t = j then W (r,k) t else 0) +
          (if k = j ∧ t = i then W (r,k) t else 0) := by
        simp only [Sym2.eq]
        split_ifs <;> grind
      simp only [D, aux, Finset.sum_add_distrib, pick]
      rfl

def divW (g : ℕ) (I : Sym2 (Fin s)) (n : ℕ) : Cohom g s :=
  (n.factorial : ℚ)⁻¹ • eta g s I ^ n

lemma step (I : Sym2 (Fin s)) (a : Sym2 (Fin s) →₀ ℕ) (ha : a I = 0)
    (n : ℕ) (z : Cohom g s) :
    coeff (a + Finsupp.single I n) (F (rows g s) z) =
    coeff a (F (rows g s) (z * divW g I n)) := by
  induction n generalizing z with
  | zero => simp [divW]
  | succ n ih =>
    have hd := coeff_pderiv (i := I) (F (rows g s) z) (a + Finsupp.single I n)
    rw [derF, total, ih, add_assoc, ← Finsupp.single_add, Finsupp.add_apply, ha,
      Finsupp.single_eq_same, zero_add] at hd
    have he : z * divW g I (n+1) = ((n:ℚ)+1)⁻¹ • (z * eta g s I * divW g I n) := by
      simp [divW, Nat.factorial_succ, pow_succ', smul_smul, mul_assoc, mul_comm]
    have hs (c : ℚ) (w : Cohom g s) : F (rows g s) (c • w) = c • F (rows g s) w := by
      apply MvPolynomial.funext
      intro x
      simp [evalF, MvPolynomial.smul_eq_C_mul]
    rw [he, hs, coeff_smul, hd, smul_eq_mul]
    field_simp

lemma extractC (l : List (Sym2 (Fin s))) (hl : l.Nodup)
    (a : Sym2 (Fin s) →₀ ℕ) (ha : ∀ i, i ∉ l → a i = 0) (z : Cohom g s) :
    coeff a (F (rows g s) z) =
      intForm g s (z * (l.map fun i => divW g i (a i)).prod) := by
  induction l generalizing a z with
  | nil =>
    have : a = 0 := by ext i; exact ha i (by simp)
    subst a
    simpa [eval_zero, constantCoeff_eq] using evalF 0 (rows g s) z
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have h := step i (a.erase i) (by simp) (a i) z
    rw [Finsupp.erase_add_single] at h
    rw [h, ih hl, List.map_cons, List.prod_cons, mul_assoc z]
    · apply congrArg (intForm g s)
      apply congrArg (z * ·)
      apply congrArg (divW g i (a i) * ·)
      apply congrArg List.prod
      apply List.map_congr_left
      intro j hj
      rw [Finsupp.erase_ne (show j ≠ i by grind)]
    · intro j hj
      by_cases e : j = i
      · simp [e]
      rw [Finsupp.erase_ne e]
      exact ha j (by simp [e,hj])

def pairs (s : ℕ) := (sym2Pairs s).map fun p => s(p.1,p.2)

lemma pairs_mem (I : Sym2 (Fin s)) : I ∈ pairs s := by
  induction I using Sym2.inductionOn with
  | _ i j =>
    simp [pairs, sym2Pairs]
    rcases le_total i j with h|h
    · exact ⟨i,j,h,by simp⟩
    · exact ⟨j,i,h,by simp⟩

lemma pairs_nd (s : ℕ) : (pairs s).Nodup := by
  unfold pairs sym2Pairs
  rw [List.map_flatMap, List.nodup_flatMap]
  constructor
  · intro i _
    rw [List.map_map]
    apply List.Nodup.map _ ((List.nodup_finRange s).filter _)
    intro j k h
    simp at h
    grind
  · apply (List.nodup_finRange s).pairwise_of_forall_ne
    intro i _ j _ h
    unfold Function.onFun
    rw [List.disjoint_left]
    intro a ha hb
    simp at ha hb
    grind [Sym2.eq]

lemma low (l : List (V g s)) (h : l.length < 2*g*s) :
    intForm g s (l.map (ι ℚ)).prod = 0 := by
  have he : (l.map (ι ℚ)).prod = ιMulti ℚ l.length l.get := by
    rw [ιMulti_apply]
    simp
  rw [he, intForm, liftAlternating_apply_ιMulti, dif_neg h.ne]
  rfl

lemma topOnly (u v : Row g s → V g s) (l : List (Row g s)) (b : List (V g s))
    (h : b.length + 2*l.length ≤ 2*g*s) :
    intForm g s ((b.map (ι ℚ)).prod * (l.map fun p => 1 + ι ℚ (u p) * ι ℚ (v p)).prod) =
    if b.length + 2*l.length = 2*g*s then
      intForm g s ((b.map (ι ℚ)).prod * (l.map fun p => ι ℚ (u p) * ι ℚ (v p)).prod)
    else 0 := by
  induction l generalizing b with
  | nil =>
    simp only [List.map_nil, List.prod_nil, mul_one, List.length_nil, mul_zero, add_zero]
    split
    · rfl
    · apply low; simp at h; omega
  | cons p l ih =>
    simp only [List.length_cons] at h ⊢
    have h₁ := ih b (by omega)
    rw [if_neg (by omega)] at h₁
    have h₂ := ih (b ++ [u p, v p]) (by simp; omega)
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, List.length_append, List.length_cons, List.length_nil] at h₂
    rw [show b.length + (0+1+1) + 2*l.length = b.length + 2*(l.length+1) by omega] at h₂
    simp only [List.map_cons, List.prod_cons, add_mul, one_mul, mul_add, map_add, h₁, zero_add]
    simpa only [mul_add, mul_assoc] using h₂

abbrev B (g s : ℕ) := Fin s × Fin g

def pos : B g s ⊕ B g s → Fin (2*g*s)
  | .inl p => idxE g s p.2 p.1
  | .inr p => idxF g s p.2 p.1

def perm (g s : ℕ) : B g s ⊕ B g s ≃ Fin (2*g*s) :=
  Equiv.ofBijective pos (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, by simp [B]; ring⟩
    have aux (a b : B g s) (h : a.2.val*s + a.1.val = b.2.val*s + b.1.val) : a = b := by
      apply (Equiv.prodComm _ _).injective
      apply finProdFinEquiv.injective
      apply Fin.ext
      simpa [finProdFinEquiv, Nat.mul_comm, Nat.add_comm] using h
    rintro (a|a) (b|b) h <;> apply_fun Fin.val at h <;>
      simp only [pos,idxE,idxF] at h <;> first | omega | exact congrArg _ (aux a b (by omega)))

def U (p : Row g s) : V g s := Pi.single (idxE g s p.1 p.2) 1

def Y (x : Sym2 (Fin s) → ℚ) (p : Row g s) : V g s :=
  ∑ j : Fin s, x s(p.2,j) • Pi.single (idxF g s p.1 j) (1 : ℚ)

def big (g : ℕ) (x : Sym2 (Fin s) → ℚ) : Matrix (Fin (2*g*s)) (Fin (2*g*s)) ℚ :=
  Matrix.reindex (perm g s) (perm g s)
    (Matrix.fromBlocks 1 0 0 (Matrix.blockDiagonal fun _ : Fin g =>
      (formalSymMatrix s).map (eval x)))

lemma bigDet (x : Sym2 (Fin s) → ℚ) :
    (big g x).det = eval x ((formalSymMatrix s).det ^ g) := by
  rw [big, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
    one_mul, Matrix.det_blockDiagonal, map_pow, RingHom.map_det]
  simp [RingHom.mapMatrix_apply]

lemma bigE (x : Sym2 (Fin s) → ℚ) (p : Row g s) :
    big g x (idxE g s p.1 p.2) = U p := by
  change big g x (perm g s (.inl (p.2,p.1))) = Pi.single (perm g s (.inl (p.2,p.1))) 1
  ext k
  obtain ⟨a|a,rfl⟩ := (perm g s).surjective k <;>
    simp [big, Matrix.one_apply, Pi.single_apply, eq_comm]

lemma bigF (x : Sym2 (Fin s) → ℚ) (p : Row g s) :
    big g x (idxF g s p.1 p.2) = Y x p := by
  change big g x (perm g s (.inr (p.2,p.1))) =
    ∑ j : Fin s, x s(p.2,j) • Pi.single (perm g s (.inr (j,p.1))) (1 : ℚ)
  ext k
  obtain ⟨a|a,rfl⟩ := (perm g s).surjective k <;>
    simp [big, Pi.single_apply, Matrix.blockDiagonal_apply, formalSymMatrix]
  rcases a with ⟨i,r⟩
  by_cases e : p.1 = r
  · simp [e]
  · simp [e, Ne.symm e]

lemma fullProd (x : Sym2 (Fin s) → ℚ) :
    ιMulti ℚ (2*g*s) (fun i j => big g x i j) =
    ((rows g s).map fun p => ι ℚ (U p) * ι ℚ (Y x p)).prod := by
  rw [ιMulti_apply, List.ofFn_congr (show 2*g*s = g*s*2 by ring), List.ofFn_mul,
    List.prod_flatten, List.ofFn_eq_map, rows, List.map_map, List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro k _
  obtain ⟨p,rfl⟩ := (finProdFinEquiv : Row g s ≃ Fin (g*s)).surjective k
  simp only [Function.comp_apply, Equiv.symm_apply_apply, List.ofFn_succ, List.ofFn_zero,
    List.prod_cons, List.prod_nil, mul_one]
  rw [← bigE x p, ← bigF x p]
  congr 4 <;> apply congrArg (fun k => big g x k) <;> apply Fin.ext <;> simp [finProdFinEquiv, idxE, idxF] <;> ring

lemma identity : F (rows g s) 1 = (formalSymMatrix s).det ^ g := by
  apply MvPolynomial.funext
  intro x
  have hn : 2 * (rows g s).length = 2*g*s := by simp [rows, mul_assoc]
  have ht := topOnly U (Y x) (rows g s) [] (by simp [hn])
  simp only [List.length_nil, zero_add, hn, if_true, List.map_nil, List.prod_nil, one_mul] at ht
  have hw (p : Row g s) : ι ℚ (U p) * ι ℚ (Y x p) =
      ∑ j : Fin s, x s(p.2,j) • W p j := by
    simp [U,Y,W,eGen,fGen,Finset.mul_sum]
  rw [← fullProd] at ht
  simp_rw [hw] at ht
  rw [evalF, one_mul, ht, ← bigDet, intForm, liftAlternating_apply_ιMulti, dif_pos rfl]
  rfl

end
end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_04353.main := by
  intro g s a
  rw [← identity, extractC (pairs s) (pairs_nd s) a (fun i h => (h (pairs_mem i)).elim),
    one_mul, pairs, List.map_map]
  rfl

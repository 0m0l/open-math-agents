import OMAReductions.R_arxiv_2504_05930_R1

-- Credit: @longvvy

open Matrix Finset OMA.S_arxiv_2504_05930
namespace Thick

/-!
# A parity obstruction for thick sign matrices

Take a smallest minor larger in absolute value than the elementary power
of two. Its inverse, multiplied by four, is again a sign matrix. Total
equimodularity prevents such a minor from extending to a larger basis.
For a full minimal minor the binary core has a mod-two Gram graph with
even degrees, no twins, no triangle and no induced matching of size two.
These conditions force a pentagon.
-/

/- The block determinant argument and the normalization of the border
   are adapted from the parent reduction by @minimumnz. -/

private lemma extend_inj_to_sum_equiv {k n : ℕ} (hkn : k ≤ n) (f : Fin k → Fin n)
    (hf : f.Injective) :
    ∃ σ : Fin k ⊕ Fin (n - k) ≃ Fin n, ∀ x : Fin k, σ (Sum.inl x) = f x := by
  classical
  let S : Finset (Fin n) := Finset.univ.image f
  have hS_card : S.card = k := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  have hSc_card : Fintype.card ↥(Sᶜ : Finset (Fin n)) = Fintype.card (Fin (n - k)) := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, Fintype.card_fin, hS_card]
  let e_compl : Fin (n - k) ≃ ↥(Sᶜ : Finset (Fin n)) := (Fintype.equivOfCardEq hSc_card).symm
  let φ : Fin k ⊕ Fin (n - k) → Fin n := Sum.elim f (fun y => (e_compl y).1)
  have hφ_inj : Function.Injective φ := by
    rintro (x₁ | y₁) (x₂ | y₂) heq
    · exact congrArg Sum.inl (hf heq)
    · exfalso
      have hmem1 : f x₁ ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ x₁)
      have hmem2 : (e_compl y₂).1 ∉ S := Finset.mem_compl.mp (e_compl y₂).2
      dsimp [φ] at heq
      exact hmem2 (heq ▸ hmem1)
    · exfalso
      have hmem1 : f x₂ ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ x₂)
      have hmem2 : (e_compl y₁).1 ∉ S := Finset.mem_compl.mp (e_compl y₁).2
      dsimp [φ] at heq
      exact hmem2 (heq.symm ▸ hmem1)
    · exact congrArg Sum.inr (e_compl.injective (Subtype.ext heq))
  have hcard_eq : Fintype.card (Fin k ⊕ Fin (n - k)) = Fintype.card (Fin n) := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  let e_fin : Fin n ≃ Fin k ⊕ Fin (n - k) := Fintype.equivOfCardEq hcard_eq.symm
  have hbij : Function.Bijective (φ ∘ e_fin) :=
    Finite.injective_iff_bijective.mp (hφ_inj.comp e_fin.injective)
  let ψ : Fin n ≃ Fin n := Equiv.ofBijective (φ ∘ e_fin) hbij
  refine ⟨e_fin.symm.trans ψ, fun x => ?_⟩
  simp [ψ, φ]


lemma complementary {k : ℕ} (D C : Matrix (Fin (k+2)) (Fin (k+2)) ℤ)
    (t : ℤ) (hDC : D * C = t • (1 : Matrix _ _ ℤ))
    (f g : Fin 2 → Fin (k+2)) (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ u v : Fin k → Fin (k+2),
      |D.det| * |(C.submatrix f g).det| = |(D.submatrix u v).det| * |t|^2 := by
  have extend (x : Fin 2 → Fin (k+2)) (hx : Function.Injective x) :
      ∃ σ : Fin k ⊕ Fin 2 ≃ Fin (k+2), ∀ i, σ (Sum.inr i) = x i := by
    obtain ⟨e, he⟩ := extend_inj_to_sum_equiv (by omega) x hx
    refine ⟨(Equiv.sumComm _ _).trans
      ((Equiv.sumCongr (Equiv.refl _) (finCongr (by omega : k = k+2-2))).trans e), ?_⟩
    exact he
  obtain ⟨σ,hσ⟩ := extend g hg
  obtain ⟨τ,hτ⟩ := extend f hf
  let M' := D.submatrix σ τ
  let N' := C.submatrix τ σ
  have hMN : M' * N' = t • (1 : Matrix (Fin k ⊕ Fin 2) (Fin k ⊕ Fin 2) ℤ) := by
    dsimp [M', N']
    rw [Matrix.submatrix_mul_equiv, hDC]
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      σ.injective.eq_iff]
  let P : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun x y => M' (Sum.inl x) (Sum.inl y)
  let Q : Matrix (Fin k) (Fin 2) ℤ := Matrix.of fun x y => M' (Sum.inl x) (Sum.inr y)
  let R : Matrix (Fin 2) (Fin k) ℤ := Matrix.of fun x y => M' (Sum.inr x) (Sum.inl y)
  let S : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun x y => M' (Sum.inr x) (Sum.inr y)
  let U : Matrix (Fin k) (Fin 2) ℤ := Matrix.of fun x y => N' (Sum.inl x) (Sum.inr y)
  let V : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun x y => N' (Sum.inr x) (Sum.inr y)
  have hM'_blocks : M' = Matrix.fromBlocks P Q R S := by
    ext (x | x) (y | y) <;> rfl
  let W := Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℤ) U 0 V
  have hMW : M' * W = Matrix.fromBlocks P 0 R (t • (1 : Matrix (Fin 2) (Fin 2) ℤ)) := by
    rw [hM'_blocks]
    dsimp [W]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero]
    congr 1
    · ext x y
      have hxy := congrFun (congrFun hMN (Sum.inl x)) (Sum.inr y)
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.smul_apply, Matrix.one_apply,
        reduceCtorEq, ↓reduceIte, smul_zero] at hxy
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, P, Q, U, V, Matrix.of_apply]
      exact hxy
    · ext x y
      have hxy := congrFun (congrFun hMN (Sum.inr x)) (Sum.inr y)
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.smul_apply, Matrix.one_apply,
        Sum.inr.injEq] at hxy
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
        R, S, U, V, Matrix.of_apply]
      exact hxy
  have hdet_eq := congrArg Matrix.det hMW
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdet_eq

  have hV : V = C.submatrix f g := by ext i j; simp [V,N',hσ,hτ]
  have he := congrArg (fun x : ℤ => |x|) hdet_eq
  rw [abs_mul, abs_mul, abs_pow, hV, abs_det_submatrix_equiv_equiv] at he
  exact ⟨σ ∘ Sum.inl, τ ∘ Sum.inl, he⟩

def borderedCore {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  Matrix.of fun i j : Fin (m + 1) =>
    Fin.cases 1 (fun i' => Fin.cases 1 (fun j' => 1 - 2 * B i' j') j) i

lemma det_borderedCore {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) :
    (borderedCore B).det = (-2 : ℤ) ^ m * B.det := by
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    Matrix.of fun i j : Fin (m + 1) =>
      Fin.cases (Fin.cases 1 (fun _ => 0) j)
        (fun i' => Fin.cases (-1) (fun j' => if i' = j' then 1 else 0) j) i
  have hL_det : L.det = 1 := by
    rw [Matrix.det_succ_row_zero]
    rw [Finset.sum_eq_single 0]
    · have hsub : L.submatrix Fin.succ Fin.succ = 1 := by
        ext i' j'
        simp [L, Matrix.one_apply]
      simp only [Fin.succAbove_zero, hsub, Matrix.det_one]
      simp [L]
    · intro j _ hj0
      obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero hj0
      simp [L]
    · simp
  have hLB_det : (L * borderedCore B).det = (-2 : ℤ) ^ m * B.det := by
    rw [Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single 0]
    · have h00 : (L * borderedCore B) 0 0 = 1 := by
        simp only [Matrix.mul_apply, Fin.sum_univ_succ]
        simp [L, borderedCore]
      have hsub : (L * borderedCore B).submatrix (0 : Fin (m + 1)).succAbove Fin.succ =
          (-2 : ℤ) • B := by
        ext i' j'
        simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.mul_apply,
          Fin.sum_univ_succ, Matrix.smul_apply, smul_eq_mul]
        have hsum_rest : (∑ x : Fin m, L i'.succ x.succ * borderedCore B x.succ j'.succ) =
            borderedCore B i'.succ j'.succ := by
          rw [Finset.sum_eq_single i']
          · simp [L]
          · intro x _ hxi
            have hne : i' ≠ x := Ne.symm hxi
            simp [L, hne]
          · simp
        rw [hsum_rest]
        simp only [L, borderedCore, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero]
        ring
      rw [h00, hsub, Matrix.det_smul, Fintype.card_fin]
      simp
    · intro i _ hi0
      obtain ⟨i', rfl⟩ := Fin.eq_succ_of_ne_zero hi0
      have hi0_val : (L * borderedCore B) i'.succ 0 = 0 := by
        simp only [Matrix.mul_apply, Fin.sum_univ_succ]
        have hsum_rest : (∑ x : Fin m, L i'.succ x.succ * borderedCore B x.succ 0) = 1 := by
          rw [Finset.sum_eq_single i']
          · simp [L, borderedCore]
          · intro x _ hxi
            have hne : i' ≠ x := Ne.symm hxi
            simp [L, hne]
          · simp
        rw [hsum_rest]
        simp [L, borderedCore]
      rw [hi0_val, mul_zero, zero_mul]
    · simp
  rw [Matrix.det_mul, hL_det, one_mul] at hLB_det
  exact hLB_det

lemma rowsLinIndep_of_submatrix_det_ne_zero {k n : ℕ} {M : Matrix (Fin k) (Fin n) ℤ}
    (g : Fin k → Fin n) (hdet : (M.submatrix id g).det ≠ 0) : OMA.S_arxiv_2504_05930.RowsLinIndep M := by
  rw [OMA.S_arxiv_2504_05930.RowsLinIndep, Fintype.linearIndependent_iff]
  intro c hc
  let K : Matrix (Fin k) (Fin k) ℚ := (M.submatrix id g).map (Int.castRingHom ℚ)
  have hK_det : K.det ≠ 0 := by
    intro hz
    apply hdet
    have hmap := RingHom.map_det (Int.castRingHom ℚ) (M.submatrix id g)
    change (((M.submatrix id g).det : ℚ)) = K.det at hmap
    rw [hz] at hmap
    exact Int.cast_eq_zero.mp hmap
  have hvec : c ᵥ* K = 0 := by
    ext r
    have hr := congrFun hc (g r)
    simpa [Matrix.vecMul, dotProduct, K] using hr
  have hadj : (c ᵥ* K) ᵥ* K.adjugate = 0 := by rw [hvec, Matrix.zero_vecMul]
  rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one] at hadj
  intro i
  have hi := congrFun hadj i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
  exact (mul_eq_zero.mp hi).resolve_left hK_det




def Sign (x : ℤ) := x = 1 ∨ x = -1

def Small {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) :=
  M.det = 0 ∨ |M.det| = 2^(k-1)

def Minimal {k : ℕ} (D : Matrix (Fin k) (Fin k) ℤ) :=
  ¬ Small D ∧ ∀ l < k, ∀ f g : Fin l → Fin k, Small (D.submatrix f g)

lemma injMinor {k n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    {f g : Fin k → Fin n} (h : (A.submatrix f g).det ≠ 0) :
    Function.Injective f ∧ Function.Injective g := by
  constructor
  · intro i j hij
    exact by_contra fun hn => h (det_zero_of_row_eq hn (by ext; simp [hij]))
  · intro i j hij
    exact by_contra fun hn => h (det_zero_of_column_eq hn (by simp [hij]))

lemma sign_mul {x y : ℤ} (a : Sign x) (b : Sign y) : Sign (x*y) := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> norm_num [Sign]

lemma minimal_size {k : ℕ} {D : Matrix (Fin k) (Fin k) ℤ}
    (h : Minimal D) (s : ∀ i j, Sign (D i j)) : 3 ≤ k := by
  by_contra! hlt
  apply h.1
  interval_cases k
  · simp [Small]
  · have := s 0 0
    rcases this with e|e <;> simp [Small,e]
  · have a := sign_mul (s 0 0) (s 1 1)
    have b := sign_mul (s 0 1) (s 1 0)
    unfold Small
    rw [det_fin_two]
    rcases a with a|a <;> rcases b with b|b <;> norm_num [a,b]

structure InverseData {k : ℕ} (D : Matrix (Fin k) (Fin k) ℤ) where
  C : Matrix (Fin k) (Fin k) ℤ
  signs : ∀ i j, Sign (C i j)
  dc : D * C = (4 : ℤ) • (1 : Matrix _ _ ℤ)
  cd : C * D = (4 : ℤ) • (1 : Matrix _ _ ℤ)

lemma scaledInverse {k : ℕ} {D : Matrix (Fin (k+2)) (Fin (k+2)) ℤ}
    (h : Minimal D) (hk : 1 ≤ k) : Nonempty (InverseData D) := by
  let q : ℤ := 2^k
  have qp : 0 < q := by unfold q; positivity
  have hn : D.det ≠ 0 := fun he => h.1 (.inl he)
  have hco (i j : Fin (k+2)) : ∃ z : ℤ, D.adjugate i j = q*z ∧ (z=0 ∨ Sign z) := by
    have a := h.2 (k+1) (by omega) j.succAbove i.succAbove
    rw [adjugate_fin_succ_eq_det_submatrix]
    rcases a with a|a
    · exact ⟨0, by rw [a, mul_zero, mul_zero], .inl rfl⟩
    have hb : |(-1 : ℤ)^(j.val+i.val) * (D.submatrix j.succAbove i.succAbove).det| = q := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact a
    rcases le_total 0 ((-1 : ℤ)^(j.val+i.val) * (D.submatrix j.succAbove i.succAbove).det) with e|e
    · rw [abs_of_nonneg e] at hb
      exact ⟨1, by rw [hb,mul_one], .inr (.inl rfl)⟩
    · rw [abs_of_nonpos e] at hb
      exact ⟨-1, by rw [mul_neg_one, ← hb, neg_neg], .inr (.inr rfl)⟩
  choose c hc sc using hco
  let C := Matrix.of c
  have hadj : D.adjugate = q • C := by ext i j; exact hc i j
  have hdc := D.mul_adjugate
  have hcd := D.adjugate_mul
  rw [hadj, Matrix.mul_smul] at hdc
  rw [hadj, Matrix.smul_mul] at hcd
  have row (i) : ∃ j, C i j ≠ 0 := by
    by_contra! he
    have e := congrFun (congrFun hcd i) i
    simp [Matrix.mul_apply,he] at e
    exact hn e.symm
  have col (j) : ∃ i, C i j ≠ 0 := by
    by_contra! he
    have e := congrFun (congrFun hdc j) j
    simp [Matrix.mul_apply,he] at e
    exact hn e.symm
  have val (i j) (ha : C i j ≠ 0) : Sign (C i j) := (sc i j).resolve_left ha
  have pair (f g : Fin 2 → Fin (k+2)) (hfg : (C.submatrix f g).det ≠ 0) :
      |D.det| = 2*q*|(C.submatrix f g).det| := by
    obtain ⟨hf,hg⟩ := injMinor C hfg
    obtain ⟨u,v,e⟩ := complementary D D.adjugate D.det D.mul_adjugate f g hf hg
    have eq : D.adjugate.submatrix f g = q • C.submatrix f g := by rw [hadj]; rfl
    rw [eq, det_smul, Fintype.card_fin, abs_mul, abs_pow, abs_of_pos qp] at e
    have dp := abs_pos.mpr hn
    have fp := abs_pos.mpr hfg
    rcases h.2 k (by omega) u v with hz|hz
    · rw [hz,abs_zero,zero_mul] at e
      exact absurd e (ne_of_gt (by positivity))
    have two : 2 * |(D.submatrix u v).det| = q := by
      rw [hz, ← pow_succ', Nat.sub_add_cancel hk]
    apply mul_left_cancel₀ (show |D.det| * q ≠ 0 by positivity)
    calc
      _ = 2 * (|(D.submatrix u v).det| * |D.det| ^ 2) := by rw [← two]; ring
      _ = _ := by rw [← e]; ring
  have full (i j) : Sign (C i j) := by
    apply val
    intro he
    obtain ⟨l,hl⟩ := row i
    obtain ⟨r,hr⟩ := col j
    have hd : |(C.submatrix ![i,r] ![j,l]).det| = 1 := by
      have ht := sign_mul (val i l hl) (val r j hr)
      rw [det_fin_two]
      change |C i j * C r l - C i l * C r j| = 1
      rcases ht with e|e <;> rw [he,e] <;> norm_num
    have e := pair ![i,r] ![j,l] (fun e => by rw [e,abs_zero] at hd; contradiction)
    rw [hd, mul_one] at e
    exact h.1 (.inr (by change |D.det| = 2^(k+1); rw [pow_succ']; exact e))
  have ex : ∃ f g : Fin 2 → Fin (k+2), (C.submatrix f g).det ≠ 0 := by
    by_contra! he
    have hlin (i) : C 0 0 * C i 1 = C 0 1 * C i 0 := by
      have hh := he ![0,i] ![0,1]
      rw [det_fin_two,sub_eq_zero] at hh
      exact hh
    have heq : C 0 0 * (D*C) 0 1 = C 0 1 * (D*C) 0 0 := by
      simp only [Matrix.mul_apply, Finset.mul_sum]
      exact sum_congr rfl fun i _ => by
        rw [mul_left_comm, hlin, mul_left_comm]
    have e := congrFun (congrFun hdc 0) 0
    have e' := congrFun (congrFun hdc 0) 1
    simp [one_apply] at e e'
    have nz : C 0 1 ≠ 0 := by rcases full 0 1 with h1|h1 <;> omega
    rw [e'.resolve_left qp.ne', mul_zero] at heq
    exact hn (by rw [← e, (mul_eq_zero.mp heq.symm).resolve_left nz, mul_zero])
  obtain ⟨f,g,hfg⟩ := ex
  have d := pair f g hfg
  have ht : |(C.submatrix f g).det| = 2 := by
    simp only [det_fin_two, submatrix_apply] at hfg ⊢
    have u := sign_mul (full (f 0) (g 0)) (full (f 1) (g 1))
    have v := sign_mul (full (f 0) (g 1)) (full (f 1) (g 0))
    rcases u with u|u <;> rcases v with v|v <;> rw [u,v] at hfg ⊢ <;> norm_num at *
  rw [ht] at d
  have dp : |D.det| = q*4 := by linarith
  rcases le_total 0 D.det with hn'|hn'
  · rw [abs_of_nonneg hn'] at dp
    refine ⟨C,full,?_,?_⟩
    · exact smul_right_injective _ qp.ne' (by dsimp only; rw [hdc,dp,mul_smul])
    · exact smul_right_injective _ qp.ne' (by dsimp only; rw [hcd,dp,mul_smul])
  · rw [abs_of_nonpos hn'] at dp
    refine ⟨-C,fun i j => by change Sign (-C i j); rcases full i j with a|a <;> norm_num [Sign,a],?_,?_⟩
    · exact smul_right_injective _ qp.ne' (by dsimp only; rw [mul_neg,smul_neg,hdc,← neg_smul,dp,mul_smul])
    · exact smul_right_injective _ qp.ne' (by dsimp only; rw [neg_mul,smul_neg,hcd,← neg_smul,dp,mul_smul])


variable {k n : ℕ}

lemma makeInv {D : Matrix (Fin k) (Fin k) ℤ} (h : Minimal D)
    (s : ∀ i j, Sign (D i j)) : Nonempty (InverseData D) := by
  have hk := minimal_size h s
  match k with
  | 0 | 1 => omega
  | k+2 => exact scaledInverse h (by omega)

lemma InverseData.adj {D : Matrix (Fin k) (Fin k) ℤ} (I : InverseData D) :
    (4:ℤ) • D.adjugate = D.det • I.C := by
  calc
    _ = (I.C * D) * D.adjugate := by rw [I.cd, smul_mul, one_mul]
    _ = _ := by rw [Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, mul_one]

lemma rowdet {D : Matrix (Fin k) (Fin k) ℤ} (I : InverseData D) (v : Fin k → ℤ) (i : Fin k) :
    4 * (D.updateRow i v).det = D.det * (v ᵥ* I.C) i := by
  rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose,
    mulVec_transpose, ← smul_eq_mul, ← Pi.smul_apply,
    ← vecMul_smul, I.adj, vecMul_smul, Pi.smul_apply, smul_eq_mul]

lemma coldet {D : Matrix (Fin k) (Fin k) ℤ} (I : InverseData D) (v : Fin k → ℤ) (i : Fin k) :
    4 * (D.updateCol i v).det = D.det * (I.C *ᵥ v) i := by
  rw [← cramer_apply, cramer_eq_adjugate_mulVec, ← smul_eq_mul, ← Pi.smul_apply,
    ← smul_mulVec, I.adj, smul_mulVec, Pi.smul_apply, smul_eq_mul]

lemma dotFour {x y u v : Fin k → ℤ}
    (hx : ∀ i, Sign (x i)) (hy : ∀ i, Sign (y i))
    (hu : ∀ i, Sign (u i)) (hv : ∀ i, Sign (v i)) :
    4 ∣ (x ⬝ᵥ u - y ⬝ᵥ u) - (x ⬝ᵥ v - y ⬝ᵥ v) := by
  simp only [dotProduct, ← sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rcases hx i with a|a <;> rcases hy i with b|b <;> rcases hu i with c|c <;>
    rcases hv i with d|d <;> rw [a,b,c,d] <;> decide

lemma rowFour {D : Matrix (Fin k) (Fin k) ℤ} (I : InverseData D)
    (s : ∀ i j, Sign (D i j)) (v : Fin k → ℤ) (hv : ∀ i, Sign (v i)) (a b : Fin k) :
    4 ∣ D a ⬝ᵥ v - D b ⬝ᵥ v := by
  have h := dotFour (s a) (s b) hv (fun j => I.signs j a)
  change 4 ∣ _ - ((D * I.C) a a - (D * I.C) b a) at h
  rw [I.dc, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul] at h
  exact (dvd_sub_left (dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _))).mp h

lemma vecFour {D : Matrix (Fin k) (Fin k) ℤ} (I : InverseData D)
    (s : ∀ i j, Sign (D i j)) (v : Fin k → ℤ) (hv : ∀ i, Sign (v i)) (a b : Fin k) :
    4 ∣ (v ᵥ* I.C) a - (v ᵥ* I.C) b := by
  have h := dotFour hv (s a) (fun j => I.signs j a) (fun j => I.signs j b)
  change 4 ∣ ((v ᵥ* I.C) a - (D * I.C) a a) - ((v ᵥ* I.C) b - (D * I.C) a b) at h
  simp only [I.dc, Matrix.smul_apply, smul_eq_mul, one_apply, if_true] at h
  split at h <;> omega

lemma dotUpdate (x v : Fin k → ℤ) (l : Fin k) (z : ℤ) :
    Function.update x l z ⬝ᵥ v = x ⬝ᵥ v + (z - x l) * v l := by
  simp only [dotProduct]
  rw [← sum_erase_add _ _ (mem_univ l), ← sum_erase_add _ (fun i => x i * v i) (mem_univ l)]
  have e : ∑ i ∈ univ.erase l, Function.update x l z i * v i =
      ∑ i ∈ univ.erase l, x i * v i := by
    exact sum_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
  rw [e,Function.update_self]
  ring

/-- Any column that can replace one of the basis columns must agree
with that column up to sign, by comparing row sums modulo four. -/
lemma duplicate {D : Matrix (Fin k) (Fin k) ℤ} (I : InverseData D)
    (s : ∀ i j, Sign (D i j)) (v : Fin k → ℤ) (hv : ∀ i, Sign (v i)) (l : Fin k)
    (J : InverseData (D.updateCol l v)) :
    ∃ t : ℤ, Sign t ∧ ∀ i, t * v i = D i l := by
  have su (i j) : Sign (D.updateCol l v i j) := by
    by_cases h : j = l <;> simp [h,hv,s]
  refine ⟨D l l * v l, sign_mul (s _ _) (hv _), fun i => ?_⟩
  let one : Fin k → ℤ := fun _ => 1
  have ho : ∀ j, Sign (one j) := fun _ => Or.inl rfl
  have a := rowFour I s one ho i l
  have b := rowFour J su one ho i l
  have eq (i) : D.updateCol l v i = Function.update (D i) l (v i) := by
    ext j; by_cases h : j = l <;> simp [h]
  rw [eq,eq l,dotUpdate,dotUpdate,show one l = 1 from rfl] at b
  rcases s l l with z|z <;> rcases hv l with y|y <;>
    rcases hv i with w|w <;> rcases s i l with u|u <;>
    rw [z,y,w,u] <;> omega

lemma uniform {A : Matrix (Fin n) (Fin n) ℤ} (te : IsTotallyEquimodular A)
    (f g g' : Fin k → Fin n)
    (h : (A.submatrix f g).det ≠ 0) (h' : (A.submatrix f g').det ≠ 0) :
    |(A.submatrix f g).det| = |(A.submatrix f g').det| := by
  obtain ⟨hf,hg⟩ := injMinor A h
  have hi : RowsLinIndep (A.submatrix f id) := rowsLinIndep_of_submatrix_det_ne_zero g h
  exact (te k f hf hi).2 g g' hg (injMinor A h').2 h h'

lemma nonzeroProduct {D : Matrix (Fin k) (Fin k) ℤ} (I : InverseData D)
    (x : Fin k → ℤ) (h : ∀ j, Sign (x j)) (j : Fin k) :
    ∃ a, (x ᵥ* I.C) a ≠ 0 := by
  by_contra! he
  have hz : x ᵥ* I.C = 0 := funext he
  have e := congrArg (fun u : Fin k → ℤ => u ᵥ* D) hz
  rw [vecMul_vecMul,I.cd,vecMul_smul,vecMul_one,zero_vecMul] at e
  have := congrFun e j
  simp at this
  rcases h j with u|u <;> omega

/-- Changing one entry of a sign row cannot preserve the absolute values
of all its nonzero replacement determinants. -/
lemma rowChange {D : Matrix (Fin k) (Fin k) ℤ} (I : InverseData D)
    (hn : D.det ≠ 0) (s : ∀ i j, Sign (D i j)) (x : Fin k → ℤ)
    (hx : ∀ j, Sign (x j)) (l : Fin k) (z : ℤ) (hz : Sign z)
    (hu : ∀ i, (D.updateRow i x).det ≠ 0 →
      (D.updateRow i (Function.update x l z)).det ≠ 0 →
      |(D.updateRow i x).det| = |(D.updateRow i (Function.update x l z)).det|) :
    z = x l := by
  by_contra hne
  let y := Function.update x l z
  have hy (j) : Sign (y j) := by by_cases h : j = l <;> simp [y,h,hx,hz]
  have diff (i) : (y ᵥ* I.C) i = (x ᵥ* I.C) i + (z - x l) * I.C l i := dotUpdate x _ l z
  have alt (i) : (x ᵥ* I.C) i = 0 ∨ (y ᵥ* I.C) i = 0 ∨ (x ᵥ* I.C) i = -(y ᵥ* I.C) i := by
    by_cases e : (x ᵥ* I.C) i = 0
    · exact .inl e
    by_cases f : (y ᵥ* I.C) i = 0
    · exact .inr (.inl f)
    have dx := rowdet I x i
    have dy := rowdet I y i
    have u := hu i (fun h => (mul_ne_zero hn e) (by rw [← dx,h,mul_zero]))
      (fun h => (mul_ne_zero hn f) (by rw [← dy,h,mul_zero]))
    change |(D.updateRow i x).det| = |(D.updateRow i y).det| at u
    have eq : |(x ᵥ* I.C) i| = |(y ᵥ* I.C) i| := by
      apply mul_left_cancel₀ (abs_ne_zero.mpr hn)
      rw [← abs_mul, ← abs_mul, ← dx, ← dy, abs_mul, abs_mul, u]
    rcases abs_eq_abs.mp eq with he|he
    · have hd := diff i
      have hnz : I.C l i ≠ 0 := by rcases I.signs l i with h|h <;> omega
      exact absurd (show (z - x l) * I.C l i = 0 by linarith) (mul_ne_zero (sub_ne_zero.mpr hne) hnz)
    exact .inr (.inr he)
  have even (i) : 2 ∣ (x ᵥ* I.C) i := by
    have h : 2 ∣ (x ᵥ* I.C) i - (D*I.C) i i := by
      simp only [vecMul,mul_apply,dotProduct,← sum_sub_distrib]
      apply Finset.dvd_sum
      intro j _
      rcases hx j with p|p <;> rcases s i j with q|q <;> rw [p,q] <;> ring_nf <;> omega
    simp [I.dc] at h
    omega
  obtain ⟨a,ha⟩ := nonzeroProduct I x hx l
  obtain ⟨b,hb⟩ := nonzeroProduct I y hy l
  have step (i) : (y ᵥ* I.C) i = (x ᵥ* I.C) i + 2 ∨ (y ᵥ* I.C) i = (x ᵥ* I.C) i - 2 := by
    rw [diff]
    rcases hz with r|r <;> rcases hx l with p|p <;> rcases I.signs l i with q|q <;>
      rw [r,p,q] <;> omega
  have h := vecFour I s x hx a b
  have e := even a
  have f := even b
  have r := step a
  have t := step b
  have u := alt a
  have v := alt b
  omega


abbrev F₂ := ZMod 2

lemma sign_cast {x : ℤ} (h : Sign x) : (x : F₂) = 1 := by
  rcases h with rfl|rfl <;> decide

lemma cast_two : (2 : F₂) = 0 := by decide

def gram {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) (i j : Fin m) : F₂ :=
  ∑ p, (B i p : F₂) * (B j p : F₂)

section Core
variable {m : ℕ} {B : Matrix (Fin m) (Fin m) ℤ}

lemma coreEquations (I : InverseData (borderedCore B)) :
    ∃ N : Matrix (Fin m) (Fin m) ℤ, (∀ i j, Sign (N i j)) ∧
      B*N = (-2:ℤ) • (1 : Matrix _ _ ℤ) ∧ N*B = (-2:ℤ) • (1 : Matrix _ _ ℤ) := by
  let N := I.C.submatrix Fin.succ Fin.succ
  refine ⟨N,fun i j => I.signs _ _,?_,?_⟩
  · ext i j
    have h := congrArg (fun M : Matrix (Fin (m+1)) (Fin (m+1)) ℤ =>
      M i.succ j.succ - M 0 j.succ) I.dc
    have e (p) : (1 - 2 * B i p) * I.C p.succ j.succ - I.C p.succ j.succ =
        -2 * (B i p * I.C p.succ j.succ) := by ring
    simp only [mul_apply,Fin.sum_univ_succ,borderedCore,of_apply,Fin.cases_zero,
      Fin.cases_succ,one_mul,add_sub_add_left_eq_sub,← sum_sub_distrib,e,← mul_sum,
      Matrix.smul_apply,smul_eq_mul,one_apply,Fin.succ_inj,
      Ne.symm (Fin.succ_ne_zero j),if_false] at h
    simp only [N,mul_apply,submatrix_apply,Matrix.smul_apply,smul_eq_mul,one_apply]
    linarith
  · ext i j
    have h := congrArg (fun M : Matrix (Fin (m+1)) (Fin (m+1)) ℤ =>
      M i.succ j.succ - M i.succ 0) I.cd
    have e (p) : I.C i.succ p.succ * (1 - 2 * B p j) - I.C i.succ p.succ =
        -2 * (I.C i.succ p.succ * B p j) := by ring
    simp only [mul_apply,Fin.sum_univ_succ,borderedCore,of_apply,Fin.cases_zero,
      Fin.cases_succ,mul_one,add_sub_add_left_eq_sub,← sum_sub_distrib,e,← mul_sum,
      Matrix.smul_apply,smul_eq_mul,one_apply,Fin.succ_inj,Fin.succ_ne_zero,if_false] at h
    simp only [N,mul_apply,submatrix_apply,Matrix.smul_apply,smul_eq_mul,one_apply]
    linarith

lemma coreParity (I : InverseData (borderedCore B)) :
    (m : F₂) + 1 = 0 ∧ (∀ i, ∑ j, (B i j : F₂) = 0) ∧ (∀ j, ∑ i, (B i j : F₂) = 0) := by
  obtain ⟨N,hs,hb,hn⟩ := coreEquations I
  have ns (i j) := sign_cast (hs i j)
  have cs (i j) := sign_cast (I.signs i j)
  refine ⟨?_,?_,?_⟩
  · have h := congrArg (fun M : Matrix (Fin (m+1)) (Fin (m+1)) ℤ => (M 0 0 : F₂)) I.dc
    simpa [mul_apply,borderedCore,cs,show (4:F₂) = 0 by decide] using h
  · intro i
    have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℤ => (M i i : F₂)) hb
    simpa [mul_apply,ns,cast_two] using h
  · intro j
    have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℤ => (M j j : F₂)) hn
    simpa [mul_apply,ns,cast_two] using h

/-- The only possible nonzero binary kernel vector is the all-ones vector.
In odd dimension it has odd weight. -/
lemma evenKernel (I : InverseData (borderedCore B)) (x : Fin m → ℤ)
    (weight : ∑ i, (x i : F₂) = 0)
    (hx : ∀ i, ∑ j, (B i j : F₂) * (x j : F₂) = 0) (a : Fin m) :
    (x a : F₂) = 0 := by
  obtain ⟨N,hs,_,hn⟩ := coreEquations I
  let y := B *ᵥ x
  have even (i) : 2 ∣ y i := by
    have : (y i : F₂) = 0 := by simpa [y,mulVec,dotProduct] using hx i
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp this
  have hy : N *ᵥ y = (-2:ℤ) • x := by
    unfold y
    rw [mulVec_mulVec,hn,smul_mulVec,one_mulVec]
  have same (b) : (x b : F₂) = (x a : F₂) := by
    have hd : 4 ∣ (N *ᵥ y) b - (N *ᵥ y) a := by
      simp only [mulVec,dotProduct,← sum_sub_distrib]
      apply Finset.dvd_sum
      intro i _
      have := even i
      rcases hs b i with h|h <;> rcases hs a i with g|g <;>
        rw [h,g] <;> simp only [neg_mul,one_mul] <;> omega
    simp only [hy,Pi.smul_apply,smul_eq_mul] at hd
    apply sub_eq_zero.mp
    rw [← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_num
    omega
  have hm : (m : F₂) = 1 := by
    have h := (coreParity I).1
    exact (show ∀ t : F₂, t + 1 = 0 → t = 1 by decide) _ h
  simpa [same,sum_const,card_univ,nsmul_eq_mul,hm] using weight

end Core


/-- An induced matching of two edges is forbidden. In particular,
nonadjacent vertices have completely joined private neighborhoods. -/
lemma pentagon_bound {m : ℕ} (hm : 6 ≤ m) (R : Fin m → Fin m → Prop)
    (sym : ∀ {x y}, R x y → R y x)
    (tri : ∀ {x y z}, R x y → R y z → ¬ R x z)
    (cross : ∀ {a b c d}, R a b → R c d → ¬ R a c → ¬ R a d → ¬ R b c → R b d)
    (many : ∀ x, ∃ y z, R x y ∧ R x z ∧ y ≠ z)
    (tw : ∀ {x y}, (∀ z, R x z ↔ R y z) → x = y) : False := by
  classical
  let N := fun x => univ.filter (R x)
  have mem {x y} : y ∈ N x ↔ R x y := by simp [N]
  have sep {x y} (ne : x ≠ y) (le : (N y).card ≤ (N x).card) :
      ∃ z, R x z ∧ ¬R y z := by
    by_contra! h
    have he : N x = N y := eq_of_subset_of_card_le (fun z hz => mem.mpr (h z (mem.mp hz))) le
    exact ne (tw fun z => by rw [← mem, ← mem, he])
  let _ : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  obtain ⟨a,_,ha⟩ := exists_min_image univ (fun x => (N x).card) univ_nonempty
  obtain ⟨b,c,ab,ac,bc⟩ := many a
  have ord : ∃ b c, R a b ∧ R a c ∧ b ≠ c ∧ (N c).card ≤ (N b).card := by
    rcases le_total (N c).card (N b).card with h|h
    · exact ⟨b,c,ab,ac,bc,h⟩
    · exact ⟨c,b,ac,ab,bc.symm,h⟩
  obtain ⟨b,c,ab,ac,bc,le⟩ := ord
  obtain ⟨d,bd,ncd⟩ := sep bc le
  have da : d ≠ a := fun h => ncd (h.symm ▸ sym ac)
  obtain ⟨e,de,nae⟩ := sep da (ha d (mem_univ d))
  have ce := cross ac de (tri ab bd) nae ncd
  -- A vertex seeing the middle of a five-cycle either is one of
  -- its two neighbors or would create a forbidden pair of edges.
  have common {a b c d e x : Fin m}
      (ab : R a b) (ac : R a c) (bd : R b d) (de : R d e) (ce : R c e)
      (xb : R x b) (xc : R x c) : x = a := by
    have one {x a : Fin m} (xb : R x b) (xc : R x c) (ab : R a b) (ac : R a c)
        (z) (xz : R x z) : R a z := by
      by_contra az
      have nzd : ¬ R z d := by
        intro zd
        exact tri (sym xc) xz (cross ac (sym zd) (tri ab bd) az (tri ce (sym de)))
      have nze : ¬ R z e := by
        intro ze
        exact tri (sym xb) xz (cross ab (sym ze) (tri ac ce) az (tri bd de))
      exact tri xc ce (cross (sym xz) de nzd nze (tri xb bd))
    exact tw fun z => ⟨one xb xc ab ac z, one ab ac xb xc z⟩
  have cover {a b c d e x : Fin m}
      (ab : R a b) (ac : R a c) (bd : R b d) (de : R d e) (ce : R c e)
      (xa : R x a) : x = d ∨ x = e ∨ x = b ∨ x = c := by
    by_cases xd : R x d
    · exact .inr (.inr (.inl (common (sym ab) bd ac ce de xa xd)))
    by_cases xe : R x e
    · exact .inr (.inr (.inr (common (sym ac) ce ab bd (sym de) xa xe)))
    exact (tri ac ce (cross xa de xd xe (tri ab bd))).elim
  let S : Finset (Fin m) := {a,b,c,d,e}
  have all (x : Fin m) : x ∈ S := by
    have seen (y : Fin m) (h : R y a ∨ R y b ∨ R y c ∨ R y d ∨ R y e) : y ∈ S := by
      simp only [S,mem_insert,mem_singleton]
      rcases h with h|h|h|h|h
      · have := cover ab ac bd de ce h; tauto
      · have := cover (sym ab) bd ac ce de h; tauto
      · have := cover (sym ac) ce ab bd (sym de) h; tauto
      · have := cover (sym bd) de (sym ab) ac (sym ce) h; tauto
      · have := cover (sym ce) (sym de) (sym ac) ab (sym bd) h; tauto
    by_cases h : R x a ∨ R x b ∨ R x c ∨ R x d ∨ R x e
    · exact seen x h
    push Not at h
    obtain ⟨y,_,xy,_⟩ := many x
    have yi := seen y (.inl (cross xy (sym ab) h.2.1 h.1 (by
      intro yb
      have yy := seen y (.inr (.inl yb))
      simp only [S,mem_insert,mem_singleton] at yy
      rcases yy with rfl|rfl|rfl|rfl|rfl <;> tauto)))
    simp only [S,mem_insert,mem_singleton] at yi
    rcases yi with rfl|rfl|rfl|rfl|rfl <;> tauto
  have hcard : m ≤ S.card := by simpa using card_le_card (show univ ⊆ S from fun x _ => all x)
  have h5 : S.card ≤ 5 := by
    unfold S
    exact (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
      (Nat.succ_le_succ ((card_insert_le ..).trans
        (Nat.succ_le_succ ((card_insert_le ..).trans (by simp)))))))
  omega


/-- Compatibility of two overlapping bases, tested after one row is exchanged. -/
lemma extendColumn {k n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (te : IsTotallyEquimodular A) (s : ∀ i j, Sign (A i j))
    (f g : Fin k → Fin n) (l : Fin k) (r : Fin n)
    (hd : (A.submatrix f g).det ≠ 0) (I : InverseData (A.submatrix f g))
    {t : ℤ} (st : Sign t) (ht : ∀ i, t * A (f i) r = A (f i) (g l)) (j : Fin n) :
    t * A j r = A j (g l) := by
  let x := fun p => A j (g p)
  let y := Function.update x l (t * A j r)
  let D := A.submatrix f g
  apply rowChange I hd (fun i p => s _ _) x (fun p => s _ _) l _ (sign_mul st (s j r))
  intro i hx hy
  let F := Function.update f i j
  let G := Function.update g l r
  let M := A.submatrix F G
  have e : A.submatrix F g = D.updateRow i x := by
    ext a b
    by_cases u : a = i <;> simp [D,F,x,u]
  have e' : M.updateCol l (t • fun a => M a l) = D.updateRow i y := by
    ext a b
    by_cases u : a = i <;> by_cases v : b = l <;>
      simp [M,D,F,G,y,x,u,v,ht]
  have em : M.updateCol l (fun a => M a l) = M := by
    ext a b
    by_cases u : b = l <;> simp [u]
  have eq : (D.updateRow i y).det = t * M.det := by
    rw [← e', det_updateCol_smul, em]
  have hn : M.det ≠ 0 := by
    intro h
    apply hy
    rw [eq,h,mul_zero]
  have h := uniform te F g G (by rw [e]; exact hx) hn
  rw [e] at h
  change |(D.updateRow i x).det| = |(D.updateRow i y).det|
  rw [eq,abs_mul,show |t| = 1 by rcases st with h|h <;> simp [h],one_mul]
  exact h

lemma properSmall {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (te : IsTotallyEquimodular A) (s : ∀ i j, Sign (A i j))
    (row : Fin n) (hr : ∀ j, A row j = 1) (hn : A.det ≠ 0) :
    ∀ k < n, ∀ f g : Fin k → Fin n, Small (A.submatrix f g) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk f g
    by_contra bad
    have minimal (p : Fin k → Fin n) (b : ¬Small (A.submatrix f p)) :
        Minimal (A.submatrix f p) :=
      ⟨b,fun l hl u v => ih l hl (lt_trans hl hk) (f ∘ u) (p ∘ v)⟩
    let D := A.submatrix f g
    have sd : ∀ i j, Sign (D i j) := fun i j => s _ _
    have hd : D.det ≠ 0 := fun h => bad (.inl h)
    obtain ⟨I⟩ := makeInv (minimal g bad) sd
    obtain ⟨r,hrg⟩ : ∃ r, ∀ i, g i ≠ r := by
      by_contra! hg
      have := Fintype.card_le_of_surjective g hg
      simp at this
      omega
    let v := fun i => A (f i) r
    have sv : ∀ i, Sign (v i) := fun i => s _ _
    obtain ⟨l,hl⟩ : ∃ l, (I.C *ᵥ v) l ≠ 0 := by
      by_contra! h
      have e : I.C *ᵥ v = 0 := funext h
      have q := congrArg (fun w : Fin k → ℤ => D *ᵥ w) e
      rw [mulVec_mulVec, I.dc, smul_mulVec, one_mulVec, mulVec_zero] at q
      have h3 := minimal_size (minimal g bad) sd
      let a : Fin k := ⟨0,by omega⟩
      have := congrFun q a
      simp at this
      rcases sv a with h|h <;> omega
    let G := Function.update g l r
    have eu : A.submatrix f G = D.updateCol l v := by
      ext i j
      by_cases h : j = l <;> simp [D,G,v,h]
    have hu : (A.submatrix f G).det ≠ 0 := by
      intro h
      rw [eu] at h
      exact mul_ne_zero hd hl (by rw [← coldet I v l,h,mul_zero])
    have eq := uniform te f g G hd hu
    have bu : ¬ Small (A.submatrix f G) := fun e =>
      bad (.inr (eq.trans (e.resolve_left hu)))
    obtain ⟨J⟩ := makeInv (minimal G bu) (fun i j => s _ _)
    rw [eu] at J
    obtain ⟨t,st,ht⟩ := duplicate I sd v sv l J
    have he := extendColumn te s f g l r hd I st ht
    have et := he row
    rw [hr,hr,mul_one] at et
    subst t
    exact hn (det_zero_of_column_eq (hrg l) (by
      intro j
      exact (show A j r = A j (g l) by simpa using he j).symm))


/-- Over the two-element field, the triple moment determines which
four of the eight column patterns have odd multiplicity. -/
lemma patterns {n : ℕ} (x y z : Fin n → ZMod 2)
    (hn : (n : ZMod 2) = 0)
    (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0) (hz : ∑ i, z i = 0)
    (hxy : ∑ i, x i * y i = 1) (hxz : ∑ i, x i * z i = 1)
    (hyz : ∑ i, y i * z i = 1) :
    ∃ t : ZMod 2, ∃ p q r s : Fin n,
      (x p = t ∧ y p = t ∧ z p = t) ∧
      (x q = t ∧ y q = t+1 ∧ z q = t+1) ∧
      (x r = t+1 ∧ y r = t ∧ z r = t+1) ∧
      (x s = t+1 ∧ y s = t+1 ∧ z s = t) := by
  let t := ∑ i, x i * y i * z i
  have get (a b c : ZMod 2) (e : t + (c+1) + (b+1) + (a+1) = 1) :
      ∃ i, x i = a ∧ y i = b ∧ z i = c := by
    let u := a+1
    let v := b+1
    let w := c+1
    have h : ∑ i, (x i + u)*(y i + v)*(z i + w) = 1 := by
      have expand (i) : (x i + u)*(y i + v)*(z i + w) =
          x i*y i*z i + w*(x i*y i) + v*(x i*z i) + u*(y i*z i) +
          (v*w)*x i + (u*w)*y i + (u*v)*z i + u*v*w := by ring
      simp only [expand,sum_add_distrib,← mul_sum,hxy,hxz,hyz,hx,hy,hz,sum_const,
        card_univ,Fintype.card_fin,nsmul_eq_mul,hn,zero_mul,mul_one,mul_zero,add_zero]
      exact e
    by_contra! hno
    have bit (d f : ZMod 2) : d ≠ f → d + (f+1) = 0 := by
      exact (show ∀ d f : ZMod 2, d ≠ f → d + (f+1) = 0 by decide) d f
    have eq (i) : (x i + u)*(y i + v)*(z i + w) = 0 := by
      by_cases a' : x i = a
      · by_cases b' : y i = b
        · rw [show z i + w = 0 from bit _ _ (hno i a' b'),mul_zero]
        rw [show y i + v = 0 from bit _ _ b',mul_zero,zero_mul]
      rw [show x i + u = 0 from bit _ _ a',zero_mul,zero_mul]
    simp [eq] at h
  obtain ⟨p,hp⟩ := get t t t ((show ∀ a : ZMod 2, a+(a+1)+(a+1)+(a+1)=1 by decide) t)
  obtain ⟨q,hq⟩ := get t (t+1) (t+1)
    ((show ∀ a : ZMod 2, a+(a+1+1)+(a+1+1)+(a+1)=1 by decide) t)
  obtain ⟨r,hr⟩ := get (t+1) t (t+1)
    ((show ∀ a : ZMod 2, a+(a+1+1)+(a+1)+(a+1+1)=1 by decide) t)
  obtain ⟨s,hs⟩ := get (t+1) (t+1) t
    ((show ∀ a : ZMod 2, a+(a+1)+(a+1+1)+(a+1+1)=1 by decide) t)
  exact ⟨t,p,q,r,s,hp,hq,hr,hs⟩

def flip (t : ZMod 2) : ℤ := if t = 0 then 1 else -1

lemma flip_next (t : ZMod 2) : flip (t+1) = -flip t := by
  exact (show ∀ a, flip (a+1) = -flip a by decide) t

lemma flip_sign (t : ZMod 2) : Sign (flip t) := by
  unfold flip
  split <;> simp [Sign]

lemma flip_add (t u : ZMod 2) : flip (t+u) * flip t = flip u := by
  exact (show ∀ a b, flip (a+b) * flip a = flip b by decide) t u

lemma sign_abs {z : ℤ} (h : Sign z) : |z| = 1 := by
  rcases h with rfl|rfl <;> decide

lemma abs_four (a b c d e : ℤ) (ha : Sign a) (hb : Sign b)
    (hc : Sign c) (hd : Sign d) (he : Sign e) :
    |(!![a,b,c,d; e*a,e*b,-e*c,-e*d; e*a,-e*b,e*c,-e*d; e*a,-e*b,-e*c,e*d] :
      Matrix (Fin 4) (Fin 4) ℤ).det| = 16 := by
  have h : (!![a,b,c,d; e*a,e*b,-e*c,-e*d; e*a,-e*b,e*c,-e*d; e*a,-e*b,-e*c,e*d] :
      Matrix (Fin 4) (Fin 4) ℤ).det = -16 * a*b*c*d*e*e*e := by
    rw [det_succ_row_zero]
    simp [Fin.sum_univ_succ,det_fin_three,Fin.succAbove]
    ring
  rw [h]
  simp only [abs_mul,sign_abs ha,sign_abs hb,sign_abs hc,sign_abs hd,sign_abs he]
  norm_num


/-- If three differences with a fixed base row have pairwise odd intersections,
there is a Hadamard submatrix of order four, up to row and column signs. -/
lemma forbidden {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (X : Fin n → Fin n → ZMod 2)
    (hs : ∀ i j, A i j = flip (X i j))
    (sm : ∀ f g : Fin 4 → Fin n, Small (A.submatrix f g))
    (hn : (n : ZMod 2) = 0) (he : ∀ i, ∑ j, X i j = 0) (a b c d : Fin n)
    (bc : ∑ j, (X a j + X b j) * (X a j + X c j) = 1)
    (bd : ∑ j, (X a j + X b j) * (X a j + X d j) = 1)
    (cd : ∑ j, (X a j + X c j) * (X a j + X d j) = 1) : False := by
  let x := fun j => X a j + X b j
  let y := fun j => X a j + X c j
  let z := fun j => X a j + X d j
  obtain ⟨t,p,q,r,s,hp,hq,hr,hu⟩ := patterns x y z hn
    (by simp [x,sum_add_distrib,he]) (by simp [y,sum_add_distrib,he])
    (by simp [z,sum_add_distrib,he]) bc bd cd
  have eb (j) : A b j = flip (x j) * A a j := by rw [hs,hs]; exact (flip_add _ _).symm
  have ec (j) : A c j = flip (y j) * A a j := by rw [hs,hs]; exact (flip_add _ _).symm
  have ed (j) : A d j = flip (z j) * A a j := by rw [hs,hs]; exact (flip_add _ _).symm
  let u := A a p
  let v := A a q
  let w := A a r
  let l := A a s
  let e := flip t
  have eq : A.submatrix ![a,b,c,d] ![p,q,r,s] =
      !![u,v,w,l; e*u,e*v,-e*w,-e*l; e*u,-e*v,e*w,-e*l; e*u,-e*v,-e*w,e*l] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [u,v,w,l,e,eb,ec,ed,hp.1,hp.2.1,hp.2.2,hq.1,hq.2.1,hq.2.2,
        hr.1,hr.2.1,hr.2.2,hu.1,hu.2.1,hu.2.2,flip_next]
  have sa (j) : Sign (A a j) := by rw [hs]; exact flip_sign _
  have det := abs_four u v w l e (sa _) (sa _) (sa _) (sa _) (flip_sign _)
  have bad := sm ![a,b,c,d] ![p,q,r,s]
  unfold Small at bad
  rw [eq] at bad
  rcases bad with bad|bad
  · rw [bad,abs_zero] at det
    contradiction
  · rw [det] at bad
    norm_num at bad


section Neighbors
variable {m : ℕ} {B : Matrix (Fin m) (Fin m) ℤ}

lemma gram_sym (B : Matrix (Fin m) (Fin m) ℤ) (i j : Fin m) :
    gram B i j = gram B j i := by simp [gram,mul_comm]

lemma not_one {a : F₂} (h : a ≠ 1) : a = 0 :=
  (show ∀ t : F₂, t ≠ 1 → t = 0 by decide) a h

lemma bit_eq {x y : ℤ} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (h : (x : F₂) = (y : F₂)) : x = y := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp_all

lemma twins (I : InverseData (borderedCore B)) (sb : ∀ i j, B i j = 0 ∨ B i j = 1)
    (hn : B.det ≠ 0) {i j : Fin m} (h : ∀ z, gram B i z = 1 ↔ gram B j z = 1) :
    i = j := by
  have hb := (coreParity I).2.1
  have e (z) : gram B z i = gram B z j := by
    rw [gram_sym B z i,gram_sym B z j]
    by_cases q : gram B i z = 1
    · exact q.trans ((h z).mp q).symm
    rw [not_one q,not_one (mt (h z).mpr q)]
  have eq (p) : (B i p : F₂) = (B j p : F₂) := by
    have u := evenKernel I (fun a => B i a - B j a)
      (by simp [sum_sub_distrib,hb])
      (fun a => by simpa [mul_sub,sum_sub_distrib,gram] using sub_eq_zero.mpr (e a)) p
    simpa [sub_eq_zero] using u
  by_contra hne
  exact hn (det_zero_of_row_eq hne (funext fun p => bit_eq (sb _ _) (sb _ _) (eq p)))

lemma neighbors (I : InverseData (borderedCore B)) (sb : ∀ i j, B i j = 0 ∨ B i j = 1)
    (i : Fin m) : ∃ j k, gram B i j = 1 ∧ gram B i k = 1 ∧ j ≠ k := by
  have hb := (coreParity I).2
  obtain ⟨j,hj⟩ : ∃ j, gram B i j = 1 := by
    by_contra! h
    have hz (p) : B i p = 0 := by
      apply bit_eq (sb _ _) (Or.inl rfl)
      rw [Int.cast_zero]
      exact evenKernel I (B i) (hb.1 i) (fun a => gram_sym B a i |>.trans (not_one (h a))) p
    obtain ⟨N,_,he,_⟩ := coreEquations I
    have heq := congrArg (fun M : Matrix (Fin m) (Fin m) ℤ => M i i) he
    simp [mul_apply,hz] at heq
  have ev : ∑ k, gram B i k = 0 := by
    unfold gram
    rw [sum_comm]
    simp [← mul_sum,hb.2]
  by_contra! no
  have e : ∑ k, gram B i k = gram B i j :=
    sum_eq_single j (fun k _ hne => not_one fun hk => hne (no j k hj hk).symm)
      (by simp)
  exact zero_ne_one (ev.symm.trans (e.trans hj))

end Neighbors


def bits {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) (i j : Fin (m+1)) : F₂ :=
  Fin.cases 0 (fun a => Fin.cases 0 (fun b => (B a b : F₂)) j) i

lemma coreSign {m : ℕ} {B : Matrix (Fin m) (Fin m) ℤ}
    (sb : ∀ i j, B i j = 0 ∨ B i j = 1) (i j : Fin (m+1)) :
    borderedCore B i j = flip (bits B i j) := by
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      change 1-2*B i j = flip (B i j : F₂)
      rcases sb i j with h|h <;> rw [h] <;> decide

lemma obstruction {m : ℕ} (hm : 6 ≤ m) {B : Matrix (Fin m) (Fin m) ℤ}
    (sb : ∀ i j, B i j = 0 ∨ B i j = 1) (hn : B.det ≠ 0)
    (I : InverseData (borderedCore B))
    (sm : ∀ f g : Fin 4 → Fin (m+1), Small ((borderedCore B).submatrix f g)) : False := by
  obtain ⟨odd,rows,_⟩ := coreParity I
  have even (i) : ∑ j, bits B i j = 0 := by
    cases i using Fin.cases with
    | zero => simp [bits]
    | succ i => simp [bits,Fin.sum_univ_succ,rows]
  have no := forbidden _ _ (coreSign sb) sm (by simpa using odd) even
  have atZero (b c : Fin m) :
      ∑ j, (bits B 0 j + bits B b.succ j) * (bits B 0 j + bits B c.succ j) =
        gram B b c := by simp [bits,Fin.sum_univ_succ,gram]
  have atRow (a b c : Fin m) :
      ∑ j, (bits B a.succ j + bits B b.succ j) * (bits B a.succ j + bits B c.succ j) =
        gram B a c + gram B b a + gram B b c := by
    have exp (p : Fin m) :
        ((B a p : F₂) + B b p) * ((B a p : F₂) + B c p) =
        (B a p : F₂) + (B a p : F₂)*B c p + (B b p : F₂)*B a p + (B b p : F₂)*B c p := by
      have sq : ∀ t : F₂, t*t=t := by decide
      rw [add_mul,mul_add,mul_add,sq,← add_assoc]
    rw [Fin.sum_univ_succ]
    simp [bits,exp,sum_add_distrib,rows,gram]
  apply pentagon_bound hm (fun i j => gram B i j = 1) _ _ _ (neighbors I sb) (twins I sb hn)
  · intro i j h
    exact (gram_sym B j i).trans h
  · intro i j k ij jk ik
    exact no 0 i.succ j.succ k.succ ((atZero i j).trans ij)
      ((atZero i k).trans ik) ((atZero j k).trans jk)
  · intro a b c d ab cd ac ad bc
    by_contra bd
    apply no a.succ b.succ c.succ d.succ
    · rw [atRow,not_one ac,gram_sym B b a,ab,not_one bc,zero_add,add_zero]
    · rw [atRow,not_one ad,gram_sym B b a,ab,not_one bd,zero_add,add_zero]
    · rw [atRow,not_one ad,gram_sym B c a,not_one ac,cd,zero_add,zero_add]

end Thick

open Thick

theorem OMA.solution : OMA.R_arxiv_2504_05930_R1.H2 := by
  intro m hm B sb hd te
  change IsTEInterlace (borderedCore B) at te
  have hn : B.det ≠ 0 := by intro h; simp [h] at hd
  have det : |(borderedCore B).det| = 2^m * 2 := by
    rw [det_borderedCore,abs_mul,abs_pow,hd,abs_neg,abs_of_pos (by decide : (0:ℤ) < 2)]
  have pos : 0 < (2:ℤ)^m := by positivity
  have nz : (borderedCore B).det ≠ 0 := by
    intro h
    rw [h,abs_zero] at det
    linarith
  have s (i j) : Thick.Sign (borderedCore B i j) := by
    rw [coreSign sb]
    exact flip_sign _
  have small := properSmall (borderedCore B) te.1.2.2 s 0 (fun _ => rfl) nz
  have bad : ¬ Small (borderedCore B) := by
    intro h
    have e := h.resolve_left nz
    rw [det,Nat.add_sub_cancel] at e
    linarith
  obtain ⟨I⟩ := makeInv ⟨bad,small⟩ s
  exact obstruction hm sb hn I (small 4 (by omega))

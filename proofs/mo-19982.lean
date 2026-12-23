import OMAStatements.S_mo_19982

/-!
# Proof for MO 19982 (Effective Upper Bound on the Greatest Prime of Bad Reduction)

We prove both parts of `OMA.S_mo_19982.main`:
1. Given a degree-`d` homogeneous polynomial `F ∈ ℤ[X, Y, Z]` whose Jacobian ideal
   `(∂₀ F, ∂₁ F, ∂₂ F)` contains all degree-`D` homogeneous polynomials over `ℚ`, we form the
   integer Macaulay matrix `M_int` of degree-`D` multiples `m · ∂_v F`, build its rational right
   inverse `R_mat` from the Nullstellensatz representations, extract a nonsingular square minor
   `M` (`Δ := M.det ≠ 0`) via the Cauchy-Binet expansion of `det (M_int * R_mat) = 1`, show that
   any singular point `x ∈ K³ \ {0}` in characteristic `p` yields a nonzero left kernel vector of
   `M mod p` (hence `p ∣ Δ`), and bound `|Δ|` by `(d · ‖F‖₁)^C(D + 2, 2)` via column ℓ₁-norms.
2. For any nonsingular square integer matrix `M` and `p ∣ det M`, we prove
   `p ≤ |det M| ≤ ∑_σ ∏_i |M_{σ(i), i}| ≤ ∏_i ∑_j |M_{j, i}|`.
-/

namespace OMA.P_mo_19982

section MatrixBounds

private lemma det_natAbs_le_leibniz {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) :
    M.det.natAbs ≤ ∑ σ : Equiv.Perm ι, ∏ i : ι, (M (σ i) i).natAbs := by
  rw [Matrix.det_apply]
  have h1 : (∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ i : ι, M (σ i) i).natAbs ≤
      ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ • ∏ i : ι, M (σ i) i).natAbs := by
    classical
    induction (Finset.univ : Finset (Equiv.Perm ι)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
  refine h1.trans (Finset.sum_le_sum fun σ _ => ?_)
  have hprod : ∀ (s : Finset ι) (f : ι → ℤ), (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul, hprod]
  · rw [h, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul, Int.natAbs_neg, hprod]

private lemma leibniz_le_prod_col_l1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) :
    (∑ σ : Equiv.Perm ι, ∏ i : ι, (M (σ i) i).natAbs) ≤
      ∏ i : ι, ∑ j : ι, (M j i).natAbs := by
  rw [Fintype.prod_sum]
  classical
  have hinj : Function.Injective (fun σ : Equiv.Perm ι => (σ : ι → ι)) :=
    Equiv.coe_fn_injective
  rw [← Finset.sum_image (f := fun f : ι → ι => ∏ i : ι, (M (f i) i).natAbs)
      (g := fun σ : Equiv.Perm ι => (σ : ι → ι)) (by intro a _ b _ h; exact hinj h)]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private lemma exists_nonzero_minor_of_mul_eq_one
    {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    {R : Type*} [CommRing R] [Nontrivial R]
    (A : Matrix ι J R) (B : Matrix J ι R) (hAB : A * B = 1) :
    ∃ f : ι → J, (Matrix.of fun r c => A r (f c)).det ≠ 0 := by
  classical
  have hdet1 : (A * B).det = 1 := by rw [hAB, Matrix.det_one]
  have hexp : (A * B).det =
      ∑ f : ι → J, (Matrix.of fun r c => A r (f c)).det * ∏ i : ι, B (f i) i := by
    rw [Matrix.det_apply]
    have hstep1 : ∀ σ : Equiv.Perm ι,
        ∏ i : ι, (A * B) (σ i) i =
          ∑ f : ι → J, (∏ i : ι, A (σ i) (f i)) * ∏ i : ι, B (f i) i := by
      intro σ
      simp only [Matrix.mul_apply]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib]
    simp_rw [hstep1, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.det_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Matrix.of_apply, smul_mul_assoc]
  rw [hexp] at hdet1
  have hne : ∑ f : ι → J, (Matrix.of fun r c => A r (f c)).det * ∏ i : ι, B (f i) i ≠ 0 := by
    rw [hdet1]; exact one_ne_zero
  obtain ⟨f, _, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨f, left_ne_zero_of_mul hf⟩

end MatrixBounds

section Monomials

private abbrev Tri (k : ℕ) :=
  { t : Fin (k + 1) × Fin (k + 1) × Fin (k + 1) // t.1.val + t.2.1.val + t.2.2.val = k }

private noncomputable def mon {k : ℕ} (t : Tri k) : Fin 3 →₀ ℕ :=
  Finsupp.single (0 : Fin 3) t.1.1.val +
    Finsupp.single (1 : Fin 3) t.1.2.1.val +
    Finsupp.single (2 : Fin 3) t.1.2.2.val

private lemma mon_apply_0 {k : ℕ} (t : Tri k) : mon t 0 = t.1.1.val := by
  simp [mon]

private lemma mon_apply_1 {k : ℕ} (t : Tri k) : mon t 1 = t.1.2.1.val := by
  simp [mon]

private lemma mon_apply_2 {k : ℕ} (t : Tri k) : mon t 2 = t.1.2.2.val := by
  simp [mon]

private lemma mon_sum {k : ℕ} (t : Tri k) : mon t 0 + mon t 1 + mon t 2 = k := by
  rw [mon_apply_0, mon_apply_1, mon_apply_2]
  exact t.2

private lemma mon_injective {k : ℕ} : Function.Injective (@mon k) := by
  intro t₁ t₂ h
  apply Subtype.ext
  have h0 : t₁.1.1.val = t₂.1.1.val := by simpa [mon_apply_0] using congrArg (fun f => f 0) h
  have h1 : t₁.1.2.1.val = t₂.1.2.1.val := by simpa [mon_apply_1] using congrArg (fun f => f 1) h
  have h2 : t₁.1.2.2.val = t₂.1.2.2.val := by simpa [mon_apply_2] using congrArg (fun f => f 2) h
  exact Prod.ext (Fin.ext h0) (Prod.ext (Fin.ext h1) (Fin.ext h2))

private lemma exists_tri_of_sum {k : ℕ} {m : Fin 3 →₀ ℕ} (hm : m 0 + m 1 + m 2 = k) :
    ∃ t : Tri k, mon t = m := by
  have h0 : m 0 < k + 1 := by omega
  have h1 : m 1 < k + 1 := by omega
  have h2 : m 2 < k + 1 := by omega
  refine ⟨⟨(⟨m 0, h0⟩, ⟨m 1, h1⟩, ⟨m 2, h2⟩), hm⟩, ?_⟩
  ext v
  fin_cases v
  · exact mon_apply_0 _
  · exact mon_apply_1 _
  · exact mon_apply_2 _

private lemma card_tri (k : ℕ) : Fintype.card (Tri k) = (k + 2).choose 2 := by
  let e : Tri k ≃ Σ a : Fin (k + 1), Fin (k + 1 - a.val) :=
    { toFun := fun t => ⟨t.1.1, ⟨t.1.2.1.val, by have := t.2; omega⟩⟩
      invFun := fun p =>
        ⟨(p.1, ⟨p.2.val, by omega⟩, ⟨k - p.1.val - p.2.val, by omega⟩), by
          have hp := p.2.isLt
          dsimp
          omega⟩
      left_inv := fun t => by
        apply Subtype.ext
        have ht := t.2
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · exact Fin.ext rfl
          · exact Fin.ext (by dsimp; omega)
      right_inv := fun p => by
        cases p with
        | mk a b => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsum : ∀ n : ℕ, ∑ a : Fin (n + 1), (n + 1 - a.val) = (n + 2).choose 2 := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
      rw [ih]
      have hch : (n + 1 + 2).choose 2 = (n + 2).choose 2 + (n + 2).choose 1 := by
        rw [Nat.choose_succ_succ, add_comm]
      rw [hch, Nat.choose_one_right]
      omega
  exact hsum k

end Monomials

section PDerivL1

private lemma pderiv_support_degree {d : ℕ} {F : MvPolynomial (Fin 3) ℤ}
    (hF : ∀ m ∈ F.support, m 0 + m 1 + m 2 = d) (v : Fin 3)
    {m : Fin 3 →₀ ℕ} (hm : m ∈ (MvPolynomial.pderiv v F).support) :
    m + Finsupp.single v 1 ∈ F.support ∧ m 0 + m 1 + m 2 + 1 = d := by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hne : F.coeff (m + Finsupp.single v 1) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hm
    exact hm rfl
  have hmem : m + Finsupp.single v 1 ∈ F.support := MvPolynomial.mem_support_iff.mpr hne
  have hdeg := hF _ hmem
  have hsum : (m + Finsupp.single v 1 : Fin 3 →₀ ℕ) 0 +
      (m + Finsupp.single v 1 : Fin 3 →₀ ℕ) 1 +
      (m + Finsupp.single v 1 : Fin 3 →₀ ℕ) 2 = m 0 + m 1 + m 2 + 1 := by
    fin_cases v <;> simp <;> omega
  exact ⟨hmem, by omega⟩

private lemma pderiv_l1_le {d : ℕ} {F : MvPolynomial (Fin 3) ℤ}
    (hF : ∀ m ∈ F.support, m 0 + m 1 + m 2 = d) (v : Fin 3) :
    ∑ m ∈ (MvPolynomial.pderiv v F).support, ((MvPolynomial.pderiv v F).coeff m).natAbs ≤
      d * ∑ m ∈ F.support, (F.coeff m).natAbs := by
  rw [Finset.mul_sum]
  have h1 : ∑ m ∈ (MvPolynomial.pderiv v F).support, ((MvPolynomial.pderiv v F).coeff m).natAbs ≤
      ∑ m ∈ (MvPolynomial.pderiv v F).support, d * (F.coeff (m + Finsupp.single v 1)).natAbs := by
    refine Finset.sum_le_sum fun m hm => ?_
    obtain ⟨_, hdeg⟩ := pderiv_support_degree hF v hm
    rw [MvPolynomial.coeff_pderiv, Int.natAbs_mul]
    have hcast : ((m v : ℤ) + 1).natAbs = m v + 1 := by
      rw [← Nat.cast_one, ← Nat.cast_add, Int.natAbs_natCast]
    rw [hcast, mul_comm]
    have hle : m v + 1 ≤ d := by
      fin_cases v <;> dsimp <;> omega
    exact Nat.mul_le_mul_right _ hle
  refine h1.trans ?_
  have hinj : Function.Injective (fun m : Fin 3 →₀ ℕ => m + Finsupp.single v 1) :=
    add_left_injective (Finsupp.single v 1)
  have hsub : (MvPolynomial.pderiv v F).support.image (fun m => m + Finsupp.single v 1) ⊆
      F.support := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
    exact (pderiv_support_degree hF v hm).1
  rw [← Finset.sum_image (f := fun x => d * (F.coeff x).natAbs)
      (g := fun m => m + Finsupp.single v 1) (by intro a _ b _ h; exact hinj h)]
  exact Finset.sum_le_sum_of_subset hsub

private lemma monomial_mul_coeff_l1 {c : Fin 3 →₀ ℕ} (P : MvPolynomial (Fin 3) ℤ) (k : ℕ) :
    ∑ r : Tri k, ((MvPolynomial.monomial c 1 * P).coeff (mon r)).natAbs ≤
      ∑ m ∈ P.support, (P.coeff m).natAbs := by
  classical
  let s : Finset (Fin 3 →₀ ℕ) :=
    (Finset.univ : Finset (Tri k)).image mon
  have h1 : ∑ r : Tri k, ((MvPolynomial.monomial c 1 * P).coeff (mon r)).natAbs =
      ∑ x ∈ s, ((MvPolynomial.monomial c 1 * P).coeff x).natAbs := by
    rw [Finset.sum_image (by intro a _ b _ h; exact mon_injective h)]
  rw [h1]
  have h2 : ∑ x ∈ s, ((MvPolynomial.monomial c 1 * P).coeff x).natAbs ≤
      ∑ x ∈ (MvPolynomial.monomial c 1 * P).support,
        ((MvPolynomial.monomial c 1 * P).coeff x).natAbs := by
    have hsplit : ∑ x ∈ s, ((MvPolynomial.monomial c 1 * P).coeff x).natAbs =
        ∑ x ∈ s ∩ (MvPolynomial.monomial c 1 * P).support,
          ((MvPolynomial.monomial c 1 * P).coeff x).natAbs := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left ?_
      intro x hxs hxnot
      have hnot : x ∉ (MvPolynomial.monomial c 1 * P).support := fun h =>
        hxnot (Finset.mem_inter.mpr ⟨hxs, h⟩)
      rw [MvPolynomial.notMem_support_iff.mp hnot]
      rfl
    rw [hsplit]
    exact Finset.sum_le_sum_of_subset Finset.inter_subset_right
  refine h2.trans ?_
  have hcoeff : ∀ m : Fin 3 →₀ ℕ,
      (MvPolynomial.monomial c 1 * P).coeff (c + m) = P.coeff m := by
    intro m
    rw [MvPolynomial.coeff_monomial_mul, one_mul]
  have hsub : (MvPolynomial.monomial c 1 * P).support ⊆ P.support.image (fun m => c + m) := by
    intro x hx
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial_mul'] at hx
    split_ifs at hx with hle
    · rw [one_mul] at hx
      refine Finset.mem_image.mpr ⟨x - c, MvPolynomial.mem_support_iff.mpr hx, ?_⟩
      exact add_tsub_cancel_of_le hle
    · exact (hx rfl).elim
  calc
    ∑ x ∈ (MvPolynomial.monomial c 1 * P).support,
        ((MvPolynomial.monomial c 1 * P).coeff x).natAbs
        ≤ ∑ x ∈ P.support.image (fun m => c + m),
          ((MvPolynomial.monomial c 1 * P).coeff x).natAbs :=
      Finset.sum_le_sum_of_subset hsub
    _ = ∑ m ∈ P.support, ((MvPolynomial.monomial c 1 * P).coeff (c + m)).natAbs := by
      rw [Finset.sum_image (by intro a _ b _ h; exact add_right_injective c h)]
    _ = ∑ m ∈ P.support, (P.coeff m).natAbs := by
      refine Finset.sum_congr rfl fun m _ => by rw [hcoeff]

end PDerivL1

section EvalHomogeneous

private lemma eval_homogeneous_eq_sum {K : Type*} [CommRing K] {D : ℕ}
    (Q : MvPolynomial (Fin 3) ℤ) (hQ : ∀ m ∈ Q.support, m 0 + m 1 + m 2 = D) (x : Fin 3 → K) :
    MvPolynomial.eval x (Q.map (Int.castRingHom K)) =
      ∑ r : Tri D, (x 0 ^ r.1.1.val * x 1 ^ r.1.2.1.val * x 2 ^ r.1.2.2.val) *
        ((Q.coeff (mon r) : ℤ) : K) := by
  classical
  rw [MvPolynomial.eval_eq']
  have hmap_supp : (Q.map (Int.castRingHom K)).support ⊆ Q.support :=
    MvPolynomial.support_map_subset (Int.castRingHom K) Q
  have h1 : ∑ d ∈ (Q.map (Int.castRingHom K)).support,
        (Q.map (Int.castRingHom K)).coeff d * ∏ i : Fin 3, x i ^ d i =
      ∑ d ∈ Q.support, ((Q.coeff d : ℤ) : K) * ∏ i : Fin 3, x i ^ d i := by
    have hcoeff_eq : ∀ d, (Q.map (Int.castRingHom K)).coeff d = ((Q.coeff d : ℤ) : K) := fun d =>
      MvPolynomial.coeff_map (Int.castRingHom K) Q d
    simp_rw [hcoeff_eq]
    refine Finset.sum_subset hmap_supp ?_
    intro d _ hdnot
    have h0 : ((Q.coeff d : ℤ) : K) = 0 := by
      have := MvPolynomial.notMem_support_iff.mp hdnot
      rwa [MvPolynomial.coeff_map] at this
    rw [h0, zero_mul]
  rw [h1]
  have hsub : Q.support ⊆ (Finset.univ : Finset (Tri D)).image mon := by
    intro m hm
    obtain ⟨t, rfl⟩ := exists_tri_of_sum (hQ m hm)
    exact Finset.mem_image_of_mem mon (Finset.mem_univ t)
  have h2 : ∑ d ∈ Q.support, ((Q.coeff d : ℤ) : K) * ∏ i : Fin 3, x i ^ d i =
      ∑ d ∈ (Finset.univ : Finset (Tri D)).image mon,
        ((Q.coeff d : ℤ) : K) * ∏ i : Fin 3, x i ^ d i := by
    refine Finset.sum_subset hsub ?_
    intro d _ hdnot
    rw [MvPolynomial.notMem_support_iff.mp hdnot]
    simp
  rw [h2, Finset.sum_image (by intro a _ b _ h; exact mon_injective h)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fin.prod_univ_three, mon_apply_0, mon_apply_1, mon_apply_2, mul_comm]

end EvalHomogeneous

end OMA.P_mo_19982

theorem OMA.solution : type_of% @OMA.S_mo_19982.main := by
  constructor
  · intro d D F hF hD hNull
    let k := D - (d - 1)
    let M_int : Matrix (OMA.P_mo_19982.Tri D) (Fin 3 × OMA.P_mo_19982.Tri k) ℤ :=
      fun row col =>
        (MvPolynomial.monomial (OMA.P_mo_19982.mon col.2) 1 *
          MvPolynomial.pderiv col.1 F).coeff (OMA.P_mo_19982.mon row)
    have hcoeff_mul : ∀ (A : MvPolynomial (Fin 3) ℚ) (v : Fin 3)
        (row : OMA.P_mo_19982.Tri D),
        (A * (MvPolynomial.pderiv v F).map (Int.castRingHom ℚ)).coeff (OMA.P_mo_19982.mon row) =
          ∑ col : OMA.P_mo_19982.Tri k,
            (M_int row (v, col) : ℚ) * A.coeff (OMA.P_mo_19982.mon col) := by
      intro A v row
      classical
      rw [MvPolynomial.coeff_mul]
      have hsub : ∀ p ∈ Finset.antidiagonal (OMA.P_mo_19982.mon row),
          A.coeff p.1 * ((MvPolynomial.pderiv v F).map (Int.castRingHom ℚ)).coeff p.2 ≠ 0 →
          p.1 0 + p.1 1 + p.1 2 = k := by
        intro p hp hne
        have hp2 : p.2 ∈ (MvPolynomial.pderiv v F).support := by
          rw [MvPolynomial.mem_support_iff]
          intro h0
          rw [MvPolynomial.coeff_map, h0, map_zero, mul_zero] at hne
          exact hne rfl
        have hdeg2 : p.2 0 + p.2 1 + p.2 2 + 1 = d :=
          (OMA.P_mo_19982.pderiv_support_degree hF v hp2).2
        have hsum := Finset.mem_antidiagonal.mp hp
        have htot : p.1 0 + p.1 1 + p.1 2 + (p.2 0 + p.2 1 + p.2 2) = D := by
          have h0 := congrArg (fun f => f 0) hsum
          have h1 := congrArg (fun f => f 1) hsum
          have h2 := congrArg (fun f => f 2) hsum
          simp only [Finsupp.add_apply] at h0 h1 h2
          have hrow := OMA.P_mo_19982.mon_sum row
          omega
        omega
      let S_filt : Finset (OMA.P_mo_19982.Tri k) :=
        Finset.univ.filter fun col : OMA.P_mo_19982.Tri k =>
          OMA.P_mo_19982.mon col ≤ OMA.P_mo_19982.mon row
      let f_map : OMA.P_mo_19982.Tri k → (Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ) :=
        fun col => (OMA.P_mo_19982.mon col, OMA.P_mo_19982.mon row - OMA.P_mo_19982.mon col)
      have hterm : ∀ col : OMA.P_mo_19982.Tri k,
          (M_int row (v, col) : ℚ) * A.coeff (OMA.P_mo_19982.mon col) =
            if OMA.P_mo_19982.mon col ≤ OMA.P_mo_19982.mon row then
              A.coeff (OMA.P_mo_19982.mon col) *
                ((MvPolynomial.pderiv v F).map (Int.castRingHom ℚ)).coeff
                  (OMA.P_mo_19982.mon row - OMA.P_mo_19982.mon col)
            else 0 := by
        intro col
        simp only [M_int, MvPolynomial.coeff_monomial_mul', one_mul]
        split_ifs with hle
        · rw [MvPolynomial.coeff_map, mul_comm]; rfl
        · simp
      simp_rw [hterm]
      rw [← Finset.sum_filter]
      have hsub_img : S_filt.image f_map ⊆ Finset.antidiagonal (OMA.P_mo_19982.mon row) := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨col, hcol, rfl⟩
        rw [Finset.mem_filter] at hcol
        rw [Finset.mem_antidiagonal]
        exact add_tsub_cancel_of_le hcol.2
      have hsum_eq : ∑ p ∈ S_filt.image f_map,
            A.coeff p.1 * ((MvPolynomial.pderiv v F).map (Int.castRingHom ℚ)).coeff p.2 =
          ∑ p ∈ Finset.antidiagonal (OMA.P_mo_19982.mon row),
            A.coeff p.1 * ((MvPolynomial.pderiv v F).map (Int.castRingHom ℚ)).coeff p.2 := by
        refine Finset.sum_subset hsub_img ?_
        intro p hp hpnot
        by_contra hne
        have hdeg1 := hsub p hp hne
        obtain ⟨col, hcol⟩ := OMA.P_mo_19982.exists_tri_of_sum hdeg1
        have hadd := Finset.mem_antidiagonal.mp hp
        have hle : OMA.P_mo_19982.mon col ≤ OMA.P_mo_19982.mon row := by
          rw [hcol, ← hadd]; exact le_self_add
        have hp2_eq : OMA.P_mo_19982.mon row - OMA.P_mo_19982.mon col = p.2 := by
          rw [hcol, ← hadd]; exact add_tsub_cancel_left p.1 p.2
        apply hpnot
        refine Finset.mem_image.mpr ⟨col, Finset.mem_filter.mpr ⟨Finset.mem_univ col, hle⟩, ?_⟩
        exact Prod.ext hcol hp2_eq
      rw [← hsum_eq, Finset.sum_image (by
        intro a _ b _ h
        exact OMA.P_mo_19982.mon_injective (congrArg Prod.fst h))]
    have hNullMon : ∀ row : OMA.P_mo_19982.Tri D,
        ∃ A B C : MvPolynomial (Fin 3) ℚ,
          MvPolynomial.monomial (OMA.P_mo_19982.mon row) (1 : ℚ) =
            A * (MvPolynomial.pderiv 0 F).map (Int.castRingHom ℚ) +
            B * (MvPolynomial.pderiv 1 F).map (Int.castRingHom ℚ) +
            C * (MvPolynomial.pderiv 2 F).map (Int.castRingHom ℚ) := by
      intro row
      apply hNull
      intro m hm
      rw [MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hm
      subst hm
      exact OMA.P_mo_19982.mon_sum row
    choose A_fn B_fn C_fn hABC using hNullMon
    let R_mat : Matrix (Fin 3 × OMA.P_mo_19982.Tri k) (OMA.P_mo_19982.Tri D) ℚ :=
      fun col row =>
        match col.1 with
        | ⟨0, _⟩ => (A_fn row).coeff (OMA.P_mo_19982.mon col.2)
        | ⟨1, _⟩ => (B_fn row).coeff (OMA.P_mo_19982.mon col.2)
        | ⟨2, _⟩ => (C_fn row).coeff (OMA.P_mo_19982.mon col.2)
    have hMul : (M_int.map (Int.castRingHom ℚ)) * R_mat = 1 := by
      ext r₁ r₂
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
      simp only [Matrix.map_apply, Int.coe_castRingHom, R_mat]
      rw [← hcoeff_mul (A_fn r₂) 0 r₁, ← hcoeff_mul (B_fn r₂) 1 r₁, ← hcoeff_mul (C_fn r₂) 2 r₁]
      rw [← MvPolynomial.coeff_add, ← MvPolynomial.coeff_add, ← hABC r₂,
        MvPolynomial.coeff_monomial, Matrix.one_apply]
      by_cases h : r₁ = r₂
      · subst h; simp
      · have hm : OMA.P_mo_19982.mon r₂ ≠ OMA.P_mo_19982.mon r₁ :=
          fun heq => h (OMA.P_mo_19982.mon_injective heq).symm
        simp [h, hm]
    obtain ⟨sel, hsel⟩ :=
      OMA.P_mo_19982.exists_nonzero_minor_of_mul_eq_one
        (M_int.map (Int.castRingHom ℚ)) R_mat hMul
    let M : Matrix (OMA.P_mo_19982.Tri D) (OMA.P_mo_19982.Tri D) ℤ :=
      Matrix.of fun r c => M_int r (sel c)
    have hM_det_ne : M.det ≠ 0 := by
      intro h0
      apply hsel
      have hmap : (Matrix.of fun r c => (M_int.map (Int.castRingHom ℚ)) r (sel c)) =
          (Int.castRingHom ℚ).mapMatrix M := by
        ext r c; rfl
      rw [hmap, ← RingHom.map_det, h0, map_zero]
    have hM_bound : M.det.natAbs ≤
        (d * ∑ m ∈ F.support, (F.coeff m).natAbs) ^ ((D + 2).choose 2) := by
      have h1 := (OMA.P_mo_19982.det_natAbs_le_leibniz M).trans
        (OMA.P_mo_19982.leibniz_le_prod_col_l1 M)
      have hcol : ∀ c : OMA.P_mo_19982.Tri D,
          ∑ r : OMA.P_mo_19982.Tri D, (M r c).natAbs ≤
            d * ∑ m ∈ F.support, (F.coeff m).natAbs := by
        intro c
        refine (OMA.P_mo_19982.monomial_mul_coeff_l1 (MvPolynomial.pderiv (sel c).1 F) D).trans ?_
        exact OMA.P_mo_19982.pderiv_l1_le hF (sel c).1
      calc
        M.det.natAbs ≤ ∏ c : OMA.P_mo_19982.Tri D, ∑ r : OMA.P_mo_19982.Tri D, (M r c).natAbs := h1
        _ ≤ ∏ _c : OMA.P_mo_19982.Tri D, (d * ∑ m ∈ F.support, (F.coeff m).natAbs) :=
          Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun c _ => hcol c)
        _ = (d * ∑ m ∈ F.support, (F.coeff m).natAbs) ^ Fintype.card (OMA.P_mo_19982.Tri D) := by
          rw [Finset.prod_const, Finset.card_univ]
        _ = (d * ∑ m ∈ F.support, (F.coeff m).natAbs) ^ ((D + 2).choose 2) := by
          rw [OMA.P_mo_19982.card_tri]
    refine ⟨M.det, hM_det_ne, hM_bound, ?_⟩
    intro p _ K _ _ x hx hsing
    let vx : OMA.P_mo_19982.Tri D → K := fun r =>
      x 0 ^ r.1.1.val * x 1 ^ r.1.2.1.val * x 2 ^ r.1.2.2.val
    have hvx_ne : vx ≠ 0 := by
      have hx_ex : ∃ j : Fin 3, x j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hx (funext hall)
      rcases hx_ex with ⟨j, hj⟩
      intro h0
      fin_cases j
      · have hr : vx ⟨(⟨D, Nat.lt_succ_self D⟩, ⟨0, Nat.zero_lt_succ D⟩,
            ⟨0, Nat.zero_lt_succ D⟩), by simp⟩ = 0 := congrFun h0 _
        simp only [vx, pow_zero, mul_one] at hr
        exact hj (eq_zero_of_pow_eq_zero hr)
      · have hr : vx ⟨(⟨0, Nat.zero_lt_succ D⟩, ⟨D, Nat.lt_succ_self D⟩,
            ⟨0, Nat.zero_lt_succ D⟩), by simp⟩ = 0 := congrFun h0 _
        simp only [vx, pow_zero, one_mul, mul_one] at hr
        exact hj (eq_zero_of_pow_eq_zero hr)
      · have hr : vx ⟨(⟨0, Nat.zero_lt_succ D⟩, ⟨0, Nat.zero_lt_succ D⟩,
            ⟨D, Nat.lt_succ_self D⟩), by simp⟩ = 0 := congrFun h0 _
        simp only [vx, pow_zero, one_mul] at hr
        exact hj (eq_zero_of_pow_eq_zero hr)
    have hvecMul : Matrix.vecMul vx (M.map (Int.castRingHom K)) = 0 := by
      ext c
      rw [Matrix.vecMul, dotProduct]
      simp only [Matrix.map_apply, Int.coe_castRingHom, Pi.zero_apply]
      let Q : MvPolynomial (Fin 3) ℤ :=
        MvPolynomial.monomial (OMA.P_mo_19982.mon (sel c).2) 1 *
          MvPolynomial.pderiv (sel c).1 F
      have hQ_deg : ∀ m ∈ Q.support, m 0 + m 1 + m 2 = D := by
        intro m hm
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial_mul'] at hm
        split_ifs at hm with hle
        · rw [one_mul] at hm
          have hp2 : m - OMA.P_mo_19982.mon (sel c).2 ∈
              (MvPolynomial.pderiv (sel c).1 F).support := MvPolynomial.mem_support_iff.mpr hm
          have hdeg2 := (OMA.P_mo_19982.pderiv_support_degree hF (sel c).1 hp2).2
          have hcol_deg := OMA.P_mo_19982.mon_sum (sel c).2
          have hadd : OMA.P_mo_19982.mon (sel c).2 + (m - OMA.P_mo_19982.mon (sel c).2) = m :=
            add_tsub_cancel_of_le hle
          have h0 := congrArg (fun f => f 0) hadd
          have h1 := congrArg (fun f => f 1) hadd
          have h2 := congrArg (fun f => f 2) hadd
          simp only [Finsupp.add_apply] at h0 h1 h2
          omega
        · exact (hm rfl).elim
      have heval := OMA.P_mo_19982.eval_homogeneous_eq_sum Q hQ_deg x
      change ∑ r : OMA.P_mo_19982.Tri D, vx r * ((Q.coeff (OMA.P_mo_19982.mon r) : ℤ) : K) = 0
      rw [← heval]
      simp only [Q, map_mul, hsing (sel c).1, mul_zero]
    have hdetK : (M.map (Int.castRingHom K)).det = 0 := by
      have h1 : Matrix.vecMul (Matrix.vecMul vx (M.map (Int.castRingHom K)))
          (M.map (Int.castRingHom K)).adjugate = 0 := by
        rw [hvecMul, Matrix.zero_vecMul]
      rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul,
        Matrix.vecMul_one] at h1
      by_contra hne
      apply hvx_ne
      ext r
      have hr : (M.map (Int.castRingHom K)).det * vx r = 0 := congrFun h1 r
      exact (mul_eq_zero.mp hr).resolve_left hne
    have hdiv : (p : ℤ) ∣ M.det := by
      rw [← CharP.intCast_eq_zero_iff K p M.det]
      have hmap : ((M.det : ℤ) : K) = (M.map (Int.castRingHom K)).det :=
        RingHom.map_det (Int.castRingHom K) M
      rw [hmap, hdetK]
    have hple : p ≤ M.det.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hM_det_ne) (Int.natCast_dvd.mp hdiv)
    exact ⟨hdiv, hple.trans hM_bound⟩
  · intro n M p hdet hdiv
    have hnat : p ∣ M.det.natAbs := Int.natCast_dvd.mp hdiv
    have hpos : 0 < M.det.natAbs := Int.natAbs_pos.mpr hdet
    exact ⟨Nat.le_of_dvd hpos hnat,
      OMA.P_mo_19982.det_natAbs_le_leibniz M,
      OMA.P_mo_19982.leibniz_le_prod_col_l1 M⟩

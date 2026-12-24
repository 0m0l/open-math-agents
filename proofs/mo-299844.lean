import OMAStatements.S_mo_299844

open LieAlgebra Matrix
section
local instance (priority := 100) {A : Type*} [Ring A] : LieRing A := LieRing.ofAssociativeRing

private lemma sp_trace_zero {l : Type*} [Fintype l] [DecidableEq l]
    (A : Symplectic.sp l ℂ) : Matrix.trace A.1 = 0 := by
  have hA : A.1ᵀ * Matrix.J l ℂ = Matrix.J l ℂ * (-A.1) := by
    have h := A.2; change A.1 ∈ skewAdjointMatricesLieSubalgebra (Matrix.J l ℂ) at h
    rwa [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at h
  have h1 : A.1ᵀ * (Matrix.J l ℂ * Matrix.J l ℂ) = -(Matrix.J l ℂ * A.1 * Matrix.J l ℂ) := by
    rw [← Matrix.mul_assoc, hA]; simp [Matrix.mul_assoc]
  rw [Matrix.J_squared, Matrix.mul_neg, Matrix.mul_one] at h1
  have htr : Matrix.trace A.1 = -Matrix.trace A.1 := calc
    Matrix.trace A.1 = Matrix.trace A.1ᵀ := (Matrix.trace_transpose A.1).symm
    _ = Matrix.trace (Matrix.J l ℂ * A.1 * Matrix.J l ℂ) := by rw [neg_inj.mp h1]
    _ = Matrix.trace (A.1 * (Matrix.J l ℂ * Matrix.J l ℂ)) := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm (Matrix.J l ℂ), Matrix.mul_assoc]
    _ = -Matrix.trace A.1 := by rw [Matrix.J_squared, Matrix.mul_neg, Matrix.mul_one, Matrix.trace_neg]
  exact (mul_eq_zero.mp (by linear_combination htr : (2 : ℂ) * Matrix.trace A.1 = 0)).resolve_left (by norm_num)
private def spToSl (n : ℕ) : Symplectic.sp (Fin n) ℂ →ₗ⁅ℂ⁆ SpecialLinear.sl (Fin n ⊕ Fin n) ℂ where
  toFun A := ⟨A.1, LinearMap.mem_ker.mpr (sp_trace_zero A)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl
private noncomputable def matDeriv {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) : Derivation ℂ (MvPolynomial (m × m) ℂ) (MvPolynomial (m × m) ℂ) :=
  MvPolynomial.mkDerivation ℂ fun ij => ∑ k : m, A k ij.2 • MvPolynomial.X (ij.1, k)

private lemma matDeriv_lie {m : Type*} [Fintype m] [DecidableEq m] (A B : Matrix m m ℂ) :
    ⁅matDeriv A, matDeriv B⁆ = matDeriv (A * B - B * A) := by
  apply MvPolynomial.derivation_ext
  rintro ⟨i, j⟩
  rw [Derivation.commutator_apply]
  have hmul : ∀ X Y : Matrix m m ℂ, matDeriv X (matDeriv Y (MvPolynomial.X (i, j))) =
      ∑ l : m, (X * Y) l j • MvPolynomial.X (i, l) := fun X Y => by
    simp only [matDeriv, map_sum, Derivation.map_smul, MvPolynomial.mkDerivation_X,
      Finset.smul_sum, smul_smul, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [Finset.sum_smul, mul_comm]
  rw [hmul A B, hmul B A]
  simp only [matDeriv, MvPolynomial.mkDerivation_X, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]

private noncomputable def slToEnd {m : Type*} [Fintype m] [DecidableEq m] :
    SpecialLinear.sl m ℂ →ₗ⁅ℂ⁆ Module.End ℂ (MvPolynomial (m × m) ℂ) where
  toFun A := (matDeriv A.1).toLinearMap
  map_add' A B := LinearMap.ext fun p => DFunLike.congr_fun (by
    apply MvPolynomial.derivation_ext; rintro ⟨i, j⟩
    simp [matDeriv, add_smul, Finset.sum_add_distrib] : matDeriv (A.1 + B.1) = matDeriv A.1 + matDeriv B.1) p
  map_smul' c A := LinearMap.ext fun p => DFunLike.congr_fun (by
    apply MvPolynomial.derivation_ext; rintro ⟨i, j⟩
    simp [matDeriv, smul_smul, Finset.smul_sum] : matDeriv (c • A.1) = c • matDeriv A.1) p
  map_lie' {A B} := LinearMap.ext fun p => by
    have h := DFunLike.congr_fun (matDeriv_lie A.1 B.1) p
    change matDeriv (A.1 * B.1 - B.1 * A.1) p = matDeriv A.1 (matDeriv B.1 p) - matDeriv B.1 (matDeriv A.1 p)
    rw [← h, Derivation.commutator_apply]

private lemma sorted_eq_of_perm {α : Type*} [LinearOrder α] :
    ∀ {a b : List α}, a.Pairwise (· ≤ ·) → b.Pairwise (· ≤ ·) → a.Perm b → a = b
  | [], [], _, _, _ => rfl
  | _ :: _, [], _, _, hp => absurd hp.length_eq (by simp)
  | [], _ :: _, _, _, hp => absurd hp.length_eq (by simp)
  | x :: a, y :: b, ha, hb, hp => by
    have hxy : x ≤ y := (List.mem_cons.mp (hp.symm.subset List.mem_cons_self)).elim (· ▸ le_rfl) (List.rel_of_pairwise_cons ha)
    have hyx : y ≤ x := (List.mem_cons.mp (hp.subset List.mem_cons_self)).elim (· ▸ le_rfl) (List.rel_of_pairwise_cons hb)
    obtain rfl : x = y := le_antisymm hxy hyx
    exact congrArg (x :: ·) (sorted_eq_of_perm ha.of_cons hb.of_cons ((List.perm_cons x).mp hp))
private def invCount {r : ℕ} : List (Fin r) → ℕ
  | [] => 0
  | x :: xs => xs.countP (fun y => decide (y < x)) + invCount xs
private lemma exists_inv_of_not_pairwise {r : ℕ} :
    ∀ l : List (Fin r), ¬ l.Pairwise (· ≤ ·) → ∃ l₁ a b l₂, l = l₁ ++ a :: b :: l₂ ∧ b < a
  | [], h => absurd List.Pairwise.nil h
  | [_], h => absurd (List.pairwise_singleton _ _) h
  | x :: y :: xs, h => by
    by_cases hxy : x ≤ y
    · have htail : ¬ (y :: xs).Pairwise (· ≤ ·) := fun ht => h <| List.Pairwise.cons
        (fun z hz => (List.mem_cons.mp hz).elim (· ▸ hxy) (fun hz' => le_trans hxy (List.rel_of_pairwise_cons ht hz'))) ht
      obtain ⟨l₁, a, b, l₂, heq, hlt⟩ := exists_inv_of_not_pairwise (y :: xs) htail
      exact ⟨x :: l₁, a, b, l₂, by rw [heq]; rfl, hlt⟩
    · exact ⟨[], x, y, xs, rfl, lt_of_not_ge hxy⟩

private lemma invCount_swap {r : ℕ} (l₁ : List (Fin r)) {a b : Fin r} (hba : b < a)
    (l₂ : List (Fin r)) : invCount (l₁ ++ b :: a :: l₂) < invCount (l₁ ++ a :: b :: l₂) := by
  induction l₁ with
  | nil =>
    simp only [List.nil_append, invCount, List.countP_cons, decide_eq_true_eq]
    have h1 : ¬ a < b := not_lt.mpr (le_of_lt hba); simp [hba, h1]; omega
  | cons x xs ih =>
    have hperm : (xs ++ b :: a :: l₂).Perm (xs ++ a :: b :: l₂) :=
      List.Perm.append_left xs (List.Perm.swap a b l₂)
    simp only [List.cons_append, invCount, hperm.countP_eq]; omega

private lemma uea_span_ordered {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {r : ℕ} (b : Module.Basis (Fin r) ℂ L) (u : UniversalEnvelopingAlgebra ℂ L) :
    ∃ d : ℕ, u ∈ Submodule.span ℂ { (l.reverse.map (fun i => UniversalEnvelopingAlgebra.ι ℂ (b i))).prod |
      (l : List (Fin r)) (_ : l.length ≤ d) (_ : l.Pairwise (· ≤ ·)) } := by
  let prodList (l : List (Fin r)) : UniversalEnvelopingAlgebra ℂ L :=
    (l.reverse.map (fun i => UniversalEnvelopingAlgebra.ι ℂ (b i))).prod
  let OS (d : ℕ) := Submodule.span ℂ { prodList l | (l : List (Fin r)) (_ : l.length ≤ d) (_ : l.Pairwise (· ≤ ·)) }
  have h_ord : ∀ (d : ℕ) (l : List (Fin r)), l.length ≤ d → prodList l ∈ OS d := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ihd =>
      intro l hl
      have h_inv : ∀ k (l : List (Fin r)), invCount l = k → l.length ≤ d → prodList l ∈ OS d := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ihk =>
          intro l hk hlen
          by_cases hp : l.Pairwise (· ≤ ·)
          · exact Submodule.subset_span ⟨l, hlen, hp, rfl⟩
          · obtain ⟨l₁, x, y, l₂, rfl, hyx⟩ := exists_inv_of_not_pairwise l hp
            have hswap := invCount_swap l₁ hyx l₂
            have hmem_swap : prodList (l₁ ++ y :: x :: l₂) ∈ OS d :=
              ihk (invCount (l₁ ++ y :: x :: l₂)) (hk ▸ hswap) _ rfl (by simpa using hlen)
            have hdiff : prodList (l₁ ++ x :: y :: l₂) - prodList (l₁ ++ y :: x :: l₂) =
                ∑ i : Fin r, (b.repr ⁅b y, b x⁆ i) • prodList (l₁ ++ [i] ++ l₂) := by
              have hlie : UniversalEnvelopingAlgebra.ι ℂ (b y) * UniversalEnvelopingAlgebra.ι ℂ (b x) -
                  UniversalEnvelopingAlgebra.ι ℂ (b x) * UniversalEnvelopingAlgebra.ι ℂ (b y) =
                  UniversalEnvelopingAlgebra.ι ℂ ⁅b y, b x⁆ := by
                change ⁅UniversalEnvelopingAlgebra.ι ℂ (b y), UniversalEnvelopingAlgebra.ι ℂ (b x)⁆ = _
                rw [← LieHom.map_lie]
              calc prodList (l₁ ++ x :: y :: l₂) - prodList (l₁ ++ y :: x :: l₂)
                  = prodList l₂ * (UniversalEnvelopingAlgebra.ι ℂ (b y) * UniversalEnvelopingAlgebra.ι ℂ (b x) -
                      UniversalEnvelopingAlgebra.ι ℂ (b x) * UniversalEnvelopingAlgebra.ι ℂ (b y)) * prodList l₁ := by
                    simp only [prodList, List.reverse_append, List.reverse_cons, List.map_append,
                      List.map_cons, List.map_nil, List.prod_append, List.prod_cons, List.prod_nil,
                      mul_one, List.append_assoc]; noncomm_ring
                _ = prodList l₂ * UniversalEnvelopingAlgebra.ι ℂ (∑ i, b.repr ⁅b y, b x⁆ i • b i) * prodList l₁ := by
                    rw [hlie, b.sum_repr]
                _ = _ := by
                    simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm,
                      Algebra.smul_mul_assoc, prodList, List.reverse_append, List.reverse_cons,
                      List.reverse_nil, List.map_append, List.map_cons, List.map_nil, List.prod_append,
                      List.prod_cons, List.prod_nil, mul_one, one_mul, List.append_assoc, mul_assoc]
            have hlen' : ∀ i : Fin r, (l₁ ++ [i] ++ l₂).length ≤ d - 1 := fun i => by
              simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
            have hd0 : 0 < d := by simp only [List.length_append, List.length_cons] at hlen; omega
            have h_lower : ∑ i : Fin r, (b.repr ⁅b y, b x⁆ i) • prodList (l₁ ++ [i] ++ l₂) ∈ OS d := by
              refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
              have hsub : OS (d - 1) ≤ OS d := Submodule.span_mono fun z ⟨l', hl', hp', hz⟩ =>
                ⟨l', le_trans hl' (Nat.sub_le d 1), hp', hz⟩
              exact hsub (ihd (d - 1) (Nat.sub_lt hd0 one_pos) _ (hlen' i))
            have hsum := add_mem h_lower hmem_swap
            rw [← hdiff, sub_add_cancel] at hsum
            exact hsum
      exact h_inv (invCount l) l rfl hl
  have h_all : u ∈ Submodule.span ℂ (Set.range prodList) := by
    let S := Submodule.span ℂ (Set.range prodList)
    have hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S := fun x hx y hy => by
      induction hx using Submodule.span_induction with
      | mem _ ha =>
        obtain ⟨l₁, rfl⟩ := ha
        induction hy using Submodule.span_induction with
        | mem _ hb => obtain ⟨l₂, rfl⟩ := hb; exact Submodule.subset_span ⟨l₂ ++ l₁, by simp [prodList, List.reverse_append]⟩
        | zero => simp
        | add _ _ _ _ ha' hb' => rw [mul_add]; exact add_mem ha' hb'
        | smul c _ _ ha' => rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ _ ha'
      | zero => simp
      | add _ _ _ _ ha' hb' => rw [add_mul]; exact add_mem ha' hb'
      | smul c _ _ ha' => rw [Algebra.smul_mul_assoc]; exact Submodule.smul_mem _ _ ha'
    rcases Quotient.exists_rep u with ⟨t, rfl⟩
    change UniversalEnvelopingAlgebra.mkAlgHom ℂ L t ∈ S
    induction t using TensorAlgebra.induction with
    | algebraMap c => rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ c (Submodule.subset_span ⟨[], by simp [prodList]⟩)
    | ι v =>
      change UniversalEnvelopingAlgebra.ι ℂ v ∈ S; rw [← b.sum_repr v, map_sum]
      exact Submodule.sum_mem _ fun i _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[i], by simp [prodList]⟩)
    | mul a b ha hb => rw [map_mul]; exact hmul _ ha _ hb
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
  rw [Submodule.mem_span_iff_exists_finset_subset] at h_all
  obtain ⟨f, T, hT, hc, hu⟩ := h_all
  choose l hl using fun x (hx : x ∈ T) => hT hx
  let d := T.attach.sup fun x => (l x.1 x.2).length
  refine ⟨d, hu ▸ Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ ?_⟩
  rw [← hl x hx]
  exact h_ord d _ (Finset.le_sup (f := fun y : { x // x ∈ T } => (l y.1 y.2).length) (Finset.mem_attach T ⟨x, hx⟩))

private def natCount {r : ℕ} : List (Fin r) → List (Fin r) → ℕ
  | [], [] => 1
  | i :: bs, a => (Finset.univ.filter fun k : Fin a.length => a[k] = i).sum fun k => natCount bs (a.eraseIdx k)
  | [], _ :: _ => 0

private lemma cons_eraseIdx_perm {α : Type*} :
    ∀ (a : List α) (k : Fin a.length), (a[k] :: a.eraseIdx k).Perm a
  | _ :: _, ⟨0, _⟩ => List.Perm.refl _
  | x :: xs, ⟨k + 1, hk⟩ => (List.Perm.swap x _ _).trans ((cons_eraseIdx_perm xs ⟨k, Nat.lt_of_succ_lt_succ hk⟩).cons x)

private lemma natCount_self_pos {r : ℕ} : ∀ l : List (Fin r), 0 < natCount l l
  | [] => Nat.one_pos
  | i :: l => by
    have hmem : (⟨0, Nat.zero_lt_succ l.length⟩ : Fin (i :: l).length) ∈
        Finset.univ.filter fun k : Fin (i :: l).length => (i :: l)[k] = i := by simp
    have hle := Finset.single_le_sum (f := fun k : Fin (i :: l).length =>
      natCount l ((i :: l).eraseIdx k)) (fun _ _ => Nat.zero_le _) hmem
    simp only [natCount, List.eraseIdx_zero] at hle ⊢
    exact lt_of_lt_of_le (natCount_self_pos l) hle

private lemma natCount_perm {r : ℕ} : ∀ {b a : List (Fin r)}, natCount b a ≠ 0 → b.Perm a
  | [], [], _ => List.Perm.nil
  | [], _ :: _, h => absurd rfl h
  | i :: bs, a, h => by
    simp only [natCount] at h
    obtain ⟨k, hk, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Finset.mem_filter] at hk
    have ha := cons_eraseIdx_perm a k; rw [hk.2] at ha
    exact ((natCount_perm hne).cons i).trans ha

private lemma deriv_list_prod {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) : ∀ f : List A,
    D f.prod = ∑ k : Fin f.length, D f[k] * (f.eraseIdx k).prod
  | [] => by simp
  | g :: gs => by
    rw [List.prod_cons, Derivation.leibniz, deriv_list_prod D gs]; symm
    change ∑ k : Fin (gs.length + 1), D (g :: gs)[k.1] * ((g :: gs).eraseIdx k.1).prod = _
    rw [Fin.sum_univ_succ]; simp [Finset.mul_sum, smul_eq_mul, add_comm, mul_comm, mul_assoc]

private lemma eval_prod_natCount {R : Type*} [CommRing R] [Algebra ℂ R] {r : ℕ}
    (evI : R →ₐ[ℂ] ℂ) (D : Fin r → Derivation ℂ R R) (op : List (Fin r) → Module.End ℂ R)
    (hop0 : op [] = 1) (hop_cons : ∀ i bs' p, op (i :: bs') p = op bs' (D i p))
    (y : Fin r → R) (hy0 : ∀ k, evI (y k) = 0)
    (hy_deriv : ∀ j k, evI (D j (y k)) = if j = k then 1 else 0) :
    ∀ bs : List (Fin r),
      (∀ f : List R, (∀ g ∈ f, evI g = 0) → bs.length < f.length → evI (op bs f.prod) = 0) ∧
      (∀ a : List (Fin r), bs.length ≤ a.length → evI (op bs (a.map y).prod) = (natCount bs a : ℂ))
  | [] => ⟨fun f hf hlen => by
      rcases f with _ | ⟨g, gs⟩ <;> [exact absurd hlen (by simp);
        exact by simp [hop0, Module.End.one_apply, hf g List.mem_cons_self]],
    fun a _ => by
      rcases a with _ | ⟨j, as⟩ <;> [simp [hop0, natCount];
        simp [hop0, Module.End.one_apply, natCount, hy0 j]]⟩
  | i :: bs' => by
    have ih := eval_prod_natCount evI D op hop0 hop_cons y hy0 hy_deriv bs'
    have hstep : ∀ (f : List R) (_ : ∀ g ∈ f, evI g = 0) (_ : bs'.length + 1 ≤ f.length),
        evI (op (i :: bs') f.prod) = ∑ k : Fin f.length, evI (D i f[k]) * evI (op bs' (f.eraseIdx k).prod) := by
      intro f hf hflen; rw [hop_cons, deriv_list_prod, map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_; let c_k := evI (D i f[k]); let g_k := D i f[k] - algebraMap ℂ R c_k
      have hsplit : D i f[k] * (f.eraseIdx k).prod = c_k • (f.eraseIdx k).prod + (g_k :: f.eraseIdx k).prod := by
        rw [List.prod_cons, Algebra.smul_def]; simp only [g_k, sub_mul]; ring
      have hg_list : ∀ h ∈ g_k :: f.eraseIdx k, evI h = 0 := fun h hh =>
        (List.mem_cons.mp hh).elim (fun h' => by simp [h', g_k, c_k, map_sub, AlgHom.commutes])
          (fun h' => hf h (List.eraseIdx_subset h'))
      have hlen_g : bs'.length < (g_k :: f.eraseIdx k).length := by
        rw [List.length_cons, List.length_eraseIdx_of_lt k.isLt]; omega
      rw [hsplit, map_add, map_smul, map_add, map_smul, smul_eq_mul, ih.1 _ hg_list hlen_g, add_zero]
    refine ⟨fun f hf hlen => ?_, fun a hlen => ?_⟩
    · rw [hstep f hf (Nat.le_of_lt (by simpa using hlen))]
      exact Finset.sum_eq_zero fun k _ => by
        have hk : bs'.length < (f.eraseIdx k).length := by
          rw [List.length_eraseIdx_of_lt k.isLt]; simp only [List.length_cons] at hlen; omega
        rw [ih.1 _ (fun h hh => hf h (List.eraseIdx_subset hh)) hk, mul_zero]
    · rw [hstep (a.map y) (fun h hh => by rcases List.mem_map.mp hh with ⟨j, _, rfl⟩; exact hy0 j)
        (by simpa using hlen)]
      simp only [List.eraseIdx_map, natCount, Nat.cast_sum, Finset.sum_filter]
      rw [← Equiv.sum_comp (Fin.castOrderIso (List.length_map y)).toEquiv]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : bs'.length ≤ (a.eraseIdx k.1).length := by
        rw [List.length_eraseIdx_of_lt (by simpa using k.isLt)]; simp only [List.length_cons] at hlen; omega
      have hsub := ih.2 (a.eraseIdx k.1) hk
      have hcast : (((Fin.castOrderIso (List.length_map y)).toEquiv k : Fin a.length) : ℕ) = k.1 := rfl
      simp only [Fin.getElem_fin, hcast, List.getElem_map]
      rw [hy_deriv, hsub]; by_cases h1 : a[k.1] = i
      · rw [h1]; simp
      · simp [h1, Ne.symm h1]

theorem OMA.solution : type_of% @OMA.S_mo_299844.main := by
  intro n _
  let Φ : UniversalEnvelopingAlgebra ℂ (Symplectic.sp (Fin n) ℂ) →ₐ[ℂ]
      UniversalEnvelopingAlgebra ℂ (SpecialLinear.sl (Fin n ⊕ Fin n) ℂ) :=
    UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp (spToSl n))
  refine ⟨Φ.range, ⟨AlgEquiv.ofInjective Φ ?_⟩⟩
  let Ψ := UniversalEnvelopingAlgebra.lift ℂ (slToEnd (m := Fin n ⊕ Fin n))
  let Θ := Ψ.comp Φ
  have hΘ_ι : ∀ x : Symplectic.sp (Fin n) ℂ, Θ (UniversalEnvelopingAlgebra.ι ℂ x) = (matDeriv x.1).toLinearMap :=
    fun x => by simp [Θ, Ψ, Φ, spToSl, slToEnd]
  have h_inj : Function.Injective Θ := by
    rw [injective_iff_map_eq_zero]; intro u hu
    let r := Module.finrank ℂ (Symplectic.sp (Fin n) ℂ)
    let b : Module.Basis (Fin r) ℂ (Symplectic.sp (Fin n) ℂ) := Module.finBasis ℂ _
    let prodList (l : List (Fin r)) := (l.reverse.map (fun i => UniversalEnvelopingAlgebra.ι ℂ (b i))).prod
    obtain ⟨d, hu_span⟩ := uea_span_ordered b u
    rw [Submodule.mem_span_iff_exists_finset_subset] at hu_span
    obtain ⟨c, T, hT, _, hcu⟩ := hu_span; by_contra hu0
    have h_nz : ∃ x ∈ T, c x ≠ 0 := by
      by_contra hall; push Not at hall
      exact hu0 (by rw [← hcu]; exact Finset.sum_eq_zero fun x hx => by rw [hall x hx, zero_smul])
    choose l hl_len hl_pw hl using fun x (hx : x ∈ T) => hT hx
    let T' := T.attach.filter fun x => c x.1 ≠ 0
    have hT'_ne : T'.Nonempty := by
      obtain ⟨x, hx, hcx⟩ := h_nz; exact ⟨⟨x, hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hcx⟩⟩
    obtain ⟨x₀, hx₀, hmax⟩ := T'.exists_max_image (fun x => (l x.1 x.2).length) hT'_ne
    let l₀ := l x₀.1 x₀.2
    let evI : MvPolynomial ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) ℂ →ₐ[ℂ] ℂ :=
      MvPolynomial.aeval fun ij => if ij.1 = ij.2 then 1 else 0
    let V : Submodule ℂ (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) := (Symplectic.sp (Fin n) ℂ).toSubmodule
    obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
    let proj := V.projectionOnto W hVW
    let w (k : Fin r) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ →ₗ[ℂ] ℂ := (b.coord k).comp proj
    let y (k : Fin r) : MvPolynomial ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) ℂ :=
      ∑ ij, w k (Matrix.single ij.1 ij.2 1) •
        (MvPolynomial.X ij - MvPolynomial.C (if ij.1 = ij.2 then 1 else 0))
    have hy0 : ∀ k : Fin r, evI (y k) = 0 := fun k => by simp [evI, y]
    have hy_deriv : ∀ j k : Fin r, evI (matDeriv (b j).1 (y k)) = if j = k then 1 else 0 := by
      intro j k
      have h1 : ∀ ij, evI (matDeriv (b j).1 (MvPolynomial.X ij -
          MvPolynomial.C (if ij.1 = ij.2 then 1 else 0))) = (b j).1 ij.1 ij.2 := fun ij => by
        simp only [evI, matDeriv, map_sub, MvPolynomial.derivation_C, sub_zero,
          MvPolynomial.mkDerivation_X, map_sum, map_smul, MvPolynomial.aeval_X, smul_eq_mul,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      simp only [y, map_sum, Derivation.map_smul, map_smul, h1, smul_eq_mul]
      have hM : ∑ ij : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n),
          w k (Matrix.single ij.1 ij.2 1) * (b j).1 ij.1 ij.2 = w k (b j).1 := by
        have hdecomp : (b j).1 = ∑ ij : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n), (b j).1 ij.1 ij.2 • Matrix.single ij.1 ij.2 1 := by
          ext p q; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]; symm
          exact (Finset.sum_eq_single (p, q) (fun ij _ hij => if_neg fun h : ij.1 = p ∧ ij.2 = q => hij (Prod.ext h.1 h.2)) (fun hpq => absurd (Finset.mem_univ _) hpq)).trans (by simp)
        conv_rhs => rw [hdecomp, map_sum]
        exact Finset.sum_congr rfl fun ij _ => by rw [map_smul, smul_eq_mul, mul_comm]
      rw [hM]; dsimp only [w, proj]
      change (b.coord k) (V.projectionOnto W hVW ((⟨(b j).1, (b j).2⟩ : V) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)) = _
      rw [Submodule.projectionOnto_apply_left]; simp [b.coord_apply, Finsupp.single_apply]
    have h_eval_prod := eval_prod_natCount evI (fun i => matDeriv (b i).1)
      (fun l => Θ (prodList l)) (by simp [prodList]) (fun i bs' p => by
        simp only [prodList, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
          List.prod_append, List.prod_cons, List.prod_nil, mul_one, map_mul,
          Module.End.mul_apply, hΘ_ι]; rfl) y hy0 hy_deriv
    have hev0 : evI (Θ u (l₀.map y).prod) = 0 := by rw [hu]; simp
    have hsum_eq : evI (Θ u (l₀.map y).prod) = c x₀.1 * (natCount l₀ l₀ : ℂ) := by
      rw [← hcu, map_sum, LinearMap.sum_apply, map_sum]; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [← Finset.sum_attach (s := T) (f := fun x => c x * evI (Θ x (l₀.map y).prod))]
      refine (Finset.sum_eq_single x₀ ?_ (fun hx => absurd (Finset.mem_attach T x₀) hx)).trans ?_
      · intro x _ hxx₀; by_cases hcx : c x.1 = 0; · simp [hcx]
        have hle : (l x.1 x.2).length ≤ l₀.length := hmax x (Finset.mem_filter.mpr ⟨Finset.mem_attach T x, hcx⟩)
        rw [← hl x.1 x.2]
        rcases lt_or_eq_of_le hle with hlt | heq
        · rw [(h_eval_prod _).1 _ (fun h hh => by rcases List.mem_map.mp hh with ⟨j, _, rfl⟩; exact hy0 j)
            (by simpa using hlt), mul_zero]
        · rw [(h_eval_prod _).2 _ (by simpa using le_of_eq heq)]
          by_cases hnat : natCount (l x.1 x.2) l₀ = 0; · simp [hnat]
          exfalso; have hleq := sorted_eq_of_perm (hl_pw x.1 x.2) (hl_pw x₀.1 x₀.2) (natCount_perm hnat)
          exact hxx₀ (Subtype.ext (by rw [← hl x.1 x.2, hleq, hl x₀.1 x₀.2]))
      · rw [← hl x₀.1 x₀.2, (h_eval_prod _).2 _ le_rfl]
    rw [hev0] at hsum_eq
    exact mul_ne_zero (Finset.mem_filter.mp hx₀).2 (Nat.cast_ne_zero.mpr (natCount_self_pos l₀).ne') hsum_eq.symm
  exact fun x y hxy => h_inj (by simp [Θ, hxy])
end

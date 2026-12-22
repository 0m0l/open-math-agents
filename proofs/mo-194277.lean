import OMAStatements.S_mo_194277

open OMA.S_mo_194277

section

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {n : ℕ}
  (b : Module.Basis (Fin n) K L)

private theorem le_enlarge (W : Submodule K L) : W ≤ enlarge b W := le_sup_left

private theorem close_mono (W : Submodule K L) : Monotone (close b W) :=
  monotone_nat_of_le_succ fun k => le_enlarge b (close b W k)

private theorem close_le (W : Submodule K L) (J : LieIdeal K L)
    (h : W ≤ J.toSubmodule) (k : ℕ) : close b W k ≤ J.toSubmodule := by
  induction k with
  | zero => exact h
  | succ k ih =>
    apply sup_le ih
    apply iSup_le
    intro i
    rintro _ ⟨y, hy, rfl⟩
    exact J.lie_mem (ih hy)

private theorem ideal_of_fixed (W : Submodule K L) (h : enlarge b W = W) :
    ∃ J : LieIdeal K L, J.toSubmodule = W := by
  refine ⟨⟨W, ?_⟩, rfl⟩
  intro a x hx
  have hbasis (i : Fin n) : ⁅b i, x⁆ ∈ W := by
    have he : ⁅b i, x⁆ ∈ W.map (LieAlgebra.ad K L (b i)) := ⟨x, hx, rfl⟩
    have hle : W.map (LieAlgebra.ad K L (b i)) ≤ enlarge b W :=
      (le_iSup (fun j => W.map (LieAlgebra.ad K L (b j))) i).trans le_sup_right
    exact h ▸ hle he
  rw [← b.sum_repr a, sum_lie]
  exact W.sum_mem fun i _ => by simpa only [smul_lie] using W.smul_mem (b.repr a i) (hbasis i)

private theorem close_stable (W : Submodule K L) :
    enlarge b (close b W n) = close b W n := by
  let : Module.Finite K L := Module.Finite.of_basis b
  by_contra h
  have strict : ∀ k ≤ n, close b W k < close b W (k + 1) := by
    intro k hk
    apply lt_of_le_of_ne (le_enlarge b (close b W k))
    intro heq
    have constant : ∀ j, close b W (k + j) = close b W k := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        change enlarge b (close b W (k + j)) = _
        rw [ih]
        exact heq.symm
    apply h
    have hn : close b W n = close b W k := by
      simpa only [Nat.add_sub_of_le hk] using constant (n - k)
    rw [hn]
    exact heq.symm
  have lower : ∀ k ≤ n + 1, k ≤ Module.finrank K (close b W k) := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      exact (Nat.succ_le_succ (ih (by omega))).trans
        (Submodule.finrank_lt_finrank_of_lt (strict k (by omega)))
  have upper := (close b W (n + 1)).finrank_le
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin] at upper
  exact Nat.not_succ_le_self n ((lower _ le_rfl).trans upper)

include b in
private theorem span_columns (W : Submodule K L) :
    ∃ cols : Fin n → L, W = Submodule.span K (Set.range cols) := by
  obtain ⟨Q, hQ⟩ := W.exists_isCompl
  refine ⟨fun i => W.projection Q hQ (b i), ?_⟩
  apply le_antisymm
  · intro x hx
    rw [← W.projection_apply_of_mem_left hQ hx, ← b.sum_repr x, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact W.projection_apply_mem hQ (b i)

private theorem span_enlargeColumns (a : Fin n → L) (cs : List L) :
    columnSpan (K := K) (enlargeColumns a cs) = enlarge a (columnSpan cs) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    simp only [Set.mem_ofPred_eq, enlargeColumns, List.mem_append, List.mem_flatten] at hx
    rcases hx with hx | ⟨ys, hys, hx⟩
    · exact (le_sup_left : columnSpan cs ≤ enlarge a (columnSpan (K := K) cs))
        (Submodule.subset_span hx)
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hys
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have hle : (columnSpan (K := K) cs).map (LieAlgebra.ad K L (a i)) ≤
          enlarge a (columnSpan cs) :=
        (le_iSup (fun j => (columnSpan cs).map (LieAlgebra.ad K L (a j))) i).trans le_sup_right
      exact hle (Submodule.mem_map_of_mem (Submodule.subset_span hy))
  · apply sup_le
    · apply Submodule.span_le.mpr
      intro x hx
      exact Submodule.subset_span (List.mem_append.mpr (Or.inl hx))
    · apply iSup_le
      intro i
      rw [columnSpan, Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨y, hy, rfl⟩
      apply Submodule.subset_span
      apply List.mem_append.mpr
      right
      apply List.mem_flatten_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩)
      exact List.mem_map.mpr ⟨y, hy, rfl⟩

private theorem span_closeColumns (a : Fin n → L) (cs : List L) (k : ℕ) :
    columnSpan (K := K) (closeColumns a cs k) = close a (columnSpan cs) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change columnSpan (enlargeColumns a (closeColumns a cs k)) = enlarge a (close a _ k)
    rw [span_enlargeColumns, ih]

private theorem span_cons (x : L) (cs : List L) :
    columnSpan (K := K) (x :: cs) = columnSpan cs ⊔ Submodule.span K {x} := by
  simp only [columnSpan]
  rw [sup_comm, ← Submodule.span_insert]
  congr 1
  ext y
  simp

private theorem span_ofFn (cols : Fin n → L) :
    columnSpan (K := K) (List.ofFn cols) = Submodule.span K (Set.range cols) := by
  unfold columnSpan
  congr 1
  ext x
  exact List.mem_ofFn' cols x

open scoped BigOperators

private theorem eval_sum {α : Type*} (q : α → K) {k : ℕ}
    (p : Fin k → PolyExpr K α) :
    (PolyExpr.sum k p).eval q = ∑ i, (p i).eval q := by
  induction k with
  | zero => simp [PolyExpr.sum, PolyExpr.eval]
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    simp only [PolyExpr.sum, List.ofFn_succ, List.foldr_cons, PolyExpr.eval]
    rw [← ih]
    rfl

private theorem eval_ad (a : Constants K n)
    (ha : ∀ i j k, a i j k = b.repr ⁅b i, b j⁆ k)
    {α : Type*} (q : α → K) (i : Fin n) (p : Fin n → PolyExpr K α) :
    b.equivFun.symm (fun k => (adTerm a i p k).eval q) =
      ⁅b i, b.equivFun.symm (fun j => (p j).eval q)⁆ := by
  apply b.equivFun.injective
  ext k
  simp only [LinearEquiv.apply_symm_apply, adTerm, eval_sum, PolyExpr.eval]
  let z := b.equivFun.symm (fun j => (p j).eval q)
  change (∑ j, a i j k * (p j).eval q) = b.repr ⁅b i, z⁆ k
  have hz : ∀ j, b.repr z j = (p j).eval q := by
    intro j
    exact congrFun (b.equivFun.apply_symm_apply _) j
  conv_rhs => rw [← b.sum_repr z, lie_sum]
  simp [ha, lie_smul, hz, mul_comm]

private theorem eval_close (a : Constants K n)
    (ha : ∀ i j k, a i j k = b.repr ⁅b i, b j⁆ k)
    {α : Type*} (q : α → K) (cs : List (Fin n → PolyExpr K α)) (k : ℕ) :
    (closeTerms a cs k).map (fun p => b.equivFun.symm (fun j => (p j).eval q)) =
      closeColumns b (cs.map fun p => b.equivFun.symm (fun j => (p j).eval q)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [closeTerms, closeColumns, enlargeColumns, List.map_append, ih,
      List.map_flatten, List.map_ofFn]
    congr 2
    apply congrArg List.ofFn
    funext i
    change List.map _ (List.map (adTerm a i) (closeTerms a cs k)) = _
    rw [← ih, List.map_map, List.map_map]
    congr 1
    funext p
    exact eval_ad b a ha q i p

private noncomputable def form (q : Fin n → K) (x : L) : K :=
  ∑ i, q i * b.repr x i

private theorem form_linear (q : Fin n → K) : ∃ f : L →ₗ[K] K, ∀ x, f x = form b q x := by
  refine ⟨∑ i, q i • (Finsupp.lapply i).comp b.repr.toLinearMap, ?_⟩
  intro x
  simp [form, smul_eq_mul]

private theorem linear_form (f : L →ₗ[K] K) (x : L) : f x = form b (fun i => f (b i)) x := by
  calc
    f x = f (∑ i, b.repr x i • b i) := congrArg f (b.sum_repr x).symm
    _ = _ := by
      simp only [map_sum, map_smul, smul_eq_mul, form]
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

private theorem separate (W : Submodule K L) (x : L) (hx : x ∉ W) :
    ∃ f : L →ₗ[K] K, (∀ y ∈ W, f y = 0) ∧ f x = 1 := by
  classical
  let Q := L ⧸ W
  let y : Q := W.mkQ x
  have hy : y ≠ 0 := by simpa [y, Q] using hx
  let v := Module.Basis.ofVectorSpace K Q
  obtain ⟨i, hi⟩ : ∃ i, v.repr y i ≠ 0 := by
    by_contra! h
    exact hy (v.repr.injective (by ext j; simp [h j]))
  let f : Q →ₗ[K] K := (v.repr y i)⁻¹ • (Finsupp.lapply i).comp v.repr.toLinearMap
  refine ⟨f.comp W.mkQ, ?_, ?_⟩
  · intro z hz
    have hz' : W.mkQ z = 0 := by simpa using hz
    simp [hz']
  · change f y = 1
    simp [f, hi, smul_eq_mul]

private theorem annihilates_span (f : L →ₗ[K] K) {s : Set L} :
    (∀ z ∈ s, f z = 0) ↔ ∀ z ∈ Submodule.span K s, f z = 0 := by
  constructor
  · intro h
    have hle : Submodule.span K s ≤ LinearMap.ker f :=
      Submodule.span_le.mpr (fun z hz => LinearMap.mem_ker.mpr (h z hz))
    exact fun z hz => LinearMap.mem_ker.mp (hle hz)
  · exact fun h z hz => h z (Submodule.subset_span hz)

private theorem span_sum_iff {r : ℕ} (p : Fin r → L) (z : L) :
    z ∈ Submodule.span K (Set.range p) ↔ ∃ a : Fin r → K, z = ∑ i, a i • p i := by
  rw [← Finsupp.range_linearCombination, LinearMap.mem_range]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [← ha, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
    simp
  · rintro ⟨a, rfl⟩
    refine ⟨Finsupp.equivFunOnFinite.symm a, ?_⟩
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype]
    · simp
    · simp

private def equations {α : Type*} (q : α → K) (S : System K α) : Prop :=
  ∀ e ∈ S, e.1.eval q = e.2.eval q

@[local simp] private theorem equations_append {α : Type*} (q : α → K) (S T : System K α) :
    equations q (S ++ T) ↔ equations q S ∧ equations q T := by
  simp [equations, or_imp, forall_and]

@[local simp] private theorem equations_flatten {α : Type*} (q : α → K) (S : List (System K α)) :
    equations q S.flatten ↔ ∀ T ∈ S, equations q T := by
  simp only [equations, List.mem_flatten]
  aesop

private theorem equations_flatten_ofFn {α : Type*} (q : α → K) {k : ℕ}
    (f : Fin k → System K α) :
    equations q (List.ofFn f).flatten ↔ ∀ i, equations q (f i) := by
  rw [equations_flatten]
  constructor
  · exact fun h i => h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  · intro h T hT
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hT
    exact h i

@[local simp] private theorem equations_ofFn {α : Type*} (q : α → K) {k : ℕ}
    (f : Fin k → PolyExpr K α × PolyExpr K α) :
    equations q (List.ofFn f) ↔ ∀ i, (f i).1.eval q = (f i).2.eval q := by
  simp [equations, List.mem_ofFn]

@[local simp] private theorem equations_map {α β : Type*} (q : α → K) (s : List β)
    (f : β → PolyExpr K α × PolyExpr K α) :
    equations q (s.map f) ↔ ∀ i ∈ s, (f i).1.eval q = (f i).2.eval q := by
  simp [equations]

@[local simp] private theorem equations_single {α : Type*} (q : α → K)
    (e : PolyExpr K α × PolyExpr K α) :
    equations q [e] ↔ e.1.eval q = e.2.eval q := by
  simp [equations]

@[local simp] private theorem equations_pair {α : Type*} (q : α → K)
    (e f : PolyExpr K α × PolyExpr K α) :
    equations q [e, f] ↔ e.1.eval q = e.2.eval q ∧ f.1.eval q = f.2.eval q := by
  simp [equations, or_imp, forall_and]

private theorem repr_equivFun_symm (x : Fin n → K) (i : Fin n) :
    b.repr (b.equivFun.symm x) i = x i := congrFun (b.equivFun.apply_symm_apply x) i

private theorem repr_sum_smul {r : ℕ} (v : Fin r → L) (q : Fin r → K) (k : Fin n) :
    b.repr (∑ i, q i • v i) k = ∑ i, q i * b.repr (v i) k := by
  change b.equivFun (∑ i, q i • v i) k = _
  rw [map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

private theorem good_iff (a : Constants K n)
    (ha : ∀ i j k, a i j k = b.repr ⁅b i, b j⁆ k)
    {m : ℕ} (C : Columns K n) (v : Fin m → Fin n → K) :
    Solvable (goodSystem a C v) ↔
      (∃ J : LieIdeal K L, J.toSubmodule = decode b C ∧ J ≠ ⊤ ∧
        ∀ i, b.equivFun.symm (v i) ∈ J) := by
  classical
  let c : Fin n → L := fun j => b.equivFun.symm (C j)
  let W := decode b C
  change (∃ q, equations q (goodSystem a C v)) ↔ _
  simp only [goodSystem, equations_append, equations_flatten_ofFn, equations_ofFn,
    dotTerm, eval_sum, PolyExpr.eval, equations_single]
  constructor
  · rintro ⟨q, ⟨⟨hbr, hv⟩, hf⟩, h1⟩
    have hW (i j : Fin n) : ⁅b i, c j⁆ ∈ W := by
      apply (span_sum_iff c _).2
      refine ⟨fun r => q (.inl (i, j, r)), ?_⟩
      apply b.equivFun.injective
      ext k
      have e := congrFun (congrArg (fun z => b.equivFun z)
        (eval_ad b a ha q i (fun t => PolyExpr.const (α := GoodVars n m) (C j t)))) k
      change b.repr ⁅b i, c j⁆ k = b.repr (∑ r, q (.inl (i, j, r)) • c r) k
      rw [repr_sum_smul]
      simp only [c, repr_equivFun_symm]
      change b.repr (b.equivFun.symm _) k = b.repr _ k at e
      rw [repr_equivFun_symm] at e
      exact e.symm.trans (hbr i j k)
    have hfix : enlarge b W = W := by
      rw [show W = columnSpan (K := K) (List.ofFn c) by exact (span_ofFn c).symm,
        ← span_enlargeColumns]
      apply le_antisymm _ (by
        rw [span_enlargeColumns]
        exact le_enlarge b _)
      apply Submodule.span_le.mpr
      intro z hz
      change z ∈ enlargeColumns b (List.ofFn c) at hz
      simp only [enlargeColumns, List.mem_append, List.mem_flatten] at hz
      rcases hz with hz | ⟨zs, hzs, hz⟩
      · exact Submodule.subset_span hz
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hzs
        obtain ⟨y, hy, he⟩ := List.mem_map.mp hz
        obtain ⟨j, hj⟩ := List.mem_ofFn.mp hy
        rw [← he, ← hj, span_ofFn]
        exact hW i j
    obtain ⟨J, hJ⟩ := ideal_of_fixed b W hfix
    refine ⟨J, hJ, ?_, ?_⟩
    · intro ht
      obtain ⟨f, ef⟩ := form_linear b (fun i => q (.inr (.inr (.inl i))))
      have hzero : ∀ z ∈ W, f z = 0 := (annihilates_span f).mp (by
        rintro _ ⟨j, rfl⟩
        simpa only [ef, form, c, repr_equivFun_symm] using hf j)
      let y := b.equivFun.symm (fun i => q (.inr (.inr (.inr i))))
      have hy : f y = 1 := by simpa only [ef, form, y, repr_equivFun_symm] using h1
      have : y ∈ W := by simp [← hJ, ht]
      exact zero_ne_one ((hzero y this).symm.trans hy)
    · intro i
      change b.equivFun.symm (v i) ∈ J.toSubmodule
      rw [hJ]
      apply (span_sum_iff c _).2
      refine ⟨fun r => q (.inr (.inl (i, r))), ?_⟩
      apply b.equivFun.injective
      ext k
      change b.repr (b.equivFun.symm (v i)) k =
        b.repr (∑ r, q (.inr (.inl (i, r))) • c r) k
      simpa only [repr_sum_smul, c, repr_equivFun_symm] using hv i k
  · rintro ⟨J, hJ, hp, hv⟩
    have hc (j) : c j ∈ J := by
      change c j ∈ J.toSubmodule
      rw [hJ]
      exact Submodule.subset_span ⟨j, rfl⟩
    have hbr (i j) : ∃ f : Fin n → K, ⁅b i, c j⁆ = ∑ r, f r • c r := by
      apply (span_sum_iff c _).mp
      change _ ∈ decode b C
      rw [← hJ]
      exact J.lie_mem (hc j)
    have hgen (j : Fin m) : ∃ f : Fin n → K, b.equivFun.symm (v j) = ∑ r, f r • c r := by
      apply (span_sum_iff c _).mp
      change _ ∈ decode b C
      rw [← hJ]
      exact hv j
    choose d hd using hbr
    choose e he using hgen
    have hne : W ≠ ⊤ := fun h => hp ((LieSubmodule.toSubmodule_eq_top J).mp (hJ.trans h))
    obtain ⟨y, hy⟩ : ∃ y : L, y ∉ W := by
      by_contra! h
      exact hne (top_unique fun z _ => h z)
    obtain ⟨f, hf, hfy⟩ := separate W y hy
    let q : GoodVars n m → K :=
      Sum.elim (fun t => d t.1 t.2.1 t.2.2)
        (Sum.elim (fun t => e t.1 t.2) (Sum.elim (fun i => f (b i)) (fun i => b.repr y i)))
    refine ⟨q, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro i j k
      have h := congrFun (congrArg (fun z => b.equivFun z) (hd i j)) k
      have eq := congrFun (congrArg (fun z => b.equivFun z)
        (eval_ad b a ha q i (fun t => PolyExpr.const (α := GoodVars n m) (C j t)))) k
      change b.repr (b.equivFun.symm _) k = b.repr _ k at eq
      change b.repr _ k = b.repr (∑ r, d i j r • c r) k at h
      have heq := eq.trans h
      simpa only [q, Sum.elim_inl, c, repr_equivFun_symm, repr_sum_smul, PolyExpr.eval]
        using heq
    · intro i k
      have h := congrFun (congrArg (fun z => b.equivFun z) (he i)) k
      change b.repr (b.equivFun.symm (v i)) k = b.repr (∑ r, e i r • c r) k at h
      simpa only [q, Sum.elim_inl, Sum.elim_inr, c, repr_equivFun_symm, repr_sum_smul] using h
    · intro j
      have h := hf (c j) (Submodule.subset_span ⟨j, rfl⟩)
      rw [linear_form b] at h
      simpa only [q, Sum.elim_inl, Sum.elim_inr, form, c, repr_equivFun_symm] using h
    · rw [linear_form b] at hfy
      simpa only [q, Sum.elim_inl, Sum.elim_inr, form] using hfy

private theorem bad_iff (a : Constants K n)
    (ha : ∀ i j k, a i j k = b.repr ⁅b i, b j⁆ k) (C : Columns K n) :
    Solvable (badSystem a C) ↔
      ∃ x ∉ decode b C, close b (decode b C ⊔ Submodule.span K {x}) n ≠ ⊤ := by
  classical
  let c : Fin n → L := fun j => b.equivFun.symm (C j)
  let W := decode b C
  let T (x : L) := closeColumns b (x :: List.ofFn c) n
  have hT (x : L) : columnSpan (K := K) (T x) = close b (W ⊔ Submodule.span K {x}) n := by
    simp only [T, span_closeColumns, span_cons, span_ofFn, W, c, decode]
  have spec (q : BadVars n → K) :
      equations q (badSystem a C) ↔
        let x := b.equivFun.symm (fun i => q (.inl i))
        let f := fun i => q (.inr (.inl i))
        let g := fun i => q (.inr (.inr (.inl i)))
        let y := b.equivFun.symm (fun i => q (.inr (.inr (.inr i))))
        (((∀ j, form b f (c j) = 0) ∧ (∀ z ∈ T x, form b g z = 0)) ∧
          form b f x = 1 ∧ form b g y = 1) := by
    simp only [badSystem, equations_append, equations_ofFn, equations_map, dotTerm, eval_sum,
      PolyExpr.eval, equations_pair]
    have e := eval_close b a ha q
      ((fun i => PolyExpr.var (.inl i)) :: List.ofFn (fun j i => PolyExpr.const (C j i))) n
    simp only [List.map_cons, List.map_ofFn, Function.comp_def, PolyExpr.eval] at e
    change _ = T (b.equivFun.symm (fun i => q (.inl i))) at e
    simp only [form, c, repr_equivFun_symm]
    rw [← e]
    simp only [List.mem_map, forall_exists_index, and_imp]
    constructor
    · rintro ⟨⟨hc, hz⟩, h⟩
      refine ⟨⟨hc, ?_⟩, h⟩
      rintro _ p hp rfl
      simpa only [repr_equivFun_symm] using hz p hp
    · rintro ⟨⟨hc, hz⟩, h⟩
      refine ⟨⟨hc, ?_⟩, h⟩
      intro p hp
      simpa only [repr_equivFun_symm] using hz _ p hp rfl
  change (∃ q, equations q (badSystem a C)) ↔ _
  simp only [spec]
  constructor
  · rintro ⟨q, ⟨hf, hg⟩, hfx, hgy⟩
    let x := b.equivFun.symm (fun i => q (.inl i))
    let y := b.equivFun.symm (fun i => q (.inr (.inr (.inr i))))
    obtain ⟨f, ef⟩ := form_linear b (fun i => q (.inr (.inl i)))
    obtain ⟨g, eg⟩ := form_linear b (fun i => q (.inr (.inr (.inl i))))
    refine ⟨x, ?_, ?_⟩
    · have hz : ∀ z ∈ W, f z = 0 := (annihilates_span f).mp (by
        rintro _ ⟨j, rfl⟩
        exact (ef _).trans (hf j))
      intro hx
      exact zero_ne_one ((hz x hx).symm.trans ((ef _).trans hfx))
    · rw [← hT]
      have hz : ∀ z ∈ columnSpan (T x), g z = 0 :=
        (annihilates_span g).mp (fun z hz => (eg _).trans (hg z hz))
      intro ht
      have hy : y ∈ columnSpan (K := K) (T x) := by simp [ht]
      exact zero_ne_one ((hz y hy).symm.trans ((eg _).trans hgy))
  · rintro ⟨x, hx, hh⟩
    rw [← hT] at hh
    obtain ⟨y, hy⟩ : ∃ y : L, y ∉ columnSpan (K := K) (T x) := by
      by_contra! h
      exact hh (top_unique fun z _ => h z)
    obtain ⟨f, hf, hfx⟩ := separate W x hx
    obtain ⟨g, hg, hgy⟩ := separate (columnSpan (T x)) y hy
    let q : BadVars n → K :=
      Sum.elim (fun i => b.repr x i)
        (Sum.elim (fun i => f (b i)) (Sum.elim (fun i => g (b i)) (fun i => b.repr y i)))
    have xx : b.equivFun.symm (fun i => b.repr x i) = x := b.equivFun.symm_apply_apply x
    have yy : b.equivFun.symm (fun i => b.repr y i) = y := b.equivFun.symm_apply_apply y
    refine ⟨q, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro j
      exact (linear_form b f _).symm.trans (hf _ (Submodule.subset_span ⟨j, rfl⟩))
    · intro z hz
      change z ∈ T (b.equivFun.symm (fun i => b.repr x i)) at hz
      rw [xx] at hz
      exact (linear_form b g z).symm.trans (hg z (Submodule.subset_span hz))
    · change form b (fun i => f (b i)) (b.equivFun.symm fun i => b.repr x i) = 1
      rw [xx, ← linear_form b]
      exact hfx
    · change form b (fun i => g (b i)) (b.equivFun.symm fun i => b.repr y i) = 1
      rw [yy, ← linear_form b]
      exact hgy

private theorem family_correct (a : Constants K n)
    (ha : ∀ i j k, a i j k = b.repr ⁅b i, b j⁆ k)
    {m : ℕ} (v : Fin m → Fin n → K) :
    family b a v =
      {W | ∃ J : LieIdeal K L, IsCoatom J ∧ (∀ i, b.equivFun.symm (v i) ∈ J) ∧
        J.toSubmodule = W} := by
  classical
  ext W
  change (∃ C, decode b C = W ∧ Solvable (goodSystem a C v) ∧ ¬Solvable (badSystem a C)) ↔ _
  simp only [good_iff b a ha, bad_iff b a ha, not_exists, not_and, not_not]
  constructor
  · rintro ⟨C, rfl, ⟨J, hJ, hp, hv⟩, htest⟩
    refine ⟨J, SetLike.isCoatom_iff.mpr ⟨hp, ?_⟩, hv, hJ⟩
    intro H x hJH hx hxH
    apply (LieSubmodule.toSubmodule_eq_top H).mp
    apply top_unique
    rw [← htest x (by rwa [← hJ])]
    apply close_le b _ H _
    rw [← hJ]
    exact sup_le hJH (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxH))
  · rintro ⟨J, hJ, hv, rfl⟩
    obtain ⟨cols, hcols⟩ := span_columns b J.toSubmodule
    let C : Columns K n := fun j i => b.repr (cols j) i
    have hC : J.toSubmodule = decode b C := by
      rw [hcols]
      simp [decode, C, show ∀ j, b.equivFun.symm (fun i => b.repr (cols j) i) = cols j
        from fun j => b.equivFun.symm_apply_apply (cols j)]
    refine ⟨C, hC.symm, ⟨J, hC, hJ.ne_top, hv⟩, ?_⟩
    rw [← hC]
    intro x hx
    let S := J.toSubmodule ⊔ Submodule.span K {x}
    obtain ⟨H, hH⟩ := ideal_of_fixed b (close b S n) (close_stable b S)
    have hS : S ≤ H.toSubmodule := by
      rw [hH]
      exact close_mono b S (Nat.zero_le n)
    have hJH : J ≤ H := (le_sup_left : J.toSubmodule ≤ S).trans hS
    have hxS : x ∈ S :=
      (le_sup_right : Submodule.span K {x} ≤ S) (Submodule.subset_span (Set.mem_singleton x))
    have htop := (SetLike.isCoatom_iff.mp hJ).2 H x hJH hx (hS hxS)
    exact hH ▸ (LieSubmodule.toSubmodule_eq_top H).mpr htop

private theorem finiteSolver_correct [Fintype K] [DecidableEq K] :
    SolverCorrect (finiteSolver (K := K)) := by
  intro α _ _ S
  simp [finiteSolver, Solvable, Finset.card_pos, Finset.Nonempty]

private theorem keep_correct {m : ℕ} (v : Fin m → Fin n → K) (a : Constants K n)
    (solve : Solver K) (h : SolverCorrect solve) :
    family b a v = {W | ∃ C, decode b C = W ∧ keep solve a v C = true} := by
  ext W
  change (∃ C, decode b C = W ∧ Solvable (goodSystem a C v) ∧ ¬Solvable (badSystem a C)) ↔ _
  simp only [keep, Set.mem_ofPred_eq, Bool.and_eq_true]
  apply exists_congr
  intro C
  rw [h]
  have hb : (!solve (badSystem a C)) = true ↔ ¬ Solvable (badSystem a C) := by
    have eq := h (badSystem a C)
    cases hs : solve (badSystem a C) <;> simp_all
  rw [hb]

private theorem eval_polynomial {α : Type*} (v : α → K) (p : PolyExpr K α) :
    MvPolynomial.eval v p.polynomial = p.eval v := by
  induction p <;> simp_all [PolyExpr.polynomial, PolyExpr.eval]

private theorem solvable_iff_proper [IsAlgClosed K] {α : Type*} [Fintype α]
    (S : System K α) : Solvable S ↔ equationIdeal S ≠ ⊤ := by
  classical
  have eq (v : α → K) : equations v S ↔ v ∈ MvPolynomial.zeroLocus K (equationIdeal S) := by
    change (∀ e ∈ S, e.1.eval v = e.2.eval v) ↔
      ∀ p ∈ equationIdeal S, MvPolynomial.aeval v p = 0
    constructor
    · intro h p hp
      have hle : equationIdeal S ≤ RingHom.ker (MvPolynomial.eval v) := by
        apply Ideal.span_le.mpr
        intro q hq
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
        simpa [RingHom.mem_ker, eval_polynomial, sub_eq_zero] using h e he
      simpa [MvPolynomial.aeval_def] using RingHom.mem_ker.mp (hle hp)
    · intro h e he
      have hz := h (e.1.polynomial - e.2.polynomial)
        (Ideal.subset_span (List.mem_map.mpr ⟨e, he, rfl⟩))
      simpa [MvPolynomial.aeval_def, eval_polynomial, sub_eq_zero] using hz
  constructor
  · rintro ⟨v, hv⟩ ht
    have hx := (eq v).mp hv
    have hm : (1 : MvPolynomial α K) ∈ equationIdeal S := by simp [ht]
    have h1 := hx 1 hm
    change MvPolynomial.aeval v (1 : MvPolynomial α K) = 0 at h1
    simp at h1
  · intro h
    obtain ⟨J, hJ, hle⟩ := Ideal.exists_le_maximal (equationIdeal S) h
    obtain ⟨v, hv⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal K hJ
    exact ⟨v, (eq v).mpr (fun p hp => by
      have hm := hle hp
      rw [hv] at hm
      exact (MvPolynomial.mem_vanishingIdeal_singleton_iff v p).mp hm)⟩


end

theorem OMA.solution : type_of% @OMA.S_mo_194277.main := by
  intro K L _ _ _ n b a ha
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using family_correct b a ha (m := 0) Fin.elim0
  · intro I m v hv
    rw [family_correct b a ha v]
    ext W
    have eq (J : LieIdeal K L) : (∀ i, b.equivFun.symm (v i) ∈ J) ↔ I ≤ J := by
      change (∀ i, b.equivFun.symm (v i) ∈ J.toSubmodule) ↔ _
      rw [← LieSubmodule.toSubmodule_le_toSubmodule, ← hv, Submodule.span_le]
      exact Set.range_subset_iff.symm
    simp only [Set.mem_ofPred_eq, eq]
  · exact fun v solve h => keep_correct b v a solve h
  · intro _ _ m v
    rw [keep_correct b v a finiteSolver finiteSolver_correct]
    ext W
    simp only [Set.mem_ofPred_eq, finiteOutput, Finset.mem_filter, Finset.mem_univ, true_and]
    exact exists_congr fun _ => and_comm
  · intro _ m v
    classical
    ext W
    simp only [family, Set.mem_ofPred_eq, solvable_iff_proper, not_ne_iff]

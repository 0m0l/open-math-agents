import OMAStatements.S_mo_325608

/- The crux is affine base change for the presented forms. For every K and L
in Type u with Field K, CharZero K, Field L and Algebra K L, every pair of
commutative rings A and B in Type u with Algebra K A, Algebra L B, Algebra K B
and IsScalarTower K L B, every L-algebra equivalence e from L ⊗[K] A to B,
and every p : ℕ, there is an L-linear equivalence from L ⊗[K] Forms K A p
to Forms L B p. For every l : L, a : A and t : Fin p → A it sends
l ⊗ₜ[K] qSymbol K A a t to l • qSymbol L B (r a) (r ∘ t),
where r a = e (1 ⊗ₜ[K] a) and Forms denotes the quotient by formRelations. -/

open OMA.S_mo_325608 AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped BigOperators TensorProduct

universe u

namespace OMA.DeRhamProof

section Forms

variable {K L A B : Type u} [Field K] [Field L] [Algebra K L]
  [CommRing A] [Algebra K A] [CommRing B] [Algebra L B]

abbrev Forms (K A : Type u) [Field K] [CommRing A] [Algebra K A] (p : ℕ) :=
  FormSymbols K A p ⧸ formRelations K A p

noncomputable def qSymbol (K A : Type u) [Field K] [CommRing A] [Algebra K A]
    {p : ℕ} (a : A) (t : Fin p → A) : Forms K A p :=
  (formRelations K A p).mkQ (symbol K a t)

theorem mkQ_symbol (K A : Type u) [Field K] [CommRing A] [Algebra K A]
    (a : A) (t : Fin p → A) :
    (formRelations K A p).mkQ (symbol K a t) = qSymbol K A a t := rfl

theorem qSymbol_add_coeff (a b : A) (t : Fin p → A) :
    qSymbol K A (a + b) t = qSymbol K A a t + qSymbol K A b t := by
  have h : symbol K (a + b) t - symbol K a t - symbol K b t ∈ formRelations K A p :=
    Submodule.subset_span (Or.inl ⟨a, b, t, rfl⟩)
  have := (Submodule.Quotient.mk_eq_zero (p := formRelations K A p)).2 h
  change (formRelations K A p).mkQ _ = 0 at this
  simpa only [map_sub, map_add, sub_sub, sub_eq_zero, qSymbol] using this

theorem qSymbol_smul_coeff (c : K) (a : A) (t : Fin p → A) :
    qSymbol K A (c • a) t = c • qSymbol K A a t := by
  have h : symbol K (c • a) t - c • symbol K a t ∈ formRelations K A p :=
    Submodule.subset_span (Or.inr (Or.inl ⟨c, a, t, rfl⟩))
  have := (Submodule.Quotient.mk_eq_zero (p := formRelations K A p)).2 h
  change (formRelations K A p).mkQ _ = 0 at this
  simpa only [map_sub, map_smul, sub_eq_zero, qSymbol] using this

theorem qSymbol_add_slot (a b c : A) (t : Fin p → A) (i : Fin p) :
    qSymbol K A a (Function.update t i (b + c)) =
      qSymbol K A a (Function.update t i b) + qSymbol K A a (Function.update t i c) := by
  have h : symbol K a (Function.update t i (b + c)) -
      symbol K a (Function.update t i b) - symbol K a (Function.update t i c) ∈
      formRelations K A p :=
    Submodule.subset_span (Or.inr (Or.inr (Or.inl ⟨a, b, c, t, i, rfl⟩)))
  have := (Submodule.Quotient.mk_eq_zero (p := formRelations K A p)).2 h
  change (formRelations K A p).mkQ _ = 0 at this
  simpa only [map_sub, map_add, sub_sub, sub_eq_zero, qSymbol] using this

theorem qSymbol_smul_slot (r : K) (a b : A) (t : Fin p → A) (i : Fin p) :
    qSymbol K A a (Function.update t i (r • b)) =
      r • qSymbol K A a (Function.update t i b) := by
  have h : symbol K a (Function.update t i (r • b)) -
      r • symbol K a (Function.update t i b) ∈ formRelations K A p :=
    Submodule.subset_span (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, a, b, t, i, rfl⟩))))
  have := (Submodule.Quotient.mk_eq_zero (p := formRelations K A p)).2 h
  change (formRelations K A p).mkQ _ = 0 at this
  simpa only [map_sub, map_smul, sub_eq_zero, qSymbol] using this

theorem qSymbol_leibniz (a b c : A) (t : Fin p → A) (i : Fin p) :
    qSymbol K A a (Function.update t i (b * c)) =
      qSymbol K A (a * b) (Function.update t i c) +
        qSymbol K A (a * c) (Function.update t i b) := by
  have h : symbol K a (Function.update t i (b * c)) -
      symbol K (a * b) (Function.update t i c) -
      symbol K (a * c) (Function.update t i b) ∈ formRelations K A p :=
    Submodule.subset_span (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, c, t, i, rfl⟩)))))
  have := (Submodule.Quotient.mk_eq_zero (p := formRelations K A p)).2 h
  change (formRelations K A p).mkQ _ = 0 at this
  simpa only [map_sub, map_add, sub_sub, sub_eq_zero, qSymbol] using this

theorem qSymbol_repeat (a : A) (t : Fin p → A) (i j : Fin p)
    (hne : i ≠ j) (he : t i = t j) : qSymbol K A a t = 0 :=
  (Submodule.Quotient.mk_eq_zero (p := formRelations K A p)).2 <|
    Submodule.subset_span (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, t, i, j, hne, he, rfl⟩)))))

noncomputable def qSymbolMulti (K A : Type u) [Field K] [CommRing A] [Algebra K A]
    (p : ℕ) : MultilinearMap K (fun _ : Fin (p + 1) => A) (Forms K A p) :=
  MultilinearMap.mk' (fun t => qSymbol K A (t 0) (Fin.tail t)) (fun t i a b => by
    cases i using Fin.cases
    · rw [← Fin.cons_self_tail t]
      simp only [Fin.update_cons_zero, Fin.cons_zero, Fin.tail_cons, qSymbol_add_coeff]
    · rw [← Fin.cons_self_tail t]
      simp only [← Fin.cons_update, Fin.cons_zero, Fin.tail_cons, qSymbol_add_slot]) (fun t i c a => by
    cases i using Fin.cases
    · rw [← Fin.cons_self_tail t]
      simp only [Fin.update_cons_zero, Fin.cons_zero, Fin.tail_cons, qSymbol_smul_coeff]
    · rw [← Fin.cons_self_tail t]
      simp only [← Fin.cons_update, Fin.cons_zero, Fin.tail_cons, qSymbol_smul_slot])

noncomputable def pushForm (r : A →+* B) (p : ℕ) :
    FormSymbols K A p →ₗ[K] FormSymbols L B p :=
  Finsupp.linearCombination K (fun s => symbol L (r s.1) (r ∘ s.2))

omit [Algebra K A] [Algebra L B] in
theorem pushForm_symbol (r : A →+* B) (a : A) (t : Fin p → A) :
    pushForm (K := K) (L := L) r p (symbol K a t) = symbol L (r a) (r ∘ t) := by
  simp [pushForm, symbol, Finsupp.linearCombination_single]

omit [Algebra K A] [Algebra L B] in
theorem pushForm_apply (r : A →+* B) (x : FormSymbols K A p) :
    pushForm (K := K) (L := L) r p x =
      x.sum fun a c => algebraMap K L c • symbol L (r a.1) (r ∘ a.2) := by
  rw [pushForm, Finsupp.linearCombination_apply]
  congr with a c
  rw [algebraMap_smul]

theorem comp_update (r : A → B) (t : Fin p → A) (i : Fin p) (a : A) :
    r ∘ Function.update t i a = Function.update (r ∘ t) i (r a) := by
  ext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Function.update_of_ne h]

theorem pushForm_mem (r : A →+* B)
    (hr : ∀ (k : K) (a : A), r (k • a) = (algebraMap K L k) • r a)
    {x : FormSymbols K A p} (hx : x ∈ formRelations K A p) :
    pushForm (K := K) (L := L) r p x ∈ formRelations L B p := by
  have h : formRelations K A p ≤ LinearMap.ker
      (((formRelations L B p).mkQ.restrictScalars K).comp (pushForm (K := K) (L := L) r p)) := by
    apply Submodule.span_le.mpr
    rintro x (⟨a,b,t,rfl⟩ | ⟨c,a,t,rfl⟩ | ⟨a,b,c,t,i,rfl⟩ | ⟨c,a,b,t,i,rfl⟩ |
      ⟨a,b,c,t,i,rfl⟩ | ⟨a,t,i,j,hij,ht,rfl⟩)
    all_goals
      change (formRelations L B p).mkQ (pushForm (K := K) (L := L) r p _) = 0
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        map_sub, LinearMap.map_smul_of_tower, pushForm_symbol, map_add, map_mul, hr, comp_update, mkQ_symbol,
        qSymbol_add_coeff, qSymbol_add_slot, qSymbol_smul_coeff, qSymbol_smul_slot, qSymbol_leibniz,
        add_sub_cancel_left, sub_self, algebraMap_smul]
    all_goals first | exact qSymbol_repeat _ _ _ _ hij (congrArg r ht) | done
  exact (Submodule.Quotient.mk_eq_zero (p := formRelations L B p)).1 (h hx)

end Forms

section Extension

variable {K L A B N : Type u} [Field K] [Field L] [Algebra K L]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module L B]
  [AddCommGroup N] [Module L N] [Module K N] [IsScalarTower K L N]

noncomputable def extendMulti (e : (L ⊗[K] A) ≃ₗ[L] B)
    {m : ℕ} (F : MultilinearMap K (fun _ : Fin m => A) N) :
    MultilinearMap L (fun _ : Fin m => B) N := by
  classical
  let b := Module.Free.chooseBasis K A
  let bL := (b.baseChange L).map e
  exact (MultilinearMap.fromDFinsuppEquiv (fun _ : Fin m => _) L
    (fun v => MultilinearMap.mkPiRing L (Fin m) (F fun i => b (v i)))).compLinearMap
      (fun _ => (bL.repr.trans (finsuppLequivDFinsupp L)).toLinearMap)

theorem extendMulti_basis (e : (L ⊗[K] A) ≃ₗ[L] B)
    {m : ℕ} (F : MultilinearMap K (fun _ : Fin m => A) N)
    (v : Fin m → Module.Free.ChooseBasisIndex K A) :
    extendMulti e F (fun i => e (1 ⊗ₜ[K] Module.Free.chooseBasis K A (v i))) =
      F (fun i => Module.Free.chooseBasis K A (v i)) := by
  classical
  let b := Module.Free.chooseBasis K A
  let bL := (b.baseChange L).map e
  have h (i : Fin m) : (finsuppLequivDFinsupp L) (bL.repr (e (1 ⊗ₜ[K] b (v i)))) =
      DFinsupp.single (v i) (1 : L) := by
    rw [← Module.Basis.baseChange_apply, ← Module.Basis.map_apply, Module.Basis.repr_self]
    simp
  simp only [extendMulti, MultilinearMap.compLinearMap_apply, LinearEquiv.coe_coe,
    LinearEquiv.trans_apply, LinearEquiv.symm_symm]
  change MultilinearMap.fromDFinsuppEquiv _ L _ (fun i =>
    (finsuppLequivDFinsupp L) (bL.repr (e (1 ⊗ₜ[K] b (v i))))) = _
  simp only [h, MultilinearMap.fromDFinsuppEquiv_single, MultilinearMap.mkPiRing_apply,
    Finset.prod_const_one, one_smul]

theorem extendMulti_pure [Module K B] [IsScalarTower K L B]
    (e : (L ⊗[K] A) ≃ₗ[L] B) {m : ℕ}
    (F : MultilinearMap K (fun _ : Fin m => A) N) (v : Fin m → A) :
    extendMulti e F (fun i => e (1 ⊗ₜ[K] v i)) = F v := by
  let j := (e.toLinearMap.restrictScalars K).comp (TensorProduct.mk K L A 1)
  let G := ((extendMulti e F).restrictScalars K).compLinearMap (fun _ => j)
  have h : G = F :=
    Module.Basis.ext_multilinear (fun _ => Module.Free.chooseBasis K A) (extendMulti_basis e F)
  exact DFunLike.congr_fun h v

theorem multi_ext_pure (e : (L ⊗[K] A) ≃ₗ[L] B) {m : ℕ}
    {F G : MultilinearMap L (fun _ : Fin m => B) N}
    (h : ∀ v : Fin m → A, F (fun i => e (1 ⊗ₜ[K] v i)) =
      G (fun i => e (1 ⊗ₜ[K] v i))) : F = G := by
  apply Module.Basis.ext_multilinear (fun _ =>
    ((Module.Free.chooseBasis K A).baseChange L).map e)
  intro v
  simpa only [Module.Basis.map_apply, Module.Basis.baseChange_apply] using
    h (fun i => Module.Free.chooseBasis K A (v i))

end Extension

section Identities

variable {R C M : Type u} [Field R] [CommRing C] [Algebra R C]
  [AddCommGroup M] [Module R M]

noncomputable def mulSlot {m : ℕ} (F : MultilinearMap R (fun _ : Fin m => C) M)
    (i : Fin m) : MultilinearMap R (fun _ : Fin (m + 1) => C) M :=
  MultilinearMap.mk' (fun v => F (Function.update (Fin.tail v) i (v 0 * v i.succ)))
    (fun v j x y => by
    rw [← Fin.cons_self_tail v]
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.update_cons_zero, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons,
        add_mul, MultilinearMap.map_update_add]
    | succ j =>
      simp only [← Fin.cons_update, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons]
      by_cases h : j = i
      · subst j
        simp only [Function.update_self, Function.update_idem, mul_add,
          MultilinearMap.map_update_add]
      · simp only [Function.update_of_ne (Ne.symm h)]
        rw [Function.update_comm h, Function.update_comm h, Function.update_comm h]
        exact F.map_update_add _ _ _ _) (fun v j c x => by
    rw [← Fin.cons_self_tail v]
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.update_cons_zero, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons,
        smul_mul_assoc, MultilinearMap.map_update_smul]
    | succ j =>
      simp only [← Fin.cons_update, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons]
      by_cases h : j = i
      · subst j
        simp only [Function.update_self, Function.update_idem, mul_smul_comm,
          MultilinearMap.map_update_smul]
      · simp only [Function.update_of_ne (Ne.symm h)]
        rw [Function.update_comm h, Function.update_comm h]
        exact F.map_update_smul _ _ _ _)

theorem mulSlot_apply {m : ℕ} (F : MultilinearMap R (fun _ : Fin m => C) M)
    (i : Fin m) (v : Fin (m + 1) → C) :
    mulSlot F i v = F (Function.update (Fin.tail v) i (v 0 * v i.succ)) := rfl

theorem swap_cons {m : ℕ} (a : C) (t : Fin m → C) (i : Fin m) :
    (Fin.cons a t) ∘ Equiv.swap 0 i.succ = Fin.cons (t i) (Function.update t i a) := by
  ext j
  cases j using Fin.cases with
  | zero => simp
  | succ j =>
    by_cases h : j = i
    · subst j
      simp
    · simp [Equiv.swap_apply_of_ne_of_ne, h]

theorem swap_succ_cons {m : ℕ} (a : C) (t : Fin m → C) (i j : Fin m) :
    (Fin.cons a t) ∘ Equiv.swap i.succ j.succ = Fin.cons a (t ∘ Equiv.swap i j) := by
  ext k
  cases k using Fin.cases with
  | zero => rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm (Fin.succ_ne_zero _))
      (Ne.symm (Fin.succ_ne_zero _)), Fin.cons_zero, Fin.cons_zero]
  | succ k =>
    by_cases hik : k = i
    · subst k
      simp
    · by_cases hjk : k = j
      · subst k
        simp
      · simp [Equiv.swap_apply_of_ne_of_ne, hik, hjk]

theorem qSymbolMulti_cons (a : C) (t : Fin p → C) :
    qSymbolMulti R C p (Fin.cons a t) = qSymbol R C a t := by
  simp [qSymbolMulti]

noncomputable def qSymbolAlt (a : C) (p : ℕ) : C [⋀^Fin p]→ₗ[R] Forms R C p where
  toMultilinearMap := (qSymbolMulti R C p).curryLeft a
  map_eq_zero_of_eq' t i j he hne := by
    change qSymbolMulti R C p (Fin.cons a t) = 0
    rw [qSymbolMulti_cons]
    exact qSymbol_repeat a t i j hne he

theorem qSymbol_swap (a : C) (t : Fin p → C) (i j : Fin p) (hne : i ≠ j) :
    qSymbol R C a (t ∘ Equiv.swap i j) = - qSymbol R C a t := by
  simpa [qSymbolAlt, MultilinearMap.curryLeft_apply, qSymbolMulti_cons] using
    (qSymbolAlt (R := R) a p).map_swap t hne

theorem mulSlot_qSymbol (i : Fin p) :
    mulSlot (qSymbolMulti R C p) i.succ =
      mulSlot (qSymbolMulti R C p) 0 +
        (mulSlot (qSymbolMulti R C p) 0).domDomCongr (Equiv.swap 0 i.succ.succ) := by
  apply MultilinearMap.ext
  intro v
  suffices H : ∀ (a b : C) (t : Fin p → C),
      mulSlot (qSymbolMulti R C p) i.succ (Fin.cons b (Fin.cons a t)) =
      (mulSlot (qSymbolMulti R C p) 0 +
        (mulSlot (qSymbolMulti R C p) 0).domDomCongr (Equiv.swap 0 i.succ.succ))
          (Fin.cons b (Fin.cons a t)) by
    simpa only [Fin.cons_self_tail] using H ((Fin.tail v) 0) (v 0) (Fin.tail (Fin.tail v))
  intro a b t
  simp only [MultilinearMap.add_apply, MultilinearMap.domDomCongr_apply]
  change _ = mulSlot (qSymbolMulti R C p) 0 _ +
      mulSlot (qSymbolMulti R C p) 0 ((Fin.cons b (Fin.cons a t)) ∘ Equiv.swap 0 i.succ.succ)
  rw [swap_cons]
  simp only [mulSlot_apply, Fin.cons_zero, Fin.cons_succ, Fin.cons_one, Fin.tail_cons, ← Fin.cons_update,
    Fin.update_cons_zero, qSymbolMulti_cons, Fin.succ_zero_eq_one]
  rw [mul_comm b a, mul_comm (t i) a]
  simpa only [Function.update_eq_self] using (qSymbol_leibniz a b (t i) t i)

end Identities

section Comparison

variable {K L A B : Type u} [Field K] [CharZero K] [Field L] [Algebra K L]
  [CommRing A] [Algebra K A] [CommRing B] [Algebra L B]
  [Algebra K B] [IsScalarTower K L B]

noncomputable def scalarRingHom (e : (L ⊗[K] A) ≃ₐ[L] B) : A →ₐ[K] B :=
  ((e.restrictScalars K).toAlgHom).comp Algebra.TensorProduct.includeRight

theorem scalarRingHom_apply (e : (L ⊗[K] A) ≃ₐ[L] B) (a : A) :
    scalarRingHom e a = e (1 ⊗ₜ[K] a) := rfl

theorem scalarRingHom_smul (e : (L ⊗[K] A) ≃ₐ[L] B) (k : K) (a : A) :
    scalarRingHom e (k • a) = algebraMap K L k • scalarRingHom e a := by
  rw [map_smul, algebraMap_smul]

noncomputable def pushQ (r : A →+* B)
    (hr : ∀ (k : K) (a : A), r (k • a) = (algebraMap K L k) • r a) (p : ℕ) :
    Forms K A p →ₗ[K] Forms L B p :=
  (formRelations K A p).liftQ
    (((formRelations L B p).mkQ.restrictScalars K).comp (pushForm (K := K) (L := L) r p))
    (fun _ hx => (Submodule.Quotient.mk_eq_zero (p := formRelations L B p)).2
      (pushForm_mem r hr hx))

theorem pushQ_qSymbol (r : A →+* B)
    (hr : ∀ (k : K) (a : A), r (k • a) = (algebraMap K L k) • r a)
    (a : A) (t : Fin p → A) :
    pushQ r hr p (qSymbol K A a t) = qSymbol L B (r a) (r ∘ t) := by
  change (formRelations L B p).mkQ (pushForm (K := K) (L := L) r p (symbol K a t)) = _
  rw [pushForm_symbol]
  rfl

theorem forms_linear_ext {R C M : Type u} [Field R] [CommRing C] [Algebra R C]
    [AddCommGroup M] [Module R M] {f g : Forms R C p →ₗ[R] M}
    (h : ∀ a t, f (qSymbol R C a t) = g (qSymbol R C a t)) : f = g := by
  have H : f.comp (formRelations R C p).mkQ = g.comp (formRelations R C p).mkQ := by
    apply Finsupp.lhom_ext
    rintro ⟨a,t⟩ c
    have hs : (Finsupp.single (a, t) c : FormSymbols R C p) = c • symbol R a t := by
      simp [symbol, Finsupp.smul_single]
    rw [hs, map_smul, map_smul]
    exact congrArg (c • ·) (h a t)
  exact LinearMap.ext fun x => by
    obtain ⟨y, rfl⟩ := (formRelations R C p).mkQ_surjective x
    exact LinearMap.congr_fun H y

noncomputable def inverseMulti (e : (L ⊗[K] A) ≃ₐ[L] B) (p : ℕ) :
    MultilinearMap L (fun _ : Fin (p + 1) => B) (L ⊗[K] Forms K A p) :=
  extendMulti e.toLinearEquiv
    ((TensorProduct.mk K L (Forms K A p) 1).compMultilinearMap (qSymbolMulti K A p))

theorem inverseMulti_pure (e : (L ⊗[K] A) ≃ₐ[L] B) (v : Fin (p + 1) → A) :
    inverseMulti e p (fun i => scalarRingHom e (v i)) = 1 ⊗ₜ[K] qSymbolMulti K A p v :=
  extendMulti_pure e.toLinearEquiv _ v

theorem inverseMulti_cons_pure (e : (L ⊗[K] A) ≃ₐ[L] B) (a : A) (t : Fin p → A) :
    inverseMulti e p (Fin.cons (scalarRingHom e a) (scalarRingHom e ∘ t)) =
      1 ⊗ₜ[K] qSymbol K A a t := by
  have H := inverseMulti_pure e (Fin.cons a t)
  simpa only [← Function.comp_def, Fin.comp_cons, qSymbolMulti_cons] using H

theorem inverseMulti_swap (e : (L ⊗[K] A) ≃ₐ[L] B) (i j : Fin p) (hne : i ≠ j) :
    (inverseMulti e p).domDomCongr (Equiv.swap i.succ j.succ) = -inverseMulti e p := by
  apply multi_ext_pure e.toLinearEquiv
  intro v
  change inverseMulti e p (fun k => scalarRingHom e (v (Equiv.swap i.succ j.succ k))) =
    - inverseMulti e p (fun k => scalarRingHom e (v k))
  rw [inverseMulti_pure, inverseMulti_pure, ← Fin.cons_self_tail v]
  change (1 : L) ⊗ₜ[K] qSymbolMulti K A p
      ((Fin.cons (v 0) (Fin.tail v)) ∘ Equiv.swap i.succ j.succ) = _
  rw [swap_succ_cons, qSymbolMulti_cons, qSymbolMulti_cons, qSymbol_swap _ _ _ _ hne,
    TensorProduct.tmul_neg]

theorem inverseMulti_repeat (e : (L ⊗[K] A) ≃ₐ[L] B) (a : B) (t : Fin p → B)
    (i j : Fin p) (hne : i ≠ j) (he : t i = t j) :
    inverseMulti e p (Fin.cons a t) = 0 := by
  letI : CharZero L := Algebra.charZero_of_charZero K L
  have H := DFunLike.congr_fun (inverseMulti_swap e i j hne) (Fin.cons a t)
  have hswap : t ∘ Equiv.swap i j = t := by
    ext k
    by_cases hi : k = i
    · subst k
      simpa using he.symm
    · by_cases hj : k = j
      · subst k
        simpa using he
      · simp [Equiv.swap_apply_of_ne_of_ne, hi, hj]
  change inverseMulti e p ((Fin.cons a t) ∘ Equiv.swap i.succ j.succ) = -_ at H
  rw [swap_succ_cons, hswap] at H
  have htwo : (2 : L) • inverseMulti e p (Fin.cons a t) = 0 := by
    rw [two_smul]
    exact (congrArg (· + inverseMulti e p (Fin.cons a t)) H).trans (neg_add_cancel _)
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

theorem mulSlot_inverseMulti (e : (L ⊗[K] A) ≃ₐ[L] B) (i : Fin p) :
    mulSlot (inverseMulti e p) i.succ =
      mulSlot (inverseMulti e p) 0 +
        (mulSlot (inverseMulti e p) 0).domDomCongr (Equiv.swap 0 i.succ.succ) := by
  apply multi_ext_pure e.toLinearEquiv
  intro v
  suffices H : ∀ (a b : A) (t : Fin p → A),
      mulSlot (inverseMulti e p) i.succ
        (Fin.cons (scalarRingHom e b) (Fin.cons (scalarRingHom e a) (scalarRingHom e ∘ t))) =
      (mulSlot (inverseMulti e p) 0 +
        (mulSlot (inverseMulti e p) 0).domDomCongr (Equiv.swap 0 i.succ.succ))
        (Fin.cons (scalarRingHom e b) (Fin.cons (scalarRingHom e a) (scalarRingHom e ∘ t))) by
    have hv : (fun j => scalarRingHom e (v j)) =
        Fin.cons (scalarRingHom e (v 0))
          (Fin.cons (scalarRingHom e (Fin.tail v 0)) (scalarRingHom e ∘ Fin.tail (Fin.tail v))) := by
      calc
        _ = scalarRingHom e ∘ Fin.cons (v 0) (Fin.cons (Fin.tail v 0) (Fin.tail (Fin.tail v))) := by
          rw [Fin.cons_self_tail, Fin.cons_self_tail]
          rfl
        _ = _ := by rw [Fin.comp_cons, Fin.comp_cons]
    change mulSlot (inverseMulti e p) i.succ (fun j => scalarRingHom e (v j)) =
      (mulSlot (inverseMulti e p) 0 +
        (mulSlot (inverseMulti e p) 0).domDomCongr (Equiv.swap 0 i.succ.succ))
        (fun j => scalarRingHom e (v j))
    rw [hv]
    exact H ((Fin.tail v) 0) (v 0) (Fin.tail (Fin.tail v))
  intro a b t
  simp only [MultilinearMap.add_apply, MultilinearMap.domDomCongr_apply]
  change _ = mulSlot (inverseMulti e p) 0 _ +
    mulSlot (inverseMulti e p) 0
      ((Fin.cons (scalarRingHom e b) (Fin.cons (scalarRingHom e a) (scalarRingHom e ∘ t))) ∘
        Equiv.swap 0 i.succ.succ)
  rw [swap_cons]
  simp only [mulSlot_apply, Fin.cons_zero, Fin.cons_succ, Fin.cons_one, Fin.tail_cons, ← Fin.cons_update,
    Fin.update_cons_zero, Function.comp_apply, ← map_mul, ← comp_update, inverseMulti_cons_pure]
  rw [← TensorProduct.tmul_add, mul_comm b a, mul_comm (t i) a]
  congr 1
  simpa only [Function.update_eq_self] using (qSymbol_leibniz a b (t i) t i)

theorem inverseMulti_leibniz (e : (L ⊗[K] A) ≃ₐ[L] B) (a b c : B) (t : Fin p → B) (i : Fin p) :
    inverseMulti e p (Fin.cons a (Function.update t i (b * c))) =
      inverseMulti e p (Fin.cons (a * b) (Function.update t i c)) +
        inverseMulti e p (Fin.cons (a * c) (Function.update t i b)) := by
  let t' := Function.update t i c
  have H := DFunLike.congr_fun (mulSlot_inverseMulti e i) (Fin.cons b (Fin.cons a t'))
  simp only [MultilinearMap.add_apply, MultilinearMap.domDomCongr_apply] at H
  change _ = mulSlot (inverseMulti e p) 0 _ +
    mulSlot (inverseMulti e p) 0 ((Fin.cons b (Fin.cons a t')) ∘ Equiv.swap 0 i.succ.succ) at H
  rw [swap_cons] at H
  simpa only [mulSlot_apply, Fin.cons_zero, Fin.cons_succ, Fin.cons_one, Fin.tail_cons, ← Fin.cons_update,
    Fin.update_cons_zero, t', Function.update_self, Function.update_idem, mul_comm b a, mul_comm c a]
    using H

noncomputable def inverseOnSymbols (e : (L ⊗[K] A) ≃ₐ[L] B) (p : ℕ) :
    FormSymbols L B p →ₗ[L] L ⊗[K] Forms K A p :=
  Finsupp.linearCombination L (fun s => inverseMulti e p (Fin.cons s.1 s.2))

theorem inverseOnSymbols_apply (e : (L ⊗[K] A) ≃ₐ[L] B) (a : B) (t : Fin p → B) :
    inverseOnSymbols e p (symbol L a t) = inverseMulti e p (Fin.cons a t) := by
  simp [inverseOnSymbols, symbol, Finsupp.linearCombination_single]

noncomputable def inverseForms (e : (L ⊗[K] A) ≃ₐ[L] B) (p : ℕ) :
    Forms L B p →ₗ[L] L ⊗[K] Forms K A p :=
  (formRelations L B p).liftQ (inverseOnSymbols e p) (by
    apply Submodule.span_le.mpr
    rintro x (⟨a,b,t,rfl⟩ | ⟨c,a,t,rfl⟩ | ⟨a,b,c,t,i,rfl⟩ | ⟨c,a,b,t,i,rfl⟩ |
      ⟨a,b,c,t,i,rfl⟩ | ⟨a,t,i,j,hij,ht,rfl⟩)
    all_goals
      change inverseOnSymbols e p _ = 0
      simp only [map_sub, map_smul, inverseOnSymbols_apply, MultilinearMap.cons_add,
        MultilinearMap.cons_smul, Fin.cons_update, MultilinearMap.map_update_add,
        MultilinearMap.map_update_smul, inverseMulti_leibniz, add_sub_cancel_left, sub_self]
    · simpa only [Fin.cons_update, add_sub_cancel_left, sub_self, sub_sub, sub_eq_zero] using
        inverseMulti_leibniz e a b c t i
    · exact inverseMulti_repeat e _ _ _ _ hij ht)

theorem inverseForms_qSymbol (e : (L ⊗[K] A) ≃ₐ[L] B) (a : B) (t : Fin p → B) :
    inverseForms e p (qSymbol L B a t) = inverseMulti e p (Fin.cons a t) := by
  exact inverseOnSymbols_apply e a t

noncomputable def forwardForms (e : (L ⊗[K] A) ≃ₐ[L] B) (p : ℕ) :
    L ⊗[K] Forms K A p →ₗ[L] Forms L B p :=
  (pushQ (scalarRingHom e).toRingHom (scalarRingHom_smul e) p).liftBaseChange L

theorem forwardForms_tmul (e : (L ⊗[K] A) ≃ₐ[L] B) (l : L) (a : A) (t : Fin p → A) :
    forwardForms e p (l ⊗ₜ[K] qSymbol K A a t) =
      l • qSymbol L B (scalarRingHom e a) (scalarRingHom e ∘ t) := by
  rw [forwardForms, LinearMap.liftBaseChange_tmul, pushQ_qSymbol]
  rfl

set_option maxHeartbeats 1000000 in
noncomputable def formBaseChange (e : (L ⊗[K] A) ≃ₐ[L] B) (p : ℕ) :
    (L ⊗[K] Forms K A p) ≃ₗ[L] Forms L B p :=
  LinearEquiv.ofLinearMap (forwardForms e p) (inverseForms e p) (by
    apply forms_linear_ext
    intro a t
    simp only [LinearMap.comp_apply, LinearMap.id_apply, inverseForms_qSymbol]
    have H : (forwardForms e p).compMultilinearMap (inverseMulti e p) = qSymbolMulti L B p := by
      apply multi_ext_pure e.toLinearEquiv
      intro v
      change forwardForms e p (inverseMulti e p (fun i => scalarRingHom e (v i))) = _
      rw [inverseMulti_pure]
      rw [← Fin.cons_self_tail v]
      change forwardForms e p (1 ⊗ₜ[K] qSymbolMulti K A p
        (Fin.cons (v 0) (Fin.tail v))) =
        qSymbolMulti L B p (scalarRingHom e ∘ Fin.cons (v 0) (Fin.tail v))
      rw [Fin.comp_cons, qSymbolMulti_cons, qSymbolMulti_cons, forwardForms_tmul, one_smul]
    have hval := DFunLike.congr_fun H (Fin.cons a t)
    simp only [LinearMap.compMultilinearMap_apply, qSymbolMulti_cons] at hval
    exact hval) (by
    apply TensorProduct.AlgebraTensorModule.ext
    intro l x
    let h : Forms K A p →ₗ[K] L ⊗[K] Forms K A p :=
      (((inverseForms e p).comp (forwardForms e p)).restrictScalars K).comp
        (TensorProduct.mk K L _ l)
    have H : h = TensorProduct.mk K L _ l := by
      apply forms_linear_ext
      intro a t
      change inverseForms e p (forwardForms e p (l ⊗ₜ[K] qSymbol K A a t)) =
        l ⊗ₜ[K] qSymbol K A a t
      rw [forwardForms_tmul, map_smul, inverseForms_qSymbol, inverseMulti_cons_pure,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact LinearMap.congr_fun H x)

theorem formBaseChange_tmul (e : (L ⊗[K] A) ≃ₐ[L] B) (l : L) (a : A) (t : Fin p → A) :
    formBaseChange e p (l ⊗ₜ[K] qSymbol K A a t) =
      l • qSymbol L B (scalarRingHom e a) (scalarRingHom e ∘ t) :=
  forwardForms_tmul e l a t

end Comparison

section Exterior

variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]

omit [Algebra K A] in
theorem symbol_linear_ext {M : Type u} [AddCommGroup M] [Module K M]
    {f g : FormSymbols K A p →ₗ[K] M}
    (h : ∀ a t, f (symbol K a t) = g (symbol K a t)) : f = g := by
  apply Finsupp.lhom_ext
  rintro ⟨a,t⟩ c
  have hs : (Finsupp.single (a, t) c : FormSymbols K A p) = c • symbol K a t := by
    simp [symbol, Finsupp.smul_single]
  rw [hs, map_smul, map_smul, h]

omit [Algebra K A] in
theorem exteriorD_symbol (a : A) (t : Fin p → A) :
    exteriorD K A p (symbol K a t) = symbol K 1 (Fin.cons a t) := by
  simp [exteriorD, symbol, Finsupp.linearCombination_single]

theorem exteriorD_leibniz (a b c : A) (t : Fin p → A) (i : Fin p) :
    qSymbol K A 1 (Fin.cons a (Function.update t i (b * c))) =
      qSymbol K A 1 (Fin.cons (a * b) (Function.update t i c)) +
        qSymbol K A 1 (Fin.cons (a * c) (Function.update t i b)) := by
  have hl := qSymbol_leibniz (K := K) 1 b c (Fin.cons a t) i.succ
  simp only [one_mul, ← Fin.cons_update] at hl
  have hr₁ := qSymbol_leibniz (K := K) 1 a b (Fin.cons a (Function.update t i c)) 0
  have hr₂ := qSymbol_leibniz (K := K) 1 a c (Fin.cons a (Function.update t i b)) 0
  simp only [one_mul, Fin.update_cons_zero] at hr₁ hr₂
  have hs := qSymbol_swap (R := K) a (Fin.cons b (Function.update t i c)) 0 i.succ
    (Ne.symm (Fin.succ_ne_zero _))
  simp only [swap_cons, Function.update_self, Function.update_idem] at hs
  rw [hl, hr₁, hr₂, hs]
  abel

theorem exteriorD_mem {x : FormSymbols K A p} (hx : x ∈ formRelations K A p) :
    exteriorD K A p x ∈ formRelations K A (p + 1) := by
  have h : formRelations K A p ≤ LinearMap.ker
      ((formRelations K A (p+1)).mkQ.comp (exteriorD K A p)) := by
    apply Submodule.span_le.mpr
    rintro x (⟨a,b,t,rfl⟩ | ⟨c,a,t,rfl⟩ | ⟨a,b,c,t,i,rfl⟩ | ⟨c,a,b,t,i,rfl⟩ |
      ⟨a,b,c,t,i,rfl⟩ | ⟨a,t,i,j,hij,ht,rfl⟩)
    all_goals
      change (formRelations K A (p+1)).mkQ (exteriorD K A p _) = 0
      simp only [map_sub, map_smul, exteriorD_symbol, mkQ_symbol, exteriorD_leibniz,
        add_sub_cancel_left, sub_self]
    · simpa only [Fin.update_cons_zero, add_sub_cancel_left, sub_self,
        qSymbol_add_slot (K := K) 1 a b (Fin.cons a t) 0] using
        (show qSymbol K A 1 (Function.update (Fin.cons a t) 0 (a + b)) -
            qSymbol K A 1 (Function.update (Fin.cons a t) 0 a) -
            qSymbol K A 1 (Function.update (Fin.cons a t) 0 b) = 0 by
          rw [qSymbol_add_slot, add_sub_cancel_left, sub_self])
    · simpa only [Fin.update_cons_zero] using
        (sub_eq_zero.mpr (qSymbol_smul_slot (K := K) c 1 a (Fin.cons a t) 0))
    · simp only [Fin.cons_update, qSymbol_add_slot, add_sub_cancel_left, sub_self]
    · simp only [Fin.cons_update, qSymbol_smul_slot, sub_self]
    · exact qSymbol_repeat 1 (Fin.cons a t) i.succ j.succ (Fin.succ_injective _ |>.ne hij)
        (by simpa using ht)
  exact (Submodule.Quotient.mk_eq_zero (p := formRelations K A (p+1))).1 (h hx)

end Exterior

section Geometry

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))

noncomputable abbrev specExt (K L : Type u) [Field K] [Field L] [Algebra K L] :
    Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K L))

noncomputable abbrev extScheme (f : X ⟶ Spec (CommRingCat.of K))
    (L : Type u) [Field L] [Algebra K L] := pullback f (specExt K L)

noncomputable abbrev extProj (f : X ⟶ Spec (CommRingCat.of K))
    (L : Type u) [Field L] [Algebra K L] : extScheme f L ⟶ X := pullback.fst f (specExt K L)

noncomputable abbrev extMap (f : X ⟶ Spec (CommRingCat.of K))
    (L : Type u) [Field L] [Algebra K L] : extScheme f L ⟶ Spec (CommRingCat.of L) :=
  pullback.snd f (specExt K L)

variable (L)

theorem isPushout_sections (V : X.Opens) (hV : IsAffineOpen V)
    (W : (extScheme f L).Opens) (hW : W = extProj f L ⁻¹ᵁ V) :
    IsPushout (CommRingCat.ofHom (algebraMap K L))
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appLE ⊤ V (by simp))
      ((Scheme.ΓSpecIso (CommRingCat.of L)).inv ≫ (extMap f L).appLE ⊤ W (by simp))
      ((extProj f L).appLE V W hW.le) := by
  let H := IsPullback.of_hasPullback f (specExt K L)
  have hW' : W = extProj f L ⁻¹ᵁ V ⊓ extMap f L ⁻¹ᵁ ⊤ := by simpa using hW
  have h₁ : (⊤ : (Spec (CommRingCat.of L)).Opens) ≤ (specExt K L) ⁻¹ᵁ ⊤ := by simp
  have h₂ : V ≤ f ⁻¹ᵁ ⊤ := by simp
  have hp := (isIso_pushoutSection_iff H h₁ h₂ hW').1
    (isIso_pushoutSection_of_isAffineOpen H h₁ h₂ hW'
      (isAffineOpen_top _) (isAffineOpen_top _) hV)
  apply hp.flip.of_iso' (Scheme.ΓSpecIso _).symm (Scheme.ΓSpecIso _).symm
    (Iso.refl _) (Iso.refl _)
  · have happ : (specExt K L).appTop = (specExt K L).appLE ⊤ ⊤ h₁ :=
      (specExt K L).app_eq_appLE (U := ⊤)
    rw [← happ]
    exact (Scheme.ΓSpecIso_inv_naturality _).symm
  · simp
  · simp
  · simp

open scoped Classical in
noncomputable def sectionEquiv (V : X.Opens) (hV : IsAffineOpen V)
    (W : (extScheme f L).Opens) (hW : W = extProj f L ⁻¹ᵁ V)
    [AK : Algebra K Γ(X,V)] [AL : Algebra L Γ(extScheme f L,W)]
    (hK : ‹Algebra K Γ(X,V)› = sectionAlgebra K f V)
    (hL : ‹Algebra L Γ(extScheme f L,W)› = sectionAlgebra L (extMap f L) W) :
    (L ⊗[K] Γ(X,V)) ≃ₐ[L] Γ(extScheme f L,W) := by
  subst AK
  subst AL
  letI := sectionAlgebra K f V
  letI := sectionAlgebra L (extMap f L) W
  let h := isPushout_sections (f := f) (L := L) V hV W hW
  let b := CommRingCat.isPushout_tensorProduct K L Γ(X,V)
  let e := (b.isoIsPushout _ _ h).commRingCatIsoToRingEquiv
  refine { e with commutes' := fun l => ?_ }
  exact congrArg (fun m : CommRingCat.of L ⟶ Γ(extScheme f L,W) => m l)
      (b.inl_isoIsPushout_hom _ _ h)

theorem sectionEquiv_tmul (V : X.Opens) (hV : IsAffineOpen V)
    (W : (extScheme f L).Opens) (hW : W = extProj f L ⁻¹ᵁ V)
    [AK : Algebra K Γ(X,V)] [AL : Algebra L Γ(extScheme f L,W)]
    (hK : ‹Algebra K Γ(X,V)› = sectionAlgebra K f V)
    (hL : ‹Algebra L Γ(extScheme f L,W)› = sectionAlgebra L (extMap f L) W)
    (a : Γ(X,V)) :
    sectionEquiv (f := f) (L := L) V hV W hW hK hL (1 ⊗ₜ[K] a) =
      (extProj f L).appLE V W hW.le a := by
  subst AK
  subst AL
  letI := sectionAlgebra K f V
  letI := sectionAlgebra L (extMap f L) W
  exact congrArg (fun m : Γ(X,V) ⟶ Γ(extScheme f L,W) => m a)
    ((CommRingCat.isPushout_tensorProduct K L Γ(X,V)).inr_isoIsPushout_hom _ _
      (isPushout_sections (f := f) (L := L) V hV W hW))

theorem intersection_preimage {Y : Scheme.{u}} (π : Y ⟶ X) {ι : Type u}
    (U : ι → X.Opens) (t : Fin q → ι) :
    intersection (fun i => π ⁻¹ᵁ U i) t = π ⁻¹ᵁ intersection U t := by
  ext y
  change y ∈ (↑(⨅ j, π ⁻¹ᵁ U (t j)) : Set Y) ↔
    π.base y ∈ (↑(⨅ j, U (t j)) : Set X)
  simp only [TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
  rfl

theorem intersection_affine [IsSeparated f] {ι : Type u}
    (U : ι → X.Opens) (hU : ∀ i, IsAffineOpen (U i)) (t : Fin (q + 1) → ι) :
    IsAffineOpen (intersection U t) := by
  have hterm : f ≫ terminal.from (Spec (CommRingCat.of K)) = terminal.from X :=
    terminal.hom_ext _ _
  letI : X.IsSeparated := ⟨hterm ▸ (inferInstance : IsSeparated (f ≫ terminal.from _))⟩
  exact IsAffineOpen.iInf (fun j => hU (t j))

end Geometry

section RawComplex

variable {X Y : Scheme.{u}} {ι : Type u}
  {K L : Type u} [Field K] [Field L] [Algebra K L]
  (U : ι → X.Opens)

noncomputable abbrev pullApp (π : Y ⟶ X) (t : Fin m → ι) :
    Γ(X, intersection U t) ⟶ Γ(Y, intersection (fun i => π ⁻¹ᵁ U i) t) :=
  π.appLE _ _ (intersection_preimage π U t).le

noncomputable def pullTotal (π : Y ⟶ X) (n : ℕ) :
    Total K U n →ₗ[K] Total L (fun i => π ⁻¹ᵁ U i) n :=
  LinearMap.pi fun b => LinearMap.pi fun t =>
    pushForm (K := K) (L := L) (pullApp U π t).hom b.val.1 ∘ₗ LinearMap.proj t ∘ₗ LinearMap.proj b

theorem pullTotal_apply (π : Y ⟶ X) (x : Total K U n) :
    pullTotal (L := L) U π n x = pullSymbols K L π U n x := by
  funext b t
  exact pushForm_apply _ _

theorem pushForm_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (r : A →+* B) (s : B →+* C) (x : FormSymbols K A p) :
    pushForm (K := K) (L := L) (s.comp r) p x =
      pushForm (K := K) (L := L) s p (pushForm (K := K) (L := K) r p x) := by
  have h : pushForm (K := K) (L := L) (s.comp r) p =
      (pushForm (K := K) (L := L) s p).comp (pushForm (K := K) (L := K) r p) := by
    apply symbol_linear_ext
    intro a t
    simp only [LinearMap.comp_apply, pushForm_symbol, RingHom.comp_apply]
    rfl
  exact LinearMap.congr_fun h x

theorem pushForm_comp_right {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (r : A →+* B) (s : B →+* C) (x : FormSymbols K A p) :
    pushForm (K := K) (L := L) (s.comp r) p x =
      pushForm (K := L) (L := L) s p (pushForm (K := K) (L := L) r p x) := by
  have h : pushForm (K := K) (L := L) (s.comp r) p =
      ((pushForm (K := L) (L := L) s p).restrictScalars K).comp
        (pushForm (K := K) (L := L) r p) := by
    apply symbol_linear_ext
    intro a t
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, pushForm_symbol,
      RingHom.comp_apply]
    rfl
  exact LinearMap.congr_fun h x

theorem pushForm_exteriorD {A B : Type u} [CommRing A] [CommRing B] (r : A →+* B)
    (x : FormSymbols K A p) :
    pushForm (K := K) (L := L) r (p + 1) (exteriorD K A p x) =
      exteriorD L B p (pushForm (K := K) (L := L) r p x) := by
  have h : (pushForm (K := K) (L := L) r (p + 1)).comp (exteriorD K A p) =
      ((exteriorD L B p).restrictScalars K).comp (pushForm (K := K) (L := L) r p) := by
    apply symbol_linear_ext
    intro a t
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, exteriorD_symbol,
      pushForm_symbol, map_one, Fin.comp_cons]
  exact LinearMap.congr_fun h x

noncomputable abbrev restrictApp (t : Fin (q + 2) → ι) (i : Fin (q + 2)) :
    Γ(X, intersection U (t ∘ i.succAbove)) ⟶ Γ(X, intersection U t) :=
  X.presheaf.map (homOfLE (show intersection U t ≤ intersection U (t ∘ i.succAbove) from
    le_iInf fun j => iInf_le (fun h => U (t h)) (i.succAbove j))).op

theorem restrictApp_smul (f : X ⟶ Spec (CommRingCat.of K)) (t : Fin (q + 2) → ι)
    (i : Fin (q + 2)) :
    letI := sectionAlgebra K f (intersection U (t ∘ i.succAbove))
    letI := sectionAlgebra K f (intersection U t)
    ∀ (k : K) (a : Γ(X, intersection U (t ∘ i.succAbove))),
      (restrictApp U t i).hom (k • a) = algebraMap K K k • (restrictApp U t i).hom a := by
  intro k a
  simp only [Algebra.smul_def, map_mul, Algebra.algebraMap_self_apply]
  congr 1
  change restrictApp U t i (((Scheme.ΓSpecIso _).inv ≫ f.appLE ⊤ _ (by simp)) k) =
    ((Scheme.ΓSpecIso _).inv ≫ f.appLE ⊤ _ (by simp)) k
  have H := Scheme.Hom.appLE_map f
    (U := (⊤ : (Spec (CommRingCat.of K)).Opens))
    (show intersection U (t ∘ i.succAbove) ≤ f ⁻¹ᵁ ⊤ from by simp)
    (homOfLE (show intersection U t ≤ intersection U (t ∘ i.succAbove) from
      le_iInf fun j => iInf_le (fun z => U (t z)) (i.succAbove j))).op
  exact congrArg (fun m : Γ(Spec (CommRingCat.of K),⊤) ⟶ Γ(X,intersection U t) =>
    m ((Scheme.ΓSpecIso (CommRingCat.of K)).inv k)) H

theorem restrictApp_pullApp (π : Y ⟶ X) (t : Fin (q + 2) → ι) (i : Fin (q + 2)) :
    restrictApp U t i ≫ pullApp U π t =
      pullApp U π (t ∘ i.succAbove) ≫ restrictApp (fun j => π ⁻¹ᵁ U j) t i := by
  simp only [restrictApp, pullApp, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

theorem pushForm_same {A B : Type u} [CommRing A] [CommRing B] (r : A →+* B) :
    pushForm (K := K) (L := K) r p =
      Finsupp.lmapDomain K K (fun (s : A × (Fin p → A)) => (r s.1, r ∘ s.2)) := by
  apply symbol_linear_ext
  intro a t
  rw [pushForm_symbol]
  simp [symbol, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem cechD_apply (x : CechTerm K U p q) (t : Fin (q + 2) → ι) :
    cechD K U p q x t = ∑ i : Fin (q + 2), (-1 : K) ^ i.val •
      pushForm (K := K) (L := K) (restrictApp U t i).hom p (x (t ∘ i.succAbove)) := by
  simp only [cechD, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, pushForm_same]

theorem pullApp_cechD (π : Y ⟶ X) (x : CechTerm K U p q) (t : Fin (q + 2) → ι) :
    pushForm (K := K) (L := L) (pullApp U π t).hom p (cechD K U p q x t) =
      cechD L (fun j => π ⁻¹ᵁ U j) p q
        (fun s => pushForm (K := K) (L := L) (pullApp U π s).hom p (x s)) t := by
  simp only [cechD_apply, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← algebraMap_smul L, map_pow, map_neg, map_one]
  apply congrArg (((-1 : L) ^ i.val) • ·)
  rw [← pushForm_comp, ← pushForm_comp_right]
  exact congrArg (fun r : Γ(X, intersection U (t ∘ i.succAbove)) ⟶
    Γ(Y, intersection (fun j => π ⁻¹ᵁ U j) t) =>
      pushForm (K := K) (L := L) r.hom p (x (t ∘ i.succAbove))) (restrictApp_pullApp U π t i)

theorem pullTotal_totalD (π : Y ⟶ X) (x : Total K U n) :
    pullTotal (L := L) U π (n+1) (totalD K U n x) =
      totalD L (fun j => π ⁻¹ᵁ U j) n (pullTotal (L := L) U π n x) := by
  funext b t
  obtain ⟨⟨p,q⟩,h⟩ := b
  cases p <;> cases q <;>
    simp only [pullTotal, totalD, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.zero_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, Pi.add_apply, Pi.zero_apply, map_zero, map_add,
      LinearMap.smul_apply, Pi.smul_apply, LinearMap.map_smul_of_tower, map_pow, map_neg, map_one,
      pullApp_cechD, pushForm_exteriorD]
  all_goals
    first | rfl | (simp only [← algebraMap_smul L, map_pow, map_neg, map_one] <;> rfl)

theorem cechD_mem (f : X ⟶ Spec (CommRingCat.of K)) (x : CechTerm K U p q)
    (hx : ∀ t, letI := sectionAlgebra K f (intersection U t)
      x t ∈ formRelations K Γ(X, intersection U t) p) (t : Fin (q + 2) → ι) :
    letI := sectionAlgebra K f (intersection U t)
    cechD K U p q x t ∈ formRelations K Γ(X, intersection U t) p := by
  letI := sectionAlgebra K f (intersection U t)
  rw [cechD_apply]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  letI := sectionAlgebra K f (intersection U (t ∘ i.succAbove))
  exact pushForm_mem (restrictApp U t i).hom (restrictApp_smul U f t i) (hx _)

set_option maxHeartbeats 1500000 in
theorem totalD_mem (f : X ⟶ Spec (CommRingCat.of K)) {x : Total K U n}
    (hx : x ∈ totalRelations K f U n) : totalD K U n x ∈ totalRelations K f U (n+1) := by
  simp only [totalRelations, Submodule.mem_pi, Set.mem_univ, forall_const] at hx ⊢
  rintro ⟨⟨p,q⟩,h⟩ t
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q =>
      let b : Bidegree n := ⟨(0,q), by omega⟩
      have hc := cechD_mem U f (x b) (hx b) t
      simpa only [totalD, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.zero_apply,
        LinearMap.comp_apply, LinearMap.proj_apply, Pi.add_apply, Pi.zero_apply, add_zero] using hc
  | succ p =>
    cases q with
    | zero =>
      let b : Bidegree n := ⟨(p,0), by omega⟩
      letI := sectionAlgebra K f (intersection U t)
      have hd := exteriorD_mem (hx b t)
      simpa only [totalD, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.zero_apply,
        LinearMap.comp_apply, LinearMap.proj_apply, Pi.add_apply, Pi.zero_apply, zero_add,
        LinearMap.smul_apply, Pi.smul_apply, pow_zero, one_smul] using hd
    | succ q =>
      let b : Bidegree n := ⟨(p+1,q), by omega⟩
      let c : Bidegree n := ⟨(p,q+1), by omega⟩
      letI := sectionAlgebra K f (intersection U t)
      have hc := cechD_mem U f (x b) (hx b) t
      have hd := exteriorD_mem (hx c t)
      have hsum := Submodule.add_mem _ hc (Submodule.smul_mem _ ((-1 : K) ^ (q+1)) hd)
      simpa only [totalD, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.proj_apply, Pi.add_apply, LinearMap.smul_apply, Pi.smul_apply] using hsum

end RawComplex

section QuotientComplex

variable {K : Type u} [Field K]
  {X : Scheme.{u}} {ι : Type u}
  (f : X ⟶ Spec (CommRingCat.of K)) (U : ι → X.Opens)

abbrev QComponent (f : X ⟶ Spec (CommRingCat.of K)) (U : ι → X.Opens)
    (p : ℕ) {m : ℕ} (t : Fin m → ι) :=
  letI := sectionAlgebra K f (intersection U t)
  Forms K Γ(X, intersection U t) p

abbrev QTotal (f : X ⟶ Spec (CommRingCat.of K)) (U : ι → X.Opens) (n : ℕ) :=
  (b : Bidegree n) → (t : Fin (b.val.2 + 1) → ι) → QComponent f U b.val.1 t

noncomputable instance qComponentModule (p : ℕ) (t : Fin m → ι) :
    Module K (QComponent f U p t) :=
  letI := sectionAlgebra K f (intersection U t)
  Submodule.Quotient.module (formRelations K Γ(X, intersection U t) p)

noncomputable instance qComponentAddCommGroup (p : ℕ) (t : Fin m → ι) :
    AddCommGroup (QComponent f U p t) :=
  letI := sectionAlgebra K f (intersection U t)
  Submodule.Quotient.addCommGroup (formRelations K Γ(X, intersection U t) p)

noncomputable instance qTotalAddCommGroup (n : ℕ) : AddCommGroup (QTotal f U n) :=
  Pi.addCommGroup

noncomputable instance qTotalModule (n : ℕ) : Module K (QTotal f U n) :=
  Pi.module _ _ K

noncomputable def qTotal (n : ℕ) : Total K U n →ₗ[K] QTotal f U n :=
  LinearMap.pi fun b => LinearMap.pi fun t =>
    letI := sectionAlgebra K f (intersection U t)
    (formRelations K Γ(X, intersection U t) b.val.1).mkQ ∘ₗ
      LinearMap.proj t ∘ₗ LinearMap.proj b

theorem qTotal_surjective (n : ℕ) : Function.Surjective (qTotal f U n) := by
  intro x
  let z : Total K U n := fun b t =>
    letI := sectionAlgebra K f (intersection U t)
    Classical.choose ((formRelations K Γ(X, intersection U t) b.val.1).mkQ_surjective (x b t))
  exact ⟨z, funext fun b => funext fun t =>
    letI := sectionAlgebra K f (intersection U t)
    Classical.choose_spec ((formRelations K Γ(X, intersection U t) b.val.1).mkQ_surjective (x b t))⟩

theorem qTotal_ker (n : ℕ) : LinearMap.ker (qTotal f U n) = totalRelations K f U n := by
  ext x
  simp only [LinearMap.mem_ker, funext_iff, qTotal, LinearMap.pi_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, Pi.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    totalRelations, Submodule.mem_pi, Set.mem_univ, forall_const]

noncomputable def descendLinear {R A B C : Type u} [Field R] [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup C] [Module R A] [Module R B] [Module R C]
    (q : A →ₗ[R] B) (hq : Function.Surjective q) (d : A →ₗ[R] C)
    (h : LinearMap.ker q ≤ LinearMap.ker d) : B →ₗ[R] C :=
  ((LinearMap.ker q).liftQ d h).comp (q.quotKerEquivOfSurjective hq).symm.toLinearMap

theorem descendLinear_apply {R A B C : Type u} [Field R] [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup C] [Module R A] [Module R B] [Module R C]
    (q : A →ₗ[R] B) (hq : Function.Surjective q) (d : A →ₗ[R] C)
    (h : LinearMap.ker q ≤ LinearMap.ker d) (x : A) :
    descendLinear q hq d h (q x) = d x := by
  rw [descendLinear, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

set_option maxHeartbeats 1500000 in
noncomputable def qTotalD (n : ℕ) : QTotal f U n →ₗ[K] QTotal f U (n+1) := by
  refine descendLinear (R := K) (A := Total K U n) (B := QTotal f U n) (C := QTotal f U (n+1))
    (qTotal f U n) (qTotal_surjective f U n)
    ((qTotal f U (n+1)).comp (totalD K U n)) ?_
  rw [qTotal_ker, LinearMap.ker_comp, qTotal_ker]
  intro x hx
  change totalD K U n x ∈ totalRelations K f U (n+1)
  exact totalD_mem U f (x := x) hx

set_option maxHeartbeats 1500000 in
theorem qTotalD_apply (x : Total K U n) :
    qTotalD f U n (qTotal f U n x) = qTotal f U (n+1) (totalD K U n x) :=
  descendLinear_apply (R := K) (A := Total K U n) (B := QTotal f U n) (C := QTotal f U (n+1))
    (qTotal f U n) (qTotal_surjective f U n)
    ((qTotal f U (n+1)).comp (totalD K U n)) _ x

variable (L : Type u) [Field L] [Algebra K L]

noncomputable abbrev extCover : ι → (extScheme f L).Opens := fun i => extProj f L ⁻¹ᵁ U i

noncomputable instance qTotalModuleRestrict (n : ℕ) :
    Module K (QTotal (extMap f L) (extCover f U L) n) :=
  Pi.module _ _ K

instance qTotalScalarTower (n : ℕ) :
    IsScalarTower K L (QTotal (extMap f L) (extCover f U L) n) :=
  Pi.isScalarTower

variable (hU : ∀ i, IsAffineOpen (U i)) [IsSeparated f]

noncomputable def componentRingEquiv (t : Fin (q + 1) → ι) :
    letI := sectionAlgebra K f (intersection U t)
    letI := sectionAlgebra L (extMap f L) (intersection (extCover f U L) t)
    (L ⊗[K] Γ(X, intersection U t)) ≃ₐ[L]
      Γ(extScheme f L, intersection (extCover f U L) t) := by
  letI := sectionAlgebra K f (intersection U t)
  letI := sectionAlgebra L (extMap f L) (intersection (extCover f U L) t)
  exact sectionEquiv (f := f) (L := L) (intersection U t) (intersection_affine f U hU t)
    (intersection (extCover f U L) t) (intersection_preimage (extProj f L) U t) rfl rfl

theorem componentRingEquiv_tmul (t : Fin (q + 1) → ι) (a : Γ(X, intersection U t)) :
    letI := sectionAlgebra K f (intersection U t)
    letI := sectionAlgebra L (extMap f L) (intersection (extCover f U L) t)
    componentRingEquiv f U L hU t (1 ⊗ₜ[K] a) = pullApp U (extProj f L) t a := by
  letI := sectionAlgebra K f (intersection U t)
  letI := sectionAlgebra L (extMap f L) (intersection (extCover f U L) t)
  exact sectionEquiv_tmul (f := f) (L := L) _ _ _ _ rfl rfl a

variable [CharZero K]

noncomputable def componentEquiv (t : Fin (q + 1) → ι) (p : ℕ) :
    (L ⊗[K] QComponent f U p t) ≃ₗ[L] QComponent (extMap f L) (extCover f U L) p t := by
  letI := sectionAlgebra K f (intersection U t)
  letI := sectionAlgebra L (extMap f L) (intersection (extCover f U L) t)
  let B := Γ(extScheme f L, intersection (extCover f U L) t)
  letI : Algebra K B := ((algebraMap L B).comp (algebraMap K L)).toAlgebra
  letI : IsScalarTower K L B := IsScalarTower.of_algebraMap_eq' rfl
  exact formBaseChange (componentRingEquiv f U L hU t) p

theorem componentEquiv_mkQ (t : Fin (q + 1) → ι) (p : ℕ)
    (x : FormSymbols K Γ(X, intersection U t) p) :
    letI := sectionAlgebra K f (intersection U t)
    letI := sectionAlgebra L (extMap f L) (intersection (extCover f U L) t)
    componentEquiv f U L hU t p (1 ⊗ₜ[K] (formRelations K Γ(X, intersection U t) p).mkQ x) =
      (formRelations L Γ(extScheme f L, intersection (extCover f U L) t) p).mkQ
        (pushForm (K := K) (L := L) (pullApp U (extProj f L) t).hom p x) := by
  letI := sectionAlgebra K f (intersection U t)
  letI := sectionAlgebra L (extMap f L) (intersection (extCover f U L) t)
  let B := Γ(extScheme f L, intersection (extCover f U L) t)
  letI : Algebra K B := ((algebraMap L B).comp (algebraMap K L)).toAlgebra
  letI : IsScalarTower K L B := IsScalarTower.of_algebraMap_eq' rfl
  let e := componentRingEquiv f U L hU t
  have he : (scalarRingHom e).toRingHom = (pullApp U (extProj f L) t).hom :=
    RingHom.ext (componentRingEquiv_tmul f U L hU t)
  change (pushQ (scalarRingHom e).toRingHom (scalarRingHom_smul e) p).liftBaseChange L
    (1 ⊗ₜ[K] (formRelations K Γ(X, intersection U t) p).mkQ x) = _
  rw [LinearMap.liftBaseChange_tmul, one_smul]
  change (formRelations L B p).mkQ (pushForm (K := K) (L := L) (scalarRingHom e).toRingHom p x) = _
  rw [he]

instance finiteBidegree (n : ℕ) : Finite (Bidegree n) := by
  refine Finite.of_injective (fun b : Bidegree n => (⟨b.val.1, by have := b.property; omega⟩ : Fin (n+1))) ?_
  rintro ⟨⟨p,q⟩,hp⟩ ⟨⟨p',q'⟩,hp'⟩ h
  have he := congrArg Fin.val h
  change p = p' at he
  change p + q = n at hp
  change p' + q' = n at hp'
  exact Subtype.ext (Prod.ext he (show q = q' by omega))

noncomputable def componentPull (t : Fin (q+1) → ι) (p : ℕ) :
    QComponent f U p t →ₗ[K] QComponent (extMap f L) (extCover f U L) p t :=
  ((componentEquiv f U L hU t p).toLinearMap.restrictScalars K).comp
    (TensorProduct.mk K L _ 1)

noncomputable def qPull (n : ℕ) :
    QTotal f U n →ₗ[K] QTotal (extMap f L) (extCover f U L) n :=
  LinearMap.pi fun b => LinearMap.pi fun t =>
    componentPull f U L hU t b.val.1 ∘ₗ LinearMap.proj t ∘ₗ LinearMap.proj b

theorem qPull_baseChange [Finite ι] (n : ℕ) : IsBaseChange L (qPull f U L hU n) := by
  let m (b : Bidegree n) : ((t : Fin (b.val.2+1) → ι) → QComponent f U b.val.1 t) →ₗ[K]
      ((t : Fin (b.val.2+1) → ι) → QComponent (extMap f L) (extCover f U L) b.val.1 t) :=
    LinearMap.pi fun t => componentPull f U L hU t b.val.1 ∘ₗ LinearMap.proj t
  have hm (b : Bidegree n) : IsBaseChange L (m b) :=
    IsBaseChange.pi _ (fun t => IsBaseChange.of_equiv (componentEquiv f U L hU t b.val.1) (fun _ => rfl))
  have he : qPull f U L hU n = LinearMap.pi (fun b => m b ∘ₗ LinearMap.proj b) := rfl
  rw [he]
  exact IsBaseChange.pi m hm

theorem qPull_mkQ (x : Total K U n) :
    qPull f U L hU n (qTotal f U n x) =
      qTotal (extMap f L) (extCover f U L) n (pullTotal (L := L) U (extProj f L) n x) := by
  funext b t
  exact componentEquiv_mkQ f U L hU t _ (x b t)

theorem qPull_qTotalD [Finite ι] (x : QTotal f U n) :
    qPull f U L hU (n+1) (qTotalD f U n x) =
      qTotalD (extMap f L) (extCover f U L) n (qPull f U L hU n x) := by
  obtain ⟨y,rfl⟩ := qTotal_surjective f U n x
  rw [qTotalD_apply, qPull_mkQ, qPull_mkQ, qTotalD_apply, pullTotal_totalD]

end QuotientComplex

section LinearAlgebra

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {A B C D : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [Module K A] [Module K B] [Module K C] [Module K D]
  [Module L C] [Module L D] [IsScalarTower K L C] [IsScalarTower K L D]

noncomputable def compareKer (i : A →ₗ[K] C) (f : A →ₗ[K] B) (g : C →ₗ[L] D)
    (h : ∀ x, f x = 0 → g (i x) = 0) : LinearMap.ker f →ₗ[K] LinearMap.ker g :=
  ((i.comp (LinearMap.ker f).subtype).codRestrict ((LinearMap.ker g).restrictScalars K))
    (fun x => h x x.property)

theorem compareKer_baseChange (i : A →ₗ[K] C) (j : B →ₗ[K] D)
    (hi : IsBaseChange L i) (hj : IsBaseChange L j)
    (f : A →ₗ[K] B) (g : C →ₗ[L] D) (h : ∀ x, j (f x) = g (i x)) :
    IsBaseChange L (compareKer i f g (fun x hx => (h x).symm.trans (hx ▸ j.map_zero))) := by
  apply IsBaseChange.of_left_exact L _ i j
    (f := (LinearMap.ker f).subtype) (f' := (LinearMap.ker g).subtype)
    (g := f) (g' := g)
  · rfl
  · exact LinearMap.ext h
  · exact hi
  · exact hj
  · exact LinearMap.exact_subtype_ker_map f
  · exact Subtype.val_injective
  · exact LinearMap.exact_subtype_ker_map g
  · exact Subtype.val_injective

noncomputable def compareCoker (j : B →ₗ[K] D) (f : A →ₗ[K] B) (g : C →ₗ[L] D)
    (h : ∀ x, j (f x) ∈ LinearMap.range g) :
    (B ⧸ LinearMap.range f) →ₗ[K] (D ⧸ LinearMap.range g) :=
  (LinearMap.range f).liftQ (((LinearMap.range g).mkQ.restrictScalars K).comp j)
    (fun _ ⟨x,hx⟩ => (Submodule.Quotient.mk_eq_zero _).2 (hx ▸ h x))

theorem compareCoker_baseChange (i : A →ₗ[K] C) (j : B →ₗ[K] D)
    (hi : IsBaseChange L i) (hj : IsBaseChange L j)
    (f : A →ₗ[K] B) (g : C →ₗ[L] D) (h : ∀ x, j (f x) = g (i x)) :
    IsBaseChange L (compareCoker j f g (fun x => ⟨i x, (h x).symm⟩)) := by
  apply IsBaseChange.of_right_exact L i j _
    (f := f) (f' := g) (g := (LinearMap.range f).mkQ) (g' := (LinearMap.range g).mkQ)
  · exact LinearMap.ext h
  · rfl
  · exact hi
  · exact hj
  · exact LinearMap.exact_map_mkQ_range f
  · exact Submodule.mkQ_surjective _
  · exact LinearMap.exact_map_mkQ_range g
  · exact Submodule.mkQ_surjective _

noncomputable def compareRange (j : B →ₗ[K] D) (f : A →ₗ[K] B) (g : C →ₗ[L] D)
    (h : ∀ x, j (f x) ∈ LinearMap.range g) : LinearMap.range f →ₗ[K] LinearMap.range g :=
  ((j.comp (LinearMap.range f).subtype).codRestrict ((LinearMap.range g).restrictScalars K))
    (fun ⟨_, ⟨x,hx⟩⟩ => hx ▸ h x)

theorem compareRange_baseChange (i : A →ₗ[K] C) (j : B →ₗ[K] D)
    (hi : IsBaseChange L i) (hj : IsBaseChange L j)
    (f : A →ₗ[K] B) (g : C →ₗ[L] D) (h : ∀ x, j (f x) = g (i x)) :
    IsBaseChange L (compareRange j f g (fun x => ⟨i x, (h x).symm⟩)) := by
  let a := compareKer i f g (fun x hx => (h x).symm.trans (hx ▸ j.map_zero))
  have ha : IsBaseChange L a := compareKer_baseChange i j hi hj f g h
  apply IsBaseChange.of_right_exact L a i _
    (f := (LinearMap.ker f).subtype) (f' := (LinearMap.ker g).subtype)
    (g := f.rangeRestrict) (g' := g.rangeRestrict)
  · rfl
  · exact LinearMap.ext fun x => Subtype.ext (h x)
  · exact ha
  · exact hi
  · rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype]
  · rintro ⟨_, ⟨x, rfl⟩⟩
    exact ⟨x, rfl⟩
  · rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype]
  · rintro ⟨_, ⟨x, rfl⟩⟩
    exact ⟨x, rfl⟩

end LinearAlgebra

section Cohomology

variable {K : Type u} [Field K]
  {X : Scheme.{u}} {ι : Type u} (f : X ⟶ Spec (CommRingCat.of K)) (U : ι → X.Opens)

def prevIndex : ℕ → ℕ
  | 0 => 0
  | n + 1 => n

noncomputable def prevD : (n : ℕ) → QTotal f U (prevIndex n) →ₗ[K] QTotal f U n
  | 0 => 0
  | n + 1 => qTotalD f U n

noncomputable def cycleToKer (n : ℕ) : cycles K f U n →ₗ[K] LinearMap.ker (qTotalD f U n) :=
  ((qTotal f U n).comp (cycles K f U n).subtype).codRestrict _ (fun x => by
    change qTotalD f U n (qTotal f U n x.val) = 0
    rw [qTotalD_apply, ← LinearMap.mem_ker, qTotal_ker]
    exact x.property)

theorem cycleToKer_surjective (n : ℕ) : Function.Surjective (cycleToKer f U n) := by
  intro y
  obtain ⟨x,hx⟩ := qTotal_surjective f U n y.val
  have hz : x ∈ cycles K f U n := by
    change totalD K U n x ∈ totalRelations K f U (n+1)
    rw [← qTotal_ker, LinearMap.mem_ker, ← qTotalD_apply, hx]
    exact y.property
  exact ⟨⟨x,hz⟩, Subtype.ext hx⟩

noncomputable abbrev cocycleToCoker (n : ℕ) :
    LinearMap.ker (qTotalD f U n) →ₗ[K]
      (QTotal f U n ⧸ LinearMap.range (R := K) (prevD f U n)) :=
  (LinearMap.range (R := K) (prevD f U n)).mkQ.comp (LinearMap.ker (qTotalD f U n)).subtype

noncomputable abbrev cycleToImage (n : ℕ) :
    cycles K f U n →ₗ[K] LinearMap.range (R := K) (cocycleToCoker f U n) :=
  (cocycleToCoker f U n).rangeRestrict.comp (cycleToKer f U n)

theorem range_prevD (n : ℕ) :
    LinearMap.range (R := K) (prevD f U n) = (boundaries K U n).map (qTotal f U n) := by
  cases n with
  | zero => simp [prevD, boundaries]
  | succ n =>
    rw [prevD, boundaries, ← LinearMap.range_comp]
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨z,rfl⟩ := qTotal_surjective f U n x
      exact ⟨z, (qTotalD_apply f U z).symm⟩
    · rintro ⟨z,rfl⟩
      exact ⟨qTotal f U n z, qTotalD_apply f U z⟩

theorem cycleToImage_ker (n : ℕ) :
    LinearMap.ker (cycleToImage f U n) = cohomologyRelations K f U n := by
  have h : (LinearMap.ker (qTotalD f U n)).subtype.comp (cycleToKer f U n) =
      (qTotal f U n).comp (cycles K f U n).subtype := rfl
  rw [cycleToImage, LinearMap.ker_comp, LinearMap.ker_rangeRestrict, ← LinearMap.ker_comp,
    cocycleToCoker, LinearMap.comp_assoc, h, LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.comap_comp,
    range_prevD, Submodule.comap_map_eq, qTotal_ker, sup_comm, cohomologyRelations]

noncomputable def cohomologyImageEquiv (n : ℕ) :
    DeRhamH K f U n ≃ₗ[K] LinearMap.range (R := K) (cocycleToCoker f U n) :=
  (Submodule.quotEquivOfEq _ _ (cycleToImage_ker f U n).symm).trans
    ((cycleToImage f U n).quotKerEquivOfSurjective
      (fun ⟨_, ⟨x,hx⟩⟩ => by
        obtain ⟨y,hy⟩ := cycleToKer_surjective f U n x
        exact ⟨y, Subtype.ext (by exact (congrArg (cocycleToCoker f U n) hy).trans hx)⟩))

theorem cohomologyImageEquiv_class (x : cycles K f U n) :
    cohomologyImageEquiv f U n (classOf K f U n x) = cycleToImage f U n x := rfl

variable [CharZero K] (L : Type u) [Field L] [Algebra K L] (hU : ∀ i, IsAffineOpen (U i)) [IsSeparated f] [Finite ι]

theorem qPull_prevD (x : QTotal f U (prevIndex n)) :
    qPull f U L hU n (prevD f U n x) =
      prevD (extMap f L) (extCover f U L) n (qPull f U L hU (prevIndex n) x) := by
  cases n with
  | zero => simp [prevD]
  | succ n => exact qPull_qTotalD f U L hU x

noncomputable def qPullKer (n : ℕ) :
    LinearMap.ker (qTotalD f U n) →ₗ[K]
      LinearMap.ker (qTotalD (extMap f L) (extCover f U L) n) := by
  refine compareKer (K := K) (L := L)
    (A := QTotal f U n) (B := QTotal f U (n+1))
    (C := QTotal (extMap f L) (extCover f U L) n)
    (D := QTotal (extMap f L) (extCover f U L) (n+1))
    (qPull f U L hU n) (qTotalD f U n)
    (qTotalD (extMap f L) (extCover f U L) n) ?_
  intro x hx
  rw [← qPull_qTotalD, hx, map_zero]

noncomputable abbrev qPullCoker (n : ℕ) :
    (QTotal f U n ⧸ LinearMap.range (R := K) (prevD f U n)) →ₗ[K]
      (QTotal (extMap f L) (extCover f U L) n ⧸
        LinearMap.range (R := L) (prevD (extMap f L) (extCover f U L) n)) :=
  compareCoker (K := K) (L := L)
    (A := QTotal f U (prevIndex n)) (B := QTotal f U n)
    (C := QTotal (extMap f L) (extCover f U L) (prevIndex n))
    (D := QTotal (extMap f L) (extCover f U L) n)
    (qPull f U L hU n) (prevD f U n) (prevD (extMap f L) (extCover f U L) n)
    (fun x => ⟨qPull f U L hU (prevIndex n) x, (qPull_prevD f U L hU x).symm⟩)

theorem qPull_cocycleToCoker (x : LinearMap.ker (qTotalD f U n)) :
    qPullCoker f U L hU n (cocycleToCoker f U n x) =
      cocycleToCoker (extMap f L) (extCover f U L) n (qPullKer f U L hU n x) := rfl

noncomputable abbrev qPullImage (n : ℕ) :
    LinearMap.range (R := K) (cocycleToCoker f U n) →ₗ[K]
      LinearMap.range (R := L) (cocycleToCoker (extMap f L) (extCover f U L) n) :=
  compareRange (qPullCoker f U L hU n) (cocycleToCoker f U n)
    (cocycleToCoker (extMap f L) (extCover f U L) n)
    (fun x => ⟨qPullKer f U L hU n x, (qPull_cocycleToCoker f U L hU x).symm⟩)

theorem qPullImage_baseChange (n : ℕ) : IsBaseChange L (qPullImage f U L hU n) := by
  refine compareRange_baseChange (qPullKer f U L hU n) (qPullCoker f U L hU n)
    ?_ ?_ _ _ (qPull_cocycleToCoker f U L hU)
  · exact compareKer_baseChange _ _ (qPull_baseChange f U L hU n)
      (qPull_baseChange f U L hU (n+1)) _ _ (qPull_qTotalD f U L hU)
  · exact compareCoker_baseChange _ _ (qPull_baseChange f U L hU (prevIndex n))
      (qPull_baseChange f U L hU n) _ _ (qPull_prevD f U L hU)

include hU in
theorem pullSymbols_mem_cycles (x : cycles K f U n) :
    pullSymbols K L (extProj f L) U n x.val ∈
      cycles L (extMap f L) (extCover f U L) n := by
  change totalD L (extCover f U L) n _ ∈
    totalRelations L (extMap f L) (extCover f U L) (n+1)
  rw [← qTotal_ker, LinearMap.mem_ker, ← pullTotal_apply, ← qTotalD_apply,
    ← qPull_mkQ f U L hU, ← qPull_qTotalD, qTotalD_apply]
  have hx : qTotal f U (n+1) (totalD K U n x.val) = 0 := by
    rw [← LinearMap.mem_ker, qTotal_ker]
    exact x.property
  rw [hx, map_zero]

noncomputable def cohomologyBaseChange (n : ℕ) :
    (L ⊗[K] DeRhamH K f U n) ≃ₗ[L] DeRhamH L (extMap f L) (extCover f U L) n :=
  ((cohomologyImageEquiv f U n).baseChange K L _ _).trans
    ((qPullImage_baseChange f U L hU n).equiv.trans
      (cohomologyImageEquiv (extMap f L) (extCover f U L) n).symm)

theorem cohomologyBaseChange_class (x : cycles K f U n) :
    cohomologyBaseChange f U L hU n (1 ⊗ₜ[K] classOf K f U n x) =
      classOf L (extMap f L) (extCover f U L) n
        ⟨pullSymbols K L (extProj f L) U n x.val, pullSymbols_mem_cycles f U L hU x⟩ := by
  apply (cohomologyImageEquiv (extMap f L) (extCover f U L) n).injective
  simp only [cohomologyBaseChange, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.baseChange_tmul, IsBaseChange.equiv_tmul, one_smul, cohomologyImageEquiv_class]
  apply Subtype.ext
  change (LinearMap.range (R := L) (prevD (extMap f L) (extCover f U L) n)).mkQ
      (qPull f U L hU n (qTotal f U n x.val)) =
    (LinearMap.range (R := L) (prevD (extMap f L) (extCover f U L) n)).mkQ
      (qTotal (extMap f L) (extCover f U L) n (pullSymbols K L (extProj f L) U n x.val))
  rw [qPull_mkQ, pullTotal_apply]

end Cohomology

end OMA.DeRhamProof

open OMA.DeRhamProof in
theorem OMA.solution : type_of% @OMA.S_mo_325608.main := by
  intro K L _ _ _ _ X f _ _ _ n
  let cover := X.affineCover.finiteSubcover
  let U : cover.I₀ → X.Opens := fun i => (cover.f i).opensRange
  have hU : ∀ i, IsAffineOpen (U i) := fun i => isAffineOpen_opensRange (cover.f i)
  exact ⟨cohomologyBaseChange f U L hU n, fun x =>
    ⟨pullSymbols_mem_cycles f U L hU x, cohomologyBaseChange_class f U L hU x⟩⟩

import OMAStatements.S_mo_177243

open OMA.S_mo_177243
open scoped TensorProduct Pointwise
open MonoidAlgebra

namespace OMA.P_mo_177243

variable (k : Type*) [Field k]

lemma incl_single (u : BaseMonoid) (r : k) :
    baseIncl k (single u r) = single (baseMonomial u) r :=
  mapDomain_single

lemma twist_single (u : BaseMonoid) (r : k) :
    twist k (single u r) = single (twistMonomial u) r :=
  mapDomain_single

lemma algebra_props :
    Function.Injective (baseIncl k) ∧ Function.Injective (twist k) ∧
      (∀ r : BaseRing k, oreVariable k * baseIncl k r = baseIncl k (twist k r) * oreVariable k) ∧
      Function.Bijective (fun p : BaseMonoid × ℕ => baseMonomial p.1 * (letter 2)^p.2) := by
  refine ⟨mapDomain_injective ?_, mapDomain_injective ?_, ?_, ?_⟩
  · intro a b h
    apply Multiplicative.toAdd.injective
    exact Prod.ext (congrArg Exponents.x h) (congrArg Exponents.y h)
  · intro a b h
    apply Multiplicative.toAdd.injective
    have h' := congrArg Multiplicative.toAdd h
    change (2*a.toAdd.1,a.toAdd.2) = (2*b.toAdd.1,b.toAdd.2) at h'
    exact Prod.ext (by have := congrArg Prod.fst h'; omega) (by have hh := congrArg Prod.snd h'; exact hh)
  · intro r
    induction r using MonoidAlgebra.induction_on with
    | of u =>
        change oreVariable k * baseIncl k (single u 1) = baseIncl k (twist k (single u 1)) * oreVariable k
        simp only [oreVariable, incl_single, twist_single, single_mul_single, mul_one]
        congr 1
        change normalProduct ⟨0,0,1⟩ ⟨u.toAdd.1,u.toAdd.2,0⟩ = normalProduct ⟨2*u.toAdd.1,u.toAdd.2,0⟩ ⟨0,0,1⟩
        simp [normalProduct]
    | add a b ha hb => simp [map_add, mul_add, add_mul, ha, hb]
    | smul c a ha =>
        change oreVariable k * mapDomain baseMonomial (c • a) =
          mapDomain baseMonomial (mapDomain twistMonomial (c • a)) * oreVariable k
        simp only [mapDomain_smul, mul_smul_comm, smul_mul_assoc]
        exact congrArg (c • ·) ha
  · have hp (n : ℕ) : (letter 2)^n = ⟨0,0,n⟩ := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ, ih]; change normalProduct _ _ = _; simp [normalProduct, letter]
    have h (u : BaseMonoid) (n : ℕ) :
        baseMonomial u * (letter 2)^n = ⟨u.toAdd.1,u.toAdd.2,n⟩ := by
      rw [hp]; change normalProduct ⟨u.toAdd.1,u.toAdd.2,0⟩ ⟨0,0,n⟩ = _; simp [normalProduct]
    constructor
    · rintro ⟨a,m⟩ ⟨b,n⟩ he
      change baseMonomial a * (letter 2)^m = baseMonomial b * (letter 2)^n at he
      rw [h,h] at he
      exact Prod.ext (Multiplicative.toAdd.injective
        (Prod.ext (congrArg Exponents.x he) (congrArg Exponents.y he))) (congrArg Exponents.t he)
    · intro e
      exact ⟨(Multiplicative.ofAdd (e.x,e.y),e.t), by change baseMonomial (Multiplicative.ofAdd (e.x,e.y)) * (letter 2)^e.t = e; rw [h]; cases e; rfl⟩

lemma word_single (w : List (Fin 3)) :
    wordProduct k w = single (normalWord w) 1 := by
  induction w with
  | nil => rfl
  | cons g w ih => simp [wordProduct, normalWord, ih, single_mul_single]; rfl

noncomputable def qb (b : Bool) : BaseRing k →ₗ[k] BaseQuotient k b :=
  (Ideal.Quotient.mkₐ k (coordinateIdeal k b)).toLinearMap

noncomputable def qi (b : Bool) : OreRing k →ₗ[k] Induced k b :=
  ((TensorProduct.mk (BaseRing k) (BaseQuotient k b) (OreRing k))
    (Ideal.Quotient.mk (coordinateIdeal k b) 1)).restrictScalars k

lemma qb_zero (b : Bool) (a : BaseRing k) :
    qb k b a = 0 ↔ ∃ z : BaseRing k, coordinate k b * z = a := by
  change Ideal.Quotient.mk _ a = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, coordinateIdeal, Ideal.mem_span_singleton]
  exact exists_congr fun _ => eq_comm

lemma qi_zero (b : Bool) (a : OreRing k) :
    qi k b a = 0 ↔ ∃ z : OreRing k, baseIncl k (coordinate k b) * z = a := by
  change (Ideal.Quotient.mk (coordinateIdeal k b) 1 ⊗ₜ[BaseRing k] a) = 0 ↔ _
  rw [← (TensorProduct.quotTensorEquivQuotSMul (OreRing k) (coordinateIdeal k b)).map_eq_zero_iff,
    TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul, Submodule.Quotient.mk_eq_zero,
    coordinateIdeal, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and]
  rfl

lemma qb_coeff (b : Bool) (u : BaseMonoid) (hu : visible b (baseMonomial u))
    (a : BaseRing k) (ha : qb k b a = 0) : a.coeff u = 0 := by
  obtain ⟨z,rfl⟩ := (qb_zero k b a).mp ha
  apply coeff_single_mul_of_forall_mul_ne
  intro d hd
  have h := congrArg Multiplicative.toAdd hd
  cases b
  · have hh := congrArg Prod.snd h
    change 1 + d.toAdd.2 = u.toAdd.2 at hh
    change u.toAdd.2 = 0 at hu
    omega
  · have hh := congrArg Prod.fst h
    change 1 + d.toAdd.1 = u.toAdd.1 at hh
    change u.toAdd.1 = 0 at hu
    omega

lemma qi_coeff (b : Bool) (e : Exponents) (he : visible b e)
    (a : OreRing k) (ha : qi k b a = 0) : a.coeff e = 0 := by
  obtain ⟨z,rfl⟩ := (qi_zero k b a).mp ha
  rw [coordinate, incl_single]
  apply coeff_single_mul_of_forall_mul_ne
  intro d hd
  cases b
  · have h := congrArg Exponents.y hd
    change 1 + d.y = e.y at h
    change e.y = 0 at he
    omega
  · have h := congrArg Exponents.x hd
    change 1 + 1 * d.x = e.x at h
    change e.x = 0 at he
    omega

lemma qb_kill (b : Bool) (u : BaseMonoid) (hu : ¬visible b (baseMonomial u)) :
    qb k b (single u 1) = 0 := by
  apply (qb_zero k b _).mpr
  cases b
  · change ¬u.toAdd.2 = 0 at hu
    refine ⟨single (Multiplicative.ofAdd (u.toAdd.1,u.toAdd.2-1)) 1, ?_⟩
    rw [coordinate, single_mul_single, mul_one]
    congr 1
    apply Multiplicative.toAdd.injective
    exact Prod.ext (by change 0 + u.toAdd.1 = _; omega) (by change 1 + (u.toAdd.2-1) = _; omega)
  · change ¬u.toAdd.1 = 0 at hu
    refine ⟨single (Multiplicative.ofAdd (u.toAdd.1-1,u.toAdd.2)) 1, ?_⟩
    rw [coordinate, single_mul_single, mul_one]
    congr 1
    apply Multiplicative.toAdd.injective
    exact Prod.ext (by change 1 + (u.toAdd.1-1) = _; omega) (by change 0 + u.toAdd.2 = _; omega)

lemma qi_kill (b : Bool) (e : Exponents) (he : ¬visible b e) :
    qi k b (single e 1) = 0 := by
  apply (qi_zero k b _).mpr
  cases b
  · change ¬e.y = 0 at he
    refine ⟨single ⟨e.x,e.y-1,e.t⟩ 1, ?_⟩
    rw [coordinate, incl_single, single_mul_single, mul_one]
    congr 1
    change normalProduct ⟨0,1,0⟩ _ = _
    cases e; simp [normalProduct] at *; omega
  · change ¬e.x = 0 at he
    refine ⟨single ⟨e.x-1,e.y,e.t⟩ 1, ?_⟩
    rw [coordinate, incl_single, single_mul_single, mul_one]
    congr 1
    change normalProduct ⟨1,0,0⟩ _ = _
    cases e; simp [normalProduct] at *; omega

lemma family_li {M V I : Type*} [Monoid M] [AddCommGroup V] [Module k V] [Fintype I]
    (q : MonoidAlgebra k M →ₗ[k] V) (f : I → M) (hf : Function.Injective f)
    (h : ∀ i a, q a = 0 → a.coeff (f i) = 0) :
    LinearIndependent k (fun i => q (single (f i) 1)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hh : q (∑ j, c j • single (f j) 1) = 0 := by simpa only [map_sum, map_smul] using hc
  have hz := h i _ hh
  have E : (∑ j, c j • single (f j) 1 : MonoidAlgebra k M).coeff (f i) =
      ∑ j, c j • (single (f j) (1 : k)).coeff (f i) := by
    exact map_sum (Finsupp.lapply (f i) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) _ _
  rw [E] at hz
  simpa [Finsupp.single_apply, hf.eq_iff] using hz

lemma lower {V I : Type*} [AddCommGroup V] [Module k V] [Fintype I]
    (s : Set V) (hs : s.Finite) (f : I → V) (hf : LinearIndependent k f)
    (hm : ∀ i, f i ∈ s) : Fintype.card I ≤ Module.finrank k (Submodule.span k s) := by
  letI := FiniteDimensional.span_of_finite (K := k) hs
  rw [← finrank_span_eq_card hf]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_subset_iff.mpr hm))

lemma upper {V I : Type*} [AddCommGroup V] [Module k V] [Fintype I]
    (s : Set V) (f : I → V) (h : ∀ v ∈ s, v ∈ Submodule.span k (Set.range f)) :
    Module.finrank k (Submodule.span k s) ≤ Fintype.card I := by
  letI := FiniteDimensional.span_of_finite (K := k) (Set.finite_range f)
  exact (Submodule.finrank_mono (Submodule.span_le.mpr h)).trans (finrank_range_le_card f)

def bidx (b : Bool) (i : ℕ) : BaseMonoid :=
  Multiplicative.ofAdd (if b then (0,i) else (i,0))

lemma base_eq (b : Bool) (n : ℕ) : baseGrowth k b n = n+1 := by
  classical
  let f (i : Fin (n+1)) := qb k b (single (bidx b i) 1)
  have hf : LinearIndependent k f := by
    apply family_li k
    · intro i j h
      apply Fin.ext
      cases b
      · exact congrArg (fun u : BaseMonoid => u.toAdd.1) h
      · exact congrArg (fun u : BaseMonoid => u.toAdd.2) h
    · intro i a ha
      apply qb_coeff k b _ _ _ ha
      cases b <;> rfl
  have hset : Submodule.span k ((fun u : BaseMonoid => Ideal.Quotient.mk
      (coordinateIdeal k b) (single u 1)) '' {u | u.toAdd.1 + u.toAdd.2 ≤ n}) =
      Submodule.span k (Set.range f) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨u,hu,rfl⟩
      change qb k b (single u 1) ∈ _
      by_cases hv : visible b (baseMonomial u)
      · apply Submodule.subset_span
        change u.toAdd.1 + u.toAdd.2 ≤ n at hu
        cases b
        · change u.toAdd.2 = 0 at hv
          refine ⟨⟨u.toAdd.1, by omega⟩, ?_⟩
          apply congrArg (fun u : BaseMonoid => qb k false (single u 1))
          apply Multiplicative.toAdd.injective
          exact Prod.ext rfl hv.symm
        · change u.toAdd.1 = 0 at hv
          refine ⟨⟨u.toAdd.2, by omega⟩, ?_⟩
          apply congrArg (fun u : BaseMonoid => qb k true (single u 1))
          apply Multiplicative.toAdd.injective
          exact Prod.ext hv.symm rfl
      · rw [qb_kill k b u hv]; exact Submodule.zero_mem _
    · apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      refine ⟨bidx b i, ?_, rfl⟩
      change (bidx b i).toAdd.1 + (bidx b i).toAdd.2 ≤ n
      cases b <;> simpa [bidx] using Nat.le_of_lt_succ i.isLt
  rw [baseGrowth, hset, finrank_span_eq_card hf, Fintype.card_fin]

lemma word_bounds (w : List (Fin 3)) :
    (normalWord w).y ≤ w.length ∧ (normalWord w).t ≤ w.length := by
  induction w with
  | nil => simp [normalWord, identity]
  | cons g w ih =>
    fin_cases g <;> simp [normalWord, normalProduct, letter] at * <;> omega

lemma word_rectangle (a t : ℕ) :
    ∃ w : List (Fin 3), w.length = a+t ∧ normalWord w = ⟨0,a,t⟩ := by
  induction a with
  | zero =>
      induction t with
      | zero => exact ⟨[],rfl,rfl⟩
      | succ t ih =>
        obtain ⟨w,hw,he⟩ := ih
        exact ⟨2::w, by simp; omega, by simp [normalWord, normalProduct, letter, he]; omega⟩
  | succ a ih =>
      obtain ⟨w,hw,he⟩ := ih
      exact ⟨1::w, by simp; omega, by simp [normalWord, normalProduct, letter, he]; omega⟩

lemma word_binary (n x : ℕ) (hx : x < 2^n) :
    ∃ w : List (Fin 3), w.length ≤ 2*n ∧ normalWord w = ⟨x,0,n⟩ := by
  induction n generalizing x with
  | zero =>
    have : x = 0 := by simp at hx; omega
    subst x
    exact ⟨[],by simp,rfl⟩
  | succ n ih =>
    have hhalf : x/2 < 2^n := by rw [pow_succ] at hx; omega
    obtain ⟨w,hw,he⟩ := ih (x/2) hhalf
    by_cases h : x % 2 = 0
    · exact ⟨2::w, by simp; omega, by simp [normalWord, normalProduct, letter, he]; omega⟩
    · exact ⟨0::2::w, by simp; omega, by simp [normalWord, normalProduct, letter, he]; omega⟩

lemma induced_eq (b : Bool) (n : ℕ) :
    inducedGrowth k b n = Module.finrank k (Submodule.span k
      ((fun w => qi k b (single (normalWord w) 1)) '' {w | w.length ≤ n})) := by
  have h : (fun w : List (Fin 3) => Ideal.Quotient.mk (coordinateIdeal k b) 1 ⊗ₜ[BaseRing k] wordProduct k w) =
      (fun w : List (Fin 3) => qi k b (single (normalWord w) 1)) := by
    funext w
    change qi k b (wordProduct k w) = qi k b (single (normalWord w) 1)
    rw [word_single]
  unfold inducedGrowth
  rw [h]

lemma upper_true (n : ℕ) : inducedGrowth k true n ≤ (n+1)^2 := by
  classical
  rw [induced_eq]
  let f (i : Fin (n+1) × Fin (n+1)) := qi k true (single ⟨0,i.1,i.2⟩ 1)
  have h := upper k ((fun w : List (Fin 3) => qi k true (single (normalWord w) 1)) '' {w | w.length ≤ n}) f (by
    rintro _ ⟨w,hw,rfl⟩
    change w.length ≤ n at hw
    by_cases he : visible true (normalWord w)
    · apply Submodule.subset_span
      have hb := word_bounds w
      change (normalWord w).x = 0 at he
      refine ⟨(⟨(normalWord w).y, by omega⟩,⟨(normalWord w).t, by omega⟩), ?_⟩
      apply congrArg (fun e : Exponents => qi k true (single e 1))
      change Exponents.mk 0 (normalWord w).y (normalWord w).t = normalWord w
      rw [← he]
    · change qi k true (single (normalWord w) 1) ∈ _
      rw [qi_kill k true _ he]; exact Submodule.zero_mem _)
  simpa [pow_two] using h

lemma lower_true (n : ℕ) : (n+1)^2 ≤ inducedGrowth k true (2*n) := by
  classical
  rw [induced_eq]
  let f (i : Fin (n+1) × Fin (n+1)) := qi k true (single ⟨0,i.1,i.2⟩ 1)
  have hf : LinearIndependent k f := by
    apply family_li k
    · intro a b h
      exact Prod.ext (Fin.ext (congrArg Exponents.y h)) (Fin.ext (congrArg Exponents.t h))
    · intro i a ha
      exact qi_coeff k true ⟨0,i.1,i.2⟩ (by rfl) a ha
  have h := lower k ((fun w : List (Fin 3) => qi k true (single (normalWord w) 1)) '' {w | w.length ≤ 2*n}) ((List.finite_length_le (Fin 3) (2*n)).image _) f hf (by
    intro i
    obtain ⟨w,hw,he⟩ := word_rectangle i.1 i.2
    exact ⟨w,by have := i.1.isLt; have := i.2.isLt; change w.length ≤ 2*n; omega,
      by simp [f,he]⟩)
  simpa [pow_two] using h

lemma lower_false (n : ℕ) : 2^n ≤ inducedGrowth k false (2*n) := by
  classical
  rw [induced_eq]
  let f (i : Fin (2^n)) := qi k false (single ⟨i,0,n⟩ 1)
  have hf : LinearIndependent k f := by
    apply family_li k
    · intro a b h
      exact Fin.ext (congrArg Exponents.x h)
    · intro i a ha
      exact qi_coeff k false ⟨i,0,n⟩ (by rfl) a ha
  have h := lower k ((fun w : List (Fin 3) => qi k false (single (normalWord w) 1)) '' {w | w.length ≤ 2*n}) ((List.finite_length_le (Fin 3) (2*n)).image _) f hf (by
    intro i
    obtain ⟨w,hw,he⟩ := word_binary n i i.isLt
    exact ⟨w,hw,by simp [f,he]⟩)
  simpa using h

end OMA.P_mo_177243

open OMA.P_mo_177243

theorem OMA.solution : type_of% @OMA.S_mo_177243.main := by
  intro k _
  exact ⟨algebra_props k, fun n => ⟨base_eq k true n, base_eq k false n⟩,
    upper_true k, lower_true k, lower_false k⟩

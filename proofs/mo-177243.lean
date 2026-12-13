import OMAStatements.S_mo_177243

open Set
open scoped Pointwise TensorProduct
open OMA.S_mo_177243
namespace MO177243

private theorem finiteSurvivors (a : Bool) (n : ℕ) :
    (survivors a n).Finite := by
  apply ((List.finite_length_le (Fin 3) n).image normalWord).subset
  intro e h
  obtain ⟨w, hw, he⟩ := h.1
  exact ⟨w, hw, he⟩

private theorem wordProduct_eq (k : Type*) [Field k] (w : List (Fin 3)) :
    wordProduct k w = MonoidAlgebra.single (normalWord w) 1 := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [wordProduct, ih, MonoidAlgebra.single_mul_single, one_mul]
    rfl

private theorem span_projected (k : Type*) [Field k] (a : Bool) (n : ℕ) : by
    classical
    exact Submodule.span k
      ((fun w => ((wordProduct k w).coeff).filter (visible a)) ''
        {w : List (Fin 3) | w.length ≤ n}) =
      Submodule.span k ((fun e : Exponents => Finsupp.single e (1 : k)) ''
        survivors a n) := by
  classical
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ ⟨w, hw, rfl⟩
    change ((wordProduct k w).coeff).filter (visible a) ∈ _
    rw [wordProduct_eq]
    change (Finsupp.single (normalWord w) (1 : k)).filter (visible a) ∈ _
    by_cases hv : visible a (normalWord w)
    · rw [Finsupp.filter_single_of_pos (visible a) hv]
      exact Submodule.subset_span ⟨normalWord w, ⟨⟨w,hw,rfl⟩,hv⟩,rfl⟩
    · rw [Finsupp.filter_single_of_neg (visible a) hv]
      exact zero_mem _
  · rintro _ ⟨e, ⟨⟨w,hw,rfl⟩,hv⟩, rfl⟩
    apply Submodule.subset_span
    refine ⟨w,hw,?_⟩
    change ((wordProduct k w).coeff).filter (visible a) = _
    rw [wordProduct_eq]
    exact Finsupp.filter_single_of_pos (visible a) hv

private theorem growth_eq (k : Type*) [Field k] (a : Bool) (n : ℕ) :
    growth k a n = (survivors a n).ncard := by
  classical
  rw [growth, span_projected]
  let s := survivors a n
  have hs : s.Finite := finiteSurvivors a n
  let := hs.fintype
  let f : s → Exponents →₀ k := fun e => Finsupp.single e.val 1
  have hf : LinearIndependent k f :=
    (Finsupp.linearIndependent_single_one k Exponents).comp
      Subtype.val Subtype.val_injective
  have hset : Set.range f = (fun e : Exponents => Finsupp.single e (1 : k)) '' s := by
    ext e
    constructor
    · rintro ⟨⟨a, ha⟩, rfl⟩
      exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
  change Module.finrank k (Submodule.span k
    ((fun e : Exponents => Finsupp.single e (1 : k)) '' s)) = s.ncard
  rw [← hset, finrank_span_eq_card hf]
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]

private theorem yt (w : List (Fin 3)) :
    (normalWord w).y + (normalWord w).t ≤ w.length := by
  induction w with
  | nil => simp [normalWord, identity]
  | cons g w ih =>
    fin_cases g <;> simp [normalWord, normalProduct, letter] <;> omega

private theorem normal_yt (a b : ℕ) :
    normalWord (List.replicate a (1 : Fin 3) ++ List.replicate b (2 : Fin 3)) =
      ⟨0,a,b⟩ := by
  induction a with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    induction b with
    | zero => rfl
    | succ b ih =>
      simp [List.replicate_succ, normalWord, ih, normalProduct, letter, Nat.add_comm]
  | succ a ih =>
    simp [List.replicate_succ, normalWord, ih, normalProduct, letter, Nat.add_comm]

private def digits (m e : ℕ) : List (Fin 3) :=
  match m with
  | 0 => []
  | m+1 =>
    (if e % 2 = 0 then [] else [0]) ++ 2 :: digits m (e/2)

private theorem digits_len (m : ℕ) : ∀ e, (digits m e).length ≤ 2*m := by
  induction m with
  | zero => simp [digits]
  | succ m ih =>
    intro e
    have h := ih (e/2)
    by_cases hp : e % 2 = 0 <;> simp [digits, hp] <;> omega

private theorem digits_eval (m : ℕ) : ∀ e, e < 2^m →
    normalWord (digits m e) = ⟨e,0,m⟩ := by
  induction m with
  | zero =>
    intro e he
    have hz : e = 0 := by simpa using he
    subst e
    rfl
  | succ m ih =>
    intro e he
    rw [pow_succ] at he
    have h := ih (e/2) (by omega)
    by_cases hp : e % 2 = 0
    · simp [digits, hp, normalWord, normalProduct, letter, h]
      omega
    · simp [digits, hp, normalWord, normalProduct, letter, h]
      omega

private def rangeLt (k : ℕ) : Set ℕ := {i | i < k}

private theorem rangeLt_card (k : ℕ) : (rangeLt k).ncard = k := by
  change ENat.toNat ({i : ℕ | i < k}.encard) = k
  rw [Nat.encard_range]
  simp

private def ytPair (p : ℕ × ℕ) : Exponents := ⟨0,p.1,p.2⟩
private def xAt (m i : ℕ) : Exponents := ⟨i,0,m⟩

private theorem ytPair_inj : Function.Injective ytPair := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have hy := congrArg Exponents.y h
  have ht := congrArg Exponents.t h
  exact Prod.ext hy ht

private theorem box_card (n : ℕ) :
    (ytPair '' (rangeLt (n+1) ×ˢ rangeLt (n+1))).ncard = (n+1)^2 := by
  rw [Set.ncard_image_of_injective _ ytPair_inj, Set.ncard_prod,
      rangeLt_card, pow_two]

private noncomputable def project (k : Type*) [Field k] {α : Type*} (p : α → Prop) :
    (α →₀ k) →ₗ[k] α →₀ k := by
  classical
  exact { toFun := fun f => f.filter p
          map_add' := fun _ _ => Finsupp.filter_add
          map_smul' := fun _ _ => Finsupp.filter_smul }

private theorem project_eq_zero_iff {k α : Type*} [Field k]
    (p : α → Prop) (shift : α → α) (hinj : Function.Injective shift)
    (hrange : ∀ e, e ∈ Set.range shift ↔ ¬ p e) (f : α →₀ k) :
    project k p f = 0 ↔ ∃ g : α →₀ k, Finsupp.mapDomain shift g = f := by
  classical
  change f.filter p = 0 ↔ _
  constructor
  · intro h
    have hs : (↑f.support : Set α) ⊆ Set.range shift := by
      intro e he
      apply (hrange e).mpr
      intro hp
      have hz := DFunLike.congr_fun h e
      rw [Finsupp.filter_apply, if_pos hp] at hz
      exact Finsupp.mem_support_iff.mp he hz
    exact ⟨Finsupp.comapDomain shift f hinj.injOn, Finsupp.mapDomain_comapDomain shift hinj f hs⟩
  · rintro ⟨g, rfl⟩
    ext e
    rw [Finsupp.filter_apply, Finsupp.zero_apply]
    split_ifs with h
    · exact Finsupp.mapDomain_of_notMem_range g e (fun hr => (hrange e).mp hr h)
    · rfl

private theorem coeff_single_one_mul {k α : Type*} [Field k] [Monoid α]
    (a : α) (z : MonoidAlgebra k α) :
    (MonoidAlgebra.single a 1 * z).coeff = Finsupp.mapDomain (fun b => a * b) z.coeff := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [mul_add, Finsupp.mapDomain_add, hx, hy]
  | single i c => simp [MonoidAlgebra.single_mul_single, Finsupp.mapDomain_single]

private def shift (b : Bool) (e : Exponents) : Exponents :=
  if b then ⟨e.x + 1, e.y, e.t⟩ else ⟨e.x, e.y + 1, e.t⟩

private theorem shift_inj (b : Bool) : Function.Injective (shift b) := by
  rintro ⟨x,y,t⟩ ⟨u,v,w⟩ h
  cases b <;> simpa [shift] using h

private theorem shift_range (b : Bool) (e : Exponents) :
    e ∈ Set.range (shift b) ↔ ¬ visible b e := by
  rcases e with ⟨x,y,t⟩
  cases b with
  | false =>
    constructor
    · rintro ⟨⟨u,v,w⟩, h⟩
      simp [shift] at h
      simp [visible, ← h.2.1]
    · intro h
      simp [visible] at h
      exact ⟨⟨x,y-1,t⟩, by simp [shift]; omega⟩
  | true =>
    constructor
    · rintro ⟨⟨u,v,w⟩, h⟩
      simp [shift] at h
      simp [visible, ← h.1]
    · intro h
      simp [visible] at h
      exact ⟨⟨x-1,y,t⟩, by simp [shift]; omega⟩

private theorem coord_smul_coeff (k : Type*) [Field k] (b : Bool) (s : OreRing k) :
    (coordinate k b • s).coeff = Finsupp.mapDomain (shift b) s.coeff := by
  change (baseIncl k (coordinate k b) * s).coeff = _
  change (MonoidAlgebra.mapDomain baseMonomial (MonoidAlgebra.single _ 1) * s).coeff = _
  rw [MonoidAlgebra.mapDomain_single, coeff_single_one_mul]
  congr 1
  funext e
  cases b
  · change normalProduct ⟨0,1,0⟩ e = ⟨e.x,e.y+1,e.t⟩
    simp [normalProduct, Nat.add_comm]
  · change normalProduct ⟨1,0,0⟩ e = ⟨e.x+1,e.y,e.t⟩
    simp [normalProduct, Nat.add_comm]

private theorem induced_growth_eq (k : Type*) [Field k] (b : Bool) (n : ℕ) :
    inducedGrowth k b n = growth k b n := by
  classical
  let I := coordinateIdeal k b
  let J := I • (⊤ : Submodule (BaseRing k) (OreRing k))
  let P := J.restrictScalars k
  let p := (project k (visible b)).comp (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
  have hker : P = LinearMap.ker p := by
    ext s
    change s ∈ J ↔ project k (visible b) s.coeff = 0
    rw [show J = coordinate k b • (⊤ : Submodule (BaseRing k) (OreRing k)) from
      Submodule.ideal_span_singleton_smul _ _]
    rw [Submodule.mem_smul_pointwise_iff_exists, project_eq_zero_iff _ _ (shift_inj b) (shift_range b)]
    constructor
    · rintro ⟨z, _, rfl⟩
      exact ⟨z.coeff, (coord_smul_coeff k b z).symm⟩
    · rintro ⟨z, hz⟩
      refine ⟨MonoidAlgebra.ofCoeff z, Submodule.mem_top, ?_⟩
      apply MonoidAlgebra.coeffEquiv.injective
      rw [show MonoidAlgebra.coeffEquiv (coordinate k b • MonoidAlgebra.ofCoeff z) =
        (coordinate k b • MonoidAlgebra.ofCoeff z : OreRing k).coeff from rfl, coord_smul_coeff]
      exact hz
  let q := P.liftQ p hker.le
  let T := (TensorProduct.quotTensorEquivQuotSMul (OreRing k) I).restrictScalars k
  let F : Induced k b →ₗ[k] Exponents →₀ k := q.comp T.toLinearMap
  have hF : Function.Injective F :=
    (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' P p hker)).comp T.injective
  let words := {w : List (Fin 3) | w.length ≤ n}
  let v := fun w => Ideal.Quotient.mk I 1 ⊗ₜ[BaseRing k] wordProduct k w
  let V := Submodule.span k (v '' words)
  have hmap : V.map F = Submodule.span k
      ((fun w => ((wordProduct k w).coeff).filter (visible b)) '' words) := by
    rw [show V = Submodule.span k (v '' words) from rfl, Submodule.map_span, Set.image_image]
    congr 2
    funext w
    change q (TensorProduct.quotTensorEquivQuotSMul (OreRing k) I (v w)) = _
    rw [show v w = Ideal.Quotient.mk I 1 ⊗ₜ[BaseRing k] wordProduct k w from rfl,
      TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul]
    rfl
  change Module.finrank k V = _
  rw [growth, ← hmap]
  exact (Submodule.equivMapOfInjective F hF V).finrank_eq

private def baseVisible (b : Bool) (u : BaseMonoid) : Prop :=
  if b then u.toAdd.1 = 0 else u.toAdd.2 = 0

private def along (b : Bool) (i : ℕ) : BaseMonoid :=
  Multiplicative.ofAdd (if b then (0,i) else (i,0))

private theorem base_shift_range (b : Bool) (u : BaseMonoid) :
    u ∈ Set.range (coordinateMonomial b * ·) ↔ ¬ baseVisible b u := by
  rcases u with ⟨x,y⟩
  cases b with
  | false =>
    change (∃ v : ℕ × ℕ, (0 + v.1, 1 + v.2) = (x,y)) ↔ y ≠ 0
    constructor
    · rintro ⟨⟨a,c⟩, h⟩
      have hy := congrArg Prod.snd h
      dsimp at hy
      omega
    · intro hy
      exact ⟨(x,y-1), Prod.ext (by simp) (by dsimp; omega)⟩
  | true =>
    change (∃ v : ℕ × ℕ, (1 + v.1, 0 + v.2) = (x,y)) ↔ x ≠ 0
    constructor
    · rintro ⟨⟨a,c⟩, h⟩
      have hx := congrArg Prod.fst h
      dsimp at hx
      omega
    · intro hx
      exact ⟨(x-1,y), Prod.ext (by dsimp; omega) (by simp)⟩

private theorem base_growth_eq (k : Type*) [Field k] (b : Bool) (n : ℕ) :
    baseGrowth k b n = n + 1 := by
  classical
  let I := coordinateIdeal k b
  let P := I.restrictScalars k
  let p := (project k (baseVisible b)).comp (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
  have hker : P = LinearMap.ker p := by
    ext s
    change s ∈ Ideal.span {coordinate k b} ↔ project k (baseVisible b) s.coeff = 0
    rw [Ideal.mem_span_singleton', project_eq_zero_iff _ _ (fun _ _ => mul_left_cancel) (base_shift_range b)]
    constructor
    · rintro ⟨r, rfl⟩
      refine ⟨r.coeff, ?_⟩
      rw [mul_comm r, coordinate, coeff_single_one_mul]
    · rintro ⟨r, hr⟩
      refine ⟨MonoidAlgebra.ofCoeff r, ?_⟩
      rw [mul_comm (MonoidAlgebra.ofCoeff r)]
      apply MonoidAlgebra.coeffEquiv.injective
      change (coordinate k b * MonoidAlgebra.ofCoeff r).coeff = s.coeff
      rw [coordinate, coeff_single_one_mul]
      exact hr
  let F : BaseQuotient k b →ₗ[k] BaseMonoid →₀ k := P.liftQ p hker.le
  have hF : Function.Injective F := LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' P p hker)
  let inputs := {u : BaseMonoid | u.toAdd.1 + u.toAdd.2 ≤ n}
  let v := fun u : BaseMonoid => Ideal.Quotient.mk I (MonoidAlgebra.single u (1 : k))
  let V := Submodule.span k (v '' inputs)
  let basis := fun i : Fin (n+1) => Finsupp.single (along b i) (1 : k)
  have hcoeff (u : BaseMonoid) : F (v u) = (Finsupp.single u (1 : k)).filter (baseVisible b) := rfl
  have hspan : V.map F = Submodule.span k (Set.range basis) := by
    rw [show V = Submodule.span k (v '' inputs) from rfl, Submodule.map_span, Set.image_image]
    apply le_antisymm <;> rw [Submodule.span_le]
    · rintro _ ⟨u, hu, rfl⟩
      change F (v u) ∈ _
      rw [hcoeff]
      by_cases h : baseVisible b u
      · rw [Finsupp.filter_single_of_pos _ h]
        apply Submodule.subset_span
        change u.toAdd.1 + u.toAdd.2 ≤ n at hu
        rcases u with ⟨x,y⟩
        cases b with
        | false =>
          change y = 0 at h
          subst y
          change x + 0 ≤ n at hu
          exact ⟨⟨x, by simpa using Nat.lt_succ_of_le hu⟩, rfl⟩
        | true =>
          change x = 0 at h
          subst x
          change 0 + y ≤ n at hu
          exact ⟨⟨y, by simpa using Nat.lt_succ_of_le hu⟩, rfl⟩
      · rw [Finsupp.filter_single_of_neg _ h]
        exact zero_mem _
    · rintro _ ⟨i, rfl⟩
      apply Submodule.subset_span
      refine ⟨along b i, ?_, ?_⟩
      · change (along b i).toAdd.1 + (along b i).toAdd.2 ≤ n
        cases b <;> simpa [along] using Nat.le_of_lt_succ i.isLt
      · have hv : baseVisible b (along b i) := by cases b <;> rfl
        change F (v (along b i)) = basis i
        rw [hcoeff, Finsupp.filter_single_of_pos _ hv]
  have hinj : Function.Injective (fun i : Fin (n+1) => along b i) := by
    intro i j hij
    apply Fin.ext
    cases b
    · exact congrArg (fun u : BaseMonoid => u.toAdd.1) hij
    · exact congrArg (fun u : BaseMonoid => u.toAdd.2) hij
  have hli : LinearIndependent k basis :=
    (Finsupp.linearIndependent_single_one k BaseMonoid).comp _ hinj
  change Module.finrank k V = _
  rw [(Submodule.equivMapOfInjective F hF V).finrank_eq, hspan, finrank_span_eq_card hli,
    Fintype.card_fin]

private theorem baseIncl_injective (k : Type*) [Field k] : Function.Injective (baseIncl k) := by
  apply MonoidAlgebra.mapDomain_injective
  intro u v h
  exact Prod.ext (congrArg Exponents.x h) (congrArg Exponents.y h)

private theorem twist_injective (k : Type*) [Field k] : Function.Injective (twist k) := by
  apply MonoidAlgebra.mapDomain_injective
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  change (2*x,y) = (2*u,v) at h
  have hx := congrArg Prod.fst h
  have hy : y = v := congrArg (fun p : ℕ × ℕ => p.2) h
  simp only at hx
  exact Prod.ext (by omega) hy

private theorem ore_relation (k : Type*) [Field k] (r : BaseRing k) :
    oreVariable k * baseIncl k r = baseIncl k (twist k r) * oreVariable k := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [mul_add, add_mul, hx, hy]
  | single u c =>
    change MonoidAlgebra.single (letter 2) 1 * MonoidAlgebra.mapDomain baseMonomial
      (MonoidAlgebra.single u c) = MonoidAlgebra.mapDomain baseMonomial
      (MonoidAlgebra.mapDomain twistMonomial (MonoidAlgebra.single u c)) *
      MonoidAlgebra.single (letter 2) 1
    simp only [MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single, one_mul, mul_one]
    congr 1
    change normalProduct ⟨0,0,1⟩ ⟨u.toAdd.1,u.toAdd.2,0⟩ =
      normalProduct ⟨2*u.toAdd.1,u.toAdd.2,0⟩ ⟨0,0,1⟩
    simp [normalProduct]

private theorem normal_basis :
    Function.Bijective (fun p : BaseMonoid × ℕ => baseMonomial p.1 * (letter 2)^p.2) := by
  have hp (n : ℕ) : (letter 2)^n = ⟨0,0,n⟩ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, ih]
      change normalProduct ⟨0,0,n⟩ ⟨0,0,1⟩ = ⟨0,0,n+1⟩
      simp [normalProduct]
  have hn (u : BaseMonoid) (n : ℕ) :
      baseMonomial u * (letter 2)^n = ⟨u.toAdd.1,u.toAdd.2,n⟩ := by
    rw [hp]
    change normalProduct ⟨u.toAdd.1,u.toAdd.2,0⟩ ⟨0,0,n⟩ = ⟨u.toAdd.1,u.toAdd.2,n⟩
    simp [normalProduct]
  constructor
  · rintro ⟨u,n⟩ ⟨v,m⟩ h
    change baseMonomial u * (letter 2)^n = baseMonomial v * (letter 2)^m at h
    rw [hn, hn, Exponents.mk.injEq] at h
    exact Prod.ext (Prod.ext h.1 h.2.1) h.2.2
  · rintro ⟨x,y,t⟩
    exact ⟨(Multiplicative.ofAdd (x,y),t), hn _ _⟩

end MO177243

open MO177243 in
theorem OMA.solution : type_of% @OMA.S_mo_177243.main := by
  intro k inst
  simp only [induced_growth_eq, growth_eq]
  refine ⟨⟨baseIncl_injective k, twist_injective k, ore_relation k, normal_basis⟩, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨base_growth_eq k true n, base_growth_eq k false n⟩
  · intro n
    rw [← box_card n]
    apply Set.ncard_le_ncard _ (by
      refine ((Set.finite_lt_nat _).prod (Set.finite_lt_nat _)).image _)
    rintro ⟨x,y,t⟩ ⟨⟨w,hw,he⟩,hx⟩
    have hx' : x = 0 := hx
    have hb := yt w
    rw [he] at hb
    dsimp at hb
    exact ⟨(y,t), ⟨by change y < n+1; omega, by change t < n+1; omega⟩,
      by simp [ytPair,hx']⟩
  · intro n
    rw [← box_card n]
    apply Set.ncard_le_ncard _ (finiteSurvivors true _)
    rintro e ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
    change a < n+1 at ha
    change b < n+1 at hb
    exact ⟨⟨List.replicate a 1 ++ List.replicate b 2, by simp; omega,
      normal_yt a b⟩, rfl⟩
  · intro n
    have hi : Function.Injective (xAt n) := fun _ _ h => congrArg Exponents.x h
    rw [← rangeLt_card (2^n), ← Set.ncard_image_of_injective _ hi]
    apply Set.ncard_le_ncard _ (finiteSurvivors false _)
    rintro e ⟨a, ha, rfl⟩
    exact ⟨⟨digits n a, digits_len n a, digits_eval n a ha⟩, rfl⟩

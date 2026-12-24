import OMAStatements.S_mo_484097

open OMA.S_mo_484097 MvPolynomial

namespace OMA_Helpers
noncomputable section

abbrev I := Fin 3
abbrev J := I × I
abbrev L := AlgebraicClosure ℚ

def v {F : Type} [Field F] (x : I → F) : J → F := fun a => x a.1 * x a.2

def eqn (i j k l : I) : Σ n : ℕ, homogeneousSubmodule J ℚ (n+1) :=
  ⟨1, X (i,j) * X (k,l) - X (i,k) * X (j,l),
    Submodule.sub_mem _ ((isHomogeneous_X ℚ _).mul (isHomogeneous_X ℚ _))
      ((isHomogeneous_X ℚ _).mul (isHomogeneous_X ℚ _))⟩

def E : Equations ℚ J := {f | ∃ i j k l, f = eqn i j k l}

lemma memV {F : Type} [Field F] [Algebra ℚ F] (x : I → F) :
    v x ∈ cone E := by
  rintro _ ⟨i,j,k,l,rfl⟩
  simp [eqn, v]
  ring

lemma liftV (y : geometricCone E) : ∃ x : I → L, v x = y.val := by
  have h (i j k l : I) : y.val (i,j) * y.val (k,l) = y.val (i,k) * y.val (j,l) := by
    have e := y.property (eqn i j k l) ⟨i,j,k,l,rfl⟩
    simpa [eqn, sub_eq_zero] using e
  by_cases z : ∀ i, y.val (i,i) = 0
  · refine ⟨0, ?_⟩
    ext ⟨i,j⟩
    have e := h i j i j
    simp [z] at e
    simp [v, e]
  push Not at z
  obtain ⟨k,hk⟩ := z
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (y.val (k,k)) (by decide : (0 : ℕ) < 2)
  refine ⟨fun i => y.val (i,k) / r, ?_⟩
  funext ⟨i,j⟩
  change _ / r * (_ / r) = _
  rw [div_mul_div_comm, ← sq, hr, div_eq_iff hk, h i j k k]

def B (F : Type) [Field F] : MvPolynomial J F →ₐ[F] MvPolynomial I F :=
  bind₁ fun a => X a.1 * X a.2

lemma ev {F G : Type} [Field F] [Field G] [Algebra F G]
    (x : I → G) (p : MvPolynomial J F) :
    aeval x (B F p) = aeval (v x) p := by
  simp [B, aeval_bind₁]
  rfl

lemma ev' {F : Type} [Field F] (x : I → F) (p : MvPolynomial J F) :
    eval x (B F p) = eval (v x) p := by
  simpa [aeval_eq_eval] using ev x p

lemma van (p : MvPolynomial J L) :
    (∀ y ∈ geometricCone E, eval y p = 0) ↔ B L p = 0 := by
  constructor
  · intro h
    apply MvPolynomial.funext
    intro x
    rw [ev', h _ (memV x), map_zero]
  · intro h y hy
    obtain ⟨x,hx⟩ := liftV ⟨y,hy⟩
    change v x = y at hx
    rw [← hx, ← ev', h, map_zero]

lemma variety : IsVariety E := by
  refine ⟨⟨v (fun _ => (1 : L)), memV _, ?_⟩, ?_⟩
  · intro h
    simpa [v] using congrFun h (0,0)
  · intro a b p q
    rw [van, van, van, map_mul, mul_eq_zero]
    exact id

lemma witness (Y : Equations ℚ J) (h : geometricCone Y ⊂ geometricCone E) :
    ∃ p : MvPolynomial I ℚ, p ≠ 0 ∧ ∀ x : I → ℚ, v x ∈ cone Y → eval x p = 0 := by
  obtain ⟨y,hy,hn⟩ := Set.exists_of_ssubset h
  obtain ⟨x,hx⟩ := liftV ⟨y,hy⟩
  change v x = y at hx
  change ¬ ∀ f ∈ Y, aeval y f.2.val = 0 at hn
  push Not at hn
  obtain ⟨f,hf,he⟩ := hn
  refine ⟨B ℚ f.2.val, fun hz => he ?_, ?_⟩
  · rw [← hx, ← ev, hz, map_zero]
  · intro z hz
    simpa [aeval_eq_eval] using (ev z f.2.val).trans (hz f hf)

open scoped Pointwise

lemma mapped (n : ℕ) :
    (homogeneousSubmodule J L n).map (B L).toLinearMap = homogeneousSubmodule I L (2*n) := by
  rw [← homogeneousSubmodule_one_pow L n, Submodule.map_pow,
    ← homogeneousSubmodule_one_pow L (2*n), pow_mul, sq,
    homogeneousSubmodule_one_eq_span_X, homogeneousSubmodule_one_eq_span_X,
    Submodule.map_span, Submodule.span_mul_span]
  congr 1
  apply congrArg (Submodule.span L)
  ext p
  constructor
  · rintro ⟨_,⟨⟨i,j⟩,rfl⟩,rfl⟩
    exact ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,by simp [B]⟩
  · rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    exact ⟨_,⟨(i,j),rfl⟩,by simp [B]⟩

lemma count (n : ℕ) :
    Module.finrank L (homogeneousSubmodule I L n) = (n+2).choose 2 := by
  classical
  have he : {d : I →₀ ℕ | d.degree = n} =
      (↑((Finset.univ : Finset I).finsuppAntidiag n) : Set (I →₀ ℕ)) := by
    ext d
    simp [Finsupp.degree_eq_sum, Finset.mem_finsuppAntidiag]
  rw [homogeneousSubmodule_eq_finsupp_supported, he,
    (AddMonoidAlgebra.supportedEquivFinsupp _).finrank_eq,
    Module.finrank_finsupp, Module.finrank_self, mul_one]
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    Finset.card_finsuppAntidiag_nat_eq_choose]
  simp [I, show 3+n-1 = n+2 by omega]
  exact Nat.choose_symm_add

def pull : (geometricCone E → L) →ₗ[L] ((I → L) → L) where
  toFun f x := f ⟨v x, memV x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma hf (n : ℕ) : hilbert E n = (2*n+2).choose 2 := by
  have hi : Function.Injective pull := by
    intro f g h
    funext y
    obtain ⟨x,hx⟩ := liftV y
    have e : (⟨v x,memV x⟩ : geometricCone E) = y := Subtype.ext hx
    rw [← e]
    exact congrFun h x
  let T : MvPolynomial I L →ₗ[L] ((I → L) → L) :=
    { toFun := fun p x => eval x p
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp [Algebra.smul_def] }
  have ti : Function.Injective T := fun _ _ h => MvPolynomial.funext (congrFun h)
  have he : pull.comp (restriction (geometricCone E)) = T.comp (B L).toLinearMap := by
    apply LinearMap.ext
    intro p
    funext x
    exact (ev' x p).symm
  unfold hilbert
  rw [(Submodule.equivMapOfInjective pull hi _).finrank_eq, ← Submodule.map_comp,
    he, Submodule.map_comp, mapped, ← (Submodule.equivMapOfInjective T ti _).finrank_eq, count]

lemma degreeE : HasDimDegree E 2 4 := by
  let x := Polynomial.X (R := ℚ)
  refine ⟨(x + 1) * (Polynomial.C 2 * x + 1), ?_, ?_, 0, ?_⟩
  · unfold x
    compute_degree!
  · unfold x
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_add_of_degree_lt',
      Polynomial.leadingCoeff_add_of_degree_lt']
    · norm_num [Polynomial.leadingCoeff_mul, Nat.factorial]
    all_goals simp
  · intro j _
    rw [hf, Nat.choose_two_right, show 2*j+2-1 = 2*j+1 by omega,
      show 2*j+2 = 2*(j+1) by ring, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    simp [x]

end
end OMA_Helpers

open OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_484097.main) := by
  intro H
  obtain ⟨M,N,_,_,h⟩ := H ℚ 2 4 (by decide) (by decide)
  obtain ⟨l,Y,_,hs,hc⟩ := h J E variety degreeE
  choose p hp hz using fun i => witness (Y i) (hs i).2.1
  apply mul_ne_zero (X_ne_zero (R := ℚ) (0 : I)) (Finset.prod_ne_zero_iff.mpr (fun i _ => hp i))
  apply MvPolynomial.funext
  intro x
  rw [map_mul, eval_X, map_prod, map_zero]
  by_cases hx : x 0 = 0
  · simp [hx]
  have hn : v x ≠ 0 := by
    intro e
    exact mul_ne_zero hx hx (congrFun e (0,0))
  obtain ⟨i,hi⟩ := hc _ (memV x) hn
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (hz i x hi), mul_zero]

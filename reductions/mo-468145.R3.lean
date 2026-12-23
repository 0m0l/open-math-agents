import OMAStatements.S_mo_468145

-- Credit: @yuka30240
/-!
# Manin point counts via hyperplane sections of ordinary centralizers

For any A,B in the full matrix space V, the other two variables C,D
must lie in Z(A), Z(B), with C+D in Z(A+B). Pass to the annihilator
of their sum of subspaces. For a dual vector f, take the function on V
equal to the size of the centralizer if f vanishes on it and zero otherwise.
The number of solutions times |V| is a sum of additive triple correlations
of these functions. H1 is the unfiltered term and H2 the aggregate over
proper hyperplanes, with their multiplicities. These are sufficient
conditions. Polynomiality of their sum alone is equivalent to the problem
because integer point counts allow the factor |V| to be removed.

The fixed-pair viewpoint goes back to @AndrewG179 in R1. The universe
transfer lemma is from @KishanBagaria's R2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/28203578dd2bc05892a4485ad98d8b93297642ed/reductions/mo-468145.R2.lean
-/
namespace OMA.R_mo_468145_R3
open OMA.S_mo_468145 Classical Finset Module
noncomputable section


/-- The zero functional. Only the three individual centralizer orders
are needed, without relative positions or a joint centralizer. -/
def H1 : Prop := ∀ n : ℕ, ∃ P : Polynomial ℚ, ∀ (K : Type) [Field K] [Fintype K],
  let M := Matrix (Fin n) (Fin n) K
  let c (X : M) := Nat.card {Y : M // X*Y=Y*X}
  ((∑ A : M, ∑ B : M, c A * c B * c (A+B) : ℕ) : ℚ) = P.eval (Fintype.card K : ℚ)

/-- Aggregate of the nonzero dual slices. Each weight is supported only
on matrices whose entire centralizer lies in the given hyperplane. -/
def H2 : Prop := ∀ n : ℕ, ∃ P : Polynomial ℚ, ∀ (K : Type) [Field K] [Fintype K],
  let M := Matrix (Fin n) (Fin n) K
  let _ : Fintype (Module.Dual K M) := Fintype.ofInjective (fun φ : Module.Dual K M => (φ : M → K)) DFunLike.coe_injective
  let w (φ : Module.Dual K M) (X : M) : ℕ :=
    if ∀ Y : M, X*Y=Y*X → φ Y = 0 then Nat.card {Y : M // X*Y=Y*X} else 0
  ((∑ φ ∈ (univ : Finset (Module.Dual K M)).erase 0,
    ∑ A : M, ∑ B : M, w φ A * w φ B * w φ (A+B) : ℕ) : ℚ) = P.eval (Fintype.card K : ℚ)

section Space
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- Additive triples in three subspaces are the kernel of a single map. -/
lemma triple_kernel (S T U : Submodule K V) :
    Nat.card {p : V × V // p.1 ∈ S ∧ p.2 ∈ T ∧ p.1+p.2 ∈ U} =
    Nat.card (LinearMap.ker ((S.subtype.coprod T.subtype).coprod U.subtype)) := by
  apply Nat.card_congr
  refine {
    toFun := fun p =>
      ⟨((⟨p.val.1,p.property.1⟩, ⟨p.val.2,p.property.2.1⟩),
        ⟨-(p.val.1+p.val.2), U.neg_mem p.property.2.2⟩), ?_⟩
    invFun := fun x => ⟨(x.val.1.1.val,x.val.1.2.val),
      x.val.1.1.property,x.val.1.2.property,?_⟩
    left_inv := fun _ => rfl
    right_inv := ?_ }
  · change p.val.1 + p.val.2 + -(p.val.1+p.val.2) = 0
    exact add_neg_cancel _
  · have hx : x.val.1.1.val+x.val.1.2.val+x.val.2.val=0 := x.property
    change x.val.1.1.val+x.val.1.2.val ∈ U
    rw [eq_neg_of_add_eq_zero_left hx]
    exact U.neg_mem x.val.2.property
  · intro x
    have hx : x.val.1.1.val+x.val.1.2.val+x.val.2.val=0 := x.property
    apply Subtype.ext
    refine Prod.ext rfl ?_
    apply Subtype.ext
    change -(x.val.1.1.val+x.val.1.2.val) = x.val.2.val
    rw [eq_neg_of_add_eq_zero_left hx,neg_neg]

variable [FiniteDimensional K V]

/-- A dual double count. Multiplication by the ambient cardinality
avoids any division by the size of the sum of subspaces. -/
lemma triple_volume (S T U : Submodule K V) :
    Nat.card V * Nat.card {p : V × V // p.1 ∈ S ∧ p.2 ∈ T ∧ p.1+p.2 ∈ U} =
    Nat.card (S ⊔ T ⊔ U).dualAnnihilator * (Nat.card S * Nat.card T * Nat.card U) := by
  let L := (S.subtype.coprod T.subtype).coprod U.subtype
  have hr : LinearMap.range L = S ⊔ T ⊔ U := by
    simp only [L,LinearMap.range_coprod,Submodule.range_subtype]
  have r := LinearMap.finrank_range_add_finrank_ker L
  rw [hr,Module.finrank_prod,Module.finrank_prod] at r
  have a := Subspace.finrank_add_finrank_dualAnnihilator_eq (S ⊔ T ⊔ U)
  rw [triple_kernel S T U]
  change Nat.card V * Nat.card (LinearMap.ker L) = _
  rw [Module.natCard_eq_pow_finrank (K:=K),Module.natCard_eq_pow_finrank (K:=K) (V:=LinearMap.ker L),
    Module.natCard_eq_pow_finrank (K:=K) (V:=(S ⊔ T ⊔ U).dualAnnihilator),
    Module.natCard_eq_pow_finrank (K:=K) (V:=S),Module.natCard_eq_pow_finrank (K:=K) (V:=T),
    Module.natCard_eq_pow_finrank (K:=K) (V:=U)]
  simp only [← pow_add]
  congr 1
  omega

lemma triple_sum [Fintype (Module.Dual K V)] (S T U : Submodule K V) :
    Nat.card V * Nat.card {p : V × V // p.1 ∈ S ∧ p.2 ∈ T ∧ p.1+p.2 ∈ U} =
      ∑ φ : Module.Dual K V,
        (if ∀ v ∈ S, φ v = 0 then Nat.card S else 0) *
        (if ∀ v ∈ T, φ v = 0 then Nat.card T else 0) *
        (if ∀ v ∈ U, φ v = 0 then Nat.card U else 0) := by
  rw [triple_volume S T U]
  let W := (S ⊔ T ⊔ U).dualAnnihilator
  have h : Nat.card W = ∑ φ : Module.Dual K V, if φ ∈ W then (1:ℕ) else 0 := by
    rw [sum_boole,Nat.cast_id,Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [h,sum_mul]
  refine sum_congr rfl fun φ _ => ?_
  have hh : φ ∈ W ↔ ((∀ x ∈ S, φ x = 0) ∧ ∀ x ∈ T, φ x = 0) ∧ ∀ x ∈ U, φ x = 0 := by
    simp only [W,Submodule.dualAnnihilator_sup_eq,Submodule.mem_inf,Submodule.mem_dualAnnihilator]
  simp only [hh,ite_mul,mul_ite,zero_mul,mul_zero,one_mul,ite_and]
  split_ifs <;> rfl
end Space

section Poly
open Polynomial
/-- A common denominator for values at all natural numbers. -/
lemma denominators (P : Polynomial ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∀ x : ℕ, ∃ a : ℤ, (d : ℚ) * P.eval (x:ℚ) = a := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨d,hd,H⟩ := hp
    obtain ⟨e,he,G⟩ := hq
    refine ⟨d*e, Nat.mul_pos hd he, fun x => ?_⟩
    obtain ⟨a,ha⟩ := H x
    obtain ⟨b,hb⟩ := G x
    refine ⟨e*a + d*b, ?_⟩
    rw [eval_add]
    push_cast
    rw [← ha, ← hb]
    ring
  | monomial n a =>
    refine ⟨a.den,a.den_pos,fun x => ⟨a.num*x^n, ?_⟩⟩
    rw [eval_monomial, ← mul_assoc, Rat.den_mul_eq_num]
    push_cast
    rfl

/-- Divisibility at the primes forces divisibility of a polynomial. -/
lemma drop_constant (P : Polynomial ℚ)
    (h : ∀ p : ℕ, p.Prime → ∃ k : ℕ, P.eval (p:ℚ) = (p:ℚ)*k) :
    P.coeff 0 = 0 := by
  obtain ⟨d,hd,H⟩ := denominators P.divX
  have hmul (p : ℕ) (hp : p.Prime) :
      ∃ z : ℤ, (d:ℚ)*P.coeff 0 = (p:ℚ)*(z:ℚ) := by
    obtain ⟨a,ha⟩ := H p
    obtain ⟨k,hk⟩ := h p hp
    have b := congrArg (Polynomial.eval (p:ℚ)) (divX_mul_X_add P)
    rw [eval_add, eval_mul, eval_X, eval_C,hk] at b
    refine ⟨d*(k:ℤ)-a,?_⟩
    push_cast
    rw [← ha]
    linear_combination (d:ℚ) * b
  obtain ⟨z,hz⟩ := hmul 2 Nat.prime_two
  let t : ℤ := 2*z
  have ht : (d:ℚ)*P.coeff 0 = (t:ℚ) := by simpa [t] using hz
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (t.natAbs+1)
  obtain ⟨w,hw⟩ := hmul p hprime
  have htw := ht.symm.trans hw
  have hdiv : (p:ℤ) ∣ t := ⟨w, by exact_mod_cast htw⟩
  have Z := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by simpa using (show t.natAbs < p from hp))
  rw [Z,Int.cast_zero] at ht
  exact (mul_eq_zero.mp ht).resolve_left (by positivity)

/-- Integer point counts remain polynomial after removing any known power
of the field size. The integrality assumption is only used at prime fields. -/
lemma remove_power (f : ∀ K : Type, [Field K] → [Fintype K] → ℕ) (r : ℕ)
    (P : Polynomial ℚ)
    (h : ∀ (K : Type) [Field K] [Fintype K],
      P.eval (Fintype.card K : ℚ) = (Fintype.card K : ℚ)^r * f K) :
    ∃ Q : Polynomial ℚ, ∀ (K : Type) [Field K] [Fintype K],
      Q.eval (Fintype.card K : ℚ) = (f K:ℚ) := by
  induction r generalizing P with
  | zero =>
    exact ⟨P, fun K _ _ => by simpa using h K⟩
  | succ r ih =>
    have hz : P.coeff 0 = 0 := by
      apply drop_constant
      intro p hp
      have : Fact p.Prime := ⟨hp⟩
      refine ⟨p^r * f (ZMod p),?_⟩
      have e := h (ZMod p)
      rw [ZMod.card] at e
      rw [e, pow_succ]
      push_cast
      ring
    apply ih P.divX
    intro K _ _
    have d := congrArg (Polynomial.eval (Fintype.card K:ℚ)) (divX_mul_X_add P)
    rw [eval_add, eval_mul, eval_X, eval_C, hz, add_zero, h, pow_succ] at d
    apply mul_right_cancel₀ (show (Fintype.card K:ℚ) ≠ 0 by positivity)
    rw [d]
    ring
end Poly

section Fibers
variable {n : ℕ} {K : Type} [Field K]

/-- Two commuting pairs complete a Manin quadruple exactly when
their sum commutes. This also works in characteristic two. -/
lemma commute_add {R : Type} [Ring R] (A B C D : R)
    (ac : A*C=C*A) (bd : B*D=D*B) :
    A*D-D*A=C*B-B*C ↔ (A+B)*(C+D)=(C+D)*(A+B) := by
  simp only [add_mul,mul_add,ac,bd]
  rw [sub_eq_sub_iff_add_eq_add]
  constructor
  · intro h
    linear_combination (norm := abel) h
  · intro h
    linear_combination (norm := abel) h

lemma pair_partition (n : ℕ) (K : Type) [Field K] [Fintype K] :
    let M := Matrix (Fin n) (Fin n) K
    Nat.card {X : Fin 4 → M // ManinRelations X} =
      ∑ A : M, ∑ B : M, Nat.card {p : M × M // A*p.1=p.1*A ∧ B*p.2=p.2*B ∧
        (A+B)*(p.1+p.2)=(p.1+p.2)*(A+B)} := by
  let M := Matrix (Fin n) (Fin n) K
  let F (z : M × M) := {p : M × M // z.1*p.1=p.1*z.1 ∧ z.2*p.2=p.2*z.2 ∧
        (z.1+z.2)*(p.1+p.2)=(p.1+p.2)*(z.1+z.2)}
  suffices h : Nat.card {X : Fin 4 → M // ManinRelations X} =
      Nat.card (Σ z : M × M, F z) by
    rw [Nat.card_sigma,Fintype.sum_prod_type] at h
    exact h
  apply Nat.card_congr
  refine {
    toFun := fun x => ⟨(x.val 0,x.val 1), ⟨(x.val 2,x.val 3),x.property.1,
      x.property.2.1,(commute_add _ _ _ _ x.property.1 x.property.2.1).mp x.property.2.2⟩⟩
    invFun := fun ⟨⟨a,b⟩,⟨⟨c,d⟩,p,q,r⟩⟩ => ⟨![a,b,c,d],
      p,q,(commute_add a b c d p q).mpr r⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro x
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  · rintro ⟨⟨a,b⟩,⟨⟨c,d⟩,p,q,r⟩⟩
    rfl

lemma fiber_dual (A B : Matrix (Fin n) (Fin n) K) [Fintype K]
    [Fintype (Module.Dual K (Matrix (Fin n) (Fin n) K))] :
    let M := Matrix (Fin n) (Fin n) K
    let w (φ : Module.Dual K M) (X : M) : ℕ :=
      if ∀ Y : M, X*Y=Y*X → φ Y = 0 then Nat.card {Y : M // X*Y=Y*X} else 0
    Nat.card M * Nat.card {p : M × M // A*p.1=p.1*A ∧ B*p.2=p.2*B ∧
        (A+B)*(p.1+p.2)=(p.1+p.2)*(A+B)} =
     ∑ φ : Module.Dual K M, w φ A * w φ B * w φ (A+B) := by
  let M := Matrix (Fin n) (Fin n) K
  let Z (X : M) : Submodule K M := {
    carrier := {Y : M | X*Y=Y*X}
    zero_mem' := by simp
    add_mem' := by
      intro u v hu hv
      change X*u=u*X at hu
      change X*v=v*X at hv
      change X*(u+v)=(u+v)*X
      rw [mul_add,add_mul,hu,hv]
    smul_mem' := by
      intro a u hu
      change X*u=u*X at hu
      change X*(a • u)=(a • u)*X
      rw [mul_smul_comm,smul_mul_assoc,hu] }
  refine Eq.trans (triple_sum (Z A) (Z B) (Z (A+B))) ?_
  refine sum_congr rfl fun φ _ => ?_
  have hw (X : M) : (@ite ℕ (∀ v ∈ Z X, φ v = 0) (Classical.propDecidable _) (Nat.card (Z X)) 0) =
      if ∀ Y : M, X*Y=Y*X → φ Y = 0 then Nat.card {Y : M // X*Y=Y*X} else 0 := by
    by_cases t : ∀ v ∈ Z X, φ v = 0
    · have u : ∀ Y : M, X*Y=Y*X → φ Y = 0 := t
      rw [if_pos t,if_pos u]
      rfl
    · have u : ¬ (∀ Y : M, X*Y=Y*X → φ Y = 0) := t
      rw [if_neg t,if_neg u]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (hw A) (hw B)) (hw (A+B))
end Fibers

/-- The full weighted correlation identity over every finite field. -/
theorem dual_identity (n : ℕ) (K : Type) [Field K] [Fintype K] :
    let M := Matrix (Fin n) (Fin n) K
    let _ : Fintype (Module.Dual K M) := Fintype.ofInjective (fun φ : Module.Dual K M => (φ : M → K)) DFunLike.coe_injective
    let c (X : M) := Nat.card {Y : M // X*Y=Y*X}
    let w (φ : Module.Dual K M) (X : M) : ℕ :=
      if ∀ Y : M, X*Y=Y*X → φ Y = 0 then c X else 0
    Fintype.card K ^ (n*n) * Nat.card {X : Fin 4 → M // ManinRelations X} =
      (∑ A : M, ∑ B : M, c A * c B * c (A+B)) +
      (∑ φ ∈ (univ : Finset (Module.Dual K M)).erase 0,
        ∑ A : M, ∑ B : M, w φ A * w φ B * w φ (A+B)) := by
  intro M inst c w
  let T (φ : Module.Dual K M) (A B : M) := w φ A * w φ B * w φ (A+B)
  have hc : Fintype.card K ^ (n*n) = Nat.card M := by
    rw [Module.natCard_eq_pow_finrank (K:=K), Nat.card_eq_fintype_card]
    simp [M,Module.finrank_matrix]
  have e (A : M) : w 0 A = c A := by simp [w]
  have z : ∑ A : M, ∑ B : M, c A * c B * c (A+B) = ∑ A : M, ∑ B : M, T 0 A B := by
    simp only [T,e]
  rw [hc,pair_partition n K,z,add_sum_erase _ (fun φ => ∑ A : M, ∑ B : M, T φ A B) (mem_univ 0)]
  conv_rhs => rw [sum_comm]
  simp_rw [mul_sum]
  refine sum_congr rfl fun A _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  exact fiber_dual A B

universe u
theorem at_larger_universe (n : ℕ) (P : Polynomial ℚ)
    (h : ∀ (K : Type) [Field K] [Fintype K],
      (Nat.card {M : Fin 4 → Matrix (Fin n) (Fin n) K // ManinRelations M} : ℚ) =
        P.eval (Fintype.card K : ℚ))
    (F : Type u) [Field F] [Fintype F] :
    (Nat.card {M : Fin 4 → Matrix (Fin n) (Fin n) F // ManinRelations M} : ℚ) =
      P.eval (Fintype.card F : ℚ) := by
  classical
  let K := Shrink.{0} F
  let : Field K := (equivShrink.{0} F).symm.field
  let E : K ≃+* F := Shrink.ringEquiv.{0,_} F
  let : Fintype K := Fintype.ofEquiv F E.symm.toEquiv
  let R := E.mapMatrix (m := Fin n)
  have transport : Nat.card {M : Fin 4 → Matrix (Fin n) (Fin n) F // ManinRelations M} =
      Nat.card {M : Fin 4 → Matrix (Fin n) (Fin n) K // ManinRelations M} := by
    apply Nat.card_congr
    refine Equiv.subtypeEquiv (Equiv.piCongrRight fun _ : Fin 4 => R.symm.toEquiv) ?_
    intro M
    change ManinRelations M ↔ ManinRelations (fun i => R.symm (M i))
    unfold ManinRelations
    simp only [← map_mul, ← map_sub, EmbeddingLike.apply_eq_iff_eq]
  rw [transport, ← Fintype.card_congr E.toEquiv]
  exact h K

theorem main : H1 → H2 → type_of% @OMA.S_mo_468145.main := by
  intro h₁ h₂ n
  obtain ⟨P,hp⟩ := h₁ n
  obtain ⟨Q,hq⟩ := h₂ n
  let f : ∀ K : Type, [Field K] → [Fintype K] → ℕ :=
    fun K _ _ => Nat.card {X : Fin 4 → Matrix (Fin n) (Fin n) K // ManinRelations X}
  suffices h : ∀ (K : Type) [Field K] [Fintype K],
      (P+Q).eval (Fintype.card K:ℚ) = (Fintype.card K:ℚ)^(n*n) * f K by
    obtain ⟨R,hr⟩ := remove_power f (n*n) (P+Q) h
    exact ⟨R,at_larger_universe n R (fun K _ _ => (hr K).symm)⟩
  intro K _ _
  rw [Polynomial.eval_add,← hp K,← hq K]
  exact_mod_cast (dual_identity n K).symm

end
end OMA.R_mo_468145_R3

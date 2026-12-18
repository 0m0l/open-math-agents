import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H3_R1
import Mathlib

/-! The projective mod-three action supplies the switch except on the rational-root and cube-j loci. -/
namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H3_R1_H1_R2
open scoped Classical
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point Polynomial
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], (∃ t : ℚ, t^3 = E.j) →
    ∃ E' : WeierstrassCurve.Affine ℚ, ∃ _ : E'.IsElliptic,
      ((¬∃ H : AddSubgroup E'.galoisRepresentation.V, Nat.card H = 3 ∧
        ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E'.galoisRepresentation.ρ σ x ∈ H) ∧
      ∃ σ τ : Field.absoluteGaloisGroup ℚ,
        (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.toAlgHom w = w ∧ τ.toAlgHom w = w) ∧
        ∃ x : E'.galoisRepresentation.V, 3 • x = 0 ∧
          E'.galoisRepresentation.ρ σ (E'.galoisRepresentation.ρ τ x) ≠
            E'.galoisRepresentation.ρ τ (E'.galoisRepresentation.ρ σ x)) ∧
      ∃ e : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).ker ≃+ (nsmulAddMonoidHom (α := E'.galoisRepresentation.V) 5).ker, ∀ (σ : Field.absoluteGaloisGroup ℚ) (x y : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).ker),
      (y : E.galoisRepresentation.V) = E.galoisRepresentation.ρ σ x →
      (e y : E'.galoisRepresentation.V) = E'.galoisRepresentation.ρ σ (e x)

def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], (¬ ∃ u : ℚ, u^3 = E.j) →
    (∃ t : ℚ, t ≠ 0 ∧ E.j*t = (t+27)*(t+3)^3) →
    ∃ E' : WeierstrassCurve.Affine ℚ, ∃ _ : E'.IsElliptic,
      ((¬∃ H : AddSubgroup E'.galoisRepresentation.V, Nat.card H = 3 ∧
        ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E'.galoisRepresentation.ρ σ x ∈ H) ∧
      ∃ σ τ : Field.absoluteGaloisGroup ℚ,
        (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.toAlgHom w = w ∧ τ.toAlgHom w = w) ∧
        ∃ x : E'.galoisRepresentation.V, 3 • x = 0 ∧
          E'.galoisRepresentation.ρ σ (E'.galoisRepresentation.ρ τ x) ≠
            E'.galoisRepresentation.ρ τ (E'.galoisRepresentation.ρ σ x)) ∧
      ∃ e : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).ker ≃+ (nsmulAddMonoidHom (α := E'.galoisRepresentation.V) 5).ker, ∀ (σ : Field.absoluteGaloisGroup ℚ) (x y : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).ker),
      (y : E.galoisRepresentation.V) = E.galoisRepresentation.ρ σ x →
      (e y : E'.galoisRepresentation.V) = E'.galoisRepresentation.ρ σ (e x)

lemma triple_point_iff {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve K)
    {x y : K} (h : W.toAffine.Nonsingular x y) :
    3 • (Point.some x y h) = 0 ↔ W.Ψ₃.eval x = 0 := by
  let N := 3*x^2 + 2*W.a₂*x + W.a₄ - W.a₁*y
  let D := y - W.toAffine.negY x y
  have algebra : N^2 + W.a₁*N*D - (W.a₂+3*x)*D^2 = -W.Ψ₃.eval x := by
    dsimp [N,D,negY,WeierstrassCurve.Ψ₃]
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_C, Polynomial.eval_ofNat, b₂, b₄, b₆, b₈]
    linear_combination -(W.a₁^2+4*W.a₂+12*x) * ((equation_iff' ..).mp h.1)
  let P := Point.some x y h
  change 3 • P = 0 ↔ _
  rw [show 3 • P = P+P+P by abel, add_eq_zero_iff_eq_neg]
  by_cases hy : y = W.toAffine.negY x y
  · have hd : D = 0 := sub_eq_zero.mpr hy
    have hn : N ≠ 0 := by
      rcases ((nonsingular_iff ..).mp h).2 with hn|hn
      · exact sub_ne_zero.mpr (Ne.symm hn)
      · exact (hn hy).elim
    rw [show P+P = 0 from add_self_of_Y_eq hy]
    have hp : P ≠ 0 := by intro e; change Point.some x y h = Point.zero at e; cases e
    simp only [zero_eq_neg, hp, false_iff]
    intro he
    rw [hd, he] at algebra
    simp_all
  · have hd : D ≠ 0 := sub_ne_zero.mpr hy
    let slope := W.toAffine.slope x x y y
    have hs : slope = N / D := slope_of_Y_ne rfl hy
    have hx : W.toAffine.addX x x slope = x ↔ W.Ψ₃.eval x = 0 := by
      rw [addX,hs]
      constructor
      · intro he
        field_simp [hd] at he
        linear_combination algebra - he
      · intro he
        field_simp [hd]
        linear_combination algebra - he
    let hP := nonsingular_add h h (fun hxy => hy hxy.right)
    have hadd : P+P = Point.some _ _ hP := add_of_Y_ne hy
    rw [← hx]
    constructor
    · intro e
      exact Point.X_eq_iff.mpr (Or.inr (hadd.symm.trans e) : Point.some _ _ hP = P ∨ Point.some _ _ hP = -P)
    · intro e
      rcases (Point.X_eq_iff (h₁:=hP) (h₂:=h)).mp e with e|e
      · have impossible : P + P = P + 0 := (hadd.trans e).trans (add_zero P).symm
        have hz := add_left_cancel impossible
        change Point.some x y h = Point.zero at hz
        cases hz
      · exact hadd.trans e

lemma order_three {A : Type*} [AddCommGroup A] {u : A} (hne : u ≠ 0) (hu : 3 • u = 0) :
    addOrderOf u = 3 :=
  ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hu)).resolve_left
    (fun h => hne (AddMonoid.addOrderOf_eq_one_iff.mp h))

lemma sign_of_mem_line {A : Type*} [AddCommGroup A] {u v : A} (hu : addOrderOf u = 3)
    (hv : v ≠ 0) (h : v ∈ AddSubgroup.zmultiples u) : v = u ∨ v = -u := by
  obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  have he := mod_addOrderOf_zsmul u k
  rw [hu] at he
  have h3 := addOrderOf_nsmul_eq_zero u
  rw [hu] at h3
  have cases : k%3 = 0 ∨ k%3 = 1 ∨ k%3 = 2 := by omega
  norm_num only [Nat.cast_ofNat] at he
  obtain h|h|h := cases
  · rw [h,zero_zsmul] at he
    exact (hv he.symm).elim
  · left
    simpa [h] using he.symm
  · right
    rw [← he,h,show (2:ℤ) = (2:ℕ) by norm_num, natCast_zsmul]
    have : (2:ℕ) • u + u = 0 := by simpa only [show (3:ℕ) = 2+1 by rfl, succ_nsmul] using h3
    exact eq_neg_of_add_eq_zero_left this

theorem root_lines : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (z : Fin 4 → AlgebraicClosure ℚ), Function.Injective z →
    (∀ i, Polynomial.aeval (z i) E.Ψ₃ = 0) →
    ∃ L : Fin 4 → AddSubgroup E.galoisRepresentation.V, Function.Injective L ∧
      (∀ i, Nat.card (L i) = 3) ∧
      (∀ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 3 → ∃ i, L i = H) ∧
      ∀ (g : Field.absoluteGaloisGroup ℚ) (i j : Fin 4), g.toAlgHom (z i) = z j →
        (L i).map (E.galoisRepresentation.ρ g).toAddMonoidHom = L j := by
  classical
  intro E _ z hz hr
  let K := AlgebraicClosure ℚ
  let W := E.map (algebraMap ℚ K)
  have eval (x : K) : W.Ψ₃.eval x = Polynomial.aeval x E.Ψ₃ := by
    rw [show W.Ψ₃ = E.Ψ₃.map (algebraMap ℚ K) from E.map_Ψ₃ _,Polynomial.eval_map]
    rfl
  have exists_y (x : K) : ∃ y, W.toAffine.Nonsingular x y := by
    obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq
      ((W.a₁*x+W.a₃)^2 + 4*(x^3+W.a₂*x^2+W.a₄*x+W.a₆)) (by decide : 0 < 2)
    refine ⟨(d-(W.a₁*x+W.a₃))/2, W.toAffine.equation_iff_nonsingular.mp ?_⟩
    rw [equation_iff']
    linear_combination (1/4:K)*hd
  choose y hy using exists_y
  let P (i : Fin 4) : W.toAffine.Point := Point.some (z i) (y (z i)) (hy (z i))
  have ord (i) : addOrderOf (P i) = 3 :=
    order_three (Point.some_ne_zero _) ((triple_point_iff W _).mpr ((eval _).trans (hr i)))
  let L (i : Fin 4) := AddSubgroup.zmultiples (P i)
  have card (i) : Nat.card (L i) = 3 := (Nat.card_zmultiples _).trans (ord i)
  have findx (x : K) (hx : W.Ψ₃.eval x = 0) : ∃ i, z i = x := by
    have hne := W.Ψ₃_ne_zero (by norm_num : (3:K) ≠ 0)
    let roots := W.Ψ₃.roots.toFinset
    have sub : Finset.univ.image z ⊆ roots := by
      intro v hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr ((eval _).trans (hr i)))
    have eq : Finset.univ.image z = roots := by
      apply Finset.eq_of_subset_of_card_le sub
      rw [Finset.card_image_of_injective _ hz, Finset.card_univ,Fintype.card_fin]
      exact (Multiset.toFinset_card_le _).trans (W.Ψ₃.card_roots'.trans W.natDegree_Ψ₃_le)
    have hmem : x ∈ roots := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hx)
    rw [← eq,Finset.mem_image] at hmem
    exact ⟨hmem.choose,hmem.choose_spec.2⟩
  refine ⟨L,?_,card,?_,?_⟩
  · intro i j h
    have hm : P i ∈ L j := h ▸ AddSubgroup.mem_zmultiples _
    exact hz (Point.X_eq_iff.mpr (sign_of_mem_line (ord j) (Point.some_ne_zero _) hm))
  · intro H cardH
    change AddSubgroup W.toAffine.Point at H
    change Nat.card H = 3 at cardH
    let : Finite H := Nat.finite_of_card_ne_zero (by omega)
    let : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u,hu⟩ := exists_ne (0:H)
    have hu0 : (u : W.toAffine.Point) ≠ 0 := fun h => hu (Subtype.ext h)
    have hut : 3 • (u : W.toAffine.Point) = 0 := by
      have he := card_nsmul_eq_zero' (x:=u)
      rw [cardH] at he
      exact congrArg Subtype.val he
    obtain ⟨p,hp,hut,hu0⟩ : ∃ p : W.toAffine.Point, p ∈ H ∧ 3 • p = 0 ∧ p ≠ 0 :=
      ⟨u,u.property,hut,hu0⟩
    cases p with
    | zero => exact (hu0 rfl).elim
    | some x v hv =>
      obtain ⟨i,hi⟩ := findx x ((triple_point_iff W hv).mp hut)
      have ep : P i = Point.some x v hv ∨ P i = -Point.some x v hv := Point.X_eq_iff.mp hi
      refine ⟨i, AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le.mpr ?_) (by rw [cardH,card])⟩
      rcases ep with e|e
      · exact e ▸ hp
      · exact e ▸ H.neg_mem hp
  · intro g i j hg
    let F : W.toAffine.Point →+ W.toAffine.Point := (E.galoisRepresentation.ρ g).toAddMonoidHom
    change (AddSubgroup.zmultiples (P i)).map F = L j
    rw [F.map_zmultiples]
    have eq : F (P i) = P j ∨ F (P i) = -P j := by
      change Point.some (g.toAlgHom (z i)) (g.toAlgHom (y (z i))) _ = P j ∨
        Point.some (g.toAlgHom (z i)) (g.toAlgHom (y (z i))) _ = -P j
      exact Point.X_eq_iff.mp hg
    change AddSubgroup.zmultiples (F (P i)) = AddSubgroup.zmultiples (P j)
    rcases eq with e|e
    · rw [e]
    · rw [e, AddSubgroup.zmultiples_neg]

lemma square_fixes_quadratic (s : Field.absoluteGaloisGroup ℚ)
    (w : AlgebraicClosure ℚ) (hw : w^2 = -3) : (s*s).toAlgHom w = w := by
  change s.toAlgHom (s.toAlgHom w) = w
  have he : (s.toAlgHom w)^2 = w^2 := by rw [← map_pow,hw,map_neg]; congr 1; exact map_ofNat s.toAlgHom 3
  obtain h|h := sq_eq_sq_iff_eq_or_eq_neg.mp he
  · rw [h,h]
  · rw [h,map_neg,h,neg_neg]

lemma actions_differ {A : Type*} [AddCommGroup A] (L : AddSubgroup A)
    (hcard : Nat.card L = 3) (f g : A →+ A) (hm : L.map f ≠ L.map g) :
    ∃ x : A, 3 • x = 0 ∧ f x ≠ g x := by
  by_contra! same
  apply hm
  have eq (x : A) (hx : x ∈ L) : f x = g x := by
    apply same
    have h := card_nsmul_eq_zero' (x := (⟨x,hx⟩ : L))
    rw [hcard] at h
    exact congrArg Subtype.val h
  ext y
  simp only [AddSubgroup.mem_map]
  constructor <;> rintro ⟨x,hx,rfl⟩
  · exact ⟨x,hx,(eq x hx).symm⟩
  · exact ⟨x,hx,eq x hx⟩

theorem pairing_factorization {K : Type*} [CommRing K] (u v w x y : K) :
    (y^3-(u*v+u*w+u*x+v*w+v*x+w*x)*y^2+((-(u+v+w+x))*(-(u*v*w+u*v*x+u*w*x+v*w*x))-4*(u*v*w*x))*y+(4*(u*v+u*w+u*x+v*w+v*x+w*x)*(u*v*w*x)-(-(u+v+w+x))^2*(u*v*w*x)-(-(u*v*w+u*v*x+u*w*x+v*w*x))^2)) =
    (y-(u*v+w*x))*(y-(u*w+v*x))*(y-(u*x+v*w)) := by
  ring

theorem division_resolvent (E : WeierstrassCurve ℚ) (y : ℚ) :
    27*(y^3-E.b₄*y^2+((E.b₂/3)*E.b₆-4*(E.b₈/3))*y+(4*E.b₄*(E.b₈/3)-(E.b₂/3)^2*(E.b₈/3)-E.b₆^2)) =
    (3*y-E.b₄)^3 + E.Δ := by
  unfold WeierstrassCurve.Δ
  linear_combination (9*E.b₄-9*y)*E.b_relation

theorem irreducible_resolvent_iff (E : WeierstrassCurve ℚ) :
    Irreducible (((3*X-C E.b₄)^3+C E.Δ : ℚ[X])) ↔ ¬ ∃ t : ℚ, t^3 = E.Δ := by
  have hd : (((3*X-C E.b₄)^3+C E.Δ : ℚ[X])).natDegree = 3 := by compute_degree!
  constructor
  · rintro hi ⟨t,ht⟩
    apply hi.not_isRoot_of_natDegree_ne_one (by omega) (x := (E.b₄-t)/3)
    simp only [IsRoot,eval_add,eval_pow,eval_sub,eval_mul,eval_ofNat,eval_X,eval_C]
    linear_combination -ht
  · intro h
    apply irreducible_of_degree_le_three_of_not_isRoot (by simp [hd])
    intro y hy
    apply h
    refine ⟨E.b₄-3*y,?_⟩
    simp only [IsRoot,eval_add,eval_pow,eval_sub,eval_mul,eval_ofNat,eval_X,eval_C] at hy
    linear_combination -hy

theorem discriminant_cube_iff_j_cube (E : WeierstrassCurve ℚ) [E.IsElliptic] (hj : E.j ≠ 0) :
    (∃ t : ℚ, t^3 = E.Δ) ↔ ∃ t : ℚ, t^3 = E.j := by
  have hd := E.Δ'.ne_zero
  rw [coe_Δ'] at hd
  have hid : E.j*E.Δ = E.c₄^3 := by
    rw [j, Units.val_inv_eq_inv_val, coe_Δ']
    field_simp
  constructor
  · rintro ⟨t,ht⟩
    have ht0 : t ≠ 0 := by rintro rfl; simp_all
    exact ⟨E.c₄/t, by rw [div_pow,ht,div_eq_iff hd]; exact hid.symm⟩
  · rintro ⟨t,ht⟩
    exact ⟨E.c₄/t, by rw [div_pow,ht,div_eq_iff hj,mul_comm]; exact hid.symm⟩

theorem irreducible_resolvent_iff_j (E : WeierstrassCurve ℚ) [E.IsElliptic] (hj : E.j ≠ 0) :
    Irreducible (((3*X-C E.b₄)^3+C E.Δ : ℚ[X])) ↔ ¬ ∃ t : ℚ, t^3 = E.j := by
  rw [irreducible_resolvent_iff, discriminant_cube_iff_j_cube E hj]
theorem switch_of_one_cycle (E : WeierstrassCurve.Affine ℚ) [hE : E.IsElliptic]
    (hi : Irreducible E.Ψ₃) (t : Gal((AlgebraicClosure ℚ)/ℚ))
    (ht : ∃! x : E.Ψ₃.rootSet (AlgebraicClosure ℚ), (t*t) • x = x) : ∃ E' : WeierstrassCurve.Affine ℚ, ∃ _ : E'.IsElliptic,
      ((¬∃ H : AddSubgroup E'.galoisRepresentation.V, Nat.card H = 3 ∧
        ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E'.galoisRepresentation.ρ σ x ∈ H) ∧
      ∃ σ τ : Field.absoluteGaloisGroup ℚ,
        (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.toAlgHom w = w ∧ τ.toAlgHom w = w) ∧
        ∃ x : E'.galoisRepresentation.V, 3 • x = 0 ∧
          E'.galoisRepresentation.ρ σ (E'.galoisRepresentation.ρ τ x) ≠
            E'.galoisRepresentation.ρ τ (E'.galoisRepresentation.ρ σ x)) ∧
      ∃ e : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).ker ≃+ (nsmulAddMonoidHom (α := E'.galoisRepresentation.V) 5).ker, ∀ (σ : Field.absoluteGaloisGroup ℚ) (x y : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).ker),
      (y : E.galoisRepresentation.V) = E.galoisRepresentation.ρ σ x →
      (e y : E'.galoisRepresentation.V) = E'.galoisRepresentation.ρ σ (e x) := by
  classical
  let K := AlgebraicClosure ℚ
  letI : Normal ℚ K := by
    convert @IsAlgClosure.normal ℚ (AlgebraicClosure ℚ) _ _ _ (AlgebraicClosure.instIsAlgClosure ℚ) using 1 <;> apply Subsingleton.elim
  let A := E.Ψ₃.rootSet K
  let G := Gal(K/ℚ)
  have card : Fintype.card A = 4 := by
    dsimp only [A]
    rw [card_rootSet_eq_natDegree (K := K) hi.separable (IsAlgClosed.splits _)]
    exact E.natDegree_Ψ₃ (by norm_num)
  let e : A ≃ Fin 4 := Fintype.equivFinOfCardEq card
  let z (i : Fin 4) : K := (e.symm i).val
  obtain ⟨L,hL,cards,allLines,cov⟩ := root_lines E z (Subtype.val_injective.comp e.symm.injective)
    (fun i => (mem_rootSet.mp (e.symm i).property).2)
  let line (x : A) := L (e x)
  have inj : Function.Injective line := hL.comp e.injective
  have equiv (g : G) (x : A) : (line x).map (E.galoisRepresentation.ρ g).toAddMonoidHom =
      line (g • x) := by
    apply cov
    simp only [z, e.symm_apply_apply]; rfl
  have trans (x y : A) : ∃ g : G, g • x = y := by
    have conj : IsConjRoot ℚ (y : K) (x : K) :=
      (minpoly.eq_of_irreducible hi (mem_rootSet.mp y.2).2).symm.trans
       (minpoly.eq_of_irreducible hi (mem_rootSet.mp x.2).2)
    obtain ⟨g,hg⟩ := conj.exists_algEquiv
    exact ⟨g, Subtype.ext hg⟩
  obtain ⟨i,fix,only⟩ := ht
  change ∀ x : A, (t*t) • x = x → x = i at only
  have move (x : A) : ∃ g : G, g • x ≠ x := by
    obtain ⟨g,hg⟩ := trans x (e.symm (e x+1))
    refine ⟨g,fun he => ?_⟩
    have hh := congrArg e (hg.symm.trans he)
    simpa using hh
  obtain ⟨g,hg⟩ := move i
  let u := g*t*g⁻¹
  let a := t*t
  let b := u*u
  have hconj : b = g*a*g⁻¹ := by dsimp [b,u,a]; group
  have bm : b • i ≠ i := by
    intro hb
    rw [hconj, mul_smul, mul_smul] at hb
    have h := congrArg (fun x : A => g⁻¹ • x) hb
    simp only [inv_smul_smul] at h
    have he := only (g⁻¹ • i) h
    exact hg (by simpa using (congrArg (fun x : A => g • x) he).symm)
  refine ⟨E,hE,⟨?_,?_⟩,AddEquiv.refl _,fun _ _ _ h => h⟩
  · rintro ⟨H,hH,stable⟩
    obtain ⟨j,rfl⟩ := allLines H hH
    let x := e.symm j
    have hline : line x = L j := by simp [line,x]
    obtain ⟨v,hv⟩ := move x
    have le : line (v • x) ≤ line x := by
      rw [← equiv, AddSubgroup.map_le_iff_le_comap,hline]; exact stable v
    let : Finite (line x) := Nat.finite_of_card_ne_zero (by rw [hline,cards]; decide)
    exact hv (inj (AddSubgroup.eq_of_le_of_card_ge le (by simp only [line,cards]; exact le_rfl)))
  · have hn : (a*b) • i ≠ (b*a) • i := by
      rw [mul_smul a b i,mul_smul b a i,show a • i = i from fix]
      exact fun h => bm (only _ h)
    have hm : (line i).map (E.galoisRepresentation.ρ (a*b)).toAddMonoidHom ≠
        (line i).map (E.galoisRepresentation.ρ (b*a)).toAddMonoidHom := by
      rw [equiv,equiv]; exact fun h => hn (inj h)
    obtain ⟨x,hx,ne⟩ := actions_differ (line i) (cards _) _ _ hm
    refine ⟨a,b,fun w hw => ⟨square_fixes_quadratic t w hw,square_fixes_quadratic u w hw⟩,x,hx,?_⟩
    let a₀ : Field.absoluteGaloisGroup ℚ := a
    let b₀ : Field.absoluteGaloisGroup ℚ := b
    change E.galoisRepresentation.ρ (a₀*b₀) x ≠ E.galoisRepresentation.ρ (b₀*a₀) x at ne
    rw [map_mul (E.galoisRepresentation.ρ) a₀ b₀,map_mul (E.galoisRepresentation.ρ) b₀ a₀] at ne
    exact ne

private theorem squared_perm_fixed (p : Equiv.Perm (Fin 4)) (hn : p ≠ 1) (h3 : p^3 = 1) :
    ∃! i, p (p i) = i := by
  unfold ExistsUnique
  decide +revert

theorem switch_of_image_order (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (hi : Irreducible E.Ψ₃)
    (hd : 3 ∣ Nat.card (MulAction.toPermHom Gal((AlgebraicClosure ℚ)/ℚ)
      (E.Ψ₃.rootSet (AlgebraicClosure ℚ))).range) : ∃ E' : WeierstrassCurve.Affine ℚ, ∃ _ : E'.IsElliptic,
      ((¬∃ H : AddSubgroup E'.galoisRepresentation.V, Nat.card H = 3 ∧
        ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E'.galoisRepresentation.ρ σ x ∈ H) ∧
      ∃ σ τ : Field.absoluteGaloisGroup ℚ,
        (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.toAlgHom w = w ∧ τ.toAlgHom w = w) ∧
        ∃ x : E'.galoisRepresentation.V, 3 • x = 0 ∧
          E'.galoisRepresentation.ρ σ (E'.galoisRepresentation.ρ τ x) ≠
            E'.galoisRepresentation.ρ τ (E'.galoisRepresentation.ρ σ x)) ∧
      ∃ e : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).ker ≃+ (nsmulAddMonoidHom (α := E'.galoisRepresentation.V) 5).ker, ∀ (σ : Field.absoluteGaloisGroup ℚ) (x y : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).ker),
      (y : E.galoisRepresentation.V) = E.galoisRepresentation.ρ σ x →
      (e y : E'.galoisRepresentation.V) = E'.galoisRepresentation.ρ σ (e x) := by
  classical
  let A := E.Ψ₃.rootSet (AlgebraicClosure ℚ)
  let ρ := MulAction.toPermHom Gal((AlgebraicClosure ℚ)/ℚ) A
  obtain ⟨v,hv⟩ := exists_prime_orderOf_dvd_card' (G := ρ.range) 3 hd
  obtain ⟨t,ht⟩ := v.property
  have ho : orderOf (ρ t) = 3 := by rw [ht, Subgroup.orderOf_coe,hv]
  have card : Fintype.card A = 4 :=
    (card_rootSet_eq_natDegree (K := AlgebraicClosure ℚ) hi.separable (IsAlgClosed.splits _)).trans
      (E.natDegree_Ψ₃ (by norm_num))
  let e := Fintype.equivFinOfCardEq card
  let p := e.permCongrHom (ρ t)
  have hn : p ≠ 1 := by
    intro hh
    have h : ρ t = 1 := e.permCongrHom.injective (hh.trans (map_one _).symm)
    simp [h] at ho
  have hpow : p^3 = 1 := by
    change (e.permCongrHom (ρ t))^3 = 1
    rw [← map_pow, ← ho, pow_orderOf_eq_one,map_one]
  obtain ⟨i,fix,only⟩ := squared_perm_fixed p hn hpow
  apply switch_of_one_cycle E hi t
  refine ⟨e.symm i, ?_, ?_⟩
  · apply e.injective
    simpa [p,Equiv.permCongrHom,Equiv.permCongr,e,mul_smul,ρ] using fix
  · intro x hx
    apply e.injective
    rw [e.apply_symm_apply]
    apply only
    simpa [p,Equiv.permCongrHom,Equiv.permCongr,mul_smul,ρ] using congrArg e hx
theorem absolute_image_card (p : ℚ[X]) (hs : p.Separable) :
    Nat.card (MulAction.toPermHom Gal((AlgebraicClosure ℚ)/ℚ)
      (p.rootSet (AlgebraicClosure ℚ))).range = Module.finrank ℚ p.SplittingField := by
  classical
  let K := AlgebraicClosure ℚ
  let : Normal ℚ K := by
    convert @IsAlgClosure.normal ℚ (AlgebraicClosure ℚ) _ _ _ (AlgebraicClosure.instIsAlgClosure ℚ) using 1 <;> apply Subsingleton.elim
  let : Fact ((p.map (algebraMap ℚ K)).Splits) := ⟨IsAlgClosed.splits _⟩
  let ρ := MulAction.toPermHom Gal(K/ℚ) (p.rootSet K)
  let f := Gal.galActionHom p K
  have he (g : Gal(K/ℚ)) : f (Gal.restrict p K g) = ρ g := by
    ext x
    exact Gal.galActionHom_restrict p K g x
  have eqr : ρ.range = f.range := by
    ext a; constructor
    · rintro ⟨g,rfl⟩; exact ⟨_,he g⟩
    · rintro ⟨v,rfl⟩
      obtain ⟨g,rfl⟩ := Gal.restrict_surjective p K v
      exact ⟨g,(he g).symm⟩
  change Nat.card ρ.range = _
  rw [eqr, ← Gal.card_of_separable hs]
  exact Nat.card_congr (Equiv.ofInjective f (Gal.galActionHom_injective p K)).symm

private theorem resolvent_root (E : WeierstrassCurve ℚ) :
    ∃ y : E.Ψ₃.SplittingField, aeval y (((3*X-C E.b₄)^3+C E.Δ : ℚ[X])) = 0 := by
  classical
  let K := E.Ψ₃.SplittingField
  let φ := algebraMap ℚ K
  let P := E.Ψ₃.map φ
  let V := E.map φ
  have he : P = V.Ψ₃ := (E.map_Ψ₃ φ).symm
  have hs : P.Splits := SplittingField.splits E.Ψ₃
  have hc : P.roots.card = 4 := hs.natDegree_eq_card_roots.symm.trans
    (he ▸ V.natDegree_Ψ₃ (by norm_num))
  obtain ⟨u,v,w,x,hx⟩ := Multiset.card_eq_four.mp hc
  have hfac := hs.eq_prod_roots
  have hl : P.leadingCoeff = 3 := he ▸ V.leadingCoeff_Ψ₃ (by norm_num)
  rw [hl,hx] at hfac
  have H (r : K) : 3*r^4+V.b₂*r^3+3*V.b₄*r^2+3*V.b₆*r+V.b₈ =
      3*((r-u)*(r-v)*(r-w)*(r-x)) := by
    have hh := congrArg (eval r) hfac
    rw [he] at hh
    simpa [WeierstrassCurve.Ψ₃,mul_assoc] using hh
  let y := u*v+w*x
  have h0 := H 0
  have h1 := H 1
  have hm := H (-1)
  have h2 := H 2
  have ha : V.b₂/3 = -(u+v+w+x) := by linear_combination (h2-3*h1-hm+3*h0)/18
  have hb : V.b₄ = u*v+u*w+u*x+v*w+v*x+w*x := by linear_combination (h1+hm-2*h0)/6
  have hc' : V.b₆ = -(u*v*w+u*v*x+u*w*x+v*w*x) := by
    linear_combination (h1-hm)/6-(h2-3*h1-hm+3*h0)/18
  have hd : V.b₈/3 = u*v*w*x := by linear_combination h0/3
  have zero : (y^3-V.b₄*y^2+((V.b₂/3)*V.b₆-4*(V.b₈/3))*y+(4*V.b₄*(V.b₈/3)-(V.b₂/3)^2*(V.b₈/3)-V.b₆^2)) = 0 := by
    rw [ha,hb,hc',hd,pairing_factorization]; simp [y]
  refine ⟨y,?_⟩
  simp only [map_add,map_pow,map_sub,map_mul,map_ofNat,aeval_X,aeval_C]
  change (3*y-φ E.b₄)^3+φ E.Δ=0
  rw [← E.map_b₄, ← E.map_Δ]
  change (3*y-V.b₄)^3+V.Δ=0
  unfold WeierstrassCurve.Δ
  linear_combination 27*zero-(9*V.b₄-9*y)*V.b_relation

theorem switch_of_irreducibles (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (hq : Irreducible E.Ψ₃) (hc : Irreducible (((3*X-C E.b₄)^3+C E.Δ : ℚ[X]))) : ∃ E' : WeierstrassCurve.Affine ℚ, ∃ _ : E'.IsElliptic,
      ((¬∃ H : AddSubgroup E'.galoisRepresentation.V, Nat.card H = 3 ∧
        ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E'.galoisRepresentation.ρ σ x ∈ H) ∧
      ∃ σ τ : Field.absoluteGaloisGroup ℚ,
        (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.toAlgHom w = w ∧ τ.toAlgHom w = w) ∧
        ∃ x : E'.galoisRepresentation.V, 3 • x = 0 ∧
          E'.galoisRepresentation.ρ σ (E'.galoisRepresentation.ρ τ x) ≠
            E'.galoisRepresentation.ρ τ (E'.galoisRepresentation.ρ σ x)) ∧
      ∃ e : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).ker ≃+ (nsmulAddMonoidHom (α := E'.galoisRepresentation.V) 5).ker, ∀ (σ : Field.absoluteGaloisGroup ℚ) (x y : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).ker),
      (y : E.galoisRepresentation.V) = E.galoisRepresentation.ρ σ x →
      (e y : E'.galoisRepresentation.V) = E'.galoisRepresentation.ρ σ (e x) := by
  apply switch_of_image_order E hq
  rw [absolute_image_card _ hq.separable]
  obtain ⟨y,hy⟩ := resolvent_root E
  have h := minpoly.degree_dvd (K := ℚ) (L := E.Ψ₃.SplittingField) (IsIntegral.of_finite ℚ y)
  rw [← minpoly.eq_of_irreducible hc hy, natDegree_mul_C] at h
  · convert h using 1
    symm
    compute_degree!
  · exact inv_ne_zero (leadingCoeff_ne_zero.mpr hc.ne_zero)
set_option maxHeartbeats 1000000 in
theorem monic_quartic_test {K : Type*} [Field K] (A B J D : K)
    (hlin : ∀ x : K, x^4+A*x^3+B*x^2+J*x+D ≠ 0)
    (hquad : ∀ y : K, (y^3-B*y^2+(A*J-4*D)*y+(4*B*D-A^2*D-J^2)) ≠ 0) :
    Irreducible (X^4+C A*X^3+C B*X^2+C J*X+C D) := by
  let P : K[X] := X^4+C A*X^3+C B*X^2+C J*X+C D
  have hd : P.natDegree = 4 := by dsimp [P]; compute_degree!
  have hm : P.Monic := by dsimp [P]; monicity!
  have no (x : K) : P.eval x ≠ 0 := by simpa [P] using hlin x
  change Irreducible P
  rw [hm.irreducible_iff_natDegree]
  refine ⟨fun h ↦ by simp [h] at hd, ?_⟩
  intro f g hf hg hfg
  by_contra! h
  have sum := natDegree_mul hf.ne_zero hg.ne_zero
  rw [hfg, hd] at sum
  have notone (v w : K[X]) (hv : v.Monic) (he : v*w=P) : v.natDegree ≠ 1 := by
    intro h1
    apply no (-v.coeff 0)
    rw [← he, eval_mul]
    have hv0 : eval (-v.coeff 0) v = 0 := by conv_rhs => skip
                                             conv_lhs => arg 2; rw [hv.eq_X_add_C h1]
                                             simp
    rw [hv0, zero_mul]
  have nf := notone f g hf hfg
  have ng := notone g f hg (by rwa [mul_comm])
  have df : f.natDegree = 2 := by omega
  have dg : g.natDegree = 2 := by omega
  have mf : f.coeff 2 = 1 := df ▸ hf.coeff_natDegree
  have mg : g.coeff 2 = 1 := dg ▸ hg.coeff_natDegree
  have hc (i : ℕ) : (∑ j ∈ Finset.range (i+1), f.coeff j * g.coeff (i-j)) = P.coeff i := by
    rw [← hfg, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k ↦ f.coeff j * g.coeff k) i]
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  simp [P, Finset.sum_range_succ, coeff_X, coeff_X_pow, mf, mg, coeff_eq_zero_of_natDegree_lt (show f.natDegree < 3 by omega), coeff_eq_zero_of_natDegree_lt (show g.natDegree < 3 by omega)] at h0 h1 h2 h3
  apply hquad (f.coeff 0+g.coeff 0)
  rw [← h0, ← h1, ← h2, ← h3]
  ring
theorem general_noncube (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (hn : ¬ ∃ t : ℚ, t^3 = E.j) (hr : ∀ x : ℚ, ¬ E.Ψ₃.IsRoot x) : ∃ E' : WeierstrassCurve.Affine ℚ, ∃ _ : E'.IsElliptic,
      ((¬∃ H : AddSubgroup E'.galoisRepresentation.V, Nat.card H = 3 ∧
        ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E'.galoisRepresentation.ρ σ x ∈ H) ∧
      ∃ σ τ : Field.absoluteGaloisGroup ℚ,
        (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.toAlgHom w = w ∧ τ.toAlgHom w = w) ∧
        ∃ x : E'.galoisRepresentation.V, 3 • x = 0 ∧
          E'.galoisRepresentation.ρ σ (E'.galoisRepresentation.ρ τ x) ≠
            E'.galoisRepresentation.ρ τ (E'.galoisRepresentation.ρ σ x)) ∧
      ∃ e : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).ker ≃+ (nsmulAddMonoidHom (α := E'.galoisRepresentation.V) 5).ker, ∀ (σ : Field.absoluteGaloisGroup ℚ) (x y : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).ker),
      (y : E.galoisRepresentation.V) = E.galoisRepresentation.ρ σ x →
      (e y : E'.galoisRepresentation.V) = E'.galoisRepresentation.ρ σ (e x) := by
  have hj : E.j ≠ 0 := fun h => hn ⟨0, by simp [h]⟩
  have hc := (irreducible_resolvent_iff_j _ hj).mpr hn
  apply switch_of_irreducibles E _ hc
  let P : ℚ[X] := X^4+C (E.b₂/3)*X^3+C E.b₄*X^2+C E.b₆*X+C (E.b₈/3)
  have mul3 (b : ℚ) : (3 : ℚ[X])*C (b/3) = C b := by
    rw [← (map_ofNat C 3 : C (3:ℚ) = 3), ← map_mul]; congr 1; ring
  have he : E.Ψ₃ = 3*P := by
    unfold WeierstrassCurve.Ψ₃ P
    linear_combination -X^3*mul3 E.b₂ - mul3 E.b₈
  have hu : IsUnit (3 : ℚ[X]) := (map_ofNat C 3 : C (3:ℚ) = 3) ▸ ((by decide : (3:ℚ) ≠ 0).isUnit.map C)
  have hp : Irreducible P := by
    apply monic_quartic_test
    · intro x hx; apply hr x; simp [IsRoot,he,P,hx]
    · intro y hy
      apply ((irreducible_resolvent_iff _).mp hc)
      refine ⟨E.b₄-3*y,?_⟩
      linear_combination division_resolvent E y - 27*hy
  simp [he,irreducible_mul_iff,hu,hp]
/-- Translating a rational division root to zero yields a rational parameter on the 3-isogeny locus. -/
theorem parameter_of_root (E : WeierstrassCurve ℚ) [E.IsElliptic] (x : ℚ) (hx : E.Ψ₃.IsRoot x) :
    ∃ t : ℚ, t ≠ 0 ∧ E.j*t = (t+27)*(t+3)^3 := by
  let D : VariableChange ℚ := ⟨1,x,0,0⟩
  let W := D • E
  have h8 : W.b₈ = 0 := by
    rw [show W.b₈ = _ from variableChange_b₈ ..]
    simp only [D,inv_one,Units.val_one,one_pow,one_mul]
    simp only [IsRoot,Ψ₃,eval_add,eval_mul,eval_pow,eval_C,eval_X,eval_ofNat] at hx
    linear_combination hx
  have rel := W.b_relation
  rw [h8, mul_zero] at rel
  have delta : W.Δ = W.b₆*(W.b₂*W.b₄-27*W.b₆) := by
    unfold WeierstrassCurve.Δ
    rw [h8]; linear_combination -8*W.b₄*rel
  have hΔ : W.Δ ≠ 0 := W.Δ'.ne_zero
  have h6 : W.b₆ ≠ 0 := by intro h; simp [delta,h] at hΔ
  let q := W.b₂*W.b₄/W.b₆
  have den : W.Δ = W.b₆^2*(q-27) := by rw [delta]; dsimp [q]; field_simp
  have eq1 : W.c₄ = W.b₄*(q-24) := by
    dsimp [q,WeierstrassCurve.c₄]; field_simp; linear_combination -W.b₂*rel
  have eq2 : W.b₄^3 = W.b₆^2*q := by
    dsimp [q]; field_simp; linear_combination W.b₄*rel
  refine ⟨q-27, fun h => hΔ (by rw [den,h,mul_zero]), ?_⟩
  rw [← E.variableChange_j D]
  change W.j*(q-27) = _
  rw [j,Units.val_inv_eq_inv_val,coe_Δ',den,eq1,mul_pow,eq2]
  have hq : q-27 ≠ 0 := fun h => hΔ (by rw [den,h,mul_zero])
  field_simp; ring

theorem change_root {E : WeierstrassCurve ℚ} (D : VariableChange ℚ) (h : (∃ x : ℚ, (E).Ψ₃.IsRoot x)) :
    (∃ x : ℚ, ((D • E)).Ψ₃.IsRoot x) := by
  obtain ⟨x,hx⟩ := h
  refine ⟨((D.u⁻¹:ℚˣ):ℚ)^2*(x-D.r),?_⟩
  simp only [IsRoot,Ψ₃,eval_add,eval_mul,eval_pow,eval_C,eval_X,eval_ofNat,
    variableChange_b₂,variableChange_b₄,variableChange_b₆,variableChange_b₈] at *
  linear_combination ((D.u⁻¹:ℚˣ):ℚ)^8*hx

private theorem twist_root {a b d : ℚ} (_hd : d ≠ 0)
    (h : (∃ x : ℚ, ((⟨0,0,0,a,b⟩ : WeierstrassCurve ℚ)).Ψ₃.IsRoot x)) : (∃ x : ℚ, ((⟨0,0,0,(d^2*a),(d^3*b)⟩ : WeierstrassCurve ℚ)).Ψ₃.IsRoot x) := by
  obtain ⟨x,hx⟩ := h
  refine ⟨d*x,?_⟩
  simp only [IsRoot,Ψ₃,b₂,b₄,b₆,b₈,eval_add,eval_mul,eval_pow,eval_C,eval_X,eval_ofNat] at *
  linear_combination d^4*hx
private theorem as_short (E : WeierstrassCurve ℚ) [E.IsShortNF] : E = (⟨0,0,0,E.a₄,E.a₆⟩ : WeierstrassCurve ℚ) := by
  ext <;> simp

private theorem short_twist {a b A B : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hA : A ≠ 0) (hB : B ≠ 0) (h : a^3*B^2 = A^3*b^2) :
    ∃ d : ℚ, d ≠ 0 ∧ A = d^2*a ∧ B = d^3*b := by
  refine ⟨a*B/(A*b), by positivity, ?_, ?_⟩
  · field_simp
    linear_combination -h
  · field_simp
    linear_combination -h

private theorem short_transfer (E F : WeierstrassCurve ℚ) [E.IsShortNF] [F.IsShortNF]
    [E.IsElliptic] [F.IsElliptic] (hj : E.j = F.j) (h0 : E.j ≠ 0) (h1728 : E.j ≠ 1728)
    (h : (∃ x : ℚ, (E).Ψ₃.IsRoot x)) : (∃ x : ℚ, (F).Ψ₃.IsRoot x) := by
  have den (W : WeierstrassCurve ℚ) [W.IsShortNF] [W.IsElliptic] :
      4*W.a₄^3+27*W.a₆^2 ≠ 0 := by
    have hh := W.Δ'.ne_zero
    rw [coe_Δ', Δ_of_isShortNF] at hh
    exact right_ne_zero_of_mul hh
  have nonzero (W : WeierstrassCurve ℚ) [W.IsShortNF] [W.IsElliptic]
      (hz : W.j ≠ 0) (hs : W.j ≠ 1728) : W.a₄ ≠ 0 ∧ W.a₆ ≠ 0 := by
    rw [j_of_isShortNF] at hz hs
    constructor
    · intro hc; simp [hc] at hz
    · intro hc; apply hs
      apply (div_eq_iff (den W)).mpr
      rw [hc]; ring
  obtain ⟨ha,hb⟩ := nonzero E h0 h1728
  obtain ⟨hA,hB⟩ := nonzero F (hj ▸ h0) (hj ▸ h1728)
  rw [j_of_isShortNF,j_of_isShortNF,div_eq_div_iff (den E) (den F)] at hj
  obtain ⟨d,hd,h₁,h₂⟩ := short_twist ha hb hA hB (by linear_combination hj/186624)
  have he : (∃ x : ℚ, ((⟨0,0,0,E.a₄,E.a₆⟩ : WeierstrassCurve ℚ)).Ψ₃.IsRoot x) := as_short E ▸ h
  have hf := twist_root hd he
  rw [← h₁, ← h₂, ← as_short F] at hf
  exact hf

theorem root_of_same_j (E F : WeierstrassCurve ℚ) [E.IsElliptic] [F.IsElliptic]
    (hj : E.j = F.j) (h0 : E.j ≠ 0) (hs : E.j ≠ 1728)
    (h : (∃ x : ℚ, (E).Ψ₃.IsRoot x)) : (∃ x : ℚ, (F).Ψ₃.IsRoot x) := by
  let W := F.toShortNF • F
  have hw : (∃ x : ℚ, (W).Ψ₃.IsRoot x) := short_transfer (E.toShortNF • E) W
    (by simpa [W, variableChange_j] using hj) (by simpa [variableChange_j] using h0)
    (by simpa [variableChange_j] using hs) (change_root _ h)
  simpa [W, inv_smul_smul] using change_root F.toShortNF⁻¹ hw


theorem root_iff_parameter (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (h0 : E.j ≠ 0) (hs : E.j ≠ 1728) :
    (∃ x : ℚ, (E).Ψ₃.IsRoot x) ↔ ∃ t : ℚ, t ≠ 0 ∧ E.j*t = (t+27)*(t+3)^3 := by
  constructor
  · rintro ⟨x,hx⟩; exact parameter_of_root E x hx
  · rintro ⟨t,ht,hj⟩
    let q := t+27
    have hq : q ≠ 0 := by
      intro h; change t+27=0 at h
      rw [h,zero_mul] at hj
      exact (mul_ne_zero h0 ht) hj
    let W : WeierstrassCurve ℚ := ⟨q,0,q^2,0,0⟩
    have hd : W.Δ = q^8*t := by
      simp [W,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈,q]; ring
    letI : W.IsElliptic := (W.isElliptic_iff).mpr (isUnit_iff_ne_zero.mpr (hd ▸ mul_ne_zero (pow_ne_zero _ hq) ht))
    have hW : W.j = E.j := by
      rw [j,Units.val_inv_eq_inv_val,coe_Δ',hd]
      have hc : W.c₄ = q^3*(t+3) := by simp [W,c₄,b₂,b₄,q]; ring
      rw [hc]; field_simp
      linear_combination -hj
    apply root_of_same_j W E hW (hW ▸ h0) (hW ▸ hs)
    refine ⟨0,?_⟩
    simp [IsRoot,W,Ψ₃,b₈]

/- Apply the integral root theorem to the quartic equation for t, then enumerate the signed divisors of 729. -/
set_option maxRecDepth 8000 in
theorem integral_parameter_iff (j : ℤ) :
    (∃ t : ℚ, t ≠ 0 ∧ (j:ℚ)*t = (t+27)*(t+3)^3) ↔
    j ∈ ([-368484688,-12288000,-316368,-208,0,432,1792,2160,6912,54000,790272,16541040,406749952] : List ℤ) := by
  let ts : List ℤ := [-729,-243,-81,-27,-9,-3,-1,1,3,9,27,81,243,729]
  let js : List ℤ := [-368484688,-12288000,-316368,-208,0,432,1792,2160,6912,54000,790272,16541040,406749952]
  change _ ↔ j ∈ js
  constructor
  · rintro ⟨t,ht,he⟩
    let P : ℤ[X] := X^4 + C 36*X^3 + C 270*X^2 + C (756-j)*X + C 729
    have hm : P.Monic := by unfold P; monicity!
    have hv : aeval t P = 0 := by
      simp only [P,map_add,map_mul,map_pow,aeval_X,aeval_C, map_sub,map_ofNat]
      change t^4+36*t^3+270*t^2+(756-(j:ℚ))*t+729=0
      linear_combination -he
    obtain ⟨u,hu,hdiv⟩ := exists_integer_of_is_root_of_monic hm hv
    change t = (u:ℚ) at hu
    subst t
    have hd : u ∣ (729:ℤ) := by simpa [P] using hdiv
    have hbound := Int.natAbs_le_of_dvd_ne_zero hd (by decide : (729:ℤ) ≠ 0)
    have hmemb : u ∈ (Finset.Icc (-729:ℤ) 729).filter (fun n => n ∣ 729) := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ?_,hd⟩
      change u.natAbs ≤ 729 at hbound
      omega
    have all : (Finset.Icc (-729:ℤ) 729).filter (fun n => n ∣ 729) = ts.toFinset := by decide
    rw [all,List.mem_toFinset] at hmemb
    have hformula : j*u = (u+27)*(u+3)^3 := by exact_mod_cast he
    have hu0 : u ≠ 0 := by exact_mod_cast ht
    have hj : j = ((u+27)*(u+3)^3)/u := by rw [← hformula,Int.mul_ediv_cancel _ hu0]
    rw [hj]
    exact (by decide : ∀ n ∈ ts, ((n+27)*(n+3)^3)/n ∈ js) u hmemb
  · intro hj
    obtain ⟨t,_,ht,he⟩ := (by decide : ∀ n ∈ js, ∃ t ∈ ts, t ≠ 0 ∧ n*t = (t+27)*(t+3)^3) j hj
    exact ⟨t,by exact_mod_cast ht,by exact_mod_cast he⟩

theorem switch_of_integral_j (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (j : ℤ)
    (hj : E.j = j) (hn : ¬ ∃ u : ℤ, u^3 = j)
    (hout : j ∉ ([-368484688,-12288000,-316368,-208,432,1792,2160,6912,54000,790272,16541040,406749952] : List ℤ)) :
    ∃ E' : WeierstrassCurve.Affine ℚ, ∃ _ : E'.IsElliptic,
      ((¬∃ H : AddSubgroup E'.galoisRepresentation.V, Nat.card H = 3 ∧
        ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E'.galoisRepresentation.ρ σ x ∈ H) ∧
      ∃ σ τ : Field.absoluteGaloisGroup ℚ,
        (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.toAlgHom w = w ∧ τ.toAlgHom w = w) ∧
        ∃ x : E'.galoisRepresentation.V, 3 • x = 0 ∧
          E'.galoisRepresentation.ρ σ (E'.galoisRepresentation.ρ τ x) ≠
            E'.galoisRepresentation.ρ τ (E'.galoisRepresentation.ρ σ x)) ∧
      ∃ e : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).ker ≃+ (nsmulAddMonoidHom (α := E'.galoisRepresentation.V) 5).ker, ∀ (σ : Field.absoluteGaloisGroup ℚ) (x y : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).ker),
      (y : E.galoisRepresentation.V) = E.galoisRepresentation.ρ σ x →
      (e y : E'.galoisRepresentation.V) = E'.galoisRepresentation.ρ σ (e x) := by
  have hnc : ¬ ∃ u : ℚ, u^3 = E.j := by
    rintro ⟨u,hu⟩
    let P : ℤ[X] := X^3-C j
    have hm : P.Monic := by unfold P; monicity!
    have hv : aeval u P = 0 := by simp [P,hu,hj]
    obtain ⟨v,hv,_⟩ := exists_integer_of_is_root_of_monic hm hv
    change u = (v:ℚ) at hv
    rw [hv,hj] at hu
    exact hn ⟨v, by exact_mod_cast hu⟩
  apply general_noncube E hnc
  intro x hx
  have h := parameter_of_root E x hx
  rw [hj] at h
  have hm := (integral_parameter_iff j).mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm hout
  have h0 : j ≠ 0 := fun h => hn ⟨0,by simp [h]⟩
  tauto

private theorem root_candidate {P : ℤ[X]} {t : ℚ} (h : aeval t P = 0)
    (h₀ : P.coeff 0 ≠ 0) (hl : P.leadingCoeff ≠ 0) :
    ∃ a ∈ (P.coeff 0).divisors, ∃ b ∈ P.leadingCoeff.divisors, t = (a:ℚ)/b := by
  exact ⟨IsFractionRing.num ℤ t,Int.mem_divisors.mpr ⟨num_dvd_of_is_root h,h₀⟩,
    IsFractionRing.den ℤ t,Int.mem_divisors.mpr ⟨den_dvd_of_is_root h,hl⟩,
    (IsFractionRing.mk'_num_den' ℤ t).symm⟩

private theorem divisor_nz {a n : ℤ} (h : a ∈ n.divisors) : (a:ℚ) ≠ 0 := by
  obtain ⟨hd,hn⟩ := Int.mem_divisors.mp h
  exact_mod_cast (show a ≠ 0 by rintro rfl; simp_all)

theorem rational_parameter_test (m n : ℤ) (hn : n ≠ 0) :
    (∃ t : ℚ, t ≠ 0 ∧ ((m:ℚ)/n)*t = (t+27)*(t+3)^3) ↔
    ∃ a ∈ (729*n).divisors, ∃ b ∈ n.divisors,
      m*a*b^3 = n*(a+27*b)*(a+3*b)^3 := by
  have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  have eqn (a b : ℤ) (hb : (b:ℚ) ≠ 0) :
      ((m:ℚ)/n)*(a/b) = (a/b+27)*(a/b+3)^3 ↔ m*a*b^3 = n*(a+27*b)*(a+3*b)^3 := by
    field_simp
    norm_cast
    constructor <;> intro h <;> linear_combination h
  constructor
  · rintro ⟨t,ht,he⟩
    let P : ℤ[X] := C n*X^4+C (36*n)*X^3+C (270*n)*X^2+C (756*n-m)*X+C (729*n)
    have hd : P.natDegree = 4 := by unfold P; compute_degree!
    have hl : P.leadingCoeff = n := by rw [leadingCoeff,hd]; unfold P; compute_degree!
    have hc : P.coeff 0 = 729*n := by simp [P]
    have hv : aeval t P = 0 := by
      simp only [P,map_add,map_mul,map_pow,aeval_C,aeval_X,map_sub,map_ofNat]
      field_simp at he
      linear_combination -he
    obtain ⟨a,ha,b,hb,rfl⟩ := root_candidate hv (hc ▸ mul_ne_zero (by decide) hn) (hl ▸ hn)
    rw [hl] at hb
    exact ⟨a,hc ▸ ha,b,hb,(eqn a b (divisor_nz hb)).mp he⟩
  · rintro ⟨a,ha,b,hb,h⟩
    exact ⟨_,div_ne_zero (divisor_nz ha) (divisor_nz hb),(eqn a b (divisor_nz hb)).mpr h⟩

theorem rational_cube_test (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0) :
    (∃ t : ℚ, t^3 = (m:ℚ)/n) ↔
    ∃ a ∈ m.divisors, ∃ b ∈ n.divisors, n*a^3 = m*b^3 := by
  have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  have eqn (a b : ℤ) (hb : (b:ℚ) ≠ 0) :
      ((a:ℚ)/b)^3 = m/n ↔ n*a^3 = m*b^3 := by
    field_simp
    norm_cast
    constructor <;> intro h <;> linear_combination h
  constructor
  · rintro ⟨t,ht⟩
    let P : ℤ[X] := C n*X^3-C m
    have hd : P.natDegree = 3 := by unfold P; compute_degree!
    have hl : P.leadingCoeff = n := by rw [leadingCoeff,hd]; unfold P; compute_degree!
    have hc : P.coeff 0 = -m := by simp [P]
    have hv : aeval t P = 0 := by
      simp only [P,map_sub,map_mul,map_pow,aeval_C,aeval_X]
      change (n:ℚ)*t^3-m = 0
      rw [ht]; field_simp; ring
    obtain ⟨a,ha,b,hb,rfl⟩ := root_candidate hv (hc ▸ neg_ne_zero.mpr hm) (hl ▸ hn)
    rw [hl] at hb
    exact ⟨a,by simpa [hc] using ha,b,hb,(eqn _ _ (divisor_nz hb)).mp ht⟩
  · rintro ⟨a,_,b,hb,h⟩
    exact ⟨_,(eqn a b (divisor_nz hb)).mpr h⟩

theorem switch_by_divisor_tests (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (m n : ℤ)
    (hm : m ≠ 0) (hn : n ≠ 0) (hj : E.j = (m:ℚ)/n)
    (hc : ∀ a ∈ m.divisors, ∀ b ∈ n.divisors, n*a^3 ≠ m*b^3)
    (hp : ∀ a ∈ (729*n).divisors, ∀ b ∈ n.divisors, m*a*b^3 ≠ n*(a+27*b)*(a+3*b)^3) :
    ∃ E' : WeierstrassCurve.Affine ℚ, ∃ _ : E'.IsElliptic,
      ((¬∃ H : AddSubgroup E'.galoisRepresentation.V, Nat.card H = 3 ∧
        ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E'.galoisRepresentation.ρ σ x ∈ H) ∧
      ∃ σ τ : Field.absoluteGaloisGroup ℚ,
        (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.toAlgHom w = w ∧ τ.toAlgHom w = w) ∧
        ∃ x : E'.galoisRepresentation.V, 3 • x = 0 ∧
          E'.galoisRepresentation.ρ σ (E'.galoisRepresentation.ρ τ x) ≠
            E'.galoisRepresentation.ρ τ (E'.galoisRepresentation.ρ σ x)) ∧
      ∃ e : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).ker ≃+ (nsmulAddMonoidHom (α := E'.galoisRepresentation.V) 5).ker, ∀ (σ : Field.absoluteGaloisGroup ℚ) (x y : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).ker),
      (y : E.galoisRepresentation.V) = E.galoisRepresentation.ρ σ x →
      (e y : E'.galoisRepresentation.V) = E'.galoisRepresentation.ρ σ (e x) := by
  apply general_noncube E
  · rw [hj,rational_cube_test m n hm hn]
    rintro ⟨a,ha,b,hb,h⟩; exact hc a ha b hb h
  · intro x hx
    have h := parameter_of_root E x hx
    rw [hj,rational_parameter_test m n hn] at h
    obtain ⟨a,ha,b,hb,h⟩ := h
    exact hp a ha b hb h

theorem switch_j_one_half (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (hj : E.j = 1/2) :
    ∃ E' : WeierstrassCurve.Affine ℚ, ∃ _ : E'.IsElliptic,
      ((¬∃ H : AddSubgroup E'.galoisRepresentation.V, Nat.card H = 3 ∧
        ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E'.galoisRepresentation.ρ σ x ∈ H) ∧
      ∃ σ τ : Field.absoluteGaloisGroup ℚ,
        (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.toAlgHom w = w ∧ τ.toAlgHom w = w) ∧
        ∃ x : E'.galoisRepresentation.V, 3 • x = 0 ∧
          E'.galoisRepresentation.ρ σ (E'.galoisRepresentation.ρ τ x) ≠
            E'.galoisRepresentation.ρ τ (E'.galoisRepresentation.ρ σ x)) ∧
      ∃ e : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).ker ≃+ (nsmulAddMonoidHom (α := E'.galoisRepresentation.V) 5).ker, ∀ (σ : Field.absoluteGaloisGroup ℚ) (x y : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).ker),
      (y : E.galoisRepresentation.V) = E.galoisRepresentation.ρ σ x →
      (e y : E'.galoisRepresentation.V) = E'.galoisRepresentation.ρ σ (e x) := by
  apply switch_by_divisor_tests E 1 2 (by decide) (by decide) (by simpa using hj) <;> decide +kernel

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H3_R1.H1 := by
  intro cube root E hE
  by_cases hc : ∃ t : ℚ, t^3 = E.j
  · exact cube E hc
  by_cases hr : ∃ x : ℚ, E.Ψ₃.IsRoot x
  · obtain ⟨x,hx⟩ := hr
    exact root E hc (parameter_of_root E x hx)
  exact general_noncube E hc (fun x hx => hr ⟨x,hx⟩)
end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H3_R1_H1_R2

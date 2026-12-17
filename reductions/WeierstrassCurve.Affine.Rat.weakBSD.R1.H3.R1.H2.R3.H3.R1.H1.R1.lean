import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H3_R1
import Mathlib

/-!
The projective 3-torsion lines are the four roots of the third division quartic.
Two good reductions of factorization types (4) and (3,1) supply a finite test
for the auxiliary curve in Wiles's 3–5 switch (Annals of Mathematics, 1995,
Chapter 5). The elliptic-curve and permutation arguments are proved below.
-/
namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H3_R1_H1_R1
open scoped Classical
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

/-- Find a mod-five congruent integral model with two specified factorization patterns. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
  ∃ W : WeierstrassCurve ℤ, let E' : WeierstrassCurve.Affine ℚ := W.map (Int.castRingHom ℚ)
  ∃ _ : E'.IsElliptic, (∃ e : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).ker ≃+
      (nsmulAddMonoidHom (α := E'.galoisRepresentation.V) 5).ker,
      ∀ (σ : Field.absoluteGaloisGroup ℚ)
        (x y : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).ker),
        (y : E.galoisRepresentation.V) = E.galoisRepresentation.ρ σ x →
        (e y : E'.galoisRepresentation.V) = E'.galoisRepresentation.ρ σ (e x)) ∧
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (W.Ψ₃.map (Int.castRingHom (ZMod p))).natDegree = 4 ∧
    Irreducible (W.Ψ₃.map (Int.castRingHom (ZMod p))) ∧
    ∃ (u : ZMod q) (c : Polynomial (ZMod q)), c.natDegree = 3 ∧ Irreducible c ∧
      W.Ψ₃.map (Int.castRingHom (ZMod q)) = ((Polynomial.X : Polynomial (ZMod q)) - Polynomial.C u) * c

/-- Frobenius cycle types for an integral quartic. The first permutation is a four-cycle;
the square of the second permutation has exactly one fixed root. -/
def H2 : Prop := ∀ (f : Polynomial ℤ) (p q : ℕ), f.natDegree = 4 → p.Prime → q.Prime →
  ((f.map (Int.castRingHom (ZMod p))).natDegree = 4 ∧
    Irreducible (f.map (Int.castRingHom (ZMod p))) ∧
    ∃ (u : ZMod q) (c : Polynomial (ZMod q)), c.natDegree = 3 ∧ Irreducible c ∧
      f.map (Int.castRingHom (ZMod q)) = ((Polynomial.X : Polynomial (ZMod q)) - Polynomial.C u) * c) →
  ∃ z : Fin 4 → AlgebraicClosure ℚ, Function.Injective z ∧
    (∀ i, Polynomial.aeval (z i) (f.map (Int.castRingHom ℚ)) = 0) ∧
    ∃ (s t : Field.absoluteGaloisGroup ℚ) (θ : Fin 4 → Fin 4),
      (∃! i : Fin 4, θ (θ i) = i) ∧
      ∀ i, s.toAlgHom (z i) = z (i+1) ∧ t.toAlgHom (z i) = z (θ i)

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

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H3_R1.H1 := by
  intro family frobenius E hE
  obtain ⟨W,hC,h5,p,q,hp,hq,pattern⟩ := family E
  let C : WeierstrassCurve.Affine ℚ := W.map (Int.castRingHom ℚ)
  have hd : W.Ψ₃.natDegree = 4 := W.natDegree_Ψ₃ (by norm_num)
  obtain ⟨z,hz,hr,s,t,θ,unique,act⟩ := frobenius W.Ψ₃ p q hd hp hq pattern
  have hroot (i) : Polynomial.aeval (z i) C.Ψ₃ = 0 := by
    rw [show C.Ψ₃ = W.Ψ₃.map (Int.castRingHom ℚ) from W.map_Ψ₃ _]
    exact hr i
  obtain ⟨L,hL,cards,allLines,cov⟩ := root_lines C z hz hroot
  refine ⟨C,hC,⟨?_,?_⟩,h5⟩
  · rintro ⟨H,cardH,stable⟩
    obtain ⟨i,rfl⟩ := allLines H cardH
    have le : L (i+1) ≤ L i := by
      rw [← cov s i (i+1) (act i).1, AddSubgroup.map_le_iff_le_comap]
      exact stable s
    let : Finite (L i) := Nat.finite_of_card_ne_zero (by rw [cards]; decide)
    have e := hL (AddSubgroup.eq_of_le_of_card_ge le (by rw [cards,cards]))
    fin_cases i <;> contradiction
  · let a := s*s
    let b := t*t
    obtain ⟨i,fix,only⟩ := unique
    have za : (a*b).toAlgHom (z i) = z ((i+1)+1) := by
      change s.toAlgHom (s.toAlgHom (t.toAlgHom (t.toAlgHom (z i)))) = _
      rw [(act i).2,(act (θ i)).2,fix,(act i).1,(act (i+1)).1]
    have zb : (b*a).toAlgHom (z i) = z (θ (θ ((i+1)+1))) := by
      change t.toAlgHom (t.toAlgHom (s.toAlgHom (s.toAlgHom (z i)))) = _
      rw [(act i).1,(act (i+1)).1,(act _).2,(act _).2]
    have moved : (i+1)+1 ≠ i := by fin_cases i <;> decide
    have maps : (L i).map (C.galoisRepresentation.ρ (a*b)).toAddMonoidHom ≠
        (L i).map (C.galoisRepresentation.ρ (b*a)).toAddMonoidHom := by
      rw [cov _ _ _ za,cov _ _ _ zb]
      exact fun h => moved (only _ (hL h).symm)
    obtain ⟨x,hx,ne⟩ := actions_differ (L i) (cards i) _ _ maps
    refine ⟨a,b,fun w hw => ⟨square_fixes_quadratic s w hw,square_fixes_quadratic t w hw⟩,x,hx,?_⟩
    change C.galoisRepresentation.ρ (a*b) x ≠ C.galoisRepresentation.ρ (b*a) x at ne
    rw [map_mul (C.galoisRepresentation.ρ) a b,map_mul (C.galoisRepresentation.ρ) b a] at ne
    exact ne

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H3_R1_H1_R1

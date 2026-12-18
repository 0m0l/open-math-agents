import OMAStatements.S_mo_106928

/-!
# MathOverflow 106928: the completed integral closure of the p-adic integers is ind-smooth

Let `A` be the integral closure of the p-adic integers in an algebraic closure of the p-adic
numbers and `B` its p-adic completion.  We prove that `B` is the directed union of its
`A`-subalgebras that are smooth over `A`, which gives the filtered colimit asked for.

Credit.  The question is MathOverflow 106928 (asked by the user anon).  The statement is the
dense, separable case of Néron desingularization for valuation rings: it follows from the
desingularization lemma, valid without Noetherian hypotheses, in D. Popescu, Néron
desingularization of extensions of valuation rings, with an appendix by K. Česnavičius,
arXiv:1910.09123 (the main theorems of that paper are stated for valuation rings containing
the rationals; the lemma goes back to Popescu, General Néron desingularization, Nagoya Math.
J. 100, 1985, and the idea to A. Néron).  The proof below is a direct, self-contained argument
in that spirit, written for this formalization.  It only uses the following facts about
`A -> B` and the element `p`: `A -> B` is injective, `1 + p B` consists of units, every nonzero
element of `B` divides a power of `p`, `A + p^M B = B` for all `M`, `A` is closed under exact
division in `B`, `B` is a domain of characteristic zero.

Outline.  A subalgebra `R` of `B` is called saturated when it is closed under exact division
in `B`, and good when it is saturated and each of its finite subsets lies in a smooth
subalgebra contained in `R`.  The image of `A` is good.  If `R` is good and `b` is in `B`, then the
saturation of `R[b]` is good: if `b` is transcendental over `R` one uses a polynomial ring in
`(b - a) / p^M` over a smooth subalgebra followed by a principal localization; if `b` is
algebraic over `R` one uses a standard etale algebra built from the Taylor expansion of a
minimal-degree equation of `b` around an approximation `a` of `b` in `A` (Hensel's lemma in
the form of an etale neighbourhood).  Induction over finite subsets of `B` finishes the proof.
-/

section Packaging

open CategoryTheory CategoryTheory.Limits

namespace Mo106928

theorem directed_desc {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
    (J : Set (Subalgebra A B))
    (hdir : ∀ S₁ ∈ J, ∀ S₂ ∈ J, ∃ S ∈ J, S₁ ≤ S ∧ S₂ ≤ S)
    (hcov : ∀ b : B, ∃ S ∈ J, b ∈ S)
    (φ : ∀ S : J, (S.1 : Subalgebra A B) →+* C)
    (hφ : ∀ (S T : J) (h : S.1 ≤ T.1) (x : S.1), φ T (Subalgebra.inclusion h x) = φ S x) :
    ∃ g : B →+* C, ∀ (S : J) (x : S.1), g x = φ S x := by
  classical
  choose j hjJ hj using hcov
  have key : ∀ (b : B) (S : J) (hb : b ∈ S.1),
      φ ⟨j b, hjJ b⟩ ⟨b, hj b⟩ = φ S ⟨b, hb⟩ := by
    intro b S hb
    obtain ⟨T, hT, h1, h2⟩ := hdir _ (hjJ b) _ S.2
    rw [← hφ ⟨j b, hjJ b⟩ ⟨T, hT⟩ h1 ⟨b, hj b⟩, ← hφ S ⟨T, hT⟩ h2 ⟨b, hb⟩]
    rfl
  refine ⟨{ toFun := fun b => φ ⟨j b, hjJ b⟩ ⟨b, hj b⟩
            map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, ?_⟩
  · exact map_one (φ ⟨j 1, hjJ 1⟩)
  · intro x y
    obtain ⟨T, hT, h1, h2⟩ := hdir _ (hjJ x) _ (hjJ y)
    have hx : x ∈ T := h1 (hj x)
    have hy : y ∈ T := h2 (hj y)
    show φ ⟨j (x * y), hjJ (x * y)⟩ ⟨x * y, hj (x * y)⟩ =
      φ ⟨j x, hjJ x⟩ ⟨x, hj x⟩ * φ ⟨j y, hjJ y⟩ ⟨y, hj y⟩
    rw [key (x * y) ⟨T, hT⟩ (mul_mem hx hy), key x ⟨T, hT⟩ hx, key y ⟨T, hT⟩ hy]
    exact map_mul (φ ⟨T, hT⟩) ⟨x, hx⟩ ⟨y, hy⟩
  · exact map_zero (φ ⟨j 0, hjJ 0⟩)
  · intro x y
    obtain ⟨T, hT, h1, h2⟩ := hdir _ (hjJ x) _ (hjJ y)
    have hx : x ∈ T := h1 (hj x)
    have hy : y ∈ T := h2 (hj y)
    show φ ⟨j (x + y), hjJ (x + y)⟩ ⟨x + y, hj (x + y)⟩ =
      φ ⟨j x, hjJ x⟩ ⟨x, hj x⟩ + φ ⟨j y, hjJ y⟩ ⟨y, hj y⟩
    rw [key (x + y) ⟨T, hT⟩ (add_mem hx hy), key x ⟨T, hT⟩ hx, key y ⟨T, hT⟩ hy]
    exact map_add (φ ⟨T, hT⟩) ⟨x, hx⟩ ⟨y, hy⟩
  · intro S x
    exact key x S x.2

theorem packaging {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (J : Set (Subalgebra A B))
    (hne : J.Nonempty)
    (hdir : ∀ S₁ ∈ J, ∀ S₂ ∈ J, ∃ S ∈ J, S₁ ≤ S ∧ S₂ ≤ S)
    (hcov : ∀ b : B, ∃ S ∈ J, b ∈ S)
    (hsm : ∀ S ∈ J, Algebra.Smooth A S) :
    ∃ (J' : Type) (category : SmallCategory J'),
      letI := category
      IsFiltered J' ∧
        ∃ (F : J' ⥤ Under (CommRingCat.of A)),
          (∀ j, RingHom.Smooth (F.obj j).hom.hom) ∧
            ∃ (legs : F ⟶ (Functor.const J').obj
                (Under.mk (CommRingCat.ofHom (algebraMap A B)))),
              Nonempty (IsColimit (Cocone.mk
                (Under.mk (CommRingCat.ofHom (algebraMap A B))) legs)) := by
  classical
  have : Nonempty J := hne.to_subtype
  have : IsDirected J (· ≤ ·) :=
    ⟨fun a b => by
      obtain ⟨S, hS, h1, h2⟩ := hdir a.1 a.2 b.1 b.2
      exact ⟨⟨S, hS⟩, h1, h2⟩⟩
  let F : J ⥤ Under (CommRingCat.of A) :=
    { obj := fun S => Under.mk (CommRingCat.ofHom (algebraMap A S.1))
      map := fun {S T} f => Under.homMk
        (CommRingCat.ofHom (Subalgebra.inclusion (leOfHom f)).toRingHom) (by ext; rfl)
      map_id := fun S => by ext; rfl
      map_comp := fun f g => by ext; rfl }
  let legs : F ⟶ (Functor.const J).obj (Under.mk (CommRingCat.ofHom (algebraMap A B))) :=
    { app := fun S => Under.homMk (CommRingCat.ofHom S.1.val.toRingHom) (by ext; rfl)
      naturality := fun S T f => by ext; rfl }
  refine ⟨J, inferInstance, isFiltered_of_directed_le_nonempty J, F, ?_, legs, ?_⟩
  · intro S
    have := hsm S.1 S.2
    show RingHom.Smooth (algebraMap A S.1)
    exact RingHom.smooth_algebraMap.mpr this
  · have hdesc : ∀ s : Cocone F, ∃ g : B →+* s.pt.right,
        ∀ (S : J) (x : S.1), g x = (s.ι.app S).right.hom x := by
      intro s
      refine directed_desc (C := s.pt.right) J hdir hcov
        (fun S => ((s.ι.app S).right.hom : S.1 →+* s.pt.right)) ?_
      intro S T h x
      have := s.w (homOfLE h : S ⟶ T)
      exact congrArg (fun m => (CommRingCat.Hom.hom (Under.Hom.right m)) x) this
    choose g hg using hdesc
    refine ⟨{ desc := fun s => Under.homMk (CommRingCat.ofHom (g s)) ?_
              fac := ?_
              uniq := ?_ }⟩
    · ext a
      obtain ⟨S, hS⟩ := hne
      have h1 := hg s ⟨S, hS⟩ (algebraMap A S a)
      have h2 := Under.w (s.ι.app ⟨S, hS⟩)
      have h3 : (s.ι.app ⟨S, hS⟩).right.hom (algebraMap A S a) = s.pt.hom.hom a :=
        congrArg (fun m => (CommRingCat.Hom.hom m) a) h2
      show g s (algebraMap A B a) = s.pt.hom.hom a
      rw [← h3, ← h1]
      rfl
    · intro s S
      ext x
      exact hg s S x
    · intro s m hm
      ext b
      obtain ⟨S, hS, hb⟩ := hcov b
      have h1 := hg s ⟨S, hS⟩ ⟨b, hb⟩
      have h2 := hm ⟨S, hS⟩
      show m.right.hom b = g s b
      rw [show g s b = g s ((⟨b, hb⟩ : S) : B) from rfl, h1, ← h2]
      rfl

end Mo106928

end Packaging

section CoreA

open Polynomial

namespace Mo106928

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- A subalgebra is saturated if it is closed under exact division inside `B`. -/
def Sat (R : Subalgebra A B) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, y ≠ 0 → ∀ z : B, x = y * z → z ∈ R

/-- The abstract properties of the pair `A → B` and the element `ϖ` that the argument uses. -/
structure Setup (π : A) (ϖ : B) : Prop where
  eq : algebraMap A B π = ϖ
  inj : Function.Injective (algebraMap A B)
  ne : ϖ ≠ 0
  jac : ∀ y : B, IsUnit (1 + ϖ * y)
  div : ∀ b : B, b ≠ 0 → ∃ (c : ℕ) (d : B), b * d = ϖ ^ c
  dense : ∀ (b : B) (M : ℕ), ∃ (a : A) (y : B), b = algebraMap A B a + ϖ ^ M * y
  sat : Sat (⊥ : Subalgebra A B)

theorem algebraMap_sub (R : Subalgebra A B) (x : R) : algebraMap (↥R) B x = (x : B) := rfl

theorem aeval_mem_of_le {S R : Subalgebra A B} (h : S ≤ R) {v : B} (hv : v ∈ R)
    (f : (↥S)[X]) : aeval v f ∈ R := by
  induction f using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact h a.2
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact mul_mem ih hv

/-- The saturation of `R[b]` inside `B`. -/
def stepAlg [IsDomain B] (R : Subalgebra A B) (b : B) : Subalgebra A B where
  carrier := {z | ∃ P Q : (↥R)[X], aeval b Q ≠ 0 ∧ z * aeval b Q = aeval b P}
  mul_mem' := by
    rintro z z' ⟨P, Q, hQ, h⟩ ⟨P', Q', hQ', h'⟩
    refine ⟨P * P', Q * Q', ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero hQ hQ'
    · rw [map_mul, map_mul, ← h, ← h']; ring
  add_mem' := by
    rintro z z' ⟨P, Q, hQ, h⟩ ⟨P', Q', hQ', h'⟩
    refine ⟨P * Q' + P' * Q, Q * Q', ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero hQ hQ'
    · rw [map_mul, map_add, map_mul, map_mul, ← h, ← h']; ring
  algebraMap_mem' := by
    intro r
    refine ⟨C (algebraMap A R r), 1, ?_, ?_⟩
    · rw [map_one]; exact one_ne_zero
    · rw [map_one, mul_one, aeval_C]; rfl

theorem mem_stepAlg [IsDomain B] {R : Subalgebra A B} {b z : B} :
    z ∈ stepAlg R b ↔ ∃ P Q : (↥R)[X], aeval b Q ≠ 0 ∧ z * aeval b Q = aeval b P := Iff.rfl

theorem le_stepAlg [IsDomain B] (R : Subalgebra A B) (b : B) : R ≤ stepAlg R b := by
  intro x hx
  refine ⟨C ⟨x, hx⟩, 1, ?_, ?_⟩
  · rw [map_one]; exact one_ne_zero
  · rw [map_one, mul_one, aeval_C]; rfl

theorem self_mem_stepAlg [IsDomain B] (R : Subalgebra A B) (b : B) : b ∈ stepAlg R b := by
  refine ⟨X, 1, ?_, ?_⟩
  · rw [map_one]; exact one_ne_zero
  · rw [map_one, mul_one, aeval_X]

theorem sat_stepAlg [IsDomain B] (R : Subalgebra A B) (b : B) : Sat (stepAlg R b) := by
  rintro x ⟨Px, Qx, hQx, hx⟩ y ⟨Py, Qy, hQy, hy⟩ hy0 z hxyz
  have hPy : aeval b Py ≠ 0 := by
    rw [← hy]; exact mul_ne_zero hy0 hQy
  refine ⟨Px * Qy, Py * Qx, ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero hPy hQx
  · rw [map_mul, map_mul, ← hx, ← hy, hxyz]; ring

theorem common_denom [IsDomain B] (R : Subalgebra A B) (b : B) (T : Finset B)
    (hT : ∀ z ∈ T, z ∈ stepAlg R b) :
    ∃ Q : (↥R)[X], aeval b Q ≠ 0 ∧ ∀ z ∈ T, ∃ P : (↥R)[X], z * aeval b Q = aeval b P := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, by rw [map_one]; exact one_ne_zero, by simp⟩
  | insert z T hz ih =>
    obtain ⟨Q, hQ, hP⟩ := ih (fun x hx => hT x (Finset.mem_insert_of_mem hx))
    obtain ⟨P₀, Q₀, hQ₀, h₀⟩ := hT z (Finset.mem_insert_self z T)
    refine ⟨Q * Q₀, by rw [map_mul]; exact mul_ne_zero hQ hQ₀, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ⟨P₀ * Q, by rw [map_mul, map_mul, ← h₀]; ring⟩
    · obtain ⟨P, hP'⟩ := hP y hy
      exact ⟨P * Q₀, by rw [map_mul, map_mul, ← hP']; ring⟩

/-- The affine substitution `X ↦ β + ϖ^M X` as a polynomial over `R`. -/
noncomputable def sig (R : Subalgebra A B) (π β : A) (M : ℕ) : (↥R)[X] :=
  C (algebraMap A R β) + C (algebraMap A R π ^ M) * X

theorem aeval_sig {π : A} {ϖ : B} (hS : Setup π ϖ) (R : Subalgebra A B) (β : A) (M : ℕ) (v : B) :
    aeval v (sig R π β M) = algebraMap A B β + ϖ ^ M * v := by
  rw [sig, map_add, map_mul, aeval_C, aeval_C, aeval_X, map_pow, ← hS.eq]
  rfl

theorem aeval_comp_sig {π : A} {ϖ : B} (hS : Setup π ϖ) (R : Subalgebra A B) (β : A) (M : ℕ)
    (v b : B) (hb : b = algebraMap A B β + ϖ ^ M * v) (P : (↥R)[X]) :
    aeval v (P.comp (sig R π β M)) = aeval b P := by
  rw [aeval_comp, aeval_sig hS, ← hb]

theorem taylor0 (R : Subalgebra A B) (π β : A) (M : ℕ) (P : (↥R)[X]) :
    ∃ P₁ : (↥R)[X], P.comp (sig R π β M) =
      C (P.eval (algebraMap A R β)) + C (algebraMap A R π ^ M) * X * P₁ := by
  obtain ⟨P₂, h⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := algebraMap A R β) (p := P)
  refine ⟨P₂.comp (sig R π β M), ?_⟩
  have h' : P = C (P.eval (algebraMap A R β)) + (X - C (algebraMap A R β)) * P₂ := by
    rw [← h]; ring
  conv_lhs => rw [h']
  simp only [add_comp, mul_comp, sub_comp, C_comp, X_comp, sig]
  ring

theorem aeval_taylor0 {π : A} {ϖ : B} (hS : Setup π ϖ) (R : Subalgebra A B) (β : A) (M : ℕ)
    (v b : B) (hb : b = algebraMap A B β + ϖ ^ M * v) (P : (↥R)[X]) :
    ∃ P₁ : (↥R)[X], aeval b P =
      ((P.eval (algebraMap A R β) : R) : B) + ϖ ^ M * v * aeval v P₁ := by
  obtain ⟨P₁, h⟩ := taylor0 R π β M P
  refine ⟨P₁, ?_⟩
  rw [← aeval_comp_sig hS R β M v b hb, h, map_add, map_mul, map_mul, aeval_C, aeval_C, aeval_X,
    map_pow, ← hS.eq]
  rfl

theorem dcl [IsDomain B] {π : A} {ϖ : B} (hS : Setup π ϖ) (R : Subalgebra A B) (hR : Sat R)
    (β : A) (M c : ℕ) (hc : c < M) (v d b : B) (hb : b = algebraMap A B β + ϖ ^ M * v)
    (Q : (↥R)[X]) (hQ : aeval b Q * d = ϖ ^ c) :
    ∃ q : (↥R)[X], ∀ (z : B) (P : (↥R)[X]), z * aeval b Q = aeval b P →
      ∃ N : (↥R)[X], z * (1 + ϖ * aeval v q) = aeval v N := by
  obtain ⟨Q₁, hQb⟩ := aeval_taylor0 hS R β M v b hb Q
  have hϖR : ϖ ∈ R := by rw [← hS.eq]; exact R.algebraMap_mem π
  have hpow : ϖ ^ M = ϖ ^ c * ϖ * ϖ ^ (M - c - 1) := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  set ρ : B := ((Q.eval (algebraMap A R β) : R) : B) with hρ
  have h1 : ρ * d = ϖ ^ c * (1 + ϖ * (-(ϖ ^ (M - c - 1) * v * aeval v Q₁ * d))) := by
    have : ρ * d = aeval b Q * d - ϖ ^ M * v * aeval v Q₁ * d := by rw [hQb]; ring
    rw [this, hQ, hpow]; ring
  obtain ⟨u, hu⟩ := hS.jac (-(ϖ ^ (M - c - 1) * v * aeval v Q₁ * d))
  have he : ρ * (d * ↑u⁻¹) = ϖ ^ c := by
    have : ρ * (d * ↑u⁻¹) = (ρ * d) * ↑u⁻¹ := by ring
    rw [this, h1, ← hu, mul_assoc, Units.mul_inv, mul_one]
  have hρ0 : ρ ≠ 0 := by
    intro h; rw [h, zero_mul] at he; exact pow_ne_zero c hS.ne he.symm
  have heR : d * ↑u⁻¹ ∈ R :=
    hR (ϖ ^ c) (pow_mem hϖR c) ρ (Subtype.mem _) hρ0 _ he.symm
  set e : B := d * ↑u⁻¹ with hedef
  have hpow2 : ϖ ^ M = ρ * e * ϖ ^ (M - c) := by
    rw [he, ← pow_add]; congr 1; omega
  have hpow3 : ϖ ^ (M - c) = ϖ * ϖ ^ (M - c - 1) := by
    rw [← pow_succ']; congr 1; omega
  refine ⟨C (algebraMap A R π ^ (M - c - 1) * ⟨e, heR⟩) * X * Q₁, ?_⟩
  have hq : aeval v (C (algebraMap A R π ^ (M - c - 1) * ⟨e, heR⟩) * X * Q₁) =
      ϖ ^ (M - c - 1) * e * v * aeval v Q₁ := by
    rw [map_mul, map_mul, aeval_C, aeval_X, ← hS.eq]; rfl
  intro z P hzP
  obtain ⟨P₁, hPb⟩ := aeval_taylor0 hS R β M v b hb P
  rw [hq]
  have hy₀ : ((P.eval (algebraMap A R β) : R) : B) =
      ρ * (z * (1 + ϖ * (ϖ ^ (M - c - 1) * e * v * aeval v Q₁)) -
        e * ϖ ^ (M - c) * v * aeval v P₁) := by
    have e1 : ((P.eval (algebraMap A R β) : R) : B) = z * aeval b Q - ϖ ^ M * v * aeval v P₁ := by
      rw [hzP, hPb]; ring
    rw [e1, hQb, hpow2, hpow3]; ring
  have hy₀R := hR _ (Subtype.mem _) ρ (Subtype.mem _) hρ0 _ hy₀
  refine ⟨C ⟨_, hy₀R⟩ + C (⟨e, heR⟩ * algebraMap A R π ^ (M - c)) * X * P₁, ?_⟩
  rw [map_add, map_mul, map_mul, aeval_C, aeval_C, aeval_X]
  have : algebraMap (↥R) B (⟨e, heR⟩ * algebraMap A R π ^ (M - c)) = e * ϖ ^ (M - c) := by
    rw [← hS.eq]; rfl
  rw [this, algebraMap_sub]
  ring

end Mo106928

end CoreA

section CoreB

open Polynomial

namespace Mo106928

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

theorem etale_transfer [IsDomain B] (S₀ : Subalgebra A B) [Algebra.Smooth A S₀]
    (P : StandardEtalePair ↥S₀) (x : B) (h : P.HasMap x)
    (hLI : ∀ r : (↥S₀)[X], r.natDegree < P.f.natDegree → aeval x r = 0 → r = 0) :
    ∃ S' : Subalgebra A B, Algebra.Smooth A S' ∧ S₀ ≤ S' ∧ x ∈ S' ∧
      (∀ ξ ∈ S', ∃ (a : (↥S₀)[X]) (n : ℕ), ξ * aeval x P.g ^ n = aeval x a) ∧
      (∀ (ξ : B) (a : (↥S₀)[X]) (n : ℕ), ξ * aeval x P.g ^ n = aeval x a → ξ ∈ S') := by
  classical
  let _ : Algebra A P.Ring := ((algebraMap (↥S₀) P.Ring).comp (algebraMap A ↥S₀)).toAlgebra
  have : IsScalarTower A (↥S₀) P.Ring := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.Smooth (↥S₀) P.Ring := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth A P.Ring := Algebra.Smooth.comp A (↥S₀) P.Ring
  let φ : P.Ring →ₐ[A] B := (P.lift x h).restrictScalars A
  let Pres : StandardEtalePresentation (↥S₀) P.Ring :=
    ⟨P, P.X, P.hasMap_X, by simpa [StandardEtalePair.lift_X_left] using Function.bijective_id⟩
  have hrep : ∀ ξ : P.Ring, ∃ (a : (↥S₀)[X]) (n : ℕ), ξ * aeval P.X P.g ^ n = aeval P.X a :=
    fun ξ => Pres.exists_mul_aeval_x_g_pow_eq_aeval_x ξ
  have hφa : ∀ a : (↥S₀)[X], φ (aeval P.X a) = aeval x a := by
    intro a
    show (P.lift x h) (aeval P.X a) = aeval x a
    rw [← aeval_algHom_apply, P.lift_X]
  have hne1 : P.f ≠ 1 := by
    intro h1
    have := h.1
    rw [h1, map_one] at this
    exact one_ne_zero this
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro ξ hξ
    obtain ⟨a, n, ha⟩ := hrep ξ
    have h1 : aeval x a = 0 := by rw [← hφa, ← ha, map_mul, hξ, zero_mul]
    have hdiv := Polynomial.modByMonic_add_div a P.f
    have h2 : aeval x (a %ₘ P.f) = 0 := by
      have h3 : aeval x a = aeval x (a %ₘ P.f) + aeval x P.f * aeval x (a /ₘ P.f) := by
        rw [← map_mul, ← map_add, hdiv]
      rw [h3, h.1, zero_mul, add_zero] at h1
      exact h1
    have h4 : a %ₘ P.f = 0 :=
      hLI _ (Polynomial.natDegree_modByMonic_lt a P.monic_f hne1) h2
    have h5 : aeval P.X a = 0 := by
      rw [← hdiv, h4, zero_add, map_mul, P.hasMap_X.1, zero_mul]
    rw [h5] at ha
    exact (P.hasMap_X.2.pow n).mul_left_eq_zero.mp ha
  refine ⟨φ.range, ?_, ?_, ?_, ?_, ?_⟩
  · exact Algebra.Smooth.of_equiv (AlgEquiv.ofInjective φ hinj)
  · intro s hs
    refine ⟨algebraMap (↥S₀) P.Ring ⟨s, hs⟩, ?_⟩
    show (P.lift x h) (algebraMap (↥S₀) P.Ring ⟨s, hs⟩) = s
    rw [AlgHom.commutes]
    rfl
  · exact ⟨P.X, P.lift_X x h⟩
  · rintro ξ ⟨η, rfl⟩
    obtain ⟨a, n, ha⟩ := hrep η
    refine ⟨a, n, ?_⟩
    rw [← hφa a, ← ha, map_mul, map_pow, hφa]
    rfl
  · intro ξ a n hξ
    obtain ⟨u, hu⟩ := P.hasMap_X.2
    refine ⟨aeval P.X a * ↑(u⁻¹ ^ n), ?_⟩
    have hg : IsUnit (aeval x P.g ^ n) := h.2.pow n
    have e1 : φ (aeval P.X a * ↑(u⁻¹ ^ n)) * aeval x P.g ^ n = aeval x a := by
      rw [← hφa P.g, ← map_pow, ← map_mul, ← hu, mul_assoc, ← Units.val_pow_eq_pow_val,
        ← Units.val_mul, ← mul_pow, inv_mul_cancel, one_pow, Units.val_one, mul_one, hφa]
    exact hg.mul_left_injective (e1.trans hξ.symm)

theorem poly_transfer [IsDomain B] (S₀ : Subalgebra A B) [Algebra.Smooth A S₀] (v : B)
    (hinj : ∀ f : (↥S₀)[X], aeval v f = 0 → f = 0) :
    ∃ S₁ : Subalgebra A B, Algebra.Smooth A S₁ ∧ S₀ ≤ S₁ ∧
      (∀ ξ : B, ξ ∈ S₁ ↔ ∃ a : (↥S₀)[X], aeval v a = ξ) := by
  have : Algebra.Smooth (↥S₀) (↥S₀)[X] := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth A (↥S₀)[X] := Algebra.Smooth.comp A (↥S₀) (↥S₀)[X]
  let φ : (↥S₀)[X] →ₐ[A] B := (aeval v : (↥S₀)[X] →ₐ[↥S₀] B).restrictScalars A
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    exact hinj f hf
  refine ⟨φ.range, Algebra.Smooth.of_equiv (AlgEquiv.ofInjective φ hφ), ?_, ?_⟩
  · intro s hs
    exact ⟨C ⟨s, hs⟩, by show aeval v (C (⟨s, hs⟩ : S₀)) = s; rw [aeval_C]; rfl⟩
  · intro ξ
    exact Iff.rfl

end Mo106928

end CoreB

section CoreC

open Polynomial

namespace Mo106928

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- A saturated subalgebra all of whose finite subsets lie in a smooth subalgebra. -/
def Good (R : Subalgebra A B) : Prop :=
  Sat R ∧ ∀ T : Finset B, (∀ z ∈ T, z ∈ R) →
    ∃ S : Subalgebra A B, S ≤ R ∧ Algebra.Smooth A S ∧ ∀ z ∈ T, z ∈ S

theorem lift_poly {S R : Subalgebra A B} (h : S ≤ R) (q : (↥R)[X])
    (hq : ∀ n, ((q.coeff n : R) : B) ∈ S) :
    ∃ q₀ : (↥S)[X], q₀.map (Subalgebra.inclusion h).toRingHom = q := by
  have hmem : q ∈ Polynomial.lifts (Subalgebra.inclusion h).toRingHom := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_, hq n⟩, Subtype.ext rfl⟩
  exact (Polynomial.mem_lifts _).mp hmem

theorem aeval_map_incl {S R : Subalgebra A B} (h : S ≤ R) (q₀ : (↥S)[X]) (v : B) :
    aeval v (q₀.map (Subalgebra.inclusion h).toRingHom) = aeval v q₀ := by
  rw [aeval_def, eval₂_map, aeval_def]
  congr 1

theorem exists_smooth_coeffs {R : Subalgebra A B} (hG : Good R) (L : Finset (↥R)[X]) :
    ∃ S₀ : Subalgebra A B, S₀ ≤ R ∧ Algebra.Smooth A S₀ ∧
      ∀ f ∈ L, ∀ n, ((f.coeff n : R) : B) ∈ S₀ := by
  classical
  obtain ⟨S₀, hle, hsm, hmem⟩ := hG.2 (L.biUnion (fun f => f.coeffs.image Subtype.val)) (by
    intro z hz
    rw [Finset.mem_biUnion] at hz
    obtain ⟨f, _, hz⟩ := hz
    rw [Finset.mem_image] at hz
    obtain ⟨c, _, rfl⟩ := hz
    exact c.2)
  refine ⟨S₀, hle, hsm, ?_⟩
  intro f hf n
  by_cases h0 : f.coeff n = 0
  · rw [h0]; exact S₀.zero_mem
  · apply hmem
    rw [Finset.mem_biUnion]
    exact ⟨f, hf, Finset.mem_image.mpr ⟨f.coeff n, Polynomial.coeff_mem_coeffs h0, rfl⟩⟩

theorem shift_poly [IsDomain B] {π : A} {ϖ : B} (hS : Setup π ϖ) (R : Subalgebra A B)
    (β : A) (M : ℕ) (v b : B) (hb : b = algebraMap A B β + ϖ ^ M * v) (f : (↥R)[X]) :
    ∃ g : (↥R)[X], g.natDegree = f.natDegree ∧ (g = 0 → f = 0) ∧
      aeval b g = ϖ ^ (M * f.natDegree) * aeval v f := by
  refine ⟨(scaleRoots f (algebraMap A R π ^ M)).comp (X - C (algebraMap A R β)), ?_, ?_, ?_⟩
  · rw [natDegree_comp, natDegree_X_sub_C, mul_one, natDegree_scaleRoots]
  · intro h
    by_contra hf
    rcases comp_eq_zero_iff.mp h with h1 | ⟨_, h2⟩
    · exact scaleRoots_ne_zero hf _ h1
    · have h3 := congrArg natDegree h2
      rw [natDegree_X_sub_C, natDegree_C] at h3
      exact one_ne_zero h3
  · have e1 : algebraMap (↥R) B (algebraMap A R β) = algebraMap A B β := rfl
    have e2 : algebraMap (↥R) B (algebraMap A R π ^ M) = ϖ ^ M := by
      rw [map_pow, ← hS.eq]; rfl
    have e3 : b - algebraMap A B β = algebraMap (↥R) B (algebraMap A R π ^ M) * v := by
      rw [e2, hb]; ring
    rw [aeval_comp, map_sub, aeval_X, aeval_C, e1, e3]
    simp only [aeval_def]
    rw [scaleRoots_eval₂_mul, e2, ← pow_mul]

theorem unit_adjust [IsDomain B] {π : A} {ϖ : B} (hS : Setup π ϖ) (R : Subalgebra A B)
    (hR : Sat R) (M c : ℕ) (hc : c < M) (ρ : R) (t d : B)
    (h : ((ρ : B) + ϖ ^ M * t) * d = ϖ ^ c) :
    (ρ : B) ≠ 0 ∧ ∃ e : R, (ρ : B) * e = ϖ ^ c := by
  have hϖR : ϖ ∈ R := by rw [← hS.eq]; exact R.algebraMap_mem π
  have hpow : ϖ ^ M = ϖ ^ c * ϖ * ϖ ^ (M - c - 1) := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  have h1 : (ρ : B) * d = ϖ ^ c * (1 + ϖ * (-(ϖ ^ (M - c - 1) * t * d))) := by
    have h2 : (ρ : B) * d = ((ρ : B) + ϖ ^ M * t) * d - ϖ ^ M * t * d := by ring
    rw [h2, h, hpow]; ring
  obtain ⟨u, hu⟩ := hS.jac (-(ϖ ^ (M - c - 1) * t * d))
  have he : (ρ : B) * (d * ↑u⁻¹) = ϖ ^ c := by
    have h2 : (ρ : B) * (d * ↑u⁻¹) = ((ρ : B) * d) * ↑u⁻¹ := by ring
    rw [h2, h1, ← hu, mul_assoc, Units.mul_inv, mul_one]
  have hρ0 : (ρ : B) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at he; exact pow_ne_zero c hS.ne he.symm
  have heR : d * ↑u⁻¹ ∈ R :=
    hR (ϖ ^ c) (pow_mem hϖR c) ρ ρ.2 hρ0 _ he.symm
  exact ⟨hρ0, ⟨_, heR⟩, he⟩

theorem step_transc [IsDomain B] {π : A} {ϖ : B} (hS : Setup π ϖ) (R : Subalgebra A B)
    (hG : Good R) (b : B) (htr : ∀ G : (↥R)[X], aeval b G = 0 → G = 0) :
    Good (stepAlg R b) := by
  classical
  refine ⟨sat_stepAlg R b, ?_⟩
  intro T hT
  obtain ⟨Q, hQ0, hQ⟩ := common_denom R b T hT
  obtain ⟨c, d, hd⟩ := hS.div _ hQ0
  obtain ⟨β, v, hb⟩ := hS.dense b (c + 1)
  obtain ⟨q, hq⟩ := dcl hS R hG.1 β (c + 1) c (Nat.lt_succ_self c) v d b hb Q hd
  have hN : ∀ z ∈ T, ∃ N : (↥R)[X], z * (1 + ϖ * aeval v q) = aeval v N := by
    intro z hz
    obtain ⟨P, hP⟩ := hQ z hz
    exact hq z P hP
  choose! N hN using hN
  obtain ⟨S₀, hle, hsm, hcoef⟩ := exists_smooth_coeffs hG (insert q (T.image N))
  have := hsm
  obtain ⟨q₀, hq₀⟩ := lift_poly hle q (hcoef q (Finset.mem_insert_self _ _))
  have hN₀ : ∀ z ∈ T, ∃ N₀ : (↥S₀)[X], aeval v N₀ = aeval v (N z) := by
    intro z hz
    obtain ⟨N₀, hN₀⟩ := lift_poly hle (N z)
      (hcoef (N z) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem N hz)))
    exact ⟨N₀, by rw [← hN₀, aeval_map_incl]⟩
  have hq₀' : aeval v q₀ = aeval v q := by rw [← hq₀, aeval_map_incl]
  have hvtr : ∀ f : (↥S₀)[X], aeval v f = 0 → f = 0 := by
    intro f hf
    obtain ⟨g, -, hg0, hgb⟩ :=
      shift_poly hS R β (c + 1) v b hb (f.map (Subalgebra.inclusion hle).toRingHom)
    rw [aeval_map_incl, hf, mul_zero] at hgb
    have h0 := hg0 (htr g hgb)
    exact Polynomial.map_injective _ (Subalgebra.inclusion_injective hle)
      (by rw [h0, Polynomial.map_zero])
  obtain ⟨S₁, hsm₁, hle₁, hmem₁⟩ := poly_transfer S₀ v hvtr
  have := hsm₁
  have hu₁ : 1 + ϖ * aeval v q ∈ S₁ := by
    rw [hmem₁]
    refine ⟨1 + C (algebraMap A S₀ π) * q₀, ?_⟩
    rw [map_add, map_one, map_mul, aeval_C, hq₀', ← hS.eq]; rfl
  obtain ⟨u, hu⟩ : ∃ u : S₁, (u : B) = 1 + ϖ * aeval v q := ⟨⟨_, hu₁⟩, rfl⟩
  let P : StandardEtalePair ↥S₁ := ⟨X, monic_X, C u, ⟨C u, 0, 1, by simp⟩⟩
  have hPg : aeval (0 : B) P.g = 1 + ϖ * aeval v q := by
    show aeval (0 : B) (C u : (↥S₁)[X]) = _
    rw [aeval_C, ← hu]; rfl
  have hP : P.HasMap (0 : B) := by
    refine ⟨?_, ?_⟩
    · show aeval (0 : B) (X : (↥S₁)[X]) = 0
      rw [aeval_X]
    · rw [hPg]
      exact hS.jac _
  have hLI : ∀ r : (↥S₁)[X], r.natDegree < P.f.natDegree → aeval (0 : B) r = 0 → r = 0 := by
    intro r hr h0
    have hPf : P.f.natDegree = 1 := natDegree_X
    have hr' : r.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero hr'] at h0 ⊢
    rw [aeval_C] at h0
    have h1 : r.coeff 0 = 0 := Subtype.ext h0
    rw [h1, C_0]
  obtain ⟨S', hsm', hle', -, helim, hintro⟩ := etale_transfer S₁ P 0 hP hLI
  have hϖst : ϖ ∈ stepAlg R b := by rw [← hS.eq]; exact (stepAlg R b).algebraMap_mem π
  have hvst : v ∈ stepAlg R b := by
    refine sat_stepAlg R b (b - algebraMap A B β)
      (sub_mem (self_mem_stepAlg R b) ((stepAlg R b).algebraMap_mem β))
      (ϖ ^ (c + 1)) (pow_mem hϖst _) (pow_ne_zero _ hS.ne) v ?_
    rw [hb]; ring
  have hS₁st : S₁ ≤ stepAlg R b := by
    intro ξ hξ
    obtain ⟨a, rfl⟩ := (hmem₁ ξ).mp hξ
    exact aeval_mem_of_le (hle.trans (le_stepAlg R b)) hvst a
  refine ⟨S', ?_, hsm', ?_⟩
  · intro ξ hξ
    obtain ⟨a, n, ha⟩ := helim ξ hξ
    rw [hPg] at ha
    have hx : aeval (0 : B) a ∈ stepAlg R b := by
      rw [← coeff_zero_eq_aeval_zero']
      exact hS₁st (a.coeff 0).2
    have hy : (1 + ϖ * aeval v q) ^ n ∈ stepAlg R b := pow_mem (hS₁st hu₁) n
    have hy0 : (1 + ϖ * aeval v q) ^ n ≠ 0 := pow_ne_zero n (hS.jac _).ne_zero
    exact sat_stepAlg R b _ hx _ hy hy0 ξ (by rw [← ha]; ring)
  · intro z hz
    obtain ⟨N₀, hN₀z⟩ := hN₀ z hz
    have hmemN : aeval v (N z) ∈ S₁ := (hmem₁ _).mpr ⟨N₀, hN₀z⟩
    refine hintro z (C ⟨aeval v (N z), hmemN⟩) 1 ?_
    rw [hPg, pow_one, aeval_C, hN z hz]
    rfl

end Mo106928

end CoreC

section CoreD

open Polynomial

namespace Mo106928

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

theorem taylor1 (R : Subalgebra A B) (π β : A) (M : ℕ) (G : (↥R)[X]) :
    ∃ k : (↥R)[X], k.natDegree ≤ G.natDegree - 2 ∧ G.comp (sig R π β M) =
      C (G.eval (algebraMap A R β)) +
        C (algebraMap A R π ^ M * (derivative G).eval (algebraMap A R β)) * X +
        C (algebraMap A R π ^ M) ^ 2 * X ^ 2 * k := by
  obtain ⟨H, hH⟩ : ∃ H : (↥R)[X], H = taylor (algebraMap A R β) G := ⟨_, rfl⟩
  have h0 : H.coeff 0 = G.eval (algebraMap A R β) := by rw [hH, taylor_coeff_zero]
  have h1 : H.coeff 1 = (derivative G).eval (algebraMap A R β) := by rw [hH, taylor_coeff_one]
  have hdeg : H.natDegree = G.natDegree := by rw [hH, natDegree_taylor]
  have hcomp : G.comp (sig R π β M) = H.comp (C (algebraMap A R π ^ M) * X) := by
    rw [hH, taylor_apply, comp_assoc]
    congr 1
    simp only [add_comp, X_comp, C_comp, sig]
    ring
  have a1 := divX_mul_X_add H
  have a2 := divX_mul_X_add H.divX
  rw [coeff_divX, zero_add] at a2
  have e1 : H = C (H.coeff 0) + X * (C (H.coeff 1) + X * H.divX.divX) := by
    linear_combination (-1 : (↥R)[X]) * a1 - X * a2
  have e3 : H.comp (C (algebraMap A R π ^ M) * X) =
      (C (H.coeff 0) + X * (C (H.coeff 1) + X * H.divX.divX)).comp
        (C (algebraMap A R π ^ M) * X) :=
    congrArg (fun p : (↥R)[X] => p.comp (C (algebraMap A R π ^ M) * X)) e1
  refine ⟨(H.divX.divX).comp (C (algebraMap A R π ^ M) * X), ?_, ?_⟩
  · have hX : (C (algebraMap A R π ^ M) * X : (↥R)[X]).natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans natDegree_X_le
    have hK : H.divX.divX.natDegree = G.natDegree - 2 := by
      rw [natDegree_divX_eq_natDegree_tsub_one, natDegree_divX_eq_natDegree_tsub_one, hdeg]
      omega
    calc ((H.divX.divX).comp (C (algebraMap A R π ^ M) * X)).natDegree
        ≤ H.divX.divX.natDegree * (C (algebraMap A R π ^ M) * X : (↥R)[X]).natDegree :=
          natDegree_comp_le
      _ ≤ H.divX.divX.natDegree * 1 := Nat.mul_le_mul_left _ hX
      _ = G.natDegree - 2 := by rw [mul_one, hK]
  · rw [hcomp, e3, h0, h1]
    simp only [add_comp, mul_comp, X_comp, C_comp, C_mul]
    ring

theorem aeval_reflect_inv {S : Type*} [CommRing S] [Algebra S B] (w x₁ : B) (hw : w * x₁ = 1)
    (N : ℕ) (f : S[X]) (hf : f.natDegree ≤ N) :
    aeval x₁ (reflect N f) = aeval w f * x₁ ^ N := by
  let _ : Invertible w := ⟨x₁, (mul_comm _ _).trans hw, hw⟩
  have h := eval₂_reflect_mul_pow (algebraMap S B) w N f hf
  have h2 : aeval x₁ (reflect N f) * w ^ N = aeval w f := h
  rw [← h2, mul_assoc, ← mul_pow, hw, one_pow, mul_one]

theorem deriv_unit_aux {S Q : Type*} [CommRing S] [CommRing Q] (φ : S →+* Q) (c p : S)
    (hc : φ c = -1) (hp : φ p = 0) (m : ℕ) (J : S[X]) :
    eval₂ φ 1 (derivative (X ^ (m + 1 + 1) + (C c * X ^ (m + 1) + C p * J))) = 1 := by
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X_pow_succ, eval₂_add,
    eval₂_mul, eval₂_C, eval₂_X_pow, hc, hp, one_pow, zero_mul, zero_add,
    add_zero, mul_one]
  simp only [map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one]
  ring

theorem step_alg [IsDomain B] [CharZero B] {π : A} {ϖ : B} (hS : Setup π ϖ)
    (R : Subalgebra A B) (hG : Good R) (b : B) (hbR : b ∉ R)
    (halg : ∃ G : (↥R)[X], G ≠ 0 ∧ aeval b G = 0) :
    Good (stepAlg R b) := by
  classical
  refine ⟨sat_stepAlg R b, ?_⟩
  intro T hT
  have hϖR : ϖ ∈ R := by rw [← hS.eq]; exact R.algebraMap_mem π
  have hex : ∃ n : ℕ, ∃ G : (↥R)[X], G ≠ 0 ∧ aeval b G = 0 ∧ G.natDegree = n := by
    obtain ⟨G, h1, h2⟩ := halg
    exact ⟨_, G, h1, h2, rfl⟩
  obtain ⟨G, hG0, hGb, hGD⟩ := Nat.find_spec hex
  have hmin : ∀ r : (↥R)[X], r.natDegree < G.natDegree → aeval b r = 0 → r = 0 := by
    intro r hr hrb
    by_contra hr0
    exact Nat.find_min hex (lt_of_lt_of_eq hr hGD) ⟨r, hr0, hrb, rfl⟩
  have hD2 : 2 ≤ G.natDegree := by
    by_contra hlt
    have hle1 : G.natDegree ≤ 1 := by omega
    have hGe := eq_X_add_C_of_natDegree_le_one hle1
    have hval : ((G.coeff 1 : R) : B) * b + ((G.coeff 0 : R) : B) = 0 := by
      have h := hGb
      rw [hGe, map_add, map_mul, aeval_C, aeval_C, aeval_X] at h
      exact h
    by_cases h1 : G.coeff 1 = 0
    · have h0 : G.coeff 0 = 0 := by
        apply Subtype.ext
        rw [h1] at hval
        simpa using hval
      apply hG0
      rw [hGe, h1, h0]; simp
    · apply hbR
      have h1' : ((G.coeff 1 : R) : B) ≠ 0 := fun h => h1 (Subtype.ext h)
      exact hG.1 (-((G.coeff 0 : R) : B)) (neg_mem (G.coeff 0).2) _ (G.coeff 1).2 h1' b
        (by linear_combination -hval)
  have : CharZero ↥R := (algebraMap (↥R) B).charZero
  have hG'ne : aeval b (derivative G) ≠ 0 := by
    intro h
    have h1 := hmin _ (natDegree_derivative_lt (by omega)) h
    have h2 := eq_C_of_derivative_eq_zero h1
    have h3 : G.natDegree = 0 := by rw [h2, natDegree_C]
    omega
  obtain ⟨Q, hQ0, hQ⟩ := common_denom R b T hT
  obtain ⟨c₁, d₁, hd₁⟩ := hS.div _ hG'ne
  obtain ⟨c₂, d₂, hd₂⟩ := hS.div _ hQ0
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = c₁ + c₂ + 1 := ⟨_, rfl⟩
  have hpowM : ϖ ^ M = ϖ ^ c₁ * ϖ ^ c₂ * ϖ := by rw [hM, pow_succ, pow_add]
  obtain ⟨β₀, w₀, hb₀⟩ := hS.dense b M
  obtain ⟨a₀, w₁, hw₀⟩ := hS.dense w₀ 1
  obtain ⟨β, hβ⟩ : ∃ β : A, β = β₀ + π ^ M * (a₀ - 1) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : B, w = 1 + ϖ * w₁ := ⟨_, rfl⟩
  have hb : b = algebraMap A B β + ϖ ^ M * w := by
    rw [hβ, hw, hb₀, hw₀]
    simp only [map_add, map_mul, map_pow, map_sub, map_one, hS.eq]
    ring
  obtain ⟨uw, huw⟩ := hS.jac w₁
  obtain ⟨x₁, hx₁⟩ : ∃ x₁ : B, x₁ = ↑uw⁻¹ := ⟨_, rfl⟩
  have hwx : w * x₁ = 1 := by rw [hw, ← huw, hx₁, Units.mul_inv]
  have hw0 : w ≠ 0 := left_ne_zero_of_mul_eq_one hwx
  have hc₂M : c₂ < M := by omega
  have hc₁M : c₁ < M := by omega
  obtain ⟨q, hq⟩ := dcl hS R hG.1 β M c₂ hc₂M w d₂ b hb Q hd₂
  have hN : ∀ z ∈ T, ∃ N : (↥R)[X], z * (1 + ϖ * aeval w q) = aeval w N := by
    intro z hz
    obtain ⟨P, hP⟩ := hQ z hz
    exact hq z P hP
  choose! N hN using hN
  obtain ⟨k, hkdeg, hk⟩ := taylor1 R π β M G
  obtain ⟨γ, hγ⟩ : ∃ γ : R, γ = (derivative G).eval (algebraMap A R β) := ⟨_, rfl⟩
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : R, g₀ = G.eval (algebraMap A R β) := ⟨_, rfl⟩
  rw [← hγ, ← hg₀] at hk
  have hE1 : (g₀ : B) + ϖ ^ M * (γ : B) * w + (ϖ ^ M) ^ 2 * w ^ 2 * aeval w k = 0 := by
    have h2 : aeval w (C g₀ + C (algebraMap A R π ^ M * γ) * X +
        C (algebraMap A R π ^ M) ^ 2 * X ^ 2 * k) =
        (g₀ : B) + ϖ ^ M * (γ : B) * w + (ϖ ^ M) ^ 2 * w ^ 2 * aeval w k := by
      simp only [map_add, map_mul, map_pow, aeval_C, aeval_X]
      rw [← hS.eq]
      rfl
    rw [← h2, ← hk, aeval_comp_sig hS R β M w b hb G, hGb]
  obtain ⟨P₁, hP₁⟩ := aeval_taylor0 hS R β M w b hb (derivative G)
  rw [← hγ] at hP₁
  obtain ⟨hγ0, e₁, he₁⟩ := unit_adjust hS R hG.1 M c₁ hc₁M γ (w * aeval w P₁) d₁
    (by rw [← hd₁, hP₁]; ring)
  obtain ⟨k'', hk''⟩ : ∃ k'' : (↥R)[X], k'' = C (algebraMap A R π ^ c₂ * e₁) * k := ⟨_, rfl⟩
  have hk''w : aeval w k'' = ϖ ^ c₂ * (e₁ : B) * aeval w k := by
    rw [hk'', map_mul, aeval_C, ← hS.eq]; rfl
  have hk''deg : k''.natDegree ≤ G.natDegree - 2 := by
    rw [hk'']; exact (natDegree_C_mul_le _ _).trans hkdeg
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : B, c₀ = -(w + ϖ * w ^ 2 * aeval w k'') := ⟨_, rfl⟩
  have hc₀eq : (g₀ : B) * (e₁ : B) = ϖ ^ (M + c₁) * c₀ := by
    rw [hc₀, hk''w]
    linear_combination (e₁ : B) * hE1 - (ϖ ^ M * w) * he₁ -
      (ϖ ^ M * w ^ 2 * (e₁ : B) * aeval w k) * hpowM
  have hc₀R : c₀ ∈ R :=
    hG.1 _ (mul_mem g₀.2 e₁.2) _ (pow_mem hϖR _) (pow_ne_zero _ hS.ne) c₀ hc₀eq
  have hc₀u : IsUnit c₀ := by
    have h1 : c₀ = -w * (1 + ϖ * (w * aeval w k'')) := by rw [hc₀]; ring
    rw [h1]
    exact (IsUnit.neg (IsUnit.of_mul_eq_one _ hwx)).mul (hS.jac _)
  obtain ⟨uc, huc⟩ := hc₀u
  obtain ⟨cinv, hcinv⟩ : ∃ cinv : B, cinv = ↑uc⁻¹ := ⟨_, rfl⟩
  have hcc : c₀ * cinv = 1 := by rw [← huc, hcinv, Units.mul_inv]
  have hc₀0 : c₀ ≠ 0 := left_ne_zero_of_mul_eq_one hcc
  have hcinvR : cinv ∈ R := hG.1 1 R.one_mem c₀ hc₀R hc₀0 cinv hcc.symm
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m + 2 = G.natDegree := ⟨G.natDegree - 2, by omega⟩
  obtain ⟨S₀, hle, hsm, hcoef⟩ := exists_smooth_coeffs hG
    (insert (C ⟨cinv, hcinvR⟩) (insert k'' (insert q (T.image N))))
  have := hsm
  have hcinvS : cinv ∈ S₀ := by
    have h := hcoef (C ⟨cinv, hcinvR⟩) (Finset.mem_insert_self _ _) 0
    rw [coeff_C_zero] at h
    exact h
  obtain ⟨k₀, hk₀⟩ := lift_poly hle k'' (hcoef k'' (by simp))
  obtain ⟨q₀, hq₀⟩ := lift_poly hle q (hcoef q (by simp))
  have hk₀w : aeval w k₀ = aeval w k'' := by rw [← hk₀, aeval_map_incl]
  have hq₀w : aeval w q₀ = aeval w q := by rw [← hq₀, aeval_map_incl]
  have hk₀deg : k₀.natDegree ≤ m := by
    have h : (k₀.map (Subalgebra.inclusion hle).toRingHom).natDegree = k₀.natDegree :=
      natDegree_map_eq_of_injective (Subalgebra.inclusion_injective hle) k₀
    rw [hk₀] at h
    omega
  obtain ⟨cS, hcS⟩ : ∃ cS : S₀, (cS : B) = cinv := ⟨⟨cinv, hcinvS⟩, rfl⟩
  obtain ⟨πS, hπS⟩ : ∃ πS : S₀, πS = algebraMap A S₀ π := ⟨_, rfl⟩
  have hπSB : algebraMap (↥S₀) B πS = ϖ := by rw [hπS, ← hS.eq]; rfl
  have hcSB : algebraMap (↥S₀) B cS = cinv := hcS
  obtain ⟨J, hJ⟩ : ∃ J : (↥S₀)[X], J = C cS * reflect m k₀ := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : (↥S₀)[X],
    F = X ^ (m + 1 + 1) + (C cS * X ^ (m + 1) + C πS * J) := ⟨_, rfl⟩
  have hJdeg : J.natDegree ≤ m := by
    rw [hJ]
    refine (natDegree_C_mul_le _ _).trans (natDegree_reflect_le.trans ?_)
    exact max_le le_rfl hk₀deg
  have hlow : (C cS * X ^ (m + 1) + C πS * J).natDegree ≤ m + 1 := by
    refine natDegree_add_le_of_degree_le (natDegree_C_mul_X_pow_le _ _) ?_
    exact (natDegree_C_mul_le _ _).trans (hJdeg.trans (Nat.le_succ m))
  have hFmonic : F.Monic := by
    rw [hF]
    refine monic_X_pow_add ?_
    refine lt_of_le_of_lt (degree_le_of_natDegree_le hlow) ?_
    exact_mod_cast Nat.lt_succ_self (m + 1)
  have hFdeg : F.natDegree ≤ m + 2 := by
    rw [hF]
    exact natDegree_add_le_of_degree_le (natDegree_X_pow_le _) (hlow.trans (Nat.le_succ _))
  have hJx : aeval x₁ J = cinv * (aeval w k'' * x₁ ^ m) := by
    rw [hJ, map_mul, aeval_C, hcSB, aeval_reflect_inv w x₁ hwx m k₀ hk₀deg, hk₀w]
  have hFx : aeval x₁ F = 0 := by
    rw [hF]
    simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, hJx, hcSB, hπSB]
    have hrel : w + ϖ * w ^ 2 * aeval w k'' + c₀ = 0 := by rw [hc₀]; ring
    linear_combination (cinv * x₁ ^ (m + 2)) * hrel - (cinv * x₁ ^ (m + 1)) * hwx -
      (ϖ * cinv * aeval w k'' * x₁ ^ m * (w * x₁ + 1)) * hwx - x₁ ^ (m + 2) * hcc
  have hLI : ∀ r : (↥S₀)[X], r.natDegree < F.natDegree → aeval x₁ r = 0 → r = 0 := by
    intro r hr hrx
    have hxw : x₁ * w = 1 := by rw [mul_comm]; exact hwx
    have h1 : aeval w (reverse r) = 0 := by
      have h := aeval_reflect_inv x₁ w hxw r.natDegree r le_rfl
      rw [hrx, zero_mul] at h
      exact h
    obtain ⟨g, hgdeg, hg0, hgb⟩ :=
      shift_poly hS R β M w b hb ((reverse r).map (Subalgebra.inclusion hle).toRingHom)
    rw [aeval_map_incl, h1, mul_zero] at hgb
    have hdeg : g.natDegree < G.natDegree := by
      rw [hgdeg]
      calc ((reverse r).map (Subalgebra.inclusion hle).toRingHom).natDegree
          ≤ (reverse r).natDegree := natDegree_map_le
        _ ≤ r.natDegree := reverse_natDegree_le r
        _ < F.natDegree := hr
        _ ≤ m + 2 := hFdeg
        _ = G.natDegree := hm
    have h2 := hg0 (hmin g hdeg hgb)
    have h3 : reverse r = 0 := Polynomial.map_injective _ (Subalgebra.inclusion_injective hle)
      (by rw [h2, Polynomial.map_zero])
    exact reverse_eq_zero.mp h3
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = q₀.natDegree := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : (↥S₀)[X], U = X ^ n + C πS * reflect n q₀ := ⟨_, rfl⟩
  have hUx : aeval x₁ U = x₁ ^ n * (1 + ϖ * aeval w q) := by
    rw [hU]
    simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, hπSB]
    rw [aeval_reflect_inv w x₁ hwx n q₀ (le_of_eq hn.symm), hq₀w]
    ring
  have hx₁u : IsUnit x₁ := IsUnit.of_mul_eq_one w (by rw [mul_comm]; exact hwx)
  have hUu : IsUnit (aeval x₁ U) := by
    rw [hUx]; exact (hx₁u.pow n).mul (hS.jac _)
  have hFd : IsUnit (aeval x₁ (derivative F)) := by
    obtain ⟨ψ, hψ⟩ : ∃ ψ : B →+* B ⧸ Ideal.span ({ϖ} : Set B),
      ψ = Ideal.Quotient.mk (Ideal.span ({ϖ} : Set B)) := ⟨_, rfl⟩
    have hψϖ : ψ ϖ = 0 := by
      rw [hψ]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self ϖ)
    have hψw : ψ w = 1 := by rw [hw, map_add, map_mul, hψϖ, zero_mul, add_zero, map_one]
    have hψx : ψ x₁ = 1 := by
      have h := congrArg ψ hwx
      rw [map_mul, hψw, one_mul, map_one] at h
      exact h
    have hψc₀ : ψ c₀ = -1 := by
      rw [hc₀, map_neg, map_add, map_mul, map_mul, hψϖ, zero_mul, zero_mul, add_zero, hψw]
    have hψc : ψ cinv = -1 := by
      have h := congrArg ψ hcc
      rw [map_mul, hψc₀, map_one] at h
      linear_combination -h
    have h1 : ψ (aeval x₁ (derivative F)) = 1 := by
      rw [aeval_def, hom_eval₂, hψx, hF]
      exact deriv_unit_aux (ψ.comp (algebraMap (↥S₀) B)) cS πS
        (by rw [RingHom.comp_apply, hcSB, hψc]) (by rw [RingHom.comp_apply, hπSB, hψϖ]) m J
    have h2 : aeval x₁ (derivative F) - 1 ∈ Ideal.span ({ϖ} : Set B) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← hψ, map_sub, map_one, h1, sub_self]
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp h2
    have h3 : aeval x₁ (derivative F) = 1 + ϖ * y := by linear_combination -hy
    rw [h3]; exact hS.jac y
  let P : StandardEtalePair ↥S₀ := ⟨F, hFmonic, derivative F * (X * U), ⟨X * U, 0, 1, by ring⟩⟩
  have hPg : aeval x₁ P.g = aeval x₁ (derivative F) * (x₁ * aeval x₁ U) := by
    show aeval x₁ (derivative F * (X * U)) = _
    rw [map_mul, map_mul, aeval_X]
  have hP : P.HasMap x₁ := ⟨hFx, by rw [hPg]; exact hFd.mul (hx₁u.mul hUu)⟩
  obtain ⟨S', hsm', hle', -, helim, hintro⟩ := etale_transfer S₀ P x₁ hP hLI
  have hϖst : ϖ ∈ stepAlg R b := by rw [← hS.eq]; exact (stepAlg R b).algebraMap_mem π
  have hwst : w ∈ stepAlg R b := by
    refine sat_stepAlg R b (b - algebraMap A B β)
      (sub_mem (self_mem_stepAlg R b) ((stepAlg R b).algebraMap_mem β))
      (ϖ ^ M) (pow_mem hϖst _) (pow_ne_zero _ hS.ne) w ?_
    rw [hb]; ring
  have hx₁st : x₁ ∈ stepAlg R b :=
    sat_stepAlg R b 1 (stepAlg R b).one_mem w hwst hw0 x₁ hwx.symm
  have hS₀st : S₀ ≤ stepAlg R b := hle.trans (le_stepAlg R b)
  refine ⟨S', ?_, hsm', ?_⟩
  · intro ξ hξ
    obtain ⟨a, n', ha⟩ := helim ξ hξ
    have hx : aeval x₁ a ∈ stepAlg R b := aeval_mem_of_le hS₀st hx₁st a
    have hy : aeval x₁ P.g ^ n' ∈ stepAlg R b :=
      pow_mem (aeval_mem_of_le hS₀st hx₁st P.g) n'
    have hy0 : aeval x₁ P.g ^ n' ≠ 0 := pow_ne_zero n' hP.2.ne_zero
    exact sat_stepAlg R b _ hx _ hy hy0 ξ (by rw [← ha]; ring)
  · intro z hz
    obtain ⟨N₀, hN₀⟩ := lift_poly hle (N z) (hcoef (N z) (by
      simp only [Finset.mem_insert, Finset.mem_image]
      exact Or.inr (Or.inr (Or.inr ⟨z, hz, rfl⟩))))
    have hN₀w : aeval w N₀ = aeval w (N z) := by rw [← hN₀, aeval_map_incl]
    have hzN : z * (1 + ϖ * aeval w q) = aeval w N₀ := by rw [hN₀w]; exact hN z hz
    have hrefl := aeval_reflect_inv w x₁ hwx N₀.natDegree N₀ le_rfl
    refine hintro z (reflect N₀.natDegree N₀ * X ^ (n + 1) * U ^ N₀.natDegree *
      derivative F ^ (N₀.natDegree + 1)) (N₀.natDegree + 1) ?_
    rw [hPg]
    simp only [map_mul, map_pow, aeval_X]
    rw [hrefl]
    linear_combination (aeval x₁ (derivative F) ^ (N₀.natDegree + 1) * x₁ ^ (N₀.natDegree + 1) *
      aeval x₁ U ^ N₀.natDegree * x₁ ^ n) * hzN +
      (z * aeval x₁ (derivative F) ^ (N₀.natDegree + 1) * x₁ ^ (N₀.natDegree + 1) *
      aeval x₁ U ^ N₀.natDegree) * hUx

end Mo106928

end CoreD

section CoreE

open Polynomial

namespace Mo106928

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

theorem step [IsDomain B] [CharZero B] {π : A} {ϖ : B} (hS : Setup π ϖ) (R : Subalgebra A B)
    (hG : Good R) (b : B) : Good (stepAlg R b) := by
  classical
  by_cases hbR : b ∈ R
  · have hle : stepAlg R b ≤ R := by
      rintro z ⟨P, Q, hQ, h⟩
      have hb' : ∀ f : (↥R)[X], aeval b f ∈ R := fun f => aeval_mem_of_le le_rfl hbR f
      exact hG.1 _ (hb' P) _ (hb' Q) hQ z (by rw [← h]; ring)
    refine ⟨sat_stepAlg R b, fun T hT => ?_⟩
    obtain ⟨S, hSR, hsm, hmem⟩ := hG.2 T (fun z hz => hle (hT z hz))
    exact ⟨S, hSR.trans (le_stepAlg R b), hsm, hmem⟩
  · by_cases halg : ∃ G : (↥R)[X], G ≠ 0 ∧ aeval b G = 0
    · exact step_alg hS R hG b hbR halg
    · refine step_transc hS R hG b ?_
      intro G hG0
      by_contra hne
      exact halg ⟨G, hne, hG0⟩

theorem good_bot {π : A} {ϖ : B} (hS : Setup π ϖ) : Good (⊥ : Subalgebra A B) := by
  refine ⟨hS.sat, fun T hT => ⟨⊥, le_rfl, ?_, hT⟩⟩
  exact Algebra.Smooth.of_equiv (Algebra.botEquivOfInjective hS.inj).symm

theorem exists_good [IsDomain B] [CharZero B] {π : A} {ϖ : B} (hS : Setup π ϖ)
    (T : Finset B) : ∃ R : Subalgebra A B, Good R ∧ ∀ z ∈ T, z ∈ R := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨⊥, good_bot hS, by simp⟩
  | insert b T hb ih =>
    obtain ⟨R, hR, hmem⟩ := ih
    refine ⟨stepAlg R b, step hS R hR b, ?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact self_mem_stepAlg R z
    · exact le_stepAlg R b (hmem z hz)

theorem exists_smooth [IsDomain B] [CharZero B] {π : A} {ϖ : B} (hS : Setup π ϖ)
    (T : Finset B) : ∃ S : Subalgebra A B, Algebra.Smooth A S ∧ ∀ z ∈ T, z ∈ S := by
  obtain ⟨R, hR, hmem⟩ := exists_good hS T
  obtain ⟨S, -, hsm, hS'⟩ := hR.2 T hmem
  exact ⟨S, hsm, hS'⟩

theorem smooth_family [IsDomain B] [CharZero B] {π : A} {ϖ : B} (hS : Setup π ϖ) :
    ({S : Subalgebra A B | Algebra.Smooth A S}).Nonempty ∧
    (∀ S₁ ∈ {S : Subalgebra A B | Algebra.Smooth A S},
      ∀ S₂ ∈ {S : Subalgebra A B | Algebra.Smooth A S},
      ∃ S ∈ {S : Subalgebra A B | Algebra.Smooth A S}, S₁ ≤ S ∧ S₂ ≤ S) ∧
    (∀ b : B, ∃ S ∈ {S : Subalgebra A B | Algebra.Smooth A S}, b ∈ S) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨S, hsm, -⟩ := exists_smooth hS ∅
    exact ⟨S, hsm⟩
  · intro S₁ h₁ S₂ h₂
    have hfp₁ : Algebra.FinitePresentation A S₁ := (h₁ : Algebra.Smooth A S₁).finitePresentation
    have hfp₂ : Algebra.FinitePresentation A S₂ := (h₂ : Algebra.Smooth A S₂).finitePresentation
    obtain ⟨t₁, ht₁⟩ := (Subalgebra.fg_iff_finiteType S₁).mpr inferInstance
    obtain ⟨t₂, ht₂⟩ := (Subalgebra.fg_iff_finiteType S₂).mpr inferInstance
    obtain ⟨S, hsm, hmem⟩ := exists_smooth hS (t₁ ∪ t₂)
    refine ⟨S, hsm, ?_, ?_⟩
    · rw [← ht₁]
      exact Algebra.adjoin_le (fun x hx => hmem x (Finset.mem_union_left _ hx))
    · rw [← ht₂]
      exact Algebra.adjoin_le (fun x hx => hmem x (Finset.mem_union_right _ hx))
  · intro b
    obtain ⟨S, hsm, hmem⟩ := exists_smooth hS {b}
    exact ⟨S, hsm, hmem b (Finset.mem_singleton_self b)⟩

end Mo106928

end CoreE

section Concrete1

open Polynomial

namespace Mo106928

theorem unit_of_pow {B : Type*} [CommRing B] (ϖ : B) (hjac : ∀ y : B, IsUnit (1 + ϖ * y))
    (x : B) (N : ℕ) (z : B) (h : x ^ N = ϖ * z) : IsUnit (1 + x) := by
  have h1 : (1 + x) * ∑ i ∈ Finset.range N, (-x) ^ i = 1 - (-x) ^ N := by
    have h0 := mul_neg_geom_sum (-x) N
    rwa [sub_neg_eq_add] at h0
  have h2 : (1 + x) * ∑ i ∈ Finset.range N, (-x) ^ i = 1 + ϖ * (-((-1) ^ N * z)) := by
    rw [h1, neg_pow, h]; ring
  have h4 : IsUnit ((1 + x) * ∑ i ∈ Finset.range N, (-x) ^ i) := by rw [h2]; exact hjac _
  exact isUnit_of_mul_isUnit_left h4

section Concrete

variable (p : ℕ) [Fact (Nat.Prime p)]

/-- The integral closure of the p-adic integers in the algebraic closure. -/
abbrev AA : Type := ↥(integralClosure ℤ_[p] (AlgebraicClosure ℚ_[p]))

/-- The ideal generated by `p`. -/
noncomputable abbrev II : Ideal (AA p) := Ideal.span ({(p : AA p)} : Set (AA p))

/-- The completion. -/
abbrev BB : Type := AdicCompletion (II p) (AA p)

theorem integral_of_norm_le_one (x : AlgebraicClosure ℚ_[p]) (hx : ‖x‖ ≤ 1) :
    IsIntegral ℤ_[p] x := by
  have halg : IsIntegral ℚ_[p] x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hmon : (minpoly ℚ_[p] x).Monic := minpoly.monic halg
  have h1 : spectralValue (minpoly ℚ_[p] x) ≤ 1 := hx
  have hcoef : ∀ n, ‖(minpoly ℚ_[p] x).coeff n‖ ≤ 1 := (spectralValue_le_one_iff hmon).mp h1
  have hlift : minpoly ℚ_[p] x ∈ Polynomial.lifts (algebraMap ℤ_[p] ℚ_[p]) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_, hcoef n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hmon
  refine ⟨q, hqm, ?_⟩
  have h := minpoly.aeval ℚ_[p] x
  rw [← hq, aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq] at h
  exact h

theorem norm_le_one_of_integral (x : AlgebraicClosure ℚ_[p]) (hx : IsIntegral ℤ_[p] x) :
    ‖x‖ ≤ 1 := by
  have halg : IsIntegral ℚ_[p] x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hmon : (minpoly ℚ_[p] x).Monic := minpoly.monic halg
  have hmin : minpoly ℚ_[p] x = (minpoly ℤ_[p] x).map (algebraMap ℤ_[p] ℚ_[p]) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[p] hx
  have h1 : spectralValue (minpoly ℚ_[p] x) ≤ 1 := by
    rw [spectralValue_le_one_iff hmon, hmin]
    intro n
    rw [coeff_map]
    exact ((minpoly ℤ_[p] x).coeff n).2
  exact h1

theorem norm_p_eq : ‖(p : AlgebraicClosure ℚ_[p])‖ = (p : ℝ)⁻¹ := by
  have h : ‖algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p])‖ = ‖(p : ℚ_[p])‖ :=
    PadicAlgCl.norm_extends p _
  rw [map_natCast, Padic.norm_p] at h
  exact h

theorem coe_p : ((p : AA p) : AlgebraicClosure ℚ_[p]) = (p : AlgebraicClosure ℚ_[p]) := rfl

theorem p_ne_zero : (p : AA p) ≠ 0 := by
  intro h0
  have h1 : ‖((p : AA p) : AlgebraicClosure ℚ_[p])‖ = 0 := by rw [h0]; exact norm_zero
  rw [coe_p, norm_p_eq] at h1
  have hp0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos)
  exact absurd h1 (ne_of_gt hp0)

theorem div_of_norm_le (a c : AA p) (hc : c ≠ 0)
    (h : ‖(a : AlgebraicClosure ℚ_[p])‖ ≤ ‖(c : AlgebraicClosure ℚ_[p])‖) :
    ∃ t : AA p, a = c * t := by
  have hc' : (c : AlgebraicClosure ℚ_[p]) ≠ 0 := fun h0 => hc (Subtype.ext h0)
  have ht : ‖(a : AlgebraicClosure ℚ_[p]) / c‖ ≤ 1 := by
    rw [norm_div]
    exact div_le_one_of_le₀ h (norm_nonneg _)
  refine ⟨⟨(a : AlgebraicClosure ℚ_[p]) / c, integral_of_norm_le_one p _ ht⟩, ?_⟩
  apply Subtype.ext
  show (a : AlgebraicClosure ℚ_[p]) = c * (a / c)
  field_simp

theorem dichotomy (a c : AA p) (hc : c ≠ 0) :
    (∃ t : AA p, a = c * t) ∨
      (∃ t : AA p, c = a * t ∧ ‖(t : AlgebraicClosure ℚ_[p])‖ < 1) := by
  by_cases h : ‖(a : AlgebraicClosure ℚ_[p])‖ ≤ ‖(c : AlgebraicClosure ℚ_[p])‖
  · exact Or.inl (div_of_norm_le p a c hc h)
  · right
    have h' := not_le.mp h
    have ha' : (a : AlgebraicClosure ℚ_[p]) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h'
      exact absurd h' (not_lt.mpr (norm_nonneg _))
    have ht : ‖(c : AlgebraicClosure ℚ_[p]) / a‖ < 1 := by
      rw [norm_div]
      exact (div_lt_one (norm_pos_iff.mpr ha')).mpr h'
    refine ⟨⟨(c : AlgebraicClosure ℚ_[p]) / a, integral_of_norm_le_one p _ ht.le⟩, ?_, ht⟩
    apply Subtype.ext
    show (c : AlgebraicClosure ℚ_[p]) = a * (c / a)
    field_simp

theorem pow_dvd_of_norm_lt_one (t : AA p) (ht : ‖(t : AlgebraicClosure ℚ_[p])‖ < 1) :
    ∃ (N : ℕ) (s : AA p), t ^ N = (p : AA p) * s := by
  have hp0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hp0 ht
  obtain ⟨s, hs⟩ := div_of_norm_le p (t ^ N) (p : AA p) (p_ne_zero p) (by
    show ‖(t : AlgebraicClosure ℚ_[p]) ^ N‖ ≤ ‖((p : AA p) : AlgebraicClosure ℚ_[p])‖
    rw [coe_p, norm_p_eq, norm_pow]
    exact hN.le)
  exact ⟨N, s, hs⟩

theorem norm_le_of_mem_pow (x y : AA p) (n : ℕ) (h : y * (p : AA p) ^ n = x) :
    ‖(x : AlgebraicClosure ℚ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ n := by
  rw [← h]
  show ‖(y : AlgebraicClosure ℚ_[p]) * ((p : AA p) : AlgebraicClosure ℚ_[p]) ^ n‖ ≤ _
  rw [coe_p, norm_mul, norm_pow, norm_p_eq]
  exact mul_le_of_le_one_left (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) n)
    (norm_le_one_of_integral p _ y.2)

theorem hausdorffA : IsHausdorff (II p) (AA p) := by
  refine ⟨fun x hx => ?_⟩
  by_contra hx0
  have hx' : (x : AlgebraicClosure ℚ_[p]) ≠ 0 := fun h0 => hx0 (Subtype.ext h0)
  have hpos : 0 < ‖(x : AlgebraicClosure ℚ_[p])‖ := norm_pos_iff.mpr hx'
  have hp1 : (p : ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : Nat.Prime p).one_lt)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos hp1
  have hmem := hx n
  simp only [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton'] at hmem
  obtain ⟨y, hy⟩ := hmem
  exact absurd (norm_le_of_mem_pow p x y n hy) (not_le.mpr hn)

theorem fgI : (II p).FG := ⟨{(p : AA p)}, by rw [Finset.coe_singleton]⟩

theorem algebraMap_eq_of (a : AA p) :
    algebraMap (AA p) (BB p) a = AdicCompletion.of (II p) (AA p) a := rfl

theorem injB : Function.Injective (algebraMap (AA p) (BB p)) := by
  have := hausdorffA p
  intro x y h
  rw [algebraMap_eq_of, algebraMap_eq_of] at h
  exact AdicCompletion.of_injective (II p) (AA p) h

theorem jacB (y : BB p) : IsUnit (1 + algebraMap (AA p) (BB p) (p : AA p) * y) := by
  have := AdicCompletion.isAdicComplete_self (II p) (fgI p)
  have hmem : algebraMap (AA p) (BB p) (p : AA p) ∈ (II p).map (algebraMap (AA p) (BB p)) :=
    Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)
  have h := Ideal.mem_jacobson_bot.mp (IsAdicComplete.le_jacobson_bot _ hmem) y
  rwa [add_comm] at h

theorem pow_smul_mem_ker (n : ℕ) (y : BB p) :
    algebraMap (AA p) (BB p) (p : AA p) ^ n * y ∈
      LinearMap.ker (AdicCompletion.eval (II p) (AA p) n) := by
  rw [← AdicCompletion.pow_smul_top_eq_ker_eval (fgI p), ← map_pow, ← Algebra.smul_def]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n)
    Submodule.mem_top

theorem denseB (b : BB p) (M : ℕ) : ∃ (a : AA p) (y : BB p),
    b = algebraMap (AA p) (BB p) a + algebraMap (AA p) (BB p) (p : AA p) ^ M * y := by
  obtain ⟨a, ha⟩ := Submodule.mkQ_surjective _ (AdicCompletion.eval (II p) (AA p) M b)
  have hker : b - AdicCompletion.of (II p) (AA p) a ∈
      LinearMap.ker (AdicCompletion.eval (II p) (AA p) M) := by
    rw [LinearMap.mem_ker, map_sub, AdicCompletion.eval_of, ha, sub_self]
  rw [← AdicCompletion.pow_smul_top_eq_ker_eval (fgI p), Ideal.span_singleton_pow,
    Submodule.ideal_span_singleton_smul] at hker
  obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hker
  refine ⟨a, y, ?_⟩
  rw [Algebra.smul_def, map_pow] at hy
  rw [algebraMap_eq_of, hy]
  ring

theorem key (b : BB p) (hb : b ≠ 0) :
    ∃ (a t : AA p) (n : ℕ) (u : (BB p)ˣ), a * t = (p : AA p) ^ n ∧
      b = algebraMap (AA p) (BB p) a * u := by
  have hex : ∃ n, AdicCompletion.eval (II p) (AA p) n b ≠ 0 := by
    by_contra hall
    apply hb
    apply AdicCompletion.ext
    intro n
    have h1 : AdicCompletion.eval (II p) (AA p) n b = 0 := by
      by_contra h2
      exact hall ⟨n, h2⟩
    exact h1
  obtain ⟨n, hn⟩ := hex
  obtain ⟨a, y, hay⟩ := denseB p b n
  have hnot : ¬ ∃ a' : AA p, a = (p : AA p) ^ n * a' := by
    rintro ⟨a', ha'⟩
    apply hn
    have h1 : b = algebraMap (AA p) (BB p) (p : AA p) ^ n *
        (algebraMap (AA p) (BB p) a' + y) := by
      rw [hay, ha', map_mul, map_pow]; ring
    rw [h1]
    exact pow_smul_mem_ker p n _
  have hpn : ((p : AA p) ^ n) ≠ 0 := pow_ne_zero n (p_ne_zero p)
  rcases dichotomy p a ((p : AA p) ^ n) hpn with h1 | ⟨t, ht, htn⟩
  · exact absurd h1 hnot
  · obtain ⟨N, s, hs⟩ := pow_dvd_of_norm_lt_one p t htn
    have hu : IsUnit (1 + algebraMap (AA p) (BB p) t * y) := by
      refine unit_of_pow (algebraMap (AA p) (BB p) (p : AA p)) (jacB p) _ N
        (algebraMap (AA p) (BB p) s * y ^ N) ?_
      rw [mul_pow, ← map_pow, hs, map_mul]; ring
    obtain ⟨u, hu'⟩ := hu
    refine ⟨a, t, n, u, ht.symm, ?_⟩
    have hϖn : algebraMap (AA p) (BB p) (p : AA p) ^ n =
        algebraMap (AA p) (BB p) a * algebraMap (AA p) (BB p) t := by
      rw [← map_pow, ht, map_mul]
    rw [hu', hay, hϖn]; ring

theorem divB (b : BB p) (hb : b ≠ 0) :
    ∃ (c : ℕ) (d : BB p), b * d = algebraMap (AA p) (BB p) (p : AA p) ^ c := by
  obtain ⟨a, t, n, u, hat, hbu⟩ := key p b hb
  refine ⟨n, algebraMap (AA p) (BB p) t * ↑u⁻¹, ?_⟩
  rw [hbu, ← map_pow, ← hat, map_mul]
  have h := u.mul_inv
  linear_combination (algebraMap (AA p) (BB p) a * algebraMap (AA p) (BB p) t) * h

theorem domainB : IsDomain (BB p) := by
  have hnt : Nontrivial (BB p) := ⟨⟨0, 1, fun h => by
    have h' : algebraMap (AA p) (BB p) 0 = algebraMap (AA p) (BB p) 1 := by
      rw [map_zero, map_one]; exact h
    exact zero_ne_one (injB p h')⟩⟩
  have hnzd : NoZeroDivisors (BB p) := ⟨fun {b b'} h => by
    by_contra hne
    rw [not_or] at hne
    obtain ⟨a, t, n, u, hat, hbu⟩ := key p b hne.1
    obtain ⟨a', t', n', u', hat', hbu'⟩ := key p b' hne.2
    have h1 : algebraMap (AA p) (BB p) (a * a') * ((u : BB p) * (u' : BB p)) = 0 := by
      rw [map_mul, ← h, hbu, hbu']; ring
    have hu : IsUnit ((u : BB p) * (u' : BB p)) := u.isUnit.mul u'.isUnit
    have h2 : algebraMap (AA p) (BB p) (a * a') = 0 := hu.mul_left_eq_zero.mp h1
    have h3 : a * a' = 0 := injB p (by rw [h2, map_zero])
    have h4 : (a * t) * (a' * t') = 0 := by
      calc (a * t) * (a' * t') = (a * a') * (t * t') := by ring
        _ = 0 := by rw [h3, zero_mul]
    rw [hat, hat', ← pow_add] at h4
    exact pow_ne_zero _ (p_ne_zero p) h4⟩
  exact NoZeroDivisors.to_isDomain _

theorem satB : Sat (⊥ : Subalgebra (AA p) (BB p)) := by
  have := domainB p
  intro x hx y hy hy0 z hxyz
  obtain ⟨ax, rfl⟩ := Algebra.mem_bot.mp hx
  obtain ⟨ay, rfl⟩ := Algebra.mem_bot.mp hy
  have hay0 : ay ≠ 0 := by rintro rfl; exact hy0 (map_zero _)
  rcases dichotomy p ax ay hay0 with ⟨t, ht⟩ | ⟨t, ht, htn⟩
  · rw [ht, map_mul] at hxyz
    have h1 := mul_left_cancel₀ hy0 hxyz
    rw [← h1]
    exact Subalgebra.algebraMap_mem _ t
  · exfalso
    have hax0 : algebraMap (AA p) (BB p) ax ≠ 0 := by
      intro h0; apply hy0; rw [ht, map_mul, h0, zero_mul]
    have h1 : algebraMap (AA p) (BB p) t * z = 1 := by
      rw [ht, map_mul] at hxyz
      have h2 : algebraMap (AA p) (BB p) ax * 1 =
          algebraMap (AA p) (BB p) ax * (algebraMap (AA p) (BB p) t * z) := by
        rw [mul_one, ← mul_assoc]; exact hxyz
      exact (mul_left_cancel₀ hax0 h2).symm
    obtain ⟨N, s, hs⟩ := pow_dvd_of_norm_lt_one p t htn
    have h3 : algebraMap (AA p) (BB p) (p : AA p) * (algebraMap (AA p) (BB p) s * z ^ N) = 1 := by
      have h5 : (algebraMap (AA p) (BB p) t * z) ^ N = 1 := by rw [h1, one_pow]
      rw [mul_pow, ← map_pow, hs, map_mul] at h5
      rw [← h5]; ring
    have h4 := jacB p (-(algebraMap (AA p) (BB p) s * z ^ N))
    rw [mul_neg, h3] at h4
    simp at h4

theorem charZeroA : CharZero (AA p) := (algebraMap (AA p) (AlgebraicClosure ℚ_[p])).charZero

theorem charZeroB : CharZero (BB p) := by
  have := charZeroA p
  exact charZero_of_injective_algebraMap (injB p)

theorem setupB : Setup (p : AA p) (algebraMap (AA p) (BB p) (p : AA p)) where
  eq := rfl
  inj := injB p
  ne := by
    intro h
    exact p_ne_zero p (injB p (by rw [h, map_zero]))
  jac := jacB p
  div := divB p
  dense := denseB p
  sat := satB p

end Concrete

end Mo106928

end Concrete1

theorem OMA.solution : type_of% @OMA.S_mo_106928.main := by
  intro p hp
  have hfact : Fact (Nat.Prime p) := ⟨hp⟩
  have hdom := Mo106928.domainB p
  have hchar := Mo106928.charZeroB p
  obtain ⟨hne, hdir, hcov⟩ := Mo106928.smooth_family (Mo106928.setupB p)
  exact Mo106928.packaging _ hne hdir hcov (fun S hS => hS)

import FormalConjectures.Wikipedia.EllipticCurveRank

/-! A doubling criterion for exceptional rank. We split off rational finite generation (the Mordell–Weil input) and compute the exact index, including the torsion factor. For a short curve the latter is one plus the rational cubic root count. The three remaining tests are separate descent problems. -/

-- Reduction EllipticCurveRank.RatEllipticCurve.finite_twentyone_lt_finrank.R3 of Some conjectures about ranks of elliptic curves over ℚ — finite twentyone lt finrank
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_finite_twentyone_lt_finrank_R3

open Module AddSubgroup EllipticCurveRank WeierstrassCurve

lemma rank_fst (F T : Type) [AddCommGroup F] [AddCommGroup T] [Finite T] :
    finrank ℤ (F × T) = finrank ℤ F := by
  let f := LinearMap.fst ℤ F T
  have hk : LinearMap.ker f ≤ Submodule.torsion ℤ (F × T) := by
    rintro ⟨x,y⟩ hx
    change x = 0 at hx
    subst x
    refine ⟨⟨(Nat.card T : ℤ),mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast (Nat.card_pos (α:=T)).ne')⟩,?_⟩
    change (Nat.card T : ℤ) • ((0:F),y) = 0
    simp [Prod.smul_mk]
  have hf : Function.Surjective f := fun x => ⟨(x,0),rfl⟩
  exact (finrank_quotient_eq_of_le_torsion hk).symm.trans (f.quotKerEquivOfSurjective hf).finrank_eq

lemma on_prod (F T : Type) [AddCommGroup F] [AddCommGroup T]
    [Free ℤ F] [Module.Finite ℤ F] [Finite T] (m : ℕ) (hm : m ≠ 0) :
    let a := nsmulAddMonoidHom (α := F × T) m
    a.range.index = m ^ finrank ℤ (F × T) * Nat.card a.ker ∧ 0 < Nat.card a.ker := by
  intro a
  let b := nsmulAddMonoidHom (α:=F) m
  let c := nsmulAddMonoidHom (α:=T) m
  have hr : a.range = b.range.prod c.range := by
    ext ⟨x,y⟩
    rw [mem_prod,AddMonoidHom.mem_range,AddMonoidHom.mem_range,AddMonoidHom.mem_range]
    constructor
    · rintro ⟨⟨u,v⟩,eq⟩
      exact ⟨⟨u,congrArg Prod.fst eq⟩,⟨v,congrArg Prod.snd eq⟩⟩
    · rintro ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩
      exact ⟨(u,v),rfl⟩
  have he : a.ker = b.ker.prod c.ker := by
    ext ⟨x,y⟩
    exact Prod.mk.injEq _ _ _ _ |>.to_iff
  have hc : Nat.card a.ker = Nat.card c.ker := by
    rw [he,Nat.card_congr (prodEquiv b.ker c.ker).toEquiv,Nat.card_prod,
      b.ker_eq_bot (nsmulAddMonoidHom_injective_of_isTorsionFree hm),card_bot,one_mul]
  rw [hc,hr,index_prod,rank_fst,index_range_nsmul,index_range (f:=c)]
  exact ⟨rfl,Nat.card_pos⟩

lemma mult_index (M : Type) [AddCommGroup M] [Module.Finite ℤ M] (m : ℕ) (hm : m ≠ 0) :
    let f := nsmulAddMonoidHom (α:=M) m
    f.range.index = m ^ finrank ℤ M * Nat.card f.ker ∧ 0 < Nat.card f.ker := by
  classical
  intro f
  have : AddGroup.FG M := Module.Finite.iff_addGroup_fg.mp inferInstance
  obtain ⟨n,ι,hι,p,hp,e,⟨u⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod M
  let F := Fin n →₀ ℤ
  let T := DirectSum ι fun i => ZMod (p i ^ e i)
  have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have : Finite T := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  let a := nsmulAddMonoidHom (α:=F × T) m
  have he : f.ker.map u.toAddMonoidHom = a.ker := by
    ext z
    obtain ⟨x,rfl⟩ := u.surjective z
    rw [AddSubgroup.mem_map_equiv]
    simp [f,a,← map_nsmul]
  have hcard : Nat.card f.ker = Nat.card a.ker := by
    rw [← he,card_map_of_injective u.injective]
  rw [hcard,u.toIntLinearEquiv.finrank_eq,← index_map_equiv f.range u]
  dsimp only [f]
  rw [AddEquiv.map_range_nsmulAddMonoidHom]
  exact on_prod F T m hm

lemma card_ker_roots (E : RatEllipticCurve) (s : Finset ℚ)
    (hs : ∀ x : ℚ, x ∈ s ↔ x^3+E.A*x+E.B=0) :
    Nat.card (nsmulAddMonoidHom (α:=E.toWeierstrass.Point) 2).ker = s.card+1 := by
  classical
  let W := E.toWeierstrass
  have root (x : ℚ) : W.Nonsingular x 0 ↔ x ∈ s := by
    rw [← W.equation_iff_nonsingular,W.equation_iff,hs]
    simp [W,RatEllipticCurve.toWeierstrass,eq_comm]
  let u (x : ↥s) : W.Point := .some x 0 ((root x).mpr x.property)
  have ui : Function.Injective u := by
    intro x y he
    exact Subtype.ext (Affine.Point.some.inj he).1
  let K := (nsmulAddMonoidHom (α:=W.Point) 2).ker
  let F := insert (0:W.Point) (s.attach.image u)
  have he : (K : Set W.Point) = (F : Set W.Point) := by
    ext P
    change (2:ℕ) • P = 0 ↔ P ∈ F
    rw [two_nsmul,← eq_neg_iff_add_eq_zero]
    constructor
    · intro h
      cases P with
      | zero => exact Finset.mem_insert_self _ _
      | some x y hy =>
        rw [Affine.Point.neg_some,Affine.Point.some.injEq] at h
        have h' := h.2
        simp [W,RatEllipticCurve.toWeierstrass,Affine.negY] at h'
        have : y = 0 := by linarith
        subst y
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨⟨x,(root x).mp hy⟩,Finset.mem_attach _ _,rfl⟩)
    · intro h
      rcases Finset.mem_insert.mp h with rfl|h
      · simp
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
      rw [eq_neg_iff_add_eq_zero]
      exact Affine.Point.add_self_of_Y_eq (by simp [W,RatEllipticCurve.toWeierstrass,Affine.negY])
  have hz : (0:W.Point) ∉ s.attach.image u := by
    intro h
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp h
    cases hx
  change (K : Set W.Point).ncard = _
  rw [he,Set.ncard_coe_finset,Finset.card_insert_of_notMem hz,Finset.card_image_of_injective _ ui,
    Finset.card_attach]

lemma roots_cases {A B : ℚ} (hd : 4*A^3+27*B^2 ≠ 0) :
    ∃ s : Finset ℚ, (∀ x, x ∈ s ↔ x^3+A*x+B=0) ∧
      (s.card = 0 ∨ s.card = 1 ∨ s.card = 3) := by
  by_cases h : ∃ x, x^3+A*x+B=0
  swap
  · push Not at h
    exact ⟨∅,by simp [h],by simp⟩
  obtain ⟨x,hx⟩ := h
  by_cases h' : ∃ y, y^3+A*y+B=0 ∧ y ≠ x
  swap
  · exact ⟨{x},fun y => by
      rw [Finset.mem_singleton]
      exact ⟨fun e => e.symm ▸ hx,fun hy => by_contra fun ne => h' ⟨y,hy,ne⟩⟩,by simp⟩
  obtain ⟨y,hy,hn⟩ := h'
  have ha : A = -(x^2+x*y+y^2) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination hy - hx
  have hb : B = x*y*(x+y) := by rw [ha] at hx;linarith
  rw [ha,hb] at hd
  have h1 : x ≠ -x-y := by
    intro h
    have he : y = -2*x := by linarith
    rw [he] at hd
    apply hd
    ring
  have h2 : y ≠ -x-y := by
    intro h
    have he : x = -2*y := by linarith
    rw [he] at hd
    apply hd
    ring
  refine ⟨{x,y,-x-y},?_,Or.inr (Or.inr (by simp [hn.symm,h1,h2]))⟩
  intro z
  rw [ha,hb,show z^3+-(x^2+x*y+y^2)*z+x*y*(x+y) = (z-x)*((z-y)*(z-(-x-y))) by ring]
  simp only [Finset.mem_insert,Finset.mem_singleton,mul_eq_zero,sub_eq_zero]

lemma threshold (E : RatEllipticCurve) [Module.Finite ℤ E.toWeierstrass.Point]
    (s : Finset ℚ) (hs : ∀ x : ℚ, x ∈ s ↔ x^3+E.A*x+E.B=0)
    (a : ℕ) (ha : s.card+1 = 2^a) :
    21 < E.rank ↔ 2^(22+a) ≤ (nsmulAddMonoidHom (α:=E.toWeierstrass.Point) 2).range.index := by
  rw [(mult_index E.toWeierstrass.Point 2 (by decide)).1,card_ker_roots E s hs,ha,← pow_add,
    Nat.pow_le_pow_iff_right (show 1 < 2 by decide)]
  unfold RatEllipticCurve.rank
  omega

def H1 : Prop := ∀ E : RatEllipticCurve, Module.Finite ℤ E.toWeierstrass.Point

def H2 : Prop :=
  {E : RatEllipticCurve | (∃ s : Finset ℚ, (∀ x, x ∈ s ↔ x^3+E.A*x+E.B=0) ∧ s.card = 0) ∧
    2^22 ≤ (nsmulAddMonoidHom (α:=E.toWeierstrass.Point) 2).range.index}.Finite

def H3 : Prop :=
  {E : RatEllipticCurve | (∃ s : Finset ℚ, (∀ x, x ∈ s ↔ x^3+E.A*x+E.B=0) ∧ s.card = 1) ∧
    2^23 ≤ (nsmulAddMonoidHom (α:=E.toWeierstrass.Point) 2).range.index}.Finite

def H4 : Prop :=
  {E : RatEllipticCurve | (∃ s : Finset ℚ, (∀ x, x ∈ s ↔ x^3+E.A*x+E.B=0) ∧ s.card = 3) ∧
    2^24 ≤ (nsmulAddMonoidHom (α:=E.toWeierstrass.Point) 2).range.index}.Finite

theorem main : H1 → H2 → H3 → H4 → type_of% @EllipticCurveRank.RatEllipticCurve.finite_twentyone_lt_finrank := by
  intro mw h2 h3 h4
  unfold H2 at h2
  unfold H3 at h3
  unfold H4 at h4
  refine (h2.union (h3.union h4)).subset ?_
  intro E h
  have : Module.Finite ℤ E.toWeierstrass.Point := mw E
  obtain ⟨s,hs,c⟩ := roots_cases (A:=E.A) (B:=E.B) (by exact_mod_cast E.Δ_ne_zero)
  rcases c with h0|h1|h3
  · exact Or.inl ⟨⟨s,hs,h0⟩,(threshold E s hs 0 (by rw [h0];decide)).mp h⟩
  · exact Or.inr (Or.inl ⟨⟨s,hs,h1⟩,(threshold E s hs 1 (by rw [h1];decide)).mp h⟩)
  · exact Or.inr (Or.inr ⟨⟨s,hs,h3⟩,(threshold E s hs 2 (by rw [h3];decide)).mp h⟩)
end OMA.R_EllipticCurveRank_RatEllipticCurve_finite_twentyone_lt_finrank_R3

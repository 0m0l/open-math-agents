import OMAStatements.S_mo_350950

open OMA.S_mo_350950
open LinearMap Function Submodule

namespace OMA.P_mo_350950

variable {K U V W : Type} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

lemma finite_middle (f : U →ₗ[K] V) (g : V →ₗ[K] W)
    (h : Exact f g) [FiniteDimensional K U] [FiniteDimensional K W] :
    FiniteDimensional K V := by
  apply Module.Finite.of_exact (g := g.rangeRestrict) (f := f)
  · rw [LinearMap.exact_iff, ker_rangeRestrict]
    exact h.linearMap_ker_eq
  · exact g.surjective_rangeRestrict

lemma snake_index (a : U →ₗ[K] V) (b : V →ₗ[K] W)
    (A : U →ₗ[K] U) (B : V →ₗ[K] V) (C : W →ₗ[K] W)
    (ha : Injective a) (hb : Surjective b) (he : Exact a b)
    (hL : B ∘ₗ a = a ∘ₗ A) (hR : C ∘ₗ b = b ∘ₗ B)
    (h : (IsFredholm A ∧ IsFredholm B) ∨ (IsFredholm A ∧ IsFredholm C) ∨
      (IsFredholm B ∧ IsFredholm C)) :
    IsFredholm A ∧ IsFredholm B ∧ IsFredholm C ∧ B.index = A.index + C.index := by
  have l (x) : B (a x) = a (A x) := DFunLike.congr_fun hL x
  have r (x) : C (b x) = b (B x) := DFunLike.congr_fun hR x
  let f : A.ker →ₗ[K] B.ker := a.restrict (by
    intro x hx
    rw [mem_ker, l, mem_ker.mp hx, map_zero])
  let g : B.ker →ₗ[K] C.ker := b.restrict (by
    intro x hx
    rw [mem_ker, r, mem_ker.mp hx, map_zero])
  let d := SnakeLemma.δ' A B C a b he a b he hL.symm hR.symm
    C.ker.subtype (exact_subtype_ker_map C) A.range.mkQ (exact_map_mkQ_range A) hb ha
  let p := A.range.mapQ B.range a (by
    rintro x ⟨y, rfl⟩
    exact ⟨a y, l y⟩)
  let q := B.range.mapQ C.range b (by
    rintro x ⟨y, rfl⟩
    exact ⟨b y, r y⟩)
  have hf : Injective f := by
    intro x y e
    exact Subtype.ext (ha (congrArg Subtype.val e))
  have efg : Exact f g := by
    intro x
    constructor
    · intro hx
      have hx' : b x.val = 0 := congrArg Subtype.val hx
      obtain ⟨y, hy⟩ := (he x.val).mp hx'
      have hy' : A y = 0 := ha (by rw [← l, hy, mem_ker.mp x.property, map_zero])
      exact ⟨⟨y, mem_ker.mpr hy'⟩, Subtype.ext hy⟩
    · rintro ⟨y, rfl⟩
      apply Subtype.ext
      exact he.apply_apply_eq_zero y.val
  have egd : Exact g d := by
    exact SnakeLemma.exact_δ'_right A B C a b he a b he hL.symm hR.symm
      B.ker.subtype (exact_subtype_ker_map B) C.ker.subtype (exact_subtype_ker_map C)
      A.range.mkQ (exact_map_mkQ_range A) hb ha g rfl (Subtype.val_injective)
  have edp : Exact d p := by
    exact SnakeLemma.exact_δ'_left A B C a b he a b he hL.symm hR.symm
      C.ker.subtype (exact_subtype_ker_map C) A.range.mkQ (exact_map_mkQ_range A)
      B.range.mkQ (exact_map_mkQ_range B) hb ha p rfl (mkQ_surjective _)
  have epq : Exact p q := by
    intro z
    obtain ⟨y, rfl⟩ := mkQ_surjective B.range z
    change C.range.mkQ (b y) = 0 ↔ B.range.mkQ y ∈ Set.range p
    constructor
    · intro hy
      have hm : b y ∈ C.range := (exact_map_mkQ_range C _).mp hy
      obtain ⟨t, ht⟩ := hm
      obtain ⟨w, rfl⟩ := hb t
      have hz : b (y - B w) = 0 := by rw [map_sub, ← r, ht, sub_self]
      obtain ⟨x, hx⟩ := (he _).mp hz
      refine ⟨A.range.mkQ x, ?_⟩
      change B.range.mkQ (a x) = B.range.mkQ y
      rw [hx, map_sub, (exact_map_mkQ_range B).apply_apply_eq_zero, sub_zero]
    · rintro ⟨v, hv⟩
      obtain ⟨x, rfl⟩ := mkQ_surjective A.range v
      change B.range.mkQ (a x) = B.range.mkQ y at hv
      have eq := congrArg q hv
      change C.range.mkQ (b (a x)) = C.range.mkQ (b y) at eq
      rw [he.apply_apply_eq_zero, map_zero] at eq
      exact eq.symm
  have hq : Surjective q := by
    intro z
    obtain ⟨w, rfl⟩ := mkQ_surjective C.range z
    obtain ⟨v, rfl⟩ := hb w
    exact ⟨B.range.mkQ v, rfl⟩
  have allfin : IsFredholm A ∧ IsFredholm B ∧ IsFredholm C := by
    rcases h with ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ | ⟨⟨h1,h2⟩,⟨h5,h6⟩⟩ | ⟨⟨h3,h4⟩,⟨h5,h6⟩⟩
    · exact ⟨⟨h1,h2⟩,⟨h3,h4⟩, finite_middle g d egd, Module.Finite.of_surjective q hq⟩
    · exact ⟨⟨h1,h2⟩,⟨finite_middle f g efg, finite_middle p q epq⟩,⟨h5,h6⟩⟩
    · exact ⟨⟨FiniteDimensional.of_injective f hf, finite_middle d p edp⟩,⟨h3,h4⟩,⟨h5,h6⟩⟩
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩,⟨h5,h6⟩⟩ := allfin
  refine ⟨⟨h1,h2⟩,⟨h3,h4⟩,⟨h5,h6⟩, ?_⟩
  have e := Module.sum_neg_one_pow_finrank_eq_zero_of_exact_six f g d p q hf efg egd edp epq hq
  simp only [index_eq_finrank_sub]
  omega

end OMA.P_mo_350950

theorem OMA.solution : type_of% @OMA.S_mo_350950.main := by
  constructor
  · intro K U V _ _ _ _ _ a A B ha hL
    have hp : a.range ≤ a.range.comap B := by
      rintro x ⟨y, rfl⟩
      exact ⟨A y, (DFunLike.congr_fun hL y).symm⟩
    let C := a.range.mapQ a.range B hp
    have hR : C ∘ₗ a.range.mkQ = a.range.mkQ ∘ₗ B := Submodule.mapQ_mkQ _ _ _
    refine ⟨C, hR, ?_⟩
    exact OMA.P_mo_350950.snake_index a a.range.mkQ A B C ha (mkQ_surjective _) (exact_map_mkQ_range a) hL hR
  · intro K U W _ _ _ _ _ A B hL
    let a := inl K U W
    let b := LinearMap.snd K U W
    let C := b ∘ₗ B ∘ₗ inr K U W
    have hR : C ∘ₗ b = b ∘ₗ B := by
      apply LinearMap.ext
      rintro ⟨x,y⟩
      have e : B (x, 0) = (A x, 0) := DFunLike.congr_fun hL x
      change (B (0,y)).2 = (B (x,y)).2
      have ee : (x,y) = (x,0) + (0,y) := by simp
      conv_rhs => rw [ee, map_add, e]
      simp
    exact OMA.P_mo_350950.snake_index a b A B C LinearMap.inl_injective LinearMap.snd_surjective
      Function.Exact.inl_snd hL hR

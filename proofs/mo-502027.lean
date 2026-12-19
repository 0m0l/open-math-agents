import OMAStatements.S_mo_502027

namespace OMA.S_mo_502027

universe u v w z

variable {K : Type u} [Field K] {V : Type v} {Q : V → V → Type w}
variable {X Y Z : Rep (K := K) Q}

private theorem hom_ext {f g : Hom X Y} (h : ∀ i x, f.app i x = g.app i x) : f = g := by
  have he : f.app = g.app := funext fun i => LinearMap.ext (h i)
  cases f
  cases g
  cases he
  rfl

private theorem at_eq {f g : Hom X Y} (h : f = g) (i : V) (x : X.space i) :
    f.app i x = g.app i x := congrArg (fun m : Hom X Y => m.app i x) h

private theorem comp_assoc {W : Rep (K := K) Q} (h : Hom Z W) (g : Hom Y Z) (f : Hom X Y) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

private theorem id_comp (f : Hom X Y) : (Hom.id Y).comp f = f := hom_ext fun _ _ => rfl

private theorem comp_id (f : Hom X Y) : f.comp (Hom.id X) = f := hom_ext fun _ _ => rfl

private theorem comp_zero (f : Hom Y Z) : f.comp (Hom.zero X Y) = Hom.zero X Z := by
  apply hom_ext
  intro i x
  exact map_zero (f.app i)

private theorem zero_comp (f : Hom X Y) : (Hom.zero Y Z).comp f = Hom.zero X Z :=
  hom_ext fun _ _ => rfl

private theorem iso_symm : Isomorphic X Y → Isomorphic Y X := by
  rintro ⟨f, g, h, k⟩
  exact ⟨g, f, k, h⟩

private theorem iso_trans : Isomorphic X Y → Isomorphic Y Z → Isomorphic X Z := by
  rintro ⟨f, g, h, k⟩ ⟨a, b, l, m⟩
  refine ⟨a.comp f, g.comp b, ?_, ?_⟩
  · calc
      _ = g.comp ((b.comp a).comp f) := rfl
      _ = _ := by rw [l, id_comp, h]
  · calc
      _ = a.comp ((f.comp g).comp b) := rfl
      _ = _ := by rw [k, id_comp, m]

variable (A : BoundQuiver (K := K) Q)

private theorem projective_iso (h : Isomorphic X Y) (hy : IsProjective A.valid Y) :
    IsProjective A.valid X := by
  obtain ⟨f, g, hgf, _⟩ := h
  intro U W hU hW e he k
  obtain ⟨l, hl⟩ := hy hU hW e he (k.comp g)
  refine ⟨l.comp f, ?_⟩
  rw [← comp_assoc, hl, comp_assoc, hgf, comp_id]

private theorem factor_comp {f : Hom X Y} (h : Factors A f) (g : Hom Y Z) :
    Factors A (g.comp f) := by
  obtain ⟨P, hP, hp, a, b, rfl⟩ := h
  exact ⟨P, hP, hp, a, g.comp b, comp_assoc g b a⟩

private theorem zero_factors (i : V) : Factors A (Hom.zero X Y) :=
  ⟨A.cover i, A.coverValid i, A.coverProjective i,
    Hom.zero _ _, Hom.zero _ _, zero_comp _⟩

private theorem scalar_multiple {i : V} {u : (A.simple i).space i} (hu : u ≠ 0)
    (v : (A.simple i).space i) :
    ∃ a : K, a • u = v := by
  have hcoord : A.coordinate i u ≠ 0 := by
    intro h
    apply hu
    exact (A.coordinate i).injective (h.trans (map_zero (A.coordinate i)).symm)
  refine ⟨A.coordinate i v / A.coordinate i u, (A.coordinate i).injective ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hcoord]

private theorem simple_nonzero (i : V) : Nonzero (A.simple i) := by
  refine ⟨i, (A.coordinate i).symm 1, ?_⟩
  intro h
  exact one_ne_zero ((A.coordinate i).symm.injective (h.trans (map_zero _).symm))

private theorem simple_indecomp (i : V) : Indecomp (A.simple i) := by
  refine ⟨simple_nonzero A i, ?_⟩
  intro Y f g h ⟨j, y, hy⟩
  have hgy : g.app j y ≠ 0 := by
    intro hz
    apply hy
    have hh := at_eq h j y
    change f.app j (g.app j y) = y at hh
    simpa [hz] using hh.symm
  have hji : j = i := by
    by_contra hn
    exact hgy (A.away hn _)
  subst j
  apply hom_ext
  intro k x
  by_cases hk : k = i
  · subst k
    obtain ⟨a, rfl⟩ := scalar_multiple A hgy x
    have hh := at_eq h i y
    change f.app i (g.app i y) = y at hh
    change g.app i (f.app i (a • g.app i y)) = a • g.app i y
    rw [map_smul, hh, map_smul]
  · rw [A.away hk x]
    simp [Hom.comp, Hom.id]

private theorem into_simple_epi {i : V} {f : Hom X (A.simple i)}
    (hf : f ≠ Hom.zero _ _) : Epi f := by
  classical
  have hw : ∃ x, f.app i x ≠ 0 := by
    by_contra! hn
    apply hf
    apply hom_ext
    intro j z
    change f.app j z = 0
    by_cases hj : j = i
    · subst j
      exact hn z
    · exact A.away hj _
  obtain ⟨x, hx⟩ := hw
  intro j y
  by_cases hj : j = i
  · subst j
    obtain ⟨a, ha⟩ := scalar_multiple A hx y
    exact ⟨a • x, (map_smul _ _ _).trans ha⟩
  · exact ⟨0, (map_zero _).trans (A.away hj y).symm⟩

private theorem nonfactor_into_simple {i : V} (hX : A.valid X) (hind : Indecomp X)
    (hnp : ¬ IsProjective A.valid X) {f : Hom X (A.simple i)}
    (hf : f ≠ Hom.zero _ _) : ¬ Factors A f := by
  rintro ⟨P, hP, hproj, a, b, hb⟩
  obtain ⟨l, hl⟩ := hproj (A.coverValid i) (A.simpleValid i) (A.augment i)
    (A.augmentEpi i) b
  have hcomp : (A.augment i).comp (l.comp a) = f := by
    rw [← comp_assoc, hl, hb]
  have he : Epi (l.comp a) := A.coverEssential _ (hcomp.symm ▸ into_simple_epi A hf)
  obtain ⟨s, hs⟩ := A.coverProjective i hX (A.coverValid i) (l.comp a) he (Hom.id _)
  have hcov : Nonzero (A.cover i) := by
    obtain ⟨j, y, hy⟩ := simple_nonzero A i
    obtain ⟨x, hx⟩ := A.augmentEpi i j y
    refine ⟨j, x, ?_⟩
    rintro rfl
    exact hy (hx.symm.trans (map_zero _))
  exact hnp (projective_iso A ⟨l.comp a, s, hind.2 _ _ hs hcov, hs⟩ (A.coverProjective i))

private theorem no_hom_between_simples {i j : V} (hij : i ≠ j)
    (f : Hom (A.simple i) (A.simple j)) : f = Hom.zero _ _ := by
  apply hom_ext
  intro k x
  change f.app k x = 0
  by_cases hk : k = j
  · subst k
    rw [A.away (Ne.symm hij) x, map_zero]
  · exact A.away hk _

private def lowerZero (X : Rep (K := K) Q) (i : V) : Prop :=
  ∀ j, A.rank j < A.rank i → ∀ x : X.space j, x = 0

private noncomputable def projection {i : V} (h : lowerZero A X i)
    (p : X.space i →ₗ[K] (A.simple i).space i) : Hom X (A.simple i) where
  app j := by
    classical
    exact if e : i = j then e ▸ p else 0
  comm {j k} a x := by
    classical
    by_cases hk : k = i
    · subst k
      have hj := A.increasing a
      have hji : j ≠ i := fun e => by subst j; exact (lt_irrefl _ hj)
      simp [h j hj x, hji.symm]
    · exact (A.away hk _).trans (A.away hk _).symm

private theorem projection_at {i : V} (h : lowerZero A X i)
    (p : X.space i →ₗ[K] (A.simple i).space i) :
    (projection A h p).app i = p := by
  classical
  simp [projection]

private theorem functional {i : V} {x : X.space i} (hx : x ≠ 0) :
    ∃ p : X.space i →ₗ[K] (A.simple i).space i, p x = (A.coordinate i).symm 1 := by
  have h : ∃ f : X.space i →ₗ[K] K, f x = 1 := by
    exact Module.Projective.exists_dual_eq_one K hx
  obtain ⟨f, hf⟩ := h
  exact ⟨(A.coordinate i).symm.toLinearMap.comp f, congrArg (A.coordinate i).symm hf⟩

private theorem support_below {i : V} (hX : Indecomp X)
    (hn : ¬ Isomorphic X (A.simple i)) {inc : Hom (A.simple i) X}
    (hinc : inc ≠ Hom.zero _ _) :
    ∃ (j : V) (v : X.space j), v ≠ 0 ∧ A.rank j < A.rank i := by
  classical
  by_contra! h
  have hlow : lowerZero A X i := fun j hj x => by
    by_contra hx
    exact (not_lt_of_ge (h j x hx)) hj
  let u := (A.coordinate i).symm 1
  have hxu : inc.app i u ≠ 0 := by
    intro hz
    apply hinc
    apply hom_ext
    intro j x
    change inc.app j x = 0
    by_cases hj : j = i
    · subst j
      have hu : u ≠ 0 := by
        intro hzero
        change (A.coordinate i).symm 1 = 0 at hzero
        exact one_ne_zero ((A.coordinate i).symm.injective
          (hzero.trans (map_zero _).symm))
      obtain ⟨c, rfl⟩ := scalar_multiple A hu x
      rw [map_smul, hz, smul_zero]
    · rw [A.away hj x, map_zero]
  obtain ⟨p, hp⟩ := functional A hxu
  let re := projection A hlow p
  have hr : re.comp inc = Hom.id _ := by
    apply hom_ext
    intro j x
    by_cases hj : j = i
    · subst j
      have hu : u ≠ 0 := by
        intro hzero
        apply hxu
        rw [hzero, map_zero]
      obtain ⟨c, rfl⟩ := scalar_multiple A hu x
      change re.app i (inc.app i (c • u)) = c • u
      rw [map_smul, map_smul, show re.app i = p from projection_at A hlow p, hp]
    · exact (A.away hj _).trans (A.away hj _).symm
  exact hn ⟨re, inc, hX.2 _ _ hr (simple_nonzero A i), hr⟩

private theorem minimum_support (h : Nonzero X) :
    ∃ (i : V) (x : X.space i), x ≠ 0 ∧ lowerZero A X i := by
  classical
  let P (n : ℕ) := ∃ (i : V) (x : X.space i), x ≠ 0 ∧ A.rank i = n
  have hP : ∃ n, P n := by
    obtain ⟨i, x, hx⟩ := h
    exact ⟨A.rank i, i, x, hx, rfl⟩
  obtain ⟨i, x, hx, hi⟩ := Nat.find_spec hP
  refine ⟨i, x, hx, ?_⟩
  intro j hj y
  by_contra hy
  have hmin := Nat.find_min' hP (show P (A.rank j) from ⟨j, y, hy, rfl⟩)
  omega

variable {I : Type z} (M : Representatives A I)

private theorem independent :
    ∀ ⦃x y⦄, x ∈ SimpleVertices A M → y ∈ SimpleVertices A M → ¬ Edge A M x y := by
  rintro x y ⟨i, hX⟩ ⟨j, hY⟩ ⟨hxy, f, hf⟩
  have hij : i ≠ j := by
    rintro rfl
    exact hxy (M.distinct (iso_trans hX (iso_symm hY)))
  obtain ⟨p, q, hqp, _⟩ := hX
  obtain ⟨r, s, hsr, _⟩ := hY
  have hzero := no_hom_between_simples A hij (r.comp (f.comp q))
  have heq : f = Hom.zero _ _ := by
    calc
      f = s.comp ((r.comp (f.comp q)).comp p) := by
        rw [comp_assoc r (f.comp q) p, comp_assoc f q p, hqp, comp_id, ← comp_assoc s r f,
          hsr, id_comp]
      _ = _ := by rw [hzero, zero_comp, comp_zero]
  exact hf (heq.symm ▸ zero_factors A i)

private theorem edge_to_simple {x : I} (hx : x ∉ SimpleVertices A M) {i : V}
    {f : Hom (M.obj x) (A.simple i)} (hf : f ≠ Hom.zero _ _) :
    ∃ y ∈ SimpleVertices A M, Edge A M x y ∧ Isomorphic (M.obj y) (A.simple i) := by
  have hnf := nonfactor_into_simple A (M.valid x) (M.indecomp x) (M.nonprojective x) hf
  have hnp : ¬ IsProjective A.valid (A.simple i) := by
    intro hp
    exact hnf ⟨A.simple i, A.simpleValid i, hp, f, Hom.id _, id_comp f⟩
  obtain ⟨y, hy⟩ := M.complete _ (A.simpleValid i) (simple_indecomp A i) hnp
  have hiso := hy
  obtain ⟨r, s, _, hrs⟩ := hy
  refine ⟨y, ⟨i, hiso⟩, ⟨fun e => hx (e ▸ ⟨i, hiso⟩), s.comp f, ?_⟩, hiso⟩
  intro hs
  apply hnf
  have hcomp := factor_comp A hs r
  rwa [← comp_assoc, hrs, id_comp] at hcomp

private theorem simple_absorbs :
    ∀ ⦃x⦄, x ∉ SimpleVertices A M → ∃ y ∈ SimpleVertices A M, Edge A M x y := by
  intro x hx
  obtain ⟨i, v, hv, hl⟩ := minimum_support A (M.indecomp x).1
  obtain ⟨p, hp⟩ := functional A hv
  have hpne : projection A hl p ≠ Hom.zero _ _ := by
    intro h
    have hz := at_eq h i v
    change (projection A hl p).app i v = 0 at hz
    rw [projection_at, hp] at hz
    exact one_ne_zero ((A.coordinate i).symm.injective (hz.trans (map_zero _).symm))
  obtain ⟨y, hy, hey, _⟩ := edge_to_simple A M hx hpne
  exact ⟨y, hy, hey⟩


private theorem unique_set {S : Set I} (hS : AbsorbingIndependent (Edge A M) S) :
    S = SimpleVertices A M := by
  classical
  have includes : SimpleVertices A M ⊆ S := by
    intro x₀ hs₀
    by_contra hx₀
    let Bad (n : ℕ) := ∃ (i : V) (x : I),
      A.rank i = n ∧ Isomorphic (M.obj x) (A.simple i) ∧ x ∉ S
    have hBad : ∃ n, Bad n := by
      obtain ⟨i, hi⟩ := hs₀
      exact ⟨A.rank i, i, x₀, rfl, hi, hx₀⟩
    obtain ⟨i, x, hri, hXi, hx⟩ := Nat.find_spec hBad
    obtain ⟨y, hy, hey⟩ := hS.2 hx
    have hyn : y ∉ SimpleVertices A M := fun hs => independent A M ⟨i, hXi⟩ hs hey
    obtain ⟨_, f, hf⟩ := hey
    obtain ⟨p, q, hqp, _⟩ := hXi
    have hinc : f.comp q ≠ Hom.zero _ _ := by
      intro hz
      apply hf
      have he : f = Hom.zero _ _ := by
        calc
          f = (f.comp q).comp p := by rw [comp_assoc, hqp, comp_id]
          _ = _ := by rw [hz, zero_comp]
      exact he.symm ▸ zero_factors A i
    obtain ⟨j, u, hu, hji⟩ := support_below A (M.indecomp y)
      (fun hY => hyn ⟨i, hY⟩) hinc
    obtain ⟨k, v, hv, hk⟩ := minimum_support A (M.indecomp y).1
    have hkj : A.rank k ≤ A.rank j := by
      by_contra! hlt
      exact hu (hk j hlt u)
    obtain ⟨l, hl⟩ := functional A hv
    have hpr : projection A hk l ≠ Hom.zero _ _ := by
      intro he
      have hz := at_eq he k v
      change (projection A hk l).app k v = 0 at hz
      rw [projection_at, hl] at hz
      exact one_ne_zero ((A.coordinate k).symm.injective (hz.trans (map_zero _).symm))
    obtain ⟨t, _, ht, htk⟩ := edge_to_simple A M hyn hpr
    have htS : t ∈ S := by
      by_contra hnot
      have hm := Nat.find_min' hBad (show Bad (A.rank k) from ⟨k, t, rfl, htk, hnot⟩)
      omega
    exact hS.1 hy htS ht
  apply Set.Subset.antisymm _ includes
  intro x hx
  by_contra hn
  obtain ⟨y, hy, hxy⟩ := simple_absorbs A M hn
  exact hS.1 hx (includes hy) hxy

end OMA.S_mo_502027

open OMA.S_mo_502027 in
theorem OMA.solution : type_of% @OMA.S_mo_502027.main := by
  intro K _ V Q I A M S
  constructor
  · exact unique_set A M
  · rintro rfl
    exact ⟨independent A M, simple_absorbs A M⟩

import OMAStatements.S_mo_502027

open OMA.S_mo_502027

namespace OMA.P_mo_502027
universe u v w z
variable {K : Type u} [Field K] {V : Type v} {Q : V → V → Type w}
variable {A : BoundQuiver (K := K) Q}
variable {X Y Z : Rep (K := K) Q}

lemma hext {f g : Hom X Y} (h : ∀ i x, f.app i x = g.app i x) : f = g := by
  cases f
  cases g
  congr
  funext i
  apply LinearMap.ext
  exact h i

lemma ev {f g : Hom X Y} (h : f = g) (i : V) (x : X.space i) :
    f.app i x = g.app i x := by rw [h]

lemma comp_apply (f : Hom X Y) (g : Hom Y Z) (i : V) (x : X.space i) :
    (g.comp f).app i x = g.app i (f.app i x) := rfl

lemma id_apply (i : V) (x : X.space i) : (Hom.id X).app i x = x := rfl

lemma proj_of_iso (h : Isomorphic X Y) (hp : IsProjective A.valid Y) :
    IsProjective A.valid X := by
  obtain ⟨f,g,hgf,hfg⟩ := h
  intro U W hu hw e he a
  obtain ⟨b,hb⟩ := hp hu hw e he (a.comp g)
  refine ⟨b.comp f, hext fun i x => ?_⟩
  simp only [comp_apply]
  have h := ev hb i (f.app i x)
  simp only [comp_apply] at h
  have h' := ev hgf i x
  simp only [comp_apply,id_apply] at h'
  rw [h,h']

lemma epi_simple {i : V} (f : Hom X (A.simple i))
    (h : ∃ x, f.app i x ≠ 0) : Epi f := by
  classical
  obtain ⟨x,hx⟩ := h
  intro j y
  by_cases hj : j = i
  · subst j
    let c := A.coordinate i
    have hc : c (f.app i x) ≠ 0 := by
      intro hz
      exact hx (c.injective (by simpa using hz))
    refine ⟨(c y / c (f.app i x)) • x, c.injective ?_⟩
    rw [map_smul, map_smul]
    change (c y / c (f.app i x)) * c (f.app i x) = c y
    exact div_mul_cancel₀ _ hc
  · refine ⟨0, ?_⟩
    rw [map_zero, A.away hj y]

lemma simple_nz (i : V) : Nonzero (A.simple i) := by
  refine ⟨i,(A.coordinate i).symm 1, ?_⟩
  intro h
  have h' := congrArg (A.coordinate i) h
  simpa using h'

lemma simple_ind (i : V) : Indecomp (A.simple i) := by
  refine ⟨simple_nz i, ?_⟩
  intro Y f g hfg hn
  obtain ⟨j,y,hy⟩ := hn
  have hg : g.app j y ≠ 0 := by
    intro h
    have h' := ev hfg j y
    simp [comp_apply,id_apply,h] at h'
    exact hy h'.symm
  have hj : j = i := by
    by_contra h
    exact hg (A.away h _)
  subst j
  have he := epi_simple g ⟨y,hg⟩
  apply hext
  intro j x
  obtain ⟨a,ha⟩ := he j x
  have h := ev hfg j a
  simp only [comp_apply,id_apply] at h
  simp only [comp_apply,id_apply,← ha,h]

lemma nonfactor_epi (hv : A.valid X) (hi : Indecomp X)
    (hn : ¬ IsProjective A.valid X) {i : V}
    (f : Hom X (A.simple i)) (he : Epi f) : ¬ Factors A f := by
  rintro ⟨P,hP,hp,a,b,hab⟩
  obtain ⟨l,hl⟩ := hp (A.coverValid i) (A.simpleValid i) (A.augment i)
    (A.augmentEpi i) b
  have hh : (A.augment i).comp (l.comp a) = f := by
    apply hext
    intro j x
    have h := ev hl j (a.app j x)
    have h' := ev hab j x
    simpa only [comp_apply] using h.trans h'
  have hep : Epi (l.comp a) := A.coverEssential _ (hh ▸ he)
  obtain ⟨r,hr⟩ := A.coverProjective i hv (A.coverValid i) _ hep (Hom.id _)
  have hc : Nonzero (A.cover i) := by
    obtain ⟨j,y,hy⟩ := simple_nz (A := A) i
    obtain ⟨x,hx⟩ := A.augmentEpi i j y
    exact ⟨j,x,fun h => hy (by simpa [h] using hx.symm)⟩
  exact hn (proj_of_iso ⟨l.comp a,r,hi.2 _ _ hr hc,hr⟩ (A.coverProjective i))

lemma quotient_at {i : V} (x : X.space i) (hx : x ≠ 0)
    (hmin : ∀ j, A.rank j < A.rank i → ∀ y : X.space j, y = 0) :
    ∃ f : Hom X (A.simple i), f.app i x ≠ 0 := by
  classical
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one K hx
  let f : Hom X (A.simple i) :=
    { app := fun j => if h : j = i then h.symm ▸ ((A.coordinate i).symm.toLinearMap.comp l) else 0
      comm := by
        intro j k a y
        have hlt := A.increasing a
        by_cases hk : k = i
        · subst k
          have hy := hmin j hlt y
          simp [hy]
        · exact (A.away hk _).trans ((A.away hk _).symm) }
  refine ⟨f,?_⟩
  change (if h : i = i then h.symm ▸ ((A.coordinate i).symm.toLinearMap.comp l) else 0) x ≠ 0
  simp [hl]

lemma transport_epi {i : V} (f : Hom X (A.simple i)) (he : Epi f)
    (h : Isomorphic Y (A.simple i)) :
    ∃ g : Hom X Y, Epi g ∧ ∀ (hn : ¬ Factors A f), ¬ Factors A g := by
  obtain ⟨a,b,hab,hba⟩ := h
  refine ⟨b.comp f, ?_, ?_⟩
  · intro j y
    obtain ⟨x,hx⟩ := he j (a.app j y)
    refine ⟨x,?_⟩
    simpa [comp_apply,hx,id_apply] using ev hab j y
  · intro hn hg
    obtain ⟨P,hv,hp,c,d,hcd⟩ := hg
    apply hn
    refine ⟨P,hv,hp,c,a.comp d,hext fun j x => ?_⟩
    have h := ev hcd j x
    simp only [comp_apply] at h ⊢
    rw [h]
    exact ev hba j (f.app j x)

lemma exists_top (hn : Nonzero X) :
    ∃ i, ∃ x : X.space i, x ≠ 0 ∧
      ∀ j, A.rank j < A.rank i → ∀ y : X.space j, y = 0 := by
  classical
  let p : ℕ → Prop := fun n => ∃ i, A.rank i = n ∧ ∃ x : X.space i, x ≠ 0
  obtain ⟨i,x,hx⟩ := hn
  have h : ∃ n, p n := ⟨A.rank i,i,rfl,x,hx⟩
  obtain ⟨j,hj,y,hy⟩ := Nat.find_spec h
  refine ⟨j,y,hy,?_⟩
  intro k hk a
  by_contra ha
  exact (Nat.not_lt_of_ge (Nat.find_min' h (show p (A.rank k) from ⟨k,rfl,a,ha⟩))) (by simpa [hj] using hk)

variable {I : Type z} (M : Representatives A I)

lemma edge_of_quotient {x : I} {i : V} (f : Hom (M.obj x) (A.simple i)) (he : Epi f) :
    ∃ y, Isomorphic (M.obj y) (A.simple i) ∧ (x = y ∨ Edge A M x y) := by
  have hn := nonfactor_epi (M.valid x) (M.indecomp x) (M.nonprojective x) f he
  have hp : ¬ IsProjective A.valid (A.simple i) := by
    intro hp
    exact hn ⟨_,A.simpleValid i,hp,f,Hom.id _,hext fun j a => rfl⟩
  obtain ⟨y,hy⟩ := M.complete _ (A.simpleValid i) (simple_ind i) hp
  obtain ⟨g,hg,hgf⟩ := transport_epi f he hy
  classical
  exact ⟨y,hy,if h : x = y then Or.inl h else Or.inr ⟨h,g,hgf hn⟩⟩

lemma iso_simple_edge {x y : I} {i : V} (hx : Isomorphic (M.obj x) (A.simple i))
    (he : Edge A M x y) :
    ∃ j, ∃ a : (M.obj y).space j, a ≠ 0 ∧ A.rank j < A.rank i := by
  classical
  obtain ⟨p,q,hpq,hqp⟩ := hx
  obtain ⟨hne,f,hf⟩ := he
  have hnz : ∃ a : (A.simple i).space i, f.app i (q.app i a) ≠ 0 := by
    by_contra h
    push_neg at h
    apply hf
    refine ⟨A.cover i,A.coverValid i,A.coverProjective i,
      ?_,?_,?_⟩
    · exact Hom.zero _ _
    · exact Hom.zero _ _
    · apply hext
      intro j x
      have h' := ev hpq j x
      simp only [comp_apply,id_apply] at h'
      by_cases hj : j = i
      · subst j
        change 0 = f.app i x
        exact (h (p.app i x)).symm.trans (congrArg (f.app i) h')
      · have hp := A.away hj (p.app j x)
        have hz : x = 0 := h'.symm.trans (by rw [hp,map_zero])
        simp [comp_apply,Hom.zero,hz]
  obtain ⟨a,ha⟩ := hnz
  by_contra h
  push_neg at h
  obtain ⟨g,hg⟩ := quotient_at (A := A) _ ha (fun j hj b => by
    by_contra hb
    have hh := h j b hb
    omega)
  have ha0 : a ≠ 0 := by
    intro h
    exact ha (by simp [h])
  have hv : Isomorphic (M.obj y) (A.simple i) := by
    let d := A.coordinate i
    have hd : d a ≠ 0 := by
      intro hz
      exact ha0 (d.injective (by simpa using hz))
    have hdg : d (g.app i (f.app i (q.app i a))) ≠ 0 := by
      intro hz
      exact hg (d.injective (by simpa using hz))
    let c := d a / d (g.app i (f.app i (q.app i a)))
    let s : Hom (A.simple i) (M.obj y) :=
      ⟨fun j => c • (f.comp q).app j, fun {_ _} ar b => by
        simp only [LinearMap.smul_apply, (f.comp q).comm, map_smul]⟩
    have hgs : g.comp s = Hom.id _ := by
      apply hext
      intro j b
      by_cases hj : j = i
      · subst j
        have hb : b = (d b / d a) • a := by
          apply d.injective
          rw [map_smul]
          exact (div_mul_cancel₀ _ hd).symm
        have hsa : g.app i (s.app i a) = a := by
          apply d.injective
          change d (g.app i (c • f.app i (q.app i a))) = d a
          rw [map_smul,map_smul]
          exact div_mul_cancel₀ _ hdg
        rw [hb,comp_apply,id_apply,map_smul,map_smul,hsa]
      · exact A.away hj _ |>.trans (A.away hj _).symm
    exact ⟨g,s,(M.indecomp y).2 g s hgs (simple_nz i),hgs⟩
  apply hne
  obtain ⟨g,s,hgs,hsg⟩ := hv
  apply M.distinct
  refine ⟨s.comp p,q.comp g,hext fun j x => ?_,hext fun j x => ?_⟩
  · have hh := ev hsg j (p.app j x)
    simp only [comp_apply,id_apply] at hh ⊢
    rw [hh]
    exact ev hpq j x
  · have hh := ev hqp j (g.app j x)
    simp only [comp_apply,id_apply] at hh ⊢
    rw [hh]
    exact ev hgs j x

end OMA.P_mo_502027

open OMA.P_mo_502027

theorem OMA.solution : type_of% @OMA.S_mo_502027.main := by
  classical
  intro K _ V Q I A M S
  have hind : ∀ x y : I, x ∈ SimpleVertices A M → y ∈ SimpleVertices A M → ¬ Edge A M x y := by
    intro x y hx hy he
    obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := hy
    obtain ⟨k,b,hb,hlt⟩ := iso_simple_edge M hi he
    obtain ⟨p,q,hpq,hqp⟩ := hi
    obtain ⟨r,s,hrs,hsr⟩ := hj
    have hjk : k = j := by
      by_contra h
      apply hb
      have hh := ev hrs k b
      simpa [comp_apply,id_apply,A.away h (r.app k b)] using hh.symm
    subst k
    obtain ⟨hne,f,hf⟩ := he
    apply hf
    refine ⟨A.cover i,A.coverValid i,A.coverProjective i,Hom.zero _ _,Hom.zero _ _,hext fun k b => ?_⟩
    have hki : k ≠ i ∨ k ≠ j := by
      by_cases h : k = i
      · right
        intro h'
        exact (Nat.ne_of_lt hlt) (congrArg A.rank (h'.symm.trans h))
      · exact Or.inl h
    rcases hki with h | h
    · have hh := ev hpq k b
      have hb' : b = 0 := by simpa [comp_apply,id_apply,A.away h (p.app k b)] using hh.symm
      simp [hb',comp_apply,Hom.zero]
    · have hh := ev hrs k (f.app k b)
      have hz : f.app k b = 0 := by simpa [comp_apply,id_apply,A.away h (r.app k (f.app k b))] using hh.symm
      simp [hz,comp_apply,Hom.zero]
  have htop : ∀ x : I, ∃ i y, Isomorphic (M.obj y) (A.simple i) ∧
      (x = y ∨ Edge A M x y) := by
    intro x
    obtain ⟨i,b,hb,hm⟩ := exists_top (A := A) (M.indecomp x).1
    obtain ⟨f,hf⟩ := quotient_at (A := A) b hb hm
    obtain ⟨y,hy,hxy⟩ := edge_of_quotient M f (epi_simple f ⟨b,hf⟩)
    exact ⟨i,y,hy,hxy⟩
  constructor
  · intro hS
    have hmem : ∀ n : ℕ, ∀ i, A.rank i = n → ∀ x, Isomorphic (M.obj x) (A.simple i) → x ∈ S := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro i hi x hx
        by_contra hn
        obtain ⟨y,hy,he⟩ := hS.2 hn
        obtain ⟨j,b,hb,hlt⟩ := iso_simple_edge M hx he
        obtain ⟨k,c,hc,hm⟩ := exists_top (A := A) (M.indecomp y).1
        have hle : A.rank k ≤ A.rank j := by
          by_contra hh
          exact hb (hm j (by omega) b)
        obtain ⟨f,hf⟩ := quotient_at (A := A) c hc hm
        obtain ⟨z,hz,hyz⟩ := edge_of_quotient M f (epi_simple f ⟨c,hf⟩)
        have hzS := ih (A.rank k) (by omega) k rfl z hz
        rcases hyz with heq | he'
        · subst z
          exact hind x y ⟨i,hx⟩ ⟨k,hz⟩ he
        · exact hS.1 hy hzS he'
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨i,y,hy,hxy⟩ := htop x
      rcases hxy with h | h
      · subst y
        exact ⟨i,hy⟩
      · exact False.elim (hS.1 hx (hmem _ i rfl y hy) h)
    · rintro x ⟨i,hi⟩
      exact hmem _ i rfl x hi
  · rintro rfl
    refine ⟨fun {x y} hx hy => hind x y hx hy,?_⟩
    intro x hx
    obtain ⟨i,y,hy,hxy⟩ := htop x
    refine ⟨y,⟨i,hy⟩,?_⟩
    rcases hxy with h | h
    · subst y
      exact False.elim (hx ⟨i,hy⟩)
    · exact h

import OMAStatements.S_mo_491768

open OMA.S_mo_491768 Function Set

namespace OMA_Helpers

variable {p n : ℕ} {A B : Type} [Group A] [Group B]
  [TopologicalSpace A] [TopologicalSpace B] [T2Space B]

lemma agree {a : Fin n → A} (d : Dense (Subgroup.closure (range a) : Set A))
    (f g : A →* B) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ i, f (a i) = g (a i)) : f = g := by
  have he : EqOn f g (range a) := by rintro _ ⟨i,rfl⟩; exact h i
  exact DFunLike.coe_injective (Continuous.ext_on d hf hg (MonoidHom.eqOn_closure he))

lemma hopf (ha : frame p n A) (f : A →* A) (hf : Continuous f)
    (hs : Surjective f) : Injective f := by
  obtain ⟨a, w, d, _, sep, _⟩ := ha
  intro x y h
  by_contra hn
  obtain ⟨C, gc, fc, tc, sc, g, hg, ne⟩ := sep x y hn
  let X := {k : A →* C // Continuous k}
  have : Finite X := Finite.of_injective (fun k : X => fun i => k.val (a i))
    (fun k l e => Subtype.ext (agree d _ _ k.property l.property (congrFun e)))
  let T : X → X := fun k => ⟨k.val.comp f, k.property.comp hf⟩
  have hi : Injective T := by
    intro k l e
    apply Subtype.ext
    ext z
    obtain ⟨b,rfl⟩ := hs z
    exact DFunLike.congr_fun (congrArg Subtype.val e) b
  obtain ⟨k,hk⟩ := (Finite.injective_iff_surjective.mp hi) ⟨g,hg⟩
  have eh : k.val.comp f = g := congrArg Subtype.val hk
  apply ne
  rw [← eh, MonoidHom.comp_apply, MonoidHom.comp_apply, h]

variable [Fact p.Prime]

lemma correct (T G : Coord p n →ₗ[ZMod p] Coord p n) :
    ∃ L : Coord p n →ₗ[ZMod p] Coord p n,
      Surjective (fun x => T x + L x - T (G (L x))) := by
  obtain ⟨C,hC⟩ := (LinearMap.range T).exists_isCompl
  obtain ⟨K,hK⟩ := (LinearMap.ker T).exists_isCompl
  let e : LinearMap.ker T ≃ₗ[ZMod p] C := LinearEquiv.ofFinrankEq _ _ (by
    have hdim := T.finrank_range_add_finrank_ker
    have := Submodule.finrank_add_eq_of_isCompl hC
    omega)
  let L := C.subtype.comp (e.toLinearMap.comp ((LinearMap.ker T).projectionOnto K hK))
  let M := T + L - T.comp (G.comp L)
  refine ⟨L, (LinearMap.injective_iff_surjective (f := M)).mp ?_⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  change T x + L x - T (G (L x)) = 0 at hx
  have hl : L x = 0 := by
    apply (Submodule.disjoint_def.mp hC.disjoint)
    · exact ⟨G (L x) - x, by rw [map_sub, ← sub_eq_zero.mp hx]; abel⟩
    · exact (e ((LinearMap.ker T).projectionOnto K hK x)).property
  rw [hl, map_zero, map_zero, sub_zero, add_zero] at hx
  let z : LinearMap.ker T := ⟨x,hx⟩
  change (e ((LinearMap.ker T).projectionOnto K hK (z : Coord p n)) : Coord p n) = 0 at hl
  rw [Submodule.projectionOnto_apply_left] at hl
  have hz : z = 0 := e.injective (by rw [map_zero]; exact Subtype.ext hl)
  exact congrArg Subtype.val hz

omit [TopologicalSpace A] in
lemma induced (w : A → Coord p n) (hw : ∀ x y, w (x*y) = w x + w y)
    (hs : Surjective w) (f : A →* A) (hf : ∀ x y, w x = w y → w (f x) = w (f y)) :
    ∃ T : Coord p n →ₗ[ZMod p] Coord p n, ∀ x, T (w x) = w (f x) := by
  choose r hr using fun v => hs v
  let t := fun v => w (f (r v))
  have ht (x) : t (w x) = w (f x) := hf _ _ (hr _)
  have add (x y) : t (x+y) = t x + t y := by
    obtain ⟨a,rfl⟩ := hs x
    obtain ⟨b,rfl⟩ := hs y
    rw [← hw, ht, ht, ht, map_mul, hw]
  let l : Coord p n →+ Coord p n :=
    ⟨⟨t, by simpa using (add 0 0).symm⟩, add⟩
  exact ⟨l.toZModLinearMap p, ht⟩

variable [CompactSpace A] [T2Space A]

lemma liftIso (ha : frame p n A) (U V : A →* B) (hu : Continuous U)
    (hv : Continuous V) (hr : range U = range V) :
    ∃ s : A →* A, iso s ∧ ∀ x, V (s x) = U x := by
  have ha' := ha
  obtain ⟨a,w,d,subst,_,hw,hs,hfun,hgen⟩ := ha'
  have ws : Surjective w := fun v => (hs v).imp fun _ h => h.2
  have liftMap (P Q : A →* B) (hp : Continuous P) (hq : Continuous Q)
      (he : range P = range Q) : ∃ f : A →* A, Continuous f ∧ ∀ x, Q (f x) = P x := by
    have hh (i) : ∃ y, Q y = P (a i) := by
      change P (a i) ∈ range Q
      rw [← he]
      exact mem_range_self _
    choose b hb using hh
    obtain ⟨f,hf,hb'⟩ := subst b
    exact ⟨f,hf, DFunLike.congr_fun (agree d (Q.comp f) P (hq.comp hf) hp
      (fun i => by rw [MonoidHom.comp_apply, hb', hb]))⟩
  obtain ⟨f,hf,ef⟩ := liftMap U V hu hv hr
  obtain ⟨g,hg,eg⟩ := liftMap V U hv hu hr.symm
  obtain ⟨T,ht⟩ := induced w hw ws f (hfun f hf)
  obtain ⟨G,hG⟩ := induced w hw ws g (hfun g hg)
  obtain ⟨L,hL⟩ := correct T G
  choose b hb using fun i => ws (L (w (a i)))
  obtain ⟨s,hsc,es⟩ := subst (fun i => f (a i) * b i / f (g (b i)))
  have eqs := agree d (V.comp s) U (hv.comp hsc) hu (fun i => by
    rw [MonoidHom.comp_apply, es, map_div, map_mul, ef, ef, eg, mul_div_cancel_right])
  have w1 : w 1 = 0 := by simpa using (hw 1 1).symm
  have wi (x) : w x⁻¹ = -w x :=
    neg_eq_of_add_eq_zero_right (by rw [← hw, mul_inv_cancel,w1]) |>.symm
  let M := T + L - T.comp (G.comp L)
  have ew (x) (hx : x ∈ Subgroup.closure (range a)) : w (s x) = M (w x) := by
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      change w (s (a i)) = T (w (a i)) + L (w (a i)) - T (G (L (w (a i))))
      rw [es, div_eq_mul_inv, hw, hw, wi, ← hb, ht, hG, ht, sub_eq_add_neg]
    | one => rw [map_one, w1, map_zero]
    | mul x y _ _ ih jh => rw [map_mul, hw, hw, map_add, ih, jh]
    | inv x _ ih => rw [map_inv, wi, wi, map_neg, ih]
  have sur : Surjective s := by
    apply MonoidHom.range_eq_top.mp
    apply hgen _ (isCompact_range hsc).isClosed
    intro v
    obtain ⟨z,rfl⟩ := hL v
    obtain ⟨x,hx,rfl⟩ := hs z
    exact ⟨s x, ⟨x,rfl⟩, ew x hx⟩
  exact ⟨s, ⟨hsc, hopf ha s hsc sur, sur⟩, DFunLike.congr_fun eqs⟩

variable {D : Type} [Group D] [TopologicalSpace D] {j k : ℕ}

omit [CompactSpace A] [T2Space A] [Fact p.Prime] in
lemma pre (s : A →* A) (hs : Continuous s) {c : Bar p k A} (hc : admissible c) :
    admissible (p := p) (k := k) (fun x => c (s ∘ x)) := by
  refine ⟨hc.1.comp (continuous_pi fun i => hs.comp (continuous_apply i)), fun a x => ?_⟩
  simpa only [comp_def, map_mul] using hc.2 (s a) (s ∘ x)

omit [CompactSpace A] [T2Space A] [Fact p.Prime] in
lemma reindex (a : Fin (j+1) →o Fin (k+1)) {c : Bar p j A} (hc : admissible c) :
    admissible (p := p) (k := k) (fun x => c (x ∘ a)) :=
  ⟨hc.1.comp (continuous_pi fun i => continuous_apply (a i)), fun b x => hc.2 b (x ∘ a)⟩

variable {u v u' v' : D →* A}

omit [CompactSpace A] [T2Space A] [Fact p.Prime] in
lemma opMap (a : Fin (j+1) →o Fin (k+1)) :
    MapsTo (op a) (cochains p j u v) (cochains p k u v) :=
  fun _ h => ⟨reindex a h.1, reindex a h.2.1, fun i => reindex a (h.2.2.1 (i.comp a)),
    fun x => h.2.2.2.1 (x ∘ a), fun x => h.2.2.2.2 (x ∘ a)⟩

omit [CompactSpace A] [T2Space A] [Fact p.Prime] in
lemma pullMap (s : A →* A) (t : D →* D) (hs : Continuous s) (ht : Continuous t)
    (hu : ∀ z, u' (t z) = s (u z)) (hv : ∀ z, v' (t z) = s (v z)) :
    MapsTo (pull s t) (cochains p k u' v') (cochains p k u v) := by
  intro c h
  refine ⟨pre s hs h.1, pre s hs h.2.1, fun i => pre t ht (h.2.2.1 i), ?_, ?_⟩
  · intro x
    exact (h.2.2.2.1 (t ∘ x)).trans (congrArg c.1 (funext fun i => hu (x i)))
  · intro x
    exact (h.2.2.2.2 (t ∘ x)).trans (congrArg c.2.1 (funext fun i => hv (x i)))

lemma inverse (s : A →* A) (hs : iso s) :
    ∃ r : A →* A, Continuous r ∧ LeftInverse r s ∧ RightInverse r s := by
  let e := MulEquiv.ofBijective s hs.2
  exact ⟨e.symm.toMonoidHom,
    (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) hs.1).symm.continuous,
    e.symm_apply_apply, e.apply_symm_apply⟩

omit [TopologicalSpace A] [Fact p.Prime] [CompactSpace A] [T2Space A] [TopologicalSpace D] in
lemma pullCancel (s r : A →* A) (t l : D →* D) (hs : LeftInverse r s)
    (ht : LeftInverse l t) (c : Raw p k A D) : pull s t (pull r l c) = c := by
  simp only [pull, ← comp_assoc, hs.id, ht.id, id_comp]

omit [Fact p.Prime] in
lemma coeq [CompactSpace D] [T2Space D] (h : sameDiagram u v u' v') :
    cochainEquiv p u v u' v' := by
  obtain ⟨s,t,hs,ht,hu,hv⟩ := h
  obtain ⟨r,hr,rs,sr⟩ := inverse s hs
  obtain ⟨l,hl,lt,tl⟩ := inverse t ht
  refine ⟨s,t, fun k => ⟨⟨pullMap s t hs.1 ht.1 hu hv, ?_, ?_⟩,
    fun _ _ => ⟨rfl,rfl⟩, rfl, fun _ a => ⟨opMap a, opMap a, fun _ => rfl⟩⟩⟩
  · intro x _ y _ e
    simpa only [pullCancel r s l t sr tl] using congrArg (pull r l) e
  · intro c hc
    refine ⟨pull r l c, pullMap r l hr hl ?_ ?_ hc, pullCancel s r t l rs lt c⟩
    · intro z
      rw [← tl z, lt, hu, rs]
    · intro z
      rw [← tl z, lt, hv, rs]

omit [T2Space A] in
lemma descend {H : Type} [Group H] [TopologicalSpace H]
    (q : A →* B) (r : A →* H) (hq : Continuous q) (hr : Continuous r)
    (sq : Surjective q) (sr : Surjective r) (h : ∀ x y, q x = q y ↔ r x = r y) :
    ∃ e : B →* H, iso e := by
  choose b hb using fun z => sq z
  let f := r ∘ b
  have hf (x) : f (q x) = r x := (h _ _).mp (hb _)
  let e : B →* H := {
    toFun := f
    map_one' := by simpa using hf 1
    map_mul' := by
      intro x y
      obtain ⟨a,rfl⟩ := sq x
      obtain ⟨c,rfl⟩ := sq y
      rw [← map_mul, hf, hf, hf, map_mul] }
  refine ⟨e, ?_, ?_, ?_⟩
  · apply (hq.isClosedMap.isQuotientMap hq sq).continuous_iff.mpr
    change Continuous (f ∘ q)
    rw [show f ∘ q = r from funext hf]
    exact hr
  · intro x y he
    exact (hb x).symm.trans (((h _ _).mpr he).trans (hb y))
  · intro y
    obtain ⟨x,rfl⟩ := sr y
    exact ⟨q x,hf x⟩

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_491768.main := by
  intro p r m F D G H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf hd u v u' v' q q' h h'
  obtain ⟨hu,hv,hq,sq,hp⟩ := h
  obtain ⟨hu',hv',hq',sq',hp'⟩ := h'
  constructor
  · rintro ⟨e,he⟩
    obtain ⟨s,hs,es⟩ := liftIso hf (e.comp q) q' (he.1.comp hq) hq'
      ((he.2.2.comp sq).range_eq.trans sq'.range_eq.symm)
    let P := (s.comp u).prod (s.comp v)
    have hr : range P = range (u'.prod v') := by
      ext ⟨x,y⟩
      obtain ⟨a,rfl⟩ := hs.2.2 x
      obtain ⟨b,rfl⟩ := hs.2.2 y
      change (∃ z, (s (u z), s (v z)) = (s a,s b)) ↔
        ∃ z, (u' z,v' z) = (s a,s b)
      simp only [Prod.mk.injEq, hs.2.1.eq_iff, ← hp, ← hp', es, MonoidHom.comp_apply,
        he.2.1.eq_iff]
    obtain ⟨t,ht,et⟩ := liftIso hd P (u'.prod v')
      ((hs.1.comp hu).prodMk (hs.1.comp hv)) (hu'.prodMk hv') hr
    have diag : sameDiagram u v u' v' :=
      ⟨s,t,hs,ht,fun z => congrArg Prod.fst (et z), fun z => congrArg Prod.snd (et z)⟩
    exact ⟨diag, coeq diag⟩
  · rintro ⟨⟨s,t,hs,ht,eu,ev⟩,_⟩
    refine descend q (q'.comp s) hq (hq'.comp hs.1) sq (sq'.comp hs.2.2) ?_
    intro x y
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hp, hp']
    constructor
    · rintro ⟨z,rfl,rfl⟩
      exact ⟨t z,eu z,ev z⟩
    · rintro ⟨z,hx,hy⟩
      obtain ⟨w,rfl⟩ := ht.2.2 z
      exact ⟨w,hs.2.1 ((eu w).symm.trans hx),hs.2.1 ((ev w).symm.trans hy)⟩

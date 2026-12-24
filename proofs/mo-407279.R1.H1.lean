import OMAReductions.R_mo_407279_R1

-- Credit: @bigdegenenergy
open Set Topology OMA.S_mo_407279 ContinuousMap unitInterval Function

noncomputable section
namespace OMA.WedgeStems

variable {A B C D E : Type} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace C] [TopologicalSpace D] [TopologicalSpace E]

private abbrev Q (a : A) (b : B) :=
  Quot (fun (u v : A × B) => (u.1 = a ∨ u.2 = b) ∧ (v.1 = a ∨ v.2 = b))

private def mk {a : A} {b : B} (u : A) (v : B) : Q a b := Quot.mk _ (u,v)

private theorem mk_base {a : A} {b : B} {u : A} {v : B} (h : u = a ∨ v = b) :
    mk u v = (mk a b : Q a b) := Quot.sound ⟨h, Or.inl rfl⟩

@[simp] private theorem mk_left (a : A) (b v : B) : (mk a v : Q a b) = mk a b :=
  mk_base (Or.inl rfl)

@[simp] private theorem mk_right (a u : A) (b : B) : (mk u b : Q a b) = mk a b :=
  mk_base (Or.inr rfl)

private theorem mk_surj (a : A) (b : B) (q : Q a b) : ∃ u v, mk u v = q := by
  induction q using Quot.ind with
  | mk p => exact ⟨p.1, p.2, rfl⟩

private theorem cont_mk (a : A) (b : B) : Continuous (fun p : A × B => (mk p.1 p.2 : Q a b)) :=
  continuous_quot_mk

private def desc (a : A) (b : B) (f : C(A × B, C)) (z : C)
    (hz : ∀ p : A × B, p.1 = a ∨ p.2 = b → f p = z) : C(Q a b, C) :=
  let h := fun u v (h : (u.1 = a ∨ u.2 = b) ∧ (v.1 = a ∨ v.2 = b)) =>
    (hz u h.1).trans (hz v h.2).symm
  ⟨Quot.lift f h, continuous_quot_lift h f.continuous⟩

@[simp] private theorem desc_mk (a : A) (b : B) (f : C(A × B, C)) (z : C) (hz) (u v) :
    desc a b f z hz (mk u v) = f (u,v) := rfl

private def sm {a : A} {c : C} (b : B) (f : C(A,C)) (hf : f a = c) : C(Q a b,Q c b) :=
  desc a b ⟨fun p => mk (f p.1) p.2,
    (cont_mk c b).comp ((f.continuous.comp continuous_fst).prodMk continuous_snd)⟩ (mk c b) (by
    rintro ⟨u,v⟩ (hu | hv)
    · change u = a at hu
      change (mk (f u) v : Q c b) = mk c b
      rw [hu, hf, mk_left]
    · change v = b at hv
      change (mk (f u) v : Q c b) = mk c b
      rw [hv, mk_right])

@[simp] private theorem sm_mk {a : A} {c : C} (b : B) (f : C(A,C)) (hf : f a = c) (u v) :
    sm b f hf (mk u v) = mk (f u) v := rfl

private theorem sm_comp {a : A} {c : C} {d : D} (b : B) (f : C(A,C)) (g : C(C,D))
    (hf : f a = c) (hg : g c = d) :
    sm b (g.comp f) (show g (f a) = d by rw [hf,hg]) = (sm b g hg).comp (sm b f hf) := by
  ext q
  obtain ⟨u,v,rfl⟩ := mk_surj a b q
  rfl

private def family {D : Type} [TopologicalSpace D] [LocallyCompactSpace D]
    (a : A) (b : B) (f : C(D × (A × B), C)) (z : C)
    (hz : ∀ t (p : A × B), p.1 = a ∨ p.2 = b → f (t,p) = z) : C(D × Q a b,C) where
  toFun p := desc a b ⟨fun v => f (p.1,v), f.continuous.comp (continuous_const.prodMk continuous_id)⟩
    z (hz p.1) p.2
  continuous_toFun := by
    apply (isQuotientMap_quot_mk (r := fun (u v : A × B) =>
      (u.1 = a ∨ u.2 = b) ∧ (v.1 = a ∨ v.2 = b))).continuous_lift_prod_right
    exact f.continuous

@[simp] private theorem family_mk {D : Type} [TopologicalSpace D] [LocallyCompactSpace D]
    (a : A) (b : B) (f : C(D × (A × B), C)) (z : C)
    (hz) (t u v) : family a b f z hz (t,mk u v) = f (t,(u,v)) := rfl

private theorem hAt {a : A} {f g : C(A,C)} (h : f.HomotopyRel g {a}) (t : I) :
    h (t,a) = f a := h.prop' t a (by simp)

private def mkHom {a : A} {f g : C(A,C)} (h : C(I × A,C))
    (h0 : ∀ u, h (0,u) = f u) (h1 : ∀ u, h (1,u) = g u)
    (hb : ∀ t, h (t,a) = f a) : f.HomotopyRel g {a} where
  toHomotopy := ⟨h,h0,h1⟩
  prop' := by intro t u hu; obtain rfl : u = a := hu; exact hb t

private def whisker {a : A} {c : C} {f g : C(C,D)} (h : f.HomotopyRel g {c})
    (j : C(A,C)) (k : C(D,E)) (hj : j a = c) :
    (k.comp (f.comp j)).HomotopyRel (k.comp (g.comp j)) {a} :=
  mkHom (k.comp (h.toHomotopy.toContinuousMap.comp ⟨fun p => (p.1,j p.2),
    continuous_fst.prodMk (j.continuous.comp continuous_snd)⟩))
    (by intro u; exact congrArg k (h.toHomotopy.map_zero_left (j u)))
    (by intro u; exact congrArg k (h.toHomotopy.map_one_left (j u)))
    (by change ∀ t : I, k (h (t,j a)) = k (f (j a)); intro t; rw [hj,hAt])

private def sm_hom {a : A} {c : C} {f g : C(A,C)} (b : B) (hf : f a = c)
    (hg : g a = c) (h : f.HomotopyRel g {a}) : (sm b f hf).HomotopyRel (sm b g hg) {mk a b} := by
  let H : C(I × (A × B), Q c b) := ⟨fun p => mk (h (p.1,p.2.1)) p.2.2,
    (cont_mk c b).comp ((h.toHomotopy.continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd))⟩
  have hH : ∀ t (p : A × B), p.1 = a ∨ p.2 = b → H (t,p) = mk c b := by
    rintro t ⟨u,v⟩ (hu | hv)
    · change u = a at hu
      change (mk (h (t,u)) v : Q c b) = mk c b
      rw [hu,hAt,hf,mk_left]
    · change v = b at hv
      change (mk (h (t,u)) v : Q c b) = mk c b
      rw [hv,mk_right]
  refine mkHom (family a b H (mk c b) hH) ?_ ?_ ?_
  · intro q; obtain ⟨u,v,rfl⟩ := mk_surj a b q
    exact congrArg (fun z => (mk z v : Q c b)) (h.toHomotopy.map_zero_left u)
  · intro q; obtain ⟨u,v,rfl⟩ := mk_surj a b q
    exact congrArg (fun z => (mk z v : Q c b)) (h.toHomotopy.map_one_left u)
  · intro t; exact (hH t (a,b) (Or.inl rfl)).trans (mk_right c (f a) b).symm

private def liftVia (q : B → C) (hq : IsQuotientMap q) (f : C(B,D))
    (hf : ∀ u v, q u = q v → f u = f v) : C(C,D) where
  toFun := fun v => f (hq.surjective.hasRightInverse.choose v)
  continuous_toFun := by
    apply hq.continuous_iff.mpr
    convert f.continuous using 1
    funext u
    exact hf _ _ (hq.surjective.hasRightInverse.choose_spec (q u))

@[simp] private theorem liftVia_apply (q : B → C) (hq : IsQuotientMap q) (f : C(B,D))
    (hf : ∀ u v, q u = q v → f u = f v) (u : B) : liftVia q hq f hf (q u) = f u :=
  hf _ _ (hq.surjective.hasRightInverse.choose_spec (q u))

private def opPair (p : OnePoint A × OnePoint B) : OnePoint (A × B) :=
  p.1.elim OnePoint.infty fun a => p.2.elim OnePoint.infty fun b => OnePoint.some (a,b)

private theorem opPair_surj : Surjective (opPair : OnePoint A × OnePoint B → OnePoint (A × B)) := by
  intro z
  induction z using OnePoint.rec with
  | infty => exact ⟨(OnePoint.infty, OnePoint.infty), rfl⟩
  | coe z => exact ⟨(OnePoint.some z.1, OnePoint.some z.2), rfl⟩

private theorem opPair_base (p : OnePoint A × OnePoint B) :
    opPair p = OnePoint.infty ↔ p.1 = OnePoint.infty ∨ p.2 = OnePoint.infty := by
  rcases p with ⟨a,b⟩
  induction a using OnePoint.rec <;> induction b using OnePoint.rec <;>
    simp [opPair, OnePoint.coe_ne_infty]

private theorem opPair_fiber (p q : OnePoint A × OnePoint B) (h : opPair p = opPair q) :
    p = q ∨ opPair p = OnePoint.infty := by
  rcases p with ⟨a,b⟩; rcases q with ⟨c,d⟩
  induction a using OnePoint.rec <;> induction b using OnePoint.rec <;>
    induction c using OnePoint.rec <;> induction d using OnePoint.rec <;>
    simp_all [opPair, OnePoint.coe_ne_infty, OnePoint.infty_ne_coe, OnePoint.some_eq_iff, Prod.mk.injEq]

private theorem continuous_opPair [T2Space A] [T2Space B]
    [WeaklyLocallyCompactSpace A] [WeaklyLocallyCompactSpace B] :
    Continuous (opPair : OnePoint A × OnePoint B → OnePoint (A × B)) := by
  let j : A × B → OnePoint A × OnePoint B := fun p => (OnePoint.some p.1, OnePoint.some p.2)
  have hj : Continuous j := (OnePoint.continuous_coe.comp continuous_fst).prodMk
    (OnePoint.continuous_coe.comp continuous_snd)
  have ho : IsOpenMap j := OnePoint.isOpenMap_coe.prodMap OnePoint.isOpenMap_coe
  have pre (U : Set (OnePoint (A × B))) (hU : OnePoint.infty ∉ U) :
      opPair ⁻¹' U = j '' (OnePoint.some ⁻¹' U) := by
    ext p
    constructor
    · intro hp
      have hn : opPair p ≠ OnePoint.infty := fun he => hU (he ▸ hp)
      have ha : p.1 ≠ OnePoint.infty := fun he => hn ((opPair_base p).2 (Or.inl he))
      have hb : p.2 ≠ OnePoint.infty := fun he => hn ((opPair_base p).2 (Or.inr he))
      obtain ⟨a,ha⟩ := OnePoint.ne_infty_iff_exists.mp ha
      obtain ⟨b,hb⟩ := OnePoint.ne_infty_iff_exists.mp hb
      have he : j (a,b) = p := Prod.ext ha hb
      refine ⟨(a,b), ?_, he⟩
      rw [← he] at hp
      exact hp
    · rintro ⟨p,hp,rfl⟩
      exact hp
  rw [continuous_def]
  intro U hU
  by_cases hz : OnePoint.infty ∈ U
  · have hk := ((OnePoint.isOpen_iff_of_mem hz).mp hU).1
    apply isClosed_compl_iff.mp
    rw [← preimage_compl, pre Uᶜ (by simpa using hz)]
    exact (((OnePoint.isOpen_iff_of_mem hz).mp hU).2.image hj).isClosed
  · rw [pre U hz]
    exact ho _ (hU.preimage OnePoint.continuous_coe)

private abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def pointSphere {n : ℕ} (s : Sphere n) :
    ∃ e : OnePoint (Eucl n) ≃ₜ Sphere n, e OnePoint.infty = s := by
  let h := stereographic (norm_eq_of_mem_sphere s)
  let e := OnePoint.equivOfIsEmbeddingOfRangeEq _ _
    (isOpenEmbedding_stereographic_symm (norm_eq_of_mem_sphere s)).toIsEmbedding
    (range_stereographic_symm (norm_eq_of_mem_sphere s))
  have hn : Module.finrank ℝ (ℝ ∙ (s : Eucl (n+1)))ᗮ = n := by
    have hs : (s : Eucl (n+1)) ≠ 0 := by
      have H := norm_eq_of_mem_sphere s
      intro hz; rw [hz, norm_zero] at H; norm_num at H
    letI : Fact (Module.finrank ℝ (Eucl (n+1)) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
    exact Submodule.finrank_orthogonal_span_singleton (n := n) hs
  let l : Eucl n ≃L[ℝ] (ℝ ∙ (s : Eucl (n+1)))ᗮ :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin, hn])
  refine ⟨l.toHomeomorph.onePointCongr.trans e, ?_⟩
  change e OnePoint.infty = s
  exact OnePoint.equivOfIsEmbeddingOfRangeEq_apply_infty _ _ _ _

private structure Packing {B D R : Type} [TopologicalSpace B] [TopologicalSpace D]
    [TopologicalSpace R] (s : B) (t : D) (r : R) where
  map : C(B × D, R)
  surj : Surjective map
  base : ∀ u v, map (u,v) = r ↔ u = s ∨ v = t
  fiber : ∀ p q, map p = map q → p = q ∨ map p = r

private theorem spherePack {n m : ℕ} (s : Sphere n) (t : Sphere m) :
    ∃ r : Sphere (n+m), Nonempty (Packing s t r) := by
  obtain ⟨e,he⟩ := pointSphere s
  obtain ⟨g,hg⟩ := pointSphere t
  let j := e.symm.prodCongr g.symm
  let h : OnePoint (Eucl n × Eucl m) ≃ₜ Sphere (n+m) :=
    onePointEquivSphereOfFinrankEq (by simp [Module.finrank_prod, finrank_euclideanSpace_fin])
  refine ⟨h OnePoint.infty, ⟨⟨⟨fun p => h (opPair (j p)),
    h.continuous.comp (continuous_opPair.comp j.continuous)⟩, ?_, ?_, ?_⟩⟩⟩
  · exact h.surjective.comp (opPair_surj.comp j.surjective)
  · intro u v
    change h (opPair (e.symm u,g.symm v)) = h OnePoint.infty ↔ _
    rw [h.injective.eq_iff, opPair_base, ← he, ← hg]
    exact or_congr (e.symm_apply_eq) (g.symm_apply_eq)
  · intro p q hpq
    change h (opPair (j p)) = h (opPair (j q)) at hpq
    exact (opPair_fiber _ _ (h.injective hpq)).imp (fun h' => j.injective h') (congrArg h)

private def Packing.swap {s : B} {t : D} {r : E} (P : Packing s t r) : Packing t s r where
  map := ⟨fun p => P.map p.swap, P.map.continuous.comp continuous_swap⟩
  surj := P.surj.comp Prod.swap_surjective
  base u v := (P.base v u).trans or_comm
  fiber p q h := (P.fiber p.swap q.swap h).imp (fun hh => Prod.swap_injective hh) id

private def push {c : C} {s : B} {t : D} {r : E} [LocallyCompactSpace D]
    (P : Packing s t r) : C(Q c s × D, Q c r) where
  toFun p := desc c s ⟨fun v => mk v.1 (P.map (v.2,p.2)),
    (cont_mk c r).comp (continuous_fst.prodMk
      (P.map.continuous.comp (continuous_snd.prodMk continuous_const)))⟩ (mk c r)
    (by
      rintro ⟨u,v⟩ (hu | hv)
      · exact mk_base (Or.inl hu)
      · exact mk_base (Or.inr ((P.base v p.2).2 (Or.inl hv)))) p.1
  continuous_toFun := by
    apply (isQuotientMap_quot_mk (r := fun (u v : C × B) =>
      (u.1 = c ∨ u.2 = s) ∧ (v.1 = c ∨ v.2 = s))).continuous_lift_prod_left
    exact (cont_mk c r).comp ((continuous_fst.comp continuous_fst).prodMk
      (P.map.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))

private def pushQ {c : C} {s : B} {t : D} {r : E} [LocallyCompactSpace D]
    (P : Packing s t r) : C(Q (mk c s : Q c s) t, Q c r) :=
  desc (mk c s) t (push P) (mk c r) (by
    rintro ⟨u,v⟩ (hu | hv)
    · change u = mk c s at hu
      subst u
      exact mk_left c r (P.map (s,v))
    · obtain ⟨a,b,rfl⟩ := mk_surj c s u
      exact mk_base (Or.inr ((P.base b v).2 (Or.inr hv))))

@[simp] private theorem pushQ_mk {c : C} {s : B} {t : D} {r : E} [LocallyCompactSpace D]
    (P : Packing s t r) (v : C) (u : B) (w : D) :
    pushQ (c := c) P (mk (mk v u) w) = mk v (P.map (u,w)) := rfl

private abbrev IsNull {a : A} {c : C} (f : C(A,C)) :=
  f.HomotopicRel (ContinuousMap.const _ c) {a}

private abbrev NullAt {a : A} {c : C} (f : C(A,C)) (hf : f a = c) (s : B) :=
  IsNull (a := (mk a s : Q a s)) (c := (mk c s : Q c s)) (sm s f hf)

private theorem sm_base {a : A} {c : C} (f : C(A,C)) (hf : f a = c) (s : B) :
    sm s f hf (mk a s) = mk c s := mk_right c (f a) s

private theorem null_sm {a : A} {c : C} (f : C(A,C)) (hf : f a = c) (s : B)
    (hn : IsNull (a := a) (c := c) f) : NullAt f hf s := by
  obtain ⟨h⟩ := hn
  have he : sm s (ContinuousMap.const A c) (a := a) rfl =
      ContinuousMap.const _ (mk c s : Q c s) := by
    ext q; obtain ⟨u,v,rfl⟩ := mk_surj a s q
    exact mk_left c s v
  exact ⟨(sm_hom s hf rfl h).cast rfl he⟩

private theorem merge {a : A} {c : C} {f : C(A,C)} (hf : f a = c)
    {s : B} {t : D} {r : E} [CompactSpace B] [CompactSpace D] [LocallyCompactSpace D] [T2Space E]
    (P : Packing s t r) (hn : NullAt (sm s f hf) (sm_base f hf s) t) : NullAt f hf r := by
  obtain ⟨h⟩ := hn
  let G : C(I × (A × (B × D)), Q c r) := ⟨fun p =>
    pushQ P (h (p.1, mk (mk p.2.1 p.2.2.1) p.2.2.2)), by
      apply (pushQ (c := c) P).continuous.comp
      apply h.toHomotopy.continuous.comp
      exact continuous_fst.prodMk ((cont_mk (mk a s : Q a s) t).comp
        (((cont_mk a s).comp ((continuous_fst.comp continuous_snd).prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_snd)))).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_snd))))⟩
  have hG (i : I) (x : A) (u : B) (v : D) (hz : x = a ∨ u = s ∨ v = t) :
      G (i,(x,(u,v))) = mk c r := by
    let ab : Q a s := mk a s
    have hbase : (mk (mk x u : Q a s) v : Q ab t) = mk ab t := by
      rcases hz with hx | hu | hv
      · subst x
        rw [mk_left a s u]
        exact mk_left ab t v
      · subst u
        rw [mk_right a x s]
        exact mk_left ab t v
      · subst v
        exact mk_right ab (mk x u) t
    change pushQ P (h (i,mk (mk x u) v)) = _
    rw [hbase, hAt, sm_base, pushQ_mk, (P.base s t).2 (Or.inl rfl), mk_right]
  let q : I × (A × (B × D)) → I × (A × E) := Prod.map id (Prod.map id P.map)
  have hprop : IsProperMap q := isProperMap_id.prodMap
    (isProperMap_id.prodMap P.map.continuous.isProperMap)
  have hq : IsQuotientMap q := hprop.isClosedMap.isQuotientMap hprop.continuous
    (surjective_id.prodMap (surjective_id.prodMap P.surj))
  have hGq : ∀ p p', q p = q p' → G p = G p' := by
    rintro ⟨i,x,u,v⟩ ⟨i',x',u',v'⟩ hq'
    change (i,x,P.map (u,v)) = (i',x',P.map (u',v')) at hq'
    obtain ⟨rfl,hh⟩ := Prod.mk.inj hq'
    obtain ⟨rfl,hp⟩ := Prod.mk.inj hh
    rcases P.fiber (u,v) (u',v') hp with he | he
    · cases Prod.mk.inj he with | intro h₁ h₂ => subst u'; subst v'; rfl
    · exact (hG i x u v (Or.inr ((P.base u v).1 he))).trans
        (hG i x u' v' (Or.inr ((P.base u' v').1 (hp.symm.trans he)))).symm
  let L := liftVia q hq G hGq
  have hL (i : I) (x : A) (u : B) (v : D) :
      L (i,(x,P.map (u,v))) = G (i,(x,(u,v))) := liftVia_apply q hq G hGq (i,(x,(u,v)))
  have hb : ∀ i (p : A × E), p.1 = a ∨ p.2 = r → L (i,p) = mk c r := by
    rintro i ⟨x,z⟩ hz
    obtain ⟨⟨u,v⟩,rfl⟩ := P.surj z
    rw [hL]
    exact hG i x u v (hz.imp id ((P.base u v).1))
  refine ⟨mkHom (family a r L (mk c r) hb) ?_ ?_ ?_⟩
  · intro z; obtain ⟨x,w,rfl⟩ := mk_surj a r z
    obtain ⟨⟨u,v⟩,rfl⟩ := P.surj w
    rw [family_mk, hL]
    change pushQ P (h (0,mk (mk x u) v)) = mk (f x) (P.map (u,v))
    have he : h (0,mk (mk x u) v) = mk (mk (f x) u) v :=
      h.toHomotopy.map_zero_left _
    rw [he, pushQ_mk]
  · intro z; obtain ⟨x,w,rfl⟩ := mk_surj a r z
    obtain ⟨⟨u,v⟩,rfl⟩ := P.surj w
    rw [family_mk, hL]
    change pushQ P (h (1,mk (mk x u) v)) = mk c r
    have he : h (1,mk (mk x u) v) = mk (mk c s) t := h.toHomotopy.map_one_left _
    rw [he, pushQ_mk]
    exact mk_left c r _
  · intro i
    exact (hb i (a,r) (Or.inl rfl)).trans (sm_base f hf r).symm

private theorem NullAt.extend {a : A} {c : C} {f : C(A,C)} {hf : f a = c}
    {s : B} {t : D} {r : E} [CompactSpace B] [CompactSpace D] [LocallyCompactSpace D] [T2Space E]
    (hn : NullAt f hf s) (P : Packing s t r) : NullAt f hf r :=
  merge hf P (null_sm _ (sm_base f hf s) t hn)

private theorem stable_iff {a : A} {c : C} {f : C(A,C)} (hf : f a = c) :
    StablyNull a c f ↔ ∃ (n : ℕ) (s : Sphere n), NullAt f hf s := by
  constructor
  · rintro ⟨n,s,F,hF,h⟩
    have he : F = sm s f hf := by
      ext q; obtain ⟨u,v,rfl⟩ := mk_surj a s q
      exact hF u v
    subst F
    exact ⟨n,s,h⟩
  · rintro ⟨n,s,h⟩
    exact ⟨n,s,sm s f hf,fun _ _ => rfl,h⟩

-- A common parameter for finitely many stable nullhomotopies.
private theorem commonStage {ι : Type} [Fintype ι] {A : ι → Type}
    [∀ i, TopologicalSpace (A i)] {a : ∀ i, A i} {c : C}
    (f : ∀ i, C(A i,C)) (hf : ∀ i, f i (a i) = c)
    (hn : ∀ i, StablyNull (a i) c (f i)) :
    ∃ (n : ℕ) (s : Sphere n), ∀ i, NullAt (f i) (hf i) s := by
  classical
  have aux (S : Finset ι) : ∃ (n : ℕ) (s : Sphere n), ∀ i ∈ S, NullAt (f i) (hf i) s := by
    induction S using Finset.induction_on with
    | empty =>
      let e : OnePoint (Eucl 0) ≃ₜ Sphere 0 := onePointEquivSphereOfFinrankEq (by simp)
      exact ⟨0,e OnePoint.infty,by simp⟩
    | @insert i S hi IH =>
      obtain ⟨n,s,hs⟩ := IH
      obtain ⟨m,t,ht⟩ := (stable_iff (hf i)).mp (hn i)
      obtain ⟨r,⟨P⟩⟩ := spherePack s t
      refine ⟨n+m,r,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact NullAt.extend ht P.swap
      · exact NullAt.extend (hs j hj) P
  obtain ⟨n,s,h⟩ := aux Finset.univ
  exact ⟨n,s,fun i => h i (Finset.mem_univ i)⟩

variable {l : ℕ} {d : Fin l → ℕ}

private abbrev WPre (d : Fin l → ℕ) := (Σ i, Sphere (d i)) ⊕ Unit

private def wat (b : ∀ i, Sphere (d i)) : WPre d → Prop :=
  Sum.elim (fun z => z.2 = b z.1) (fun _ => (() : Unit) = ())

private def wRel (b : ∀ i, Sphere (d i)) (u v : WPre d) : Prop := wat b u ∧ wat b v

private abbrev W (b : ∀ i, Sphere (d i)) := Quot (wRel b)

private def wPt (b : ∀ i, Sphere (d i)) : W b := Quot.mk _ (Sum.inr ())

private def wIncl (b : ∀ i, Sphere (d i)) (i : Fin l) : C(Sphere (d i), W b) :=
  ⟨fun v => Quot.mk _ (Sum.inl ⟨i,v⟩), continuous_quot_mk.comp (continuous_inl.comp continuous_sigmaMk)⟩

private theorem wIncl_base (b : ∀ i, Sphere (d i)) (i : Fin l) : wIncl b i (b i) = wPt b :=
  Quot.sound ⟨rfl,rfl⟩

private theorem wedge_null (b : ∀ i, Sphere (d i)) {c : C} (f : C(W b,C))
    (hf : f (wPt b) = c) (s : B) [LocallyCompactSpace B]
    (hn : ∀ i, NullAt (f.comp (wIncl b i)) ((congrArg f (wIncl_base b i)).trans hf) s) :
    NullAt f hf s := by
  classical
  let H := fun i => Classical.choice (hn i)
  have hH (i : Fin l) (t : I) : H i (t,mk (b i) s) = (mk c s : Q c s) :=
    (hAt (H i) t).trans (sm_base _ ((congrArg f (wIncl_base b i)).trans hf) s)
  have hs (i : Fin l) (t : I) (u : Sphere (d i)) : H i (t,mk u s) = mk c s := by
    rw [mk_right (b i) u s, hH]
  let K : C((Σ i : Fin l, Sphere (d i) × (I × B)), Q c s) :=
    ⟨fun z => H z.1 (z.2.2.1,mk z.2.1 z.2.2.2), by
      apply continuous_sigma
      intro i
      exact (H i).toHomotopy.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
        ((cont_mk (b i) s).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))⟩
  let E₁ : ((Σ i, Sphere (d i)) × (I × B)) ≃ₜ (Σ i, Sphere (d i) × (I × B)) :=
    Homeomorph.sigmaProdDistrib
  let E₂ : (WPre d × (I × B)) ≃ₜ (((Σ i, Sphere (d i)) × (I × B)) ⊕ (Unit × (I × B))) :=
    Homeomorph.sumProdDistrib
  let K' : C((((Σ i, Sphere (d i)) × (I × B)) ⊕ (Unit × (I × B))), Q c s) :=
    ⟨Sum.elim (K ∘ E₁) (fun _ => mk c s), continuous_sumElim.mpr
        ⟨K.continuous.comp E₁.continuous, continuous_const⟩⟩
  let F : C(WPre d × (I × B), Q c s) := K'.comp ⟨E₂, E₂.continuous⟩
  have hF (t : I) (v : B) (p : WPre d) (hp : wat b p) : F (p,(t,v)) = mk c s := by
    rcases p with ⟨i,u⟩ | z
    · change u = b i at hp
      subst u
      change H i (t,mk (b i) v) = _
      rw [mk_left (b i) s v, hH]
    · rfl
  let J : C(W b × (I × B), Q c s) :=
    ⟨fun p => Quot.lift (fun u => F (u,p.2))
      (fun u v h => (hF p.2.1 p.2.2 u h.1).trans (hF p.2.1 p.2.2 v h.2).symm) p.1, by
        apply (isQuotientMap_quot_mk (r := wRel b)).continuous_lift_prod_left
        exact F.continuous⟩
  let L : C(I × (W b × B), Q c s) :=
    J.comp ⟨fun p => (p.2.1,p.1,p.2.2), by fun_prop⟩
  have hL (t : I) (v : B) : L (t,(wPt b,v)) = mk c s := rfl
  have hb (t : I) (p : W b × B) (hp : p.1 = wPt b ∨ p.2 = s) : L (t,p) = mk c s := by
    rcases p with ⟨w,v⟩
    rcases hp with hw | hv
    · change w = wPt b at hw; subst w; exact hL t v
    · change v = s at hv; subst v
      induction w using Quot.ind with
      | mk z =>
        rcases z with ⟨i,u⟩ | z
        · exact hs i t u
        · rfl
  refine ⟨mkHom (family (wPt b) s L (mk c s) hb) ?_ ?_ ?_⟩
  · intro q
    obtain ⟨w,v,rfl⟩ := mk_surj (wPt b) s q
    induction w using Quot.ind with
    | mk z =>
      rcases z with ⟨i,u⟩ | z
      · exact (H i).toHomotopy.map_zero_left (mk u v)
      · cases z
        change (mk c s : Q c s) = mk (f (wPt b)) v
        rw [hf]
        exact (mk_left c s v).symm
  · intro q
    obtain ⟨w,v,rfl⟩ := mk_surj (wPt b) s q
    induction w using Quot.ind with
    | mk z =>
      rcases z with ⟨i,u⟩ | z
      · exact (H i).toHomotopy.map_one_left (mk u v)
      · rfl
  · intro t
    exact (hL t s).trans (sm_base f hf s).symm

end OMA.WedgeStems

open OMA.WedgeStems

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_mo_407279_R1.H1 := by
  intro X Y _ _ _ _ _ _ _ _ _ _ x y f hf hw hs
  obtain ⟨m,s,l,d,b,e,g,he,hg,heg,_⟩ := hw
  let p : Susp x s := smash x s x s
  let q : Susp y s := smash y s y s
  let F : C(Susp x s, Susp y s) := sm s f hf
  have hF : F p = q := sm_base f hf s
  let T : C(W b,Susp y s) := F.comp e
  have hT : T (wPt b) = q := (congrArg F he).trans hF
  have ht (i : Fin l) : (T.comp (wIncl b i)) (b i) = q :=
    (congrArg T (wIncl_base b i)).trans hT
  have hi (i : Fin l) : StablyNull (b i) q (T.comp (wIncl b i)) :=
    hs m s F (fun _ _ => rfl) (d i) (b i) (e.comp (wIncl b i))
      ((congrArg e (wIncl_base b i)).trans he)
  obtain ⟨n,t,hts⟩ := commonStage (fun i => T.comp (wIncl b i)) ht hi
  obtain ⟨hW⟩ := wedge_null b T hT t hts
  let V : C(Susp x s,Susp y s) := F.comp (e.comp g)
  have hV : V p = q := (congrArg T hg).trans hT
  obtain ⟨hEg⟩ := heg
  have hVF : V.HomotopyRel F {p} :=
    whisker hEg (ContinuousMap.id _) F rfl
  have hn : NullAt F hF t := by
    have h1 : NullAt V hV t := by
      have H := whisker hW (sm t g hg) (ContinuousMap.id _) (sm_base g hg t)
      have hstart : (ContinuousMap.id _).comp ((sm t T hT).comp (sm t g hg)) = sm t V hV := by
        ext z
        obtain ⟨u,v,rfl⟩ := mk_surj p t z
        rfl
      exact ⟨H.cast hstart rfl⟩
    obtain ⟨h1⟩ := h1
    exact ⟨(sm_hom t hV hF hVF).symm.trans h1⟩
  obtain ⟨r,⟨P⟩⟩ := spherePack s t
  exact (stable_iff hf).2 ⟨m+n,r,merge hf P hn⟩

import OMAStatements.S_mo_500537

open OMA.S_mo_500537
open Function Set Topology

namespace OMA.P_mo_500537

variable {G : Type*} [Group G] {H : Subgroup G}
variable {X Y Z A : Type*} [MulAction H X] [MulAction H Y] [MulAction H Z] [MulAction H A]

lemma mk_eq {p q : G × X} : mk (H := H) p = mk q ↔
    ∃ h : H, q.1 = p.1 * (h : G) ∧ p.2 = h • q.2 :=
  ⟨@Quotient.exact _ (orbitSetoid H X) p q, @Quotient.sound _ (orbitSetoid H X) p q⟩

lemma coord_unique {g : G} {h k : H} (e : g * (h : G) = g * (k : G)) : h = k :=
  Subtype.ext (mul_left_cancel e)

lemma pred_iff [PartialOrder X] (hm : ∀ h : H, Monotone (fun x : X => h • x))
    (a b : G × X) : precedes (mk (H := H) a) (mk b) ↔
    ∃ h : H, b.1 = a.1 * (h : G) ∧ a.2 ≤ h • b.2 := by
  constructor
  · rintro ⟨g,x,y,hxy,ha,hb⟩
    obtain ⟨h,hh,hx⟩ := mk_eq.mp ha
    obtain ⟨k,hk,hy⟩ := mk_eq.mp hb
    refine ⟨h * k⁻¹, ?_, ?_⟩
    · change g = a.1 * (h : G) at hh
      change g = b.1 * (k : G) at hk
      rw [Subgroup.coe_mul, Subgroup.coe_inv, ← mul_assoc, ← hh, hk, mul_assoc,
        mul_inv_cancel, mul_one]
    · change a.2 = h • x at hx
      change b.2 = k • y at hy
      rw [hx,hy,mul_smul,inv_smul_smul]
      exact hm h hxy
  · rintro ⟨h,hg,hx⟩
    exact ⟨a.1,a.2,h • b.2,hx,rfl,mk_eq.mpr ⟨h⁻¹, by
      simp [hg, mul_assoc], by simp⟩⟩

lemma open_mk [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
    [ContinuousSMul H X] : IsOpenQuotientMap (mk (G := G) (H := H) (X := X)) := by
  have q : IsQuotientMap (mk (G := G) (H := H) (X := X)) :=
    isQuotientMap_quotient_mk'
  refine ⟨q.surjective,q.continuous,?_⟩
  intro U hU
  apply q.isOpen_preimage.mp
  have he : mk (G := G) (H := H) ⁻¹' (mk '' U) =
      ⋃ h : H, (fun p : G × X => (p.1 * (h : G), h⁻¹ • p.2)) ⁻¹' U := by
    ext p
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨v,hv,e⟩
      obtain ⟨h,hg,hx⟩ := mk_eq.mp e.symm
      refine ⟨h,?_⟩
      have ev : v = (p.1 * (h : G), h⁻¹ • p.2) :=
        Prod.ext hg (by rw [hx,inv_smul_smul])
      rwa [← ev]
    · rintro ⟨h,hp⟩
      exact ⟨_,hp,mk_eq.mpr ⟨h⁻¹,by simp [mul_assoc],rfl⟩⟩
  rw [he]
  exact isOpen_iUnion fun h => hU.preimage
    ((continuous_fst.mul continuous_const).prodMk (continuous_const.smul continuous_snd))

lemma cont_lift [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : ∀ h : H, ∀ x, f (h • x) = h • f x)
    (hc : Continuous f) : Continuous (lift (G := G) f hf) := by
  exact (continuous_quotient_mk'.comp (continuous_fst.prodMk (hc.comp continuous_snd))).quotient_lift _

lemma comp_bij (f : X → Z) (g : Y → Z) (hf : ∀ h : H, ∀ x, f (h • x) = h • f x)
    (hg : ∀ h : H, ∀ y, g (h • y) = h • g y) :
    Bijective (comparison (G := G) f g hf hg) := by
  constructor
  · intro p q
    induction p using Quotient.inductionOn with
    | _ p =>
      induction q using Quotient.inductionOn with
      | _ q =>
        intro e
        obtain ⟨h,he,hx⟩ := mk_eq.mp (congrArg (fun z => z.val.1) e)
        obtain ⟨k,ke,hy⟩ := mk_eq.mp (congrArg (fun z => z.val.2) e)
        have hk : h = k := coord_unique (he.symm.trans ke)
        subst k
        exact Quotient.sound ⟨h,he,Subtype.ext (Prod.ext hx hy)⟩
  · rintro ⟨⟨p,q⟩,e⟩
    induction p using Quotient.inductionOn with
    | _ p =>
      induction q using Quotient.inductionOn with
      | _ q =>
        obtain ⟨h,he,hx⟩ := mk_eq.mp e
        refine ⟨fiberMk f g hf hg (p.1, ⟨(p.2,h • q.2),by rw [hg]; exact hx⟩), ?_⟩
        apply Subtype.ext
        exact Prod.ext rfl (mk_eq.mpr ⟨h,he,rfl⟩)

lemma comparison_inv_cont [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [TopologicalSpace Y] [ContinuousSMul H X] [ContinuousSMul H Y]
    (f : X → Z) (g : Y → Z) (hf : ∀ h : H, ∀ x, f (h • x) = h • f x)
    (hg : ∀ h : H, ∀ y, g (h • y) = h • g y) :
    Continuous (Equiv.ofBijective _ (comp_bij (G := G) f g hf hg)).symm := by
  classical
  let E := Equiv.ofBijective _ (comp_bij (G := G) f g hf hg)
  let F := Prod.map (mk (G := G) (H := H) (X := X)) (mk (G := G) (H := H) (X := Y))
  let S : Set (Induced H X × Induced H Y) := {p | lift f hf p.1 = lift g hg p.2}
  have Q : IsOpenQuotientMap (S.restrictPreimage F) :=
    (open_mk.prodMap open_mk).restrictPreimage S
  change Continuous E.symm
  rw [← Q.continuous_comp_iff]
  have ex (p : F ⁻¹' S) : ∃ h : H, p.val.2.1 = p.val.1.1 * (h : G) ∧
      f p.val.1.2 = h • g p.val.2.2 := mk_eq.mp p.property
  let c (p : F ⁻¹' S) : H := ⟨p.val.1.1⁻¹ * p.val.2.1, by
    obtain ⟨h,he,_⟩ := ex p
    rw [he, ← mul_assoc, inv_mul_cancel, one_mul]
    exact h.property⟩
  have hc (p : F ⁻¹' S) : p.val.2.1 = p.val.1.1 * (c p : G) ∧
      f p.val.1.2 = c p • g p.val.2.2 := by
    obtain ⟨h,he,hx⟩ := ex p
    have hh : c p = h := Subtype.ext (by change _⁻¹ * _ = _; rw [he, ← mul_assoc, inv_mul_cancel, one_mul])
    simpa [hh] using And.intro he hx
  let N (p : F ⁻¹' S) : G × Fiber f g :=
    (p.val.1.1, ⟨(p.val.1.2,c p • p.val.2.2), by rw [hg]; exact (hc p).2⟩)
  have ce : Continuous c := by
    exact (((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).inv).mul
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  have cn : Continuous N := by
    apply Continuous.prodMk
    · exact continuous_fst.comp (continuous_fst.comp continuous_subtype_val)
    · exact ((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (ce.smul (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))).subtype_mk _
  have eq : E.symm ∘ S.restrictPreimage F = fiberMk f g hf hg ∘ N := by
    funext p
    apply E.injective
    rw [Function.comp_apply, E.apply_symm_apply]
    apply Subtype.ext
    exact Prod.ext rfl (mk_eq.mpr ⟨(c p)⁻¹,by
      change p.val.1.1 = p.val.2.1 * ((c p)⁻¹ : H)
      rw [(hc p).1]
      simp [mul_assoc],by change p.val.2.2 = (c p)⁻¹ • (c p • p.val.2.2); simp⟩)
  rw [eq]
  exact continuous_quotient_mk'.comp cn

end OMA.P_mo_500537

open OMA.P_mo_500537

theorem OMA.solution : type_of% @OMA.S_mo_500537.main := by
  intro G _ H X _ A _ _ _ _ _ _ _ _ hm s t hs ht rel thin identity hi hic comp hcomp hcc
  classical
  refine ⟨?_,?_,?_,⟨lift identity hi,cont_lift identity hi hic,fun _ _ => rfl⟩,?_⟩
  · let O : PartialOrder (Induced H X) :=
      { le := precedes
        le_refl := by
          intro a
          induction a using Quotient.inductionOn with
          | _ p => exact ⟨p.1,p.2,p.2,le_rfl,rfl,rfl⟩
        le_trans := by
          intro a b c
          induction a using Quotient.inductionOn with
          | _ a =>
            induction b using Quotient.inductionOn with
            | _ b =>
              induction c using Quotient.inductionOn with
              | _ c =>
                intro hab hbc
                obtain ⟨h,he,hx⟩ := (pred_iff hm a b).mp hab
                obtain ⟨k,ke,kx⟩ := (pred_iff hm b c).mp hbc
                exact (pred_iff hm a c).mpr ⟨h*k,by rw [ke,he,Subgroup.coe_mul,mul_assoc],
                  by rw [mul_smul]; exact hx.trans (hm h kx)⟩
        le_antisymm := by
          intro a b
          induction a using Quotient.inductionOn with
          | _ a =>
            induction b using Quotient.inductionOn with
            | _ b =>
              intro hab hba
              obtain ⟨h,he,hx⟩ := (pred_iff hm a b).mp hab
              obtain ⟨k,ke,kx⟩ := (pred_iff hm b a).mp hba
              have hk : k = h⁻¹ := coord_unique (ke.symm.trans (by simp [he,mul_assoc]))
              exact mk_eq.mpr ⟨h,he,le_antisymm hx (by simpa [hk] using hm h kx)⟩ }
    refine ⟨O,pred_iff hm,?_⟩
    intro g a b
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b =>
        intro e
        obtain ⟨h,he,hx⟩ := (pred_iff hm a b).mp e
        exact (pred_iff hm _ _).mpr ⟨h,by change g*b.1 = _; rw [he,mul_assoc],hx⟩
  · rw [← (IsOpenQuotientMap.id.prodMap open_mk).continuous_comp_iff]
    exact continuous_quotient_mk'.comp
      ((continuous_fst.mul (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd))
  · have B : Bijective (arrowToComparison s t hs ht rel) := by
      constructor
      · intro a b
        induction a using Quotient.inductionOn with
        | _ a =>
          induction b using Quotient.inductionOn with
          | _ b =>
            intro e
            obtain ⟨h,he,hx⟩ := mk_eq.mp (congrArg (fun z => z.val.1) e)
            obtain ⟨k,ke,hy⟩ := mk_eq.mp (congrArg (fun z => z.val.2) e)
            have hk : h = k := coord_unique (he.symm.trans ke)
            subst k
            exact mk_eq.mpr ⟨h,he,thin (Prod.ext (hx.trans (hs h _).symm) (hy.trans (ht h _).symm))⟩
      · rintro ⟨⟨a,b⟩,⟨g,x,y,hxy,ha,hb⟩⟩
        obtain ⟨c,hc,hd⟩ := (rel x y).mp hxy
        exact ⟨mk (g,c),Subtype.ext (Prod.ext (by change mk (g,s c) = a; rw [hc]; exact ha.symm)
          (by change mk (g,t c) = b; rw [hd]; exact hb.symm))⟩
    letI := comparisonTopology s t hs ht rel
    let E := Equiv.ofBijective _ B
    refine ⟨{ toEquiv := E
              continuous_toFun := continuous_coinduced_rng
              continuous_invFun := continuous_coinduced_dom.mpr (by
                change Continuous (E.symm ∘ E)
                simpa only [Equiv.symm_comp_self] using continuous_id) },fun _ => rfl⟩
  · let E := Equiv.ofBijective _ (comp_bij (G := G) t s ht hs)
    letI := fiberAction t s ht hs
    refine ⟨lift comp hcomp ∘ E.symm,(cont_lift comp hcomp hcc).comp
      (comparison_inv_cont t s ht hs),?_⟩
    intro p
    change lift comp hcomp (E.symm (E (fiberMk t s ht hs p))) = _
    rw [E.symm_apply_apply]
    rfl

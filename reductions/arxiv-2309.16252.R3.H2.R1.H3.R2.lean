import OMAReductions.R_arxiv_2309_16252_R3_H2_R1
import Mathlib

-- Reduction arxiv-2309.16252.R3.H2.R1.H3.R2
-- Credit: @magnusbjorklof
/-!
# Separating all large alternating coordinates, including repetitions

Take the full semisimple quotient with the alternating coordinates of
degrees at least 21 on one side and every other simple factor on the
other. A minimal lift of each coordinate axis is a Frattini cover and
needs at most d generators. The join maps onto the entire quotient.
This uses no simple two-generation theorem or bound on multiplicities.

H1 is the repeated-factor theorem in project note 2905300. H2 is the
remaining uniform cover problem. H3 is bounded conjugate generation
with the semisimple quotient displayed in two parts, in the spirit of
Nikolov and Segal, arXiv:1102.3037, Theorem 1.1.
-/
namespace OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R2
open Function Monoid

def H1 : Prop :=
  ∀ d : ℕ, ∃ (P : Type) (_ : Group P), Group.FG P ∧ commutator P = ⊤ ∧
    ∀ (G : Type) [Group G] [Finite G],
    (∃ s : Finset G, s.card ≤ d ∧ Subgroup.closure (s : Set G) = ⊤) →
    ∀ (I : Type) [Finite I] (n : I → ℕ), (∀ i, 21 ≤ n i) →
    ∀ p : G →* (∀ i, alternatingGroup (Fin (n i))),
    Surjective p → p.ker ≤ frattini G → ∃ q : P →* G, Surjective q

def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ (P : Type) (_ : Group P), Group.FG P ∧ commutator P = ⊤ ∧
    ∀ (G : Type) [Group G] [Finite G],
    (∃ s : Finset G, s.card ≤ d ∧ Subgroup.closure (s : Set G) = ⊤) →
    ∀ (J : Type) [Finite J] (S : J → Type) [∀ j, Group (S j)]
      [∀ j, Finite (S j)] [∀ j, IsSimpleGroup (S j)],
    (∀ j, commutator (S j) = ⊤) →
    (∀ j n, 21 ≤ n → ¬ Nonempty (S j ≃* alternatingGroup (Fin n))) →
    ∀ q : G →* (∀ j, S j), Surjective q → q.ker ≤ frattini G →
      ∃ f : P →* G, Surjective f

def H3 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ m : ℕ, ∀ (G : Type) [Group G] [Finite G],
    commutator G = ⊤ → (∃ s : Finset G, s.card ≤ d ∧ Subgroup.closure (s : Set G) = ⊤) →
    ∃ (I : Type) (_ : Finite I) (n : I → ℕ)
      (J : Type) (_ : Finite J) (S : J → Type) (_ : ∀ j, Group (S j))
      (_ : ∀ j, Finite (S j)) (_ : ∀ j, IsSimpleGroup (S j))
      (p : G →* (∀ i, alternatingGroup (Fin (n i)))) (q : G →* (∀ j, S j)),
      (∀ i, 21 ≤ n i) ∧ (∀ j, commutator (S j) = ⊤) ∧
      (∀ j k, 21 ≤ k → ¬ Nonempty (S j ≃* alternatingGroup (Fin k))) ∧
      Surjective (p.prod q) ∧ ∀ K : Subgroup G, K.map (p.prod q) = ⊤ →
        (∃ v : Finset G, v.card ≤ d+d ∧ Subgroup.closure (v : Set G) = K) →
        ∃ c : Fin m → G, (⨆ i, K.map (MulAut.conj (c i)).toMonoidHom) = ⊤

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2309.16252.R3.H2.R1.H3.R1.lean#L27-L89
-- The free product and minimal supplement lemmas are due to @Ethant35.

variable {Γ G Q : Type} [Group Γ] [Group G] [Group Q]

theorem copies_span (n : ℕ) (Γ : Type) [Group Γ] :
    (⨆ i : Fin n, (CoprodI.of (M := fun _ : Fin n => Γ) (i := i)).range) = ⊤ := by
  rw [← CoprodI.range_eq_iSup (fun _ : Fin n => Γ), CoprodI.lift_of']
  exact MonoidHom.range_eq_top.mpr surjective_id

theorem copies_fg (n : ℕ) (fg : Group.FG Γ) :
    Group.FG (CoprodI (fun _ : Fin n => Γ)) := by
  obtain ⟨s, hs, fs⟩ := Group.fg_iff.mp fg
  let f (i : Fin n) := CoprodI.of (M := fun _ : Fin n => Γ) (i := i)
  refine Group.fg_iff.mpr ⟨⋃ i, f i '' s, ?_, Set.finite_iUnion fun i => fs.image (f i)⟩
  apply top_unique
  rw [← copies_span n Γ]
  refine iSup_le fun i => ?_
  change (f i).range ≤ _
  rw [MonoidHom.range_eq_map, ← hs, MonoidHom.map_closure]
  exact Subgroup.closure_mono (Set.subset_iUnion (fun j => f j '' s) i)

theorem copies_perfect (n : ℕ) (hp : commutator Γ = ⊤) :
    commutator (CoprodI (fun _ : Fin n => Γ)) = ⊤ := by
  apply top_unique
  rw [← copies_span n Γ]
  refine iSup_le fun i => ?_
  let f := CoprodI.of (M := fun _ : Fin n => Γ) (i := i)
  change f.range ≤ _
  rw [MonoidHom.range_eq_map, ← hp, map_commutator_eq, commutator_def]
  exact Subgroup.commutator_mono le_top le_top

theorem copies_onto {m : ℕ} (f : Fin m → Γ →* G)
    (hf : (⨆ i, (f i).range) = ⊤) :
    ∃ p : CoprodI (fun _ : Fin m => Γ) →* G, Surjective p := by
  refine ⟨CoprodI.lift (M := fun _ : Fin m => Γ) f, MonoidHom.range_eq_top.mp ?_⟩
  rw [CoprodI.range_eq_iSup, hf]

/-- Choose a subgroup minimal among those mapping onto the prescribed subgroup. -/
theorem minimal_lift [Finite G] (p : G →* Q) (onto : Surjective p) (D : Subgroup Q) :
    ∃ L : Subgroup G, L.map p = D ∧
      ∀ K : Subgroup L, K.map (p.comp L.subtype) = D → K = ⊤ := by
  let A : Set (Subgroup G) := {L | L.map p = D}
  have hA : A.Nonempty := ⟨D.comap p, by
    change (D.comap p).map p = D
    rw [Subgroup.map_comap_eq, MonoidHom.range_eq_top.mpr onto, top_inf_eq]⟩
  obtain ⟨L, hL, hmin⟩ := (Set.toFinite A).exists_minimal hA
  refine ⟨L, hL, fun K hk => Subgroup.map_subtype_inj.mp ?_⟩
  rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  exact le_antisymm (Subgroup.map_subtype_le K) (hmin (show K.map L.subtype ∈ A from
    (K.map_map p L.subtype).trans hk) (Subgroup.map_subtype_le K))

theorem minimal_kernel {p : G →* Q}
    (hmin : ∀ K : Subgroup G, K.map p = p.range → K = ⊤) :
    p.ker ≤ frattini G := by
  simp only [frattini, Order.radical, le_iInf_iff]
  intro M hM
  by_contra hm
  have he : M ⊔ p.ker = ⊤ := hM.2 _ (lt_of_le_not_ge le_sup_left (fun h => hm (le_trans le_sup_right h)))
  have hmap : M.map p = p.range := by
    have h := congrArg (Subgroup.map p) he
    rw [Subgroup.map_sup, (Subgroup.map_eq_bot_iff p.ker).mpr le_rfl, sup_bot_eq,
      ← MonoidHom.range_eq_map] at h
    exact h
  exact hM.1 (hmin M hmap)

theorem conjugate_cover {m : ℕ} {K : Subgroup G} (f : Γ →* G) (hf : f.range = K)
    (c : Fin m → G) (hc : (⨆ i, K.map (MulAut.conj (c i)).toMonoidHom) = ⊤) :
    ∃ q : CoprodI (fun _ : Fin m => Γ) →* G, Surjective q := by
  apply copies_onto (fun i => (MulAut.conj (c i)).toMonoidHom.comp f)
  simpa only [MonoidHom.range_comp, hf] using hc

section Combine
open Subgroup
lemma combine {A B : Type} [Group A] [Group B]
    (af : Group.FG A) (ap : commutator A = ⊤)
    (bf : Group.FG B) (bp : commutator B = ⊤) :
    ∃ (D : Type) (_ : Group D), Group.FG D ∧ commutator D = ⊤ ∧
      ∀ (L : Type) [Group L] (u : A →* L) (v : B →* L),
        ∃ f : D →* L, f.range = u.range ⊔ v.range := by
  let F : Bool → Type := fun b => cond b A B
  let g : ∀ i, Group (F i) := fun i => by cases i <;> simp [F] <;> infer_instance
  have fg (i : Bool) : Group.FG (F i) := by cases i; exact bf; exact af
  have pf (i : Bool) : commutator (F i) = ⊤ := by cases i; exact bp; exact ap
  let e (i : Bool) := CoprodI.of (M := F) (i := i)
  have span : (⨆ i, (e i).range) = ⊤ := by
    rw [← CoprodI.range_eq_iSup F, CoprodI.lift_of']
    exact MonoidHom.range_eq_top.mpr surjective_id
  refine ⟨CoprodI F,inferInstance,?_,?_,?_⟩
  · choose s hs fs using fun i => Group.fg_iff.mp (fg i)
    refine Group.fg_iff.mpr ⟨⋃ i, e i '' s i, ?_, Set.finite_iUnion fun i => (fs i).image (e i)⟩
    apply top_unique
    rw [← span]
    refine iSup_le fun i => ?_
    rw [MonoidHom.range_eq_map, ← hs i, MonoidHom.map_closure]
    exact closure_mono (Set.subset_iUnion (fun j => e j '' s j) i)
  · apply top_unique
    rw [← span]
    refine iSup_le fun i => ?_
    rw [MonoidHom.range_eq_map, ← pf i, map_commutator_eq, commutator_def]
    exact Subgroup.commutator_mono le_top le_top
  intro L l u v
  let f : ∀ i, F i →* L := fun i => by cases i; exact v; exact u
  refine ⟨CoprodI.lift (M := F) f, ?_⟩
  rw [CoprodI.range_eq_iSup]
  apply le_antisymm
  · apply iSup_le
    intro i
    cases i
    · exact le_sup_right
    · exact le_sup_left
  exact sup_le (le_iSup (fun i => (f i).range) true) (le_iSup (fun i => (f i).range) false)
end Combine
section Axes
open Subgroup

/-- A minimal supplement in the kernel of the opposite projection.
An arbitrary generating list in the ambient group gives a generating
list of the same size in this Frattini cover. -/
theorem axis {X Y : Type} [Group X] [Group Y] [Finite G] {d : ℕ}
    (gen : ∃ s : Finset G, s.card ≤ d ∧ closure (s : Set G) = ⊤)
    (p : G →* X) (q : G →* Y) (onto : ∀ x, ∃ t, p t = x ∧ q t = 1) :
    ∃ (L : Type) (_ : Group L) (_ : Finite L) (u : L →* G),
      (∃ s : Finset L, s.card ≤ d ∧ closure (s : Set L) = ⊤) ∧
      Surjective (p.comp u) ∧ (p.comp u).ker ≤ frattini L ∧ ∀ x, q (u x) = 1 := by
  classical
  let r := p.comp q.ker.subtype
  have hr : Surjective r := by
    intro x
    obtain ⟨t,ht,ht'⟩ := onto x
    exact ⟨⟨t,ht'⟩,ht⟩
  obtain ⟨K,hK,hm⟩ := minimal_lift r hr ⊤
  let u := q.ker.subtype.comp K.subtype
  let a := p.comp u
  have top : a.range = ⊤ := by
    change (r.comp K.subtype).range = ⊤
    rw [MonoidHom.range_comp,range_subtype,hK]
  have ha := MonoidHom.range_eq_top.mp top
  refine ⟨K,inferInstance,inferInstance,u,?_,ha,
    minimal_kernel (fun D e => hm D (e.trans top)),fun x => x.val.property⟩
  obtain ⟨s,hs,hh⟩ := gen
  choose v hv using fun l => ha (p l)
  refine ⟨s.image v,Finset.card_image_le.trans hs,hm _ ?_⟩
  change (closure ((s.image v : Finset K) : Set K)).map a = ⊤
  rw [MonoidHom.map_closure,Finset.coe_image,Set.image_image]
  change closure ((fun l => a (v l)) '' (s : Set G)) = ⊤
  simp only [hv]
  have sur : Surjective p := fun x => by
    obtain ⟨t,e,_⟩ := onto x
    exact ⟨t,e⟩
  rw [← MonoidHom.map_closure,hh,Subgroup.map_top_of_surjective p sur]

lemma joinSize {L M : Type} [Group L] [Group M] {d : ℕ}
    (u : L →* G) (v : M →* G)
    (hu : ∃ s : Finset L, s.card ≤ d ∧ closure (s : Set L) = ⊤)
    (hv : ∃ s : Finset M, s.card ≤ d ∧ closure (s : Set M) = ⊤) :
    ∃ s : Finset G, s.card ≤ d+d ∧ closure (s : Set G) = u.range ⊔ v.range := by
  classical
  obtain ⟨s,hs,h⟩ := hu
  obtain ⟨t,ht,k⟩ := hv
  refine ⟨s.image u ∪ t.image v,(Finset.card_union_le ..).trans
    (Nat.add_le_add (Finset.card_image_le.trans hs) (Finset.card_image_le.trans ht)),?_⟩
  rw [Finset.coe_union,Finset.coe_image,Finset.coe_image,Subgroup.closure_union,
    ← MonoidHom.map_closure,← MonoidHom.map_closure,h,k,← MonoidHom.range_eq_map,
    ← MonoidHom.range_eq_map]

lemma joinOnto {X Y L M : Type} [Group X] [Group Y] [Group L] [Group M]
    (p : G →* X) (q : G →* Y) (u : L →* G) (v : M →* G)
    (hu : Surjective (p.comp u)) (hv : Surjective (q.comp v))
    (zu : ∀ x, q (u x) = 1) (zv : ∀ y, p (v y) = 1) :
    (u.range ⊔ v.range).map (p.prod q) = ⊤ := by
  apply top_unique
  rintro ⟨x,y⟩ _
  obtain ⟨l,hl⟩ := hu x
  obtain ⟨m,hm⟩ := hv y
  have a : u l ∈ u.range ⊔ v.range := (show u.range ≤ _ from le_sup_left) ⟨l,rfl⟩
  have b : v m ∈ u.range ⊔ v.range := (show v.range ≤ _ from le_sup_right) ⟨m,rfl⟩
  refine ⟨u l * v m,mul_mem a b,Prod.ext ?_ ?_⟩
  · change p (u l * v m) = x
    rw [map_mul,zv,mul_one]
    exact hl
  change q (u l * v m) = y
  rw [map_mul,zu,one_mul]
  exact hm

end Axes

set_option maxHeartbeats 1200000 in
theorem universal (alt : H1) (rest : H2) (bounded : H3) (d : ℕ) (hd : 2 ≤ d) :
    ∃ (D : Type) (_ : Group D), Group.FG D ∧ commutator D = ⊤ ∧
      ∀ (T : Type) [Group T] [Finite T], commutator T = ⊤ →
        (∃ s : Finset T, s.card ≤ d ∧ Subgroup.closure (s : Set T) = ⊤) →
        ∃ g : D →* T, Surjective g := by
  obtain ⟨A,ga,af,ap,ha⟩ := alt d
  obtain ⟨B,gb,bf,bp,hb⟩ := rest d hd
  obtain ⟨D,gd,df,dp,attach⟩ := combine af ap bf bp
  obtain ⟨m,test⟩ := bounded d hd
  refine ⟨CoprodI (fun _ : Fin m => D),inferInstance,copies_fg m df,copies_perfect m dp,?_⟩
  intro T gT ft perf gen
  obtain ⟨I,fi,n,J,fj,S,gs,fs,ss,p,q,hn,hp,exclude,onto,cover⟩ := test T perf gen
  obtain ⟨L,gl,fl,u,lg,pu,ku,qu⟩ := axis gen p q (fun x => by
    obtain ⟨t,e⟩ := onto (x,1)
    exact ⟨t,congrArg Prod.fst e,congrArg Prod.snd e⟩)
  obtain ⟨M,gm,fm,v,mg,qv,kv,pv⟩ := axis gen q p (fun y => by
    obtain ⟨t,e⟩ := onto (1,y)
    exact ⟨t,congrArg Prod.snd e,congrArg Prod.fst e⟩)
  obtain ⟨a,sa⟩ := ha L lg I n hn (p.comp u) pu ku
  obtain ⟨b,sb⟩ := hb M mg J S hp exclude (q.comp v) qv kv
  obtain ⟨c,hc⟩ := cover _ (joinOnto p q u v pu qv qu pv) (joinSize u v lg mg)
  obtain ⟨g,hg⟩ := attach T (u.comp a) (v.comp b)
  rw [MonoidHom.range_comp,MonoidHom.range_comp,MonoidHom.range_eq_top.mpr sa,
    MonoidHom.range_eq_top.mpr sb,← MonoidHom.range_eq_map,← MonoidHom.range_eq_map] at hg
  exact conjugate_cover g hg c hc

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2309.16252.R3.H2.R1.H3.R1.lean#L477-L543
-- Finite quotient word transfer adapted from @Ethant35.
/-- A single finite list of ordinary derived words for all images of the source. -/
theorem source_words (fg : Group.FG Γ) (hp : commutator Γ = ⊤) :
    ∃ (n : ℕ) (w : Fin n → commutator (FreeGroup (Fin n)))
      (p : FreeGroup (Fin n) →* Γ), Surjective p ∧
        ∀ i, p (FreeGroup.of i) = p (w i).val := by
  classical
  obtain ⟨α, fin, f, hf⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp fg
  obtain ⟨n, ⟨e⟩⟩ := fin.exists_equiv_fin α
  let p := f.comp (FreeGroup.freeGroupCongr e).symm.toMonoidHom
  have hs : Surjective p := hf.comp (FreeGroup.freeGroupCongr e).symm.surjective
  have full : (commutator (FreeGroup (Fin n))).map p = ⊤ := by
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hs, ← commutator_def, hp]
  have step (i : Fin n) : ∃ z : commutator (FreeGroup (Fin n)), p (FreeGroup.of i) = p z.val := by
    have ht : p (FreeGroup.of i) ∈ (commutator (FreeGroup (Fin n))).map p := by
      rw [full]
      exact Subgroup.mem_top _
    obtain ⟨x, hx, he⟩ := ht
    exact ⟨⟨x, hx⟩, he.symm⟩
  choose w hw using step
  exact ⟨n,w,p,hs,hw⟩

/-- An open normal quotient is discrete, so all its elements are hit by
the abstract subgroup generated by a dense finite generating set. -/
theorem project_generators (P : ProfiniteGrp.{0}) (s : Finset P)
    (h : Dense (Subgroup.closure (s : Set P) : Set P)) (U : OpenNormalSubgroup P) :
    ∃ t : Finset (P ⧸ U.toSubgroup), t.card ≤ s.card ∧
      Subgroup.closure (t : Set (P ⧸ U.toSubgroup)) = ⊤ := by
  classical
  let p := QuotientGroup.mk' U.toSubgroup
  let _ : DiscreteTopology (P ⧸ U.toSubgroup) :=
    QuotientGroup.discreteTopology U.toOpenSubgroup.isOpen
  refine ⟨s.image p, Finset.card_image_le, ?_⟩
  rw [Finset.coe_image, ← MonoidHom.map_closure]
  let L := Subgroup.closure (s : Set P)
  have hc : Continuous p := QuotientGroup.continuous_mk
  have closed : IsClosed (p ⁻¹' (L.map p : Set (P ⧸ U.toSubgroup))) :=
    (isClosed_discrete _).preimage hc
  have sub : (L : Set P) ⊆ p ⁻¹' (L.map p : Set (P ⧸ U.toSubgroup)) :=
    fun x hx => ⟨x, hx, rfl⟩
  apply top_unique
  intro y _
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective U.toSubgroup y
  exact (closure_minimal sub closed) (h x)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2309_16252_R3_H2_R1.H3 := by
  classical
  intro alt rest bounded P gen hp
  obtain ⟨s, hs⟩ := gen
  obtain ⟨A, gA, fg, perf, cov⟩ := universal alt rest bounded (s.card + 2) (by omega)
  obtain ⟨n, w, f, hf, hw⟩ := source_words fg perf
  refine ⟨n, Finset.univ.image w, ?_⟩
  intro U
  let _ : DiscreteTopology (P ⧸ U.toSubgroup) :=
    QuotientGroup.discreteTopology U.toOpenSubgroup.isOpen
  obtain ⟨t, ht, hcl⟩ := project_generators P s hs U
  have hq : commutator (P ⧸ U.toSubgroup) = ⊤ := by
    let _ : Group.IsPerfect P := ⟨hp⟩
    exact Group.IsPerfect.commutator_eq_top
  obtain ⟨g,hg⟩ := cov (P ⧸ U.toSubgroup) hq ⟨t, by omega, hcl⟩
  let q (i : Fin n) := g (f (FreeGroup.of i))
  have eq : FreeGroup.lift q = g.comp f := FreeGroup.ext_hom _ _ fun _ => FreeGroup.lift_apply_of
  refine ⟨q, ?_, fun i => ⟨w i, Finset.mem_image_of_mem w (Finset.mem_univ i), ?_⟩⟩
  · rw [eq]
    exact hg.comp hf
  · rw [eq]
    exact congrArg g (hw i).symm
end OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R2

import OMAReductions.R_arxiv_2309_16252_R3_H2_R1_H3_R1_H2_R2

/-!
# Simultaneous conjugate generation across arbitrary nilpotent layers
-- Credit: @magnusbjorklof

Use all words of length h in the generators and identity. For a supplement K,
joining K to its conjugates by the generators crosses one layer. Indeed,
after adjoining the derived group of the layer, the resulting subgroup
is normalized by every generator. Its quotient is abelian, hence trivial.
In the finite nilpotent quotient of the layer, any proper image lies in a
normal maximal subgroup containing its commutator group. This removes
the derived group from the generating list. Iterate without changing the
alphabet for different choices of K or the series.

Related single-layer statements on the LTS wiki, unverified as of writing,
are declarations 2470224 and 2377237. This proof is independent.
-/
namespace LayerLift

open Function Subgroup
open scoped commutatorElement
variable {G : Type} [Group G]

theorem nil_lift {N J : Subgroup G} [N.Normal]
    {A : Type} [Group A] [Finite A] [Group.IsNilpotent A]
    (p : N →* A) (onto : Surjective p) (inside : ∀ x : N, p x = 1 → (x : G) ∈ J)
    (h : J ⊔ ⁅N,N⁆ = ⊤) : J = ⊤ := by
  have full : (J.subgroupOf N).map p = ⊤ := by
    rcases eq_top_or_exists_le_coatom ((J.subgroupOf N).map p) with hit|⟨M,hm,le⟩
    · exact hit
    have : M.Normal := NormalizerCondition.normal_of_coatom M
      Group.normalizerCondition_of_isNilpotent hm
    obtain ⟨a,ha⟩ : ∃ a : A, a ∉ M := by
      by_contra! no
      exact hm.1 ((M.eq_top_iff').mpr no)
    have all : M ⊔ zpowers a = ⊤ := hm.2 _
      (lt_of_le_not_ge le_sup_left (fun h => ha (zpowers_le.mp (le_sup_right.trans h))))
    have derived : _root_.commutator A ≤ M :=
      Subgroup.Normal.commutator_le_of_self_sup_commutative_eq_top all inferInstance
    have incl : _root_.commutator N ≤ M.comap p := by
      apply commutator_le.mpr
      intro x _ y _
      change p ⁅x,y⁆ ∈ M
      rw [map_commutatorElement]
      exact derived (commutator_mem_commutator (mem_top _) (mem_top _))
    apply False.elim
    apply ha
    obtain ⟨x,rfl⟩ := onto a
    obtain ⟨j,hj,z,hz,e⟩ := mem_sup_of_normal_right.mp
      (show (x : G) ∈ J ⊔ ⁅N,N⁆ by rw [h]; trivial)
    rw [← map_subtype_commutator] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    have hx : (x * y⁻¹ : N) ∈ J.subgroupOf N := by
      change (x : G) * (y : G)⁻¹ ∈ J
      change j * (y : G) = (x : G) at e
      rw [← e,mul_inv_cancel_right]
      exact hj
    have first : p (x * y⁻¹) ∈ M := le ⟨_,hx,rfl⟩
    simpa only [← map_mul,inv_mul_cancel_right] using M.mul_mem first (show p y ∈ M from incl hy)
  have sub : N ≤ J := by
    intro x hx
    obtain ⟨y,hy,eq⟩ := mem_map.mp (show p ⟨x,hx⟩ ∈ (J.subgroupOf N).map p by rw [full]; trivial)
    have t := inside (⟨x,hx⟩ * y⁻¹) (by rw [map_mul,map_inv,eq,mul_inv_cancel])
    change x * (y : G)⁻¹ ∈ J at t
    simpa only [inv_mul_cancel_right] using J.mul_mem t (show (y : G) ∈ J from hy)
  exact (sup_eq_left.mpr ((commutator_le_left N N).trans sub)).symm.trans h

/-- Every generator normalizes the intermediate subgroup once the
derived subgroup of the layer and the generator conjugates are present. -/
theorem one_step [Finite G] (perfect : _root_.commutator G = ⊤)
    (s : Finset G) (gen : closure (s : Set G) = ⊤)
    (K N J : Subgroup G) [N.Normal] (cov : K ⊔ N = ⊤)
    (base : K ≤ J) (derived : ⁅N,N⁆ ≤ J)
    (images : ∀ x ∈ s, K.map (MulAut.conj x).toMonoidHom ≤ J) : J = ⊤ := by
  have split (x : G) : ∃ k ∈ K, ∃ n ∈ N, k * n = x :=
    mem_sup_of_normal_right.mp (show x ∈ K ⊔ N by rw [cov]; trivial)
  have normal : J.Normal := by
    apply normalizer_eq_top_iff.mp
    apply top_unique
    rw [← gen,closure_le]
    intro x hx
    apply mem_normalizer_iff_map_conj_eq.mpr
    refine eq_of_le_of_card_ge ?_ (card_map_of_injective (MulAut.conj x).injective).ge
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨b,hb,z,hz,rfl⟩ := split y
    have zj := (J.mul_mem_cancel_left (base hb)).mp hy
    rw [map_mul]
    refine J.mul_mem (images x hx ⟨b,hb,rfl⟩) ?_
    obtain ⟨k,hk,n,hn,rfl⟩ := split x
    have nzn : n * z * n⁻¹ ∈ J := by
      have aux := derived (commutator_mem_commutator hn hz)
      rw [commutatorElement_def] at aux
      exact (J.mul_mem_cancel_right (J.inv_mem zj)).mp aux
    change k * n * z * (k * n)⁻¹ ∈ J
    simpa only [mul_inv_rev,mul_assoc] using J.mul_mem (J.mul_mem (base hk) nzn)
      (J.inv_mem (base hk))
  let p := QuotientGroup.mk' J
  have lift (x : G) : ∃ n ∈ N, p x = p n := by
    obtain ⟨k,hk,n,hn,rfl⟩ := split x
    have e : p k = 1 := (QuotientGroup.eq_one_iff _).mpr (base hk)
    exact ⟨n,hn,by rw [map_mul,e,one_mul]⟩
  apply top_unique
  rw [← perfect]
  apply commutator_le.mpr
  intro x _ y _
  obtain ⟨a,ha,ea⟩ := lift x
  obtain ⟨b,hb,eb⟩ := lift y
  have e : p ⁅a,b⁆ = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (derived (commutator_mem_commutator ha hb))
  apply (QuotientGroup.eq_one_iff _).mp
  change p ⁅x,y⁆ = 1
  rw [map_commutatorElement,ea,eb,← map_commutatorElement,e]

/-- Pad the identity and the generators to a list of the prescribed size. -/
theorem letters {d : ℕ} (s : Finset G) (card : s.card ≤ d) :
    ∃ a : Fin (d+1) → G, (∃ i, a i = 1) ∧ ∀ x ∈ s, ∃ i, a i = x := by
  classical
  let t := insert (1 : G) s
  have ht : t.card ≤ d+1 := (Finset.card_insert_le ..).trans (Nat.succ_le_succ card)
  obtain ⟨e : t ↪ Fin (d+1)⟩ := Embedding.nonempty_of_card_le
    (by simpa using ht : Fintype.card t ≤ Fintype.card (Fin (d+1)))
  let a := extend e (fun x : t => (x : G)) (fun _ => 1)
  have hit (x : G) (hx : x ∈ t) : ∃ i, a i = x :=
    ⟨e ⟨x,hx⟩,e.injective.extend_apply _ _ ⟨x,hx⟩⟩
  exact ⟨a,hit 1 (Finset.mem_insert_self _ _),fun x hx => hit x (Finset.mem_insert_of_mem hx)⟩

/-- All words of length h in this padded alphabet form a common list,
independent of the choice of supplement and of the normal series. -/
theorem tower :
  ∀ (d h : ℕ) (G : Type) [Group G] [Finite G], _root_.commutator G = ⊤ →
    (∃ s : Finset G, s.card ≤ d ∧ Subgroup.closure (s : Set G) = ⊤) →
    ∃ c : Fin ((d+1)^h) → G, ∀ (K : Subgroup G) (N : ℕ → Subgroup G),
      N 0 = ⊥ → (∀ i, (N i).Normal) → (∀ i < h, N i ≤ N (i+1)) →
      (∀ i < h, ∃ (A : Type) (_ : Group A) (_ : Finite A) (_ : Group.IsNilpotent A)
        (p : N (i+1) →* A), Surjective p ∧ ∀ x : N (i+1), p x = 1 → (x : G) ∈ N i) →
      K ⊔ N h = ⊤ → (⨆ i, K.map (MulAut.conj (c i)).toMonoidHom) = ⊤ := by
  classical
  rintro d h G _ _ perf ⟨s,hs,gen⟩
  obtain ⟨a,⟨idx,eid⟩,lettersHit⟩ := letters s hs
  induction h with
  | zero =>
    refine ⟨fun _ => 1,?_⟩
    intro K N z _ _ _ cov
    rw [z,sup_bot_eq] at cov
    apply top_unique
    refine le_trans ?_ (le_iSup (fun _ : Fin ((d+1)^0) =>
      K.map (MulAut.conj (1:G)).toMonoidHom) ⟨0,by simp⟩)
    intro x _
    exact ⟨x,by rw [cov]; trivial,by simp⟩
  | succ h ih =>
    obtain ⟨c,hc⟩ := ih
    rw [pow_succ]
    let e : Fin ((d+1)^h) × Fin (d+1) ≃ Fin ((d+1)^h*(d+1)) := finProdFinEquiv
    let t := fun z => c (e.symm z).1 * a (e.symm z).2
    refine ⟨t,?_⟩
    intro K N z normal mono layers cov
    have norm : (N (h+1)).Normal := normal _
    let L := ⨆ j, K.map (MulAut.conj (a j)).toMonoidHom
    have inc (j) : K.map (MulAut.conj (a j)).toMonoidHom ≤ L :=
      le_iSup (fun u => K.map (MulAut.conj (a u)).toMonoidHom) j
    have base : K ≤ L := fun x hx => inc idx ⟨x,hx,by simp [eid]⟩
    let J := L ⊔ N h
    have full : J ⊔ ⁅N (h+1), N (h+1)⁆ = ⊤ := by
      refine one_step perf s gen K (N (h+1)) _ cov
        ((base.trans le_sup_left).trans le_sup_left) le_sup_right ?_
      intro x hx
      obtain ⟨j,rfl⟩ := lettersHit x hx
      exact ((inc j).trans le_sup_left).trans le_sup_left
    obtain ⟨A,gA,fA,nA,p,sur,inside⟩ := layers h (Nat.lt_succ_self h)
    have step : J = ⊤ := nil_lift p sur (fun x hx => (show N h ≤ J from le_sup_right) (inside x hx)) full
    have built := hc L N z normal (fun i hi => mono i (Nat.lt_succ_of_lt hi))
      (fun i hi => layers i (Nat.lt_succ_of_lt hi)) step
    apply top_unique
    rw [← built]
    apply iSup_le
    intro i
    unfold L
    rw [Subgroup.map_iSup]
    apply iSup_le
    intro j
    refine le_trans ?_ (le_iSup (fun u => K.map (MulAut.conj (t u)).toMonoidHom) (e (i,j)))
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,by simp only [t,Equiv.symm_apply_apply]; simp [MulAut.conj_apply,mul_assoc]⟩

end LayerLift

theorem OMA.solution : OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R1_H2_R2.H1 := by
  exact LayerLift.tower

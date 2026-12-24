import OMAStatements.S_mo_509760

namespace MO509760

open Subgroup
open scoped commutatorElement

variable {G Q : Type} [Group G] [Group Q]

/-- The common-square obstruction for the scaled Heisenberg generators. -/
theorem square_obstruction {E I : Type} [Group E] [Fintype E] [Fintype I]
    (hsize : Fintype.card E < Fintype.card I)
    (a b : I → Q) (z : Q)
    (diag : ∀ i, ⁅a i, b i⁆ = z ^ 2) (off : ∀ i j, i ≠ j → ⁅a i, b j⁆ = 1)
    (f : Q →* E) : f z ^ 2 = 1 := by
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => f (a i)) hsize
  change f (a i) = f (a j) at he
  rw [← map_pow, ← diag j, map_commutatorElement, ← he, ← map_commutatorElement,
    off i j hij, map_one]

/-- Given a finite-index subgroup, the projection has no section over it. -/
def NoSection (π : G →* Q) : Prop :=
  ∀ D : Subgroup Q, D.FiniteIndex → ∀ s : D →* G, π.comp s ≠ D.subtype

theorem noSection_of_tests {E I : Type} [Group E] [Fintype E] [Fintype I]
    (π : G →* Q) (hsize : Fintype.card E < Fintype.card I)
    (tests : ∀ D : Subgroup Q, D.FiniteIndex →
      ∃ H : Subgroup Q, H ≤ D ∧ ∃ (a b : I → H) (z : H) (ev : H.comap π →* E),
        (∀ i, ⁅a i, b i⁆ = z ^ 2) ∧ (∀ i j, i ≠ j → ⁅a i, b j⁆ = 1) ∧
        ∀ g : H.comap π, π g = z → ev g ^ 2 ≠ 1) :
    NoSection π := by
  intro D hD s hs
  obtain ⟨H, hHD, a, b, z, ev, diag, off, bad⟩ := tests D hD
  let t := s.comp (inclusion hHD)
  have ht (u : H) : π (t u) = u := DFunLike.congr_fun hs (inclusion hHD u)
  let f := t.codRestrict (H.comap π) fun u => mem_comap.mpr ((ht u).symm ▸ u.property)
  exact bad (f z) (ht z) (square_obstruction hsize a b z diag off (ev.comp f))

theorem finiteIndex_map_of_range (f : G →* Q) (hf : f.range.FiniteIndex)
    (U : Subgroup G) (hu : U.FiniteIndex) : (U.map f).FiniteIndex := by
  rw [finiteIndex_iff, index_map]
  exact mul_ne_zero (finiteIndex_of_le (show U ≤ U ⊔ f.ker from le_sup_left)).index_ne_zero
    hf.index_ne_zero

theorem separate_kernel [Group.ResiduallyFinite G] (f : G →* Q) [Finite f.ker] :
    ∃ U : Subgroup G, U.FiniteIndex ∧ Function.Injective (f.comp U.subtype) := by
  classical
  let B := {g : f.ker // g.val ≠ 1}
  have sep (x : B) : ∃ U : Subgroup G, U.FiniteIndex ∧ x.val.val ∉ U :=
    Group.residuallyFinite_iff_exists_finiteIndex.mp inferInstance _ x.property
  choose T hT avoid using sep
  refine ⟨⨅ x, T x, finiteIndex_iInf hT, (MonoidHom.ker_eq_bot_iff _).mp ?_⟩
  apply (eq_bot_iff_forall _).mpr
  intro x hx
  apply Subtype.ext
  change x.val = 1
  by_contra hne
  let y : B := ⟨⟨x.val, hx⟩, hne⟩
  exact avoid y (mem_iInf.mp x.property y)

theorem NoSection.obstruct [Group.ResiduallyFinite G] {π : G →* Q}
    (h : NoSection π) (L : Subgroup G)
    (hi : (π.comp L.subtype).range.FiniteIndex)
    (hk : Finite (π.comp L.subtype).ker) : False := by
  let f := π.comp L.subtype
  obtain ⟨U, hu, hj⟩ := separate_kernel f
  have hi' : (f.comp U.subtype).range.FiniteIndex := by
    rw [MonoidHom.range_comp, range_subtype]
    exact finiteIndex_map_of_range f hi U hu
  let e := MonoidHom.ofInjective hj
  apply h _ hi' ((L.subtype.comp U.subtype).comp e.symm.toMonoidHom)
  ext x
  exact congrArg Subtype.val (e.apply_symm_apply x)

/-- Perfect subgroups of sections lie in the image of the kernel. -/
theorem perfect_le_kernel_image [Group.IsSolvable Q] {R : Type} [Group R] (π : G →* Q)
    (q : G →* R) (hq : Function.Surjective q) (P : Subgroup R) [Group.IsPerfect P] :
    P ≤ π.ker.map q := by
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := Q)
  have hP := map_derivedSeries_le_derivedSeries P.subtype n
  rw [Group.IsPerfect.derivedSeries_eq_top, ← MonoidHom.range_eq_map, range_subtype] at hP
  have hπ := map_derivedSeries_le_derivedSeries π n
  rw [hn, le_bot_iff, Subgroup.map_eq_bot_iff] at hπ
  exact hP.trans ((derivedSeries_le_map_derivedSeries hq n).trans (map_mono hπ))

/-- Every nontrivial normal quotient of every finite-index subgroup
has finite image of the kernel. -/
def SmallImages (π : G →* Q) : Prop :=
  ∀ F : Subgroup G, F.FiniteIndex → ∀ N : Subgroup F, ∀ [N.Normal], N ≠ ⊥ →
    Finite ((π.comp F.subtype).ker.map (QuotientGroup.mk' N))

theorem finite_kernel_on_complement {P L : Subgroup G} [P.Normal] (hd : Disjoint P L)
    (π : G →* Q) [Finite (π.ker.map (QuotientGroup.mk' P))] :
    Finite (π.comp L.subtype).ker := by
  let f : (π.comp L.subtype).ker → π.ker.map (QuotientGroup.mk' P) :=
    fun x => ⟨QuotientGroup.mk' P x.val.val, x.val.val, x.property, rfl⟩
  apply Finite.of_injective f
  intro x y hxy
  have he : (QuotientGroup.mk' P) x.val.val = (QuotientGroup.mk' P) y.val.val :=
    congrArg Subtype.val hxy
  have hm : x.val.val⁻¹ * y.val.val ∈ P := by
    rw [← QuotientGroup.ker_mk' P, MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
  exact Subtype.ext (Subtype.ext (eq_of_inv_mul_eq_one
    (disjoint_def.mp hd hm (L.mul_mem (L.inv_mem x.val.property) y.val.property))))

theorem no_split_section [Group.ResiduallyFinite G] [Group.IsSolvable Q]
    (π : G →* Q) (surj : Function.Surjective π) (small : SmallImages π) (obs : NoSection π)
    (F : Subgroup G) (hF : F.FiniteIndex) (N : Subgroup F) [N.Normal]
    (P L : Subgroup (F ⧸ N)) [P.Normal] [Infinite P] [Group.IsPerfect P]
    (hs : P.IsComplement' L) : False := by
  let q := QuotientGroup.mk' N
  let p := π.comp F.subtype
  have hq := QuotientGroup.mk'_surjective N
  have hp : P ≤ p.ker.map q := perfect_le_kernel_image p q hq P
  have hN : N = ⊥ := by
    by_contra hn
    have := small F hF N hn
    exact Infinite.not_finite (Finite.of_injective (inclusion hp) (inclusion_injective hp))
  have inj : Function.Injective q := (MonoidHom.ker_eq_bot_iff _).mp
    ((QuotientGroup.ker_mk' N).trans hN)
  let A := P.comap q
  let B := L.comap q
  have hAB : A ⊔ B = ⊤ := by
    rw [comap_sup_eq q P L hq, hs.sup_eq_top, comap_top]
  have hdis : Disjoint A B := by
    apply disjoint_def.mpr
    intro x hx hy
    apply inj
    rw [map_one]
    exact disjoint_def.mp hs.disjoint hx hy
  have ha : A ≤ p.ker := by
    intro x hx
    obtain ⟨y, hy, he⟩ := hp hx
    exact inj he ▸ hy
  have hne : A ≠ ⊥ := by
    intro he
    have hbot : P = ⊥ := by
      rw [← map_comap_eq_self_of_surjective hq P]
      change A.map q = ⊥
      rw [he, Subgroup.map_bot]
    exact Infinite.not_finite (α := P) (by rw [hbot]; infer_instance)
  have := small F hF A hne
  have hk := finite_kernel_on_complement hdis p
  have hi : (p.comp B.subtype).range.FiniteIndex := by
    rw [MonoidHom.range_comp, range_subtype, ← sup_bot_eq (B.map p),
      ← A.map_eq_bot_iff.mpr ha, sup_comm, ← Subgroup.map_sup, hAB, ← MonoidHom.range_eq_map,
      MonoidHom.range_comp, range_subtype]
    exact finiteIndex_map_of_range π (by rw [π.range_eq_top_of_surjective surj]; infer_instance)
      F hF
  let T := B.map F.subtype
  have ht : (π.comp T.subtype).range.FiniteIndex := by
    rw [MonoidHom.range_comp, range_subtype, map_map]
    rw [MonoidHom.range_comp, range_subtype] at hi
    exact hi
  apply obs.obstruct T ht
  have lift (x : (π.comp T.subtype).ker) :
      ∃ y : (p.comp B.subtype).ker, F.subtype y.val.val = x.val.val := by
    obtain ⟨z, hz, he⟩ := x.val.property
    refine ⟨⟨⟨z, hz⟩, ?_⟩, he⟩
    change π (F.subtype z) = 1
    rw [he]
    exact x.property
  choose u hu using lift
  exact Finite.of_injective u fun x y he =>
    Subtype.ext (Subtype.ext ((hu x).symm.trans (he ▸ hu y)))

end MO509760

open OMA.S_mo_509760 in
theorem MO509760.counterexample_of_projection {G Q : Type} [Group G] [Group Q]
    [Group.FG G] [Group.ResiduallyFinite G] [Group.IsSolvable Q]
    (π : G →* Q) (surj : Function.Surjective π) [Infinite π.ker] [Group.IsPerfect π.ker]
    (h : ℕ) (proper : ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ →
      VirtuallyNilpotentWithHirschBound (G ⧸ N) h)
    (small : MO509760.SmallImages π) (obs : MO509760.NoSection π) :
    ¬ (type_of% @OMA.S_mo_509760.main) := by
  intro claim
  obtain ⟨F, hF, N, hn, P, L, hp, hi, hperf, hs⟩ :=
    claim G h proper ⟨π.ker, inferInstance, inferInstance, inferInstance⟩
  exact MO509760.no_split_section π surj small obs F hF N P L hs

namespace MO509760
open Subgroup OMA.S_mo_509760
variable {G Q : Type} [Group G] [Group Q]

/-- An initial segment of a cyclic series in the ambient group. -/
def Segment (B : Subgroup G) (h : ℕ) : Prop :=
  ∃ (n : ℕ) (S : ℕ → Subgroup G), S 0 = ⊥ ∧ S n = B ∧
    (∀ i < n, S i ≤ S (i + 1) ∧ ((S i).subgroupOf (S (i + 1))).Normal ∧
      ∃ g ∈ S (i + 1), S (i + 1) = S i ⊔ zpowers g) ∧
    ((Finset.range n).filter (fun i => (S i).relIndex (S (i + 1)) = 0)).card ≤ h

theorem segment_bot : Segment (⊥ : Subgroup G) 0 :=
  ⟨0, fun _ => ⊥, rfl, rfl, fun i hi => (Nat.not_lt_zero i hi).elim, by simp⟩

theorem Segment.extend {A B : Subgroup G} [A.Normal] {h h' : ℕ} (ha : Segment A h)
    (x : G) (hb : B = A ⊔ zpowers x) (hh : h ≤ h')
    (extra : A.relIndex B = 0 → h + 1 ≤ h') : Segment B h' := by
  classical
  obtain ⟨n, S, h0, hn, step, bound⟩ := ha
  let T (i : ℕ) := if i ≤ n then S i else B
  have eq (i : ℕ) (hi : i ≤ n) : T i = S i := if_pos hi
  have last : T (n+1) = B := if_neg (Nat.not_succ_le_self _)
  have prev : T n = A := (eq n le_rfl).trans hn
  refine ⟨n+1, T, (eq 0 (Nat.zero_le _)).trans h0, last, ?_, ?_⟩
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl | rfl
    · rw [eq i hl.le, eq (i+1) hl]
      exact step i hl
    · rw [last, prev]
      exact ⟨hb ▸ le_sup_left, inferInstance, x, hb ▸ mem_sup_right (mem_zpowers x), hb⟩
  · have same : (Finset.range n).filter (fun i => (T i).relIndex (T (i+1)) = 0) =
        (Finset.range n).filter (fun i => (S i).relIndex (S (i+1)) = 0) := by
      apply Finset.filter_congr
      intro i hi
      have hl := Finset.mem_range.mp hi
      rw [eq i hl.le, eq (i+1) hl]
    rw [Finset.range_add_one, Finset.filter_insert, same, prev, last]
    split
    · exact (Finset.card_insert_le _ _).trans ((Nat.succ_le_succ bound).trans (extra ‹_›))
    · exact bound.trans hh

theorem segment_finite_central (K : Subgroup G) [Finite K] (hc : K ≤ center G) :
    Segment K 0 := by
  classical
  suffices aux : ∀ s : Set G, s.Finite → s ⊆ K → Segment (Subgroup.closure s) 0 by
    simpa only [Subgroup.closure_eq] using aux K (Set.finite_coe_iff.mp inferInstance) Set.Subset.rfl
  intro s hs
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    intro _
    rw [Subgroup.closure_empty]
    exact segment_bot
  | @insert x s _ _ ih =>
    intro hk
    have hs := Set.Subset.trans (Set.subset_insert x s) hk
    have hle := (Subgroup.closure_le K).mpr hs
    have : (Subgroup.closure s).Normal := by
      constructor
      intro y hy g
      rw [mem_center_iff.mp (hc (hle hy)) g, mul_inv_cancel_right]
      exact hy
    have hh := (Subgroup.closure_le K).mpr hk
    have : Finite (Subgroup.closure (insert x s)) :=
      Finite.of_injective (inclusion hh) (inclusion_injective hh)
    apply (ih hs).extend x _ le_rfl
    · intro h
      exact (finiteIndex_iff.mp
        (inferInstance : ((Subgroup.closure s).subgroupOf (Subgroup.closure (insert x s))).FiniteIndex) h).elim
    · apply le_antisymm
      · apply (Subgroup.closure_le _).mpr
        intro y hy
        rcases hy with rfl | hy
        · exact mem_sup_right (mem_zpowers _)
        · exact mem_sup_left (Subgroup.subset_closure hy)
      · exact sup_le (Subgroup.closure_mono (Set.subset_insert _ _))
          (zpowers_le.mpr (Subgroup.subset_closure (Set.mem_insert _ _)))

/-- A normal cyclic series of bounded total length. -/
inductive Series : Subgroup G → ℕ → Prop
  | bot : Series ⊥ 0
  | step {A : Subgroup G} {n : ℕ} (h : Series A n) (normal : A.Normal) (x : G) :
      Series (A ⊔ zpowers x) (n+1)

theorem Series.map {A : Subgroup G} {n : ℕ} (h : Series A n) (f : G →* Q)
    (hf : Function.Surjective f) : Series (A.map f) n := by
  induction h with
  | bot => rw [Subgroup.map_bot]; exact .bot
  | step _ ha x ih =>
    rw [Subgroup.map_sup, MonoidHom.map_zpowers]
    exact .step ih (ha.map f hf) _

theorem cyclic_preimage (f : G →* Q) (A : Subgroup Q) [A.Normal] (x : Q) :
    ∃ y, (A ⊔ zpowers x).comap f = A.comap f ⊔ zpowers y := by
  let q := QuotientGroup.mk' A
  let g := q.comp f
  let B := (A ⊔ zpowers x).comap f
  have hle : B.map g ≤ zpowers (q x) := by
    intro t ht
    obtain ⟨b, hb, rfl⟩ := ht
    have hx : f b ∈ A ⊔ zpowers x := hb
    obtain ⟨u, hu, v, hv, he⟩ := mem_sup_of_normal_left.mp hx
    have hq : q u = 1 := (QuotientGroup.eq_one_iff u).mpr hu
    change q (f b) ∈ _
    rw [← he, map_mul, hq, one_mul, ← MonoidHom.map_zpowers]
    exact ⟨v, hv, rfl⟩
  obtain ⟨z, hz⟩ := (B.map g).isCyclic_iff_exists_zpowers_eq_top.mp (isCyclic_of_le hle)
  obtain ⟨y, hy, he⟩ := (show z ∈ B.map g from hz ▸ mem_zpowers z)
  have hk : g.ker = A.comap f := by
    ext w
    exact QuotientGroup.eq_one_iff (f w)
  have hA : A.comap f ≤ B := comap_mono le_sup_left
  refine ⟨y, ?_⟩
  have hm : (zpowers y).map g = B.map g := by rw [MonoidHom.map_zpowers, he, hz]
  have h := congrArg (Subgroup.comap g) hm
  rw [comap_map_eq, comap_map_eq, hk, sup_of_le_left hA, sup_comm] at h
  exact h.symm

theorem Series.pull {A : Subgroup Q} {n : ℕ} (h : Series A n) (f : G →* Q)
    [Finite f.ker] (hc : f.ker ≤ center G) : Segment (A.comap f) n := by
  induction h with
  | bot =>
    rw [MonoidHom.comap_bot]
    exact segment_finite_central _ hc
  | @step A n _ ha x ih =>
    obtain ⟨y, hy⟩ := cyclic_preimage f A x
    exact ih.extend y hy (Nat.le_succ _) (fun _ => le_rfl)

end MO509760

namespace MO509760
open Subgroup OMA.S_mo_509760
variable {G Q R : Type} [Group G] [Group Q] [Group R]

theorem finite_by_nilpotent_bound [Group.IsNilpotent Q] {n : ℕ}
    (chain : Series (⊤ : Subgroup Q) n)
    (π : G →* Q) (surj : Function.Surjective π) (q : G →* R)
    (hq : Function.Surjective q) [Finite (π.ker.map q)] :
    VirtuallyNilpotentWithHirschBound R n := by
  let K := π.ker.map q
  have hn : K.Normal := (inferInstance : π.ker.Normal).map q hq
  let u := QuotientGroup.mk' K
  have hk : π.ker ≤ (u.comp q).ker := by
    intro x hx
    exact (QuotientGroup.eq_one_iff (q x)).mpr ⟨x, hx, rfl⟩
  let f := π.liftOfSurjective surj ⟨u.comp q, hk⟩
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨x, rfl⟩ := ((QuotientGroup.mk'_surjective K).comp hq) z
    exact ⟨π x, MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _⟩
  have := Group.nilpotent_of_surjective f hf
  have hc := chain.map f hf
  rw [map_top_of_surjective _ hf] at hc
  let C := centralizer (K : Set R)
  have hi : C.FiniteIndex := by
    have hker : K.normalizerMonoidHom.ker.FiniteIndex := inferInstance
    rw [normalizerMonoidHom_ker, finiteIndex_iff, ← relIndex, normalizer_eq_top,
      relIndex_top_right] at hker
    exact ⟨hker⟩
  let p := u.comp C.subtype
  have hc' : p.ker ≤ center C := by
    intro z hz
    have hz' := (QuotientGroup.eq_one_iff z.val).mp hz
    apply mem_center_iff.mpr
    intro x
    exact Subtype.ext (mem_centralizer_iff.mp x.property _ hz').symm
  have : Finite p.ker := by
    let j : p.ker → K := fun z => ⟨z.val.val, (QuotientGroup.eq_one_iff _).mp z.property⟩
    exact Finite.of_injective j (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun k : K => k.val) h)))
  refine ⟨C, hi, Subgroup.isNilpotent_of_ker_le_center p hc', ?_⟩
  have aux := hc.pull p hc'
  rw [comap_top] at aux
  exact aux

end MO509760

namespace MO509760
open Subgroup
variable {G Q R : Type} [Group G] [Group Q] [Group R]

theorem finite_map_of_quotient (p : G →* Q) (q : G →* R)
    [Finite (p.ker.map (QuotientGroup.mk' q.ker))] :
    Finite (p.ker.map q) := by
  let t := QuotientGroup.lift q.ker q le_rfl
  have he : p.ker.map q = (p.ker.map (QuotientGroup.mk' q.ker)).map t := by
    rw [map_map]
    rfl
  rw [he]
  exact Finite.of_surjective
    (fun x : p.ker.map (QuotientGroup.mk' q.ker) => (⟨t x, x, x.property, rfl⟩ :
      (p.ker.map (QuotientGroup.mk' q.ker)).map t)) (by
        rintro ⟨z, x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩)

end MO509760

namespace MO509760
open Subgroup

theorem counterexample_of_series {G Q : Type} [Group G] [Group Q]
    [Group.FG G] [Group.ResiduallyFinite G] [Group.IsNilpotent Q]
    (π : G →* Q) (surj : Function.Surjective π) [Infinite π.ker] [Group.IsPerfect π.ker]
    {n : ℕ} (chain : Series (⊤ : Subgroup Q) n)
    (small : SmallImages π) (obs : NoSection π) :
    ¬ (type_of% @OMA.S_mo_509760.main) := by
  apply counterexample_of_projection π surj n _ small obs
  intro N hn hne
  let F : Subgroup G := ⊤
  let q := (QuotientGroup.mk' N).comp F.subtype
  have hs : Function.Surjective F.subtype := fun g => ⟨⟨g, mem_top g⟩, rfl⟩
  have hk : q.ker ≠ ⊥ := by
    intro h
    apply hne
    apply (eq_bot_iff_forall N).mpr
    intro x hx
    have hx' : (⟨x, mem_top x⟩ : F) ∈ q.ker := (QuotientGroup.eq_one_iff x).mpr hx
    rw [h] at hx'
    exact congrArg F.subtype (show (⟨x, mem_top x⟩ : F) = 1 from hx')
  have := small F (by unfold F; infer_instance) q.ker hk
  have := finite_map_of_quotient (π.comp F.subtype) q
  exact finite_by_nilpotent_bound chain (π.comp F.subtype) (surj.comp hs) q
    ((QuotientGroup.mk'_surjective N).comp hs)

end MO509760

namespace MO509760

open Matrix

/-- An odd semilinear projective transformation over the nine-element field
cannot have square equal to the identity. -/
theorem semilinear_obstruction {k : Type} [Field k] [Fintype k] [CharP k 3]
    (hk : Fintype.card k = 9) (A : Matrix (Fin 2) (Fin 2) k)
    (odd : A.det ^ 4 ≠ 1) (c : k) (hc : c ≠ 0) :
    A * (frobenius k 3).mapMatrix A ≠ c • (1 : Matrix (Fin 2) (Fin 2) k) := by
  intro h
  let σ := frobenius k 3
  have twice : σ.mapMatrix (σ.mapMatrix A) = A := by
    ext i j
    change (A i j ^ 3) ^ 3 = A i j
    rw [← pow_mul, show 3*3 = Fintype.card k by rw [hk], FiniteField.pow_card]
  have hcub : σ.mapMatrix (c • (1 : Matrix (Fin 2) (Fin 2) k)) =
      c ^ 3 • (1 : Matrix (Fin 2) (Fin 2) k) := by
    ext i j
    simp [RingHom.mapMatrix_apply, Matrix.one_apply, apply_ite σ, σ, frobenius_def]
  have h' := congrArg (σ.mapMatrix (m := Fin 2)) h
  rw [map_mul, twice, hcub] at h'
  have hn : A ≠ 0 := by
    intro he
    have h00 := congrArg (fun B : Matrix (Fin 2) (Fin 2) k => B 0 0) h
    simp [he] at h00
    exact hc h00.symm
  have he : c • A = c ^ 3 • A := by
    calc
      _ = (c • (1 : Matrix (Fin 2) (Fin 2) k)) * A := by rw [smul_mul_assoc, one_mul]
      _ = _ := by rw [← h, Matrix.mul_assoc, h', mul_smul_comm, mul_one]
  have heq : c = c ^ 3 := (smul_left_injective k hn) he
  have hs : c ^ 2 = 1 := mul_right_cancel₀ hc (by rw [one_mul, ← pow_succ]; exact heq.symm)
  have hd := congrArg Matrix.det h
  rw [det_mul, ← RingHom.map_det, frobenius_def, det_smul, Fintype.card_fin, det_one,
    mul_one, hs, ← pow_succ'] at hd
  exact odd hd

end MO509760

namespace MO509760

open Subgroup
open scoped commutatorElement

structure Heis (I : Type) (d : ℤ) where
  x : I → ℤ
  y : I → ℤ
  z : ℤ

namespace Heis

theorem ext {I : Type} {d : ℤ} {a b : Heis I d}
    (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  cases a
  cases b
  simp_all

variable {I : Type} [Fintype I] {d : ℤ}

def dot (x y : I → ℤ) : ℤ := ∑ i, x i * y i

theorem dot_add (x y z : I → ℤ) : dot x (y+z) = dot x y + dot x z := by
  simp [dot, mul_add, Finset.sum_add_distrib]

theorem add_dot (x y z : I → ℤ) : dot (x+y) z = dot x z + dot y z := by
  simp [dot, add_mul, Finset.sum_add_distrib]

instance : Mul (Heis I d) where
  mul a b := ⟨a.x+b.x, a.y+b.y, a.z+b.z+d*dot a.x b.y⟩
instance : One (Heis I d) where
  one := ⟨0,0,0⟩
instance : Inv (Heis I d) where
  inv a := ⟨-a.x,-a.y,-a.z+d*dot a.x a.y⟩
theorem mul_formula (a b : Heis I d) :
    a * b = ⟨a.x+b.x,a.y+b.y,a.z+b.z+d*dot a.x b.y⟩ := rfl

omit [Fintype I] in
theorem one_formula : (1 : Heis I d) = ⟨0,0,0⟩ := rfl
theorem inv_formula (a : Heis I d) :
    a⁻¹ = ⟨-a.x,-a.y,-a.z+d*dot a.x a.y⟩ := rfl

instance : Group (Heis I d) where
  mul_assoc a b c := by
    simp only [mul_formula, add_assoc, add_dot, dot_add]
    congr 1
    ring
  one_mul a := by simp [mul_formula, one_formula, dot]
  mul_one a := by simp [mul_formula, one_formula, dot]
  inv_mul_cancel a := by simp [mul_formula, inv_formula, one_formula, dot, Finset.sum_neg_distrib]

def horizontal : Heis I d →* Multiplicative ((I → ℤ) × (I → ℤ)) where
  toFun a := Multiplicative.ofAdd (a.x,a.y)
  map_one' := rfl
  map_mul' _ _ := rfl

def cen (n : ℤ) : Heis I d := ⟨0,0,n⟩
def left (x : I → ℤ) : Heis I d := ⟨x,0,0⟩
def right (y : I → ℤ) : Heis I d := ⟨0,y,0⟩

theorem cen_mem (n : ℤ) : cen n ∈ center (Heis I d) := by
  apply mem_center_iff.mpr
  intro a
  simp [mul_formula, cen, dot, add_comm]

theorem ker_horizontal (a : Heis I d) (ha : horizontal a = 1) : a = cen a.z := by
  change (a.x,a.y) = ((0,0) : (I → ℤ) × (I → ℤ)) at ha
  exact Heis.ext (congrArg Prod.fst ha) (congrArg Prod.snd ha) rfl

instance : Group.IsNilpotent (Heis I d) := by
  apply Subgroup.isNilpotent_of_ker_le_center horizontal
  intro a ha
  rw [ker_horizontal a ha]
  exact cen_mem _

theorem comm_lr (x y : I → ℤ) :
    ⁅(left x : Heis I d), (right y : Heis I d)⁆ = cen (d * dot x y) := by
  have h : (left x : Heis I d) * right y = cen (d * dot x y) * right y * left x := by
    simp [mul_formula, left, right, cen, dot]
  rw [commutatorElement_def, h, mul_inv_cancel_right, mul_inv_cancel_right]

def dilate (k : ℕ) : Heis I 2 →* Heis I 1 where
  toFun a := ⟨fun i => 2*k*a.x i, fun i => 2*k*a.y i, 2*k^2*a.z⟩
  map_one' := by simp [one_formula]; rfl
  map_mul' a b := by
    simp only [mul_formula, dot, Pi.add_apply]
    apply Heis.ext
    · funext i
      simp [Pi.add_apply, mul_add]
    · funext i
      simp [Pi.add_apply, mul_add]
    · have h : (∑ i, 2*(k:ℤ)*a.x i*(2*k*b.y i)) = 4*k^2 * ∑ i, a.x i*b.y i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [h]
      ring

theorem dilate_injective (k : ℕ) (hk : k ≠ 0) :
    Function.Injective (dilate (I := I) k) := by
  intro a b he
  have h : (k : ℤ) ≠ 0 := by exact_mod_cast hk
  apply Heis.ext
  · funext i
    exact mul_left_cancel₀ (mul_ne_zero (by decide : (2:ℤ) ≠ 0) h)
      (congrArg (fun g => g.x i) he)
  · funext i
    exact mul_left_cancel₀ (mul_ne_zero (by decide : (2:ℤ) ≠ 0) h)
      (congrArg (fun g => g.y i) he)
  · exact mul_left_cancel₀ (mul_ne_zero (by decide : (2:ℤ) ≠ 0) (pow_ne_zero 2 h))
      (congrArg Heis.z he)

def L : Multiplicative (I → ℤ) →* Heis I d where
  toFun x := left x.toAdd
  map_one' := rfl
  map_mul' x y := by simp [left, mul_formula, dot]

def R : Multiplicative (I → ℤ) →* Heis I d where
  toFun x := right x.toAdd
  map_one' := rfl
  map_mul' x y := by simp [right, mul_formula, dot]

def Z : Multiplicative ℤ →* Heis I d where
  toFun x := cen x.toAdd
  map_one' := rfl
  map_mul' x y := by simp [cen, mul_formula, dot]

theorem decompose (a : Heis I d) :
    a = R (Multiplicative.ofAdd a.y) * L (Multiplicative.ofAdd a.x) *
      Z (Multiplicative.ofAdd a.z) := by
  change a = right a.y * left a.x * cen a.z
  simp [mul_formula, left, right, cen, dot]

theorem dilate_range_le (D : Subgroup (Heis I 1)) (k : ℕ)
    (hk : D.normalCore.index ∣ k) : (dilate k).range ≤ D := by
  have hm (g : Heis I 1) (n : ℕ) (hn : D.normalCore.index ∣ n) : g ^ n ∈ D := by
    obtain ⟨m, rfl⟩ := hn
    rw [pow_mul]
    exact D.pow_mem (D.normalCore_le (D.normalCore.pow_index_mem g)) _
  rintro _ ⟨a,rfl⟩
  have he : dilate k a =
      R (Multiplicative.ofAdd a.y) ^ (2*k) * L (Multiplicative.ofAdd a.x) ^ (2*k) *
      Z (Multiplicative.ofAdd a.z) ^ (2*k^2) := by
    rw [decompose (dilate k a), ← map_pow R, ← map_pow L, ← map_pow Z]
    simp only [← ofAdd_nsmul, Pi.smul_def, nsmul_eq_mul]
    simp [dilate]
  rw [he]
  exact D.mul_mem (D.mul_mem (hm _ _ (dvd_mul_of_dvd_right hk _))
    (hm _ _ (dvd_mul_of_dvd_right hk _))) (hm _ _ (dvd_mul_of_dvd_right
      (dvd_pow hk (by decide : (2 : ℕ) ≠ 0)) _))

instance : Group.FG (Heis I d) := by
  have top : (⊤ : Subgroup (Heis I d)) = R.range ⊔ L.range ⊔ Z.range := by
    symm
    apply top_unique
    intro g _
    rw [decompose g]
    exact mul_mem (mem_sup_left (mul_mem (mem_sup_left ⟨_, rfl⟩)
      (mem_sup_right ⟨_, rfl⟩))) (mem_sup_right
        ⟨_, rfl⟩)
  rw [Group.fg_def, top]
  exact (((Group.fg_iff_subgroup_fg _).mp inferInstance).sup
    ((Group.fg_iff_subgroup_fg _).mp inferInstance)).sup
      ((Group.fg_iff_subgroup_fg _).mp inferInstance)

theorem above_normal (H : Subgroup (Heis I d)) (hh : Z.range ≤ H) : H.Normal := by
  constructor
  intro a ha b
  have h : horizontal (b * a * b⁻¹ * a⁻¹) = 1 := by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (horizontal b),
      mul_inv_cancel_right, mul_inv_cancel]
  have hm : b * a * b⁻¹ * a⁻¹ ∈ H :=
    hh ⟨Multiplicative.ofAdd _, (ker_horizontal _ h).symm⟩
  simpa using H.mul_mem hm ha

theorem series_exists : ∃ n, Series (⊤ : Subgroup (Heis I d)) n := by
  classical
  let C : Subgroup (Heis I d) := Z.range
  have hz : IsCyclic C := isCyclic_of_surjective Z.rangeRestrict Z.rangeRestrict_surjective
  obtain ⟨z, he⟩ := C.isCyclic_iff_exists_zpowers_eq_top.mp hz
  have hC : Series C 1 := by
    rw [← he, ← bot_sup_eq (zpowers z)]
    exact .step .bot inferInstance z
  have aux (s : Set (Heis I d)) (hs : s.Finite) :
      ∃ n, Series (C ⊔ Subgroup.closure s) n := by
    induction s, hs using Set.Finite.induction_on with
    | empty =>
      rw [Subgroup.closure_empty, sup_bot_eq]
      exact ⟨1, hC⟩
    | @insert a s _ _ ih =>
      obtain ⟨n, hn⟩ := ih
      rw [show insert a s = s ∪ {a} by ext; simp, Subgroup.closure_union,
        ← zpowers_eq_closure, ← sup_assoc]
      exact ⟨_, .step hn (above_normal _ le_sup_left) a⟩
  obtain ⟨s, hs, hf⟩ := Group.fg_iff.mp (inferInstance : Group.FG (Heis I d))
  simpa only [hs, sup_top_eq] using aux s hf

variable [DecidableEq I]

def a (i : I) : Heis I 2 := left (Pi.single i 1)
def b (i : I) : Heis I 2 := right (Pi.single i 1)

theorem diagonal (i : I) : ⁅a i, b i⁆ = (cen 1 : Heis I 2) ^ 2 := by
  rw [a, b, comm_lr, sq, mul_formula]
  simp [dot, Pi.single_apply, cen]

theorem off_diagonal (i j : I) (hij : i ≠ j) : ⁅a i, b j⁆ = 1 := by
  rw [a, b, comm_lr, one_formula]
  simp [dot, Pi.single_apply, cen, Ne.symm hij]

theorem scaled_relations (k : ℕ) (hk : k ≠ 0) :
    ∃ x y : I → (dilate (I := I) k).range,
      (∀ i, ⁅x i, y i⁆ = (dilate k).rangeRestrict (cen 1) ^ 2) ∧
      (∀ i j, i ≠ j → ⁅x i, y j⁆ = 1) := by
  let e := MonoidHom.ofInjective (dilate_injective (I := I) k hk)
  refine ⟨fun i => e (a i), fun i => e (b i), ?_, ?_⟩
  · intro i
    rw [← map_commutatorElement, diagonal, map_pow]
    rfl
  · intro i j h
    rw [← map_commutatorElement, off_diagonal _ _ h, map_one]


def parity : Heis I 2 →* Multiplicative (ZMod 2) where
  toFun g := Multiplicative.ofAdd (g.z : ZMod 2)
  map_one' := by rw [one_formula]; simp
  map_mul' g h := by
    rw [mul_formula]
    simp [show (2 : ZMod 2) = 0 by decide]

omit [DecidableEq I] in
theorem parity_cen : parity (cen 1 : Heis I 2) ≠ 1 := by
  change Multiplicative.ofAdd ((1 : ℤ) : ZMod 2) ≠ Multiplicative.ofAdd 0
  simp

end Heis
end MO509760

namespace MO509760

open Heis

theorem counterexample_of_scaled_tests {I E G : Type} [Fintype I] [Fintype E] [Group E]
    [Group G] [Group.FG G] [Group.ResiduallyFinite G]
    (hsize : Fintype.card E < Fintype.card I)
    (π : G →* Heis I 1) (surj : Function.Surjective π) [Infinite π.ker] [Group.IsPerfect π.ker]
    (small : SmallImages π)
    (tests : ∀ m : ℕ, m ≠ 0 → ∃ k : ℕ, k ≠ 0 ∧ m ∣ k ∧
      ∃ ev : (dilate k).range.comap π →* E,
        ∀ g : (dilate k).range.comap π, π g = dilate k (cen 1) → ev g ^ 2 ≠ 1) :
    ¬ (type_of% @OMA.S_mo_509760.main) := by
  classical
  obtain ⟨n, chain⟩ := series_exists (I := I) (d := 1)
  apply counterexample_of_series π surj chain small
  apply noSection_of_tests π hsize
  intro D hD
  obtain ⟨k, hk, hm, ev, he⟩ := tests D.normalCore.index
    (Subgroup.FiniteIndex.index_ne_zero (H := D.normalCore))
  obtain ⟨x, y, diag, off⟩ := scaled_relations (I := I) k hk
  exact ⟨_, dilate_range_le D k hm, x, y, (dilate k).rangeRestrict (cen 1), ev, diag, off, he⟩

end MO509760

namespace MO509760
open Matrix Subgroup
open scoped MatrixGroups

variable {k : Type} [Field k] [Fintype k] [CharP k 3]


theorem sigma_twice (hk : Fintype.card k = 9) (A : Matrix (Fin 2) (Fin 2) k) : (RingHom.mapMatrix (m := Fin 2) (frobenius k 3)) ((RingHom.mapMatrix (m := Fin 2) (frobenius k 3)) A) = A := by
  ext i j
  change (A i j ^ 3) ^ 3 = A i j
  rw [← pow_mul, show 3*3 = Fintype.card k by rw [hk], FiniteField.pow_card]

theorem twist_exists (hk : Fintype.card k = 9) (A : Matrix (Fin 2) (Fin 2) k) (ha : A.det ≠ 0) :
    ∃ τ : MulAut SL(2,k), ∀ g : SL(2,k), (τ g).val * A = A * (RingHom.mapMatrix (m := Fin 2) (frobenius k 3)) g.val := by
  have hu := isUnit_iff_ne_zero.mpr ha
  let f : SL(2,k) →* SL(2,k) := {
    toFun := fun g => ⟨A * (RingHom.mapMatrix (m := Fin 2) (frobenius k 3)) g.val * A⁻¹, by
      rw [det_mul, det_mul, ← RingHom.map_det, g.property, map_one, mul_one,
        ← det_mul, mul_nonsing_inv _ hu, det_one]⟩
    map_one' := by
      apply Subtype.ext
      change A * (RingHom.mapMatrix (m := Fin 2) (frobenius k 3)) 1 * A⁻¹ = 1
      rw [map_one, mul_one, mul_nonsing_inv _ hu]
    map_mul' := by
      intro g h
      apply Subtype.ext
      change A * (RingHom.mapMatrix (m := Fin 2) (frobenius k 3)) (g.val * h.val) * A⁻¹ = (A * (RingHom.mapMatrix (m := Fin 2) (frobenius k 3)) g.val * A⁻¹) * (A * (RingHom.mapMatrix (m := Fin 2) (frobenius k 3)) h.val * A⁻¹)
      rw [map_mul]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc A⁻¹ A, nonsing_inv_mul _ hu, one_mul] }
  have hf (g : SL(2,k)) : (f g).val * A = A * (RingHom.mapMatrix (m := Fin 2) (frobenius k 3)) g.val := by
    change A * (RingHom.mapMatrix (m := Fin 2) (frobenius k 3)) g.val * A⁻¹ * A = _
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hu, mul_one]
  have hi : Function.Injective f := by
    intro g h he
    have hh := hf g
    rw [he, hf] at hh
    have hh' := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => (RingHom.mapMatrix (m := Fin 2) (frobenius k 3)) (A⁻¹ * M)) hh
    simp only [← Matrix.mul_assoc, nonsing_inv_mul _ hu, one_mul, sigma_twice hk] at hh'
    exact Subtype.ext hh'.symm
  exact ⟨MulEquiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩, hf⟩

theorem square_intertwines (hk : Fintype.card k = 9) (A : Matrix (Fin 2) (Fin 2) k) (τ : MulAut SL(2,k))
    (ht : ∀ g : SL(2,k), (τ g).val * A = A * (RingHom.mapMatrix (m := Fin 2) (frobenius k 3)) g.val) (g : SL(2,k)) :
    ((τ ^ 2) g).val * (A * (RingHom.mapMatrix (m := Fin 2) (frobenius k 3)) A) = (A * (RingHom.mapMatrix (m := Fin 2) (frobenius k 3)) A) * g.val := by
  rw [sq, MulAut.mul_apply, ← Matrix.mul_assoc, ht, Matrix.mul_assoc,
    ← map_mul, ht, map_mul, sigma_twice hk, Matrix.mul_assoc]

theorem twist_square_inner (hk : Fintype.card k = 9) (A : Matrix (Fin 2) (Fin 2) k) (ha : A.det ≠ 0)
    (τ : MulAut SL(2,k)) (ht : ∀ g : SL(2,k), (τ g).val * A = A * (RingHom.mapMatrix (m := Fin 2) (frobenius k 3)) g.val) :
    τ ^ 2 ∈ (MulAut.conj (G := SL(2,k))).range := by
  let c := (A.det ^ 2)⁻¹
  let B : SL(2,k) := ⟨c • (A * (RingHom.mapMatrix (m := Fin 2) (frobenius k 3)) A), by
    rw [det_smul, Fintype.card_fin, det_mul, ← RingHom.map_det, frobenius_def,
      ← pow_succ', show A.det ^ (3+1) = (A.det ^ 2) ^ 2 by rw [← pow_mul]]
    unfold c
    rw [inv_pow]
    exact inv_mul_cancel₀ (pow_ne_zero 2 (pow_ne_zero 2 ha))⟩
  refine ⟨B, ?_⟩
  apply MulEquiv.ext
  intro g
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  change (c • (A * (RingHom.mapMatrix (m := Fin 2) (frobenius k 3)) A)) * g.val = ((τ ^ 2) g).val * (c • (A * (RingHom.mapMatrix (m := Fin 2) (frobenius k 3)) A))
  rw [smul_mul_assoc, mul_smul_comm, square_intertwines hk A τ ht]

theorem no_twist_involution (hk : Fintype.card k = 9) (A : Matrix (Fin 2) (Fin 2) k) (ha : A.det ≠ 0)
    (odd : A.det ^ 4 ≠ 1) (τ : MulAut SL(2,k))
    (ht : ∀ g : SL(2,k), (τ g).val * A = A * (RingHom.mapMatrix (m := Fin 2) (frobenius k 3)) g.val) : τ ^ 2 ≠ 1 := by
  intro he
  have hs : A * (RingHom.mapMatrix (m := Fin 2) (frobenius k 3)) A ∈ Set.range (Matrix.scalar (Fin 2)) := by
    apply Matrix.mem_range_scalar_of_commute_transvectionStruct
    intro t
    have h := square_intertwines hk A τ ht ⟨t.toMatrix, by simp⟩
    rw [he] at h
    exact h
  obtain ⟨c, hc⟩ := hs
  rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] at hc
  apply semilinear_obstruction hk A odd c _ hc.symm
  intro hzero
  have hdet := congrArg Matrix.det hc
  rw [hzero, zero_smul, det_zero, det_mul, ← RingHom.map_det, frobenius_def] at hdet
  exact mul_ne_zero ha (pow_ne_zero 3 ha) hdet.symm


theorem twist_coset (hk : Fintype.card k = 9) (A : Matrix (Fin 2) (Fin 2) k) (ha : A.det ≠ 0)
    (odd : A.det ^ 4 ≠ 1) (τ : MulAut SL(2,k))
    (ht : ∀ g : SL(2,k), (τ g).val * A = A * (RingHom.mapMatrix (m := Fin 2) (frobenius k 3)) g.val)
    (g : SL(2,k)) : (MulAut.conj g * τ) ^ 2 ≠ 1 := by
  apply no_twist_involution hk (g.val * A)
  · rwa [det_mul, g.property, one_mul]
  · rwa [det_mul, g.property, one_mul]
  · intro h
    have e : (MulAut.conj g (τ h)).val * g.val = g.val * (τ h).val := by
      change (MulAut.conj g (τ h) * g).val = (g * τ h).val
      rw [MulAut.conj_apply, inv_mul_cancel_right]
    rw [MulAut.mul_apply, ← Matrix.mul_assoc, e, Matrix.mul_assoc, ht, Matrix.mul_assoc]

omit [Fintype k] [CharP k 3] in
theorem inner_equiv :
    Nonempty (PSL(2,k) ≃* (MulAut.conj (G := SL(2,k))).range) := by
  have hker : (MulAut.conj (G := SL(2,k))).ker = center SL(2,k) := by
    ext g
    rw [MonoidHom.mem_ker, mem_center_iff]
    constructor
    · intro he h
      have hw := DFunLike.congr_fun he h
      change g * h * g⁻¹ = h at hw
      exact (mul_inv_eq_iff_eq_mul.mp hw).symm
    · intro h
      apply MulEquiv.ext
      intro u
      rw [MulAut.conj_apply, ← h u, mul_inv_cancel_right]
      rfl
  have he := QuotientGroup.quotientKerEquivRange (MulAut.conj (G := SL(2,k)))

  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans he⟩

omit [CharP k 3] in
theorem odd_matrix (hk : Fintype.card k = 9) : ∃ A : Matrix (Fin 2) (Fin 2) k, A.det ≠ 0 ∧ A.det ^ 4 ≠ 1 := by
  classical
  obtain ⟨x, hx⟩ : IsCyclic kˣ := inferInstance
  have ho : orderOf x = 8 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hx, Nat.card_eq_fintype_card,
      Fintype.card_units, hk]
  have bad : x.val ^ 4 ≠ 1 := by
    intro he
    have ht := orderOf_le_of_pow_eq_one (x := x) (by decide : 0 < 4)
      (Units.ext (by simpa using he))
    rw [ho] at ht
    exact (by decide : ¬ 8 ≤ 4) ht
  let A : Matrix (Fin 2) (Fin 2) k := !![x.val, 0; 0, 1]
  have hd : A.det = x.val := by simp [A, Matrix.det_fin_two]
  exact ⟨A, hd.symm ▸ x.ne_zero, by rwa [hd]⟩

theorem inner_normal (H : Type) [Group H] : (MulAut.conj (G := H)).range.Normal := by
  constructor
  rintro _ ⟨x, rfl⟩ τ
  refine ⟨τ x, ?_⟩
  apply MulEquiv.ext
  intro g
  simp [MulAut.mul_apply, MulAut.conj_apply]

theorem finite_obstruction :
    ∃ (E : Type) (_ : Group E) (_ : Fintype E) (S : Subgroup E) (τ : E),
      S.Normal ∧ IsSimpleGroup S ∧ Group.IsPerfect S ∧
      τ ^ 2 ∈ S ∧ ∀ s ∈ S, (s * τ) ^ 2 ≠ 1 := by
  classical
  let K := GaloisField 3 2
  let _ : Fintype K := Fintype.ofFinite K
  have hK : Nat.card K = 9 := GaloisField.card 3 2 (by decide)
  have hk : Fintype.card K = 9 := (Nat.card_eq_fintype_card.symm.trans hK)
  obtain ⟨A, ha, odd⟩ := odd_matrix hk
  obtain ⟨τ, ht⟩ := twist_exists hk A ha
  let E := MulAut SL(2,K)
  let S : Subgroup E := MulAut.conj.range
  have hs : IsSimpleGroup PSL(2,K) :=
    Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (by rw [hK]; decide)
  have hp : Group.IsPerfect PSL(2,K) := by
    refine ⟨SL2Simple.PSL_commutator_eq_top ?_⟩
    refine ⟨A.det, ha, fun h => odd ?_⟩
    rw [show (4:ℕ) = 2*2 by decide, pow_mul, h, one_pow]
  obtain ⟨e⟩ := inner_equiv (k := K)
  refine ⟨E, inferInstance, Fintype.ofFinite E, S, τ, inner_normal _,
    e.symm.isSimpleGroup, Group.IsPerfect.ofSurjective (f := e.toMonoidHom) e.surjective,
    twist_square_inner hk A ha τ ht, ?_⟩
  rintro _ ⟨g, rfl⟩
  exact twist_coset hk A ha odd τ ht g

end MO509760

namespace MO509760
open Subgroup
open scoped commutatorElement

variable {K S X : Type} [Group K] [Group S] [IsSimpleGroup S] [Group.IsPerfect S]

omit [Group.IsPerfect S] in
theorem nontrivial_map {H : Subgroup K} [H.Normal] (f : K →* S)
    (hf : Function.Surjective f) (h : ∃ x ∈ H, f x ≠ 1) : H.map f = ⊤ := by
  apply ((inferInstance : H.Normal).map f hf).eq_bot_or_eq_top.resolve_left
  intro he
  obtain ⟨x, hx, hne⟩ := h
  exact hne (H.map_eq_bot_iff.mp he hx)

omit [IsSimpleGroup S] in
theorem intersect_surj (f : K →* S) (A B : Subgroup K) [A.Normal] [B.Normal]
    (ha : A.map f = ⊤) (hb : B.map f = ⊤) :
    (A ⊓ B).map f = ⊤ := by
  have hm := Subgroup.map_mono (f := f) (commutator_le_inf A B)
  rw [map_commutator, ha, hb, commutator_eq_self] at hm
  exact top_unique hm

theorem independent_surj {ι : Type} (f : ι → K →* S)
    (onto : ∀ i, Function.Surjective (f i))
    (sep : ∀ i j, i ≠ j → ∃ g, f j g = 1 ∧ f i g ≠ 1)
    (i : ι) (T : Finset ι) (hi : i ∉ T) :
    (⨅ j ∈ T, (f j).ker).map (f i) = ⊤ := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [Subgroup.map_top_of_surjective _ (onto i)]
  | @insert j t _ ih =>
    rw [Finset.mem_insert, not_or] at hi
    rw [Finset.iInf_insert]
    have : (⨅ j ∈ t, (f j).ker).Normal :=
      normal_iInf_normal (fun _ => normal_iInf_normal fun _ => inferInstance)
    exact intersect_surj _ _ _ (nontrivial_map _ (onto i) (sep i j hi.1)) (ih hi.2)

/-- Independent simple coordinates interpolate every finite table of values. -/
theorem interpolate {ι : Type} [Finite ι] (f : ι → K →* S)
    (onto : ∀ i, Function.Surjective (f i))
    (sep : ∀ i j, i ≠ j → ∃ g, f j g = 1 ∧ f i g ≠ 1)
    (u : ι → S) : ∃ g, ∀ i, f i g = u i := by
  classical
  let _ := Fintype.ofFinite ι
  have h : Subgroup.pi Set.univ (fun _ : ι => (⊤ : Subgroup S)) ≤ (MonoidHom.pi f).range := by
    apply Subgroup.pi_le_iff.mpr
    intro i v hv
    obtain ⟨s, _, rfl⟩ := hv
    have ht := independent_surj f onto sep i (Finset.univ.erase i) (Finset.notMem_erase _ _)
    obtain ⟨g, hg, he⟩ := (show s ∈ (⨅ j ∈ Finset.univ.erase i, (f j).ker).map (f i)
      by rw [ht]; exact mem_top s)
    refine ⟨g, ?_⟩
    funext j
    change f j g = Pi.mulSingle (M := fun _ => S) i s j
    by_cases hji : j = i
    · subst j
      simpa using he
    rw [Pi.mulSingle_eq_of_ne hji]
    exact mem_iInf.mp (mem_iInf.mp hg j) (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)
  obtain ⟨g, he⟩ := h (show u ∈ Subgroup.pi Set.univ (fun _ => (⊤ : Subgroup S))
    from fun i _ => mem_top _)
  exact ⟨g, congrFun he⟩

/-- Pullbacks of functions along finite observations. -/
def precompose {ι : Type} (v : X → ι) : (ι → S) →* (X → S) where
  toFun f := fun x => f (v x)
  map_one' := rfl
  map_mul' _ _ := rfl

variable [Finite S]

theorem binary_table (B : Subgroup (X → S)) (constants : ∀ s, (fun _ => s) ∈ B)
    {a b : X → S} (ha : a ∈ B) (hb : b ∈ B) (u : S × S → S) :
    (fun x => u (a x, b x)) ∈ B := by
  let V := B.comap (precompose (fun x => (a x,b x)))
  let f (p : S × S) := (Pi.evalMonoidHom (fun _ => S) p).comp V.subtype
  have onto (i) : Function.Surjective (f i) :=
    fun s => ⟨⟨fun _ => s, constants s⟩, rfl⟩
  have sep (i j : S × S) (hne : i ≠ j) : ∃ g, f j g = 1 ∧ f i g ≠ 1 := by
    by_cases he : i.1 = j.1
    · have h : i.2 ≠ j.2 := fun e => hne (Prod.ext he e)
      refine ⟨⟨Prod.snd, hb⟩ * (⟨fun _ => j.2, constants j.2⟩ : V)⁻¹,
        mul_inv_cancel _, ?_⟩
      exact fun hh => h (mul_inv_eq_one.mp hh)
    · refine ⟨⟨Prod.fst, ha⟩ * (⟨fun _ => j.1, constants j.1⟩ : V)⁻¹,
        mul_inv_cancel _, ?_⟩
      exact fun hh => he (mul_inv_eq_one.mp hh)
  obtain ⟨g, hg⟩ := interpolate f onto sep u
  have he : g.val = u := funext hg
  exact show u ∈ V from he ▸ g.property

omit [Finite S] in
theorem simple_center : center S = ⊥ := by
  apply (inferInstance : (center S).Normal).eq_bot_or_eq_top.resolve_right
  exact fun ht => Group.IsPerfect.not_isMulCommutative S (center_eq_top_iff.mp ht)

omit [Finite S] in
theorem single_in_subnormal {ι : Type} [DecidableEq ι] (W : Subgroup (ι → S))
    (i : ι) (stable : ∀ s : S, ∀ v ∈ W, (MonoidHom.mulSingle (fun _ => S) i) s * v *
      ((MonoidHom.mulSingle (fun _ => S) i) s)⁻¹ ∈ W)
    {u : ι → S} (hu : u ∈ W) (hne : u i ≠ 1) :
    ∀ s, MonoidHom.mulSingle (fun _ => S) i s ∈ W := by
  let j := MonoidHom.mulSingle (fun _ => S) i
  have hn : (W.comap j).Normal := by
    constructor
    intro n hm g
    rw [mem_comap, map_mul, map_mul, map_inv]
    exact stable g _ hm
  rcases hn.eq_bot_or_eq_top with hb | ht
  · exfalso
    apply hne
    suffices hc : u i ∈ center S by rw [simple_center] at hc; exact hc
    apply mem_center_iff.mpr
    intro g
    have hm : j (g * u i * g⁻¹ * (u i)⁻¹) ∈ W := by
      have he : j (g * u i * g⁻¹ * (u i)⁻¹) = j g * u * (j g)⁻¹ * u⁻¹ := by
        funext k
        by_cases hk : k = i
        · subst k
          simp [j]
        · simp [j, Pi.mulSingle_eq_of_ne hk]
      rw [he]
      exact W.mul_mem (stable g _ hu) (W.inv_mem hu)
    have he : g * u i * g⁻¹ * (u i)⁻¹ = 1 := (W.comap j).eq_bot_iff_forall.mp hb _ hm
    exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp he)
  · intro s
    exact show s ∈ W.comap j from ht.symm ▸ mem_top _

theorem subnormal_cut (B A W : Subgroup (X → S)) (constants : ∀ s, (fun _ => s) ∈ B)
    (normal : ∀ v ∈ B, ∀ u ∈ A, v * u * v⁻¹ ∈ A)
    (normal' : ∀ v ∈ A, ∀ u ∈ W, v * u * v⁻¹ ∈ W)
    {a b : X → S} (hb : b ∈ B) (ha : a ∈ B) (hA : a ∈ A) (hw : a ∈ W)
    (hs : ∀ x, a x = 1 → b x = 1) : b ∈ W := by
  classical
  let φ : (S × S → S) →* (X → S) := precompose fun x => (a x,b x)
  have all (u) : φ u ∈ B := binary_table B constants ha hb u
  have hp : Prod.fst ∈ A.comap φ := hA
  have hq : Prod.fst ∈ W.comap φ := hw
  let C (i : S × S) : Subgroup S := if i.1 = 1 then ⊥ else ⊤
  have sub : Subgroup.pi Set.univ C ≤ W.comap φ := by
    apply Subgroup.pi_le_iff.mpr
    intro i y hy
    obtain ⟨s, hs', rfl⟩ := hy
    by_cases he : i.1 = 1
    · simp [C, he] at hs'
      rw [hs', map_one]
      exact one_mem _
    have sing := single_in_subnormal (A.comap φ) i (by
      intro t v hv
      rw [mem_comap, map_mul, map_mul, map_inv]
      exact normal _ (all _) _ hv) hp he
    exact single_in_subnormal (W.comap φ) i (by
      intro t v hv
      rw [mem_comap, map_mul, map_mul, map_inv]
      exact normal' _ (sing t) _ hv) hq he s
  let u (i : S × S) := if i.1 = 1 then (1:S) else i.2
  have hu : u ∈ Subgroup.pi Set.univ C := by
    intro i _
    by_cases hi : i.1 = 1 <;> simp [u, C, hi]
  have he : b = φ u := by
    funext x
    change b x = if a x = 1 then 1 else b x
    split
    · exact hs x ‹_›
    · rfl
  rw [he]
  exact sub hu


theorem diagonal_perfect (B : Subgroup (X → S)) (constants : ∀ s, (fun _ => s) ∈ B) :
    Group.IsPerfect B := by
  let f : S →* (X → S) := {
    toFun := fun s _ => s
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  have hl : f.range ≤ B := by
    rintro _ ⟨s, rfl⟩
    exact constants s
  have : Group.IsPerfect f.range := Group.IsPerfect.range f
  have hs : f.range ≤ ⁅B,B⁆ := by
    have h := Subgroup.commutator_mono hl hl
    rwa [commutator_eq_self] at h
  have norm : ∀ v ∈ B, ∀ u ∈ ⁅B,B⁆, v * u * v⁻¹ ∈ ⁅B,B⁆ := by
    intro v hv u hu
    rw [← map_subtype_commutator] at hu ⊢
    obtain ⟨g, hg, rfl⟩ := hu
    exact ⟨_, (inferInstance : (commutator B).Normal).conj_mem g hg ⟨v,hv⟩, rfl⟩
  obtain ⟨s, hne⟩ := exists_ne (1 : S)
  apply Subgroup.isPerfect_iff.mpr
  apply le_antisymm
  · rw [← map_subtype_commutator]
    exact map_subtype_le _
  intro b hb
  exact subnormal_cut B B ⁅B,B⁆ constants
    (fun v hv u hu => B.mul_mem (B.mul_mem hv hu) (B.inv_mem hv)) norm
    hb (constants s) (constants s) (hs ⟨s,rfl⟩) (fun _ he => (hne he).elim)

theorem finite_cover (B A W : Subgroup (X → S)) (constants : ∀ s, (fun _ => s) ∈ B)
    (normal : ∀ v ∈ B, ∀ u ∈ A, v * u * v⁻¹ ∈ A)
    (normal' : ∀ v ∈ A, ∀ u ∈ W, v * u * v⁻¹ ∈ W)
    (T : Finset (X → S)) (ht : ∀ a ∈ T, a ∈ B ∧ a ∈ A ∧ a ∈ W)
    {b : X → S} (hb : b ∈ B) (hs : ∀ x, (∀ a ∈ T, a x = 1) → b x = 1) : b ∈ W := by
  classical
  induction T using Finset.induction_on generalizing b with
  | empty =>
    have he : b = 1 := funext fun x => hs x (by simp)
    rw [he]
    exact W.one_mem
  | @insert a T _ ih =>
    obtain ⟨ha, hA, hw⟩ := ht a (Finset.mem_insert_self _ _)
    let u (p : S × S) := if p.1 = 1 then 1 else p.2
    let v := fun x => u (a x, b x)
    have hv : v ∈ B := binary_table B constants ha hb u
    have hv' : v ∈ W := subnormal_cut B A W constants normal normal' hv ha hA hw
      (fun x hx => if_pos hx)
    have hu : v⁻¹ * b ∈ W := by
      apply ih (fun a' h => ht a' (Finset.mem_insert_of_mem h)) (B.mul_mem (B.inv_mem hv) hb)
      intro x hx
      by_cases he : a x = 1
      · have hh := hs x (by simp [he]; exact hx)
        simp [v, u, he, hh]
      · simp [v, u, he]
    simpa using W.mul_mem hv' hu

theorem finite_of_covering (B A W : Subgroup (X → S)) (constants : ∀ s, (fun _ => s) ∈ B)
    (normal : ∀ v ∈ B, ∀ u ∈ A, v * u * v⁻¹ ∈ A)
    (normal' : ∀ v ∈ A, ∀ u ∈ W, v * u * v⁻¹ ∈ W)
    {D R : Type} [Group R] [Group D] (f : D →* (X → S)) (g : D →* R)
    (hf : ∀ d, f d ∈ B) (hker : ∀ d, f d ∈ W → g d = 1)
    (Z : Set X) (hz : Z.Finite)
    (cover : ∀ b ∈ B, (∀ x ∈ Z, b x = 1) →
      ∃ T : Finset (X → S), (∀ a ∈ T, a ∈ B ∧ a ∈ A ∧ a ∈ W) ∧
        ∀ x, (∀ a ∈ T, a x = 1) → b x = 1) :
    Finite g.range := by
  classical
  have : Finite Z := hz.fintype.finite
  choose r hr using g.rangeRestrict_surjective
  let j (y : g.range) (x : Z) := f (r y) x.val
  apply Finite.of_injective j
  intro u v he
  have eq : ∀ x ∈ Z, f ((r u)⁻¹ * r v) x = 1 := by
    intro x hx
    have h : f (r u) x = f (r v) x := congrFun he ⟨x,hx⟩
    rw [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, h, inv_mul_cancel]
  obtain ⟨T, ht, hs⟩ := cover _ (hf _) eq
  have hh := hker _ (finite_cover B A W constants normal normal' T ht (hf _) hs)
  rw [map_mul, map_inv, inv_mul_eq_one] at hh
  exact (hr u).symm.trans ((Subtype.ext hh).trans (hr v))

end MO509760

namespace MO509760
open Subgroup
open scoped commutatorElement

variable {G Q S X : Type} [Group G] [Group Q] [Group S] [IsSimpleGroup S]
    [Group.IsPerfect S] [Finite S] [TopologicalSpace X] [CompactSpace X]

theorem small_of_action (π : G →* Q) (ev : π.ker →* X → S)
    (inj : Function.Injective ev) (constants : ∀ s, (fun _ => s) ∈ ev.range)
    (cl : ∀ a, IsClosed {x | ev a x ≠ 1}) (op : ∀ a, IsOpen {x | ev a x ≠ 1})
    (act : X → G → X)
    (equiv : ∀ g a x, ev (MulAut.conjNormal g a) x = 1 ↔ ev a (act x g) = 1)
    (recurs : ∀ F : Subgroup G, F.FiniteIndex → ∀ Z : Set X, IsClosed Z → Z ≠ Set.univ →
      (∀ x ∈ Z, ∀ g ∈ F, act x g ∈ Z) → Z.Finite)
    (faith : ∀ F : Subgroup G, F.FiniteIndex →
      centralizer ((F.normalCore ⊓ π.ker : Subgroup G) : Set G) = ⊥) :
    SmallImages π := by
  classical
  intro F hF N hn hne
  let A := F.normalCore.subgroupOf π.ker
  let W := A ⊓ (N.map F.subtype).subgroupOf π.ker
  have conj (g : G) (hg : g ∈ F) (w : π.ker) (hw : w ∈ W) : MulAut.conjNormal g w ∈ W := by
    refine ⟨(inferInstance : F.normalCore.Normal).conj_mem _ hw.1 g, ?_⟩
    change g * w.val * g⁻¹ ∈ N.map F.subtype
    obtain ⟨v, hv, he⟩ := (show w.val ∈ N.map F.subtype from hw.2)
    rw [← he]
    exact ⟨_, hn.conj_mem _ hv ⟨g,hg⟩, rfl⟩
  have nw : W ≠ ⊥ := by
    intro hw
    apply hne
    apply (eq_bot_iff_forall N).mpr
    intro m hm
    suffices h : m.val ∈ centralizer ((F.normalCore ⊓ π.ker : Subgroup G) : Set G) by
      rw [faith F hF] at h
      exact Subtype.ext (show m.val = 1 from h)
    apply mem_centralizer_iff.mpr
    intro u hu
    apply commutatorElement_eq_one_iff_mul_comm.mp
    have hku : ⁅u,m.val⁆ ∈ π.ker :=
      commutator_le_left _ ⊤ (commutator_mem_commutator hu.2 (mem_top _))
    have hcu : ⁅u,m.val⁆ ∈ F.normalCore :=
      commutator_le_left _ ⊤ (commutator_mem_commutator hu.1 (mem_top _))
    let v : F := ⟨u, F.normalCore_le hu.1⟩
    have hv : ⁅v,m⁆ ∈ N :=
      commutator_le_right ⊤ _ (commutator_mem_commutator (mem_top _) hm)
    have hm' : (⟨⁅u,m.val⁆, hku⟩ : π.ker) ∈ W := ⟨hcu, ⁅v,m⁆, hv, rfl⟩
    exact congrArg π.ker.subtype ((W.eq_bot_iff_forall.mp hw) _ hm')
  let Z := {x : X | ∀ w ∈ W, ev w x = 1}
  have hz : Z.Finite := by
    apply recurs F hF
    · have he : Z = (⋃ w : W, {x | ev w.val x ≠ 1})ᶜ := by
        ext x
        simp [Z]
      rw [he]
      exact isClosed_compl_iff.mpr (isOpen_iUnion fun w => op w.val)
    · intro he
      apply nw
      apply (eq_bot_iff_forall W).mpr
      intro w hw
      apply inj
      rw [map_one]
      funext x
      exact (show x ∈ Z by rw [he]; trivial) w hw
    · intro x hx g hg w hw
      exact (equiv g w x).mp (hx _ (conj g hg w hw))
  let D := (π.comp F.subtype).ker
  let l := F.subtype.comp D.subtype
  let u := l.codRestrict π.ker (fun x => x.property)
  let q := QuotientGroup.mk' N
  change Finite (D.map q)
  rw [← D.range_subtype, ← MonoidHom.range_comp]
  apply finite_of_covering ev.range (A.map ev) (W.map ev) constants _ _
    (ev.comp u) _ (fun d => ⟨u d, rfl⟩) _ Z hz
  · intro b hb hZ
    obtain ⟨c,rfl⟩ := hb
    have cover : {x | ev c x ≠ 1} ⊆ ⋃ w : W, {x | ev w.val x ≠ 1} := by
      intro x hx
      by_contra h
      apply hx
      apply hZ
      intro w hw
      exact not_not.mp fun hne' => h (Set.mem_iUnion.mpr ⟨⟨w,hw⟩, hne'⟩)
    obtain ⟨T,hT⟩ := (cl c).isCompact.elim_finite_subcover (fun w : W => {x | ev w.val x ≠ 1}) (fun w => op w.val) cover
    refine ⟨T.image (fun w => ev w.val), ?_, ?_⟩
    · intro v hv
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
      exact ⟨⟨_,rfl⟩, ⟨_, w.property.1,rfl⟩, ⟨_, w.property,rfl⟩⟩
    · intro x hx
      by_contra h
      obtain ⟨w,hw⟩ := Set.mem_iUnion.mp (hT h)
      obtain ⟨ht,he⟩ := Set.mem_iUnion.mp hw
      exact he (hx _ (Finset.mem_image.mpr ⟨w, ht, rfl⟩))
  · rintro _ ⟨v,rfl⟩ _ ⟨w,hw,rfl⟩
    exact ⟨_, (inferInstance : A.Normal).conj_mem _ hw v,
      by rw [map_mul, map_mul, map_inv]⟩
  · rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩
    exact ⟨_, conj v.val (F.normalCore_le hv) w hw,
      show ev (v * w * v⁻¹) = _ by rw [map_mul, map_mul, map_inv]⟩
  · rintro d ⟨w, hw, he⟩
    have eq : w = u d := inj he
    subst w
    obtain ⟨a, ha, ee⟩ := (show F.subtype d.val ∈ N.map F.subtype from hw.2)
    exact (QuotientGroup.eq_one_iff d.val).mpr (F.subtype_injective ee ▸ ha)


omit [Finite S] [TopologicalSpace X] [CompactSpace X] in
theorem core_faithful (π : G →* Q) [Infinite π.ker] (ev : π.ker →* X → S)
    (constants : ∀ s, (fun _ => s) ∈ ev.range)
    (full : ∀ w : π.ker, w ≠ 1 → {x | ev w x ≠ 1}.Infinite)
    (supp : ∀ A : Subgroup π.ker, A ≠ ⊥ →
      (∀ g : G, ∀ w ∈ A, MulAut.conjNormal g w ∈ A) →
      {x | ∀ w ∈ A, ev w x = 1}.Finite)
    (faith : centralizer (π.ker : Set G) = ⊥) (F : Subgroup G) (hF : F.FiniteIndex) :
    centralizer ((F.normalCore ⊓ π.ker : Subgroup G) : Set G) = ⊥ := by
  let A := F.normalCore.subgroupOf π.ker
  have hne : A ≠ ⊥ := by
    intro he
    have hf : A.FiniteIndex := inferInstance
    have h : Finite A := by rw [he]; infer_instance
    exact Infinite.not_finite ((finite_iff_finite_and_finiteIndex A).mpr ⟨h, hf⟩)
  have hz := supp A hne (fun g w hw =>
    (inferInstance : F.normalCore.Normal).conj_mem _ hw g)
  let C := centralizer ((F.normalCore ⊓ π.ker : Subgroup G) : Set G)
  have trivial : Disjoint C π.ker := by
    apply disjoint_def.mpr
    intro z hc hk
    let w : π.ker := ⟨z,hk⟩
    by_contra h
    have hw : w ≠ 1 := fun he => h (congrArg π.ker.subtype he)
    apply full w hw
    apply hz.subset
    intro x hx
    by_contra he
    let f := (Pi.evalMonoidHom (fun _ => S) x).comp ev
    have hf : Function.Surjective f := by
      intro s
      obtain ⟨a,ha⟩ := constants s
      exact ⟨a, congrFun ha x⟩
    have ht : A.map f = ⊤ := by
      apply nontrivial_map f hf
      by_contra! hh
      exact he hh
    apply hx
    suffices hcen : ev w x ∈ center S by rw [simple_center] at hcen; exact hcen
    apply mem_center_iff.mpr
    intro s
    obtain ⟨a, ha, rfl⟩ := show s ∈ A.map f by rw [ht]; exact mem_top _
    have hcomm : a * w = w * a := Subtype.ext
      (mem_centralizer_iff.mp hc a.val ⟨ha, a.property⟩)
    change f a * f w = f w * f a
    rw [← map_mul, hcomm, map_mul]
  have hh := commutator_le_inf C π.ker
  rw [trivial.eq_bot, le_bot_iff, commutator_eq_bot_iff_le_centralizer, faith] at hh
  exact le_bot_iff.mp hh


theorem kernel_of_action (π : G →* Q) (ev : π.ker →* X → S)
    (inj : Function.Injective ev) (constants : ∀ s, (fun _ => s) ∈ ev.range)
    (cl : ∀ a, IsClosed {x | ev a x ≠ 1}) (op : ∀ a, IsOpen {x | ev a x ≠ 1})
    (act : X → G → X)
    (equiv : ∀ g a x, ev (MulAut.conjNormal g a) x = 1 ↔ ev a (act x g) = 1)
    (recurs : ∀ F : Subgroup G, F.FiniteIndex → ∀ Z : Set X, IsClosed Z → Z ≠ Set.univ →
      (∀ x ∈ Z, ∀ g ∈ F, act x g ∈ Z) → Z.Finite)
    (full : ∀ w : π.ker, w ≠ 1 → {x | ev w x ≠ 1}.Infinite)
    [Infinite X] (sep : ∀ x y : X, x ≠ y → ∃ a, ev a x = 1 ∧ ev a y ≠ 1)
    (faith : ∀ g, (∀ x, act x g = x) → π g = 1) :
    Infinite π.ker ∧ Group.IsPerfect π.ker ∧ SmallImages π := by
  have hi : Infinite π.ker := by
    by_contra! hf
    have h : Function.Injective (fun x => fun a => ev a x) := by
      intro x y he
      by_contra hxy
      obtain ⟨a, ha, hb⟩ := sep x y hxy
      exact hb ((congrFun he a).symm.trans ha)
    exact Infinite.not_finite (Finite.of_injective _ h)
  have hp : Group.IsPerfect ev.range := diagonal_perfect _ constants
  have he := (MonoidHom.ofInjective inj).symm
  refine ⟨hi, Group.IsPerfect.ofSurjective (f := he.toMonoidHom) he.surjective,
    small_of_action π ev inj constants cl op act equiv recurs ?_⟩
  apply core_faithful π ev constants full
  · intro A hne hc
    apply recurs ⊤ inferInstance
    · have h : {x | ∀ w ∈ A, ev w x = 1} = (⋃ w : A, {x | ev w.val x ≠ 1})ᶜ := by
        ext x
        simp
      rw [h]
      exact isClosed_compl_iff.mpr (isOpen_iUnion fun w => op w.val)
    · intro h
      apply hne
      apply (eq_bot_iff_forall A).mpr
      intro a ha
      apply inj
      rw [map_one]
      funext x
      exact (show x ∈ {x | ∀ w ∈ A, ev w x = 1} by rw [h]; trivial) a ha
    · intro x hx g _ w hw
      exact (equiv g w x).mp (hx _ (hc g w hw))
  · apply (eq_bot_iff_forall _).mpr
    intro g hg
    have hcomm (a : π.ker) := mem_centralizer_iff.mp hg _ a.property
    have hk : g ∈ π.ker := by
      apply faith
      intro x
      by_contra hn
      obtain ⟨a, ha, hb⟩ := sep x _ (Ne.symm hn)
      have h : MulAut.conjNormal g a = a := by
        apply Subtype.ext
        rw [MulAut.conjNormal_apply, ← hcomm a, mul_inv_cancel_right]
      exact hb ((equiv g a x).mp (by rw [h]; exact ha))
    let w : π.ker := ⟨g,hk⟩
    suffices h : ev w = 1 from congrArg π.ker.subtype (inj (h.trans (map_one ev).symm))
    funext x
    suffices hc : ev w x ∈ center S by rw [simple_center] at hc; exact hc
    apply mem_center_iff.mpr
    intro s
    obtain ⟨a, ha⟩ := constants s
    have h : a * w = w * a := Subtype.ext (hcomm a)
    have hh := congrArg ev h
    rw [map_mul, map_mul, ha] at hh
    exact congrFun hh x

end MO509760

namespace MO509760
open Subgroup

structure System (X Q B : Type) [TopologicalSpace X] [Group Q] [Group B] where
  act : X → Q → X
  one : ∀ x, act x 1 = x
  mul : ∀ x g h, act x (g*h) = act (act x g) h
  cont : ∀ g, Continuous (fun x => act x g)
  p : X → Q → B
  loc : ∀ g, IsLocallyConstant (fun x => p x g)
  coc : ∀ x g h, p x (g*h) = p x g * p (act x g) h
  faithful : ∀ g, (∀ x, act x g = x) → g = 1
  periodic : ∀ U : Set X, IsOpen U → U.Nonempty → ∃ x ∈ U, (Set.range (act x)).Finite
  recurrence : ∀ D : Subgroup Q, D.FiniteIndex → ∀ Z : Set X, IsClosed Z → Z ≠ Set.univ →
    (∀ x ∈ Z, ∀ g ∈ D, act x g ∈ Z) → Z.Finite

namespace System

variable {X Q E : Type} [TopologicalSpace X] [Group Q] [Group E]
    {S : Subgroup E} [S.Normal] (d : System X Q (E ⧸ S))

def shift : Q →* MulAut (LocallyConstant X E) where
  toFun g := {
    toFun := LocallyConstant.comap ⟨fun x => d.act x g, d.cont g⟩
    invFun := LocallyConstant.comap ⟨fun x => d.act x g⁻¹, d.cont g⁻¹⟩
    left_inv := by
      intro f
      apply LocallyConstant.ext
      intro x
      change f (d.act (d.act x g⁻¹) g) = f x
      rw [← d.mul, inv_mul_cancel, d.one]
    right_inv := by
      intro f
      apply LocallyConstant.ext
      intro x
      change f (d.act (d.act x g) g⁻¹) = f x
      rw [← d.mul, mul_inv_cancel, d.one]
    map_mul' := fun _ _ => rfl }
  map_one' := by
    apply MulEquiv.ext
    intro f
    apply LocallyConstant.ext
    intro x
    change f (d.act x 1) = f x
    rw [d.one]
  map_mul' := by
    intro g h
    apply MulEquiv.ext
    intro f
    apply LocallyConstant.ext
    intro x
    change f (d.act x (g*h)) = f (d.act (d.act x g) h)
    rw [d.mul]

abbrev Ambient := SemidirectProduct (LocallyConstant X E) Q d.shift

theorem mul_apply (g h : d.Ambient) (x : X) :
    (g*h).left x = g.left x * h.left (d.act x g.right) := rfl

theorem inv_apply (g : d.Ambient) (x : X) :
    g⁻¹.left x = (g.left (d.act x g.right⁻¹))⁻¹ := rfl

theorem coc_one (x : X) : d.p x 1 = 1 := by
  have h := d.coc x 1 1
  rw [one_mul, d.one] at h
  exact (mul_left_cancel ((mul_one _).trans h).symm)

def admissible : Subgroup d.Ambient where
  carrier := {g | ∀ x, QuotientGroup.mk' S (g.left x) = d.p x g.right}
  one_mem' := by
    intro x
    change QuotientGroup.mk' S 1 = d.p x 1
    rw [map_one, d.coc_one]
  mul_mem' := by
    intro g h hg hh x
    rw [d.mul_apply, map_mul, hg, hh, SemidirectProduct.mul_right, d.coc]
  inv_mem' := by
    intro g hg x
    rw [d.inv_apply, map_inv, hg, SemidirectProduct.inv_right]
    have h := d.coc x g.right⁻¹ g.right
    rw [inv_mul_cancel, d.coc_one] at h
    exact inv_eq_of_mul_eq_one_left h.symm

def diag (s : S) : d.Ambient := ⟨LocallyConstant.const X s.val, 1⟩

noncomputable def lift (g : Q) : d.Ambient :=
  ⟨⟨fun x => (d.p x g).out, (d.loc g).comp Quotient.out⟩,g⟩

theorem exists_group [Finite E] [Group.FG Q] :
    ∃ H : Subgroup d.Ambient, Group.FG H ∧ H ≤ d.admissible ∧
      (∀ s, d.diag s ∈ H) ∧ Function.Surjective (fun g : H => g.val.right) := by
  obtain ⟨T, ht, hf⟩ := Group.fg_iff.mp (inferInstance : Group.FG Q)
  let gens := Set.range d.diag ∪ d.lift '' T
  let H := Subgroup.closure gens
  refine ⟨H, (Group.fg_iff_subgroup_fg _).mpr ((Subgroup.fg_iff _).mpr
    ⟨gens, rfl, (Set.finite_range _).union (hf.image _)⟩), ?_, ?_, ?_⟩
  · apply (Subgroup.closure_le _).mpr
    rintro _ (⟨s,rfl⟩ | ⟨g,_,rfl⟩)
    · intro x
      change QuotientGroup.mk' S s.val = d.p x 1
      rw [d.coc_one]
      exact (QuotientGroup.eq_one_iff _).mpr s.property
    · intro x
      exact QuotientGroup.out_eq' _
  · exact fun s => Subgroup.subset_closure (Or.inl ⟨s,rfl⟩)
  · let π := (SemidirectProduct.rightHom (φ := d.shift)).comp H.subtype
    change Function.Surjective π
    apply MonoidHom.range_eq_top.mp
    apply top_unique
    rw [← ht]
    apply (Subgroup.closure_le _).mpr
    intro g hg
    exact ⟨⟨d.lift g, Subgroup.subset_closure (Or.inr ⟨g,hg,rfl⟩)⟩,rfl⟩

def stabilizer (x : X) : Subgroup d.Ambient where
  carrier := {g | d.act x g.right = x ∧ g.left x = 1}
  one_mem' := ⟨d.one _, rfl⟩
  mul_mem' := by
    intro g h hg hh
    exact ⟨by rw [SemidirectProduct.mul_right, d.mul, hg.1, hh.1],
      by rw [d.mul_apply, hg.1, hg.2, hh.2, one_mul]⟩
  inv_mem' := by
    intro g hg
    have he : d.act x g.right⁻¹ = x := by
      calc
        _ = d.act (d.act x g.right) g.right⁻¹ := by rw [hg.1]
        _ = x := by rw [← d.mul, mul_inv_cancel, d.one]
    exact ⟨he, by rw [d.inv_apply, he, hg.2, inv_one]⟩

theorem stab_finite [Finite E] (x : X) (hx : (Set.range (d.act x)).Finite) :
    (d.stabilizer x).FiniteIndex := by
  classical
  have : Finite (Set.range (d.act x)) := hx.fintype.finite
  let j (g : d.Ambient) : Set.range (d.act x) × E :=
    (⟨d.act x g⁻¹.right, g⁻¹.right,rfl⟩, g⁻¹.left x)
  rw [finiteIndex_iff_finite_quotient]
  apply Finite.of_injective (fun q : d.Ambient ⧸ d.stabilizer x => j q.out)
  intro p q h
  have hm (g g' : d.Ambient) (he : j g = j g') : g⁻¹ * g' ∈ d.stabilizer x := by
    have ha : d.act x g⁻¹.right = d.act x g'⁻¹.right := congrArg (fun v => v.1.val) he
    have hb : g⁻¹.left x = g'⁻¹.left x := congrArg Prod.snd he
    exact ⟨by rw [SemidirectProduct.mul_right, d.mul, ha, ← d.mul,
      ← SemidirectProduct.mul_right, inv_mul_cancel]; exact d.one x,
      by rw [d.mul_apply, ha, hb, ← d.mul_apply, inv_mul_cancel]; rfl⟩
  exact (QuotientGroup.out_eq' p).symm.trans
    ((QuotientGroup.eq.mpr (hm _ _ h)).trans (QuotientGroup.out_eq' q))

theorem residual [Finite E] [T2Space X] : Group.ResiduallyFinite d.Ambient := by
  apply Group.residuallyFinite_iff_forall_finiteIndex.mpr
  intro g hg
  have hfix : ∀ x, d.act x g.right = x := by
    intro x
    by_contra h
    obtain ⟨y,hy,hp⟩ := d.periodic _ (isOpen_ne_fun (d.cont g.right) continuous_id) ⟨x,h⟩
    exact hy ((@hg (d.stabilizer y) (d.stab_finite y hp)).1)
  have hleft : g.left = 1 := by
    apply LocallyConstant.ext
    intro x
    change g.left x = 1
    by_contra h
    obtain ⟨y,hy,hp⟩ := d.periodic _ (g.left.isLocallyConstant {e | e ≠ 1}) ⟨x,h⟩
    exact hy ((@hg (d.stabilizer y) (d.stab_finite y hp)).2)
  exact SemidirectProduct.ext hleft (d.faithful _ hfix)

def proj (H : Subgroup d.Ambient) : H →* Q :=
  (SemidirectProduct.rightHom (φ := d.shift)).comp H.subtype

variable {H : Subgroup d.Ambient} (ok : H ≤ d.admissible)

include ok in
theorem ev_mem (w : (d.proj H).ker) (x : X) : w.val.val.left x ∈ S := by
  apply (QuotientGroup.eq_one_iff _).mp
  have he := ok w.val.property x
  have hw : w.val.val.right = 1 := w.property
  rw [hw, d.coc_one] at he
  exact he

def ev (ok : H ≤ d.admissible) : (d.proj H).ker →* (X → S) where
  toFun w x := ⟨w.val.val.left x, d.ev_mem ok w x⟩
  map_one' := rfl
  map_mul' a b := by
    funext x
    apply Subtype.ext
    change (a.val.val * b.val.val).left x = a.val.val.left x * b.val.val.left x
    have ha : a.val.val.right = 1 := a.property
    rw [d.mul_apply, ha, d.one]

theorem ev_injective (ok : H ≤ d.admissible) : Function.Injective (d.ev ok) := by
  intro a b he
  apply Subtype.ext
  apply Subtype.ext
  apply SemidirectProduct.ext
  · apply LocallyConstant.ext
    intro x
    exact congrArg S.subtype (congrFun he x)
  · exact (show a.val.val.right = 1 from a.property).trans
      (show b.val.val.right = 1 from b.property).symm

theorem conj_formula (g : H) (a : (d.proj H).ker) (x : X) :
    (MulAut.conjNormal g a).val.val.left x =
    g.val.left x * a.val.val.left (d.act x g.val.right) * (g.val.left x)⁻¹ := by
  change (g.val * a.val.val * g.val⁻¹).left x = _
  have ha : a.val.val.right = 1 := a.property
  rw [d.mul_apply, d.mul_apply, SemidirectProduct.mul_right, ha, mul_one, d.inv_apply,
    ← d.mul, mul_inv_cancel, d.one]

theorem equiv_eval (ok : H ≤ d.admissible) (g : H) (a : (d.proj H).ker) (x : X) :
    d.ev ok (MulAut.conjNormal g a) x = 1 ↔ d.ev ok a (d.act x (d.proj H g)) = 1 := by
  rw [← S.subtype_injective.eq_iff, ← S.subtype_injective.eq_iff (a := d.ev ok a _)]
  change (MulAut.conjNormal g a).val.val.left x = 1 ↔
    a.val.val.left (d.act x g.val.right) = 1
  rw [d.conj_formula, mul_inv_eq_one, mul_eq_left]

theorem const_ev (ok : H ≤ d.admissible) (hd : ∀ s, d.diag s ∈ H) (s : S) :
    (fun _ => s) ∈ (d.ev ok).range :=
  ⟨⟨⟨d.diag s, hd s⟩, rfl⟩, rfl⟩

theorem ev_sep (ok : H ≤ d.admissible) (hd : ∀ s, d.diag s ∈ H)
    (surj : Function.Surjective (d.proj H))
    (diff : ∀ x y, x ≠ y → ∃ t, ∀ e : E, QuotientGroup.mk' S e = (d.p y t)⁻¹ * d.p x t →
      ∃ s : S, e * s.val ≠ s.val * e)
    (x y : X) (hxy : x ≠ y) :
    ∃ w, d.ev ok w x = 1 ∧ d.ev ok w y ≠ 1 := by
  obtain ⟨t, ht⟩ := diff x y hxy
  obtain ⟨g,rfl⟩ := surj t
  let f := g.val.left
  have eq (u : X) : QuotientGroup.mk' S (f u) = d.p u (d.proj H g) := ok g.property u
  obtain ⟨s, hs⟩ := ht ((f y)⁻¹ * f x) (by rw [map_mul, map_inv, eq, eq])
  let w : (d.proj H).ker := MulAut.conjNormal g ⟨⟨d.diag s, hd s⟩,rfl⟩
  have hw (u : X) : (d.ev ok w u).val = f u * s.val * (f u)⁻¹ :=
    d.conj_formula g _ u
  obtain ⟨a,ha⟩ := d.const_ev ok hd (d.ev ok w x)
  refine ⟨w * a⁻¹, by rw [map_mul, map_inv, ha]; exact mul_inv_cancel _, ?_⟩
  rw [map_mul, map_inv, ha, Pi.mul_apply, Pi.inv_apply]
  intro he
  have h := congrArg S.subtype (mul_inv_eq_one.mp he)
  change (d.ev ok w y).val = (d.ev ok w x).val at h
  rw [hw, hw] at h
  apply hs
  have ht := congrArg (fun z => (f y)⁻¹ * z * f x) h
  simp only [← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right] at ht
  simpa only [mul_assoc] using ht.symm

omit [S.Normal] in
theorem coset_noncentral (hcen : center S = ⊥) (e : E)
    (he : e ^ 2 ∈ S) (hne : e ^ 2 ≠ 1) : ∃ s : S, e * s.val ≠ s.val * e := by
  by_contra! h
  have hm : (⟨e ^ 2, he⟩ : S) ∈ center S := by
    apply mem_center_iff.mpr
    intro s
    exact Subtype.ext ((show Commute e s.val from h s).pow_left 2).symm
  rw [hcen] at hm
  exact hne (congrArg S.subtype (show (⟨e ^ 2,he⟩ : S) = 1 from hm))

theorem eval_test (ok : H ≤ d.admissible) (D : Subgroup Q) (x : X)
    (hx : ∀ g ∈ D, d.act x g = x) (z : Q)
    (bad : ∀ e, QuotientGroup.mk' S e = d.p x z → e ^ 2 ≠ 1) :
    ∃ ev : D.comap (d.proj H) →* E, ∀ g : D.comap (d.proj H),
      d.proj H g = z → ev g ^ 2 ≠ 1 := by
  let f : D.comap (d.proj H) →* E := {
    toFun := fun g => g.val.val.left x
    map_one' := rfl
    map_mul' := by
      intro g h
      change (g.val.val * h.val.val).left x = _
      rw [d.mul_apply, hx g.val.val.right g.property] }
  refine ⟨f, fun g hg => bad _ ?_⟩
  rw [← hg]
  exact ok g.val.property x

theorem ev_support (ok : H ≤ d.admissible) (a : (d.proj H).ker) :
    {x | d.ev ok a x ≠ 1} = {x | a.val.val.left x ≠ 1} := by
  ext x
  exact not_congr S.subtype_injective.eq_iff.symm

end System
end MO509760

namespace MO509760
open Subgroup

theorem from_system {X Q E : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [Infinite X] [Group Q] [Group.FG Q] [Group E] [Finite E]
    (S : Subgroup E) [S.Normal] [Group.IsPerfect S] [IsSimpleGroup S]
    (τ : E) (square : τ ^ 2 ∈ S) (odd : ∀ s ∈ S, (s * τ) ^ 2 ≠ 1)
    (D : ℕ → Subgroup Q) (z : ℕ → Q) (d : System X Q (E ⧸ S))
    (thick : ∀ U : Set X, IsOpen U → U.Nonempty → U.Infinite)
    (sep : ∀ x y : X, x ≠ y → ∃ t, (d.p y t)⁻¹ * d.p x t = QuotientGroup.mk' S τ)
    (periods : ∀ m : ℕ, m ≠ 0 → ∃ k : ℕ, k ≠ 0 ∧ m ∣ k ∧
      ∃ x, (∀ g ∈ D k, d.act x g = x) ∧ d.p x (z k) = QuotientGroup.mk' S τ) :
    ∃ (G : Type) (_ : Group G) (_ : Group.FG G) (_ : Group.ResiduallyFinite G) (π : G →* Q),
      Function.Surjective π ∧ Infinite π.ker ∧ Group.IsPerfect π.ker ∧ SmallImages π ∧
      ∀ m : ℕ, m ≠ 0 → ∃ k : ℕ, k ≠ 0 ∧ m ∣ k ∧
        ∃ ev : (D k).comap π →* E,
          ∀ g : (D k).comap π, π g = z k → ev g ^ 2 ≠ 1 := by
  have := d.residual
  obtain ⟨H, fg, ok, hd, surj⟩ := d.exists_group
  let π := d.proj H
  have hs : Function.Surjective π := surj
  have bad (e : E) (he : QuotientGroup.mk' S e = QuotientGroup.mk' S τ) :
      e ^ 2 ≠ 1 := by
    have h := odd (e / τ) (QuotientGroup.eq_iff_div_mem.mp he)
    rwa [div_mul_cancel] at h
  have diff : ∀ x y, x ≠ y → ∃ t, ∀ e : E, QuotientGroup.mk' S e = (d.p y t)⁻¹ * d.p x t →
      ∃ s : S, e * s.val ≠ s.val * e := by
    intro x y hxy
    obtain ⟨t, ht⟩ := sep x y hxy
    refine ⟨t, fun e he => System.coset_noncentral simple_center e ?_ (bad _ (he.trans ht))⟩
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' S (e ^ 2) = 1
    rw [map_pow, he, ht, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr square
  have cl (a) : IsClosed {x | d.ev ok a x ≠ 1} := by
    rw [d.ev_support ok]
    exact isClosed_compl_iff.mpr (a.val.val.left.isLocallyConstant.isOpen_fiber 1)
  have op (a) : IsOpen {x | d.ev ok a x ≠ 1} := by
    rw [d.ev_support ok]
    exact a.val.val.left.isLocallyConstant {e | e ≠ 1}
  have full (a) (ha : a ≠ 1) : {x | d.ev ok a x ≠ 1}.Infinite := by
    apply thick _ (op a)
    by_contra h
    apply ha
    apply d.ev_injective ok
    rw [map_one]
    exact funext fun x => not_not.mp fun hne => h ⟨x,hne⟩
  have recurs (F : Subgroup H) (hf : F.FiniteIndex) (Z : Set X) (hc : IsClosed Z)
      (hne : Z ≠ Set.univ) (inv : ∀ x ∈ Z, ∀ g ∈ F, d.act x (π g) ∈ Z) : Z.Finite := by
    have hi : π.range.FiniteIndex := by rw [π.range_eq_top_of_surjective hs]; infer_instance
    apply d.recurrence _ (finiteIndex_map_of_range π hi F hf) Z hc hne
    rintro x hx _ ⟨g, hg, rfl⟩
    exact inv x hx g hg
  obtain ⟨inf, perf, small⟩ := kernel_of_action π (d.ev ok) (d.ev_injective ok)
    (d.const_ev ok hd) cl op (fun x g => d.act x (π g)) (d.equiv_eval ok)
    recurs full (d.ev_sep ok hd hs diff) (fun g => d.faithful (π g))
  refine ⟨H, inferInstance, fg, inferInstance, π, hs, inf, perf, small, ?_⟩
  intro m hm
  obtain ⟨k, hk, hmk, x, hx, he⟩ := periods m hm
  exact ⟨k, hk, hmk, d.eval_test ok (D k) x hx (z k) (fun e h => bad e (h.trans he))⟩

abbrev Bit := Multiplicative (ZMod 2)
def bit : Bit := Multiplicative.ofAdd 1

theorem bit_cases : ∀ x : Bit, x = 1 ∨ x = bit := by decide

noncomputable def decode {B : Type} [Group B] (t : B) (ht : t ^ 2 = 1) : Bit →* B where
  toFun b := if b = 1 then 1 else t
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl
    · simp
    · simp
    · simp
    · rw [show bit * bit = 1 by decide, if_pos rfl, if_neg (by decide : bit ≠ 1), ← sq, ht]

def System.push {X Q B : Type} [TopologicalSpace X] [Group Q] [Group B]
    (d : System X Q Bit) (f : Bit →* B) : System X Q B where
  act := d.act
  one := d.one
  mul := d.mul
  cont := d.cont
  p x g := f (d.p x g)
  loc g := (d.loc g).comp f
  coc x g h := by rw [d.coc, map_mul]
  faithful := d.faithful
  periodic := d.periodic
  recurrence := d.recurrence

def HasDynamics (Q : Type) [Group Q] (D : ℕ → Subgroup Q) (z : ℕ → Q) : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X) (_ : Infinite X)
    (d : System X Q Bit),
    (∀ U : Set X, IsOpen U → U.Nonempty → U.Infinite) ∧
    (∀ x y : X, x ≠ y → ∃ t, d.p x t ≠ d.p y t) ∧
    (∀ m : ℕ, m ≠ 0 → ∃ k : ℕ, k ≠ 0 ∧ m ∣ k ∧
      ∃ x, (∀ g ∈ D k, d.act x g = x) ∧ d.p x (z k) = bit)

theorem dynamics_to_group {Q E : Type} [Group Q] [Group.FG Q] [Group E] [Finite E]
    (S : Subgroup E) [S.Normal] [Group.IsPerfect S] [IsSimpleGroup S]
    (τ : E) (square : τ ^ 2 ∈ S) (odd : ∀ s ∈ S, (s * τ) ^ 2 ≠ 1)
    (D : ℕ → Subgroup Q) (z : ℕ → Q) (dyn : HasDynamics Q D z) :
    ∃ (G : Type) (_ : Group G) (_ : Group.FG G) (_ : Group.ResiduallyFinite G) (π : G →* Q),
      Function.Surjective π ∧ Infinite π.ker ∧ Group.IsPerfect π.ker ∧ SmallImages π ∧
      ∀ m : ℕ, m ≠ 0 → ∃ k : ℕ, k ≠ 0 ∧ m ∣ k ∧
        ∃ ev : (D k).comap π →* E,
          ∀ g : (D k).comap π, π g = z k → ev g ^ 2 ≠ 1 := by
  obtain ⟨X, topX, compactX, t2, inf, d, thick, sep, periods⟩ := dyn
  let t := QuotientGroup.mk' S τ
  have ht : t ^ 2 = 1 := by
    unfold t
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr square
  have hb : decode t ht bit = t := if_neg (t := 1) (by decide : bit ≠ 1)
  apply from_system S τ square odd D z (d.push (decode t ht)) thick
  · intro x y hne
    obtain ⟨g, hg⟩ := sep _ _ hne
    refine ⟨g, ?_⟩
    change (decode t ht (d.p y g))⁻¹ * decode t ht (d.p x g) = t
    rw [← map_inv, ← map_mul]
    rcases bit_cases ((d.p y g)⁻¹ * d.p x g) with h | h
    · exact (hg (inv_mul_eq_one.mp h).symm).elim
    · rw [h, hb]
  · intro m hm
    obtain ⟨k, hk, hd, x, hx, he⟩ := periods m hm
    exact ⟨k,hk,hd,x,hx, (congrArg (decode t ht) he).trans hb⟩

end MO509760

namespace MO509760

open Heis

def DynamicsGoal : Prop :=
  ∀ r : ℕ, 0 < r → HasDynamics (Heis (Fin r) 1)
    (fun k => (dilate k).range) (fun k => dilate k (cen 1))

theorem counterexample_of_dynamics (dyn : DynamicsGoal) :
    ¬ (type_of% @OMA.S_mo_509760.main) := by
  obtain ⟨E, inst, fe, S, τ, nS, simpS, perfS, sqS, odd⟩ := finite_obstruction
  let r := Fintype.card E + 1
  obtain ⟨G, groupG, fg, rf, π, hs, hi, hp, small, tests⟩ :=
    dynamics_to_group S τ sqS odd _ _ (dyn r (Nat.succ_pos _))
  have hsize : Fintype.card E < Fintype.card (Fin r) := by
    rw [Fintype.card_fin]
    exact Nat.lt_succ_self _
  exact counterexample_of_scaled_tests hsize π hs small tests

end MO509760

namespace MO509760

open scoped Pointwise
variable {Q : Type} [Group Q]

def view (p : Q → Bit) (g h : Q) : Bit := (p g)⁻¹ * p (g*h)

theorem view_mul (p : Q → Bit) (g h : Q) : view (view p g) h = view p (g*h) := by
  funext t
  simp [view, ← mul_assoc]

theorem view_one (p : Q → Bit) (g : Q) : view p g 1 = 1 := by simp [view]

theorem view_cont (g : Q) : Continuous (fun p : Q → Bit => view p g) :=
  continuous_pi fun t => (continuous_apply g).inv.mul (continuous_apply (g*t))

theorem view_id {p : Q → Bit} (hp : p 1 = 1) : view p 1 = p := by
  funext t
  simp [view, hp]

def Hit (p : Q → Bit) (T : Set Q) (q : Q → Bit) : Prop := ∀ t ∈ T, q t = p t

omit [Group Q] in
theorem hit_open (p : Q → Bit) {T : Set Q} (ht : T.Finite) :
    IsOpen {q | Hit p T q} := by
  rw [show {q | Hit p T q} = ⋂ t ∈ T, (fun q : Q → Bit => q t) ⁻¹' {p t} by
    ext q; simp [Hit]]
  exact ht.isOpen_biInter fun t _ => (isOpen_discrete _).preimage (continuous_apply t)

omit [Group Q] in
theorem hit_basis {U : Set (Q → Bit)} (hu : IsOpen U) {p} (hp : p ∈ U) :
    ∃ T : Set Q, T.Finite ∧ ∀ q, Hit p T q → q ∈ U := by
  obtain ⟨T, u, h, he⟩ := isOpen_pi_iff.mp hu p hp
  exact ⟨T, T.finite_toSet, fun q hq => he (fun i hi => (hq i hi).symm ▸ (h i hi).2)⟩

/-- A finite test for all invariant closed subsets of the orbit closure. -/
def Recurs (Y : Set (Q → Bit)) : Prop :=
  ∀ p ∈ Y, ∀ T : Set Q, T.Finite → ∀ D : Subgroup Q, D.FiniteIndex →
    ∃ A : Set (Q → Bit), A.Finite ∧ ∀ U : Set Q, U.Finite →
      ∃ V : Set Q, V.Finite ∧ ∀ q ∈ Y,
        (∃ g ∈ V, g ∈ D ∧ Hit p T (view q g)) ∨ ∃ a ∈ A, Hit a U q

variable {Y : Set (Q → Bit)}

theorem recurs_closure (recurs : Recurs Y) (D : Subgroup Q) (hd : D.FiniteIndex)
    (W : Set (Q → Bit)) (hw : IsOpen W) (hne : (W ∩ Y).Nonempty) :
    {q ∈ closure Y | ∀ g ∈ D, view q g ∉ W}.Finite := by
  classical
  obtain ⟨p, hw', hp⟩ := hne
  obtain ⟨T, ht, basis⟩ := hit_basis hw hw'
  obtain ⟨A, ha, h⟩ := recurs p hp T ht D hd
  apply ha.subset
  rintro q ⟨hq, avoid⟩
  by_contra hn
  obtain ⟨U, hu, miss⟩ := hit_basis (ha.isClosed.isOpen_compl) (show q ∈ Aᶜ from hn)
  obtain ⟨V, hv, cover⟩ := h U hu
  let B := U ∪ V ∪ (V * T)
  have hb : B.Finite := (hu.union hv).union (hv.mul ht)
  obtain ⟨r, hr, hy⟩ := mem_closure_iff.mp hq _ (hit_open q hb) (fun _ _ => rfl)
  rcases cover r hy with ⟨g,hg,hgd,good⟩ | ⟨a,ha',bad⟩
  · apply avoid g hgd
    apply basis
    intro t hT
    have h1 := hr g (Or.inl (Or.inr hg))
    have h2 := hr (g*t) (Or.inr ⟨g,hg,t,hT,rfl⟩)
    rw [← good t hT, view, view, h1, h2]
  · exact miss a (fun t htu => (bad t htu).symm.trans (hr t (Or.inl (Or.inl htu)))) ha'

theorem dynamics_of_recurs (D : ℕ → Subgroup Q) (z : ℕ → Q)
    (recurs : Recurs Y) (hi : Y.Infinite)
    (norm : ∀ q ∈ Y, q 1 = 1) (inv : ∀ q ∈ Y, ∀ g, view q g ∈ Y)
    (periodic : ∀ q ∈ Y, (Set.range (view q)).Finite)
    (faith : ∀ g, (∀ q ∈ Y, view q g = q) → g = 1)
    (per : ∀ m : ℕ, m ≠ 0 → ∃ k : ℕ, k ≠ 0 ∧ m ∣ k ∧
      ∃ q ∈ Y, (∀ g ∈ D k, view q g = q) ∧ q (z k) = bit) :
    HasDynamics Q D z := by
  let X := closure Y
  have hc : CompactSpace X := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have hinf : Infinite X := Set.infinite_coe_iff.mpr (hi.mono subset_closure)
  have norm' (q : X) : q.val 1 = 1 := by
    have h : closure Y ⊆ {p : Q → Bit | p 1 = 1} :=
      closure_minimal (fun a ha => norm a ha)
        (isClosed_eq (continuous_apply 1) continuous_const)
    exact h q.property
  have inv' (q : X) (g : Q) : view q.val g ∈ X := by
    have h : closure Y ⊆ (fun p => view p g) ⁻¹' closure Y :=
      closure_minimal (fun a ha => subset_closure (inv a ha g))
        (isClosed_closure.preimage (view_cont g))
    exact h q.property
  let act (q : X) (g : Q) : X := ⟨view q.val g, inv' q g⟩
  have meet (U : Set X) (hu : IsOpen U) (hne : U.Nonempty) :
      ∃ W : Set (Q → Bit), IsOpen W ∧ Subtype.val ⁻¹' W = U ∧ (W ∩ Y).Nonempty := by
    obtain ⟨q,hq⟩ := hne
    obtain ⟨W,hw,he⟩ := isOpen_induced_iff.mp hu
    exact ⟨W,hw,he,mem_closure_iff.mp q.property W hw
      (show q ∈ Subtype.val ⁻¹' W from he.symm ▸ hq)⟩
  have rec' (A : Subgroup Q) (ha : A.FiniteIndex) (Z : Set X) (hz : IsClosed Z)
      (hn : Z ≠ Set.univ) (h : ∀ x ∈ Z, ∀ g ∈ A, act x g ∈ Z) : Z.Finite := by
    obtain ⟨W,hw,he,hne⟩ := meet Zᶜ hz.isOpen_compl (by by_contra hh; apply hn; ext x; simp; exact not_not.mp fun hx => hh ⟨x,hx⟩)
    apply ((recurs_closure recurs A ha W hw hne).preimage Subtype.val_injective.injOn).subset
    intro q hq
    refine ⟨q.property, fun g hg hmem => ?_⟩
    have hh : act q g ∈ Subtype.val ⁻¹' W := hmem
    rw [he] at hh
    exact hh (h q hq g hg)
  let d : System X Q Bit := {
    act := act
    one := fun x => Subtype.ext (view_id (norm' x))
    mul := fun x g h => Subtype.ext (view_mul _ _ _).symm
    cont := fun g => ((view_cont g).comp continuous_subtype_val).subtype_mk _
    p := fun x g => x.val g
    loc := fun g => (IsLocallyConstant.iff_continuous _).mpr
      ((continuous_apply g).comp continuous_subtype_val)
    coc := by
      intro x g h
      change x.val (g*h) = x.val g * ((x.val g)⁻¹ * x.val (g*h))
      rw [mul_inv_cancel_left]
    faithful := fun g h => faith g (fun q hq =>
      congrArg Subtype.val (h ⟨q,subset_closure hq⟩))
    periodic := by
      intro U hu hne
      obtain ⟨W,_,he,q,hq,hy⟩ := meet U hu hne
      let a : X := ⟨q,subset_closure hy⟩
      refine ⟨a, he ▸ (show a ∈ Subtype.val ⁻¹' W from hq), ?_⟩
      apply ((periodic q hy).preimage Subtype.val_injective.injOn).subset
      rintro _ ⟨g,rfl⟩
      exact ⟨g,rfl⟩
    recurrence := rec' }
  refine ⟨X, inferInstance, hc, inferInstance, hinf, d, ?_, ?_, ?_⟩
  · intro U hu hne hfin
    obtain ⟨W,hw,he,hwy⟩ := meet U hu hne
    have hf : (W ∩ Y).Finite := by
      apply (hfin.image Subtype.val).subset
      rintro q ⟨h1,h2⟩
      exact ⟨⟨q,subset_closure h2⟩, he ▸ (show (⟨q,subset_closure h2⟩ : X) ∈
        Subtype.val ⁻¹' W from h1),rfl⟩
    have h0 := recurs_closure recurs ⊤ inferInstance W hw hwy
    have h1 := hf.biUnion (t := fun p => Set.range (view p)) (fun q hq => periodic q hq.2)
    apply hi
    apply (h0.union h1).subset
    intro q hq
    by_cases h : ∃ g, view q g ∈ W
    · obtain ⟨g,hg⟩ := h
      exact Or.inr (Set.mem_biUnion ⟨hg,inv q hq g⟩ ⟨g⁻¹, by
        rw [view_mul, mul_inv_cancel, view_id (norm q hq)]⟩)
    · exact Or.inl ⟨subset_closure hq, fun g _ hg => h ⟨g,hg⟩⟩
  · intro x y hn
    by_contra! he
    exact hn (Subtype.ext (funext he))
  · intro m hm
    obtain ⟨k,hk,hd,q,hq,hfix,hbit⟩ := per m hm
    exact ⟨k,hk,hd,⟨q,subset_closure hq⟩,fun g hg => Subtype.ext (hfix g hg),hbit⟩

end MO509760

namespace MO509760
open scoped Pointwise

variable {Q : Type} [Group Q]

structure Walk (Q : Type) [Group Q] where
  gen : Set Q
  fin : gen.Finite
  unit : 1 ∈ gen
  sym : ∀ x ∈ gen, x⁻¹ ∈ gen
  all : Subgroup.closure gen = ⊤

theorem walk_exists (Q : Type) [Group Q] [Group.FG Q] : Nonempty (Walk Q) := by
  obtain ⟨A,hA,hf⟩ := Group.fg_iff.mp (inferInstance : Group.FG Q)
  refine ⟨⟨insert 1 (A ∪ A⁻¹), (hf.union hf.inv).insert _, Set.mem_insert _ _, ?_, ?_⟩⟩
  · rintro x (rfl | h | h)
    · simp
    · exact Or.inr (Or.inr (by simpa using h))
    · exact Or.inr (Or.inl h)
  · exact top_unique (hA ▸ Subgroup.closure_mono (show A ⊆ insert 1 (A ∪ A⁻¹) from
      fun _ h => Or.inr (Or.inl h)))

namespace Walk
variable (w : Walk Q)

def near (r : ℕ) (x y : Q) : Prop := x⁻¹ * y ∈ w.gen ^ r

theorem refl (r : ℕ) (x : Q) : w.near r x x := by
  unfold near
  rw [inv_mul_cancel]
  exact Set.one_mem_pow w.unit

theorem mono {r s : ℕ} {x y : Q} (h : r ≤ s) (a : w.near r x y) : w.near s x y :=
  Set.pow_subset_pow_right w.unit h a

theorem trans {r s : ℕ} {x y z : Q} (a : w.near r x y) (b : w.near s y z) :
    w.near (r+s) x z := by
  unfold near
  rw [pow_add]
  exact ⟨_,a,_,b,by simp [mul_assoc]⟩

theorem split {r s : ℕ} {x z : Q} (a : w.near (r+s) x z) :
    ∃ y, w.near r x y ∧ w.near s y z := by
  unfold near at a
  rw [pow_add] at a
  obtain ⟨g,hg,k,hk,he⟩ := a
  refine ⟨x*g, by unfold near; rwa [inv_mul_cancel_left], ?_⟩
  unfold near
  rwa [mul_inv_rev, mul_assoc, ← he, inv_mul_cancel_left]

theorem inverse {r : ℕ} {a : Q} (ha : a ∈ w.gen ^ r) : a⁻¹ ∈ w.gen ^ r := by
  induction r generalizing a with
  | zero => rw [pow_zero, Set.mem_one] at ha; simp [ha]
  | succ n ih =>
    rw [pow_succ] at ha
    obtain ⟨x,hx,y,hy,rfl⟩ := ha
    rw [pow_succ', mul_inv_rev]
    exact ⟨_,w.sym _ hy,_,ih hx,rfl⟩

theorem symm {r : ℕ} {x y : Q} (a : w.near r x y) : w.near r y x := by
  unfold near
  simpa using w.inverse (a := x⁻¹*y) a

theorem left (r : ℕ) (g x y : Q) : w.near r (g*x) (g*y) ↔ w.near r x y := by
  simp [near, mul_assoc]

theorem fin_pow (n : ℕ) : (w.gen ^ n).Finite := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact ih.mul w.fin

theorem bound (x : Q) : ∃ n, x ∈ w.gen ^ n := by
  have hx : x ∈ Subgroup.closure w.gen := w.all.symm ▸ Subgroup.mem_top _
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact ⟨1,by rwa [pow_one]⟩
  | one => exact ⟨0,Set.one_mem_pow w.unit⟩
  | mul x y _ _ ih ik =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨m,hm⟩ := ik
    exact ⟨n+m,by rw [pow_add]; exact ⟨_,hn,_,hm,rfl⟩⟩
  | inv x _ ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n,w.inverse hn⟩

theorem radius {T : Set Q} (ht : T.Finite) : ∃ n, T ⊆ w.gen ^ n := by
  choose r hr using w.bound
  obtain ⟨n,hn⟩ := (ht.image r).exists_le
  exact ⟨n,fun t h => Set.pow_subset_pow_right w.unit (hn _ ⟨t,h,rfl⟩) (hr _)⟩

theorem first_exit {U : Set Q} {r : ℕ} {x y : Q} (hx : x ∈ U) (hy : y ∉ U)
    (h : w.near r x y) : ∃ a ∈ U, w.near r x a ∧ ∃ b ∉ U, w.near 1 a b := by
  induction r generalizing y with
  | zero =>
    unfold near at h
    rw [pow_zero, Set.mem_one, inv_mul_eq_one] at h
    exact (hy (h ▸ hx)).elim
  | succ n ih =>
    obtain ⟨z,hz,hzy⟩ := w.split h
    by_cases hzu : z ∈ U
    · exact ⟨z,hzu,w.mono (Nat.le_succ n) hz,y,hy,hzy⟩
    obtain ⟨a,ha,hxa,hb⟩ := ih hzu hz
    exact ⟨a,ha,w.mono (Nat.le_succ n) hxa,hb⟩

/-- Eroding a finite neighborhood gives an exterior point with a clear ball
at each smaller scale. -/
theorem region {T : Set Q} (ht : T.Finite) (d : ℕ) :
    ∃ C : Set Q, C.Finite ∧ T ⊆ C ∧ ∀ x ∉ C, ∀ a ≤ d,
      ∃ y, w.near a x y ∧ ∀ z ∈ C, ¬ w.near a y z := by
  let U := T * w.gen ^ d
  let C := {x | ∀ z, w.near d x z → z ∈ U}
  refine ⟨C, (ht.mul (w.fin_pow d)).subset (fun x hx => hx x (w.refl _ _)), ?_, ?_⟩
  · exact fun x hx z hz => ⟨x,hx,_,hz,mul_inv_cancel_left _ _⟩
  intro x hx a ha
  change ¬ ∀ z, w.near d x z → z ∈ U at hx
  push Not at hx
  obtain ⟨t,ht',hno⟩ := hx
  obtain ⟨y,hy,hyt⟩ := w.split (r := a) (s := d-a) (w.mono (by omega) ht')
  exact ⟨y,hy,fun z hz h => hno (hz _ (w.mono (by omega) (w.trans (w.symm h) hyt)))⟩

end Walk
end MO509760

namespace MO509760
open scoped Pointwise
open Subgroup
variable {Q : Type} [Group Q]

structure Lattice (Q : Type) [Group Q] where
  H : ℕ → Subgroup Q
  z : ℕ → Q
  χ : ∀ k, H k →* Bit
  mark : ∀ k, k ≠ 0 → ∃ h : H k, h.val = z k ∧ χ k h = bit
  finite : ∀ k, k ≠ 0 → (H k).FiniteIndex
  nest : ∀ a b, a ∣ b → H b ≤ H a
  cofinal : ∀ D : Subgroup Q, D.FiniteIndex → ∃ m : ℕ, m ≠ 0 ∧ ∀ k, m ∣ k → H k ≤ D
  refine : ∀ T : Set Q, T.Finite → ∀ m : ℕ, m ≠ 0 →
    ∃ k : ℕ, k ≠ 0 ∧ m ∣ k ∧ ∀ x ∈ T, ∀ y ∈ T, x * y⁻¹ ∈ H k → x = y

structure Frame (Q : Type) [Group Q] where
  H : Subgroup Q
  T : Set Q
  fin : T.Finite
  unit : 1 ∈ T
  cover : ∀ x : Q, ∃ h ∈ H, ∃ t ∈ T, h * t = x
  uniq : ∀ h ∈ H, ∀ t ∈ T, h * t ∈ T → h = 1

namespace Frame

def trivial (Q : Type) [Group Q] : Frame Q where
  H := ⊤
  T := {1}
  fin := Set.finite_singleton _
  unit := rfl
  cover x := ⟨x,mem_top _,1,rfl,mul_one _⟩
  uniq := by
    rintro h _ _ rfl ht
    exact (mul_one h).symm.trans ht

variable (A : Frame Q)

theorem unique {g h t u : Q} (hg : g ∈ A.H) (hh : h ∈ A.H) (ht : t ∈ A.T)
    (hu : u ∈ A.T) (he : g*t = h*u) : g = h := by
  have a := A.uniq _ (A.H.mul_mem (A.H.inv_mem hh) hg) t ht
    (by rw [mul_assoc, he, inv_mul_cancel_left]; exact hu)
  exact (inv_mul_eq_one.mp a).symm

theorem enlarge (H : Subgroup Q) [H.FiniteIndex] (T : Set Q)
    (h1 : (1 : Q) ∈ T) (sep : ∀ x ∈ T, ∀ y ∈ T, x * y⁻¹ ∈ H → x = y) :
    ∃ B : Frame Q, B.H = H ∧ T ⊆ B.T := by
  classical
  let f (x : Q) : Q ⧸ H := ↑(x⁻¹)
  have hf (x y : Q) : f x = f y ↔ x * y⁻¹ ∈ H := by
    unfold f
    rw [QuotientGroup.eq, inv_inv]
  have pick (q : Q ⧸ H) : ∃ y : Q, f y = q ∧ ∀ x ∈ T, f x = q → x = y := by
    by_cases h : ∃ x ∈ T, f x = q
    · obtain ⟨x,hx,rfl⟩ := h
      exact ⟨x,rfl,fun y hy he => sep _ hy _ hx ((hf _ _).mp he)⟩
    exact ⟨q.out⁻¹,by unfold f; rw [inv_inv, QuotientGroup.out_eq'],
      fun x hx hq => (h ⟨x,hx,hq⟩).elim⟩
  choose s hs prop using pick
  have sub : T ⊆ Set.range s := fun x hx => ⟨f x,(prop _ x hx rfl).symm⟩
  refine ⟨⟨H, Set.range s, Set.finite_range _, sub h1, ?_, ?_⟩,rfl,sub⟩
  · intro x
    exact ⟨x * (s (f x))⁻¹,(hf _ _).mp (hs _).symm,_,⟨_,rfl⟩,inv_mul_cancel_right _ _⟩
  · rintro h hh _ ⟨a,rfl⟩ ⟨b,hb⟩
    have he : b = a := by
      rw [← hs b, ← hs a, hf, hb, mul_inv_cancel_right]
      exact hh
    subst b
    exact (mul_right_cancel (hb.symm.trans (one_mul _).symm))

def Tiles (B : Frame Q) : Prop :=
  ∀ x ∈ B.T, ∃ h ∈ A.H, h⁻¹*x ∈ A.T ∧ ∀ t ∈ A.T, h*t ∈ B.T

theorem join (B : Frame Q) (le : B.H ≤ A.H) :
    ∃ C : Frame Q, C.H = B.H ∧ C.T = (B.T ∩ (A.H : Set Q)) * A.T ∧ A.Tiles C := by
  let U := B.T ∩ (A.H : Set Q)
  refine ⟨⟨B.H, U * A.T, (B.fin.subset Set.inter_subset_left).mul A.fin,
    ⟨1,⟨B.unit,A.H.one_mem⟩,1,A.unit,one_mul _⟩,?_,?_⟩,rfl,rfl,?_⟩
  · intro x
    obtain ⟨g,hg,t,ht,rfl⟩ := A.cover x
    obtain ⟨h,hh,u,hu,rfl⟩ := B.cover g
    have hA := (A.H.mul_mem_cancel_left (le hh)).mp hg
    exact ⟨h,hh,u*t,⟨u,⟨hu,hA⟩,t,ht,rfl⟩,(mul_assoc _ _ _).symm⟩
  · rintro h hh _ ⟨g,hg,t,ht,rfl⟩ ⟨u,hu,v,hv,he⟩
    change u * v = h * (g*t) at he
    have eq := A.unique hu.2 (A.H.mul_mem (le hh) hg.2) hv ht (he.trans (mul_assoc _ _ _).symm)
    exact B.uniq h hh g hg.1 (eq ▸ hu.1)
  · rintro _ ⟨g,hg,t,ht,rfl⟩
    exact ⟨g,hg.2,by simpa using ht,fun t ht => ⟨g,hg,t,ht,rfl⟩⟩

theorem Tiles.trans {A B C : Frame Q} (h : A.Tiles B) (g : B.Tiles C) (le : B.H ≤ A.H) :
    A.Tiles C := by
  intro x hx
  obtain ⟨u,hu,hx',hall⟩ := g x hx
  obtain ⟨v,hv,hx'',hall'⟩ := h _ hx'
  exact ⟨u*v,A.H.mul_mem (le hu) hv,by rw [mul_inv_rev,mul_assoc]; exact hx'',
    fun t ht => by rw [mul_assoc]; exact hall _ (hall' t ht)⟩

theorem extend (L : Lattice Q) (m : ℕ) (hm : m ≠ 0)
    (le : ∀ k, m ∣ k → L.H k ≤ A.H) {U : Set Q} (hu : U.Finite) :
    ∃ (k : ℕ) (B : Frame Q), k ≠ 0 ∧ m ∣ k ∧ B.H = L.H k ∧ U ⊆ B.T ∧ A.Tiles B := by
  let V := insert 1 (U * A.T⁻¹)
  obtain ⟨k,hk,hd,hsep⟩ := L.refine V ((hu.mul A.fin.inv).insert _) m hm
  have := L.finite _ hk
  obtain ⟨B,hB,sub⟩ := enlarge (L.H k) V (Set.mem_insert _ _) hsep
  obtain ⟨C,hC,e,tiles⟩ := A.join B (hB ▸ le k hd)
  refine ⟨k,C,hk,hd,hC.trans hB,?_,tiles⟩
  intro x hx
  obtain ⟨g,hg,t,ht,rfl⟩ := A.cover x
  rw [e]
  exact ⟨g,⟨sub (Or.inr ⟨_,hx,t⁻¹,by simpa using ht,mul_inv_cancel_right _ _⟩),hg⟩,t,ht,rfl⟩

end Frame
end MO509760

namespace MO509760
open scoped Pointwise
open Subgroup
variable {Q : Type} [Group Q]

namespace Frame

noncomputable def base (A : Frame Q) (x : Q) : Q := (A.cover x).choose

theorem base_spec (A : Frame Q) (x : Q) :
    A.base x ∈ A.H ∧ (A.base x)⁻¹*x ∈ A.T := by
  obtain ⟨hg,t,ht,he⟩ := (A.cover x).choose_spec
  exact ⟨hg, by change A.base x * t = x at he; rwa [← inv_mul_eq_iff_eq_mul.mpr he.symm] at ht⟩

theorem base_eq (A : Frame Q) {x g : Q} (hg : g ∈ A.H) (ht : g⁻¹*x ∈ A.T) :
    A.base x = g :=
  A.unique (A.base_spec x).1 hg (A.base_spec x).2 ht
    ((mul_inv_cancel_left _ _).trans (mul_inv_cancel_left _ _).symm)

theorem base_mul (A : Frame Q) {g t : Q} (hg : g ∈ A.H) (ht : t ∈ A.T) :
    A.base (g*t) = g := A.base_eq hg (by simpa using ht)

theorem Tiles.full {A B : Frame Q} (h : A.Tiles B) {x : Q} (hx : x ∈ B.T) :
    ∀ t ∈ A.T, A.base x * t ∈ B.T := by
  obtain ⟨g,hg,ht,hall⟩ := h x hx
  rwa [A.base_eq hg ht]

theorem Tiles.sub {A B : Frame Q} (h : A.Tiles B) : A.T ⊆ B.T := by
  intro t ht
  have hh := h.full B.unit t ht
  rwa [A.base_eq A.H.one_mem (by simpa using A.unit), one_mul] at hh

theorem tiles_self (A : Frame Q) : A.Tiles A := by
  intro x hx
  exact ⟨1,A.H.one_mem,by simpa using hx,fun t ht => by simpa using ht⟩

end Frame

structure Block (Q : Type) [Group Q] extends Frame Q where
  p : Q → Bit
  period : ∀ h ∈ H, ∀ x, view p (h*x) = view p x

namespace Block

def start (Q : Type) [Group Q] : Block Q where
  toFrame := Frame.trivial Q
  p := fun _ => 1
  period := fun _ _ _ => rfl

def Copy (A B : Block Q) (g : Q) : Prop :=
  ∀ t ∈ A.T, g*t ∈ B.T ∧ ∀ u ∈ A.T, (B.p (g*t))⁻¹ * B.p (g*u) = (A.p t)⁻¹ * A.p u

theorem Copy.trans {A B C : Block Q} {g h : Q} (a : Copy A B g) (b : Copy B C h) :
    Copy A C (h*g) := by
  intro t ht
  rw [mul_assoc]
  refine ⟨(b _ (a t ht).1).1,fun u hu => ?_⟩
  rw [mul_assoc, (b _ (a t ht).1).2 _ (a u hu).1, (a t ht).2 _ hu]

theorem twist (A : Frame Q) (H : Subgroup Q) (e : A.H = H)
    (χ : H →* Bit) (f : Q → Bit) :
    ∃ B : Block Q, B.toFrame = A ∧ (∀ t ∈ A.T, B.p t = f t) ∧
      ∀ h : H, view B.p 1 h.val = χ h := by
  subst H
  let b (x) : A.H := ⟨A.base x,(A.base_spec x).1⟩
  let p (x) := χ (b x) * f ((A.base x)⁻¹*x)
  have he (g : A.H) (x : Q) : A.base (g.val*x) = g.val * A.base x := by
    apply A.base_eq (A.H.mul_mem g.property (A.base_spec x).1)
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    exact (A.base_spec x).2
  have hp (g : A.H) (x : Q) : p (g.val*x) = χ g * p x := by
    have hb : b (g.val*x) = g * b x := Subtype.ext (he g x)
    unfold p
    rw [hb, he, mul_inv_rev, mul_assoc (A.base x)⁻¹, inv_mul_cancel_left, map_mul, mul_assoc]
  refine ⟨⟨A,p,?_⟩, rfl, ?_, ?_⟩
  · intro g hg x
    funext t
    let h : A.H := ⟨g,hg⟩
    change view p (h.val*x) t = _
    rw [view, view, mul_assoc, hp, hp, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  · intro t ht
    have h : A.base t = 1 := A.base_eq A.H.one_mem (by simpa using ht)
    have hb : b t = 1 := Subtype.ext h
    change p t = _
    simp [p, hb, h]
  · intro h
    change (p 1)⁻¹ * p (1*h.val) = _
    rw [one_mul, ← mul_one h.val, hp, mul_comm (χ h), inv_mul_cancel_left]

theorem orbit_finite (A : Block Q) (x : Q) : (Set.range (view (view A.p x))).Finite := by
  apply (A.fin.image (view A.p)).subset
  rintro _ ⟨g,rfl⟩
  obtain ⟨h,hh,t,ht,he⟩ := A.cover (x*g)
  exact ⟨t,ht,by rw [view_mul,← he,A.period _ hh]⟩

end Block

structure Nested (P : ℕ → Block Q) (n : ℕ) : Prop where
  tile : ∀ i j, i ≤ j → j ≤ n → (P i).Tiles (P j).toFrame
  le : ∀ i j, i ≤ j → j ≤ n → (P j).H ≤ (P i).H

namespace Nested
variable {P : ℕ → Block Q} {n : ℕ}

theorem same_base (chain : Nested P n) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n)
    {x : Q} {u : Q} (hu : u ∈ (P i).T) :
    (P j).base ((P i).base x * u) = (P j).base x := by
  let a := (P i).toFrame
  let b := (P j).toFrame
  let g := b.base x
  have hg := (b.base_spec x).1
  have hga : g ∈ a.H := chain.le i j hij hj hg
  have he : a.base (g⁻¹*x) = g⁻¹ * a.base x := by
    apply a.base_eq (a.H.mul_mem (a.H.inv_mem hga) (a.base_spec x).1)
    rw [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]
    exact (a.base_spec x).2
  apply b.base_eq hg
  change g⁻¹ * (a.base x * u) ∈ b.T
  rw [← mul_assoc, ← he]
  exact (chain.tile i j hij hj).full (b.base_spec x).2 _ hu

end Nested

end MO509760

namespace MO509760
open scoped Pointwise
variable {Q : Type} [Group Q] {P : ℕ → Block Q} {n : ℕ}

def Clean (A : Block Q) (J : Set Q) (x : Q) : Prop :=
  ∀ t ∈ A.T, A.base x * t ∉ J

theorem paint (chain : Nested P n) (J : Set Q) (u : Q → Bit) :
    ∃ f : Q → Bit, (∀ x ∈ J, f x = u x) ∧
    ∀ i ≤ n, ∀ x, Clean (P i) J x →
      ∃ l, i ≤ l ∧ l ≤ n ∧ Clean (P l) J x ∧
        ∀ t ∈ (P l).T, f ((P l).base x * t) = (P l).p ((P l).base x * t) := by
  classical
  let rank (x : Q) := Nat.findGreatest (fun j => Clean (P j) J x) n
  let f (x : Q) := if x ∈ J then u x else (P (rank x)).p x
  refine ⟨f,fun x hx => if_pos hx,?_⟩
  intro i hi x hx
  let l := rank x
  have hl : l ≤ n := Nat.findGreatest_le n
  have hcl : Clean (P l) J x := Nat.findGreatest_spec (P := fun j => Clean (P j) J x) hi hx
  refine ⟨l,Nat.le_findGreatest hi hx,hl,hcl,?_⟩
  intro t ht
  let y := (P l).base x * t
  have eq (j) (h : l ≤ j) (hj : j ≤ n) : Clean (P j) J y ↔ Clean (P j) J x := by
    unfold Clean y
    rw [chain.same_base h hj ht]
  have he : rank y = l := by
    apply le_antisymm
    · by_contra! h
      have hc : Clean (P (rank y)) J y :=
        Nat.findGreatest_spec (P := fun j => Clean (P j) J y) hl ((eq l le_rfl hl).mpr hcl)
      exact Nat.findGreatest_is_greatest (P := fun j => Clean (P j) J x)
        h (Nat.findGreatest_le n) ((eq _ h.le (Nat.findGreatest_le n)).mp hc)
    · exact Nat.le_findGreatest hl ((eq _ le_rfl hl).mpr hcl)
  change f y = (P l).p y
  unfold f
  rw [if_neg (show y ∉ J from hcl t ht), he]

def Diam (w : Walk Q) (A : Block Q) (a : ℕ) : Prop :=
  ∀ x ∈ A.T, ∀ y ∈ A.T, w.near a x y

theorem diam_exists (w : Walk Q) (A : Block Q) : ∃ a, Diam w A a := by
  obtain ⟨a,ha⟩ := w.radius (A.fin.inv.mul A.fin)
  exact ⟨a,fun x hx y hy => ha ⟨x⁻¹,by simpa using hx,y,hy,rfl⟩⟩

theorem diam_mono {w : Walk Q} {A B : Block Q} {a b : ℕ}
    (h : Diam w B a) (hs : A.T ⊆ B.T) (hle : a ≤ b) : Diam w A b :=
  fun x hx y hy => w.mono hle (h x (hs hx) y (hs hy))

theorem diam_base {w : Walk Q} {A : Block Q} {a : ℕ}
    (h : Diam w A a) (x : Q) {t : Q} (ht : t ∈ A.T) : w.near a x (A.base x * t) := by
  have hh := (w.left a (A.base x) _ _).mpr (h _ (A.base_spec x).2 _ ht)
  rwa [mul_inv_cancel_left] at hh

def Island (A : Block Q) (s : Q) (C : Set Q) :=
  {x | ∃ c ∈ C, A.base (s⁻¹*x) = A.base (s⁻¹*c)}

theorem island_close {w : Walk Q} {A : Block Q} {a : ℕ}
    (h : Diam w A a) {s x : Q} {C : Set Q} (hx : x ∈ Island A s C) :
    ∃ c ∈ C, w.near a x c := by
  obtain ⟨c,hc,he⟩ := hx
  have hh := h _ (A.base_spec (s⁻¹*x)).2 _ (A.base_spec (s⁻¹*c)).2
  rw [he, w.left, w.left] at hh
  exact ⟨c,hc,hh⟩

theorem island_tile (A : Block Q) (s : Q) (C : Set Q) (x : Q)
    (hx : x ∈ Island A s C) :
    ∃ g, g⁻¹*x ∈ A.T ∧ (∀ t ∈ A.T, g*t ∈ Island A s C) ∧
      ∀ t, view A.p (s⁻¹ * (g*t)) = view A.p t := by
  let b := A.base (s⁻¹*x)
  have hb := A.base_spec (s⁻¹*x)
  refine ⟨s*b,by rw [mul_inv_rev,mul_assoc]; exact hb.2,?_,?_⟩
  · obtain ⟨c,hc,he⟩ := hx
    intro t ht
    refine ⟨c,hc,?_⟩
    rw [mul_assoc, inv_mul_cancel_left, A.base_mul hb.1 ht, he]
  · intro t
    rw [mul_assoc, inv_mul_cancel_left, A.period _ hb.1]

structure Step (w : Walk Q) (P : ℕ → Block Q) (n j : ℕ) (s : Q) (B : Block Q) : Prop where
  tile : (P n).Tiles B.toFrame
  le : B.H ≤ (P n).H
  repeatTile : ∃ h ∈ (P n).H, (P n).Copy B h
  implant : ∀ x ∈ w.gen ^ n, B.p (s*x) = (P j).p x ∧ s*x ∈ B.T
  shape : ∃ (d : ℕ) (J : Set Q), 1 ≤ d ∧ Diam w (P n) d ∧ J ⊆ B.T ∧
    (∀ x ∈ J, ∀ y, w.near (10*d+10) x y → y ∈ B.T) ∧
    (∀ x ∈ J, B.p x = (P j).p (s⁻¹*x)) ∧
    (∀ x ∈ J, ∃ g, g⁻¹*x ∈ (P j).T ∧ (∀ t ∈ (P j).T, g*t ∈ J) ∧ (P j).Copy B g) ∧
    (∀ a ≤ d, Diam w (P j) a → ∀ x ∉ J,
      ∃ y, w.near (2*a) x y ∧ ∀ z ∈ J, ¬ w.near a y z) ∧
    ∀ i ≤ n, ∀ x ∈ B.T, Clean (P i) J x →
      ∃ l, i ≤ l ∧ l ≤ n ∧ Clean (P l) J x ∧ (P l).Copy B ((P l).base x)

theorem copy_of_agree {A B : Block Q} {g : Q} (f : Q → Bit)
    (agree : ∀ t ∈ A.T, g*t ∈ B.T ∧ B.p (g*t) = f (g*t))
    (same : ∀ t, view f (g*t) = view A.p t) : A.Copy B g := by
  intro t ht
  refine ⟨(agree t ht).1,?_⟩
  intro u hu
  have h := congrFun (same t) (t⁻¹*u)
  rw [view, view, mul_assoc, mul_inv_cancel_left] at h
  rwa [(agree t ht).2, (agree u hu).2]

theorem next_block [Infinite Q] (w : Walk Q) (L : Lattice Q)
    (chain : Nested P n) {j : ℕ} (hj : j ≤ n) (s : Q) (m : ℕ) (hm : m ≠ 0)
    (hmax : ∀ k, m ∣ k → L.H k ≤ (P n).H) :
    ∃ (k : ℕ) (B : Block Q), k ≠ 0 ∧ m ∣ k ∧ B.H = L.H k ∧
      (∀ (g : Q) (hg : g ∈ L.H k), view B.p 1 g = (L.χ k) ⟨g,hg⟩) ∧
      Step w P n j s B := by
  obtain ⟨r,hr⟩ := diam_exists w (P n)
  let d := r + 1
  have hd : Diam w (P n) d := diam_mono hr Set.Subset.rfl (Nat.le_succ _)
  have hdj : Diam w (P j) d := diam_mono hd (chain.tile j n hj le_rfl).sub le_rfl
  obtain ⟨C,hc,hsub,hout⟩ := w.region ((w.fin_pow n).image (fun x => s*x)) (2*d)
  let J := Island (P j) s C
  have hCJ : C ⊆ J := fun c h => ⟨c,h,rfl⟩
  have hf : J.Finite := by
    apply (hc.mul (w.fin_pow d)).subset
    intro x hx
    obtain ⟨c,hc',h⟩ := island_close hdj hx
    exact ⟨c,hc',_,w.symm h,mul_inv_cancel_left _ _⟩
  obtain ⟨v,hv⟩ := (hf.mul (w.fin_pow d)).exists_notMem
  have clean : Clean (P n) J v := by
    intro t ht hJ
    exact hv ⟨_,hJ,_,w.symm (diam_base hd v ht),mul_inv_cancel_left _ _⟩
  obtain ⟨k,A,hk,hmk,hA,hU,htile⟩ := (P n).toFrame.extend L m hm hmax
    ((hf.mul (w.fin_pow (10*d+10))).insert v)
  have pad (x) (hx : x ∈ J) (y) (hy : w.near (10*d+10) x y) : y ∈ A.T :=
    hU (Or.inr ⟨x,hx,_,hy,mul_inv_cancel_left _ _⟩)
  have hJA : J ⊆ A.T := fun x hx => pad x hx x (w.refl _ _)
  obtain ⟨f,hfJ,hout'⟩ := paint chain J (fun x => (P j).p (s⁻¹*x))
  obtain ⟨B,he,hB,hchi⟩ := Block.twist A _ hA (L.χ k) f
  subst A
  have regular (i) (hi : i ≤ n) (x) (hx : x ∈ B.T) (cl : Clean (P i) J x) :
      ∃ l, i ≤ l ∧ l ≤ n ∧ Clean (P l) J x ∧ (P l).Copy B ((P l).base x) := by
    obtain ⟨l,h1,h2,h3,h4⟩ := hout' _ hi _ cl
    have full := ((chain.tile _ _ h2 le_rfl).trans htile (chain.le l n h2 le_rfl)).full hx
    refine ⟨l,h1,h2,h3,copy_of_agree (P l).p ?_ (fun t => (P l).period _
      ((P l).base_spec x).1 t)⟩
    exact fun t ht => ⟨full _ ht,(hB _ (full _ ht)).trans (h4 _ ht)⟩
  have onJ (x) (hx : x ∈ J) : B.p x = (P j).p (s⁻¹*x) := (hB _ (hJA hx)).trans (hfJ x hx)
  refine ⟨k,B,hk,hmk,hA,(fun g hg => hchi ⟨g,hg⟩), htile, ?_, ?_, ?_,
    d,J,Nat.succ_pos _,hd,hJA,pad,onJ,?_,?_,regular⟩
  · rw [hA]
    exact hmax _ hmk
  · obtain ⟨l,h1,h2,_,hg⟩ := regular _ le_rfl v (hU (Set.mem_insert _ _)) clean
    have eq := Nat.le_antisymm h1 h2
    subst l
    exact ⟨_,((P n).base_spec v).1,hg⟩
  · intro x hx
    have hh := hCJ (hsub ⟨x,hx,rfl⟩)
    exact ⟨by rw [onJ _ hh, inv_mul_cancel_left], hJA hh⟩
  · intro x hx
    obtain ⟨g,hg,sub,h⟩ := island_tile _ _ _ x hx
    refine ⟨g,hg,sub,copy_of_agree (fun y => (P j).p (s⁻¹*y))
      (fun t ht => ⟨hJA (sub _ ht),onJ _ (sub _ ht)⟩) ?_⟩
    intro t
    rw [← h t]
    funext u
    simp [view,mul_assoc]
  · intro a ha hdiam x hx
    obtain ⟨y,hy,hy'⟩ := hout x (fun h => hx (hCJ h)) (2*a) (by omega)
    refine ⟨y,hy,fun z hz h => ?_⟩
    obtain ⟨c,hc',hc''⟩ := island_close hdiam hz
    exact hy' _ hc' (w.mono (by omega) (w.trans h hc''))

end MO509760

namespace MO509760
open Subgroup
variable {Q : Type} [Group Q]

theorem Frame.finiteIndex (A : Frame Q) : A.H.FiniteIndex := by
  rw [finiteIndex_iff_finite_quotient]
  have : Finite A.T := A.fin.fintype.finite
  apply Finite.of_surjective (fun t : A.T => (↑(t.val⁻¹) : Q ⧸ A.H))
  intro q
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨g,hg,t,ht,he⟩ := A.cover x⁻¹
  refine ⟨⟨t,ht⟩,QuotientGroup.eq.mpr ?_⟩
  change (t⁻¹)⁻¹ * x ∈ A.H
  rw [inv_inv, ← inv_inv x, ← he, mul_inv_rev, mul_inv_cancel_left]
  exact A.H.inv_mem hg

structure Plan (Q : Type) where
  j : ℕ → ℕ
  s : ℕ → Q
  bound : ∀ n, j n ≤ n
  often : ∀ i g N, ∃ n ≥ N, j n = i ∧ s n = g

theorem plan_exists (Q : Type) [Group Q] [Countable Q] : Nonempty (Plan Q) := by
  obtain ⟨f,hf⟩ := exists_surjective_nat (ℕ × Q × ℕ)
  refine ⟨⟨fun n => min (f n).1 n,fun n => (f n).2.1,fun _ => min_le_right _ _,?_⟩⟩
  intro i g N
  obtain ⟨b,hb⟩ := ((Set.finite_Iic (max i N)).image (fun n => (f n).2.2)).exists_le
  obtain ⟨n,hn⟩ := hf (i,g,b+1)
  have h : max i N < n := by
    by_contra! h
    have := hb _ ⟨n,h,rfl⟩
    change (f n).2.2 ≤ b at this
    rw [hn] at this
    exact (Nat.not_succ_le_self _) this
  exact ⟨n,by omega,by rw [hn]; exact min_eq_left (by dsimp; omega),by rw [hn]⟩

def Stamped (L : Lattice Q) (n : ℕ) (B : Block Q) : Prop :=
  ∃ k, k ≠ 0 ∧ n.factorial ∣ k ∧ B.H = L.H k ∧
    ∀ (g : Q) (hg : g ∈ L.H k), view B.p 1 g = L.χ k ⟨g,hg⟩

structure Tower (w : Walk Q) (L : Lattice Q) (q : Plan Q) (P : ℕ → Block Q) : Prop where
  nested : ∀ n, Nested P n
  step : ∀ n, Step w P n (q.j n) (q.s n) (P (n+1))
  stamp : ∀ n, Stamped L n (P (n+1))

theorem Step.transfer {w : Walk Q} {P R : ℕ → Block Q} {n j : ℕ} {s : Q} {B : Block Q}
    (h : Step w P n j s B) (hj : j ≤ n) (he : ∀ i ≤ n, P i = R i) : Step w R n j s B := by
  obtain ⟨tile,le,rep,imp,d,J,hd,dia,sub,pad,agree,cov,reach,reg⟩ := h
  rw [he n le_rfl] at tile le rep dia
  rw [he j hj] at imp agree cov reach
  refine ⟨tile,le,rep,imp,d,J,hd,dia,sub,pad,agree,cov,reach,?_⟩
  intro i hi x hx hc
  rw [← he _ hi] at hc
  obtain ⟨l,h1,h2,h3,h4⟩ := reg _ hi _ hx hc
  exact ⟨l,h1,h2,he _ h2 ▸ h3,he _ h2 ▸ h4⟩

theorem tower_exists [Infinite Q] (w : Walk Q) (L : Lattice Q) (q : Plan Q) :
    ∃ P, Tower w L q P := by
  classical
  let Valid (n : ℕ) (P : ℕ → Block Q) := Nested P n ∧
    ∀ i < n, Step w P i (q.j i) (q.s i) (P (i+1)) ∧ Stamped L i (P (i+1))
  let A (n) := {P // Valid n P}
  have init : Valid 0 (fun _ => Block.start Q) :=
    ⟨⟨fun _ _ _ _ => Frame.tiles_self _,fun _ _ _ _ => le_rfl⟩,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  have extend (n) (a : A n) : ∃ b : A (n+1), ∀ i ≤ n, b.val i = a.val i := by
    let P := a.val
    have chain : Nested P n := a.property.1
    obtain ⟨m,hm,hmax⟩ := L.cofinal _ (P n).finiteIndex
    obtain ⟨k,B,hk,hdiv,he,hchi,hst⟩ := next_block w L chain (q.bound n) (q.s n)
      (n.factorial*m) (mul_ne_zero (Nat.factorial_ne_zero _) hm)
      (fun _ h => hmax _ (dvd_trans (dvd_mul_left m _) h))
    let R := Function.update P (n+1) B
    have eq (i) (hi : i ≤ n) : P i = R i := (Function.update_of_ne (by omega) _ _).symm
    have last : R (n+1) = B := Function.update_self _ _ _
    refine ⟨⟨R,⟨⟨?_,?_⟩,?_⟩⟩,fun i hi => (eq i hi).symm⟩
    · intro i j hij hj
      by_cases h : j ≤ n
      · rw [← eq _ h, ← eq _ (hij.trans h)]
        exact chain.tile _ _ hij h
      have h' : j = n+1 := by omega
      subst j
      by_cases hi : i ≤ n
      · rw [last, ← eq _ hi]
        exact (chain.tile _ _ hi le_rfl).trans hst.tile (chain.le _ _ hi le_rfl)
      rw [show i = n+1 by omega]
      exact Frame.tiles_self _
    · intro i j hij hj
      by_cases h : j ≤ n
      · rw [← eq _ h, ← eq _ (hij.trans h)]
        exact chain.le _ _ hij h
      have h' : j = n+1 := by omega
      subst j
      by_cases hi : i ≤ n
      · rw [last, ← eq _ hi]
        exact hst.le.trans (chain.le _ _ hi le_rfl)
      rw [show i = n+1 by omega]
    · intro i hi
      by_cases h : i < n
      · rw [← eq (i+1) h]
        obtain ⟨st,stamp⟩ := a.property.2 i h
        exact ⟨st.transfer (q.bound i) (fun l hl => eq l (by omega)), stamp⟩
      rw [show i = n by omega,last]
      exact ⟨hst.transfer (q.bound n) eq, k,hk,dvd_trans (dvd_mul_right _ _) hdiv,he,hchi⟩
  choose nxt hn using extend
  let seq := Nat.rec (motive := A) ⟨_,init⟩ nxt
  let P (i) := (seq i).val i
  have eq (n) : ∀ i ≤ n, (seq n).val i = P i := by
    induction n with
    | zero => rintro _ h; rw [Nat.eq_zero_of_le_zero h]
    | succ n ih =>
      intro i hi
      by_cases h : i ≤ n
      · exact (hn n (seq n) _ h).trans (ih i h)
      rw [show i = n+1 by omega]
  refine ⟨P,⟨?_,?_,?_⟩⟩
  · intro n
    have chain := (seq n).property.1
    constructor
    · intro i j hij hj
      rw [← eq n _ hj, ← eq n _ (hij.trans hj)]
      exact chain.tile _ _ hij hj
    · intro i j hij hj
      rw [← eq n _ hj, ← eq n _ (hij.trans hj)]
      exact chain.le _ _ hij hj
  · intro n
    exact ((seq (n+1)).property.2 n (Nat.lt_succ_self _)).1.transfer (q.bound n)
      (fun i hi => eq (n+1) i (by omega))
  · exact fun n => ((seq (n+1)).property.2 n (Nat.lt_succ_self _)).2

end MO509760

namespace MO509760
open scoped Pointwise
variable {Q : Type} [Group Q] {w : Walk Q} {P : ℕ → Block Q}
  {L : Lattice Q} {q : Plan Q}

namespace Block

def Good (A B : Block Q) (x : Q) : Prop := ∃ g, A.Copy B g ∧ g⁻¹*x ∈ A.T

theorem self_copy (A : Block Q) : A.Copy A 1 := by
  intro t ht
  simp only [one_mul]
  exact ⟨ht, fun _ _ => trivial⟩

theorem Good.up {A B C : Block Q} {g x : Q} (h : Good A B (g⁻¹*x)) (c : B.Copy C g) :
    Good A C x := by
  obtain ⟨u,hu,ht⟩ := h
  exact ⟨g*u,hu.trans c,by rw [mul_inv_rev,mul_assoc]; exact ht⟩

theorem Copy.hit {A B : Block Q} {g x : Q} (c : A.Copy B g) (hx : g⁻¹*x ∈ A.T)
    (t : Q) (ht : g⁻¹*(x*t) ∈ A.T) : view B.p x t = view A.p (g⁻¹*x) t := by
  have h := (c _ hx).2 _ ht
  rwa [mul_inv_cancel_left, mul_inv_cancel_left, ← mul_assoc g⁻¹ x t] at h

theorem Copy.boundary {A B C : Block Q} {g x : Q} (c : B.Copy C g)
    (hx : g⁻¹*x ∈ B.T)
    (ih : ∀ u ∈ B.T, ∀ v ∉ B.T, w.near 1 u v → Good A B u)
    {y : Q} (hy : y ∉ C.T) (h : w.near 1 x y) : Good A C x := by
  apply Good.up _ c
  apply ih _ hx (g⁻¹*y) _ ((w.left _ _ _ _).mpr h)
  intro he
  exact hy (by simpa using (c _ he).1)

theorem Copy.near_edge {A B C : Block Q} {g x : Q} (c : B.Copy C g)
    (hx : g⁻¹*x ∈ B.T)
    (ih : ∀ u ∈ B.T, ∀ v ∉ B.T, w.near 1 u v → Good A B u)
    {y : Q} {r : ℕ} (hy : g⁻¹*y ∉ B.T) (h : w.near r x y) :
    ∃ z, w.near r x z ∧ Good A C z := by
  obtain ⟨a,ha,hxa,b,hb,hab⟩ := w.first_exit hx hy ((w.left _ _ _ _).mpr h)
  refine ⟨g*a,?_,Good.up ?_ c⟩
  · simpa using (w.left r g _ _).mpr hxa
  · rw [inv_mul_cancel_left]
    exact ih _ ha _ hb hab

end Block

namespace Tower

theorem edge (tower : Tower w L q P) (i k : ℕ) (hi : i ≤ k) :
    ∀ x ∈ (P k).T, ∀ y ∉ (P k).T, w.near 1 x y → (P i).Good (P k) x := by
  induction k, hi using Nat.le_induction with
  | base =>
    intro x hx _ _ _
    exact ⟨1,Block.self_copy _,by simpa using hx⟩
  | succ n h ih =>
    intro x hx y hy hn
    obtain ⟨d,J,hd,dia,_,pad,_,_,_,reg⟩ := (tower.step n).shape
    have hc : Clean (P n) J x := by
      intro t ht ht'
      exact hy (pad _ ht' _ (w.mono (by omega) (w.trans (w.symm (diam_base dia x ht)) hn)))
    obtain ⟨l,h1,h2,_,c⟩ := reg n le_rfl _ hx hc
    have he := Nat.le_antisymm h1 h2
    subst l
    exact c.boundary ((P n).base_spec x).2 ih hy hn

end Tower

def Alternative (w : Walk Q) (P : ℕ → Block Q) (i R b : ℕ) (B : Block Q) (x : Q) : Prop :=
  (∃ y, w.near b x y ∧ (P i).Good B y) ∨
    (∀ y, w.near R x y → y ∈ B.T) ∧
    ∃ j < i, ∃ g, Hit (view (P j).p g) (w.gen ^ R) (view B.p x)

theorem Alternative.up {i R b : ℕ} {A B : Block Q} {x g : Q}
    (h : Alternative w P i R b A (g⁻¹*x)) (c : A.Copy B g) :
    Alternative w P i R b B x := by
  rcases h with ⟨y,hy,hgood⟩ | ⟨hball,j,hj,u,hmatch⟩
  · left
    refine ⟨g*y,?_,Block.Good.up ?_ c⟩
    · simpa using (w.left b g _ _).mpr hy
    · rwa [inv_mul_cancel_left]
  · have sub (y) (hy : w.near R x y) := hball (g⁻¹*y) ((w.left _ _ _ _).mpr hy)
    refine Or.inr ⟨fun y hy => by simpa using (c _ (sub y hy)).1,j,hj,u,?_⟩
    intro t ht
    rw [c.hit (sub x (w.refl _ _)) t (sub (x*t) (by unfold Walk.near; rwa [inv_mul_cancel_left]))]
    exact hmatch _ ht

end MO509760

namespace MO509760
open scoped Pointwise
variable {Q : Type} [Group Q] {w : Walk Q} {P : ℕ → Block Q}
  {L : Lattice Q} {q : Plan Q}

namespace Tower

theorem alternative (tower : Tower w L q P) (i R : ℕ) :
    ∃ b : ℕ, ∀ k ≥ i, ∀ x ∈ (P k).T, Alternative w P i R b (P k) x := by
  classical
  let a := Nat.find (diam_exists w (P i))
  have ha : Diam w (P i) a := Nat.find_spec (diam_exists w (P i))
  let b := R + 5*a+4
  refine ⟨b,?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk x hx
    rcases hk.eq_or_lt with rfl | hlt
    · exact Or.inl ⟨x,w.refl _ _,1,Block.self_copy _,by simpa using hx⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hlt))
    have hin : i ≤ n := Nat.le_of_lt_succ hlt
    obtain ⟨d,J,hd,dia,sub,pad,onJ,isle,reach,reg⟩ := (tower.step n).shape
    have had : a ≤ d := Nat.find_min' (diam_exists w (P i))
      (diam_mono dia ((tower.nested n).tile i n hin le_rfl).sub le_rfl)
    have border (v z : Q) (hv : v ∉ J) (hz : z ∈ J) (h : w.near (a+1) v z) :
        ∃ y, w.near (5*a+3) v y ∧ (P i).Good (P (n+1)) y := by
      by_cases hj : i ≤ q.j n
      · obtain ⟨g,hg,hJ,c⟩ := isle z hz
        have he : g⁻¹*v ∉ (P (q.j n)).T :=
          fun h' => hv (by simpa using hJ _ h')
        obtain ⟨y,hy,good⟩ := c.near_edge hg (tower.edge i _ hj) he (w.symm h)
        exact ⟨y,w.mono (by omega) (w.trans h hy),good⟩
      have hdiam : Diam w (P (q.j n)) a :=
        diam_mono ha ((tower.nested i).tile _ _ (by omega) le_rfl).sub le_rfl
      obtain ⟨u,hu,hclear⟩ := reach a had hdiam v hv
      have hzu := w.trans (w.symm h) hu
      have huT := pad z hz _ (w.mono (by omega) hzu)
      have clean : Clean (P i) J u :=
        fun t ht ht' => hclear _ ht' (diam_base ha u ht)
      obtain ⟨l,hil,_,hcl,cp⟩ := reg i hin u huT clean
      have hz' : ((P l).base u)⁻¹*z ∉ (P l).T :=
        fun h' => hcl _ h' (by simpa using hz)
      obtain ⟨y,hy,good⟩ := cp.near_edge ((P l).base_spec u).2 (tower.edge i _ hil)
        hz' (w.symm hzu)
      exact ⟨y,w.mono (by omega) (w.trans hu hy),good⟩
    by_cases hjx : x ∈ J
    · by_cases hj : i ≤ q.j n
      · obtain ⟨g,hg,_,c⟩ := isle x hjx
        exact (ih _ (Nat.lt_succ_of_le (q.bound n)) hj _ hg).up c
      by_cases ball : ∀ y, w.near R x y → y ∈ J
      · refine Or.inr ⟨fun y hy => sub (ball _ hy),q.j n,by omega,(q.s n)⁻¹*x,?_⟩
        intro t ht
        have hxt := ball (x*t) (by unfold Walk.near; rwa [inv_mul_cancel_left])
        rw [view,view,onJ x hjx,onJ _ hxt,mul_assoc]
      push Not at ball
      obtain ⟨y,hy,hy'⟩ := ball
      obtain ⟨z,hz,hxz,v,hv,hzv⟩ := w.first_exit hjx hy' hy
      obtain ⟨t,ht,hg⟩ := border v z hv hz (w.mono (by omega) (w.symm hzv))
      exact Or.inl ⟨t,w.mono (by unfold b; omega) (w.trans (w.trans hxz hzv) ht),hg⟩
    by_cases cl : Clean (P i) J x
    · obtain ⟨l,hil,hln,_,c⟩ := reg _ hin _ hx cl
      exact (ih _ (Nat.lt_succ_of_le hln) hil _ ((P l).base_spec x).2).up c
    unfold Clean at cl
    push Not at cl
    obtain ⟨t,ht,hj⟩ := cl
    obtain ⟨y,hy,hg⟩ := border x _ hjx hj (w.mono (by omega) (diam_base ha x ht))
    exact Or.inl ⟨y,w.mono (by unfold b; omega) hy,hg⟩

end Tower
end MO509760

namespace MO509760
open scoped Pointwise
open Subgroup
variable {Q R : Type} [Group Q] [Group R] {w : Walk Q} {P : ℕ → Block Q}
  {L : Lattice Q} {q : Plan Q}

def Block.Carries (A : Block Q) (f : Q →* R) (r : R) (p : Q → Bit) (T : Set Q) : Prop :=
  ∃ x ∈ A.T, f x = r ∧ (∀ t ∈ T, x*t ∈ A.T) ∧ Hit p T (view A.p x)

theorem Block.Carries.up {A B : Block Q} {f : Q →* R} {r : R} {p : Q → Bit} {T : Set Q}
    (h : A.Carries f r p T) {g : Q} (c : A.Copy B g) (hg : f g = 1) :
    B.Carries f r p T := by
  obtain ⟨x,hx,hf,hsub,hit⟩ := h
  refine ⟨g*x,(c _ hx).1,by rw [map_mul,hg,hf,one_mul],?_,?_⟩
  · intro t ht
    rw [mul_assoc]
    exact (c _ (hsub t ht)).1
  intro t ht
  have hh := c.hit (x := g*x) (by simpa using hx) t
    (by rw [mul_assoc,inv_mul_cancel_left]; exact hsub _ ht)
  rwa [inv_mul_cancel_left,hit _ ht] at hh

def points (P : ℕ → Block Q) := ⋃ i, Set.range (view (P i).p)

namespace Tower

theorem eventually_le (tower : Tower w L q P) (D : Subgroup Q) (hd : D.FiniteIndex) :
    ∃ N, ∀ n ≥ N, (P n).H ≤ D := by
  obtain ⟨m,hm,h⟩ := L.cofinal D hd
  refine ⟨m+1,?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨k,_,hdiv,he,_⟩ := tower.stamp n
    rw [he]
    exact h k (dvd_trans (Nat.dvd_factorial (Nat.pos_of_ne_zero hm) (by omega)) hdiv)

theorem carries (tower : Tower w L q P) [Finite R] (f : Q →* R) (hf : Function.Surjective f)
    (p : Q → Bit) (hp : p ∈ points P) (T : Set Q) (ht : T.Finite) :
    ∃ i, ∀ r, (P i).Carries f r p T := by
  obtain ⟨m,t,rfl⟩ := Set.mem_iUnion.mp hp
  obtain ⟨N,hN⟩ := tower.eventually_le f.ker inferInstance
  obtain ⟨M,hM⟩ := w.radius ((ht.image (fun u => t*u)).insert t)
  have get (r : R) : ∃ n, ∀ i ≥ n, (P i).Carries f r (view (P m).p t) T := by
    obtain ⟨b,rfl⟩ := hf r
    obtain ⟨n,hn,hj,hs⟩ := q.often m (b*t⁻¹) (max M N)
    have imp := (tower.step n).implant
    rw [hj,hs] at imp
    have incl : insert t ((fun u => t*u) '' T) ⊆ w.gen ^ n :=
      hM.trans (Set.pow_subset_pow_right w.unit (by omega))
    have hit := imp t (incl (Set.mem_insert _ _))
    rw [inv_mul_cancel_right] at hit
    have hh (u) (hu : u ∈ T) := imp _ (incl (Or.inr ⟨u,hu,rfl⟩))
    refine ⟨n+1,?_⟩
    intro i hi
    induction i,hi using Nat.le_induction with
    | base =>
      refine ⟨b,hit.2,rfl,?_,?_⟩
      · intro u hu
        simpa only [← mul_assoc, inv_mul_cancel_right] using (hh u hu).2
      intro u hu
      have he := (hh u hu).1
      rw [← mul_assoc (b*t⁻¹),inv_mul_cancel_right] at he
      rw [view, view, hit.1, he]
    | succ i hi ih =>
      obtain ⟨g,hg,c⟩ := (tower.step i).repeatTile
      exact ih.up c (hN i (by omega) hg)
  choose start hstart using get
  obtain ⟨i,hi⟩ := (Set.finite_range start).exists_le
  exact ⟨i,fun r => hstart r _ (hi _ ⟨r,rfl⟩)⟩

theorem recurrence (tower : Tower w L q P) : Recurs (points P) := by
  intro p hp T ht D hd
  let f := QuotientGroup.mk' D.normalCore
  obtain ⟨i,carry⟩ := tower.carries f (QuotientGroup.mk'_surjective _) p hp T ht
  obtain ⟨a,ha⟩ := diam_exists w (P i)
  let A := ⋃ j ∈ Set.Iio i, Set.range (view (P j).p)
  have hf : A.Finite := by
    apply (Set.finite_Iio i).biUnion
    intro j _
    apply ((P j).fin.image (view (P j).p)).subset
    rintro _ ⟨x,rfl⟩
    obtain ⟨g,hg,t,ht',rfl⟩ := (P j).cover x
    exact ⟨t,ht',((P j).period g hg t).symm⟩
  refine ⟨A,hf,?_⟩
  intro U hu
  obtain ⟨r,hr⟩ := w.radius hu
  obtain ⟨b,hb⟩ := tower.alternative i r
  refine ⟨w.gen ^ (b+a),w.fin_pow _,?_⟩
  intro u hu'
  obtain ⟨k,x,rfl⟩ := Set.mem_iUnion.mp hu'
  by_cases hki : k < i
  · exact Or.inr ⟨_,Set.mem_biUnion hki ⟨x,rfl⟩,fun _ _ => rfl⟩
  obtain ⟨h,hh,y,hy,rfl⟩ := (P k).cover x
  rw [(P k).period h hh]
  rcases hb k (by omega) y hy with ⟨v,hv,g,c,ht'⟩ | ⟨_,j,hj,u,hit⟩
  · obtain ⟨t,hmem,heq,sub,good⟩ := carry (f (g⁻¹*y))
    have hvt := (w.left _ g _ _).mpr (ha _ ht' _ hmem)
    rw [mul_inv_cancel_left] at hvt
    refine Or.inl ⟨y⁻¹*(g*t),w.trans hv hvt,D.normalCore_le ?_,?_⟩
    · apply (QuotientGroup.eq_one_iff _).mp
      change f (y⁻¹*(g*t)) = 1
      rw [map_mul, map_inv, map_mul, heq, map_mul, map_inv, mul_inv_cancel_left, inv_mul_cancel]
    · rw [view_mul,mul_inv_cancel_left]
      intro l hl
      have eq := c.hit (x := g*t) (by simpa using hmem) l
        (by rw [mul_assoc, inv_mul_cancel_left]; exact sub _ hl)
      rwa [inv_mul_cancel_left,good _ hl] at eq
  · exact Or.inr ⟨_,Set.mem_biUnion hj ⟨u,rfl⟩,fun l hl => hit l (hr hl)⟩

end Tower
end MO509760

namespace MO509760
variable {Q : Type} [Group Q]
open Subgroup

def Lattice.detects (L : Lattice Q) : Prop :=
  ∀ N : Subgroup Q, N.Normal → N ≠ ⊥ → ∃ m : ℕ, m ≠ 0 ∧
    ∀ k : ℕ, m ∣ k → ∃ u ∈ N, L.z k = u*u

theorem has_dynamics [Group.FG Q] [Countable Q] [Infinite Q] (L : Lattice Q)
    (detect : L.detects) : HasDynamics Q L.H L.z := by
  obtain ⟨w⟩ := walk_exists Q
  obtain ⟨q⟩ := plan_exists Q
  obtain ⟨P,tower⟩ := tower_exists w L q
  let Y := points P
  have hnorm (p) (hp : p ∈ Y) : p 1 = 1 := by
    obtain ⟨j,x,rfl⟩ := Set.mem_iUnion.mp hp
    exact view_one _ _
  have hinv (p) (hp : p ∈ Y) (g : Q) : view p g ∈ Y := by
    obtain ⟨j,x,rfl⟩ := Set.mem_iUnion.mp hp
    exact Set.mem_iUnion.mpr ⟨j,x*g,(view_mul _ _ _).symm⟩
  have per (m : ℕ) (hm : m ≠ 0) :
      ∃ k : ℕ, k ≠ 0 ∧ m ∣ k ∧ ∃ p ∈ Y, (∀ g ∈ L.H k, view p g = p) ∧ p (L.z k) = bit := by
    obtain ⟨k,hk,hd,he,hh⟩ := tower.stamp m
    obtain ⟨u,hu,hchi⟩ := L.mark k hk
    refine ⟨k,hk,dvd_trans (Nat.dvd_factorial (Nat.pos_of_ne_zero hm) le_rfl) hd,
      view (P (m+1)).p 1,Set.mem_iUnion.mpr ⟨m+1,1,rfl⟩,?_,?_⟩
    · intro g hg
      rw [view_mul, one_mul, ← mul_one g]
      exact (P (m+1)).period g (he.symm ▸ hg) 1
    · rw [← hu,hh _ u.property]
      exact hchi
  let N : Subgroup Q := {
    carrier := {g | ∀ p ∈ Y, view p g = p}
    one_mem' := fun p hp => view_id (hnorm p hp)
    mul_mem' := by
      intro a b ha hb p hp
      rw [← view_mul,ha _ hp,hb _ hp]
    inv_mem' := by
      intro a ha p hp
      have he := ha _ (hinv _ hp a⁻¹)
      rwa [view_mul,inv_mul_cancel, view_id (hnorm _ hp),eq_comm] at he }
  have hn : N.Normal := by
    constructor
    intro a ha g p hp
    rw [← view_mul,← view_mul,ha _ (hinv _ hp g),view_mul,mul_inv_cancel,view_id (hnorm _ hp)]
  have hfaith (g : Q) (hg : ∀ p ∈ Y, view p g = p) : g = 1 := by
    by_contra h
    have hne : N ≠ ⊥ := fun he => h (N.eq_bot_iff_forall.mp he g hg)
    obtain ⟨m,hm,hall⟩ := detect N hn hne
    obtain ⟨k,_,hd,p,hp,_,hbit⟩ := per m hm
    obtain ⟨u,hu,he⟩ := hall k hd
    have hpu := congrFun (show view p u = p from hu p hp) u
    rw [view, ← he, hbit] at hpu
    have heq := inv_mul_eq_iff_eq_mul.mp hpu
    rcases bit_cases (p u) with he | he <;> rw [he] at heq <;> revert heq <;> decide
  have hi : Y.Infinite := by
    intro hf
    have : Finite Y := hf.fintype.finite
    let f (g : Q) (p : Y) : Y := ⟨view p.val g,hinv _ p.property g⟩
    obtain ⟨g,h,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite f
    apply hne
    apply mul_inv_eq_one.mp
    apply hfaith
    intro p hp
    have hh : view p g = view p h := congrArg Subtype.val (congrFun he ⟨p,hp⟩)
    rw [← view_mul,hh,view_mul,mul_inv_cancel,view_id (hnorm _ hp)]
  apply dynamics_of_recurs _ _ tower.recurrence hi hnorm hinv _ hfaith per
  intro p hp
  obtain ⟨j,x,rfl⟩ := Set.mem_iUnion.mp hp
  exact (P j).orbit_finite x

end MO509760

namespace MO509760.Heis
open Subgroup
open scoped Pointwise commutatorElement
variable {I : Type} [Fintype I]

instance : Countable (Heis I 1) :=
  Function.Injective.countable (f := fun g : Heis I 1 => (g.x,g.y,g.z))
    (by intro a b h; simp only [Prod.mk.injEq] at h; exact Heis.ext h.1 h.2.1 h.2.2)

omit [Fintype I] in
theorem cen_inj : Function.Injective (cen (I := I) (d := 1)) :=
  fun _ _ h => congrArg Heis.z h

instance : Infinite (Heis I 1) := Infinite.of_injective _ cen_inj

theorem in_range (k : ℕ) (g : Heis I 1) :
    g ∈ (dilate k).range ↔
    (∀ i, 2*(k:ℤ) ∣ g.x i) ∧ (∀ i, 2*(k:ℤ) ∣ g.y i) ∧ 2*(k:ℤ)^2 ∣ g.z := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨fun i => ⟨x.x i,rfl⟩,fun i => ⟨x.y i,rfl⟩,x.z,rfl⟩
  · rintro ⟨hx,hy,z,hz⟩
    choose x he using hx
    choose y hf using hy
    exact ⟨⟨x,y,z⟩,Heis.ext (funext fun i => (he i).symm)
      (funext fun i => (hf i).symm) hz.symm⟩

theorem range_index (k : ℕ) (hk : k ≠ 0) :
    (dilate (I := I) k).range.FiniteIndex := by
  let n := 2*k^2
  have : NeZero n := ⟨mul_ne_zero (by decide) (pow_ne_zero _ hk)⟩
  let H := (dilate (I := I) k).range
  let red (a : Heis I 1) := ((fun i => (a.x i : ZMod n)),(fun i => (a.y i : ZMod n)),
    (a.z : ZMod n))
  have same (a b : Heis I 1) (he : red a = red b) : a⁻¹ * b ∈ H := by
    simp only [red, Prod.mk.injEq] at he
    have hx (i) := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mp (congrFun he.1 i)
    have hy (i) := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mp (congrFun he.2.1 i)
    have hz := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mp he.2.2
    have hn : (n:ℤ) = 2*(k:ℤ)^2 := by simp [n]
    have hd : 2*(k:ℤ) ∣ (n:ℤ) := by rw [hn, sq]; exact ⟨k, (mul_assoc _ _ _).symm⟩
    rw [in_range, inv_formula, mul_formula]
    simp only [Pi.neg_apply, Pi.add_apply, one_mul]
    refine ⟨fun i => ?_,fun i => ?_,?_⟩
    · rw [add_comm, ← sub_eq_add_neg]
      exact hd.trans (hx i)
    · rw [add_comm, ← sub_eq_add_neg]
      exact hd.trans (hy i)
    · rw [← hn]
      have hz' : (n:ℤ) ∣ dot a.x (b.y + -a.y) := by
        apply Finset.dvd_sum
        intro i _
        rw [Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg]
        exact dvd_mul_of_dvd_right (hy i) _
      have hdot : dot (-a.x) b.y = -dot a.x b.y := by
        simp [dot, Finset.sum_neg_distrib]
      have hdot' : dot a.x (-a.y) = -dot a.x a.y := by
        simp [dot, Finset.sum_neg_distrib]
      rw [dot_add, hdot'] at hz'
      rw [hdot, show -a.z + dot a.x a.y + b.z + -dot a.x b.y =
        b.z - a.z - (dot a.x b.y + -dot a.x a.y) by ring]
      exact dvd_sub hz hz'
  rw [finiteIndex_iff_finite_quotient]
  apply Finite.of_injective (fun x : Heis I 1 ⧸ H => red x.out)
  intro a b he
  exact (QuotientGroup.out_eq' a).symm.trans
    ((QuotientGroup.eq.mpr (same a.out b.out he)).trans (QuotientGroup.out_eq' b))

theorem range_nest (a b : ℕ) (h : a ∣ b) :
    (dilate (I := I) b).range ≤ (dilate a).range := by
  have h' := Int.natCast_dvd_natCast.mpr h
  intro g hg
  obtain ⟨hx,hy,hz⟩ := (in_range b g).mp hg
  exact (in_range a g).mpr ⟨fun i => (mul_dvd_mul_left _ h').trans (hx i),
    fun i => (mul_dvd_mul_left _ h').trans (hy i),
    (mul_dvd_mul_left _ (pow_dvd_pow_of_dvd h' _)).trans hz⟩

theorem range_escapes (g : Heis I 1) :
    ∃ N : ℕ, ∀ k > N, g ∈ (dilate k).range → g = 1 := by
  obtain ⟨a,ha⟩ := (Set.finite_range (fun i => (g.x i).natAbs)).exists_le
  obtain ⟨b,hb⟩ := (Set.finite_range (fun i => (g.y i).natAbs)).exists_le
  refine ⟨a+b+g.z.natAbs,fun k hk hg => ?_⟩
  have aux (z : ℤ) (hz : (k:ℤ) ∣ z) (hlt : z.natAbs < k) : z = 0 := by
    by_contra hn
    have hd : k ∣ z.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hz
    exact (not_le.mpr hlt) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd)
  obtain ⟨hx,hy,hz⟩ := (in_range k g).mp hg
  rw [one_formula]
  apply Heis.ext
  · funext i
    exact aux _ ((dvd_mul_left _ _).trans (hx i)) (by have := ha _ ⟨i,rfl⟩; dsimp at this; omega)
  · funext i
    exact aux _ ((dvd_mul_left _ _).trans (hy i)) (by have := hb _ ⟨i,rfl⟩; dsimp at this; omega)
  · exact aux _ ((dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)) _).trans hz)
      (by omega)


noncomputable def lattice (I : Type) [Fintype I] : Lattice (Heis I 1) where
  H k := (dilate k).range
  z k := dilate k (cen 1)
  χ k := if hk : k ≠ 0 then parity.comp
    (MonoidHom.ofInjective (dilate_injective k hk)).symm.toMonoidHom else 1
  mark := by
    intro k hk
    let e := MonoidHom.ofInjective (dilate_injective (I := I) k hk)
    refine ⟨e (cen 1),rfl,?_⟩
    rw [dif_pos hk]
    change parity (e.symm (e (cen 1))) = bit
    rw [e.symm_apply_apply]
    change Multiplicative.ofAdd ((1 : ℤ) : ZMod 2) = Multiplicative.ofAdd 1
    rw [Int.cast_one]
  finite := range_index
  nest := range_nest
  cofinal D hd := ⟨D.normalCore.index, FiniteIndex.index_ne_zero, dilate_range_le D⟩
  refine := by
    intro T ht m hm
    choose bound h using range_escapes (I := I)
    obtain ⟨N,hN⟩ := ((ht.mul ht.inv).image bound).exists_le
    let k := m*(N+1)
    have hlarge : N < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self N)
      (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hm))
    refine ⟨k,by omega,dvd_mul_right _ _,?_⟩
    intro x hx y hy hmem
    have hi := hN _ ⟨x*y⁻¹,⟨x,hx,y⁻¹,by simpa using hy,rfl⟩,rfl⟩
    exact mul_inv_eq_one.mp (h _ k (lt_of_le_of_lt hi hlarge) hmem)

theorem comm_eq (g h : Heis I 1) : ⁅g,h⁆ = cen (dot g.x h.y - dot h.x g.y) := by
  have e : g*h = cen (dot g.x h.y - dot h.x g.y) * h * g := by
    have e' (y : I → ℤ) : dot 0 y = 0 := by simp [dot]
    simp only [cen, mul_formula, e', zero_add, one_mul, add_zero]
    congr 1
    · exact add_comm _ _
    · exact add_comm _ _
    · ring
  rw [commutatorElement_def, e, mul_inv_cancel_right, mul_inv_cancel_right]

theorem normal_meets (N : Subgroup (Heis I 1)) [N.Normal] (hn : N ≠ ⊥) :
    ∃ z : ℤ, z ≠ 0 ∧ cen z ∈ N := by
  classical
  obtain ⟨u,hu⟩ := ne_bot_iff_exists_ne_one.mp hn
  let g := u.val
  have hm (h : Heis I 1) : cen (dot g.x h.y - dot h.x g.y) ∈ N := by
    rw [← comm_eq]
    exact commutator_le_left _ ⊤ (commutator_mem_commutator u.property (mem_top h))
  by_cases hx : g.x = 0
  · by_cases hy : g.y = 0
    · have he : g = cen g.z := Heis.ext hx hy rfl
      refine ⟨g.z,fun hz => hu (Subtype.ext ?_), he ▸ u.property⟩
      change g = 1
      rw [he,hz]
      rfl
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
    have hh := hm (left (Pi.single i 1))
    simp [dot, left, Pi.single_apply] at hh
    exact ⟨_,neg_ne_zero.mpr hi,hh⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have hh := hm (right (Pi.single i 1))
  simp [dot,right,Pi.single_apply] at hh
  exact ⟨_,hi,hh⟩

theorem detects : (lattice I).detects := by
  intro N hn hne
  obtain ⟨z,hz,hm⟩ := normal_meets N hne
  refine ⟨z.natAbs, Int.natAbs_ne_zero.mpr hz, fun k hk => ?_⟩
  have hd : z ∣ (k:ℤ)^2 := Int.natAbs_dvd.mp
    (Int.natCast_dvd_natCast.mpr hk) |>.trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0))
  obtain ⟨t,ht⟩ := hd
  have hpow : (cen z : Heis I 1) ^ t = cen ((k:ℤ)^2) := by
    change Z (Multiplicative.ofAdd z) ^ t = _
    rw [← map_zpow (Z (I := I) (d := 1)), ← ofAdd_zsmul, zsmul_eq_mul, Int.cast_id, mul_comm, ← ht]
    rfl
  refine ⟨cen ((k:ℤ)^2),hpow ▸ N.zpow_mem hm t,?_⟩
  change dilate k (cen 1) = _
  rw [mul_formula]
  apply Heis.ext
  · funext i
    simp [dilate,cen]
  · funext i
    simp [dilate,cen]
  · simp [dilate,cen,dot,two_mul]

end MO509760.Heis

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509760.main) := by
  apply MO509760.counterexample_of_dynamics
  intro r _
  exact MO509760.has_dynamics (MO509760.Heis.lattice (Fin r)) MO509760.Heis.detects

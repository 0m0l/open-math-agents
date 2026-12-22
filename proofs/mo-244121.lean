import OMAStatements.S_mo_244121
import Mathlib

namespace OMA.S_mo_244121.Disproof

section UncountableAlmostDisjoint

private abbrev W : Type :=
  { t : Set ℕ // ({ s : Set ℕ | WellOrderingRel s t }).Countable }

private lemma not_countable_set_nat : ¬ Countable (Set ℕ) := by
  intro h
  haveI : Countable (Set ℕ) := h
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  let D : Set ℕ := { n : ℕ | n ∉ f n }
  obtain ⟨n, hn⟩ := hf D
  have h1 : n ∈ D ↔ n ∉ f n := Iff.rfl
  rw [hn] at h1
  tauto

private def W_lt (a b : W) : Prop := WellOrderingRel a.1 b.1

private lemma W_lt_wf : WellFounded W_lt :=
  InvImage.wf Subtype.val (IsWellFounded.wf (r := WellOrderingRel))

private lemma W_lt_trichotomous (a b : W) : W_lt a b ∨ a = b ∨ W_lt b a := by
  rcases trichotomous (r := WellOrderingRel) a.1 b.1 with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr h)

private lemma W_not_countable : ¬ Countable W := by
  intro hW
  haveI : Countable W := hW
  let U : Set (Set ℕ) := { t : Set ℕ | ¬ ({ s : Set ℕ | WellOrderingRel s t }).Countable }
  have hU : U.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hsurj : Function.Surjective (Subtype.val : W → Set ℕ) := by
      intro t
      have ht : t ∉ U := by rw [hne]; exact Set.notMem_empty t
      simp only [U, Set.mem_setOf_eq, not_not] at ht
      exact ⟨⟨t, ht⟩, rfl⟩
    exact not_countable_set_nat hsurj.countable
  let t0 := (IsWellFounded.wf (r := WellOrderingRel)).min U hU
  have ht0_mem : t0 ∈ U := WellFounded.min_mem _ U hU
  have hsub : { s : Set ℕ | WellOrderingRel s t0 } ⊆ Set.range (Subtype.val : W → Set ℕ) := by
    intro s hs
    by_contra hnot
    have hsU : s ∈ U := by
      intro hsc
      exact hnot ⟨⟨s, hsc⟩, rfl⟩
    exact WellFounded.not_lt_min (IsWellFounded.wf (r := WellOrderingRel)) U hsU hs
  have hcnt : ({ s : Set ℕ | WellOrderingRel s t0 }).Countable :=
    (Set.countable_range _).mono hsub
  exact ht0_mem hcnt

private lemma W_initial_countable (i0 : W) : ({ i : W | ¬ W_lt i0 i }).Countable := by
  have hsub : Subtype.val '' { i : W | ¬ W_lt i0 i } ⊆
      insert i0.1 { s : Set ℕ | WellOrderingRel s i0.1 } := by
    rintro _ ⟨i, hi, rfl⟩
    rcases W_lt_trichotomous i0 i with h | rfl | h
    · exact absurd h hi
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ h
  have hcnt : (Subtype.val '' { i : W | ¬ W_lt i0 i }).Countable :=
    (i0.2.insert i0.1).mono hsub
  haveI : Countable (Subtype.val '' { i : W | ¬ W_lt i0 i }) := hcnt.to_subtype
  exact Function.Injective.countable
    (f := fun x : { i : W | ¬ W_lt i0 i } =>
      (⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩ : Subtype.val '' { i : W | ¬ W_lt i0 i }))
    (fun a b hab => by
      have h : a.1.1 = b.1.1 := congrArg (fun z : Subtype.val '' { i : W | ¬ W_lt i0 i } => z.1) hab
      exact Subtype.ext (Subtype.ext h))

private noncomputable def kappa : W → Cardinal.{0} :=
  W_lt_wf.fix fun i rec =>
    Cardinal.mk (Set (ℕ × Option (∀ j : { j : W // W_lt j i }, (rec j.1 j.2).out)))

private abbrev Z (i : W) : Type := (kappa i).out

private abbrev Y (i : W) : Type := ∀ j : { j : W // W_lt j i }, Z j.1

private lemma kappa_eq (i : W) :
    kappa i = Cardinal.mk (Set (ℕ × Option (Y i))) := by
  simpa [kappa, Y, Z] using
    (W_lt_wf.fix_eq (fun i rec =>
      Cardinal.mk (Set (ℕ × Option (∀ j : { j : W // W_lt j i }, (rec j.1 j.2).out)))) i)

private noncomputable def equivZ (i : W) : Set (ℕ × Option (Y i)) ≃ Z i :=
  Classical.choice (Cardinal.eq.mp (by rw [Cardinal.mk_out, kappa_eq]))

private abbrev Gamma0 : Type := Σ i : W, Y i
private abbrev Lambda0 : Type := ∀ i : W, Z i

private def A0 (α : Lambda0) : Set Gamma0 :=
  Set.range fun i : W => (⟨i, fun j => α j.1⟩ : Gamma0)

private lemma A0_not_countable (α : Lambda0) : ¬ (A0 α).Countable := by
  intro h
  have hinj : Function.Injective (fun i : W => (⟨i, fun j => α j.1⟩ : Gamma0)) := by
    intro a b hab
    exact congrArg Sigma.fst hab
  have hcnt : Countable W := by
    haveI : Countable (A0 α) := h.to_subtype
    exact Function.Injective.countable (f := fun i : W => (⟨⟨i, fun j => α j.1⟩, ⟨i, rfl⟩⟩ : A0 α))
      (fun a b hab => hinj (congrArg Subtype.val hab))
  exact W_not_countable hcnt

private lemma A0_inter_countable {α β : Lambda0} (hne : α ≠ β) :
    (A0 α ∩ A0 β).Countable := by
  have hex : ∃ i0 : W, α i0 ≠ β i0 := by
    by_contra hall
    push_neg at hall
    exact hne (funext hall)
  obtain ⟨i0, hi0⟩ := hex
  have hsub : A0 α ∩ A0 β ⊆
      (fun i : W => (⟨i, fun j => α j.1⟩ : Gamma0)) '' { i : W | ¬ W_lt i0 i } := by
    rintro γ ⟨⟨i, rfl⟩, ⟨i', hi'⟩⟩
    have hii : i' = i := congrArg Sigma.fst hi'
    rcases hii with rfl
    refine ⟨i', ?_, rfl⟩
    intro hlt
    have hfun : (fun j : { j : W // W_lt j i' } => β j.1) =
        (fun j : { j : W // W_lt j i' } => α j.1) := eq_of_heq (Sigma.mk.inj hi').2
    have hval := congrFun hfun ⟨i0, hlt⟩
    exact hi0 hval.symm
  exact ((W_initial_countable i0).image _).mono hsub

private lemma exists_large_fiber (F : Lambda0 → Gamma0) (k : ℕ) :
    ∃ γ : Gamma0, ∃ S : Finset Lambda0, S.card = k ∧ ∀ α ∈ S, F α = γ := by
  by_contra hno
  push_neg at hno
  have hbound : ∀ γ : Gamma0, ∃ f : Fin k → Option Lambda0,
      ∀ α : Lambda0, F α = γ → ∃ t : Fin k, f t = some α := by
    intro γ
    have hfin : (F ⁻¹' {γ}).Finite := by
      by_contra hinf
      obtain ⟨S, hSsub, hScard⟩ := Set.Infinite.exists_subset_card_eq hinf k
      obtain ⟨α, hα, hne⟩ := hno γ S hScard
      exact hne (hSsub hα)
    have hcard : hfin.toFinset.card < k := by
      by_contra hge
      push_neg at hge
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge
      obtain ⟨α, hα, hne⟩ := hno γ S hScard
      exact hne ((hfin.mem_toFinset).mp (hSsub hα))
    let l := hfin.toFinset.toList
    have hlen : l.length < k := by simpa [l] using hcard
    refine ⟨fun t => l[t.1]?, ?_⟩
    intro α hα
    have hmem : α ∈ l := Finset.mem_toList.mpr (hfin.mem_toFinset.mpr hα)
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
    refine ⟨⟨idx, lt_trans hidx hlen⟩, ?_⟩
    simp [List.getElem?_eq_getElem hidx, hget]
  choose f hf using hbound
  let z : ∀ i : W, Z i := fun i =>
    let g : ℕ × Option (Y i) → Option (Z i) := fun p =>
      if hn : p.1 < k then
        match p.2 with
        | some y => (f ⟨i, y⟩ ⟨p.1, hn⟩).map (fun α => α i)
        | none => none
      else none
    let D : Set (ℕ × Option (Y i)) :=
      { p | ∀ s : Z i, g p = some s → p ∉ (equivZ i).symm s }
    equivZ i D
  let αstar : Lambda0 := z
  let γ0 := F αstar
  obtain ⟨t, ht⟩ := hf γ0 αstar rfl
  let i0 := γ0.1
  let y0 := γ0.2
  let p0 : ℕ × Option (Y i0) := (t.1, some y0)
  have hgp0 : (if hn : p0.1 < k then
      match p0.2 with
      | some y => (f ⟨i0, y⟩ ⟨p0.1, hn⟩).map (fun α => α i0)
      | none => none
    else none) = some (z i0) := by
    simp only [p0, t.2, ↓reduceDIte]
    have hγeq : (⟨i0, y0⟩ : Gamma0) = γ0 := rfl
    rw [hγeq, ht]
    rfl
  let D0 : Set (ℕ × Option (Y i0)) :=
    { p | ∀ s : Z i0,
      (if hn : p.1 < k then
        match p.2 with
        | some y => (f ⟨i0, y⟩ ⟨p.1, hn⟩).map (fun α => α i0)
        | none => none
      else none) = some s → p ∉ (equivZ i0).symm s }
  have hz0 : z i0 = equivZ i0 D0 := rfl
  have hiff : p0 ∈ D0 ↔ p0 ∉ D0 := by
    constructor
    · intro hp
      have h1 := hp (z i0) hgp0
      rw [hz0, Equiv.symm_apply_apply] at h1
      exact h1
    · intro hp s hs
      rw [hgp0] at hs
      have hsz : s = z i0 := Option.some.inj hs.symm
      rw [hsz, hz0, Equiv.symm_apply_apply]
      exact hp
  tauto

end UncountableAlmostDisjoint

section CounterexampleSpace

open scoped Classical

universe u v

private abbrev Gamma : Type u := ULift.{u} Gamma0

private abbrev Linf : Type u := lp (fun _ : Gamma.{u} => ℝ) ⊤

private lemma lp_sum_apply {ι : Type*} (s : Finset ι) (f : ι → Linf.{u}) (γ : Gamma.{u}) :
    ((∑ i ∈ s, f i : Linf.{u}) : Gamma.{u} → ℝ) γ = ∑ i ∈ s, (f i : Gamma.{u} → ℝ) γ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]

private def countSuppSubmodule : Submodule ℝ Linf.{u} where
  carrier := { x : Linf.{u} | (Function.support (x : Gamma.{u} → ℝ)).Countable }
  add_mem' {x y} hx hy := by
    refine (hx.union hy).mono ?_
    intro γ hγ
    simp only [Set.mem_union, Function.mem_support, lp.coeFn_add, Pi.add_apply] at hγ ⊢
    by_contra h
    push_neg at h
    exact hγ (by rw [h.1, h.2, add_zero])
  zero_mem' := by
    simp only [Set.mem_setOf_eq, lp.coeFn_zero, Function.support_zero, Set.countable_empty]
  smul_mem' c {x} hx := by
    refine hx.mono ?_
    intro γ hγ
    simp only [Function.mem_support, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hγ ⊢
    exact right_ne_zero_of_mul hγ

private lemma isClosed_countSupp : IsClosed (countSuppSubmodule.{u} : Set Linf.{u}) := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq x hseq htend
  have hsub : Function.support (x : Gamma.{u} → ℝ) ⊆
      ⋃ n : ℕ, Function.support ((seq n : Linf.{u}) : Gamma.{u} → ℝ) := by
    intro γ hγ
    simp only [Function.mem_support] at hγ
    have hpos : 0 < |(x : Gamma.{u} → ℝ) γ| := abs_pos.mpr hγ
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend |(x : Gamma.{u} → ℝ) γ| hpos
    refine Set.mem_iUnion.mpr ⟨N, ?_⟩
    simp only [Function.mem_support]
    intro hzero
    have h1 := hN N le_rfl
    rw [dist_eq_norm] at h1
    have h2 : ‖(seq N - x : Linf.{u}) γ‖ ≤ ‖seq N - x‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero (seq N - x) γ
    simp only [lp.coeFn_sub, Pi.sub_apply, hzero, zero_sub, norm_neg, Real.norm_eq_abs] at h2
    linarith
  exact (Set.countable_iUnion (fun n => hseq n)).mono hsub

private abbrev X : Type u := countSuppSubmodule.{u}

private instance : CompleteSpace X.{u} :=
  isClosed_countSupp.{u}.completeSpace_coe

private noncomputable def mkLinf (g : Gamma.{u} → ℝ) (C : ℝ) (hC : ∀ γ, |g γ| ≤ C) : Linf.{u} :=
  ⟨g, memℓp_infty ⟨C, by rintro _ ⟨γ, rfl⟩; simpa [Real.norm_eq_abs] using hC γ⟩⟩

private lemma norm_mkLinf_le (g : Gamma.{u} → ℝ) (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ γ, |g γ| ≤ C) :
    ‖mkLinf g C hC‖ ≤ C := by
  exact lp.norm_le_of_forall_le hC0 (fun γ => by simpa [mkLinf, Real.norm_eq_abs] using hC γ)

private lemma exists_ultrapower_proj :
    ∃ (I : Type v) (U : Ultrafilter I),
      (∃ s : ℕ → Set I, (∀ n, s n ∈ U) ∧ ⋂ n, s n = ∅) ∧
      ∃ P : lp (fun _ : I => X.{u}) ⊤ →L[ℝ] X.{u},
        (∀ (f : lp (fun _ : I => X.{u}) ⊤) (x : X.{u}), (∀ i, f i = x) → P f = x) ∧
        ∀ f : lp (fun _ : I => X.{u}) ⊤,
          Filter.Tendsto (fun i => ‖f i‖) (U : Filter I) (nhds 0) → P f = 0 := by
  let I : Type v := ULift.{v} ℕ
  let F : Filter I := Filter.comap ULift.down Filter.atTop
  have hFne : F.NeBot := Filter.comap_neBot (fun t ht => by
    obtain ⟨n, hn⟩ := Filter.nonempty_of_mem ht
    exact ⟨ULift.up n, hn⟩)
  let U : Ultrafilter I := Ultrafilter.of F
  have hUF : (U : Filter I) ≤ F := Ultrafilter.of_le F
  refine ⟨I, U, ?_, ?_⟩
  · refine ⟨fun n => { i : I | n ≤ i.down }, ?_, ?_⟩
    · intro n
      exact hUF ⟨Set.Ici n, Filter.Ici_mem_atTop n, fun i hi => hi⟩
    · ext i
      simp only [Set.mem_iInter, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall]
      exact ⟨i.down + 1, Nat.not_succ_le_self i.down⟩
  · have hcoord_tendsto : ∀ (f : lp (fun _ : I => X.{u}) ⊤) (γ : Gamma.{u}),
        ∃ L : ℝ, |L| ≤ ‖f‖ ∧
          Filter.Tendsto (fun i : I => ((f i).1 : Gamma.{u} → ℝ) γ) (U : Filter I) (nhds L) := by
      intro f γ
      have hmem : ∀ i : I, ((f i).1 : Gamma.{u} → ℝ) γ ∈ Set.Icc (-‖f‖) ‖f‖ := by
        intro i
        have h1 : |((f i).1 : Gamma.{u} → ℝ) γ| ≤ ‖(f i).1‖ := by
          simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero (f i).1 γ
        have h2 : ‖f i‖ ≤ ‖f‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero f i
        exact abs_le.mp (le_trans h1 h2)
      have hcompact : IsCompact (Set.Icc (-‖f‖) ‖f‖) := isCompact_Icc
      have hmap : Filter.map (fun i : I => ((f i).1 : Gamma.{u} → ℝ) γ) (U : Filter I) ≤
          Filter.principal (Set.Icc (-‖f‖) ‖f‖) := by
        rw [Filter.le_principal_iff, Filter.mem_map]
        exact Filter.univ_mem' hmem
      obtain ⟨L, hLmem, hLtend⟩ := hcompact.ultrafilter_le_nhds
        (U.map (fun i : I => ((f i).1 : Gamma.{u} → ℝ) γ)) hmap
      exact ⟨L, abs_le.mpr hLmem, hLtend⟩
    let Pfun : lp (fun _ : I => X.{u}) ⊤ → Gamma.{u} → ℝ :=
      fun f γ => Filter.limUnder (U : Filter I) (fun i : I => ((f i).1 : Gamma.{u} → ℝ) γ)
    have hPfun_tendsto : ∀ (f : lp (fun _ : I => X.{u}) ⊤) (γ : Gamma.{u}),
        Filter.Tendsto (fun i : I => ((f i).1 : Gamma.{u} → ℝ) γ) (U : Filter I)
          (nhds (Pfun f γ)) := by
      intro f γ
      obtain ⟨L, _, hL⟩ := hcoord_tendsto f γ
      have heq : Pfun f γ = L := hL.limUnder_eq
      rwa [heq]
    have hPfun_bound : ∀ (f : lp (fun _ : I => X.{u}) ⊤) (γ : Gamma.{u}),
        |Pfun f γ| ≤ ‖f‖ := by
      intro f γ
      obtain ⟨L, hLb, hL⟩ := hcoord_tendsto f γ
      have heq : Pfun f γ = L := hL.limUnder_eq
      rwa [heq]
    have hPfun_supp : ∀ (f : lp (fun _ : I => X.{u}) ⊤),
        (Function.support (Pfun f)).Countable := by
      intro f
      have hsub : Function.support (Pfun f) ⊆
          ⋃ i : I, Function.support (((f i).1 : Linf.{u}) : Gamma.{u} → ℝ) := by
        intro γ hγ
        simp only [Function.mem_support] at hγ
        by_contra hnot
        simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not] at hnot
        have h0 : Filter.Tendsto (fun i : I => ((f i).1 : Gamma.{u} → ℝ) γ) (U : Filter I) (nhds 0) := by
          simpa [hnot] using tendsto_const_nhds (x := (0 : ℝ)) (f := (U : Filter I))
        exact hγ (tendsto_nhds_unique (hPfun_tendsto f γ) h0)
      have : Countable I := Function.Injective.countable (f := ULift.down) (fun _ _ h => ULift.ext _ _ h)
      exact (Set.countable_iUnion (fun i => (f i).2)).mono hsub
    let Plin : lp (fun _ : I => X.{u}) ⊤ →ₗ[ℝ] X.{u} :=
      { toFun := fun f => ⟨mkLinf (Pfun f) ‖f‖ (hPfun_bound f), hPfun_supp f⟩
        map_add' := fun f g => by
          apply Subtype.ext; apply lp.ext; ext γ
          have hf := hPfun_tendsto f γ
          have hg := hPfun_tendsto g γ
          have hfg := hPfun_tendsto (f + g) γ
          have hadd : Filter.Tendsto (fun i : I => (((f + g) i).1 : Gamma.{u} → ℝ) γ)
              (U : Filter I) (nhds (Pfun f γ + Pfun g γ)) := by
            simpa using hf.add hg
          exact tendsto_nhds_unique hfg hadd
        map_smul' := fun c f => by
          apply Subtype.ext; apply lp.ext; ext γ
          have hf := hPfun_tendsto f γ
          have hcf := hPfun_tendsto (c • f) γ
          have hsmul : Filter.Tendsto (fun i : I => (((c • f) i).1 : Gamma.{u} → ℝ) γ)
              (U : Filter I) (nhds (c * Pfun f γ)) := by
            simpa using hf.const_mul c
          exact tendsto_nhds_unique hcf hsmul }
    let P : lp (fun _ : I => X.{u}) ⊤ →L[ℝ] X.{u} :=
      Plin.mkContinuous 1 (fun f => by
        rw [one_mul]
        exact norm_mkLinf_le (Pfun f) ‖f‖ (norm_nonneg f) (hPfun_bound f))
    refine ⟨P, ?_, ?_⟩
    · intro f x hx
      apply Subtype.ext; apply lp.ext; ext γ
      have hf := hPfun_tendsto f γ
      have hc : Filter.Tendsto (fun i : I => ((f i).1 : Gamma.{u} → ℝ) γ)
          (U : Filter I) (nhds ((x.1 : Gamma.{u} → ℝ) γ)) := by
        simpa [hx] using tendsto_const_nhds (x := (x.1 : Gamma.{u} → ℝ) γ) (f := (U : Filter I))
      exact tendsto_nhds_unique hf hc
    · intro f h0
      apply Subtype.ext; apply lp.ext; ext γ
      have hf := hPfun_tendsto f γ
      have hzero : Filter.Tendsto (fun i : I => ((f i).1 : Gamma.{u} → ℝ) γ)
          (U : Filter I) (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_) h0
        have h1 : ‖((f i).1 : Gamma.{u} → ℝ) γ‖ ≤ ‖(f i).1‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero (f i).1 γ
        exact h1
      exact tendsto_nhds_unique hf hzero

private lemma dual_countable_support (φ : X.{u} →L[ℝ] ℝ) :
    ∃ C : Set Gamma.{u}, C.Countable ∧
      ∀ y : X.{u}, Disjoint (Function.support (y.1 : Gamma.{u} → ℝ)) C → φ y = 0 := by
  let P_m : ℕ → Finset X.{u} → Prop := fun m F =>
    (∀ x ∈ F, ‖x‖ ≤ 1 ∧ (1 / ((m : ℝ) + 1)) ≤ |φ x|) ∧
    (∀ x ∈ F, ∀ y ∈ F, x ≠ y →
      Disjoint (Function.support (x.1 : Gamma.{u} → ℝ))
               (Function.support (y.1 : Gamma.{u} → ℝ)))
  have hcard_bound : ∀ m F, P_m m F → F.card ≤ Nat.ceil (((m : ℝ) + 1) * ‖φ‖) := by
    intro m F ⟨h1, h2⟩
    let z : X.{u} := ∑ x ∈ F, (if 0 ≤ φ x then (1 : ℝ) else -1) • x
    have hz_norm : ‖z‖ ≤ 1 := by
      change ‖z.1‖ ≤ 1
      refine lp.norm_le_of_forall_le zero_le_one (fun γ => ?_)
      have hval : (z.1 : Gamma.{u} → ℝ) γ =
          ∑ x ∈ F, (if 0 ≤ φ x then (1 : ℝ) else -1) * (x.1 : Gamma.{u} → ℝ) γ := by
        simp only [z, AddSubmonoidClass.coe_finset_sum, lp_sum_apply,
          SetLike.val_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      rw [Real.norm_eq_abs, hval]
      by_cases hex : ∃ x ∈ F, (x.1 : Gamma.{u} → ℝ) γ ≠ 0
      · obtain ⟨x0, hx0F, hx0ne⟩ := hex
        have hsum : ∑ x ∈ F, (if 0 ≤ φ x then (1 : ℝ) else -1) * (x.1 : Gamma.{u} → ℝ) γ =
            (if 0 ≤ φ x0 then (1 : ℝ) else -1) * (x0.1 : Gamma.{u} → ℝ) γ := by
          refine Finset.sum_eq_single x0 (fun x hxF hxne => ?_) (fun hnot => absurd hx0F hnot)
          have hdisj := h2 x hxF x0 hx0F hxne
          have hzero : (x.1 : Gamma.{u} → ℝ) γ = 0 := by
            by_contra hne
            exact Set.disjoint_left.mp hdisj hne hx0ne
          rw [hzero, mul_zero]
        rw [hsum, abs_mul]
        have hsgn : |if 0 ≤ φ x0 then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
        rw [hsgn, one_mul]
        have hx0_le : |(x0.1 : Gamma.{u} → ℝ) γ| ≤ ‖x0.1‖ := by
          simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero x0.1 γ
        exact le_trans hx0_le (h1 x0 hx0F).1
      · push_neg at hex
        have hsum : ∑ x ∈ F, (if 0 ≤ φ x then (1 : ℝ) else -1) * (x.1 : Gamma.{u} → ℝ) γ = 0 :=
          Finset.sum_eq_zero (fun x hx => by rw [hex x hx, mul_zero])
        rw [hsum, abs_zero]
        exact zero_le_one
    have hφz : (F.card : ℝ) * (1 / ((m : ℝ) + 1)) ≤ φ z := by
      have heq : φ z = ∑ x ∈ F, |φ x| := by
        simp only [z, map_sum, map_smul, smul_eq_mul]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
      rw [heq]
      calc (F.card : ℝ) * (1 / ((m : ℝ) + 1))
          = ∑ _x ∈ F, (1 / ((m : ℝ) + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ F, |φ x| := Finset.sum_le_sum (fun x hx => (h1 x hx).2)
    have hφz_ub : φ z ≤ ‖φ‖ := by
      calc φ z ≤ |φ z| := le_abs_self _
        _ ≤ ‖φ‖ * ‖z‖ := by simpa [Real.norm_eq_abs] using φ.le_opNorm z
        _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left hz_norm (norm_nonneg φ)
        _ = ‖φ‖ := mul_one _
    have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hreal : (F.card : ℝ) ≤ ((m : ℝ) + 1) * ‖φ‖ := by
      have hcomb : (F.card : ℝ) / ((m : ℝ) + 1) ≤ ‖φ‖ := by
        simpa [div_eq_mul_inv] using le_trans hφz hφz_ub
      rwa [div_le_iff₀ hmpos, mul_comm] at hcomb
    exact Nat.le_ceil _ |> fun h => by
      exact_mod_cast le_trans hreal h
  let maxCard : ℕ → ℕ := fun m =>
    Nat.findGreatest (fun n => ∃ F : Finset X.{u}, P_m m F ∧ F.card = n)
      (Nat.ceil (((m : ℝ) + 1) * ‖φ‖))
  have hex_max : ∀ m, ∃ F : Finset X.{u}, P_m m F ∧ F.card = maxCard m := by
    intro m
    exact Nat.findGreatest_spec
      (P := fun n => ∃ F : Finset X.{u}, P_m m F ∧ F.card = n)
      (m := 0) (Nat.zero_le _)
      ⟨∅, ⟨fun _ h => absurd h (Finset.notMem_empty _),
        fun _ h => absurd h (Finset.notMem_empty _)⟩, rfl⟩
  choose Fm hFm_P hFm_card using hex_max
  let C : Set Gamma.{u} :=
    ⋃ m : ℕ, ⋃ x ∈ Fm m, Function.support (x.1 : Gamma.{u} → ℝ)
  refine ⟨C, ?_, ?_⟩
  · refine Set.countable_iUnion (fun m => ?_)
    exact (Fm m).countable_toSet.biUnion (fun x _ => x.2)
  · intro y hdisj
    by_contra hne
    have hy0 : y ≠ 0 := fun h => hne (by rw [h, map_zero])
    have hynorm : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    let y' : X.{u} := (‖y‖⁻¹) • y
    have hy'norm : ‖y'‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hynorm), inv_mul_cancel₀ hynorm.ne']
    have hy'supp : Function.support (y'.1 : Gamma.{u} → ℝ) =
        Function.support (y.1 : Gamma.{u} → ℝ) := by
      ext γ
      simp only [y', Function.mem_support, SetLike.val_smul, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, ne_eq, mul_eq_zero, inv_eq_zero, hynorm.ne', false_or]
    have hφy'pos : 0 < |φ y'| := by
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hynorm)]
      exact mul_pos (inv_pos.mpr hynorm) (abs_pos.mpr hne)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hφy'pos
    have hy'notmem : y' ∉ Fm m := by
      intro hmem
      have hne0 : ∃ γ, (y'.1 : Gamma.{u} → ℝ) γ ≠ 0 := by
        by_contra hall
        push_neg at hall
        have hy'z : y' = 0 := Subtype.ext (lp.ext (funext hall))
        rw [hy'z, norm_zero] at hy'norm
        exact zero_ne_one hy'norm
      obtain ⟨γ, hγ⟩ := hne0
      have hγC : γ ∈ C :=
        Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion₂.mpr ⟨y', hmem, hγ⟩⟩
      have hγs : γ ∈ Function.support (y'.1 : Gamma.{u} → ℝ) := hγ
      rw [hy'supp] at hγs
      exact Set.disjoint_left.mp hdisj hγs hγC
    have hP_ins : P_m m (insert y' (Fm m)) := by
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxF
        · exact ⟨le_of_eq hy'norm, le_of_lt hm⟩
        · exact (hFm_P m).1 x hxF
      · intro x hx z hz hxz
        rcases Finset.mem_insert.mp hx with rfl | hxF <;>
        rcases Finset.mem_insert.mp hz with rfl | hzF
        · exact absurd rfl hxz
        · rw [hy'supp]
          refine hdisj.mono_right ?_
          intro γ hγ
          exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion₂.mpr ⟨z, hzF, hγ⟩⟩
        · rw [hy'supp]
          refine hdisj.symm.mono_left ?_
          intro γ hγ
          exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion₂.mpr ⟨x, hxF, hγ⟩⟩
        · exact (hFm_P m).2 x hxF z hzF hxz
    have hcard_ins : (insert y' (Fm m)).card = maxCard m + 1 := by
      rw [Finset.card_insert_of_notMem hy'notmem, hFm_card m]
    have hle_bound : maxCard m + 1 ≤ Nat.ceil (((m : ℝ) + 1) * ‖φ‖) := by
      rw [← hcard_ins]
      exact hcard_bound m (insert y' (Fm m)) hP_ins
    have hle_max : maxCard m + 1 ≤ maxCard m :=
      Nat.le_findGreatest (P := fun n => ∃ F : Finset X.{u}, P_m m F ∧ F.card = n)
        hle_bound ⟨insert y' (Fm m), hP_ins, hcard_ins⟩
    omega

private noncomputable def restrictX (g : Linf.{u}) (C : Set Gamma.{u}) (hC : C.Countable) : X.{u} :=
  ⟨mkLinf (fun γ => if γ ∈ C then (g : Gamma.{u} → ℝ) γ else 0) ‖g‖ (fun γ => by
    split_ifs
    · simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero g γ
    · rw [abs_zero]; exact norm_nonneg g),
   hC.mono (fun γ hγ => by
     rw [Function.mem_support] at hγ
     change (if γ ∈ C then (g : Gamma.{u} → ℝ) γ else 0) ≠ 0 at hγ
     by_contra hnot
     exact hγ (if_neg hnot))⟩

private lemma restrictX_apply (g : Linf.{u}) (C : Set Gamma.{u}) (hC : C.Countable) (γ : Gamma.{u}) :
    ((restrictX g C hC).1 : Gamma.{u} → ℝ) γ = if γ ∈ C then (g : Gamma.{u} → ℝ) γ else 0 := rfl

private lemma norm_restrictX_le (g : Linf.{u}) (C : Set Gamma.{u}) (hC : C.Countable) :
    ‖restrictX g C hC‖ ≤ ‖g‖ := by
  change ‖(restrictX g C hC).1‖ ≤ ‖g‖
  refine lp.norm_le_of_forall_le (norm_nonneg g) (fun γ => ?_)
  rw [Real.norm_eq_abs, restrictX_apply]
  split_ifs
  · simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero g γ
  · rw [abs_zero]; exact norm_nonneg g

private lemma restrictX_dual_eq (φ : X.{u} →L[ℝ] ℝ) (g : Linf.{u}) (C : Set Gamma.{u})
    (hC : C.Countable) (hsub : (dual_countable_support φ).choose ⊆ C) :
    φ (restrictX g C hC) =
      φ (restrictX g (dual_countable_support φ).choose (dual_countable_support φ).choose_spec.1) := by
  have hdiff : φ (restrictX g C hC -
      restrictX g (dual_countable_support φ).choose (dual_countable_support φ).choose_spec.1) = 0 := by
    refine (dual_countable_support φ).choose_spec.2 _ ?_
    rw [Set.disjoint_left]
    intro γ hγ hγs
    rw [Function.mem_support, AddSubgroupClass.coe_sub, lp.coeFn_sub, Pi.sub_apply,
      restrictX_apply, restrictX_apply, if_pos (hsub hγs), if_pos hγs, sub_self] at hγ
    exact hγ rfl
  rw [φ.map_sub, sub_eq_zero] at hdiff
  exact hdiff

private noncomputable def evalDual (g : Linf.{u}) : StrongDual ℝ (StrongDual ℝ X.{u}) :=
  LinearMap.mkContinuous
    (E := StrongDual ℝ X.{u}) (F := ℝ)
    { toFun := fun φ =>
        φ (restrictX g (dual_countable_support φ).choose (dual_countable_support φ).choose_spec.1)
      map_add' := fun φ ψ => by
        let C := (dual_countable_support (φ + ψ)).choose ∪
          (dual_countable_support φ).choose ∪ (dual_countable_support ψ).choose
        have hC : C.Countable :=
          (((dual_countable_support (φ + ψ)).choose_spec.1).union
            (dual_countable_support φ).choose_spec.1).union
            (dual_countable_support ψ).choose_spec.1
        rw [← restrictX_dual_eq (φ + ψ) g C hC (fun _ h => Or.inl (Or.inl h)),
            ← restrictX_dual_eq φ g C hC (fun _ h => Or.inl (Or.inr h)),
            ← restrictX_dual_eq ψ g C hC (fun _ h => Or.inr h)]
        rfl
      map_smul' := fun c φ => by
        let C := (dual_countable_support (c • φ)).choose ∪ (dual_countable_support φ).choose
        have hC : C.Countable :=
          ((dual_countable_support (c • φ)).choose_spec.1).union
            (dual_countable_support φ).choose_spec.1
        rw [← restrictX_dual_eq (c • φ) g C hC Set.subset_union_left,
            ← restrictX_dual_eq φ g C hC Set.subset_union_right]
        rfl }
    ‖g‖
    (fun φ => by
      change ‖φ (restrictX g (dual_countable_support φ).choose
        (dual_countable_support φ).choose_spec.1)‖ ≤ ‖g‖ * ‖φ‖
      calc ‖φ (restrictX g (dual_countable_support φ).choose
            (dual_countable_support φ).choose_spec.1)‖
          ≤ ‖φ‖ * ‖restrictX g (dual_countable_support φ).choose
            (dual_countable_support φ).choose_spec.1‖ := φ.le_opNorm _
        _ ≤ ‖φ‖ * ‖g‖ := mul_le_mul_of_nonneg_left (norm_restrictX_le g _ _) (norm_nonneg φ)
        _ = ‖g‖ * ‖φ‖ := mul_comm _ _)

private lemma evalDual_apply (g : Linf.{u}) (φ : StrongDual ℝ X.{u}) :
    evalDual g φ =
      φ (restrictX g (dual_countable_support φ).choose (dual_countable_support φ).choose_spec.1) :=
  rfl

private noncomputable def evalDualLin :
    Linf.{u} →ₗ[ℝ] StrongDual ℝ (StrongDual ℝ X.{u}) where
  toFun := evalDual
  map_add' g1 g2 := by
    ext φ
    trans (evalDual g1 φ + evalDual g2 φ)
    · rw [evalDual_apply, evalDual_apply, evalDual_apply, ← φ.map_add]
      congr 1
      apply Subtype.ext; apply lp.ext; ext γ
      rw [Submodule.coe_add, lp.coeFn_add, Pi.add_apply,
        restrictX_apply, restrictX_apply, restrictX_apply, lp.coeFn_add, Pi.add_apply]
      split_ifs <;> ring
    · simp
  map_smul' c g := by
    ext φ
    trans (c * evalDual g φ)
    · rw [evalDual_apply, evalDual_apply, ← smul_eq_mul, ← φ.map_smul]
      congr 1
      apply Subtype.ext; apply lp.ext; ext γ
      rw [SetLike.val_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        restrictX_apply, restrictX_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    · simp

private noncomputable def mkContDoubleDual {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →ₗ[ℝ] StrongDual ℝ (StrongDual ℝ F)) (C : ℝ) (hC : ∀ x, ‖T x‖ ≤ C * ‖x‖) :
    E →L[ℝ] StrongDual ℝ (StrongDual ℝ F) :=
  ⟨T, AddMonoidHomClass.continuous_of_bound T C hC⟩

private noncomputable def extendToDoubleDual :
    Linf.{u} →L[ℝ] StrongDual ℝ (StrongDual ℝ X.{u}) :=
  mkContDoubleDual evalDualLin 1 (fun g => by
    rw [one_mul]
    dsimp only [evalDualLin, LinearMap.coe_mk, AddHom.coe_mk, evalDual]
    exact LinearMap.mkContinuous_norm_le _ (norm_nonneg g) _)

private lemma extendToDoubleDual_apply_mem (x : X.{u}) :
    extendToDoubleDual.{u} x.1 = NormedSpace.inclusionInDoubleDual ℝ X.{u} x := by
  apply ContinuousLinearMap.ext
  intro φ
  have hL : extendToDoubleDual.{u} x.1 φ = evalDual x.1 φ := rfl
  have hR : NormedSpace.inclusionInDoubleDual ℝ X.{u} x φ = φ x := by
    simp [NormedSpace.inclusionInDoubleDual]
  rw [hL, hR, evalDual_apply]
  let C := (dual_countable_support φ).choose ∪ Function.support (x.1 : Gamma.{u} → ℝ)
  have hC : C.Countable := (dual_countable_support φ).choose_spec.1.union x.2
  have hxeq : restrictX x.1 C hC = x := by
    apply Subtype.ext; apply lp.ext; ext γ
    rw [restrictX_apply]
    by_cases hγ : (x.1 : Gamma.{u} → ℝ) γ = 0
    · split_ifs <;> simp [hγ]
    · have hγC : γ ∈ C := Or.inr hγ
      rw [if_pos hγC]
  exact (restrictX_dual_eq φ x.1 C hC Set.subset_union_left).symm.trans (congrArg φ hxeq)

private noncomputable def indLinf (S : Set Gamma.{u}) : Linf.{u} :=
  mkLinf (fun γ => if γ ∈ S then (1 : ℝ) else 0) 1 (fun γ => by split_ifs <;> norm_num)

private lemma indLinf_apply (S : Set Gamma.{u}) (γ : Gamma.{u}) :
    (indLinf S : Gamma.{u} → ℝ) γ = if γ ∈ S then 1 else 0 := rfl

private lemma no_proj_Linf_to_X :
    ¬ ∃ R : Linf.{u} →L[ℝ] X.{u}, ∀ x : X.{u}, R x.1 = x := by
  rintro ⟨R, hR⟩
  let A : Lambda0 → Set Gamma.{u} := fun α => ULift.up '' A0 α
  have hA_unc : ∀ α, ¬ (A α).Countable := by
    intro α hcnt
    haveI : Countable (A α) := hcnt.to_subtype
    have hpre : (A0 α).Countable :=
      Function.Injective.countable
        (f := fun x : A0 α => (⟨ULift.up x.1, ⟨x.1, x.2, rfl⟩⟩ : A α))
        (fun a b hab => by
          have h : ULift.up a.1 = ULift.up b.1 := congrArg (fun z : A α => z.1) hab
          exact Subtype.ext (ULift.up.inj h))
    exact A0_not_countable α hpre
  have hA_inter : ∀ {α β}, α ≠ β → (A α ∩ A β).Countable := by
    intro α β hne
    have heq : A α ∩ A β = ULift.up '' (A0 α ∩ A0 β) :=
      (Set.image_inter ULift.up_injective).symm
    rw [heq]
    exact (A0_inter_countable hne).image _
  have hex_pt : ∀ α : Lambda0,
      ∃ γ : Gamma.{u}, γ ∈ A α ∧ ((R (indLinf (A α))).1 : Gamma.{u} → ℝ) γ = 0 := by
    intro α
    by_contra hall
    push_neg at hall
    have hsub : A α ⊆ Function.support ((R (indLinf (A α))).1 : Gamma.{u} → ℝ) :=
      fun γ hγ => hall γ hγ
    exact hA_unc α ((R (indLinf (A α))).2.mono hsub)
  choose γpt hγ_mem hγ_zero using hex_pt
  let F : Lambda0 → Gamma0 := fun α => (γpt α).down
  let k : ℕ := Nat.floor (‖R‖ + 1) + 2
  obtain ⟨γ0, S, hScard, hSF⟩ := exists_large_fiber F k
  let γ : Gamma.{u} := ULift.up γ0
  have hγ_eq : ∀ α ∈ S, γpt α = γ := by
    intro α hα
    exact ULift.ext _ _ (hSF α hα)
  let C : Set Gamma.{u} := ⋃ α ∈ S, ⋃ β ∈ S, if α = β then ∅ else A α ∩ A β
  have hC_cnt : C.Countable := by
    refine S.countable_toSet.biUnion (fun α _ => ?_)
    refine S.countable_toSet.biUnion (fun β _ => ?_)
    split_ifs with h
    · exact Set.countable_empty
    · exact hA_inter h
  let B : Lambda0 → Set Gamma.{u} := fun α => A α \ C
  have hB_disj : ∀ α ∈ S, ∀ β ∈ S, α ≠ β → Disjoint (B α) (B β) := by
    intro α hα β hβ hne
    rw [Set.disjoint_left]
    intro x hxα hxβ
    have hxC : x ∈ C := by
      refine Set.mem_iUnion₂.mpr ⟨α, hα, Set.mem_iUnion₂.mpr ⟨β, hβ, ?_⟩⟩
      rw [if_neg hne]
      exact ⟨hxα.1, hxβ.1⟩
    exact hxα.2 hxC
  have hB_val : ∀ α ∈ S,
      ((R (indLinf (B α))).1 : Gamma.{u} → ℝ) γ - (indLinf (B α) : Gamma.{u} → ℝ) γ = -1 := by
    intro α hα
    let D : Set Gamma.{u} := A α ∩ C
    have hD_cnt : D.Countable := hC_cnt.mono Set.inter_subset_right
    have hD_mem : indLinf D ∈ countSuppSubmodule.{u} := by
      refine hD_cnt.mono (fun x hx => ?_)
      simp only [Function.mem_support, indLinf_apply] at hx
      by_contra hnot
      exact hx (if_neg hnot)
    let xD : X.{u} := ⟨indLinf D, hD_mem⟩
    have hRD : R (indLinf D) = xD := hR xD
    have hsplit : indLinf (B α) = indLinf (A α) - indLinf D := by
      apply lp.ext; ext x
      simp only [lp.coeFn_sub, Pi.sub_apply, indLinf_apply, B, D, Set.mem_diff, Set.mem_inter_iff]
      by_cases hxA : x ∈ A α <;> by_cases hxC : x ∈ C <;> simp [hxA, hxC]
    rw [hsplit, R.map_sub, hRD]
    simp only [AddSubgroupClass.coe_sub, lp.coeFn_sub, Pi.sub_apply]
    have h1 : ((R (indLinf (A α))).1 : Gamma.{u} → ℝ) γ = 0 := by
      rw [← hγ_eq α hα]; exact hγ_zero α
    have h2 : (indLinf (A α) : Gamma.{u} → ℝ) γ = 1 := by
      rw [indLinf_apply, if_pos (by rw [← hγ_eq α hα]; exact hγ_mem α)]
    have h3 : (xD.1 : Gamma.{u} → ℝ) γ = (indLinf D : Gamma.{u} → ℝ) γ := rfl
    change (((R (indLinf (A α))).1 : Gamma.{u} → ℝ) γ - (xD.1 : Gamma.{u} → ℝ) γ) -
        ((indLinf (A α) : Gamma.{u} → ℝ) γ - (indLinf D : Gamma.{u} → ℝ) γ) = -1
    linarith
  let g : Linf.{u} := ∑ α ∈ S, indLinf (B α)
  have hg_norm : ‖g‖ ≤ 1 := by
    refine lp.norm_le_of_forall_le zero_le_one (fun x => ?_)
    rw [Real.norm_eq_abs]
    have hval : (g : Gamma.{u} → ℝ) x = ∑ α ∈ S, (indLinf (B α) : Gamma.{u} → ℝ) x := by
      simp only [g, lp_sum_apply]
    rw [hval]
    by_cases hex : ∃ α ∈ S, x ∈ B α
    · obtain ⟨α0, hα0S, hxα0⟩ := hex
      have hsum : ∑ α ∈ S, (indLinf (B α) : Gamma.{u} → ℝ) x =
          (indLinf (B α0) : Gamma.{u} → ℝ) x := by
        refine Finset.sum_eq_single α0 (fun α hαS hαne => ?_) (fun hnot => absurd hα0S hnot)
        rw [indLinf_apply, if_neg]
        intro hxα
        exact Set.disjoint_left.mp (hB_disj α hαS α0 hα0S hαne) hxα hxα0
      rw [hsum, indLinf_apply, if_pos hxα0, abs_one]
    · push_neg at hex
      have hsum : ∑ α ∈ S, (indLinf (B α) : Gamma.{u} → ℝ) x = 0 :=
        Finset.sum_eq_zero (fun α hα => by rw [indLinf_apply, if_neg (hex α hα)])
      rw [hsum, abs_zero]
      exact zero_le_one
  have hsum_val : ((R g).1 : Gamma.{u} → ℝ) γ - (g : Gamma.{u} → ℝ) γ = -(k : ℝ) := by
    have hRg : ((R g).1 : Gamma.{u} → ℝ) γ = ∑ α ∈ S, ((R (indLinf (B α))).1 : Gamma.{u} → ℝ) γ := by
      have hRg0 : ∀ T : Finset Lambda0,
          R (∑ α ∈ T, indLinf (B α)) = ∑ α ∈ T, R (indLinf (B α)) := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp [R.map_zero]
        | insert a s ha ih => simp [Finset.sum_insert ha, R.map_add, ih]
      change ((R (∑ α ∈ S, indLinf (B α))).1 : Gamma.{u} → ℝ) γ = _
      rw [hRg0 S]
      simp only [AddSubmonoidClass.coe_finset_sum, lp_sum_apply]
    have hgγ : (g : Gamma.{u} → ℝ) γ = ∑ α ∈ S, (indLinf (B α) : Gamma.{u} → ℝ) γ := by
      simp only [g, lp_sum_apply]
    rw [hRg, hgγ, ← Finset.sum_sub_distrib]
    calc ∑ α ∈ S, (((R (indLinf (B α))).1 : Gamma.{u} → ℝ) γ - (indLinf (B α) : Gamma.{u} → ℝ) γ)
        = ∑ _α ∈ S, (-1 : ℝ) := Finset.sum_congr rfl hB_val
      _ = -(S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_neg_one]
      _ = -(k : ℝ) := by rw [hScard]
  have hbound : (k : ℝ) ≤ ‖R‖ + 1 := by
    have h1 : (k : ℝ) = |((R g).1 : Gamma.{u} → ℝ) γ - (g : Gamma.{u} → ℝ) γ| := by
      rw [hsum_val, abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]
    rw [h1]
    have h2 : |((R g).1 : Gamma.{u} → ℝ) γ| ≤ ‖R g‖ := by
      simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero (R g).1 γ
    have h3 : |(g : Gamma.{u} → ℝ) γ| ≤ ‖g‖ := by
      simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero g γ
    have h4 : ‖R g‖ ≤ ‖R‖ * ‖g‖ := R.le_opNorm g
    calc |((R g).1 : Gamma.{u} → ℝ) γ - (g : Gamma.{u} → ℝ) γ|
        ≤ |((R g).1 : Gamma.{u} → ℝ) γ| + |(g : Gamma.{u} → ℝ) γ| := abs_sub _ _
      _ ≤ ‖R g‖ + ‖g‖ := add_le_add h2 h3
      _ ≤ ‖R‖ * ‖g‖ + ‖g‖ := add_le_add h4 le_rfl
      _ ≤ ‖R‖ * 1 + 1 := add_le_add (mul_le_mul_of_nonneg_left hg_norm (norm_nonneg R)) hg_norm
      _ = ‖R‖ + 1 := by rw [mul_one]
  have hk_gt : ‖R‖ + 1 < (k : ℝ) := by
    have hlt := Nat.lt_floor_add_one (‖R‖ + 1)
    have hk_cast : (k : ℝ) = (Nat.floor (‖R‖ + 1) : ℝ) + 2 := by
      simp only [k, Nat.cast_add, Nat.cast_ofNat]
    linarith
  linarith

end CounterexampleSpace

end OMA.S_mo_244121.Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_244121.main) := by
  intro hmain
  obtain ⟨Q, hQ⟩ := hmain OMA.S_mo_244121.Disproof.X OMA.S_mo_244121.Disproof.exists_ultrapower_proj
  refine OMA.S_mo_244121.Disproof.no_proj_Linf_to_X ⟨Q.comp OMA.S_mo_244121.Disproof.extendToDoubleDual, ?_⟩
  intro x
  simp only [ContinuousLinearMap.comp_apply]
  rw [OMA.S_mo_244121.Disproof.extendToDoubleDual_apply_mem, hQ x]

import OMAReductions.R_opg_growth_of_finitely_presented_groups_R2

/-!
Pass to a marked limit of finite groups violating the proposed uniform bound.
The limit has the same polynomial bound and embeds locally in finite groups.
Pull back its nilpotent subgroup to a finite-index subgroup of the free group.
A fixed finite generating set of this preimage tests the upper central series
at every fixed depth. Thus its finite images have bounded class along the
ultrafilter, without any finite presentation assumption on the limit.
-/

namespace OMA.R_opg_growth_of_finitely_presented_groups_R2_H2_R3

open Filter Subgroup OMA.S_opg_growth_of_finitely_presented_groups
open OMA.R_opg_growth_of_finitely_presented_groups_R2 (ball_image balls_finite)
open scoped commutatorElement

/-- Virtual nilpotence for infinite groups of polynomial growth that embed
locally in finite groups. No uniform bound on the index or class is required. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Infinite G] (S : Set G), S.Finite → closure S = ⊤ →
    IsPolynomiallyBounded (growth S) →
    (∀ A : Set G, A.Finite → ∃ (P : Type) (_ : Group P) (_ : Finite P) (u : G → P),
      Set.InjOn u A ∧ ∀ x ∈ A, ∀ y ∈ A, u (x*y) = u x * u y) →
    Group.IsVirtuallyNilpotent G

/-- The order bound for finite nilpotent groups of bounded class and
generator number, in terms of the order of their abelianization. -/
def H2 : Prop :=
  ∀ d c : ℕ, ∃ a : ℕ, ∀ (P : Type) [Group P] [Finite P],
    Subgroup.upperCentralSeries P c = ⊤ →
    (∃ S : Set P, S.Finite ∧ S.ncard ≤ d ∧ closure S = ⊤) →
    Nat.card P ≤ Nat.card (Abelianization P) ^ a

section Transfer

variable {F : Type} [Group F] {P : Type} [Group P] {S : Set F}

private theorem test_generators (hs : closure S = ⊤) (f : F →* P)
    (hf : Function.Surjective f) (T : Subgroup P) (h : ∀ s ∈ S, f s ∈ T) :
    T = ⊤ := by
  have hle : closure S ≤ T.comap f := (closure_le _).mpr h
  rw [hs] at hle
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := hf x
  exact hle (mem_top y)

private theorem test_commutators (hs : closure S = ⊤) (f : F →* P)
    (hf : Function.Surjective f) (x : P) (N : Subgroup P) [N.Normal]
    (h : ∀ s ∈ S, ⁅x, f s⁆ ∈ N) : ∀ y : P, ⁅x, y⁆ ∈ N := by
  let q := QuotientGroup.mk' N
  have crit (y : P) : ⁅x, y⁆ ∈ N ↔ y ∈ (centralizer {q x}).comap q := by
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm, Subgroup.mem_comap, mem_centralizer_iff]
    simp only [Set.mem_singleton_iff, forall_eq, q]
  have ht := test_generators hs f hf ((centralizer {q x}).comap q)
    (fun s hS => (crit _).mp (h s hS))
  intro y
  rw [crit, ht]
  exact mem_top _

private theorem transfer_class {L : Type} [Group L] (g : F →* L)
    (hs : closure S = ⊤) (hfin : S.Finite)
    {Q : ℕ → Type} [∀ i, Group (Q i)] (f : ∀ i, F →* Q i)
    (hf : ∀ i, Function.Surjective (f i)) (l : Filter ℕ)
    (hk : ∀ x, g x = 1 → ∀ᶠ i in l, f i x = 1)
    (c : ℕ) (hc : Subgroup.upperCentralSeries L c = ⊤) :
    ∀ᶠ i in l, Subgroup.upperCentralSeries (Q i) c = ⊤ := by
  have aux (k : ℕ) (x : F) (hx : g x ∈ Subgroup.upperCentralSeries L k) :
      ∀ᶠ i in l, f i x ∈ Subgroup.upperCentralSeries (Q i) k := by
    induction k generalizing x with
    | zero =>
      simp only [Subgroup.upperCentralSeries_zero, Subgroup.mem_bot] at hx ⊢
      exact hk x hx
    | succ k ih =>
      have step : ∀ᶠ i in l, ∀ s ∈ S, ⁅f i x, f i s⁆ ∈ Subgroup.upperCentralSeries (Q i) k := by
        apply (eventually_all_finite hfin).mpr
        intro s _
        simp_rw [← map_commutatorElement]
        apply ih
        rw [map_commutatorElement]
        exact Subgroup.mem_upperCentralSeries_succ_iff.mp hx (g s)
      filter_upwards [step] with i hi
      exact Subgroup.mem_upperCentralSeries_succ_iff.mpr
        (test_commutators hs (f i) (hf i) _ _ hi)
  have he : ∀ᶠ i in l, ∀ s ∈ S, f i s ∈ Subgroup.upperCentralSeries (Q i) c :=
    (eventually_all_finite hfin).mpr fun s _ => aux c s (by rw [hc]; exact mem_top _)
  filter_upwards [he] with i hi
  exact test_generators hs (f i) (hf i) _ hi

end Transfer

section Limit

variable {F : Type} [Group F] {Q : ℕ → Type} [∀ i, Group (Q i)]
    (f : ∀ i, F →* Q i) (u : Ultrafilter ℕ)

private theorem marked_limit :
    ∃ (L : Type) (_ : Group L) (q : F →* L), Function.Surjective q ∧
      ∀ x y, q x = q y ↔ ∀ᶠ i in (u : Filter ℕ), f i x = f i y := by
  let N : Subgroup F :=
    { carrier := {x | ∀ᶠ i in (u : Filter ℕ), f i x = 1}
      one_mem' := Eventually.of_forall fun i => map_one (f i)
      mul_mem' := by
        intro x y hx hy
        exact (Eventually.and hx hy).mono fun i hi => by rw [map_mul, hi.1, hi.2, one_mul]
      inv_mem' := by
        intro x hx
        exact Eventually.mono hx fun i hi => by rw [map_inv, hi, inv_one] }
  have hN (x : F) : x ∈ N ↔ ∀ᶠ i in (u : Filter ℕ), f i x = 1 := Iff.rfl
  let : N.Normal := by
    constructor
    intro x hx y
    apply (hN _).mpr
    filter_upwards [(hN _).mp hx] with i hi
    rw [map_mul, map_mul, map_inv, hi, mul_one, mul_inv_cancel]
  refine ⟨F ⧸ N, inferInstance, QuotientGroup.mk' N, QuotientGroup.mk'_surjective N, ?_⟩
  intro x y
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_iff_div_mem, hN]
  simp only [map_div, div_eq_one]

variable {L : Type} [Group L] (q : F →* L)
    (he : ∀ x y, q x = q y ↔ ∀ᶠ i in (u : Filter ℕ), f i x = f i y)
include he

private theorem stable_pairs (x y : F) :
    ∀ᶠ i in (u : Filter ℕ), f i x = f i y ↔ q x = q y := by
  by_cases h : q x = q y
  · exact ((he x y).mp h).mono fun _ hi => iff_of_true hi h
  · have hn := not_frequently.mp (mt Ultrafilter.frequently_iff_eventually.mp (mt (he x y).mpr h))
    exact hn.mono fun _ hi => iff_of_false hi h

private theorem limit_bound (S : Set F) (hS : S.Finite) (b : ℕ)
    (hb : ∀ i, (f i '' S).ncard ≤ b) : (q '' S).ncard ≤ b := by
  have ha : ∀ᶠ i in (u : Filter ℕ), ∀ x ∈ S, ∀ y ∈ S, f i x = f i y ↔ q x = q y :=
    (eventually_all_finite hS).mpr fun x _ => (eventually_all_finite hS).mpr fun y _ =>
      stable_pairs f u q he x y
  obtain ⟨i,hi⟩ := ha.exists
  refine le_trans (Set.ncard_le_ncard_of_injOn (fun z => f i (Function.invFunOn q S z))
    ?_ ?_ (hS.image (f i))) (hb i)
  · rintro _ ⟨x,hx,rfl⟩
    exact Set.mem_image_of_mem _ (Function.invFunOn_apply_mem hx)
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
    have h := (hi _ (Function.invFunOn_apply_mem hx) _ (Function.invFunOn_apply_mem hy)).mp hxy
    rwa [Function.invFunOn_apply_eq (f := q) hx, Function.invFunOn_apply_eq (f := q) hy] at h

private theorem local_models [∀ i, Finite (Q i)] (hq : Function.Surjective q)
    (A : Set L) (hA : A.Finite) :
    ∃ (P : Type) (_ : Group P) (_ : Finite P) (v : L → P),
      Set.InjOn v A ∧ ∀ x ∈ A, ∀ y ∈ A, v (x*y) = v x * v y := by
  choose s hs using hq
  have ha : ∀ᶠ i in (u : Filter ℕ), ∀ x ∈ A, ∀ y ∈ A,
      (f i (s x) = f i (s y) ↔ x = y) ∧ f i (s (x*y)) = f i (s x) * f i (s y) := by
    refine (eventually_all_finite hA).mpr fun x _ => (eventually_all_finite hA).mpr fun y _ => ?_
    filter_upwards [stable_pairs f u q he (s x) (s y),
      stable_pairs f u q he (s (x*y)) (s x * s y)] with i hi hj
    simp only [map_mul, hs] at hi hj
    exact ⟨hi, hj.mpr trivial⟩
  obtain ⟨i,hi⟩ := ha.exists
  exact ⟨Q i, inferInstance, inferInstance, fun x => f i (s x),
    fun x hx y hy h => (hi x hx y hy).1.mp h, fun x hx y hy => (hi x hx y hy).2⟩

end Limit

private theorem image_generates {F P : Type} [Group F] [Group P] (f : F →* P)
    (hf : Function.Surjective f) {S : Set F} (hs : closure S = ⊤) :
    closure (f '' S) = ⊤ :=
  test_generators hs f hf _ fun _ hx => subset_closure (Set.mem_image_of_mem f hx)

/-- Pull back the finite-index subgroup before taking the finite images.
Its generators are independent of the finite quotient. -/
private theorem section_bound (orderBound : H2)
    {F L : Type} [Group F] [Group.FG F] [Group L] (q : F →* L)
    (hq : Function.Surjective q) (hv : Group.IsVirtuallyNilpotent L)
    {Q : ℕ → Type} [∀ i, Group (Q i)] [∀ i, Finite (Q i)]
    (f : ∀ i, F →* Q i) (hf : ∀ i, Function.Surjective (f i))
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)
    (he : ∀ x y, q x = q y ↔ ∀ᶠ i in (u : Filter ℕ), f i x = f i y) :
    ∃ i, ∃ H : Subgroup (Q i), H.index ≤ i ∧
      Nat.card (Q i) ≤ i * Nat.card (Abelianization H) ^ i := by
  obtain ⟨K,hnil,hindex⟩ := hv
  obtain ⟨c,hc⟩ := hnil.nilpotent'
  let T := K.comap q
  have ht : T.index ≠ 0 := by
    rw [show T.index = K.index from K.index_comap_of_surjective hq]
    exact hindex.index_ne_zero
  let : T.FiniteIndex := ⟨ht⟩
  obtain ⟨S,hs,hsfin⟩ := Group.fg_iff.mp T.fg_of_index_ne_zero
  let g : T →* K := (q.comp T.subtype).codRestrict K fun x => x.property
  have hk (x : T) (hx : g x = 1) :
      ∀ᶠ i in (u : Filter ℕ), (f i).subgroupMap T x = 1 := by
    have hx' : q x.val = q 1 := by
      rw [map_one]
      exact congrArg Subtype.val hx
    filter_upwards [(he _ _).mp hx'] with i hi
    exact Subtype.ext (hi.trans (map_one _))
  have hclass := transfer_class g hs hsfin (fun i => (f i).subgroupMap T)
    (fun i => (f i).subgroupMap_surjective T) (u : Filter ℕ) hk c hc
  obtain ⟨a,ha⟩ := orderBound S.ncard c
  obtain ⟨i,hi,hle,hai⟩ := (hclass.and (((eventually_ge_atTop T.index).filter_mono hu).and
    ((eventually_ge_atTop a).filter_mono hu))).exists
  let H := T.map (f i)
  have hdiv := index_dvd_of_le (le_comap_map (f i) T)
  rw [index_comap_of_surjective _ (hf i)] at hdiv
  have hind : H.index ≤ i := (Nat.le_of_dvd (Nat.pos_of_ne_zero ht) hdiv).trans hle
  have hcard : Nat.card H ≤ Nat.card (Abelianization H) ^ a :=
    ha H hi ⟨(f i).subgroupMap T '' S, hsfin.image _, Set.ncard_image_le hsfin,
      image_generates _ ((f i).subgroupMap_surjective T) hs⟩
  refine ⟨i,H,hind,?_⟩
  rw [← H.index_mul_card]
  exact Nat.mul_le_mul hind (hcard.trans (Nat.pow_le_pow_right Nat.card_pos hai))

theorem main : H1 → H2 → OMA.R_opg_growth_of_finitely_presented_groups_R2.H2 := by
  classical
  intro structureBound orderBound d C e
  by_contra h
  push Not at h
  choose Q groupQ finiteQ a hgen hbound hbad using h
  let f := fun i => FreeGroup.lift (a i)
  let S := Set.range (FreeGroup.of : Fin d → FreeGroup (Fin d))
  have him (i : ℕ) : f i '' S = Set.range (a i) := by
    unfold S
    rw [← Set.range_comp]
    simp only [Function.comp_def, f, FreeGroup.lift_apply_of]
  have hf (i : ℕ) : Function.Surjective (f i) := by
    apply MonoidHom.range_eq_top.mp
    apply top_unique
    rw [← hgen i, ← him i]
    exact (closure_le _).mpr (by rintro _ ⟨x,_,rfl⟩; exact ⟨x,rfl⟩)
  let u := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨L,gL,q,hq,he⟩ := marked_limit f u
  have hv : Group.IsVirtuallyNilpotent L := by
    cases finite_or_infinite L with
    | inl hfin =>
      exact ⟨⊥, Group.isNilpotent_of_subsingleton, inferInstance⟩
    | inr hinf =>
      have hs : closure S = ⊤ := FreeGroup.closure_range_of _
      refine structureBound L (q '' S) ((Set.finite_range _).image q)
        (image_generates q hq hs) ⟨C,e,?_⟩ (local_models f u q he hq)
      intro n
      unfold growth
      rw [← ball_image]
      apply limit_bound f u q he _ (balls_finite (Set.finite_range _) n)
      intro i
      rw [ball_image, him]
      exact hbound i n
  obtain ⟨i,H,hind,hcard⟩ := section_bound orderBound q hq hv f hf u (Ultrafilter.of_le _) he
  exact (hbad i H hind).not_ge hcard

end OMA.R_opg_growth_of_finitely_presented_groups_R2_H2_R3

import OMAStatements.S_mo_510194

open Set Filter Function Topology Ordinal Cardinal Order PiNat MeasureTheory
open OMA.S_mo_510194

namespace OMA.P_mo_510194

section Category

variable {X : Type*} [TopologicalSpace X]

lemma residual_sequence {R : Set X} (h : R ∈ residual X) :
    ∃ D : ℕ → Set X, (∀ n, IsOpen (D n)) ∧ (∀ n, Dense (D n)) ∧ (⋂ n, D n) ⊆ R := by
  obtain ⟨S, ho, hd, hc, hs⟩ := mem_residual_iff.mp h
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨fun _ => univ, fun _ => isOpen_univ, fun _ => dense_univ, by simpa using hs⟩
  obtain ⟨D, rfl⟩ := Set.Countable.exists_eq_range hc hS
  exact ⟨D, fun n => ho _ (mem_range_self n), fun n => hd _ (mem_range_self n),
    by simpa only [sInter_range] using hs⟩

def meagreOpen (A : Set X) : Set X :=
  ⋃₀ {U : Set X | IsOpen U ∧ IsMeagre (A ∩ U)}

lemma meagreOpen_isOpen (A : Set X) : IsOpen (meagreOpen A) :=
  isOpen_sUnion fun _ h => h.1

lemma subset_meagreOpen {A U : Set X} (ho : IsOpen U) (hm : IsMeagre (A ∩ U)) :
    U ⊆ meagreOpen A :=
  subset_sUnion_of_mem ⟨ho, hm⟩

/-- Glue local meagre covers on a maximal disjoint family of open sets. -/
lemma meagre_meagreOpen (A : Set X) : IsMeagre (A ∩ meagreOpen A) := by
  classical
  let good : Set (Set X) := {U | IsOpen U ∧ IsMeagre (A ∩ U)}
  let families : Set (Set (Set X)) := {S | S ⊆ good ∧ S.PairwiseDisjoint id}
  obtain ⟨S, hS, hmax⟩ := zorn_subset families (fun c hc hchain => by
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun V hV => subset_sUnion_of_mem hV⟩
    · rintro U ⟨V, hV, hU⟩
      exact (hc hV).1 hU
    · rintro U ⟨V, hV, hU⟩ W ⟨Z, hZ, hW⟩ hne
      by_cases he : V = Z
      · subst Z
        exact (hc hV).2 hU hW hne
      · rcases hchain hV hZ he with h | h
        · exact (hc hZ).2 (h hU) hW hne
        · exact (hc hV).2 hU (h hW) hne)
  let V := ⋃₀ S
  have hsub : meagreOpen A ⊆ closure V := by
    intro x hx
    by_contra hxc
    obtain ⟨U, hU, hxU⟩ := hx
    let W := U ∩ (closure V)ᶜ
    have hw : W ∈ good :=
      ⟨hU.1.inter isClosed_closure.isOpen_compl,
        hU.2.mono (show A ∩ W ⊆ A ∩ U from fun _ h => ⟨h.1, h.2.1⟩)⟩
    have hwdis : ∀ T ∈ S, Disjoint W T := by
      intro T hT
      exact disjoint_left.mpr fun z hz hzT => hz.2 (subset_closure (show z ∈ V from ⟨T,hT,hzT⟩))
    have hins : insert W S ∈ families := by
      refine ⟨insert_subset hw hS.1, ?_⟩
      intro B hB C hC hne
      rcases mem_insert_iff.mp hB with rfl | hB
      · rcases mem_insert_iff.mp hC with rfl | hC
        · exact (hne rfl).elim
        · exact hwdis C hC
      · rcases mem_insert_iff.mp hC with rfl | hC
        · exact (hwdis B hB).symm
        · exact hS.2 hB hC hne
    have hwS : W ∈ S := hmax hins (subset_insert _ _) (mem_insert _ _)
    exact hxc (subset_closure (show x ∈ V from ⟨W, hwS, hxU, hxc⟩))
  choose D ho hd hD using fun U : S => residual_sequence (hS.1 U.2).2
  let E (n : ℕ) := (closure V)ᶜ ∪ ⋃ U : S, ((U : Set X) ∩ D U n)
  have hEo (n : ℕ) : IsOpen (E n) :=
    isClosed_closure.isOpen_compl.union (isOpen_iUnion fun U => (hS.1 U.2).1.inter (ho U n))
  have hEd (n : ℕ) : Dense (E n) := by
    have hV : V ⊆ closure (E n) := by
      rintro x ⟨U, hU, hx⟩
      apply mem_closure_iff.mpr
      intro W hW hxW
      obtain ⟨y, hyWU, hyD⟩ := (hd ⟨U,hU⟩ n).inter_open_nonempty
        (W ∩ U) (hW.inter (hS.1 hU).1) ⟨x,hxW,hx⟩
      exact ⟨y, hyWU.1, Or.inr (mem_iUnion.mpr ⟨⟨U,hU⟩,hyWU.2,hyD⟩)⟩
    intro x
    by_cases hx : x ∈ closure V
    · exact (closure_minimal hV isClosed_closure) hx
    · exact subset_closure (show x ∈ E n from Or.inl hx)
  apply Filter.mem_of_superset (countable_iInter_mem.mpr (fun n =>
    residual_of_dense_open (hEo n) (hEd n)))
  intro x hx hAx
  have hxV := hsub hAx.2
  obtain ⟨U, hxU, _⟩ := mem_iUnion.mp ((mem_iInter.mp hx 0).resolve_left (by simpa using hxV))
  have hxD : x ∈ ⋂ n, D U n := by
    apply mem_iInter.mpr
    intro n
    obtain ⟨W, hxW, hxDn⟩ := mem_iUnion.mp
      ((mem_iInter.mp hx n).resolve_left (by simpa using hxV))
    have hWU : W = U := by
      apply Subtype.ext
      by_contra hne
      exact disjoint_left.mp (hS.2 W.2 U.2 hne) hxW hxU
    simpa only [hWU] using hxDn
  exact hD U hxD ⟨hAx.1, hxU⟩

def categoryOpen (A : Set X) : Set X := (closure (meagreOpen A))ᶜ

lemma categoryOpen_isOpen (A : Set X) : IsOpen (categoryOpen A) :=
  isClosed_closure.isOpen_compl

lemma categoryOpen_subset_closure (A : Set X) : categoryOpen A ⊆ closure A := by
  intro x hx
  by_contra h
  have hs : A ∩ (closure A)ᶜ = ∅ :=
    eq_empty_iff_forall_notMem.mpr (fun y hy => hy.2 (subset_closure hy.1))
  exact hx (subset_closure (subset_meagreOpen isClosed_closure.isOpen_compl
    (hs ▸ IsMeagre.empty) h))

lemma meagre_diff_categoryOpen (A : Set X) : IsMeagre (A \ categoryOpen A) := by
  have h : IsMeagre (closure (meagreOpen A) \ meagreOpen A) := by
    apply IsNowhereDense.isMeagre
    apply (isClosed_closure.sdiff (meagreOpen_isOpen A)).isNowhereDense_iff.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hx' := interior_subset hx
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.mp hx'.1 _ isOpen_interior hx
    exact (interior_subset hy).2 hy'
  apply ((meagre_meagreOpen A).union h).mono
  intro x hx
  by_cases hm : x ∈ meagreOpen A
  · exact Or.inl ⟨hx.1, hm⟩
  · exact Or.inr ⟨not_not.mp hx.2, hm⟩

lemma residual_children {A : Set X} {B : ℕ → Set X} (hAB : A = ⋃ i, B i) :
    (categoryOpen A \ ⋃ i, categoryOpen (B i))ᶜ ∈ residual X := by
  let U := ⋃ i, categoryOpen (B i)
  have ho : IsOpen U := isOpen_iUnion fun _ => categoryOpen_isOpen _
  have hs : categoryOpen A ⊆ closure U := by
    intro x hx
    by_contra hc
    let V := (closure U)ᶜ
    have hm : IsMeagre (A ∩ V) := by
      apply (isMeagre_iUnion fun i => meagre_diff_categoryOpen (B i)).mono
      rintro y ⟨hy, hyV⟩
      rw [hAB] at hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      exact mem_iUnion.mpr ⟨i, hi, fun hi' => hyV (subset_closure (mem_iUnion.mpr ⟨i,hi'⟩))⟩
    exact hx (subset_closure (subset_meagreOpen isClosed_closure.isOpen_compl hm hc))
  apply IsMeagre.mono (t := categoryOpen A \ U) (s := closure U \ U)
    (fun x hx => ⟨hs hx.1, hx.2⟩)
  apply IsNowhereDense.isMeagre
  apply (isClosed_closure.sdiff ho).isNowhereDense_iff.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨y, hy, hyU⟩ := mem_closure_iff.mp (interior_subset hx).1 _ isOpen_interior hx
  exact (interior_subset hy).2 hyU

lemma cylinder_inside {E : Type*} [TopologicalSpace E] [DiscreteTopology E]
    {U : Set (ℕ → E)} (ho : IsOpen U) {x : ℕ → E} (hx : x ∈ U) :
    ∃ n, cylinder x n ⊆ U := by
  obtain ⟨V, ⟨y,n,rfl⟩, hxV, hVU⟩ :=
    (isTopologicalBasis_cylinders (fun _ => E)).exists_subset_of_mem_open hx ho
  exact ⟨n, (mem_cylinder_iff_eq.mp hxV).symm ▸ hVU⟩

/-- Regularize the projections of all witness cylinders. A point that avoids
the exceptional meagre sets and belongs to the root open set has a branch
through the witness cylinders. Closedness certifies that branch. -/
lemma closed_projection_category {C : Set (X × (ℕ → ℕ))} (hc : IsClosed C) :
    ∃ U : Set X, IsOpen U ∧ {x | (∃ y, (x,y) ∈ C) ↔ x ∈ U} ∈ residual X := by
  classical
  let A (n : ℕ) (p : Fin n → ℕ) : Set X :=
    {x | ∃ y : ℕ → ℕ, (x,y) ∈ C ∧ ∀ i : Fin n, y i = p i}
  let W (n : ℕ) (p : Fin n → ℕ) := categoryOpen (A n p)
  have hA (n : ℕ) (p : Fin n → ℕ) :
      A n p = ⋃ k, A (n + 1) (Fin.snoc p k) := by
    ext x
    constructor
    · rintro ⟨y,hy,hp⟩
      refine mem_iUnion.mpr ⟨y n, y,hy, ?_⟩
      exact Fin.lastCases (by simp) (fun i => by simpa using hp i)
    · intro hx
      obtain ⟨k, y,hy,hp⟩ := mem_iUnion.mp hx
      exact ⟨y,hy,fun i => by simpa using hp i.castSucc⟩
  let p₀ : Fin 0 → ℕ := Fin.elim0
  have hroot : A 0 p₀ = {x | ∃ y, (x,y) ∈ C} := by
    ext x
    simp [A]
  refine ⟨W 0 p₀, categoryOpen_isOpen _, ?_⟩
  have hg : (⋂ n, ⋂ p : Fin n → ℕ, (W n p \ ⋃ k, W (n+1) (Fin.snoc p k))ᶜ) ∈ residual X :=
    countable_iInter_mem.mpr fun n =>
      countable_iInter_mem.mpr fun p => residual_children (hA n p)
  filter_upwards [(meagre_diff_categoryOpen (A 0 p₀)), hg] with x hx hxg
  constructor
  · intro hxC
    by_contra hn
    apply hx
    exact ⟨by rw [hroot]; exact hxC, hn⟩
  · intro hxW
    have hnext (n : ℕ) (p : Fin n → ℕ) (hp : x ∈ W n p) :
        ∃ k, x ∈ W (n+1) (Fin.snoc p k) := by
      have hh := mem_iInter.mp (mem_iInter.mp hxg n) p
      by_contra h
      exact hh ⟨hp, fun hmem => h (mem_iUnion.mp hmem)⟩
    choose k hk using hnext
    let q : ∀ n, {p : Fin n → ℕ // x ∈ W n p} :=
      Nat.rec ⟨p₀,hxW⟩ fun n p => ⟨Fin.snoc p.1 (k n p.1 p.2), hk n p.1 p.2⟩
    let y (n : ℕ) := k n (q n).1 (q n).2
    have hq (n : ℕ) (i : Fin n) : y i = (q n).1 i := by
      induction n with
      | zero => exact Fin.elim0 i
      | succ n ih =>
        refine Fin.lastCases ?_ (fun j => ?_) i
        · change y n = @Fin.snoc n (fun _ => ℕ) (q n).1 (y n) (Fin.last n)
          rw [Fin.snoc_last]
        · change y j = @Fin.snoc n (fun _ => ℕ) (q n).1 (y n) j.castSucc
          rw [Fin.snoc_castSucc]
          exact ih j
    refine ⟨y, hc.closure_eq ▸ mem_closure_iff.mpr ?_⟩
    intro O hO hxy
    obtain ⟨U,V,hu,hv,hxu,hyv,hUV⟩ := isOpen_prod_iff.mp hO x y hxy
    obtain ⟨n, hn⟩ := cylinder_inside hv hyv
    obtain ⟨x',hx'U,z,hxz,hz⟩ := mem_closure_iff.mp
      (categoryOpen_subset_closure _ (q n).2) U hu hxu
    have hzV : z ∈ V := hn (fun i hi => (hz ⟨i,hi⟩).trans (hq n ⟨i,hi⟩).symm)
    exact ⟨(x',z), hUV ⟨hx'U,hzV⟩, hxz⟩

end Category


section Reflection

local instance : TopologicalSpace OmegaOne := ⊥
local instance : DiscreteTopology OmegaOne := discreteTopology_bot _
lemma omega_nonempty : Nonempty OmegaOne := by
  rw [← not_isEmpty_iff, Ordinal.isEmpty_toType_iff]
  exact (Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one).ne'

lemma omega_noMax : NoMaxOrder OmegaOne := by
  apply Ordinal.isSuccPrelimit_type_lt_iff.mp
  rw [show typeLT OmegaOne = ω₁ from Ordinal.type_toType _]
  exact (Cardinal.isSuccLimit_omega 1).isSuccPrelimit

lemma omega_cof : Order.cof OmegaOne = ℵ₁ := by
  change Order.cof (ω₁ : Ordinal.{0}).ToType = _
  rw [Ordinal.cof_toType, Cardinal.cof_omega_one]

lemma countable_initial (a : OmegaOne) : Countable (Iio a) := by
  apply Cardinal.mk_le_aleph0_iff.mp
  apply Cardinal.lt_aleph_one_iff.mp
  have hcard : #(OmegaOne) = ℵ₁ := by
    simp [OmegaOne, ← Cardinal.ord_aleph]
  rw [← hcard]
  apply Cardinal.mk_Iio_lt a
  rw [hcard, Cardinal.ord_aleph]
  exact (Ordinal.type_toType _).symm

lemma countable_bounded {S : Set OmegaOne} (h : S.Countable) : BddAbove S := by
  refine BddAbove.of_not_isCofinal (fun hc => ?_)
  have hle := (Order.cof_le hc).trans (Cardinal.le_aleph0_iff_set_countable.mpr h)
  rw [omega_cof] at hle
  exact Cardinal.aleph0_lt_aleph_one.not_ge hle

lemma finite_below_lub {S : Set OmegaOne} {a : OmegaOne} (hne : S.Nonempty)
    (h : IsLUB S a) {m : ℕ} (p : Fin m → OmegaOne) (hp : ∀ i, p i < a) :
    ∃ b ∈ S, ∀ i, p i < b := by
  classical
  rcases isEmpty_or_nonempty (Fin m) with he | hn
  · obtain ⟨b,hb⟩ := hne
    exact ⟨b,hb,fun i => isEmptyElim i⟩
  · obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
    obtain ⟨b,hb,hib⟩ := (lt_isLUB_iff h).mp (hp i)
    exact ⟨b,hb,fun j => (hi j (Finset.mem_univ j)).trans_lt hib⟩

/-- Countable initial segments that are closed under the chosen extensions
form a club. To find one above a given bound, iterate countable bounds. -/
lemma closure_club
    (l : ∀ (_n m : ℕ), (Fin m → OmegaOne) → ℕ)
    (g : ∀ n m (p : Fin m → OmegaOne), Fin (l n m p) → OmegaOne)
    {k : ℕ} (p₀ : Fin k → OmegaOne) (b₀ : OmegaOne) :
    IsClub {a | b₀ < a ∧ (∀ i, p₀ i < a) ∧
      ∀ n m (p : Fin m → OmegaOne), (∀ i, p i < a) → ∀ j, g n m p j < a} := by
  classical
  letI : Nonempty OmegaOne := omega_nonempty
  letI : OrderBot OmegaOne := WellFoundedLT.toOrderBot _
  letI : ConditionallyCompleteLinearOrderBot OmegaOne :=
    WellFoundedLT.conditionallyCompleteLinearOrderBot _
  letI : NoMaxOrder OmegaOne := omega_noMax
  refine ⟨?_, ?_⟩
  · intro S hS hne _ a ha
    have base : b₀ < a := by
      obtain ⟨b,hb⟩ := hne
      exact (hS hb).1.trans_le (ha.1 hb)
    refine ⟨base, ?_, ?_⟩
    · intro i
      obtain ⟨b,hb⟩ := hne
      exact ((hS hb).2.1 i).trans_le (ha.1 hb)
    · intro n m p hp j
      obtain ⟨b,hb,hpb⟩ := finite_below_lub hne ha p hp
      exact ((hS hb).2.2 n m p hpb j).trans_le (ha.1 hb)
  · intro a
    let outputs (b : OmegaOne) :=
      {v | ∃ (n m : ℕ) (p : Fin m → Iio b) (j : Fin (l n m (fun i => p i))), v = g n m (fun i => p i) j}
    have hout (b : OmegaOne) : (outputs b).Countable := by
      letI : Countable (Iio b) := countable_initial b
      let T := Σ n : ℕ, Σ m : ℕ, Σ p : (Fin m → Iio b), Fin (l n m (fun i => p i))
      let f : T → OmegaOne := fun t => g t.1 t.2.1 (fun i => t.2.2.1 i) t.2.2.2
      apply (countable_range f).mono
      rintro v ⟨n,m,p,j,rfl⟩
      exact ⟨⟨n,m,p,j⟩,rfl⟩
    have hstep (b : OmegaOne) : ∃ c, b < c ∧ ∀ v ∈ outputs b, v < c := by
      obtain ⟨u,hu⟩ := countable_bounded (hout b)
      obtain ⟨c,hc⟩ := exists_gt (max b u)
      exact ⟨c, (le_max_left ..).trans_lt hc, fun v hv => (hu hv).trans_lt
        ((le_max_right ..).trans_lt hc)⟩
    choose step hstep_lt hstep_out using hstep
    let b : ℕ → OmegaOne := fun n => step^[n] (max a (max b₀ (sSup (range p₀))))
    have hb_succ (n : ℕ) : b (n+1) = step (b n) := by
      simp only [b, iterate_succ', comp_apply]
    let d := sSup (range b)
    have hBd := countable_bounded (countable_range b)
    have hd : IsLUB (range b) d := isLUB_csSup (range_nonempty _) hBd
    have hdb (n : ℕ) : b n ≤ d := hd.1 (mem_range_self n)
    have hstart : max a (max b₀ (sSup (range p₀))) < d := by
      calc
        _ = b 0 := rfl
        _ < b 1 := by rw [hb_succ]; exact hstep_lt _
        _ ≤ d := hdb 1
    refine ⟨d, ⟨(le_max_left b₀ _).trans_lt ((le_max_right a _).trans_lt hstart), ?_, ?_⟩,
      (le_max_left a _).trans hstart.le⟩
    · intro i
      have hi : p₀ i ≤ sSup (range p₀) :=
        le_csSup (countable_bounded (countable_range p₀)) (mem_range_self i)
      exact hi.trans_lt ((le_max_right b₀ _).trans_lt ((le_max_right a _).trans_lt hstart))
    · intro n m p hp j
      obtain ⟨v, ⟨i,rfl⟩, hi⟩ := finite_below_lub (range_nonempty _) hd p hp
      apply lt_of_lt_of_le ?_ (hdb (i+1))
      rw [hb_succ]
      exact hstep_out _ _ ⟨n,m,(fun t => ⟨p t, hi t⟩),j,rfl⟩

def cell {E : Type*} {m : ℕ} (p : Fin m → E) : Set (ℕ → E) :=
  {x | ∀ i : Fin m, x i = p i}

lemma cell_prefix {E : Type*} (x : ℕ → E) (m : ℕ) :
    cell (fun i : Fin m => x i) = cylinder x m := by
  ext y
  exact ⟨fun h i hi => h ⟨i,hi⟩, fun h i => h i i.isLt⟩

lemma cell_open {E : Type*} [TopologicalSpace E] [DiscreteTopology E]
    {m : ℕ} (p : Fin m → E) : IsOpen (cell p) := by
  classical
  by_cases he : (cell p).Nonempty
  · obtain ⟨x,hx⟩ := he
    have heq : (fun i : Fin m => x i) = p := funext hx
    rw [← heq, cell_prefix]
    exact isOpen_cylinder (fun _ => E) x m
  · rw [Set.not_nonempty_iff_eq_empty.mp he]
    exact isOpen_empty

lemma cell_nonempty {E : Type*} (b : E) {m : ℕ} (p : Fin m → E) :
    (cell p).Nonempty := by
  refine ⟨fun i => if hi : i < m then p ⟨i,hi⟩ else b, ?_⟩
  intro i
  exact dif_pos i.isLt

/-- Each initial segment in the club inherits density of every open set in
the sequence. Use Baire category there to find a surjective enumeration. -/
lemma club_enumeration (D : ℕ → Set (ℕ → OmegaOne))
    (ho : ∀ n, IsOpen (D n)) (hd : ∀ n, Dense (D n))
    {k : ℕ} (p₀ : Fin k → OmegaOne) (b₀ : OmegaOne) :
    clubLarge {a | ∃ x : ℕ → Iio a, Surjective x ∧
      (fun i => (x i).val) ∈ cell p₀ ∧ (fun i => (x i).val) ∈ ⋂ n, D n} := by
  classical
  have extend (n m : ℕ) (p : Fin m → OmegaOne) :
      ∃ q : Σ l : ℕ, (Fin l → OmegaOne), ∃ h : m ≤ q.1,
        (∀ i : Fin m, q.2 ⟨i, i.isLt.trans_le h⟩ = p i) ∧
        cell q.2 ⊆ D n := by
    obtain ⟨x,hxp,hxD⟩ := (hd n).inter_open_nonempty _ (cell_open p) (cell_nonempty b₀ p)
    obtain ⟨l,hl⟩ := cylinder_inside (ho n) hxD
    refine ⟨⟨max m l,fun i => x i⟩, le_max_left .., ?_, ?_⟩
    · exact hxp
    · rw [cell_prefix]
      exact (cylinder_anti x (le_max_right ..)).trans hl
  choose extn hl hpres hsub using extend
  let T : Set OmegaOne := {a | b₀ < a ∧ (∀ i, p₀ i < a) ∧
    ∀ n m (p : Fin m → OmegaOne), (∀ i, p i < a) → ∀ j, (extn n m p).2 j < a}
  have hT : IsClub T :=
    closure_club (fun n m p => (extn n m p).1) (fun n m p => (extn n m p).2) p₀ b₀
  refine ⟨T, ?_, hT⟩
  intro a ha
  letI : Countable (Iio a) := countable_initial a
  letI : MetricSpace (ℕ → Iio a) := PiNat.metricSpace (E := fun _ => Iio a)
  letI : CompleteSpace (ℕ → Iio a) := PiNat.completeSpace (E := fun _ => Iio a)
  let b : Iio a := ⟨b₀,ha.1⟩
  let v : (ℕ → Iio a) → (ℕ → OmegaOne) := fun x i => (x i).val
  have hv : Continuous v :=
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  have hh (n : ℕ) : Dense (v ⁻¹' D n) := by
    refine dense_iff_inter_open.mpr (fun U hU ⟨x,hx⟩ => ?_)
    obtain ⟨m,hm⟩ := cylinder_inside hU hx
    let p : Fin m → OmegaOne := fun i => v x i
    let q := extn n m p
    let q' : Fin q.1 → Iio a := fun j => ⟨q.2 j, ha.2.2 n m p (fun i => (x i).2) j⟩
    obtain ⟨y,hy⟩ := cell_nonempty b q'
    have hyv : v y ∈ cell q.2 := fun j => congrArg Subtype.val (hy j)
    refine ⟨y, hm ?_, hsub n m p hyv⟩
    intro i hi
    apply Subtype.ext
    exact (hyv ⟨i,hi.trans_le (hl n m p)⟩).trans (hpres n m p ⟨i,hi⟩)
  let Hits (u : Iio a) : Set (ℕ → Iio a) := ⋃ i, {x | x i = u}
  have hHo (u : Iio a) : IsOpen (Hits u) := by
    apply isOpen_iUnion
    intro i
    have hi : Continuous (fun x : ℕ → Iio a => x i) := continuous_apply i
    exact (isOpen_discrete ({u} : Set (Iio a))).preimage hi
  have hHd (u : Iio a) : Dense (Hits u) := by
    refine dense_iff_inter_open.mpr (fun U hU ⟨x,hx⟩ => ?_)
    obtain ⟨m,hm⟩ := cylinder_inside hU hx
    exact ⟨update x m u, hm (update_mem_cylinder x m u), mem_iUnion.mpr ⟨m,by simp⟩⟩
  have hR : ((⋂ n, v ⁻¹' D n) ∩ ⋂ u, Hits u) ∈ residual (ℕ → Iio a) :=
    inter_mem (countable_iInter_mem.mpr fun n => residual_of_dense_open ((ho n).preimage hv) (hh n))
      (countable_iInter_mem.mpr fun u => residual_of_dense_open (hHo u) (hHd u))
  let p' : Fin k → Iio a := fun i => ⟨p₀ i, ha.2.1 i⟩
  obtain ⟨x,hxp,hxR⟩ := (dense_of_mem_residual hR).inter_open_nonempty _ (cell_open p')
    (cell_nonempty b p')
  refine ⟨x, ?_, (fun i => congrArg Subtype.val (hxp i)),
    mem_iInter.mpr fun n => mem_iInter.mp hxR.1 n⟩
  intro u
  obtain ⟨i, hi⟩ := mem_iUnion.mp (show x ∈ Hits u from mem_iInter.mp hxR.2 u)
  exact ⟨i, hi⟩

noncomputable def comparison (x : ℕ → OmegaOne) : Code :=
  fun ij => decide (x ij.1 < x ij.2)

lemma continuous_comparison : Continuous comparison := by
  refine continuous_pi fun ij => ?_
  let f : OmegaOne × OmegaOne → Bool := fun p => decide (p.1 < p.2)
  have hf : Continuous f := continuous_of_discreteTopology
  have hg : Continuous (fun x : ℕ → OmegaOne => (x ij.1, x ij.2)) :=
    (continuous_apply ij.1).prodMk (continuous_apply ij.2)
  exact hf.comp hg

lemma comparison_mem {A : Set OmegaOne} {a : OmegaOne}
    {x : ℕ → Iio a} (hx : Surjective x) :
    comparison (fun i => (x i).val) ∈ codeSet A ↔ a ∈ A := by
  classical
  constructor
  · rintro ⟨b,hb,e,he,hcorr⟩
    have hc (i j : ℕ) : x i < x j ↔ e i < e j := by
      simpa [comparison] using hcorr i j
    choose r hr using hx
    let f (u : Iio a) := e (r u)
    have hf (u v : Iio a) : u < v ↔ f u < f v := by
      simpa [f,hr] using hc (r u) (r v)
    have hfx (i : ℕ) : f (x i) = e i := by
      apply le_antisymm
      · rw [← not_lt]
        exact fun h => (lt_irrefl _ : ¬ x i < x i) (by simpa [f,hr] using (hc i (r (x i))).mpr h)
      · rw [← not_lt]
        exact fun h => (lt_irrefl _ : ¬ x i < x i) (by simpa [f,hr] using (hc (r (x i)) i).mpr h)
    have hfs : Surjective f := by
      intro y
      obtain ⟨i,rfl⟩ := he y
      exact ⟨x i,hfx i⟩
    let E := OrderEmbedding.ofStrictMono f (fun _ _ h => (hf _ _).mp h)
    have htype := (OrderIso.ofSurjective E hfs).ordinalType_congr
    have hab : a = b := (Ordinal.typein (α := OmegaOne) LT.lt).injective (by simpa using htype)
    exact hab.symm ▸ hb
  · intro ha
    exact ⟨a,ha,x,hx,fun i j => by simp [comparison]⟩

lemma club_dichotomy (A : Set OmegaOne) (h : AnalyticSet (codeSet A)ᶜ) :
    clubLarge A ∨ clubLarge Aᶜ := by
  classical
  have hU : ∃ U : Set (ℕ → OmegaOne), IsOpen U ∧
      {x | comparison x ∈ (codeSet A)ᶜ ↔ x ∈ U} ∈ residual (ℕ → OmegaOne) := by
    rw [AnalyticSet] at h
    rcases h with he | ⟨f,hf,hr⟩
    · exact ⟨∅,isOpen_empty,by simp [he]⟩
    · let C : Set ((ℕ → OmegaOne) × (ℕ → ℕ)) := {p | comparison p.1 = f p.2}
      have hC : IsClosed C :=
        isClosed_eq (continuous_comparison.comp continuous_fst) (hf.comp continuous_snd)
      obtain ⟨U,ho,hU⟩ := closed_projection_category hC
      refine ⟨U,ho, ?_⟩
      rw [← hr]
      simpa only [C, mem_ofPred_eq, mem_range, eq_comm] using hU
  obtain ⟨U,ho,hU⟩ := hU
  obtain ⟨D,hDo,hDd,hD⟩ := residual_sequence hU
  let b₀ : OmegaOne := Classical.choice omega_nonempty
  rcases U.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · left
    obtain ⟨C,hC,hClub⟩ := club_enumeration D hDo hDd (Fin.elim0 : Fin 0 → OmegaOne) b₀
    refine ⟨C, ?_,hClub⟩
    intro a ha
    obtain ⟨y,hy,_,hyD⟩ := hC ha
    exact comparison_mem hy |>.mp (by simpa using hD hyD)
  · right
    obtain ⟨k,hk⟩ := cylinder_inside ho hx
    obtain ⟨C,hC,hClub⟩ := club_enumeration D hDo hDd (fun i : Fin k => x i) b₀
    refine ⟨C, ?_,hClub⟩
    intro a ha
    obtain ⟨y,hy,hyp,hyD⟩ := hC ha
    rw [cell_prefix] at hyp
    exact fun hya => (hD hyD).mpr (hk hyp) (comparison_mem hy |>.mpr hya)

end Reflection

lemma club_countable_inter (S : Set (Set OmegaOne)) (hS : S.Countable)
    (h : S ⊆ {A | clubLarge A}) : clubLarge (⋂₀ S) := by
  classical
  choose C hC hClub using fun A : S => h A.2
  refine ⟨⋂ A : S, C A, ?_, ?_⟩
  · intro x hx
    exact mem_sInter.mpr (fun A hA => hC ⟨A,hA⟩ (mem_iInter.mp hx ⟨A,hA⟩))
  · letI : Countable S := hS
    exact IsClub.iInter_of_countable (by rw [omega_cof]; exact aleph0_lt_aleph_one.ne') hClub

end OMA.P_mo_510194

open OMA.P_mo_510194

theorem OMA.solution : type_of% @OMA.S_mo_510194.main := by
  intro h
  let F := Filter.ofCountableInter {A | clubLarge A} club_countable_inter
    (fun _ _ ⟨C,hC,hClub⟩ hsub => ⟨C,hC.trans hsub,hClub⟩)
  have hF (A : Set OmegaOne) : A ∈ F ↔ clubLarge A := Iff.rfl
  refine ⟨F,hF, ?_, inferInstance, ?_, fun A => (club_dichotomy A (h A)).imp (hF A).mpr (hF Aᶜ).mpr⟩
  · refine Filter.neBot_iff.mpr (fun hbot => ?_)
    obtain ⟨C,hC,hClub⟩ := (hF ∅).mp (Filter.empty_mem_iff_bot.mpr hbot)
    letI : Nonempty OmegaOne := omega_nonempty
    exact hClub.nonempty.ne_empty (subset_empty_iff.mp hC)
  · intro a hA
    obtain ⟨C,hC,hClub⟩ := (hF _).mp hA
    letI : NoMaxOrder OmegaOne := omega_noMax
    obtain ⟨b,hab⟩ := exists_gt a
    obtain ⟨c,hc,hbc⟩ := hClub.isCofinal b
    have : c = a := by simpa using hC hc
    exact (hab.trans_le hbc).ne this.symm

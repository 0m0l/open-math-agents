import OMAStatements.S_mo_303901
import Mathlib.Combinatorics.Hindman

namespace OMA.X_mo_303901

open Set Filter Cardinal
open OMA.S_mo_303901
open scoped Cardinal Topology

universe u

variable {X : Type u} [SemilatticeInf X]

/-- Refine a large set to those elements whose meet-preimage is also large. -/
noncomputable def starred (p : Ultrafilter X) (A : Set X) : Set X :=
  A ∩ {a | {b | a ⊓ b ∈ A} ∈ p}

lemma starred_mem {p : Ultrafilter X}
    (hp : ∀ A : Set X, A ∈ p ↔ {a | {b | a ⊓ b ∈ A} ∈ p} ∈ p)
    {A : Set X} (hA : A ∈ p) : starred p A ∈ p :=
  inter_mem hA ((hp A).mp hA)

lemma preimage_starred_mem {p : Ultrafilter X}
    (hp : ∀ A : Set X, A ∈ p ↔ {a | {b | a ⊓ b ∈ A} ∈ p} ∈ p)
    {A : Set X} {a : X} (ha : a ∈ starred p A) :
    (fun x => a ⊓ x) ⁻¹' starred p A ∈ p := by
  have h₁ : {x | a ⊓ x ∈ A} ∈ p := ha.2
  refine inter_mem h₁ (mem_of_superset ((hp _).mp h₁) ?_)
  intro b hb
  change {x | a ⊓ b ⊓ x ∈ A} ∈ p
  change {x | a ⊓ (b ⊓ x) ∈ A} ∈ p at hb
  simpa only [inf_assoc] using hb

def segment (x : ℕ → X) (m : ℕ) : ℕ → X
  | 0 => x m
  | n + 1 => x m ⊓ segment x (m + 1) n

lemma segment_antitone (x : ℕ → X) (m : ℕ) : Antitone (segment x m) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n generalizing m with
  | zero => exact inf_le_left
  | succ n ih => exact inf_le_inf_left _ (ih _)

lemma segment_mem_infClosed {A : Set X} (hA : InfClosed A) {x : ℕ → X}
    (hx : ∀ n, x n ∈ A) (m n : ℕ) : segment x m n ∈ A := by
  induction n generalizing m with
  | zero => exact hx m
  | succ n ih => exact hA (hx m) (ih _)

lemma cardinal_infClosure (S : Set X) : #(infClosure S) ≤ max ℵ₀ #S := by
  classical
  have hfin : #(Finset S) ≤ max ℵ₀ #S :=
    (mk_le_of_surjective List.toFinset_surjective).trans (mk_list_le_max S)
  let f : {t : Finset S // t.Nonempty} → infClosure S := fun t =>
    ⟨t.val.inf' t.property Subtype.val,
      finsetInf'_mem_infClosure t.property fun i _ => i.property⟩
  refine (mk_le_of_surjective (f := f) ?_).trans ((mk_subtype_le _).trans hfin)
  rintro ⟨_, ⟨t, ht, hts, rfl⟩⟩
  let t' := t.subtype (· ∈ S)
  have hval : t'.map (Function.Embedding.subtype (· ∈ S)) = t := by
    ext a
    simp [t']
    exact fun ha => hts ha
  have hne : t'.Nonempty := by
    exact Finset.map_nonempty.mp (hval.symm ▸ ht)
  refine ⟨⟨t', hne⟩, Subtype.ext ?_⟩
  change t'.inf' hne Subtype.val = t.inf' ht id
  calc
    _ = (t'.map (Function.Embedding.subtype (· ∈ S))).inf' hne.map id :=
      (Finset.inf'_map id hne.map).symm
    _ = _ := Finset.inf'_congr _ hval (fun _ _ => rfl)

lemma cardinal_union_le {α : Type u} {A B : Set α} {κ : Cardinal.{u}}
    (hk : ℵ₀ ≤ κ) (hA : #A ≤ κ) (hB : #B ≤ κ) : #(A ∪ B : Set α) ≤ κ :=
  (mk_union_le A B).trans ((add_le_add hA hB).trans_eq (add_eq_self hk))

lemma cardinal_iUnion_le {I Y : Type u} {A : I → Set Y} {κ : Cardinal.{u}}
    (hk : ℵ₀ ≤ κ) (hI : #I ≤ κ) (hA : ∀ i, #(A i) ≤ κ) : #(⋃ i, A i) ≤ κ :=
  (mk_iUnion_le A).trans ((mul_le_mul' hI (ciSup_le' hA)).trans_eq (mul_eq_self hk))

def initialPart {Y I : Type u} [Preorder I] {S : Set Y} (e : S ↪ I) (i : I) : Set Y :=
  Subtype.val '' (e ⁻¹' Iic i)

lemma cardinal_prefix {Y I : Type u} [Preorder I] {S : Set Y} (e : S ↪ I) (i : I) :
    #(initialPart e i) ≤ #(Iic i) := by
  classical
  have h₁ : #(initialPart e i) ≤ #(e ⁻¹' Iic i) := mk_image_le
  exact h₁.trans (mk_preimage_of_injective _ _ e.injective)

def finiteMeets {I : Type u} [LE I] (b : I → X) (i : I) : Set X :=
  {x | ∃ s : Finset I, ∃ hs : s.Nonempty, (∀ j ∈ s, i ≤ j) ∧ s.inf' hs b = x}

lemma finiteMeets_infClosed {I : Type u} [LE I] (b : I → X) (i : I) :
    InfClosed (finiteMeets b i) := by
  classical
  rintro _ ⟨t, ht, ht', rfl⟩ _ ⟨s, hs, hs', rfl⟩
  refine ⟨t ∪ s, ht.mono Finset.subset_union_left, ?_, Finset.inf'_union ht hs _⟩
  intro j hj
  exact (Finset.mem_union.mp hj).elim (ht' j) (hs' j)

lemma finiteMeets_antitone {I : Type u} [Preorder I] (b : I → X) :
    Antitone (finiteMeets b) := by
  rintro i j hij _ ⟨s, hs, hs', rfl⟩
  exact ⟨s, hs, fun k hk => hij.trans (hs' k hk), rfl⟩

lemma finiteMeets_nonempty {I : Type u} [Preorder I] (b : I → X) (i : I) :
    (finiteMeets b i).Nonempty := by
  classical
  exact ⟨b i, {i}, Finset.singleton_nonempty _, by simp, Finset.inf'_singleton b⟩

lemma finiteMeets_extend {I : Type u} [LinearOrder I] {b : I → X} {i : I} {F : I → Set X}
    {g : X → X} (hg : ∀ x y, g (x ⊓ y) = x ⊓ g y)
    (h₁ : ∀ j, i ≤ j → g (b j) ∈ F j)
    (h₂ : ∀ j, i ≤ j → ∀ k, k < j → ∀ x ∈ F k, b j ⊓ x ∈ F j) :
    ∀ x ∈ finiteMeets b i, ∃ j, i ≤ j ∧ g x ∈ F j := by
  classical
  rintro x ⟨s, hs, hi, rfl⟩
  suffices h : ∀ (s : Finset I) (hs : s.Nonempty), (∀ j ∈ s, i ≤ j) →
      g (s.inf' hs b) ∈ F (s.max' hs) from
    ⟨s.max' hs, hi _ (s.max'_mem hs), h s hs hi⟩
  intro t
  induction t using Finset.induction_on_max with
  | empty => simp
  | insert j t hj ih =>
    intro hne ht
    have hij : i ≤ j := ht _ (Finset.mem_insert_self _ _)
    rcases t.eq_empty_or_nonempty with rfl | htn
    · simpa using h₁ j hij
    have hmax : (insert j t).max' hne = j := by
      apply le_antisymm
      · exact Finset.max'_le _ _ _ fun k hk => (Finset.mem_insert.mp hk).elim
          (fun h => h.le) (fun hk => (hj k hk).le)
      · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
    rw [hmax, Finset.inf'_insert htn, hg]
    exact h₂ j hij _ (hj _ (t.max'_mem htn)) _
      (ih htn (fun k hk => ht _ (Finset.mem_insert_of_mem hk)))

variable [TopologicalSpace X]

lemma closure_infClosed (hc : ∀ a : X, Continuous (fun x => a ⊓ x))
    {A : Set X} (hA : InfClosed A) : InfClosed (closure A) := by
  intro a ha b hb
  have h₁ : ∀ t ∈ A, t ⊓ b ∈ closure A := fun t ht =>
    (isClosed_closure.preimage (hc t)).closure_subset_iff.mpr
      (fun _ hs => subset_closure (hA ht hs)) hb
  have h₂ : ∀ t ∈ A, b ⊓ t ∈ closure A := fun t ht => inf_comm t b ▸ h₁ t ht
  exact inf_comm b a ▸ ((isClosed_closure.preimage (hc b)).closure_subset_iff.mpr h₂ ha)

/-- Successive choices yield a point in the closure of every prescribed large set
restricted to a subsemilattice containing the choices. -/
lemma sequence_approximation (hX : IsCompleteTopologizedSemilattice X)
    (p : Ultrafilter X)
    (hp : ∀ A : Set X, A ∈ p ↔ {a | {b | a ⊓ b ∈ A} ∈ p} ∈ p)
    (V : ℕ → Set X) (hV : ∀ n, V n ∈ p) :
    ∃ x : ℕ → X, ∃ b, ∀ D : Set X, InfClosed D → (∀ n, x n ∈ D) →
      ∀ n, b ∈ closure (V n ∩ D) := by
  classical
  let pick : {A : Set X // A ∈ p} → X := fun A =>
    (Ultrafilter.nonempty_of_mem (starred_mem hp A.property)).choose
  have hpick (A : {A : Set X // A ∈ p}) : pick A ∈ starred p A :=
    (Ultrafilter.nonempty_of_mem (starred_mem hp A.property)).choose_spec
  let next (A : {A : Set X // A ∈ p}) (n : ℕ) : {A : Set X // A ∈ p} :=
    ⟨(A.val ∩ {y | pick A ⊓ y ∈ A.val}) ∩ V n,
      inter_mem (inter_mem A.property (hpick A).2) (hV n)⟩
  let T : ℕ → {A : Set X // A ∈ p} := fun n =>
    Nat.rec ⟨V 0, hV 0⟩ (fun n A => next A (n+1)) n
  let x : ℕ → X := fun n => pick (T n)
  have hTV (n : ℕ) : (T n).val ⊆ V n := by
    cases n with
    | zero => exact fun _ h => h
    | succ n => exact fun _ h => h.2
  have hTanti : Antitone (fun n => (T n).val) :=
    antitone_nat_of_succ_le fun _ _ h => h.1.1
  have hseg (m k : ℕ) : segment x m k ∈ (T m).val := by
    induction k generalizing m with
    | zero => exact (hpick (T m)).1
    | succ k ih => exact (ih (m+1)).1.2
  have hChain (m : ℕ) : IsChain (· ≤ ·) (range (segment x m)) :=
    (segment_antitone x m).isChain_range
  choose c hc hcc using fun m =>
    (hX (range (segment x m)) (range_nonempty _) (hChain m)).1
  have hcmono : Monotone c := by
    apply monotone_nat_of_le_succ
    intro m
    apply (hc (m+1)).2
    rintro _ ⟨k, rfl⟩
    exact ((hc m).1 (mem_range_self (k+1))).trans inf_le_right
  obtain ⟨b, hb, _⟩ := (hX (range c) (range_nonempty _) hcmono.isChain_range).2
  refine ⟨x, b, fun D hD hx n => ?_⟩
  have htail (m : ℕ) (hm : n ≤ m) : c m ∈ closure (V n ∩ D) :=
    closure_mono (by
      rintro _ ⟨k, rfl⟩
      exact ⟨hTV n (hTanti hm (hseg m k)), segment_mem_infClosed hD hx m k⟩) (hcc m)
  obtain ⟨b', hb', hbb'⟩ := (hX (range fun k => c (n+k)) (range_nonempty _)
    (show Monotone (fun k => c (n+k)) from fun _ _ hij => hcmono (Nat.add_le_add_left hij n)).isChain_range).2
  have heq : b = b' := by
    apply le_antisymm
    · apply hb.2
      rintro _ ⟨k, rfl⟩
      exact (hcmono (Nat.le_add_left k n)).trans (hb'.1 (mem_range_self k))
    · apply hb'.2
      rintro _ ⟨k, rfl⟩
      exact hb.1 (mem_range_self (n+k))
  rw [heq]
  apply closure_minimal _ isClosed_closure hbb'
  rintro _ ⟨k, rfl⟩
  exact htail _ (Nat.le_add_right n k)

structure Approximation (p : Ultrafilter X) (A : Set (Set X)) (R : Set X) (κ : Cardinal.{u}) where
  support : Set X
  infClosed : InfClosed support
  included : R ⊆ support
  small : #support ≤ κ
  point : X
  approximates : ∀ C ∈ A, point ∈ closure (starred p C ∩ support)
  shifts : ∀ C ∈ A, ∀ r ∈ R, r ∈ starred p C → r ⊓ point ∈ closure (starred p C ∩ support)

lemma countable_approximation (hX : IsCompleteTopologizedSemilattice X)
    (hc : ∀ a : X, Continuous (fun x => a ⊓ x)) (p : Ultrafilter X)
    (hp : ∀ A : Set X, A ∈ p ↔ {a | {b | a ⊓ b ∈ A} ∈ p} ∈ p)
    (A : Set (Set X)) (R : Set X) (hA : A.Countable) (hR : R.Countable)
    (hmem : ∀ C ∈ A, C ∈ p) : Nonempty (Approximation p A R ℵ₀) := by
  classical
  let G : {cr : A × R // cr.2.val ∈ starred p cr.1.val} → Set X := fun cr =>
    (fun x => cr.val.2.val ⊓ x) ⁻¹' starred p cr.val.1.val
  let B : Set (Set X) := insert Set.univ (starred p '' A ∪ range G)
  have : Countable A := hA.to_subtype
  have : Countable R := hR.to_subtype
  have hB : B.Countable := ((hA.image (starred p)).union (countable_range G)).insert _
  obtain ⟨V, hV⟩ := hB.exists_eq_range (⟨Set.univ, mem_insert _ _⟩ : B.Nonempty)
  have hVp : ∀ n, V n ∈ p := by
    intro n
    have hn : V n ∈ B := hV ▸ mem_range_self n
    rcases hn with (h | ⟨C, hC, h⟩ | ⟨cr, h⟩)
    · rw [h]; exact univ_mem
    · rw [← h]; exact starred_mem hp (hmem C hC)
    · rw [← h]; exact preimage_starred_mem hp cr.property
  obtain ⟨x, b, hb⟩ := sequence_approximation hX p hp V hVp
  let D := infClosure (R ∪ range x)
  have hD : InfClosed D := infClosed_infClosure
  have hsub : R ∪ range x ⊆ D := subset_infClosure
  have hbound : #D ≤ ℵ₀ := (cardinal_infClosure _).trans
    (max_le le_rfl (cardinal_union_le le_rfl hR.le_aleph0 (countable_range x).le_aleph0))
  have hAt (E : Set X) (hE : E ∈ B) : b ∈ closure (E ∩ D) := by
    obtain ⟨n, rfl⟩ := (hV ▸ hE : E ∈ range V)
    exact hb D hD (fun n => hsub (Or.inr (mem_range_self n))) n
  refine ⟨⟨D, hD, subset_union_left.trans hsub, hbound, b, ?_, ?_⟩⟩
  · exact fun C hC => hAt _ (mem_insert_of_mem _ (Or.inl (mem_image_of_mem _ hC)))
  · intro C hC r hr hrs
    have hE : (fun y => r ⊓ y) ⁻¹' starred p C ∈ B :=
      mem_insert_of_mem _ (Or.inr ⟨⟨(⟨C, hC⟩, ⟨r, hr⟩), hrs⟩, rfl⟩)
    refine (isClosed_closure.preimage (hc r)).closure_subset_iff.mpr ?_ (hAt _ hE)
    intro y hy
    exact subset_closure ⟨hy.1, hD (hsub (Or.inl hr)) hy.2⟩

lemma closed_semilattice_min (hX : IsCompleteTopologizedSemilattice X)
    {A : Set X} (hclose : IsClosed A) (hA : InfClosed A) (hNe : A.Nonempty) :
    ∃ a, IsLeast A a := by
  let : Nonempty A := hNe.to_subtype
  obtain ⟨m, hm⟩ := @zorn_le_nonempty (OrderDual A) _ _ (by
    intro B hB hBn
    let C : Set X := (fun b : OrderDual A => (OrderDual.ofDual b).val) '' B
    have hC : IsChain (· ≤ ·) C := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      exact (hB ha hb (fun e => hab (congrArg Subtype.val e))).symm
    obtain ⟨a, ha, haC⟩ := (hX C (hBn.image _) hC).1
    have haA : a ∈ A := closure_minimal (s := C) (by rintro _ ⟨b, _, rfl⟩; exact b.property) hclose haC
    exact ⟨OrderDual.toDual (⟨a, haA⟩ : A), fun b hb => ha.1 (mem_image_of_mem _ hb)⟩)
  let a : A := OrderDual.ofDual m
  refine ⟨a, a.property, fun x hx => ?_⟩
  have h : IsMin a := hm
  have heq : (⟨a.val ⊓ x, hA a.property hx⟩ : A) = a :=
    le_antisymm inf_le_left (h inf_le_left)
  exact (congrArg Subtype.val heq) ▸ inf_le_right

/-- The minima of a decreasing family of closed subsemilattices form an increasing
chain. Its supremum is in each member of the family. -/
lemma antitone_inter_nonempty (hX : IsCompleteTopologizedSemilattice X)
    {I : Type*} [LinearOrder I] [Nonempty I] {A : I → Set X} (hanti : Antitone A)
    (hclose : ∀ i, IsClosed (A i)) (hA : ∀ i, InfClosed (A i)) (hNe : ∀ i, (A i).Nonempty) :
    (⋂ i, A i).Nonempty := by
  classical
  choose m hm using fun i => closed_semilattice_min hX (hclose i) (hA i) (hNe i)
  have hmono : Monotone m := fun i j hij => (hm i).2 (hanti hij (hm j).1)
  obtain ⟨b, hb, _⟩ := (hX (range m) (range_nonempty m) hmono.isChain_range).2
  refine ⟨b, mem_iInter.mpr fun i => ?_⟩
  let tail : Ici i → X := fun j => m j.val
  have : Nonempty (Ici i) := ⟨i, le_rfl⟩
  have hTail : Monotone tail := fun _ _ h => hmono h
  obtain ⟨d, hd, hdCl⟩ := (hX (range tail) (range_nonempty tail) hTail.isChain_range).2
  have hbd : b = d := by
    apply le_antisymm
    · apply hb.2
      rintro _ ⟨j, rfl⟩
      exact (hmono (le_max_right i j)).trans (hd.1 (mem_range_self (f := tail) ⟨max i j, le_max_left i j⟩))
    · apply hd.2
      rintro _ ⟨j, rfl⟩
      exact hb.1 (mem_range_self j.val)
  rw [hbd]
  apply closure_minimal _ (hclose i) hdCl
  rintro _ ⟨j, rfl⟩
  exact hanti j.property (hm _).1

/-- At each ordinal stage, apply the smaller-cardinal result to the initial segment
of the requirements and all preceding supports. -/
lemma uncountable_approximation (hX : IsCompleteTopologizedSemilattice X)
    (hc : ∀ a : X, Continuous (fun x => a ⊓ x)) (p : Ultrafilter X)
    {κ : Cardinal.{u}} (hk : ℵ₀ < κ)
    (ih : ∀ κ' < κ, ℵ₀ ≤ κ' → ∀ (A : Set (Set X)) (R : Set X),
      #A ≤ κ' → #R ≤ κ' → (∀ C ∈ A, C ∈ p) → Nonempty (Approximation p A R κ'))
    (A : Set (Set X)) (R : Set X) (hA : #A ≤ κ) (hR : #R ≤ κ)
    (hmem : ∀ C ∈ A, C ∈ p) : Nonempty (Approximation p A R κ) := by
  classical
  let I := κ.ord.ToType
  have hI : #I = κ := mk_ord_toType κ
  have : Nonempty I := nonempty_ord_toType hk.ne_bot
  obtain ⟨eA⟩ : Nonempty (A ↪ I) := (Cardinal.le_def A I).mp (hI ▸ hA)
  obtain ⟨eR⟩ : Nonempty (R ↪ I) := (Cardinal.le_def R I).mp (hI ▸ hR)
  let rank (i : I) : Cardinal.{u} := max ℵ₀ #(Iic i)
  have hr0 (i : I) : ℵ₀ ≤ rank i := le_max_left _ _
  have hrκ (i : I) : rank i < κ := by
    refine max_lt hk (lt_of_lt_of_eq (mk_Iic_lt i ?_ ?_) hI)
    · simp [hI, I]
    · exact hI.symm ▸ hk.le
  have hrmono : Monotone rank := fun i j hij =>
    max_le_max_left _ (mk_le_mk_of_subset (Iic_subset_Iic.mpr hij))
  let Stage (i : I) := {q : Set X × X // InfClosed q.1 ∧ #q.1 ≤ rank i}
  let required (i : I) (prev : ∀ j, j < i → Stage j) : Set X :=
    initialPart eR i ∪ ⋃ j : Iio i, (prev j.val j.property).val.1
  have hrequired (i : I) (prev : ∀ j, j < i → Stage j) : #(required i prev) ≤ rank i := by
    refine cardinal_union_le (hr0 i) ((cardinal_prefix _ _).trans (le_max_right _ _)) ?_
    exact cardinal_iUnion_le (hr0 i)
      ((mk_le_mk_of_subset (Iio_subset_Iic_self : Iio i ⊆ Iic i)).trans (le_max_right _ _))
      (fun j => (prev j.val j.property).property.2.trans (hrmono j.property.le))
  let select (i : I) (prev : ∀ j, j < i → Stage j) :
      Approximation p (initialPart eA i) (required i prev) (rank i) :=
    (ih (rank i) (hrκ i) (hr0 i) _ _
      ((cardinal_prefix _ _).trans (le_max_right _ _)) (hrequired i prev)
      (fun C ⟨a, _, e⟩ => e ▸ hmem a.val a.property)).some
  let build (i : I) (prev : ∀ j, j < i → Stage j) : Stage i :=
    let y := select i prev
    ⟨(y.support, y.point), y.infClosed, y.small⟩
  let stages : (i : I) → Stage i := wellFounded_lt.fix build
  let D (i : I) : Set X := (stages i).val.1
  let b (i : I) : X := (stages i).val.2
  let witness (i : I) := select i (fun j _ => stages j)
  have hs (i : I) : stages i = build i (fun j _ => stages j) := wellFounded_lt.fix_eq build i
  have hD (i : I) : D i = (witness i).support := congrArg (fun q : Stage i => q.val.1) (hs i)
  have hb (i : I) : b i = (witness i).point := congrArg (fun q : Stage i => q.val.2) (hs i)
  have hIncluded (i : I) : initialPart eR i ∪ ⋃ j : Iio i, D j.val ⊆ D i := by
    rw [hD]
    exact (witness i).included
  have hmono : Monotone D := by
    intro i j hij
    rcases hij.eq_or_lt with rfl | hij
    · exact Subset.rfl
    · exact (subset_iUnion (fun k : Iio j => D k.val) ⟨i, hij⟩).trans
        (subset_union_right.trans (hIncluded j))
  let Dall := ⋃ i, D i
  have hdinc : ∀ i, D i ⊆ Dall := subset_iUnion D
  have hdall : InfClosed Dall := by
    intro x hx y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    exact hdinc (max i j) ((stages (max i j)).property.1
      (hmono (le_max_left _ _) hi) (hmono (le_max_right _ _) hj))
  have hRall : R ⊆ Dall := by
    intro r hr
    let i := eR ⟨r, hr⟩
    exact hdinc i (hIncluded i (Or.inl ⟨⟨r, hr⟩, show eR ⟨r, hr⟩ ≤ i from le_rfl, rfl⟩))
  have hDall : #Dall ≤ κ := cardinal_iUnion_le hk.le hI.le
    (fun i => (stages i).property.2.trans (hrκ i).le)
  obtain ⟨x, hx⟩ := antitone_inter_nonempty hX
    (fun _ _ hij => closure_mono (finiteMeets_antitone b hij))
    (fun i => isClosed_closure (s := finiteMeets b i))
    (fun i => closure_infClosed hc (finiteMeets_infClosed b i))
    (fun i => (finiteMeets_nonempty b i).mono subset_closure)
  have hTail {C : Set X} {i : I} {g : X → X} (hC : C ∈ A) (hi : eA ⟨C, hC⟩ ≤ i)
      (hg : Continuous g) (hgInf : ∀ x y, g (x ⊓ y) = x ⊓ g y)
      (hstart : ∀ j, i ≤ j → g (b j) ∈ closure (starred p C ∩ D j)) :
      g x ∈ closure (starred p C ∩ Dall) := by
    refine (isClosed_closure.preimage hg).closure_subset_iff.mpr ?_ (mem_iInter.mp hx i)
    intro y hy
    have hStep (j : I) (hij : i ≤ j) (k : I) (hkj : k < j)
        (a : X) (ha : a ∈ closure (starred p C ∩ D k)) :
        b j ⊓ a ∈ closure (starred p C ∩ D j) := by
      refine (isClosed_closure.preimage (hc (b j))).closure_subset_iff.mpr ?_ ha
      intro t ht
      change b j ⊓ t ∈ closure (starred p C ∩ D j)
      rw [inf_comm, hb j, hD j]
      exact (witness j).shifts C ⟨⟨C,hC⟩, hi.trans hij, rfl⟩ t
        (Or.inr (mem_iUnion.2 ⟨⟨k,hkj⟩, ht.2⟩)) ht.1
    obtain ⟨j, _, hj⟩ := finiteMeets_extend hgInf hstart hStep y hy
    exact closure_mono (inter_subset_inter_right _ (hdinc j)) hj
  refine ⟨⟨Dall, hdall, hRall, hDall, x, ?_, ?_⟩⟩
  · intro C hC
    refine hTail hC le_rfl continuous_id (fun _ _ => rfl) ?_
    intro j hj
    rw [id_eq, hb j, hD j]
    exact (witness j).approximates C ⟨⟨C,hC⟩, hj, rfl⟩
  · intro C hC r hr hrs
    let i := max (eA ⟨C, hC⟩) (eR ⟨r, hr⟩)
    refine hTail (i := i) hC (le_max_left _ _) (hc r) (fun _ _ => by ac_rfl) ?_
    intro j hj
    rw [hb j, hD j]
    exact (witness j).shifts C ⟨⟨C,hC⟩, (le_max_left _ _).trans hj, rfl⟩ r
      (Or.inl ⟨⟨r,hr⟩, (le_max_right _ _).trans hj, rfl⟩) hrs

lemma approximation (hX : IsCompleteTopologizedSemilattice X)
    (hc : ∀ a : X, Continuous (fun x => a ⊓ x)) (p : Ultrafilter X)
    (hp : ∀ A : Set X, A ∈ p ↔ {a | {b | a ⊓ b ∈ A} ∈ p} ∈ p)
    (κ : Cardinal.{u}) (hk : ℵ₀ ≤ κ) (A : Set (Set X)) (R : Set X)
    (hA : #A ≤ κ) (hR : #R ≤ κ) (hmem : ∀ C ∈ A, C ∈ p) :
    Nonempty (Approximation p A R κ) := by
  revert hk A R
  refine wellFounded_lt.induction (C := fun k : Cardinal.{u} =>
    ℵ₀ ≤ k → ∀ (A : Set (Set X)) (R : Set X), #A ≤ k → #R ≤ k →
      (∀ C ∈ A, C ∈ p) → Nonempty (Approximation p A R k)) κ ?_
  intro κ ih hk A R hA hR hmem
  rcases hk.eq_or_lt with h | h
  · subst κ
    exact countable_approximation hX hc p hp A R (le_aleph0_iff_set_countable.mp hA)
      (le_aleph0_iff_set_countable.mp hR) hmem
  · exact uncountable_approximation hX hc p h ih A R hA hR hmem

lemma idempotent_converges (hX : IsCompleteTopologizedSemilattice X)
    (hc : ∀ a : X, Continuous (fun x => a ⊓ x)) (p : Ultrafilter X)
    (hp : ∀ A : Set X, A ∈ p ↔ {a | {b | a ⊓ b ∈ A} ∈ p} ∈ p) :
    ∃ b : X, (p : Filter X) ≤ 𝓝 b := by
  let A : Set (Set X) := {C | IsClosed C ∧ C ∈ p}
  let κ : Cardinal.{u} := max ℵ₀ #A
  obtain ⟨q⟩ := approximation hX hc p hp κ (le_max_left _ _) A ∅ (le_max_right _ _)
    (by simp [κ]) (fun _ h => h.2)
  refine ⟨q.point, ?_⟩
  intro V hV
  rcases mem_nhds_iff.mp hV with ⟨U, hUV, hU, hqU⟩
  apply mem_of_superset _ hUV
  by_contra hn
  have hA : Uᶜ ∈ A := ⟨hU.isClosed_compl, Ultrafilter.compl_mem_iff_notMem.mpr hn⟩
  have hcl := q.approximates _ hA
  exact (closure_minimal (fun _ h => h.1.1) hA.1 hcl) hqU

/-- Ultrafilters on the subsemilattice converging to a fixed ambient point form
a compact semigroup and hence contain an idempotent. -/
lemma closed_complete_subsemilattice [T2Space X] (hc : ∀ a : X, Continuous (fun x => a ⊓ x))
    (S : Set X) (hS : InfClosed S)
    (hComp : letI : SemilatticeInf S := Subtype.semilatticeInf fun _ _ ha hb => hS ha hb; IsCompleteTopologizedSemilattice S) :
    IsClosed S := by
  let : SemilatticeInf S := Subtype.semilatticeInf fun _ _ ha hb => hS ha hb
  let : Semigroup S := { mul := (· ⊓ ·), mul_assoc := inf_assoc }
  let : Semigroup (Ultrafilter S) := Ultrafilter.semigroup
  have hcS (a : S) : Continuous (fun x : S => a ⊓ x) :=
    ((hc a.val).comp continuous_subtype_val).subtype_mk _
  refine closure_eq_iff_isClosed.mp (subset_antisymm (fun z hz => ?_) subset_closure)
  let K : Set (Ultrafilter S) := {p | Tendsto (Subtype.val : S → X) (p : Filter S) (𝓝 z)}
  have hKne : K.Nonempty := by
    have hne : NeBot (comap (Subtype.val : S → X) (𝓝 z)) := by
      rw [comap_neBot_iff_frequently]
      simpa only [Subtype.range_coe] using mem_closure_iff_frequently.mp hz
    obtain ⟨p, hp⟩ := exists_ultrafilter_iff.mpr hne
    exact ⟨p, tendsto_iff_comap.mpr hp⟩
  have hKclosed : IsClosed K := by
    have hEq : K = ⋂ V : {U : Set X // U ∈ 𝓝 z}, {p | (Subtype.val : S → X) ⁻¹' V.val ∈ p} := by
      ext p
      simp only [K, mem_iInter, mem_ofPred_eq, tendsto_def, Subtype.forall]
      rfl
    rw [hEq]
    exact isClosed_iInter fun V => ultrafilter_isClosed_basic _
  have hKmul : ∀ p ∈ K, ∀ q ∈ K, p * q ∈ K := by
    intro p hp q hq
    change Tendsto (Subtype.val : S → X) _ _ at hp hq ⊢
    refine tendsto_nhds.mpr fun U hU hzU => ?_
    rw [show ((Subtype.val : S → X) ⁻¹' U ∈ (↑(p * q) : Filter S)) ↔
      ∀ᶠ a in (↑(p * q) : Filter S), (a : S).val ∈ U from Iff.rfl, Ultrafilter.eventually_mul]
    have h := (hc z).continuousAt.tendsto.comp hp
    rw [inf_idem] at h
    filter_upwards [h.eventually (hU.mem_nhds hzU)] with a ha
    have h' := (hc a.val).continuousAt.tendsto.comp hq
    change z ⊓ a.val ∈ U at ha
    exact h'.eventually (hU.mem_nhds (by rwa [inf_comm]))
  obtain ⟨p, hp, he⟩ := exists_idempotent_in_compact_subsemigroup
    (fun q => Ultrafilter.continuous_mul_left q) K hKne hKclosed.isCompact hKmul
  have hidem (A : Set S) : A ∈ p ↔ {a | {b | a ⊓ b ∈ A} ∈ p} ∈ p := by
    conv_lhs => rw [← he]
    exact Ultrafilter.eventually_mul p p (· ∈ A)
  obtain ⟨b, hb⟩ := idempotent_converges hComp hcS p hidem
  have hb' : Tendsto (Subtype.val : S → X) (p : Filter S) (𝓝 b.val) :=
    continuous_subtype_val.continuousAt.tendsto.comp (show Tendsto id (p : Filter S) (𝓝 b) by simpa only [Tendsto, map_id] using hb)
  exact tendsto_nhds_unique hp hb' ▸ b.property

lemma range_chain {I Y : Type*} [Preorder I] [Preorder Y]
    (total : ∀ i j : I, i ≤ j ∨ j ≤ i) {f : I → Y} (hf : Monotone f) (D : Set I) :
    IsChain (· ≤ ·) (f '' D) := by
  rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ _
  exact (total i j).imp (fun h => hf h) (fun h => hf h)

lemma tendsto_lub_of_chain {I Y : Type*} [Nonempty I] [Preorder I] [PartialOrder Y] [TopologicalSpace Y]
    (total : ∀ i j : I, i ≤ j ∨ j ≤ i)
    (complete : ∀ A : Set Y, A.Nonempty → IsChain (· ≤ ·) A → ∃ a, IsLUB A a ∧ a ∈ closure A)
    {f : I → Y} (hf : Monotone f) {a : Y} (ha : IsLUB (range f) a) :
    Tendsto f atTop (𝓝 a) := by
  classical
  have : IsDirectedOrder I := ⟨fun i j => (total i j).elim
    (fun h => ⟨j, h, le_rfl⟩) (fun h => ⟨i, le_rfl, h⟩)⟩
  refine tendsto_nhds.mpr fun U hU haU => eventually_atTop.mpr ?_
  by_contra hn
  push Not at hn
  let D := f '' {i | f i ∉ U}
  obtain ⟨j, _, hj⟩ := hn (Classical.arbitrary I)
  have hDne : D.Nonempty := ⟨f j, j, hj, rfl⟩
  obtain ⟨d, hd, hdCl⟩ := complete D hDne (range_chain total hf _)
  have hEq : d = a := le_antisymm (hd.2 (fun _ ⟨i, _, e⟩ => e ▸ ha.1 (mem_range_self i))) (ha.2 (by
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, hij, hj⟩ := hn i
    exact (hf hij).trans (hd.1 ⟨j, hj, rfl⟩)))
  have hdU : d ∈ Uᶜ := closure_minimal (s := D) (by rintro _ ⟨i, hi, rfl⟩; exact hi) hU.isClosed_compl hdCl
  exact hdU (hEq.symm ▸ haU)

lemma prod_complete (hX : IsCompleteTopologizedSemilattice X) :
    IsCompleteTopologizedSemilattice (X × X) := by
  intro C hCn hC
  let : Nonempty C := hCn.to_subtype
  have htotal (x y : C) : x ≤ y ∨ y ≤ x := by
    by_cases e : x = y
    · exact Or.inl e.le
    · exact hC x.property y.property (fun e' => e (Subtype.ext e'))
  have htotalDual (x y : Cᵒᵈ) : x ≤ y ∨ y ≤ x := (htotal y x)
  have : IsDirectedOrder C := ⟨fun x y => (htotal x y).elim
    (fun h => ⟨y, h, le_rfl⟩) (fun h => ⟨x, le_rfl, h⟩)⟩
  have : IsDirectedOrder Cᵒᵈ := ⟨fun x y => (htotalDual x y).elim
    (fun h => ⟨y, h, le_rfl⟩) (fun h => ⟨x, le_rfl, h⟩)⟩
  let f (x : C) := x.val.1
  let g (x : C) := x.val.2
  have hf : Monotone f := fun _ _ h => h.1
  have hg : Monotone g := fun _ _ h => h.2
  have hcf : IsChain (· ≤ ·) (range f) := by
    rw [← image_univ]; exact range_chain htotal hf _
  have hcg : IsChain (· ≤ ·) (range g) := by
    rw [← image_univ]; exact range_chain htotal hg _
  obtain ⟨⟨a, ha, _⟩, ⟨b, hb, _⟩⟩ := hX _ (range_nonempty f) hcf
  obtain ⟨⟨c, hc, _⟩, ⟨d, hd, _⟩⟩ := hX _ (range_nonempty g) hcg
  have upper (A : Set X) (hAn : A.Nonempty) (hAc : IsChain (· ≤ ·) A) := (hX _ hAn hAc).2
  have lower (A : Set Xᵒᵈ) (hAn : A.Nonempty) (hAc : IsChain (· ≤ ·) A) :
      ∃ a, IsLUB A a ∧ a ∈ closure A := (hX _ hAn hAc.symm).1
  have hlow : Tendsto (fun x : Cᵒᵈ => (OrderDual.ofDual x).val) (atTop : Filter Cᵒᵈ) (𝓝 (a,c)) :=
    (tendsto_lub_of_chain htotalDual lower (hf.dual) ha).prodMk_nhds
      (tendsto_lub_of_chain htotalDual lower (hg.dual) hc)
  have hupp : Tendsto (Subtype.val : C → X × X) atTop (𝓝 (b,d)) :=
    (tendsto_lub_of_chain htotal upper hf hb).prodMk_nhds
      (tendsto_lub_of_chain htotal upper hg hd)
  refine ⟨⟨(a,c), ?_, mem_closure_of_tendsto hlow (.of_forall fun x => x.property)⟩,
    ⟨(b,d), ?_, mem_closure_of_tendsto hupp (.of_forall fun x => x.property)⟩⟩
  · have hfst : range f = Prod.fst '' C := by ext z; simp [f]
    have hsnd : range g = Prod.snd '' C := by ext z; simp [g]
    exact isGLB_prod.mpr ⟨hfst ▸ ha, hsnd ▸ hc⟩
  · have hfst : range f = Prod.fst '' C := by ext z; simp [f]
    have hsnd : range g = Prod.snd '' C := by ext z; simp [g]
    exact isLUB_prod.mpr ⟨hfst ▸ hb, hsnd ▸ hd⟩

lemma closed_order [T2Space X] (hc : ∀ a : X, Continuous (fun x => a ⊓ x))
    (hX : IsCompleteTopologizedSemilattice X) : IsClosed {p : X × X | p.1 ≤ p.2} := by
  let P : Set (X × X) := {p | p.1 ≤ p.2}
  have hP : InfClosed P := by
    intro a ha b hb
    exact inf_le_inf ha hb
  let : SemilatticeInf P := Subtype.semilatticeInf fun _ _ ha hb => hP ha hb
  refine closed_complete_subsemilattice
    (fun a => ((hc a.1).comp continuous_fst).prodMk ((hc a.2).comp continuous_snd)) P hP ?_
  intro C hC hChain
  let D : Set (X × X) := Subtype.val '' C
  have hDchain : IsChain (· ≤ ·) D := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ h
    exact hChain hp hq (fun e => h (congrArg Subtype.val e))
  obtain ⟨⟨a, ha, haD⟩, ⟨b, hb, hbD⟩⟩ := prod_complete hX D (hC.image _) hDchain
  have haP : a ∈ P := by
    obtain ⟨h₁,h₂⟩ := isGLB_prod.mp ha
    apply h₂.2
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, rfl⟩ := hp
    exact (h₁.1 ⟨q.val, mem_image_of_mem _ hq, rfl⟩).trans q.property
  have hbP : b ∈ P := by
    obtain ⟨h₁,h₂⟩ := isLUB_prod.mp hb
    apply h₁.2
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, rfl⟩ := hp
    exact q.property.trans (h₂.1 ⟨q.val, mem_image_of_mem _ hq, rfl⟩)
  refine ⟨⟨⟨a,haP⟩, ⟨fun q hq => ha.1 (mem_image_of_mem _ hq), fun q hq => ha.2 ?_⟩, ?_⟩,
    ⟨⟨b,hbP⟩, ⟨fun q hq => hb.1 (mem_image_of_mem _ hq), fun q hq => hb.2 ?_⟩, ?_⟩⟩
  · rintro _ ⟨r, hr, rfl⟩; exact hq hr
  · rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]; exact haD
  · rintro _ ⟨r, hr, rfl⟩; exact hq hr
  · rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]; exact hbD

end OMA.X_mo_303901

theorem OMA.solution : type_of% @OMA.S_mo_303901.main := by
  intro X _ _ _ hc hX
  exact OMA.X_mo_303901.closed_order hc hX

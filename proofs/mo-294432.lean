import OMAStatements.S_mo_294432
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith

-- Credit: @Cameron-Lyons
-- Agent: codex
-- Model: gpt-6

open OMA.S_mo_294432
namespace QuadraticFamilies


theorem compAll {α β : Type} [Primcodable α] [Primcodable β] {l : α → List β}
    (hl : Computable l) {f : β → Bool} (hf : Computable f) :
    Computable (fun x => (l x).all f) := by
  let step := fun (x : α) (p : ℕ × Bool) =>
    p.2 && Option.casesOn (motive := fun _ => Bool) (l x)[p.1]? true f
  have hs : Computable₂ step := by
    apply Computable₂.mk
    exact Primrec.and.to_comp.comp (Computable.snd.comp Computable.snd)
      ((Computable.list_getElem?.comp (hl.comp Computable.fst)
        (Computable.fst.comp Computable.snd)).option_casesOn (Computable.const true)
          (hf.comp Computable.snd).to₂)
  refine ((Computable.list_length.comp hl).nat_rec (Computable.const true) hs).of_eq ?_
  intro x
  have aux (n : ℕ) (hn : n ≤ (l x).length) :
      Nat.rec (motive := fun _ => Bool) true (fun i r => step x (i,r)) n =
        ((l x).take n).all f := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.take_succ_eq_append_getElem hn, List.all_append]
      simp [step, List.getElem?_eq_getElem hn, ih (Nat.le_of_succ_le hn)]
  simpa only [List.take_length] using aux (l x).length le_rfl


def selections : ℕ → List (List ℕ) → List (List (List ℕ))
  | 0, _ => [[]]
  | k + 1, L => L.flatMap fun r => (selections k L).map (List.cons r)

theorem selections_comp (k : ℕ) : Computable (selections k) := by
  apply Primrec.to_comp
  induction k with
  | zero => exact Primrec.const [[]]
  | succ k ih =>
    have hmap : Primrec₂ (fun L r => (selections k L).map (List.cons r)) :=
      ((ih.comp Primrec.fst).list_map
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
    exact Primrec.id.list_flatMap hmap

theorem mem_selections (k : ℕ) (L S : List (List ℕ)) :
    S ∈ selections k L ↔ S.length = k ∧ ∀ r ∈ S, r ∈ L := by
  induction k generalizing S with
  | zero => cases S <;> simp [selections]
  | succ k ih =>
    cases S with
    | nil => simp [selections]
    | cons r S =>
      simp [selections, ih, and_assoc, and_comm, and_left_comm]


theorem compProduct {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {l : α → List β} {r : α → List γ} (hl : Computable l) (hr : Computable r) :
    Computable (fun x => (l x).product (r x)) := by
  have hp : Primrec₂ (fun (a : List β) (b : List γ) =>
      a.flatMap fun y => b.map (Prod.mk y)) := by
    apply Primrec₂.mk
    refine Primrec.fst.list_flatMap ?_
    apply Primrec₂.mk
    exact (Primrec.snd.comp Primrec.fst).list_map
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd).to₂
  refine (hp.to_comp.comp hl hr).of_eq ?_
  intro x
  rfl


/-- Extract a spanning family of rows by choosing a representative for
each member of a basis of the row space, including the zero-rank case. -/
theorem pickRows {ι : Type} [Fintype ι] (rows : List (List ℕ)) (v : List ℕ → ι → ℚ) :
    ∃ s : Finset (List ℕ), (∀ r ∈ s, r ∈ rows) ∧ s.card ≤ Fintype.card ι ∧
      ∀ r ∈ rows, v r ∈ Submodule.span ℚ (v '' (s : Set (List ℕ))) := by
  classical
  let S := v '' {r | r ∈ rows}
  obtain ⟨b, hb, hspan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ S
  have hrep : ∀ i, ∃ r ∈ rows, v r = b i := hb
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice hrep
  refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
    exact (hf i).1
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Submodule.finrank_le _).trans_eq (Module.finrank_pi ℚ)
  · intro r hr
    have h : v r ∈ Submodule.span ℚ S := Submodule.subset_span ⟨r, hr, rfl⟩
    rw [← hspan] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨i, rfl⟩
    exact ⟨f i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, (hf i).2⟩

/-- Every evaluation annihilating the selected rows annihilates their span. -/
theorem evalRows {ι : Type} [Fintype ι] (s : Finset (List ℕ)) (v : List ℕ → ι → ℚ)
    (w : ι → ℚ) (r : List ℕ) (h : v r ∈ Submodule.span ℚ (v '' (s : Set (List ℕ))))
    (hz : ∀ t ∈ s, ∑ i, v t i * w i = 0) : ∑ i, v r i * w i = 0 := by
  refine Submodule.span_induction (p := fun x _ => ∑ i, x i * w i = 0) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨t, ht, rfl⟩
    exact hz t ht
  · simp
  · intro x y _ _ hx hy
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx, hy, zero_add]
  · intro a x _ hx
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero]


/-- Pad a list of required rows to a prescribed size with one permitted row. -/
theorem pad_list (L : List (List ℕ)) (s : Finset (List ℕ)) (k : ℕ)
    (hs : ∀ r ∈ s, r ∈ L) (hc : s.card ≤ k) (hk : 0 < k → 0 < L.length) :
    ∃ S : List (List ℕ), S.length = k ∧ (∀ r ∈ S, r ∈ L) ∧ ∀ r ∈ s, r ∈ S := by
  by_cases he : s.card = k
  · refine ⟨s.toList, by simpa using he, ?_, ?_⟩
    · simpa using hs
    · simp
  · have hL : L ≠ [] := List.ne_nil_of_length_pos (hk (by omega))
    refine ⟨s.toList ++ List.replicate (k - s.card) (L.head hL), ?_, ?_, ?_⟩
    · simp [Nat.add_sub_of_le hc]
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact hs r (Finset.mem_toList.mp hr)
      · rw [(List.mem_replicate.mp hr).2]
        exact List.head_mem hL
    · intro r hr
      exact List.mem_append.mpr (.inl (Finset.mem_toList.mpr hr))


/-- The chosen subsystem is allowed to repeat equations. If the requested
length agrees with the original one we just use the full list. Otherwise
the cap guarantees enough space to keep a basis. -/
private theorem reduceRows (n d k : ℕ) (L : Rows)
    (h : min L.length ((n+1)*(d+1)) = min k ((n+1)*(d+1))) :
    ∃ S ∈ selections k L, ∀ x, vanishes n d S x → vanishes n d L x := by
  by_cases he : L.length = k
  · exact ⟨L, (mem_selections k L L).2 ⟨he, fun _ hr => hr⟩, fun _ hL => hL⟩
  have hpos : 0 < (n+1)*(d+1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  obtain ⟨s, hs, hc, hspan⟩ := pickRows L (coeff n d)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hc
  obtain ⟨S,hl,hsub,hinc⟩ := pad_list L s k hs (by omega) (by omega)
  refine ⟨S, (mem_selections k L S).2 ⟨hl,hsub⟩, ?_⟩
  intro x hx r hr
  exact evalRows s (coeff n d) (fun i => coord x i.1.val * coord x i.2.val) r
    (hspan r hr) (fun t ht => hx t (hinc t ht))

private def tests (s : Shape) (z : Input) : List (Rows × Rows) :=
  (selections s.1 z.2.1).product (selections s.2.1 z.2.2)

private theorem tests_comp (s : Shape) : Computable (tests s) :=
  compProduct ((selections_comp s.1).comp (Computable.fst.comp Computable.snd))
    ((selections_comp s.2.1).comp (Computable.snd.comp Computable.snd))

/-- Testing all subsystems avoids computing a basis or choosing its
representatives in the decision algorithm. -/
theorem block (s : Shape) (h : CanDecide {s}) :
    CanDecide {t | profile t = profile s} := by
  obtain ⟨f, hf, hs⟩ := h
  refine ⟨fun z => (tests s z).all (fun b => f (s.2.2, b)),
    compAll (tests_comp s) (hf.comp ((Computable.const s.2.2).pair Computable.id)), ?_⟩
  intro z hz
  change profile (shape z) = profile s at hz
  have hn : z.1 = s.2.2 := congrArg (fun a : Shape => a.2.2) hz
  have hL : min z.2.1.length ((s.2.2+1)*(0+1)) = min s.1 ((s.2.2+1)*(0+1)) := by
    simpa only [shape, profile, hn, Nat.zero_add, Nat.mul_one] using
      congrArg (fun a : Shape => a.1) hz
  have hQ : min z.2.2.length ((s.2.2+1)*(s.2.2+1)) =
      min s.2.1 ((s.2.2+1)*(s.2.2+1)) := by
    simpa only [shape, profile, hn] using congrArg (fun a : Shape => a.2.1) hz
  rw [List.all_eq_true]
  constructor
  · intro ht
    obtain ⟨L, hl, hl'⟩ := reduceRows _ _ _ _ hL
    obtain ⟨Q, hq, hq'⟩ := reduceRows _ _ _ _ hQ
    have hm : (L,Q) ∈ tests s z := List.mem_product.mpr ⟨hl,hq⟩
    have hg : shape (s.2.2, L, Q) ∈ ({s} : Set Shape) := by
      rw [Set.mem_singleton_iff]
      simp only [shape, ((mem_selections _ _ _).mp hl).1, ((mem_selections _ _ _).mp hq).1]
    obtain ⟨x, h1, h2⟩ := (hs _ hg).mp (ht (L,Q) hm)
    unfold hasRoot
    rw [hn]
    exact ⟨x, hl' x h1, hq' x h2⟩
  · unfold hasRoot
    rw [hn]
    rintro ⟨x,h1,h2⟩ ⟨L,Q⟩ ht
    obtain ⟨hl,hq⟩ := List.mem_product.mp ht
    obtain ⟨ll,sl⟩ := (mem_selections _ _ _).mp hl
    obtain ⟨lq,sq⟩ := (mem_selections _ _ _).mp hq
    have hg : shape (s.2.2, L, Q) ∈ ({s} : Set Shape) := by
      simp only [Set.mem_singleton_iff, shape, ll, lq]
    exact (hs _ hg).mpr ⟨x, fun r hr => h1 r (sl r hr), fun r hr => h2 r (sq r hr)⟩

private theorem restrict {T U : Set Shape} (h : CanDecide T) (hs : U ⊆ T) : CanDecide U := by
  obtain ⟨f,hf,hf'⟩ := h
  exact ⟨f,hf,fun z hz => hf' z (hs hz)⟩

private theorem atShape {T : Set Shape} (h : CanDecide T) {s : Shape} (hs : s ∈ T) :
    CanDecide {s} := restrict h (Set.singleton_subset_iff.mpr hs)

private theorem empty_ok : CanDecide ∅ :=
  ⟨fun _ => false, Computable.const _, fun _ hz => False.elim hz⟩

private theorem shape_comp : Primrec shape :=
  (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)).pair
    ((Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)).pair Primrec.fst)

private theorem profile_comp : Primrec profile := by
  have hn : Primrec (fun s : Shape => s.2.2) := Primrec.snd.comp Primrec.snd
  have hm := Primrec.succ.comp hn
  exact (Primrec.nat_min.comp Primrec.fst hm).pair
    ((Primrec.nat_min.comp (Primrec.fst.comp Primrec.snd) (Primrec.nat_mul.comp hm hm)).pair hn)

private theorem splice {T : Set Shape} (g : Shape → Shape) (hg : Primrec g) (a : Shape)
    (hy : CanDecide {s | s ∈ T ∧ g s = a}) (hn : CanDecide {s | s ∈ T ∧ g s ≠ a}) :
    CanDecide T := by
  obtain ⟨f,hf,hf'⟩ := hy
  obtain ⟨k,hk,hk'⟩ := hn
  have h : PrimrecPred (fun z => g (shape z) = a) :=
    Primrec.eq.comp (hg.comp shape_comp) (Primrec.const a)
  refine ⟨_, Computable.cond h.decide.to_comp hf hk, ?_⟩
  intro z hz
  by_cases hza : g (shape z) = a
  · simpa [hza] using hf' z ⟨hz,hza⟩
  · simpa [hza] using hk' z ⟨hz,hza⟩

private theorem insert_ok {T : Set Shape} {a : Shape} (h : CanDecide {a})
    (hT : CanDecide T) : CanDecide (insert a T) := by
  refine splice id Primrec.id a (restrict h ?_) (restrict hT ?_)
  · exact fun _ h' => h'.2
  · exact fun _ h' => (Set.mem_insert_iff.mp h'.1).resolve_left h'.2

private theorem min_boundary (T : Set Shape) :
    Minimal (fun U => ¬ CanDecide U) T ↔ ∃ s : Shape, T = {s} ∧ ¬ CanDecide {s} := by
  constructor
  · rintro ⟨h,hmin⟩
    obtain ⟨s,hs⟩ : T.Nonempty := by
      by_contra hn
      exact h (restrict empty_ok (fun a ha => False.elim (hn ⟨a,ha⟩)))
    have hu : CanDecide (T \ {s}) := by
      by_contra hu
      have bad := hmin hu Set.sdiff_subset hs
      exact bad.2 rfl
    have no : ¬ CanDecide {s} := fun yes =>
      h (restrict (insert_ok yes hu) (fun a ha => by
        by_cases e : a = s
        · exact Set.mem_insert_iff.mpr (.inl e)
        · exact Set.mem_insert_iff.mpr (.inr ⟨ha,e⟩)))
    exact ⟨s, Set.Subset.antisymm (hmin no (Set.singleton_subset_iff.mpr hs))
      (Set.singleton_subset_iff.mpr hs), no⟩
  · rintro ⟨s,rfl,hn⟩
    refine ⟨hn, ?_⟩
    intro U hU hUs
    apply Set.singleton_subset_iff.mpr
    by_contra hs
    exact hU (restrict empty_ok (fun b hb => False.elim (hs
      ((Set.mem_singleton_iff.mp (hUs hb)) ▸ hb))))

private theorem max_boundary (T : Set Shape) :
    Maximal CanDecide T ↔ CanDecide T ∧ T = {s | CanDecide {s}} := by
  constructor
  · rintro ⟨h,hmax⟩
    refine ⟨h, Set.Subset.antisymm (fun _ hs => atShape h hs) ?_⟩
    intro a ha
    exact hmax (insert_ok ha h) (Set.subset_insert _ _) (Set.mem_insert _ _)
  · rintro ⟨h,rfl⟩
    exact ⟨h, fun _ hu _ _ hs => atShape hu hs⟩

private theorem capped (s : Shape) : CanDecide {s} ↔ CanDecide {profile s} := by
  have he : profile (profile s) = profile s := by simp [profile]
  exact ⟨fun h => atShape (block s h) he, fun h => atShape (block _ h) he.symm⟩

/-- A finite table of profile algorithms suffices. Membership in the
original set of promised input shapes is never queried. -/
private theorem assemble (S : Finset Shape) (T : Set Shape)
    (hS : ∀ s ∈ T, profile s ∈ S) (h : ∀ s ∈ T, CanDecide {profile s}) :
    CanDecide T := by
  induction S using Finset.induction_on generalizing T with
  | empty =>
    exact restrict empty_ok fun s hs => False.elim (Finset.notMem_empty _ (hS s hs))
  | @insert a S _ ih =>
    refine splice profile profile_comp a ?_ ?_
    · by_cases e : ∃ s ∈ T, profile s = a
      · obtain ⟨s,hs,he⟩ := e
        exact restrict (block s ((capped s).mpr (h s hs))) (fun _ hx => hx.2.trans he.symm)
      · exact restrict empty_ok fun i hi => False.elim (e ⟨i,hi⟩)
    · apply ih
      · exact fun s hs => (Finset.mem_insert.mp (hS s hs.1)).resolve_left hs.2
      · exact fun s hs => h s hs.1

private theorem bounded (T : Set Shape) (B : ℕ) (hB : ∀ s ∈ T, s.2.2 ≤ B) :
    CanDecide T ↔ ∀ s ∈ T, CanDecide {profile s} := by
  refine ⟨fun h s hs => (capped s).mp (atShape h hs), ?_⟩
  let S := (Finset.range (B+2)).product
    ((Finset.range ((B+1)*(B+1)+1)).product (Finset.range (B+1)))
  refine assemble S T ?_
  intro s hs
  have b := hB s hs
  have bh := Nat.mul_le_mul (Nat.succ_le_succ b) (Nat.succ_le_succ b)
  refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩⟩
  · exact Nat.lt_succ_of_le ((min_le_right _ _).trans (Nat.succ_le_succ b))
  · exact Nat.lt_succ_of_le ((min_le_right _ _).trans bh)
  · exact Nat.lt_succ_of_le b

end QuadraticFamilies

open QuadraticFamilies

theorem OMA.solution : type_of% @OMA.S_mo_294432.main :=
  ⟨min_boundary, max_boundary, bounded, capped⟩

import OMAStatements.S_mo_311670
import Mathlib

namespace OMA_Helpers

noncomputable section

open OMA.S_mo_311670

private def splitIndex : Sym2 ℕ ⊕ ℕ ≃ ℕ :=
  Classical.choice inferInstance

private def edge (a b : ℕ) : ℕ := splitIndex (Sum.inl s(a, b))

private def plain (i : ℕ) : ℕ := splitIndex (Sum.inr i)

private theorem edge_eq {a b c d : ℕ} :
    edge a b = edge c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have h' : s(a, b) = s(c, d) := Sum.inl.inj (splitIndex.injective h)
    exact Sym2.rel_iff.mp (Sym2.eq.mp h')
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact congrArg (fun p => splitIndex (Sum.inl p)) Sym2.eq_swap

private theorem edge_ne_plain (a b i : ℕ) : edge a b ≠ plain i := by
  intro h
  have h' := splitIndex.injective h
  cases h'

private theorem plain_injective : Function.Injective plain := by
  intro i j h
  exact Sum.inr.inj (splitIndex.injective h)

private def Good (S : Set ℕ) : Prop :=
  ∃ N : ℕ,
    (∀ a a' b b' : ℕ, min a N = min a' N → min b N = min b' N →
      (edge a b ∈ S ↔ edge a' b' ∈ S)) ∧
    (∀ i i' : ℕ, min i N = min i' N → (plain i ∈ S ↔ plain i' ∈ S))

private theorem lower_cutoff {a b N L : ℕ} (h : N ≤ L)
    (e : min a L = min b L) : min a N = min b N := by
  omega

private theorem good_empty : Good (∅ : Set ℕ) := by
  exact ⟨0, fun _ _ _ _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

private theorem good_compl {S : Set ℕ} (h : Good S) : Good Sᶜ := by
  obtain ⟨N, he, hp⟩ := h
  exact ⟨N, fun a a' b b' ha hb => not_congr (he a a' b b' ha hb),
    fun i i' hi => not_congr (hp i i' hi)⟩

private theorem good_union {S T : Set ℕ} (hs : Good S) (ht : Good T) :
    Good (S ∪ T) := by
  obtain ⟨N, he, hp⟩ := hs
  obtain ⟨M, ke, kp⟩ := ht
  refine ⟨max N M, ?_, ?_⟩
  · intro a a' b b' ha hb
    exact or_congr
      (he a a' b b' (lower_cutoff (by omega) ha) (lower_cutoff (by omega) hb))
      (ke a a' b b' (lower_cutoff (by omega) ha) (lower_cutoff (by omega) hb))
  · intro i i' hi
    exact or_congr (hp i i' (lower_cutoff (by omega) hi))
      (kp i i' (lower_cutoff (by omega) hi))

private theorem good_single_edge (a b : ℕ) : Good {edge a b} := by
  refine ⟨max a b + 1, ?_, ?_⟩
  · intro c c' d d' hc hd
    simp only [Set.mem_singleton_iff, edge_eq]
    constructor <;> rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · left; omega
    · right; omega
    · left; omega
    · right; omega
  · intro i i' _
    simp [Set.mem_singleton_iff, Ne.symm (edge_ne_plain a b i),
      Ne.symm (edge_ne_plain a b i')]

private theorem good_singleton (n : ℕ) : Good {n} := by
  obtain ⟨i, rfl⟩ := splitIndex.surjective n
  cases i with
  | inl p =>
    induction p using Sym2.inductionOn with
    | _ a b => exact good_single_edge a b
  | inr i =>
    change Good {plain i}
    refine ⟨i + 1, ?_, ?_⟩
    · intro a a' b b' _ _
      simp [edge_ne_plain]
    · intro j k h
      simp only [Set.mem_singleton_iff, plain_injective.eq_iff]
      omega

private theorem good_fin_union (s : Finset ℕ) (f : ℕ → Set ℕ)
    (h : ∀ i, Good (f i)) : Good {z | ∃ i ∈ s, z ∈ f i} := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using good_empty
  | insert i s hi ih =>
    have e : {z | ∃ k ∈ insert i s, z ∈ f k} = f i ∪ {z | ∃ k ∈ s, z ∈ f k} := by
      ext z
      simp only [Set.mem_ofPred_eq, Finset.mem_insert, Set.mem_union]
      aesop
    rw [e]
    exact good_union (h i) ih

private theorem good_eventual {S : Set ℕ} (N : ℕ)
    (h : ∀ n ≥ N, n ∈ S ↔ N ∈ S) : Good S := by
  classical
  have aux (T : Set ℕ) (ht : ∀ n ∈ T, n < N) : Good T := by
    have e : {z | ∃ k ∈ (Finset.range N).filter (· ∈ T), z ∈ ({k} : Set ℕ)} = T := by
      ext z
      simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨k, ⟨_, hk⟩, rfl⟩
        exact hk
      · intro hz
        exact ⟨z, ⟨ht z hz, hz⟩, rfl⟩
    rw [← e]
    exact good_fin_union _ _ good_singleton
  by_cases hn : N ∈ S
  · have hc : Good Sᶜ := aux _ (fun n hz => by
      by_contra! hle
      exact hz ((h n hle).2 hn))
    simpa using good_compl hc
  · exact aux _ (fun n hz => by
      by_contra! hle
      exact hn ((h n hle).1 hz))

private def clip (N a : ℕ) : Fin (N + 1) :=
  ⟨min a N, by omega⟩

private def Tables (N : ℕ) := Sym2 (Fin (N + 1)) ⊕ Fin (N + 1) → Bool

private def tableSet (p : Σ N, Tables N) : Set ℕ :=
  {n | p.2 (Sum.map (Sym2.map (clip p.1)) (clip p.1) (splitIndex.symm n)) = true}

private theorem good_countable : Countable {S : Set ℕ // Good S} := by
  classical
  let : ∀ N, Countable (Tables N) := fun N =>
    inferInstanceAs (Countable (Sym2 (Fin (N + 1)) ⊕ Fin (N + 1) → Bool))
  apply (Set.countable_range tableSet).mono
  intro S h
  obtain ⟨N, he, hp⟩ := h
  let table : Tables N := fun q =>
    decide (splitIndex (Sum.map (Sym2.map Fin.val) Fin.val q) ∈ S)
  refine ⟨⟨N, table⟩, ?_⟩
  ext n
  obtain ⟨i, rfl⟩ := splitIndex.surjective n
  cases i with
  | inl p =>
    induction p using Sym2.inductionOn with
    | _ a b =>
      simp only [tableSet, Set.mem_ofPred_eq, Equiv.symm_apply_apply, Sum.map_inl,
        Sym2.map_mk, table, decide_eq_true_eq]
      exact he _ _ _ _ (by simp [clip]) (by simp [clip])
  | inr i =>
    simp only [tableSet, Set.mem_ofPred_eq, Equiv.symm_apply_apply, Sum.map_inr,
      table, decide_eq_true_eq]
    exact hp _ _ (by simp [clip])

private def pairSet (p : Sym2 ℕ) : Set ℕ := {a | a ∈ p}

private theorem mem_pairSet (x a b : ℕ) : x ∈ pairSet s(a, b) ↔ x = a ∨ x = b :=
  Sym2.mem_iff

private theorem pairSet_injective : Function.Injective pairSet := by
  intro p q h
  induction p using Sym2.inductionOn with
  | _ a b =>
    induction q using Sym2.inductionOn with
    | _ c d =>
      have same (x : ℕ) : x = a ∨ x = b ↔ x = c ∨ x = d := by
        rw [← mem_pairSet, ← mem_pairSet, h]
      have ha := (same a).1 (Or.inl rfl)
      have hb := (same b).1 (Or.inr rfl)
      have hc := (same c).2 (Or.inl rfl)
      have hd := (same d).2 (Or.inr rfl)
      apply Sym2.eq.mpr
      rw [Sym2.rel_iff]
      grind

private theorem good_pairSet (p : Sym2 ℕ) : Good (pairSet p) := by
  induction p using Sym2.inductionOn with
  | _ a b =>
    have e : pairSet s(a, b) = {a} ∪ {b} := by
      ext x
      exact mem_pairSet x a b
    rw [e]
    exact good_union (good_singleton a) (good_singleton b)

private def Rest := {S : Set ℕ // Good S ∧ ∀ p : Sym2 ℕ, pairSet p ≠ S}

private def coatom (t : ℕ) : Rest := by
  refine ⟨{t}ᶜ, good_compl (good_singleton t), ?_⟩
  intro p
  induction p using Sym2.inductionOn with
  | _ a b =>
    intro h
    let z := max t (max a b) + 1
    have hz : z ∈ ({t} : Set ℕ)ᶜ := by
      change z ≠ t
      dsimp [z]
      omega
    rw [← h, mem_pairSet] at hz
    dsimp [z] at hz
    omega

private theorem coatom_injective : Function.Injective coatom := by
  intro a b h
  have hh : ({a} : Set ℕ)ᶜ = {b}ᶜ := congrArg Subtype.val h
  have hs : ({a} : Set ℕ) = {b} := by
    simpa using congrArg (fun S : Set ℕ => Sᶜ) hh
  have hm : a ∈ ({a} : Set ℕ) := rfl
  rwa [hs] at hm

private def restEquiv : ℕ ≃ Rest := by
  letI : Countable {S : Set ℕ // Good S} := good_countable
  letI : Countable Rest := Function.Injective.countable
    (f := fun s : Rest => (⟨s.1, s.2.1⟩ : {S : Set ℕ // Good S})) (by
      intro a b h
      exact Subtype.ext (congrArg (fun s : {S : Set ℕ // Good S} => s.1) h))
  letI : Infinite Rest := Infinite.of_injective coatom coatom_injective
  exact Classical.choice inferInstance

private def value (i : ℕ) : Set ℕ :=
  match splitIndex.symm i with
  | Sum.inl p => pairSet p
  | Sum.inr k => (restEquiv k).1

private theorem value_edge (a b : ℕ) : value (edge a b) = pairSet s(a, b) := by
  simp [value, edge]

private theorem value_plain (i : ℕ) : value (plain i) = (restEquiv i).1 := by
  simp [value, plain]

private theorem value_good (i : ℕ) : Good (value i) := by
  unfold value
  split
  · exact good_pairSet _
  · exact (restEquiv _).2.1

private theorem value_rep {S : Set ℕ} (h : Good S) : ∃ i, value i = S := by
  classical
  by_cases hp : ∃ p : Sym2 ℕ, pairSet p = S
  · obtain ⟨p, hp⟩ := hp
    exact ⟨splitIndex (.inl p), by simpa [value] using hp⟩
  · obtain ⟨i, hi⟩ := restEquiv.surjective ⟨S, h, fun p h' => hp ⟨p, h'⟩⟩
    exact ⟨plain i, (value_plain i).trans (congrArg Subtype.val hi)⟩

private theorem value_injective : Function.Injective value := by
  intro i j h
  apply splitIndex.symm.injective
  unfold value at h
  generalize splitIndex.symm i = p, splitIndex.symm j = q at *
  cases p with
  | inl p =>
    cases q with
    | inl q => exact congrArg Sum.inl (pairSet_injective h)
    | inr q => exact ((restEquiv q).2.2 p h).elim
  | inr p =>
    cases q with
    | inl q => exact ((restEquiv p).2.2 q h.symm).elim
    | inr q => exact congrArg Sum.inr (restEquiv.injective (Subtype.ext h))

private def endpoints (S : Set ℕ) : Set ℕ := {z | ∃ b, edge z b ∈ S}

private def gather (S : Set ℕ) : Set ℕ := {z | ∃ k ∈ S, z ∈ value k}

private theorem good_gather {S : Set ℕ} (h : Good S) : Good (gather S) := by
  classical
  obtain ⟨N, he, hp⟩ := h
  have htail (i : ℕ) (hi : N ≤ i) : plain i ∈ S ↔ plain N ∈ S :=
    hp _ _ (by omega)
  by_cases hn : plain N ∈ S
  · have hall : gather S = Set.univ := by
      ext z
      simp only [Set.mem_univ, iff_true]
      let f := fun t => restEquiv.symm (coatom t)
      have hf : Function.Injective f := restEquiv.symm.injective.comp coatom_injective
      obtain ⟨_, ⟨t, rfl⟩, ht⟩ :=
        (Set.infinite_range_of_injective hf).exists_notMem_finset
          (insert (f z) (Finset.range N))
      simp only [Finset.mem_insert, Finset.mem_range, not_or] at ht
      refine ⟨plain (f t), (htail _ (by omega)).2 hn, ?_⟩
      rw [value_plain]
      have hv : restEquiv (f t) = coatom t := restEquiv.apply_symm_apply _
      rw [hv]
      change z ≠ t
      exact fun heq => ht.1 (congrArg f heq.symm)
    rw [hall]
    exact good_eventual 0 (by simp)
  · have hedge : Good (endpoints S) := by
      apply good_eventual N
      intro z hz
      exact exists_congr fun b => he _ _ _ _ (by omega) rfl
    let D := (Finset.range N).filter (fun i => plain i ∈ S)
    have hD (i : ℕ) : i ∈ D ↔ plain i ∈ S := by
      simp only [D, Finset.mem_filter, Finset.mem_range]
      exact ⟨And.right, fun hi => ⟨by
        by_contra! hle
        exact hn ((htail _ hle).1 hi), hi⟩⟩
    have e : gather S = endpoints S ∪ {z | ∃ i ∈ D, z ∈ value (plain i)} := by
      ext z
      constructor
      · rintro ⟨k, hk, hz⟩
        obtain ⟨q, rfl⟩ := splitIndex.surjective k
        cases q with
        | inr i => exact Or.inr ⟨i, (hD i).2 hk, hz⟩
        | inl p =>
          induction p using Sym2.inductionOn with
          | _ a b =>
            change z ∈ value (edge a b) at hz
            rw [value_edge, mem_pairSet] at hz
            change edge a b ∈ S at hk
            rcases hz with rfl | rfl
            · exact Or.inl ⟨b, hk⟩
            · exact Or.inl ⟨a, (edge_eq.mpr (Or.inr ⟨rfl, rfl⟩)) ▸ hk⟩
      · rintro (⟨b, hb⟩ | ⟨i, hi, hz⟩)
        · exact ⟨edge z b, hb, by rw [value_edge, mem_pairSet]; exact Or.inl rfl⟩
        · exact ⟨plain i, (hD i).1 hi, hz⟩
    rw [e]
    exact good_union hedge (good_fin_union D _ fun i => value_good (plain i))

private def product (S T : Set ℕ) : Set ℕ :=
  {m | ∃ a b c, m = edge a b ∧ edge a c ∈ S ∧ edge c b ∈ T}

private theorem product_edge (S T : Set ℕ) (a b : ℕ) :
    edge a b ∈ product S T ↔
      (∃ c, edge a c ∈ S ∧ edge c b ∈ T) ∨ (∃ c, edge b c ∈ S ∧ edge c a ∈ T) := by
  unfold product
  simp only [Set.mem_ofPred_eq, edge_eq]
  aesop

private theorem good_product {S T : Set ℕ} (hs : Good S) (ht : Good T) :
    Good (product S T) := by
  obtain ⟨N, he, _⟩ := hs
  obtain ⟨M, ke, _⟩ := ht
  refine ⟨max N M, ?_, ?_⟩
  · intro a a' b b' ha hb
    rw [product_edge, product_edge]
    apply or_congr
    · exact exists_congr fun c => and_congr
        (he a a' c c (lower_cutoff (by omega) ha) rfl)
        (ke c c b b' rfl (lower_cutoff (by omega) hb))
    · exact exists_congr fun c => and_congr
        (he b b' c c (lower_cutoff (by omega) hb) rfl)
        (ke c c a a' rfl (lower_cutoff (by omega) ha))
  · intro i i' _
    simp only [product, Set.mem_ofPred_eq, Ne.symm (edge_ne_plain _ _ _),
      false_and, exists_const]

private inductive Obj where
  | point : ℕ → Obj
  | val : Set ℕ → Obj
  | single : ℕ → Obj
  | mix : ℕ → Set ℕ → Obj
  | entry : ℕ → Set ℕ → Obj
  | graph : Obj
  | dom : Obj

private def rel (x : Obj) : Obj → Prop
  | .point _ => False
  | .val S => ∃ n, x = .point n ∧ n ∈ S
  | .single i => x = .point i
  | .mix i S => x = .point i ∨ x = .val S
  | .entry i S => x = .single i ∨ x = .mix i S
  | .graph => ∃ i, x = .entry i (value i)
  | .dom => ∃ i, x = .point i

private theorem pair_all {x a b : Obj} (h : IsPair rel x a b) (t : Obj) :
    (∀ y, rel y x → rel t y) ↔ t = a := by
  obtain ⟨u, v, hx, hu, hv⟩ := h
  constructor
  · intro ht
    exact (hu t).1 (ht u ((hx u).2 (Or.inl rfl)))
  · intro ht y hy
    rcases (hx y).1 hy with rfl | rfl
    · exact (hu t).2 ht
    · exact (hv t).2 (Or.inl ht)

private theorem pair_any {x a b : Obj} (h : IsPair rel x a b) (t : Obj) :
    (∃ y, rel y x ∧ rel t y) ↔ t = a ∨ t = b := by
  obtain ⟨u, v, hx, hu, hv⟩ := h
  constructor
  · rintro ⟨y, hy, ht⟩
    rcases (hx y).1 hy with rfl | rfl
    · exact Or.inl ((hu t).1 ht)
    · exact (hv t).1 ht
  · intro ht
    exact ⟨v, (hx v).2 (Or.inr rfl), (hv t).2 ht⟩

private theorem pair_coords {x a b c d : Obj}
    (h : IsPair rel x a b) (h' : IsPair rel x c d) : a = c ∧ b = d := by
  have ha := (pair_all h' a).1 ((pair_all h a).2 rfl)
  subst c
  have hs (t : Obj) := (pair_any h t).symm.trans (pair_any h' t)
  have hb := (hs b).1 (Or.inr rfl)
  have hd := (hs d).2 (Or.inr rfl)
  grind

private theorem is_entry (i : ℕ) (S : Set ℕ) :
    IsPair rel (.entry i S) (.point i) (.val S) :=
  ⟨.single i, .mix i S, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

private theorem app_iff {a b : Obj} :
    JApp rel .graph a b ↔ ∃ i, a = .point i ∧ b = .val (value i) := by
  constructor
  · rintro ⟨x, ⟨i, rfl⟩, hx⟩
    exact ⟨i, pair_coords hx (is_entry i _)⟩
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨.entry i _, ⟨i, rfl⟩, is_entry i _⟩

private theorem point_app {i : ℕ} {b : Obj} :
    JApp rel .graph (.point i) b ↔ b = .val (value i) := by
  simp [app_iff]

private theorem at_point (i : ℕ) (S : Set ℕ) :
    rel (.point i) (.val S) ↔ i ∈ S := by
  simp [rel]

private theorem image_of_good {S : Set ℕ} (h : Good S) :
    ∃ k, rel k .dom ∧ JApp rel .graph k (.val S) := by
  obtain ⟨i, hi⟩ := value_rep h
  exact ⟨.point i, ⟨i, rfl⟩, point_app.2 (congrArg Obj.val hi.symm)⟩

private theorem edge_members (a b : ℕ) (t : Obj) :
    rel t (.val (value (edge a b))) ↔ t = .point a ∨ t = .point b := by
  rw [value_edge]
  change (∃ i, t = .point i ∧ i ∈ pairSet s(a, b)) ↔ _
  simp only [mem_pairSet]
  aesop

private theorem app_edge (k a b : Obj) :
    (∃ v, JApp rel .graph k v ∧ (∀ t, rel t v ↔ t = a ∨ t = b)) ↔
      ∃ i j, a = .point i ∧ b = .point j ∧ k = .point (edge i j) := by
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨n, rfl, rfl⟩ := app_iff.1 hv
    obtain ⟨i, rfl, _⟩ := (h a).2 (Or.inl rfl)
    obtain ⟨j, rfl, _⟩ := (h b).2 (Or.inr rfl)
    refine ⟨i, j, rfl, rfl, congrArg Obj.point (value_injective ?_)⟩
    ext z
    exact (at_point z _).symm.trans
      ((h (.point z)).trans ((edge_members i j (.point z)).symm.trans (at_point z _)))
  · rintro ⟨i, j, rfl, rfl, rfl⟩
    exact ⟨.val _, point_app.2 rfl, edge_members i j⟩

private theorem model_field : FieldProp rel .graph .dom := by
  rintro _ ⟨i, rfl⟩
  exact ⟨.point i, ⟨i, rfl⟩, .val (value i), fun _ ⟨n, hn, _⟩ => ⟨n, hn⟩,
    is_entry i _⟩

private theorem model_ext : ExtProp rel .graph .dom := by
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ va vb hva hvb h
  obtain rfl := point_app.1 hva
  obtain rfl := point_app.1 hvb
  apply congrArg Obj.val
  ext n
  exact (at_point n _).symm.trans ((h (.point n)).trans (at_point n _))

private theorem model_func : FuncProp rel .graph .dom := by
  rintro _ ⟨i, rfl⟩
  exact ⟨.val (value i), point_app.2 rfl, fun _ h => point_app.1 h⟩

private theorem model_singletons : SingletonsProp rel .graph .dom := by
  rintro _ ⟨i, rfl⟩
  exact ⟨.val {i}, by intro x; simp [rel], image_of_good (good_singleton i)⟩

private theorem model_compl : ComplementsProp rel .graph .dom := by
  rintro _ ⟨i, rfl⟩
  refine ⟨.val (value i)ᶜ, ?_, image_of_good (good_compl (value_good i))⟩
  intro x
  simp only [point_app]
  constructor
  · rintro ⟨n, rfl, hn⟩
    exact ⟨⟨n, rfl⟩, .val _, rfl, fun h => hn ((at_point n _).1 h)⟩
  · rintro ⟨⟨n, rfl⟩, v, rfl, hn⟩
    exact ⟨n, rfl, fun h => hn ((at_point n _).2 h)⟩

private theorem model_union : BinUnionProp rel .graph .dom := by
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  refine ⟨.val (value i ∪ value j), ?_, image_of_good (good_union (value_good i) (value_good j))⟩
  intro x
  simp only [point_app, exists_eq_left]
  change (∃ n, x = .point n ∧ (n ∈ value i ∨ n ∈ value j)) ↔
    (∃ n, x = .point n ∧ n ∈ value i) ∨ (∃ n, x = .point n ∧ n ∈ value j)
  aesop

private theorem model_gather : SetUnionProp rel .graph .dom := by
  rintro _ ⟨i, rfl⟩
  refine ⟨.val (gather (value i)), ?_, image_of_good (good_gather (value_good i))⟩
  intro z
  constructor
  · rintro ⟨n, rfl, k, hk, hn⟩
    exact ⟨.point k, .val _, .val _, point_app.2 rfl, ⟨k, rfl, hk⟩,
      point_app.2 rfl, ⟨n, rfl, hn⟩⟩
  · rintro ⟨m, jx, jm, hjx, hm, hjm, hz⟩
    obtain rfl := point_app.1 hjx
    obtain ⟨k, rfl, hk⟩ := hm
    obtain rfl := point_app.1 hjm
    obtain ⟨n, rfl, hn⟩ := hz
    exact ⟨n, rfl, k, hk, hn⟩

private theorem model_product : UnordRelProdProp rel .graph .dom := by
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  refine ⟨.val (product (value i) (value j)), ?_,
    image_of_good (good_product (value_good i) (value_good j))⟩
  intro m
  constructor
  · rintro ⟨n, rfl, a, b, c, rfl, ha, hb⟩
    exact ⟨.point (edge a c), .point (edge c b), .point a, .point b, .point c,
      .val _, .val _, .val _, .val _, .val _,
      point_app.2 rfl, point_app.2 rfl, (at_point _ _).2 ha, (at_point _ _).2 hb,
      point_app.2 rfl, edge_members a c, point_app.2 rfl, edge_members c b,
      point_app.2 rfl, edge_members a b⟩
  · rintro ⟨k, l, a, b, c, jx, jy, jk, jl, jm, hjx, hjy, hk, hl, hjk, hkp, hjl, hlp, hjm, hmp⟩
    obtain rfl := point_app.1 hjx
    obtain rfl := point_app.1 hjy
    obtain ⟨a', c', rfl, rfl, rfl⟩ := (app_edge k a c).1 ⟨jk, hjk, hkp⟩
    obtain ⟨c'', b', hc, rfl, rfl⟩ := (app_edge l (.point c') b).1 ⟨jl, hjl, hlp⟩
    obtain rfl := Obj.point.inj hc
    obtain ⟨a'', b'', ha, hb, rfl⟩ := (app_edge m (.point a') (.point b')).1 ⟨jm, hjm, hmp⟩
    obtain rfl := Obj.point.inj ha
    obtain rfl := Obj.point.inj hb
    exact ⟨edge a' b', rfl, a', b', c', rfl, (at_point _ _).1 hk, (at_point _ _).1 hl⟩

private theorem model_injective : InjectiveOnA rel .graph .dom := by
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ a b ha hb h
  obtain rfl := point_app.1 ha
  obtain rfl := point_app.1 hb
  exact congrArg Obj.point (value_injective (Obj.val.inj h))

theorem model :
    ∃ (M : Type) (mem : M → M → Prop) (j A : M),
      (∃ a : M, mem a A) ∧
      FieldProp mem j A ∧ ExtProp mem j A ∧ FuncProp mem j A ∧
      SingletonsProp mem j A ∧ ComplementsProp mem j A ∧ BinUnionProp mem j A ∧
      SetUnionProp mem j A ∧ UnordRelProdProp mem j A ∧ InjectiveOnA mem j A :=
  ⟨Obj, rel, .graph, .dom, ⟨.point 0, 0, rfl⟩,
    model_field, model_ext, model_func, model_singletons, model_compl, model_union,
    model_gather, model_product, model_injective⟩

end
end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_311670.main := by
  exact OMA_Helpers.model

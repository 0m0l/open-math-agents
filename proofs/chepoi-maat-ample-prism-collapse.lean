import OMAStatements.S_chepoi_maat_ample_prism_collapse
import Mathlib

open OMA.S_chepoi_maat_ample_prism_collapse

namespace ChepoiMaat
universe u v
variable {ι : Type u} {A : ι → Type v}

def Amp (S : Set (∀ i, A i)) : Prop :=
  ∀ r : ∀ i, Setoid (A i), (∀ c : ∀ i, A i, ∃ x ∈ S, ∀ i, r i (x i) (c i)) →
    ∃ B : Box A, vertices B ⊆ S ∧ ∀ i c, ∃ b ∈ (B i).val, r i b c ∧
      ∀ b' ∈ (B i).val, r i b' c → b' = b

theorem amp_of_ample {S : Set (∀ i, A i)} (h : Ample S) : Amp S := by
  intro r hr
  obtain ⟨B, hB, hT⟩ := h (fun i => ⟨(r i).classes, Setoid.isPartition_classes _⟩) (by
    intro C hC
    have hC' : ∀ i, ∃ y, C i = {x | r i x y} := hC
    choose c hc using hC'
    obtain ⟨x, hx, hxc⟩ := hr c
    refine ⟨x, hx, fun i => ?_⟩
    rw [hc i]
    exact hxc i)
  refine ⟨B, hB, fun i c => ?_⟩
  obtain ⟨b, ⟨h1, h2⟩, h3⟩ := hT i {x | r i x c} ((r i).mem_classes c)
  exact ⟨b, h2, h1, fun b' hb' hr' => h3 b' ⟨hr', hb'⟩⟩

theorem amp_delete {S : Set (∀ i, A i)} (h : Amp S) (p : Σ i, A i) :
    Amp {x | x ∈ S ∧ ∀ i, (⟨i, x i⟩ : Σ i, A i) ≠ p} := by
  classical
  intro r hr
  obtain ⟨B, hB, hT⟩ := h r (fun c => by
    obtain ⟨x, hx, h2⟩ := hr c
    exact ⟨x, hx.1, h2⟩)
  by_cases hp : ∃ x ∈ vertices B, ∃ i, (⟨i, x i⟩ : Σ i, A i) = p
  swap
  · refine ⟨B, fun x hx => ⟨hB hx, fun i hi => hp ⟨x, hx, i, hi⟩⟩, hT⟩
  obtain ⟨z, hz, j, rfl⟩ := hp
  let r' : ∀ i, Setoid (A i) := fun i =>
    { r := fun x y => r i x y ∧ ((⟨i, x⟩ : Σ i, A i) = ⟨j, z j⟩ ↔ (⟨i, y⟩ : Σ i, A i) = ⟨j, z j⟩)
      iseqv := ⟨fun x => ⟨(r i).refl' x, Iff.rfl⟩,
        fun h => ⟨(r i).symm' h.1, h.2.symm⟩,
        fun h h' => ⟨(r i).trans' h.1 h'.1, h.2.trans h'.2⟩⟩ }
  have hr' : ∀ i x y, r' i x y ↔ (r i x y ∧ ((⟨i, x⟩ : Σ i, A i) = ⟨j, z j⟩ ↔ (⟨i, y⟩ : Σ i, A i) = ⟨j, z j⟩)) :=
    fun i x y => Iff.rfl
  obtain ⟨B', hB', hT'⟩ := h r' (fun c => by
    by_cases hc : ∀ i, (⟨i, c i⟩ : Σ i, A i) ≠ ⟨j, z j⟩
    · obtain ⟨x, hx, h2⟩ := hr c
      exact ⟨x, hx.1, fun i => (hr' _ _ _).2 ⟨h2 i, iff_of_false (hx.2 i) (hc i)⟩⟩
    · push Not at hc
      obtain ⟨i, hi⟩ := hc
      obtain rfl : i = j := congrArg Sigma.fst hi
      have hci : c i = z i := by simpa using hi
      choose b hb1 hb2 hb3 using hT
      refine ⟨fun k => if (⟨k, c k⟩ : Σ i, A i) = ⟨i, z i⟩ then c k else b k (c k), hB ?_, ?_⟩
      · intro k
        by_cases hk : (⟨k, c k⟩ : Σ i, A i) = ⟨i, z i⟩
        · simp only [hk, if_true]
          obtain rfl : k = i := congrArg Sigma.fst hk
          rw [hci]; exact hz k
        · simp only [hk, if_false]
          exact hb1 k _
      · intro k
        by_cases hk : (⟨k, c k⟩ : Σ i, A i) = ⟨i, z i⟩
        · simp only [hk, if_true]
          exact (r' k).refl' _
        · simp only [hk, if_false]
          refine (hr' _ _ _).2 ⟨hb2 k _, iff_of_false (fun h => ?_) hk⟩
          obtain rfl : k = i := congrArg Sigma.fst h
          exact hk hi)
  have key : ∀ i c, ∃ b ∈ (B' i).val, (⟨i, b⟩ : Σ i, A i) ≠ ⟨j, z j⟩ ∧ r i b c ∧
      ∀ b' ∈ (B' i).val, (⟨i, b'⟩ : Σ i, A i) ≠ ⟨j, z j⟩ → r i b' c → b' = b := by
    intro i c
    obtain ⟨x, hx, hxc⟩ := hr (Function.update z i c)
    have h1 := hxc i
    rw [Function.update_self] at h1
    obtain ⟨b, hb, hbr, hbu⟩ := hT' i (x i)
    rw [hr'] at hbr
    refine ⟨b, hb, fun h => hx.2 i (hbr.2.1 h), (r i).trans' hbr.1 h1, fun b' hb' hn hr1 => ?_⟩
    exact hbu b' hb' ((hr' _ _ _).2 ⟨(r i).trans' hr1 ((r i).symm' h1), iff_of_false hn (hx.2 i)⟩)
  refine ⟨fun i => ⟨{x | x ∈ (B' i).val ∧ (⟨i, x⟩ : Σ i, A i) ≠ ⟨j, z j⟩}, ?_⟩, ?_, ?_⟩
  · obtain ⟨b, hb, hb', _⟩ := key i (z i)
    exact ⟨b, hb, hb'⟩
  · intro x hx
    exact ⟨hB' fun i => (hx i).1, fun i => (hx i).2⟩
  · intro i c
    obtain ⟨b, hb, hb', h3, h4⟩ := key i c
    exact ⟨b, ⟨hb, hb'⟩, h3, fun b' h5 h6 => h4 b' h5.1 h5.2 h6⟩

theorem amp_delete_finset {S : Set (∀ i, A i)} (h : Amp S) (F : Set (Σ i, A i)) (hF : F.Finite) :
    Amp {x | x ∈ S ∧ ∀ p ∈ F, ∀ i, (⟨i, x i⟩ : Σ i, A i) ≠ p} := by
  induction F, hF using Set.Finite.induction_on with
  | empty => simpa using h
  | @insert a s _ _ ih =>
    convert amp_delete ih a using 1
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, forall_eq_or_imp]
    tauto

def sg {i : ι} (a : A i) : {B : Set (A i) // B.Nonempty} := ⟨{a}, Set.singleton_nonempty a⟩

variable [DecidableEq ι]

theorem mem_vertices_update {D : Box A} {i : ι} {H : {B : Set (A i) // B.Nonempty}} {y : ∀ i, A i} :
    y ∈ vertices (Function.update D i H) ↔ y i ∈ H.val ∧ ∀ j, j ≠ i → y j ∈ (D j).val := by
  constructor
  · intro h
    refine ⟨by simpa using h i, fun j hj => by simpa [hj] using h j⟩
  · rintro ⟨h1, h2⟩ j
    by_cases hj : j = i
    · subst hj; simpa using h1
    · simpa [hj] using h2 j hj

theorem fiber_nonempty [Finite (Σ i, A i)] {S : Set (∀ i, A i)} (h : Amp S) (i : ι) (a : A i)
    (D : Box A) (hDi : D i = sg a)
    (hD : ∀ y ∈ vertices D, ∃ t, Function.update y i t ∈ S) :
    ∃ t, vertices (Function.update D i (sg t)) ⊆ S := by
  classical
  have h2 := amp_delete_finset h {p | p.1 ≠ i ∧ p.2 ∉ (D p.1).val} (Set.toFinite _)
  have hmem : ∀ x, x ∈ {x | x ∈ S ∧ ∀ p ∈ {p : Σ i, A i | p.1 ≠ i ∧ p.2 ∉ (D p.1).val},
      ∀ i, (⟨i, x i⟩ : Σ i, A i) ≠ p} ↔ x ∈ S ∧ ∀ j, j ≠ i → x j ∈ (D j).val := by
    intro x
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun j hj => ?_⟩
      by_contra hc
      exact h2 ⟨j, x j⟩ ⟨hj, hc⟩ j rfl
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rintro p ⟨hp1, hp2⟩ k rfl
      exact hp2 (h2 k hp1)
  have hd : ∀ k, ∃ d, d ∈ (D k).val := fun k => (D k).2
  choose d hd using hd
  let f : ∀ k, A k → A k := fun k x => if x ∈ (D k).val then x else d k
  have f1 : ∀ k x, f k x ∈ (D k).val := by
    intro k x
    by_cases hx : x ∈ (D k).val
    · simpa [f, hx] using hx
    · simpa [f, hx] using hd k
  have f2 : ∀ k, ∀ x ∈ (D k).val, f k x = x := by
    intro k x hx
    simp [f, hx]
  have f3 : ∀ x, f i x = a := by
    intro x
    have := f1 i x
    rw [hDi] at this
    exact this
  obtain ⟨B, hB, hT⟩ := h2 (fun k => Setoid.ker (f k)) (by
    intro c
    obtain ⟨t, ht⟩ := hD (fun k => f k (c k)) (fun k => f1 k _)
    refine ⟨_, (hmem _).2 ⟨ht, fun j hj => ?_⟩, fun j => ?_⟩
    · rw [Function.update_of_ne hj]; exact f1 _ _
    · change f j _ = f j _
      by_cases hj : j = i
      · subst hj; rw [f3, f3]
      · rw [Function.update_of_ne hj]; exact f2 _ _ (f1 _ _))
  have hb : ∀ k, ∃ b, b ∈ (B k).val := fun k => (B k).2
  choose b hb using hb
  have hBD : ∀ j, j ≠ i → ∀ x ∈ (B j).val, x ∈ (D j).val := by
    intro j hj x hx
    have : Function.update b j x ∈ vertices B := by
      intro k
      by_cases hk : k = j
      · subst hk; simpa using hx
      · simpa [hk] using hb k
    simpa using ((hmem _).1 (hB this)).2 j hj
  refine ⟨b i, fun y hy => ?_⟩
  rw [mem_vertices_update] at hy
  refine ((hmem y).1 (hB fun k => ?_)).1
  by_cases hk : k = i
  · subst hk
    have : y k = b k := hy.1
    rw [this]; exact hb k
  · obtain ⟨x, hx, hxr, _⟩ := hT k (y k)
    have hxr' : f k x = f k (y k) := hxr
    rw [f2 k x (hBD k hk x hx), f2 k _ (hy.2 k hk)] at hxr'
    rw [← hxr']; exact hx

theorem amp_proj {S : Set (∀ i, A i)} (h : Amp S) (i : ι) (a : A i) :
    Amp {x | x i = a ∧ ∃ t, Function.update x i t ∈ S} := by
  intro r hr
  obtain ⟨B, hB, hT⟩ := h r (by
    intro c
    obtain ⟨x, ⟨hx1, t, ht⟩, hx2⟩ := hr c
    refine ⟨_, ht, fun j => ?_⟩
    by_cases hj : j = i
    · subst hj
      obtain ⟨x', ⟨hx1', _⟩, hx2'⟩ := hr (Function.update c j t)
      have h1 := hx2' j
      have h2 := hx2 j
      rw [Function.update_self, hx1'] at h1
      rw [hx1] at h2
      rw [Function.update_self]
      exact (r j).trans' ((r j).symm' h1) h2
    · rw [Function.update_of_ne hj]; exact hx2 j)
  refine ⟨Function.update B i (sg a), fun y hy => ?_, fun j c => ?_⟩
  · rw [mem_vertices_update] at hy
    obtain ⟨t, ht⟩ := (B i).2
    refine ⟨hy.1, t, hB fun j => ?_⟩
    by_cases hj : j = i
    · subst hj; simpa using ht
    · simpa [hj] using hy.2 j hj
  · by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      refine ⟨a, rfl, ?_, fun b' hb' _ => hb'⟩
      obtain ⟨b, _⟩ := (B j).2
      have hb : ∀ k, ∃ b, b ∈ (B k).val := fun k => (B k).2
      choose b hb using hb
      obtain ⟨x', ⟨hx1', _⟩, hx2'⟩ := hr (Function.update b j c)
      have h1 := hx2' j
      rwa [Function.update_self, hx1'] at h1
    · rw [Function.update_of_ne hj]; exact hT j c

omit [DecidableEq ι] in
theorem matching (m : Box A → Box A) :
    ∀ (n : ℕ) (U : Finset (Box A)) (K : Set (Box A)), U.card = n →
      (∀ s ∈ U, s ∈ K ∧ m s ∈ K ∧ s ⋖ m s ∧ m s ∉ U) →
      (∀ s ∈ U, ∀ s' ∈ U, m s = m s' → s = s') →
      (∀ s ∈ U, ∀ r ∈ K, s ≤ r → r ≤ m s ∨ ∃ s' ∈ U, s < s' ∧ (r = s' ∨ r = m s')) →
      Relation.ReflTransGen ElementaryCollapse K (K \ {r | ∃ s ∈ U, r = s ∨ r = m s}) := by
  classical
  intro n
  induction n with
  | zero =>
    intro U K hU _ _ _
    rw [Finset.card_eq_zero] at hU
    subst hU
    have : K \ {r | ∃ s ∈ (∅ : Finset (Box A)), r = s ∨ r = m s} = K := by
      ext x; simp
    rw [this]
  | succ n ih =>
    intro U K hU h1 h2 h3
    have hne : U.Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨s, hs⟩ := Finset.exists_maximal hne
    have hsU : s ∈ U := hs.prop
    have hmax : ∀ s' ∈ U, ¬ s < s' := fun s' h => hs.not_gt h
    obtain ⟨a1, a2, a3, a4⟩ := h1 s hsU
    have step : ElementaryCollapse K (K \ {s, m s}) := by
      refine ⟨s, a1, m s, a2, a3, fun r hr hsr => ?_, rfl⟩
      rcases h3 s hsU r hr hsr with h | ⟨s', hs', hlt, _⟩
      · exact h
      · exact absurd hlt (hmax s' hs')
    have := ih (U.erase s) (K \ {s, m s}) (by rw [Finset.card_erase_of_mem hsU]; omega)
      (by
        intro s1 hs1
        rw [Finset.mem_erase] at hs1
        obtain ⟨b1, b2, b3, b4⟩ := h1 s1 hs1.2
        refine ⟨⟨b1, ?_⟩, ⟨b2, ?_⟩, b3, fun h => b4 (Finset.mem_of_mem_erase h)⟩
        · rintro (h | h)
          · exact hs1.1 h
          · exact a4 (h ▸ hs1.2)
        · rintro (h | h)
          · exact b4 (h ▸ hsU)
          · exact hs1.1 (h2 _ hs1.2 _ hsU h))
      (fun x hx y hy => h2 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
      (by
        intro s1 hs1 r hr hle
        rcases h3 s1 (Finset.mem_of_mem_erase hs1) r hr.1 hle with h | ⟨s', hs', hlt, h⟩
        · exact Or.inl h
        · refine Or.inr ⟨s', Finset.mem_erase.2 ⟨?_, hs'⟩, hlt, h⟩
          rintro rfl
          exact hr.2 h)
    refine Relation.ReflTransGen.head step ?_
    convert this using 1
    ext r
    simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.mem_erase]
    constructor
    · rintro ⟨hr, hn⟩
      exact ⟨⟨hr, fun h => hn ⟨s, hsU, h⟩⟩, fun ⟨s', hs', h⟩ => hn ⟨s', hs'.2, h⟩⟩
    · rintro ⟨⟨hr, hn⟩, hn'⟩
      refine ⟨hr, fun ⟨s', hs', h⟩ => ?_⟩
      by_cases he : s' = s
      · subst he; exact hn h
      · exact hn' ⟨s', ⟨he, hs'⟩, h⟩

theorem cov_insert (B : Box A) (i : ι) (t : A i) (ht : t ∉ (B i).val) :
    B ⋖ Function.update B i ⟨insert t (B i).val, Set.insert_nonempty _ _⟩ := by
  constructor
  · refine lt_of_le_not_ge (fun j => ?_) (fun h => ht ?_)
    · by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact Set.subset_insert _ _
      · rw [Function.update_of_ne hj]
    · have := h i
      rw [Function.update_self] at this
      exact this (Set.mem_insert _ _)
  · intro c h1 h2
    by_cases hc : t ∈ (c i).val
    · refine h2.not_ge fun j => ?_
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact Set.insert_subset hc (h1.le j)
      · rw [Function.update_of_ne hj]; exact h1.le j
    · refine h1.not_ge fun j => ?_
      have := h2.le j
      by_cases hj : j = i
      · subst hj; rw [Function.update_self] at this
        intro x hx
        rcases this hx with h | h
        · exact absurd (h ▸ hx) hc
        · exact h
      · rwa [Function.update_of_ne hj] at this

theorem cov_update {σ τ : Box A} (h : σ ⋖ τ) (i : ι) (hi : σ i = τ i)
    (H : {B : Set (A i) // B.Nonempty}) :
    Function.update σ i H ⋖ Function.update τ i H := by
  constructor
  · refine lt_of_le_not_ge (fun j => ?_) (fun h' => h.lt.not_ge fun j => ?_)
    · by_cases hj : j = i
      · subst hj; simp
      · simpa [hj] using h.le j
    · by_cases hj : j = i
      · subst hj; exact hi.ge
      · simpa [hj] using h' j
  · intro c h1 h2
    have hci : c i = H := le_antisymm (by simpa using h2.le i) (by simpa using h1.le i)
    refine h.2 (c := Function.update c i (σ i)) ?_ ?_
    · refine lt_of_le_not_ge (fun j => ?_) (fun h' => h1.not_ge fun j => ?_)
      · by_cases hj : j = i
        · subst hj; simp
        · simpa [hj] using h1.le j
      · by_cases hj : j = i
        · subst hj; simp [hci]
        · simpa [hj] using h' j
    · refine lt_of_le_not_ge (fun j => ?_) (fun h' => h2.not_ge fun j => ?_)
      · by_cases hj : j = i
        · subst hj; simp [hi]
        · simpa [hj] using h2.le j
      · by_cases hj : j = i
        · subst hj; simp [hci]
        · simpa [hj] using h' j

theorem upd_le (σ : Box A) (i : ι) {H H' : {B : Set (A i) // B.Nonempty}} :
    Function.update σ i H ≤ Function.update σ i H' ↔ H.val ⊆ H'.val := by
  constructor
  · intro h; simpa using h i
  · intro h j
    by_cases hj : j = i
    · subst hj; simpa using h
    · simp [hj]

theorem pass1 [Finite (Box A)] (K : Set (Box A)) (σ : Box A) (i : ι) (t : A i) (G F : Set (A i))
    (htG : t ∈ G) (htF : t ∈ F)
    (hK : ∀ H, Function.update σ i H ∈ K ↔ H.val ⊆ F)
    (hup : ∀ H : {B : Set (A i) // B.Nonempty}, ¬ H.val ⊆ G → ∀ ρ ∈ K,
      Function.update σ i H ≤ ρ → ρ = Function.update σ i (ρ i)) :
    Relation.ReflTransGen ElementaryCollapse K
      (K \ {B | B = Function.update σ i (B i) ∧ ¬ (B i).val ⊆ G}) := by
  classical
  let m : Box A → Box A := fun B =>
    Function.update B i ⟨insert t (B i).val, Set.insert_nonempty _ _⟩
  let U : Finset (Box A) := (Set.toFinite {B : Box A | B = Function.update σ i (B i) ∧
    ¬ (B i).val ⊆ G ∧ t ∉ (B i).val ∧ (B i).val ⊆ F}).toFinset
  have hU : ∀ B, B ∈ U ↔ B = Function.update σ i (B i) ∧
    ¬ (B i).val ⊆ G ∧ t ∉ (B i).val ∧ (B i).val ⊆ F := by intro B; simp [U]
  have hmi : ∀ B, (m B i).val = insert t (B i).val := by intro B; simp [m]
  have hmu : ∀ B, B = Function.update σ i (B i) → m B = Function.update σ i (m B i) := by
    intro B hB
    simp only [m, Function.update_self]
    conv_lhs => rw [hB]
    simp
  have ext' : ∀ B B' : Box A, B = Function.update σ i (B i) → B' = Function.update σ i (B' i) →
      (B i).val = (B' i).val → B = B' := by
    intro B B' h1 h2 h3
    rw [h1, h2, Subtype.ext h3]
  -- lower partner of a cell containing t
  have low : ∀ r ∈ K, r = Function.update σ i (r i) → ¬ (r i).val ⊆ G → t ∈ (r i).val →
      ∃ s ∈ U, r = m s ∧ (s i).val = (r i).val \ {t} := by
    intro r hr h1 h2 h3
    have hrF : (r i).val ⊆ F := by rw [h1] at hr; exact (hK _).1 hr
    obtain ⟨x, hx, hxG⟩ := Set.not_subset.1 h2
    have hxt : x ≠ t := by rintro rfl; exact hxG htG
    let s : Box A := Function.update σ i ⟨(r i).val \ {t}, ⟨x, hx, hxt⟩⟩
    have hsi : (s i).val = (r i).val \ {t} := by simp [s]
    have hs : s = Function.update σ i (s i) := by simp [s]
    refine ⟨s, (hU s).2 ⟨hs, ?_, ?_, ?_⟩, ?_, hsi⟩
    · rw [hsi]; exact fun h => hxG (h ⟨hx, hxt⟩)
    · rw [hsi]; exact fun h => h.2 rfl
    · rw [hsi]; exact fun y hy => hrF hy.1
    · refine ext' _ _ h1 (hmu s hs) ?_
      rw [hmi, hsi, Set.insert_diff_singleton, Set.insert_eq_of_mem h3]
  have main := matching m U.card U K rfl
    (by
      intro s hs
      obtain ⟨h1, h2, h3, h4⟩ := (hU s).1 hs
      refine ⟨?_, ?_, cov_insert s i t h3, fun h => ?_⟩
      · rw [h1]; exact (hK _).2 h4
      · rw [hmu s h1, hK, hmi]; exact Set.insert_subset htF h4
      · have := ((hU _).1 h).2.2.1
        rw [hmi] at this
        exact this (Set.mem_insert _ _))
    (by
      intro s hs s' hs' h
      obtain ⟨h1, h2, h3, h4⟩ := (hU s).1 hs
      obtain ⟨h1', h2', h3', h4'⟩ := (hU s').1 hs'
      refine ext' _ _ h1 h1' ?_
      have := congrArg (fun B : Box A => (B i).val \ {t}) h
      simp only [hmi] at this
      rwa [Set.insert_diff_self_of_notMem h3, Set.insert_diff_self_of_notMem h3'] at this)
    (by
      intro s hs r hr hle
      obtain ⟨h1, h2, h3, h4⟩ := (hU s).1 hs
      have hr1 : r = Function.update σ i (r i) := hup (s i) h2 r hr (by rw [← h1]; exact hle)
      have hle' : (s i).val ⊆ (r i).val := hle i
      have hrG : ¬ (r i).val ⊆ G := fun h => h2 (hle'.trans h)
      by_cases ht : t ∈ (r i).val
      · obtain ⟨s', hs', hrs, hsi'⟩ := low r hr hr1 hrG ht
        have hss : s ≤ s' := by
          rw [h1, ((hU s').1 hs').1, upd_le, hsi']
          exact fun x hx => ⟨hle' hx, fun h => h3 (h ▸ hx)⟩
        rcases hss.eq_or_lt with h | h
        · left; rw [hrs, h]
        · right; exact ⟨s', hs', h, Or.inr hrs⟩
      · rcases hle.eq_or_lt with h | h
        · left; rw [← h]; exact (cov_insert s i t h3).le
        · right
          refine ⟨r, (hU r).2 ⟨hr1, hrG, ht, ?_⟩, h, Or.inl rfl⟩
          rw [hr1] at hr; exact (hK _).1 hr)
  convert main using 1
  ext r
  simp only [Set.mem_diff, Set.mem_setOf_eq]
  refine and_congr_right fun hr => not_congr ⟨?_, ?_⟩
  · rintro ⟨h1, h2⟩
    by_cases ht : t ∈ (r i).val
    · obtain ⟨s', hs', hrs, _⟩ := low r hr h1 h2 ht
      exact ⟨s', hs', Or.inr hrs⟩
    · refine ⟨r, (hU r).2 ⟨h1, h2, ht, ?_⟩, Or.inl rfl⟩
      rw [h1] at hr; exact (hK _).1 hr
  · rintro ⟨s, hs, rfl | rfl⟩
    · exact ⟨((hU _).1 hs).1, ((hU _).1 hs).2.1⟩
    · refine ⟨hmu s ((hU _).1 hs).1, fun h => ((hU _).1 hs).2.1 ?_⟩
      rw [hmi] at h
      exact (Set.subset_insert _ _).trans h

/-- fibre over a base box -/
def Fb (S : Set (∀ i, A i)) (i : ι) (D : Box A) : Set (A i) :=
  {t | vertices (Function.update D i (sg t)) ⊆ S}

theorem sub_iff (S : Set (∀ i, A i)) (i : ι) (D : Box A) (H : {B : Set (A i) // B.Nonempty}) :
    vertices (Function.update D i H) ⊆ S ↔ H.val ⊆ Fb S i D := by
  constructor
  · intro h t ht y hy
    rw [mem_vertices_update] at hy
    refine h (mem_vertices_update.2 ⟨?_, hy.2⟩)
    have : y i = t := hy.1
    rw [this]; exact ht
  · intro h y hy
    rw [mem_vertices_update] at hy
    exact h hy.1 (mem_vertices_update.2 ⟨rfl, hy.2⟩)

theorem Fb_anti (S : Set (∀ i, A i)) (i : ι) {D D' : Box A} (h : D ≤ D') :
    Fb S i D' ⊆ Fb S i D := by
  intro t ht y hy
  rw [mem_vertices_update] at hy
  exact ht (mem_vertices_update.2 ⟨hy.1, fun j hj => h j (hy.2 j hj)⟩)

def Lf (S : Set (∀ i, A i)) (i : ι) (a : A i) (K : Set (Box A)) : Set (Box A) :=
  {B | vertices B ⊆ S ∧ Function.update B i (sg a) ∈ K}

theorem lift_step [Finite (Box A)] (S : Set (∀ i, A i)) (i : ι) (a : A i) (K K' : Set (Box A))
    (hK : ∀ D ∈ K, D i = sg a) (hF : ∀ D ∈ K, (Fb S i D).Nonempty)
    (h : ElementaryCollapse K K') :
    Relation.ReflTransGen ElementaryCollapse (Lf S i a K) (Lf S i a K') := by
  classical
  obtain ⟨σ, hσ, τ, hτ, hcov, hfree, rfl⟩ := h
  have eσ : Function.update σ i (sg a) = σ := by rw [← hK σ hσ]; simp
  have eτ : Function.update τ i (sg a) = τ := by rw [← hK τ hτ]; simp
  have back : ∀ (r D : Box A), Function.update r i (sg a) = D → r = Function.update D i (r i) := by
    rintro r D rfl; simp
  have sb : ∀ r ∈ Lf S i a K, ∀ D, r = Function.update D i (r i) → (r i).val ⊆ Fb S i D := by
    intro r hr D hD
    rw [← sub_iff, ← hD]; exact hr.1
  have two : ∀ (H : {B : Set (A i) // B.Nonempty}), ∀ r ∈ Lf S i a K, Function.update σ i H ≤ r →
      r = Function.update σ i (r i) ∨ r = Function.update τ i (r i) := by
    intro H r hr hle
    have h1 : σ ≤ Function.update r i (sg a) := by
      intro j
      by_cases hj : j = i
      · subst hj; simp [hK σ hσ]
      · simpa [hj] using hle j
    have h2 := hfree _ hr.2 h1
    rcases hcov.eq_or_eq h1 h2 with h | h
    · exact Or.inl (back _ _ h)
    · exact Or.inr (back _ _ h)
  obtain ⟨t, ht⟩ := hF τ hτ
  have hanti := Fb_anti S i hcov.le
  have p1 := pass1 (Lf S i a K) σ i t (Fb S i τ) (Fb S i σ) ht (hanti ht)
    (by
      intro H
      rw [← sub_iff]
      constructor
      · exact fun h => h.1
      · intro h
        refine ⟨h, ?_⟩
        rw [Function.update_idem, eσ]; exact hσ)
    (by
      intro H hH r hr hle
      rcases two H r hr hle with h | h
      · exact h
      · refine absurd ?_ hH
        have h1 : H.val ⊆ (r i).val := by simpa using hle i
        exact h1.trans (sb r hr τ h))
  refine p1.trans ?_
  let m : Box A → Box A := fun B => Function.update τ i (B i)
  let U : Finset (Box A) := (Set.toFinite {B : Box A | B = Function.update σ i (B i) ∧
    (B i).val ⊆ Fb S i τ}).toFinset
  have hU : ∀ B, B ∈ U ↔ B = Function.update σ i (B i) ∧ (B i).val ⊆ Fb S i τ := by
    intro B; simp [U]
  have hne : ∀ H H', Function.update σ i H ≠ Function.update τ i H' := by
    intro H H' h
    have : Function.update (Function.update σ i H) i (sg a) =
      Function.update (Function.update τ i H') i (sg a) := by rw [h]
    rw [Function.update_idem, Function.update_idem, eσ, eτ] at this
    exact hcov.lt.ne this
  have main := matching m U.card U (Lf S i a K \ {B | B = Function.update σ i (B i) ∧
      ¬ (B i).val ⊆ Fb S i τ}) rfl
    (by
      intro s hs
      obtain ⟨h1, h2⟩ := (hU s).1 hs
      refine ⟨⟨⟨?_, ?_⟩, fun h => h.2 h2⟩, ⟨⟨?_, ?_⟩, fun h => hne _ _ h.1.symm⟩, ?_, fun h => ?_⟩
      · rw [h1, sub_iff]; exact h2.trans hanti
      · rw [h1, Function.update_idem, eσ]; exact hσ
      · exact (sub_iff _ _ _ _).2 h2
      · simp only [m]; rw [Function.update_idem, eτ]; exact hτ
      · have := cov_update hcov i ((hK σ hσ).trans (hK τ hτ).symm) (s i)
        rwa [← h1] at this
      · exact hne _ _ ((hU _).1 h).1.symm)
    (by
      intro s hs s' hs' h
      have := congrFun h i
      simp only [m, Function.update_self] at this
      rw [((hU s).1 hs).1, ((hU s').1 hs').1, this])
    (by
      intro s hs r hr hle
      obtain ⟨h1, h2⟩ := (hU s).1 hs
      have hle' : (s i).val ⊆ (r i).val := hle i
      rcases two (s i) r hr.1 (by rw [← h1]; exact hle) with h | h
      · have hrG : (r i).val ⊆ Fb S i τ := by
          by_contra hc; exact hr.2 ⟨h, hc⟩
        rcases hle.eq_or_lt with h' | h'
        · left
          rw [← h']
          have := (cov_update hcov i ((hK σ hσ).trans (hK τ hτ).symm) (s i)).le
          rwa [← h1] at this
        · exact Or.inr ⟨r, (hU r).2 ⟨h, hrG⟩, h', Or.inl rfl⟩
      · have hrG := sb r hr.1 τ h
        by_cases he : s i = r i
        · left; rw [h, ← he]
        · right
          refine ⟨Function.update σ i (r i), (hU _).2 ⟨by simp, by simpa using hrG⟩, ?_, Or.inr ?_⟩
          · refine lt_of_le_of_ne ?_ ?_
            · rw [h1]; simpa [upd_le] using hle'
            · intro h'; apply he; rw [h']; simp
          · simp only [m, Function.update_self]; exact h)
  convert main using 1
  ext r
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨⟨h1, h2⟩, fun h => h3 (Or.inl ?_)⟩, ?_⟩
    · rw [h.1, Function.update_idem, eσ]
    · rintro ⟨s, hs, rfl | rfl⟩
      · refine h3 (Or.inl ?_)
        rw [((hU _).1 hs).1, Function.update_idem, eσ]
      · refine h3 (Or.inr ?_)
        simp only [m, Set.mem_singleton_iff]; rw [Function.update_idem, eτ]
  · rintro ⟨⟨hr, h2⟩, h3⟩
    refine ⟨hr.1, hr.2, ?_⟩
    rintro (h | h)
    · have h' := back _ _ h
      by_cases hG : (r i).val ⊆ Fb S i τ
      · exact h3 ⟨r, (hU r).2 ⟨h', hG⟩, Or.inl rfl⟩
      · exact h2 ⟨h', hG⟩
    · have h' := back _ _ h
      refine h3 ⟨Function.update σ i (r i), (hU _).2 ⟨by simp, by simpa using sb r hr τ h'⟩, Or.inr ?_⟩
      simp only [m, Function.update_self]; exact h'

theorem lift_all [Finite (Box A)] (S : Set (∀ i, A i)) (i : ι) (a : A i) (K K' : Set (Box A))
    (hK : ∀ D ∈ K, D i = sg a) (hF : ∀ D ∈ K, (Fb S i D).Nonempty)
    (h : Relation.ReflTransGen ElementaryCollapse K K') :
    K' ⊆ K ∧ Relation.ReflTransGen ElementaryCollapse (Lf S i a K) (Lf S i a K') := by
  induction h with
  | refl => exact ⟨subset_rfl, Relation.ReflTransGen.refl⟩
  | tail _ hs ih =>
    refine ⟨?_, ih.2.trans (lift_step S i a _ _ (fun D hD => hK D (ih.1 hD))
      (fun D hD => hF D (ih.1 hD)) hs)⟩
    obtain ⟨σ, _, τ, _, _, _, rfl⟩ := hs
    exact Set.diff_subset.trans ih.1

theorem step [Finite (Box A)] [Finite (Σ i, A i)] (S : Set (∀ i, A i)) (i : ι) (a : A i)
    (hS : Amp S)
    (hT : Collapsible (prismComplex {x : ∀ i, A i | x i = a ∧ ∃ t, Function.update x i t ∈ S})) :
    Collapsible (prismComplex S) := by
  classical
  obtain ⟨x, hx⟩ := hT
  have hv : ∀ D : Box A, ∃ y, y ∈ vertices D := fun D =>
    ⟨fun k => (D k).2.some, fun k => (D k).2.some_mem⟩
  have hK : ∀ D ∈ prismComplex {x : ∀ i, A i | x i = a ∧ ∃ t, Function.update x i t ∈ S},
      D i = sg a := by
    intro D hD
    obtain ⟨y, hy⟩ := hv D
    apply Subtype.ext
    apply Set.eq_singleton_iff_unique_mem.2
    refine ⟨?_, fun z hz => ?_⟩
    · have := (hD hy).1
      rw [← this]; exact hy i
    · have : Function.update y i z ∈ vertices D := by
        intro k
        by_cases hk : k = i
        · subst hk; simpa using hz
        · simpa [hk] using hy k
      simpa using (hD this).1
  have hF : ∀ D ∈ prismComplex {x : ∀ i, A i | x i = a ∧ ∃ t, Function.update x i t ∈ S},
      (Fb S i D).Nonempty := by
    intro D hD
    exact fiber_nonempty hS i a D (hK D hD) (fun y hy => (hD hy).2)
  obtain ⟨hsub, hl⟩ := lift_all S i a _ _ hK hF hx
  have e1 : Lf S i a (prismComplex {x : ∀ i, A i | x i = a ∧ ∃ t, Function.update x i t ∈ S}) =
      prismComplex S := by
    ext B
    refine ⟨fun h => h.1, fun h => ⟨h, fun y hy => ?_⟩⟩
    rw [mem_vertices_update] at hy
    obtain ⟨t, ht⟩ := (B i).2
    refine ⟨hy.1, t, h fun j => ?_⟩
    by_cases hj : j = i
    · subst hj; simpa using ht
    · simpa [hj] using hy.2 j hj
  rw [e1] at hl
  have hxK := hsub (Set.mem_singleton (vertex x))
  obtain ⟨t, ht⟩ := hF _ hxK
  have hxi : Function.update (vertex x) i (sg a) = vertex x := by rw [← hK _ hxK]; simp
  have back : ∀ r : Box A, Function.update r i (sg a) = vertex x →
      r = Function.update (vertex x) i (r i) := by
    intro r h; rw [← h]; simp
  have p := pass1 (Lf S i a {vertex x}) (vertex x) i t {t} (Fb S i (vertex x)) rfl ht
    (by
      intro H
      rw [← sub_iff]
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      rw [Function.update_idem, hxi]; rfl)
    (fun H _ r hr _ => back r hr.2)
  refine ⟨Function.update x i t, hl.trans ?_⟩
  convert p using 1
  have e2 : vertex (Function.update x i t) = Function.update (vertex x) i (sg t) := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [vertex, sg]
    · simp [vertex, hk]
  rw [e2]
  ext r
  constructor
  · rintro rfl
    refine ⟨⟨ht, ?_⟩, fun h => h.2 ?_⟩
    · rw [Function.update_idem, hxi]; rfl
    · rw [Function.update_self]; exact subset_rfl
  · rintro ⟨hr, h2⟩
    have h1 := back r hr.2
    have h3 : (r i).val ⊆ {t} := by
      by_contra hc; exact h2 ⟨h1, hc⟩
    have h4 : r i = sg t := Subtype.ext ((r i).2.subset_singleton_iff.1 h3)
    rw [h4] at h1
    exact h1

theorem all [Finite (Box A)] [Finite (Σ i, A i)] (x0 : ∀ i, A i) (s : Finset ι) :
    ∀ S : Set (∀ i, A i), S.Nonempty → Amp S → (∀ x ∈ S, ∀ i, i ∉ s → x i = x0 i) →
      Collapsible (prismComplex S) := by
  induction s using Finset.induction_on with
  | empty =>
    intro S hne _ h
    have hS : S = {x0} := by
      refine Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨hne, fun x hx => ?_⟩
      funext i; exact h x hx i (by simp)
    subst hS
    refine ⟨x0, ?_⟩
    have : prismComplex {x0} = {vertex x0} := by
      ext B
      constructor
      · intro hB
        have hb : ∀ k, ∃ b, b ∈ (B k).val := fun k => (B k).2
        choose b hb using hb
        have hbx : b = x0 := hB hb
        subst hbx
        funext k
        apply Subtype.ext
        refine Set.eq_singleton_iff_unique_mem.2 ⟨hb k, fun z hz => ?_⟩
        have : Function.update b k z ∈ vertices B := by
          intro l
          by_cases hl : l = k
          · subst hl; simpa using hz
          · simpa [hl] using hb l
        have := congrFun (show Function.update b k z = b from hB this) k
        simpa using this
      · rintro rfl y hy
        funext k; exact hy k
    rw [this]
  | insert i s _ ih =>
    intro S hne hS h
    refine step S i (x0 i) hS (ih _ ?_ (amp_proj hS i _) ?_)
    · obtain ⟨x, hx⟩ := hne
      exact ⟨Function.update x i (x0 i), by simp, x i, by simpa using hx⟩
    · rintro x ⟨hx1, t, ht⟩ j hj
      by_cases hji : j = i
      · subst hji; exact hx1
      · have := h _ ht j (by simp [hji, hj])
        simpa [hji] using this

theorem final (ι : Type u) [Finite ι] (A : ι → Type v) [∀ i, Finite (A i)]
    (S : Set (∀ i, A i)) (hne : S.Nonempty) (hS : Ample S) : Collapsible (prismComplex S) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨x0, hx0⟩ := id hne
  exact all x0 Finset.univ S hne (amp_of_ample hS) (fun x _ i hi => absurd (Finset.mem_univ i) hi)

end ChepoiMaat

theorem OMA.solution : type_of% @OMA.S_chepoi_maat_ample_prism_collapse.main := by
  intro ι _ A _ S hne hS
  exact ChepoiMaat.final ι A S hne hS

import OMAReductions.R_mo_114646_R1

-- Step mo-114646.R1.H1: hypothesis H1 of reduction mo-114646.R1
-- Credit: @damred

/-!
The number of triangulations of the convex `n`-gon is at most `catalan (n - 2)`.

Everything is done on vertex intervals `[a, b]` with base edge `(a, b)`, so sub-polygons never
need renumbering. For a pairwise non-crossing set `T` of diagonals of `[a, b]`:

* `bound`: `T.card ≤ b - a - 2`;
* `split`: with `k` the largest `j` such that `(a, j) ∈ T` (or `a + 1`), every diagonal of `T`
  lies on one side of `k`;
* `apex_right`: when `T.card = b - a - 2`, also `(k, b) ∈ T` (or `k + 1 = b`), since otherwise
  `(k, b)` could be added without crossing anything, against `bound`;
* `decompose`: such a full `T` is the union of a full set on `[a, k]`, a full set on `[k, b]` and
  the base diagonals `(a, k)`, `(k, b)` of the apex triangle.

Only this surjective decomposition is needed for the upper bound; Catalan's recurrence then
gives `count`.
-/

namespace OMA.P114646

open OMA.S_mo_114646 Finset

/-- Diagonals of the polygon on the vertex interval `[a, b]`, whose base edge is `(a, b)`. -/
def D (a b : ℕ) (d : ℕ × ℕ) : Prop :=
  a ≤ d.1 ∧ d.1 < d.2 ∧ d.2 ≤ b ∧ d.1 + 1 ≠ d.2 ∧ ¬ (d.1 = a ∧ d.2 = b)

instance (a b : ℕ) : DecidablePred (D a b) := fun d => by unfold D; infer_instance

instance : DecidableRel Cross := fun d e => by unfold Cross; infer_instance

/-- Pairwise non-crossing sets of diagonals. -/
def NC (T : Finset (ℕ × ℕ)) : Prop := ∀ d ∈ T, ∀ e ∈ T, ¬ Cross d e

instance (T : Finset (ℕ × ℕ)) : Decidable (NC T) := by unfold NC; infer_instance

/-- All diagonals of `[a, b]`. -/
def diags (a b : ℕ) : Finset (ℕ × ℕ) := ((Icc a b) ×ˢ (Icc a b)).filter (D a b)

/-- Non-crossing sets of diagonals of `[a, b]` of the maximal size `b - a - 2`. -/
def Full (a b : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (diags a b).powerset.filter (fun T => NC T ∧ T.card = b - a - 2)

/-- The base diagonals of the triangle `(a, k, b)` that are not polygon sides. -/
def E (a b k : ℕ) : Finset (ℕ × ℕ) :=
  ({(a, k), (k, b)} : Finset (ℕ × ℕ)).filter (fun d => d.1 + 2 ≤ d.2)

lemma mem_Full {a b : ℕ} {T : Finset (ℕ × ℕ)} :
    T ∈ Full a b ↔ (∀ d ∈ T, D a b d) ∧ NC T ∧ T.card = b - a - 2 := by
  unfold Full diags
  simp only [mem_filter, mem_powerset]
  constructor
  · rintro ⟨hs, hnc, hc⟩
    exact ⟨fun d hd => (mem_filter.1 (hs hd)).2, hnc, hc⟩
  · rintro ⟨hD, hnc, hc⟩
    refine ⟨fun d hd => ?_, hnc, hc⟩
    have h := hD d hd
    obtain ⟨h1, h2, h3, -, -⟩ := hD d hd
    exact mem_filter.2 ⟨mem_product.2 ⟨mem_Icc.2 ⟨h1, by omega⟩, mem_Icc.2 ⟨by omega, h3⟩⟩, h⟩

lemma NC_mono {S T : Finset (ℕ × ℕ)} (h : S ⊆ T) (hT : NC T) : NC S :=
  fun d hd e he => hT d (h hd) e (h he)

/-- Intervals with at most three vertices have no diagonals. -/
lemma eq_empty_of_short {a b : ℕ} {T : Finset (ℕ × ℕ)} (hab : ¬ a + 2 < b + 1)
    (hD : ∀ d ∈ T, D a b d) : T = ∅ := by
  apply eq_empty_of_forall_notMem
  intro d hd
  obtain ⟨h1, h2, h3, h4, h5⟩ := hD d hd
  omega

/-- The splitting vertex `k`: every diagonal of `T` lies on one side of it. -/
lemma split {a b : ℕ} {T : Finset (ℕ × ℕ)} (hab : a + 2 ≤ b) (hD : ∀ d ∈ T, D a b d)
    (hnc : NC T) : ∃ k, a < k ∧ k < b ∧ ((a, k) ∈ T ∨ k = a + 1) ∧
      ∀ d ∈ T, d.2 ≤ k ∨ k ≤ d.1 := by
  by_cases hne : (T.filter (fun d => d.1 = a)).Nonempty
  · obtain ⟨d0, hd0, hsup⟩ := exists_mem_eq_sup _ hne Prod.snd
    obtain ⟨hd0T, hd0a⟩ := mem_filter.1 hd0
    obtain ⟨h1, h2, h3, h4, h5⟩ := hD d0 hd0T
    have hd0eq : d0 = (a, d0.2) := Prod.ext hd0a rfl
    refine ⟨d0.2, by omega, ?_, Or.inl (by rw [← hd0eq]; exact hd0T), ?_⟩
    · rcases lt_or_eq_of_le h3 with h | h
      · exact h
      · exact absurd ⟨hd0a, h⟩ h5
    · intro d hd
      by_contra hcon
      push_neg at hcon
      obtain ⟨hk2, hk1⟩ := hcon
      by_cases hda : d.1 = a
      · have hle : d.2 ≤ (T.filter (fun d => d.1 = a)).sup Prod.snd :=
          le_sup (f := Prod.snd) (mem_filter.2 ⟨hd, hda⟩)
        rw [hsup] at hle
        omega
      · have ha := (hD d hd).1
        apply hnc d0 hd0T d hd
        unfold Cross
        left
        refine ⟨by omega, hk1, hk2⟩
  · refine ⟨a + 1, by omega, by omega, Or.inr rfl, ?_⟩
    intro d hd
    by_contra hcon
    push_neg at hcon
    have ha := (hD d hd).1
    exact hne ⟨d, mem_filter.2 ⟨hd, by omega⟩⟩

/-- The pieces of `T` on either side of the splitting vertex, and the facts about them shared
by `bound` and `decompose`. -/
lemma pieces {a b k : ℕ} {T : Finset (ℕ × ℕ)} (hD : ∀ d ∈ T, D a b d) (hak : a < k)
    (hkb : k < b) (hside : ∀ d ∈ T, d.2 ≤ k ∨ k ≤ d.1) :
    (∀ d ∈ T.filter (fun d => d.2 ≤ k ∧ d ≠ (a, k)), D a k d) ∧
    (∀ d ∈ T.filter (fun d => k ≤ d.1 ∧ d ≠ (k, b)), D k b d) ∧
    T.card ≤ (T.filter (fun d => d.2 ≤ k ∧ d ≠ (a, k))).card +
      (T.filter (fun d => k ≤ d.1 ∧ d ≠ (k, b))).card +
      (if (a, k) ∈ T then 1 else 0) + (if (k, b) ∈ T then 1 else 0) ∧
    ((a, k) ∈ T → a + 2 ≤ k) ∧ ((k, b) ∈ T → k + 2 ≤ b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨hdT, hdk, hne⟩ := mem_filter.1 hd
    obtain ⟨h1, h2, h3, h4, h5⟩ := hD d hdT
    refine ⟨h1, h2, hdk, h4, fun h => hne (Prod.ext h.1 h.2)⟩
  · intro d hd
    obtain ⟨hdT, hkd, hne⟩ := mem_filter.1 hd
    obtain ⟨h1, h2, h3, h4, h5⟩ := hD d hdT
    refine ⟨hkd, h2, h3, h4, fun h => hne (Prod.ext h.1 h.2)⟩
  · set L := T.filter (fun d => d.2 ≤ k ∧ d ≠ (a, k)) with hLdef
    set R := T.filter (fun d => k ≤ d.1 ∧ d ≠ (k, b)) with hRdef
    set X := T.filter (fun d => d = (a, k)) with hXdef
    set Y := T.filter (fun d => d = (k, b)) with hYdef
    have hsub : T ⊆ L ∪ R ∪ X ∪ Y := by
      intro d hd
      simp only [hLdef, hRdef, hXdef, hYdef, mem_union, mem_filter]
      rcases hside d hd with h | h
      · by_cases he : d = (a, k)
        · exact Or.inl (Or.inr ⟨hd, he⟩)
        · exact Or.inl (Or.inl (Or.inl ⟨hd, h, he⟩))
      · by_cases he : d = (k, b)
        · exact Or.inr ⟨hd, he⟩
        · exact Or.inl (Or.inl (Or.inr ⟨hd, h, he⟩))
    have hX : X.card = if (a, k) ∈ T then 1 else 0 := by
      rw [hXdef, filter_eq']
      split_ifs <;> simp
    have hY : Y.card = if (k, b) ∈ T then 1 else 0 := by
      rw [hYdef, filter_eq']
      split_ifs <;> simp
    have c1 := card_le_card hsub
    have c2 := card_union_le (L ∪ R ∪ X) Y
    have c3 := card_union_le (L ∪ R) X
    have c4 := card_union_le L R
    rw [← hX, ← hY]
    omega
  · intro h
    obtain ⟨-, h2, -, h4, -⟩ := hD _ h
    change a < k at h2
    change a + 1 ≠ k at h4
    omega
  · intro h
    obtain ⟨-, h2, -, h4, -⟩ := hD _ h
    change k < b at h2
    change k + 1 ≠ b at h4
    omega

/-- A non-crossing set of diagonals of `[a, b]` has at most `b - a - 2` elements. -/
lemma bound : ∀ m a b (T : Finset (ℕ × ℕ)), b - a = m → (∀ d ∈ T, D a b d) → NC T →
    T.card ≤ b - a - 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro a b T hm hD hnc
  by_cases hab : a + 2 ≤ b
  swap
  · rw [eq_empty_of_short (by omega) hD, card_empty]
    exact Nat.zero_le _
  obtain ⟨k, hak, hkb, -, hside⟩ := split hab hD hnc
  obtain ⟨hLD, hRD, hc, hX, hY⟩ := pieces hD hak hkb hside
  have hL := ih (k - a) (by omega) a k _ rfl hLD (NC_mono (filter_subset _ _) hnc)
  have hR := ih (b - k) (by omega) k b _ rfl hRD (NC_mono (filter_subset _ _) hnc)
  by_cases h1 : (a, k) ∈ T <;> by_cases h2 : (k, b) ∈ T <;>
    simp only [h1, h2, ↓reduceIte] at hc
  · have := hX h1; have := hY h2; omega
  · have := hX h1; omega
  · have := hY h2; omega
  · omega

/-- In a full set, the apex triangle on the base edge also has its right side in `T`. -/
lemma apex_right {a b k : ℕ} {T : Finset (ℕ × ℕ)} (hD : ∀ d ∈ T, D a b d) (hnc : NC T)
    (hcard : T.card = b - a - 2) (hak : a < k) (hkb : k < b)
    (hside : ∀ d ∈ T, d.2 ≤ k ∨ k ≤ d.1) : (k, b) ∈ T ∨ k + 1 = b := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hnot, hne⟩ := hcon
  have hD' : ∀ d ∈ insert (k, b) T, D a b d := by
    intro d hd
    rcases mem_insert.1 hd with rfl | hd
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only <;> omega
    · exact hD d hd
  have key : ∀ x ∈ T, ¬ Cross (k, b) x ∧ ¬ Cross x (k, b) := by
    intro x hx
    obtain ⟨h1, h2, h3, h4, h5⟩ := hD x hx
    have hs := hside x hx
    unfold Cross
    simp only
    omega
  have hnc' : NC (insert (k, b) T) := by
    intro d hd e he
    rcases mem_insert.1 hd with rfl | hd <;> rcases mem_insert.1 he with rfl | he
    · unfold Cross
      simp only
      omega
    · exact (key e he).1
    · exact (key d hd).2
    · exact hnc d hd e he
  have hb := bound _ a b _ rfl hD' hnc'
  rw [card_insert_of_notMem hnot] at hb
  omega

/-- A full set splits at the apex of its base triangle into full sets on both sides. -/
lemma decompose {a b : ℕ} {T : Finset (ℕ × ℕ)} (hab : a + 2 ≤ b) (hT : T ∈ Full a b) :
    ∃ k ∈ Ioo a b, ∃ p ∈ Full a k ×ˢ Full k b, T = p.1 ∪ p.2 ∪ E a b k := by
  obtain ⟨hD, hnc, hcard⟩ := mem_Full.1 hT
  obtain ⟨k, hak, hkb, hleft, hside⟩ := split hab hD hnc
  have hright := apex_right hD hnc hcard hak hkb hside
  obtain ⟨hLD, hRD, hc, hX, hY⟩ := pieces hD hak hkb hside
  set L := T.filter (fun d => d.2 ≤ k ∧ d ≠ (a, k)) with hLdef
  set R := T.filter (fun d => k ≤ d.1 ∧ d ≠ (k, b)) with hRdef
  have hLnc : NC L := NC_mono (filter_subset _ _) hnc
  have hRnc : NC R := NC_mono (filter_subset _ _) hnc
  have hL := bound _ a k L rfl hLD hLnc
  have hR := bound _ k b R rfl hRD hRnc
  have hcards : L.card = k - a - 2 ∧ R.card = b - k - 2 := by
    by_cases h1 : (a, k) ∈ T <;> by_cases h2 : (k, b) ∈ T <;>
      simp only [h1, h2, ↓reduceIte] at hc
    · have := hX h1; have := hY h2; omega
    · have := hX h1; omega
    · have := hY h2; omega
    · omega
  refine ⟨k, mem_Ioo.2 ⟨hak, hkb⟩, (L, R),
    mem_product.2 ⟨mem_Full.2 ⟨hLD, hLnc, hcards.1⟩, mem_Full.2 ⟨hRD, hRnc, hcards.2⟩⟩, ?_⟩
  ext d
  simp only [E, hLdef, hRdef, mem_union, mem_filter, mem_insert, mem_singleton]
  constructor
  · intro hd
    rcases hside d hd with h | h
    · by_cases he : d = (a, k)
      · subst he
        exact Or.inr ⟨Or.inl rfl, hX hd⟩
      · exact Or.inl (Or.inl ⟨hd, h, he⟩)
    · by_cases he : d = (k, b)
      · subst he
        exact Or.inr ⟨Or.inr rfl, hY hd⟩
      · exact Or.inl (Or.inr ⟨hd, h, he⟩)
  · rintro ((⟨hd, -⟩ | ⟨hd, -⟩) | ⟨rfl | rfl, hlen⟩)
    · exact hd
    · exact hd
    · simp only at hlen
      rcases hleft with h | h
      · exact h
      · omega
    · simp only at hlen
      rcases hright with h | h
      · exact h
      · omega

/-- Catalan's recurrence, indexed by the apex `k` of the base triangle of `[a, b]`. -/
lemma catalan_sum (a b : ℕ) (h : a + 2 ≤ b) :
    ∑ k ∈ Ioo a b, catalan (k - a - 1) * catalan (b - k - 1) = catalan (b - a - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, b = a + 1 + (n + 1) := ⟨b - a - 2, by omega⟩
  have hI : Ioo a (a + 1 + (n + 1)) = (range (n + 1)).map (addLeftEmbedding (a + 1)) := by
    rw [range_eq_Ico, map_add_left_Ico, add_zero, Ico_add_one_left_eq_Ioo]
  have hc : catalan (n + 1) = ∑ i ∈ range (n + 1), catalan i * catalan (n - i) := by
    rw [catalan_succ, Finset.sum_range (fun i => catalan i * catalan (n - i))]
  rw [hI, sum_map, show a + 1 + (n + 1) - a - 1 = n + 1 by omega, hc]
  refine sum_congr rfl fun i hi => ?_
  simp only [addLeftEmbedding_apply]
  congr 2 <;> omega

/-- At most `catalan (b - a - 1)` full sets on `[a, b]`. -/
lemma count : ∀ m a b, b - a = m → 1 ≤ m → (Full a b).card ≤ catalan (m - 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro a b hm h1
  by_cases hab : a + 2 ≤ b
  · have hsub : Full a b ⊆ (Ioo a b).biUnion (fun k =>
        ((Full a k) ×ˢ (Full k b)).image (fun p => p.1 ∪ p.2 ∪ E a b k)) := by
      intro T hT
      obtain ⟨k, hk, p, hp, rfl⟩ := decompose hab hT
      exact mem_biUnion.2 ⟨k, hk, mem_image.2 ⟨p, hp, rfl⟩⟩
    calc (Full a b).card
        ≤ ((Ioo a b).biUnion (fun k =>
            ((Full a k) ×ˢ (Full k b)).image (fun p => p.1 ∪ p.2 ∪ E a b k))).card :=
          card_le_card hsub
      _ ≤ ∑ k ∈ Ioo a b,
            (((Full a k) ×ˢ (Full k b)).image (fun p => p.1 ∪ p.2 ∪ E a b k)).card :=
          card_biUnion_le
      _ ≤ ∑ k ∈ Ioo a b, catalan (k - a - 1) * catalan (b - k - 1) := by
          apply sum_le_sum
          intro k hk
          obtain ⟨hak, hkb⟩ := mem_Ioo.1 hk
          calc _ ≤ ((Full a k) ×ˢ (Full k b)).card := card_image_le
            _ = (Full a k).card * (Full k b).card := card_product _ _
            _ ≤ _ := Nat.mul_le_mul (ih (k - a) (by omega) a k rfl (by omega))
                  (ih (b - k) (by omega) k b rfl (by omega))
      _ = catalan (b - a - 1) := catalan_sum a b hab
      _ = catalan (m - 1) := by rw [hm]
  · have hsub : Full a b ⊆ {∅} := by
      intro T hT
      obtain ⟨hD, -, -⟩ := mem_Full.1 hT
      rw [mem_singleton]
      exact eq_empty_of_short (by omega) hD
    calc (Full a b).card ≤ ({∅} : Finset (Finset (ℕ × ℕ))).card := card_le_card hsub
      _ = catalan (m - 1) := by
          rw [card_singleton, show m - 1 = 0 by omega, catalan_zero]

end OMA.P114646

open OMA.P114646

theorem OMA.solution : OMA.R_mo_114646_R1.H1 := by
  intro n hn A hA
  have hsub : A ⊆ Full 0 (n - 1) := by
    intro T hT
    obtain ⟨hc, hdiag, hnc⟩ := hA T hT
    refine mem_Full.2 ⟨fun d hd => ?_, hnc, by omega⟩
    obtain ⟨h1, h2, h3, h4⟩ := hdiag d hd
    exact ⟨Nat.zero_le _, h1, by omega, h3, h4⟩
  calc A.card ≤ (Full 0 (n - 1)).card := Finset.card_le_card hsub
    _ ≤ catalan (n - 1 - 0 - 1) := count _ 0 (n - 1) rfl (by omega)
    _ = catalan (n - 2) := by rw [show n - 1 - 0 - 1 = n - 2 by omega]

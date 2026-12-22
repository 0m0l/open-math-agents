import OMAReductions.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1_H4_R1_H1_R1

/-!
# WOWII 133 leaf `R1.H1.R1.H2.R1.H4.R1.H1.R1.H1`

Triangle- and square-free, radius-two center `c` of degree `d = p - 2 ≥ 4`, and more than
`d(d-1)` outer vertices of outer degree `d - 1`. By pigeonhole one parent fiber `F_i`
holds a set `X` of at least `d` such full vertices; each of them has exactly one neighbour
(its partner) in every other fiber. Starting from one `x0 ∈ X` we weave an induced path
`x0, R, a, L, x, R, a, L, x, ...` that alternates between partners, parents and full
vertices. Every earlier outer vertex blocks at most one choice (no squares), so the greedy
choice succeeds while `3t ≤ d + 1`, which yields an induced path on `d + 3 = p + 1` vertices.
-/

namespace OursH1
open SimpleGraph Finset

variable {V : Type}

/-- Outer vertex: neither the center nor a neighbour of it. -/
abbrev Outer (G : SimpleGraph V) (c v : V) : Prop := v ≠ c ∧ ¬G.Adj c v

/-- Induced path given by a function on the first `m` naturals. -/
def PathF (G : SimpleGraph V) (f : ℕ → V) (m : ℕ) : Prop :=
  (∀ i j, i < m → j < m → f i = f j → i = j) ∧
  (∀ i j, i < m → j < m → (G.Adj (f i) (f j) ↔ i + 1 = j ∨ j + 1 = i))

/-- Append a vertex at position `m`. -/
def snoc (f : ℕ → V) (m : ℕ) (u : V) : ℕ → V := fun k => if k = m then u else f k

theorem snoc_lt {f : ℕ → V} {m k : ℕ} {u : V} (hk : k < m) : snoc f m u k = f k := by
  simp [snoc, show k ≠ m by omega]

theorem snoc_eq {f : ℕ → V} {m : ℕ} {u : V} : snoc f m u m = u := by simp [snoc]

theorem PathF.snoc' {G : SimpleGraph V} {f : ℕ → V} {m : ℕ} (P : PathF G f m) (hm : 0 < m)
    {u : V} (hlast : G.Adj (f (m - 1)) u) (fresh : ∀ k < m, f k ≠ u)
    (clear : ∀ k, k + 1 < m → ¬G.Adj (f k) u) : PathF G (snoc f m u) (m + 1) := by
  have key : ∀ b < m, (G.Adj (f b) u ↔ b + 1 = m) := by
    intro b hb
    by_cases h : b + 1 = m
    · have hb' : b = m - 1 := by omega
      subst hb'
      exact ⟨fun _ => h, fun _ => hlast⟩
    · exact ⟨fun h' => absurd h' (clear b (by omega)), fun h' => absurd h' h⟩
  refine ⟨?_, ?_⟩
  · intro a b ha hb h
    by_cases hA : a = m <;> by_cases hB : b = m
    · omega
    · subst hA
      rw [snoc_eq, snoc_lt (by omega)] at h
      exact absurd h.symm (fresh b (by omega))
    · subst hB
      rw [snoc_eq, snoc_lt (by omega)] at h
      exact absurd h (fresh a (by omega))
    · rw [snoc_lt (by omega), snoc_lt (by omega)] at h
      exact P.1 a b (by omega) (by omega) h
  · intro a b ha hb
    by_cases hA : a = m <;> by_cases hB : b = m
    · subst hA; subst hB
      simp only [snoc_eq, SimpleGraph.irrefl, false_iff]
      omega
    · subst hA
      rw [snoc_eq, snoc_lt (by omega), adj_comm, key b (by omega)]
      constructor <;> intro h <;> omega
    · subst hB
      rw [snoc_eq, snoc_lt (by omega), key a (by omega)]
      constructor <;> intro h <;> omega
    · rw [snoc_lt (by omega), snoc_lt (by omega)]
      exact P.2 a b (by omega) (by omega)

section Weave
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (hT : ¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
  (hC : ¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)
  {c : V} (hc : G.eccent c ≤ 2)

/-- The weaving invariant. `Xu` used full vertices, `J` used parents, `Yo` old partners,
`Yr` the most recent partner. -/
structure Inv (G : SimpleGraph V) (c i : V) (X : Finset V) (f : ℕ → V) (m : ℕ)
    (Xu J Yo Yr : Finset V) : Prop where
  path : PathF G f m
  pos : 0 < m
  mem : ∀ k < m, f k ∈ J ∨ f k ∈ Xu ∨ f k ∈ Yo ∨ f k ∈ Yr
  xu : Xu ⊆ X
  jj : ∀ a ∈ J, G.Adj c a ∧ a ≠ i
  yy : ∀ y, y ∈ Yo ∨ y ∈ Yr →
    Outer G c y ∧ (∃ a ∈ J, G.Adj a y) ∧ ∀ x ∈ X, G.Adj y x → x ∈ Xu

include hC hc in
theorem parent_eq {y a b : V} (hy : Outer G c y) (ha : G.Adj c a) (hay : G.Adj a y)
    (hb : G.Adj c b) (hby : G.Adj b y) : a = b :=
  (OMAGraph133RadiusLayers.outer_has_unique_parent G hC hc hy).unique ⟨ha, hay⟩ ⟨hb, hby⟩

include hC in
theorem ffu {y b u w : V} (hy : Outer G c y) (hb : G.Adj c b) (hbu : G.Adj b u)
    (hbw : G.Adj b w) (hyu : G.Adj y u) (hyw : G.Adj y w) : u = w :=
  OMAGraph133RadiusLayers.fixed_fiber_neighbor_unique G hC hy ⟨hb, hbu⟩ ⟨hb, hbw⟩ hyu hyw

variable {i : V} (hci : G.Adj c i) {X : Finset V}
  (hX : ∀ x ∈ X, Outer G c x ∧ G.Adj i x)
  (hfull : ∀ x ∈ X, ∀ a, G.Adj c a → a ≠ i → ∃ y, Outer G c y ∧ G.Adj x y ∧ G.Adj a y)

include hT hC hc hci hX hfull in
/-- From a full vertex: add its partner in a fresh fiber and that fiber's parent. -/
theorem stepB {f : ℕ → V} {m : ℕ} {Xu J Yo Yr : Finset V}
    (I : Inv G c i X f m Xu J Yo Yr) (hx : f (m - 1) ∈ Xu)
    (hr : ∀ y ∈ Yr, G.Adj y (f (m - 1)))
    (room : Yo.card < (G.neighborFinset c).card - 1 - J.card) :
    ∃ g a R, Inv G c i X g (m + 1 + 1) Xu (insert a J) (Yo ∪ Yr) {R} ∧
      g (m + 1 + 1 - 1) ∈ insert a J ∧ ∀ y ∈ ({R} : Finset V), G.Adj (g (m + 1 + 1 - 1)) y := by
  set x := f (m - 1) with hxdef
  have hxX : x ∈ X := I.xu hx
  obtain ⟨hxo, hix⟩ := hX x hxX
  let A := ((G.neighborFinset c).erase i) \ J
  have hAcard : (G.neighborFinset c).card - 1 - J.card ≤ A.card := by
    have h1 := card_le_card_sdiff_add_card (s := (G.neighborFinset c).erase i) (t := J)
    have h2 := card_erase_of_mem (show i ∈ G.neighborFinset c by simpa using hci)
    change _ ≤ (((G.neighborFinset c).erase i) \ J).card
    omega
  have memA : ∀ a ∈ A, G.Adj c a ∧ a ≠ i ∧ a ∉ J := by
    intro a ha
    simp only [A, mem_sdiff, mem_erase] at ha
    exact ⟨by simpa using ha.1.2, ha.1.1, ha.2⟩
  have yne : ∀ y, y ∈ Yo ∨ y ∈ Yr → y ≠ x := by
    intro y hy he
    obtain ⟨hyo, ⟨b, hbJ, hby⟩, -⟩ := I.yy y hy
    exact (I.jj b hbJ).2 (parent_eq hC hc hxo (I.jj b hbJ).1 (he ▸ hby) hci hix)
  -- a good fiber
  obtain ⟨a, haA, hgood⟩ : ∃ a ∈ A, ∀ y ∈ Yo, ∀ R, Outer G c R → G.Adj x R → G.Adj a R →
      ¬G.Adj y R := by
    by_contra! h
    let idx (a : V) : V := if ha : a ∈ A then (h a ha).choose else x
    have spec : ∀ a ∈ A, idx a ∈ Yo ∧ ∃ R, Outer G c R ∧ G.Adj x R ∧ G.Adj a R ∧
        G.Adj (idx a) R := by
      intro a ha
      simp only [idx, dif_pos ha]
      exact (h a ha).choose_spec
    have small : A.card ≤ Yo.card := by
      apply card_le_card_of_injOn idx (fun a ha => (spec a ha).1)
      intro a1 h1 a2 h2 he
      obtain ⟨hy1, R1, o1, x1, a1R, y1⟩ := spec a1 h1
      obtain ⟨-, R2, o2, x2, a2R, y2⟩ := spec a2 h2
      have he' : idx a1 = idx a2 := he
      rw [← he'] at y2
      have hR : R1 = R2 := OMAGraph133RadiusLayers.common_eq G hC x1 y1.symm x2 y2.symm
        (yne _ (Or.inl hy1)).symm
      subst hR
      exact parent_eq hC hc o1 (memA a1 h1).1 a1R (memA a2 h2).1 a2R
    omega
  obtain ⟨hca, hai, haJ⟩ := memA a haA
  obtain ⟨R, hRo, hxR, haR⟩ := hfull x hxX a hca hai
  have hRgood : ∀ y ∈ Yo, ¬G.Adj y R := fun y hy => hgood y hy R hRo hxR haR
  -- step 1: append R
  have P1 := I.path.snoc' I.pos (u := R) hxR
    (by
      intro k hk he
      rcases I.mem k hk with h | h | h | h
      · exact hRo.2 (he ▸ (I.jj _ h).1)
      · obtain ⟨-, hik⟩ := hX _ (I.xu h)
        rw [he] at hik
        exact hai (parent_eq hC hc hRo hca haR hci hik)
      · obtain ⟨-, ⟨b, hbJ, hby⟩, -⟩ := I.yy _ (Or.inl h)
        rw [he] at hby
        exact haJ (parent_eq hC hc hRo hca haR (I.jj b hbJ).1 hby ▸ hbJ)
      · obtain ⟨-, ⟨b, hbJ, hby⟩, -⟩ := I.yy _ (Or.inr h)
        rw [he] at hby
        exact haJ (parent_eq hC hc hRo hca haR (I.jj b hbJ).1 hby ▸ hbJ))
    (by
      intro k hk hadj
      rcases I.mem k (by omega) with h | h | h | h
      · exact haJ (parent_eq hC hc hRo (I.jj _ h).1 hadj hca haR ▸ h)
      · obtain ⟨-, hik⟩ := hX _ (I.xu h)
        have := ffu hC hRo hci hik hix hadj.symm hxR.symm
        have := I.path.1 k (m - 1) (by omega) (by omega) this
        omega
      · exact hRgood _ h hadj
      · exact hT ⟨f k, x, R, hr _ h, hxR, hadj.symm⟩)
  set g1 := snoc f m R
  have g1m : g1 m = R := snoc_eq
  have g1lt : ∀ k < m, g1 k = f k := fun k hk => snoc_lt hk
  have outerMem : ∀ k < m, f k ∈ J ∨ Outer G c (f k) := by
    intro k hk
    rcases I.mem k hk with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (hX _ (I.xu h)).1
    · exact Or.inr (I.yy _ (Or.inl h)).1
    · exact Or.inr (I.yy _ (Or.inr h)).1
  -- step 2: append a
  have P2 := P1.snoc' (by omega) (u := a) (by simpa [g1m] using haR.symm)
    (by
      intro k hk he
      by_cases hkm : k = m
      · subst hkm; rw [g1m] at he; exact hRo.2 (he ▸ hca)
      · rw [g1lt k (by omega)] at he
        rcases outerMem k (by omega) with h | h
        · exact haJ (he ▸ h)
        · exact h.2 (he ▸ hca))
    (by
      intro k hk hadj
      rw [g1lt k (by omega)] at hadj
      rcases I.mem k (by omega) with h | h | h | h
      · exact hT ⟨c, f k, a, (I.jj _ h).1, hadj, hca.symm⟩
      · obtain ⟨hko, hik⟩ := hX _ (I.xu h)
        exact hai (parent_eq hC hc hko hca hadj.symm hci hik)
      · obtain ⟨hko, ⟨b, hbJ, hby⟩, -⟩ := I.yy _ (Or.inl h)
        exact haJ (parent_eq hC hc hko (I.jj b hbJ).1 hby hca hadj.symm ▸ hbJ)
      · obtain ⟨hko, ⟨b, hbJ, hby⟩, -⟩ := I.yy _ (Or.inr h)
        exact haJ (parent_eq hC hc hko (I.jj b hbJ).1 hby hca hadj.symm ▸ hbJ))
  refine ⟨snoc g1 (m + 1) a, a, R, ⟨P2, by omega, ?_, I.xu, ?_, ?_⟩, ?_, ?_⟩
  · intro k hk
    by_cases h1 : k = m + 1
    · subst h1; rw [snoc_eq]; exact Or.inl (mem_insert_self _ _)
    rw [snoc_lt (by omega)]
    by_cases h2 : k = m
    · subst h2; rw [g1m]; exact Or.inr (Or.inr (Or.inr (mem_singleton_self _)))
    rw [g1lt k (by omega)]
    rcases I.mem k (by omega) with h | h | h | h
    · exact Or.inl (mem_insert_of_mem h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (mem_union_left _ h)))
    · exact Or.inr (Or.inr (Or.inl (mem_union_right _ h)))
  · intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact ⟨hca, hai⟩
    · exact I.jj b hb
  · intro y hy
    rcases hy with hy | hy
    · have hy' : y ∈ Yo ∨ y ∈ Yr := mem_union.mp hy
      obtain ⟨hyo, ⟨b, hbJ, hby⟩, hyx⟩ := I.yy y hy'
      exact ⟨hyo, ⟨b, mem_insert_of_mem hbJ, hby⟩, hyx⟩
    · rw [mem_singleton] at hy
      subst hy
      refine ⟨hRo, ⟨a, mem_insert_self _ _, haR⟩, ?_⟩
      intro x' hx' hadj
      have := ffu hC hRo hci (hX x' hx').2 hix hadj hxR.symm
      rw [this]; exact hx
  · simp only [Nat.add_sub_cancel, snoc_eq]; exact mem_insert_self _ _
  · intro y hy
    rw [mem_singleton] at hy
    subst hy
    simpa [snoc_eq] using haR

include hT hC hc hci hX hfull in
/-- From a parent: add the partner of a fresh full vertex in this fiber, then that vertex. -/
theorem stepA {f : ℕ → V} {m : ℕ} {Xu J Yo Yr : Finset V}
    (I : Inv G c i X f m Xu J Yo Yr) (ha : f (m - 1) ∈ J)
    (hr : ∀ y ∈ Yr, G.Adj (f (m - 1)) y)
    (room : Yo.card < X.card - Xu.card) :
    ∃ g x L, Inv G c i X g (m + 1 + 1) (insert x Xu) J (Yo ∪ Yr) {L} ∧
      g (m + 1 + 1 - 1) ∈ insert x Xu ∧ ∀ y ∈ ({L} : Finset V), G.Adj y (g (m + 1 + 1 - 1)) := by
  set a := f (m - 1) with hadef
  obtain ⟨hca, hai⟩ := I.jj a ha
  let A := X \ Xu
  have hAcard : X.card - Xu.card ≤ A.card := by
    have := card_le_card_sdiff_add_card (s := X) (t := Xu)
    change _ ≤ (X \ Xu).card
    omega
  obtain ⟨x, hxA, hgood⟩ : ∃ x ∈ A, ∀ y ∈ Yo, ∀ L, Outer G c L → G.Adj x L → G.Adj a L →
      ¬G.Adj y L := by
    by_contra! h
    let idx (x : V) : V := if hx : x ∈ A then (h x hx).choose else a
    have spec : ∀ x ∈ A, idx x ∈ Yo ∧ ∃ L, Outer G c L ∧ G.Adj x L ∧ G.Adj a L ∧
        G.Adj (idx x) L := by
      intro x hx
      simp only [idx, dif_pos hx]
      exact (h x hx).choose_spec
    have small : A.card ≤ Yo.card := by
      apply card_le_card_of_injOn idx (fun x hx => (spec x hx).1)
      intro x1 h1 x2 h2 he
      obtain ⟨hy1, L1, o1, x1L, a1L, y1⟩ := spec x1 h1
      obtain ⟨-, L2, o2, x2L, a2L, y2⟩ := spec x2 h2
      have he' : idx x1 = idx x2 := he
      rw [← he'] at y2
      have hyo := (I.yy _ (Or.inl hy1)).1
      have hL : L1 = L2 := ffu hC hyo hca a1L a2L y1 y2
      subst hL
      have h1X := (mem_sdiff.mp h1).1
      have h2X := (mem_sdiff.mp h2).1
      exact ffu hC o1 hci (hX x1 h1X).2 (hX x2 h2X).2 x1L.symm x2L.symm
    omega
  have hxX : x ∈ X := (mem_sdiff.mp hxA).1
  have hxU : x ∉ Xu := (mem_sdiff.mp hxA).2
  obtain ⟨hxo, hix⟩ := hX x hxX
  obtain ⟨L, hLo, hxL, haL⟩ := hfull x hxX a hca hai
  have hLgood : ∀ y ∈ Yo, ¬G.Adj y L := fun y hy => hgood y hy L hLo hxL haL
  have P1 := I.path.snoc' I.pos (u := L) haL
    (by
      intro k hk he
      rcases I.mem k hk with h | h | h | h
      · exact hLo.2 (he ▸ (I.jj _ h).1)
      · obtain ⟨-, hik⟩ := hX _ (I.xu h)
        rw [he] at hik
        exact hai (parent_eq hC hc hLo hca haL hci hik)
      · exact hxU ((I.yy _ (Or.inl h)).2.2 x hxX (he ▸ hxL.symm))
      · exact hxU ((I.yy _ (Or.inr h)).2.2 x hxX (he ▸ hxL.symm)))
    (by
      intro k hk hadj
      rcases I.mem k (by omega) with h | h | h | h
      · have := parent_eq hC hc hLo (I.jj _ h).1 hadj hca haL
        have := I.path.1 k (m - 1) (by omega) (by omega) this
        omega
      · obtain ⟨-, hik⟩ := hX _ (I.xu h)
        have := ffu hC hLo hci hik hix hadj.symm hxL.symm
        exact hxU (this ▸ h)
      · exact hLgood _ h hadj
      · exact hT ⟨a, f k, L, hr _ h, hadj, haL.symm⟩)
  set g1 := snoc f m L
  have g1m : g1 m = L := snoc_eq
  have g1lt : ∀ k < m, g1 k = f k := fun k hk => snoc_lt hk
  have P2 := P1.snoc' (by omega) (u := x) (by simpa [g1m] using hxL.symm)
    (by
      intro k hk he
      by_cases hkm : k = m
      · subst hkm; rw [g1m] at he; exact hxL.ne he.symm
      · rw [g1lt k (by omega)] at he
        rcases I.mem k (by omega) with h | h | h | h
        · exact hxo.2 (he ▸ (I.jj _ h).1)
        · exact hxU (he ▸ h)
        · obtain ⟨-, ⟨b, hbJ, hby⟩, -⟩ := I.yy _ (Or.inl h)
          rw [he] at hby
          exact (I.jj b hbJ).2 (parent_eq hC hc hxo (I.jj b hbJ).1 hby hci hix)
        · obtain ⟨-, ⟨b, hbJ, hby⟩, -⟩ := I.yy _ (Or.inr h)
          rw [he] at hby
          exact (I.jj b hbJ).2 (parent_eq hC hc hxo (I.jj b hbJ).1 hby hci hix))
    (by
      intro k hk hadj
      rw [g1lt k (by omega)] at hadj
      rcases I.mem k (by omega) with h | h | h | h
      · exact (I.jj _ h).2 (parent_eq hC hc hxo (I.jj _ h).1 hadj hci hix)
      · exact hT ⟨i, f k, x, (hX _ (I.xu h)).2, hadj, hix.symm⟩
      · exact hxU ((I.yy _ (Or.inl h)).2.2 x hxX hadj)
      · exact hxU ((I.yy _ (Or.inr h)).2.2 x hxX hadj))
  refine ⟨snoc g1 (m + 1) x, x, L, ⟨P2, by omega, ?_, ?_, I.jj, ?_⟩, ?_, ?_⟩
  · intro k hk
    by_cases h1 : k = m + 1
    · subst h1; rw [snoc_eq]; exact Or.inr (Or.inl (mem_insert_self _ _))
    rw [snoc_lt (by omega)]
    by_cases h2 : k = m
    · subst h2; rw [g1m]; exact Or.inr (Or.inr (Or.inr (mem_singleton_self _)))
    rw [g1lt k (by omega)]
    rcases I.mem k (by omega) with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (mem_insert_of_mem h))
    · exact Or.inr (Or.inr (Or.inl (mem_union_left _ h)))
    · exact Or.inr (Or.inr (Or.inl (mem_union_right _ h)))
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hxX
    · exact I.xu hz
  · intro y hy
    rcases hy with hy | hy
    · have hy' : y ∈ Yo ∨ y ∈ Yr := mem_union.mp hy
      obtain ⟨hyo, hJ, hyx⟩ := I.yy y hy'
      exact ⟨hyo, hJ, fun z hz hadj => mem_insert_of_mem (hyx z hz hadj)⟩
    · rw [mem_singleton] at hy
      subst hy
      refine ⟨hLo, ⟨a, ha, haL⟩, ?_⟩
      intro z hz hadj
      have := ffu hC hLo hci (hX z hz).2 hix hadj hxL.symm
      rw [this]; exact mem_insert_self _ _
  · simp only [Nat.add_sub_cancel, snoc_eq]; exact mem_insert_self _ _
  · intro y hy
    rw [mem_singleton] at hy
    subst hy
    simpa [snoc_eq] using hxL.symm

include hT hC hc hci hX hfull in
/-- After `t` rounds the woven path has `4t + 1` vertices and ends at a full vertex. -/
theorem reach (hXd : (G.neighborFinset c).card ≤ X.card) (x0 : V) (hx0 : x0 ∈ X) :
    ∀ t, 3 * t ≤ (G.neighborFinset c).card + 1 →
      ∃ f m Xu J Yo Yr, Inv G c i X f m Xu J Yo Yr ∧ 4 * t + 1 ≤ m ∧
        f (m - 1) ∈ Xu ∧ (∀ y ∈ Yr, G.Adj y (f (m - 1))) ∧
        Xu.card ≤ t + 1 ∧ J.card ≤ t ∧ Yo.card ≤ 2 * t - 1 ∧ Yo.card + Yr.card ≤ 2 * t := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨fun _ => x0, 1, {x0}, ∅, ∅, ∅, ⟨⟨?_, ?_⟩, by omega, ?_, ?_, ?_, ?_⟩,
      by omega, by simp, by simp, by simp, by simp, by simp, by simp⟩
    · intro a b ha hb _; omega
    · intro a b ha hb
      simp only [SimpleGraph.irrefl, false_iff]
      omega
    · intro k _; exact Or.inr (Or.inl (mem_singleton_self _))
    · simpa using hx0
    · simp
    · simp
  | succ t ih =>
    intro ht
    obtain ⟨f, m, Xu, J, Yo, Yr, I, hm, hx, hr, cX, cJ, cY, cYr⟩ := ih (by omega)
    obtain ⟨g, a, R, I2, ha2, hr2⟩ := stepB hT hC hc hci hX hfull I hx hr (by omega)
    have cU := card_union_le Yo Yr
    obtain ⟨g', x, L, I3, hx3, hr3⟩ := stepA hT hC hc hci hX hfull I2 ha2 hr2 (by
      have := card_insert_le a J
      omega)
    refine ⟨g', m + 1 + 1 + 1 + 1, insert x Xu, insert a J, Yo ∪ Yr ∪ {R}, {L}, I3, by omega,
      hx3, hr3, ?_, ?_, ?_, ?_⟩
    · have := card_insert_le x Xu; omega
    · have := card_insert_le a J; omega
    · have := card_union_le (Yo ∪ Yr) {R}; simp only [card_singleton] at this; omega
    · have := card_union_le (Yo ∪ Yr) {R}; simp only [card_singleton] at this ⊢; omega

include hT hC hc hci hX hfull in
/-- The weaving gives an induced path on `d + 3` vertices. -/
theorem long_path (hd : 4 ≤ (G.neighborFinset c).card)
    (hXd : (G.neighborFinset c).card ≤ X.card) :
    (G.neighborFinset c).card + 3 ≤ G.path := by
  obtain ⟨x0, hx0⟩ : X.Nonempty := card_pos.mp (by omega)
  have finish : ∀ f m, PathF G f m → (G.neighborFinset c).card + 3 ≤ m →
      (G.neighborFinset c).card + 3 ≤ G.path := fun f m P hm =>
    le_trans hm (OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1.le_path_of_fun
      G f m P.1 P.2)
  generalize hdd : (G.neighborFinset c).card = d at *
  by_cases hα : d + 3 ≤ 4 * ((d + 1) / 3) + 1
  · obtain ⟨f, m, Xu, J, Yo, Yr, I, hm, -⟩ :=
      reach hT hC hc hci hX hfull (hdd ▸ hXd) x0 hx0 ((d + 1) / 3) (by omega)
    exact finish f m I.path (by omega)
  · obtain ⟨f, m, Xu, J, Yo, Yr, I, hm, hx, hr, cX, cJ, cY, cYr⟩ :=
      reach hT hC hc hci hX hfull (hdd ▸ hXd) x0 hx0 ((d - 1) / 3) (by omega)
    obtain ⟨g, a, R, I2, -, -⟩ := stepB hT hC hc hci hX hfull I hx hr (by rw [hdd]; omega)
    have hsmall : d ≤ 4 * ((d - 1) / 3) := by
      have : d ≤ 9 := by omega
      interval_cases d <;> omega
    exact finish g _ I2.path (by omega)

end Weave

/- From the leaf hypotheses to the weaving. -/

variable [Fintype V] [DecidableEq V]

/-- Outer degree as a `Finset` count. -/
theorem card_outer_nbr (G : SimpleGraph V) (c x : V) (hx : Outer G c x)
    [DecidablePred (Outer G c)] [DecidableRel G.Adj] :
    Nat.card ((G.induce {v | Outer G c v}).neighborSet ⟨x, hx⟩) =
      (univ.filter (fun y => Outer G c y ∧ G.Adj x y)).card := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun y => ⟨y.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.1.2, y.2⟩⟩
      invFun := fun y => ⟨⟨y.1, (Finset.mem_filter.mp y.2).2.1⟩, (Finset.mem_filter.mp y.2).2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable {G : SimpleGraph V}

/-- A full outer vertex meets every other fiber. -/
theorem full_hits (hT : ¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (hC : ¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)
    {c : V} (hc : G.eccent c ≤ 2) [DecidableRel G.Adj] {x a0 a : V} (hx : Outer G c x)
    (hfull : (univ.filter (fun y => Outer G c y ∧ G.Adj x y)).card = (G.neighborFinset c).card - 1)
    (hc0 : G.Adj c a0) (h0x : G.Adj a0 x) (ha : G.Adj c a) (hne : a ≠ a0) :
    ∃ y, Outer G c y ∧ G.Adj x y ∧ G.Adj a y := by
  classical
  by_contra hno
  push_neg at hno
  let par : V → V := fun y =>
    if h : Outer G c y then (OMAGraph133RadiusLayers.outer_has_unique_parent G hC hc h).exists.choose
    else c
  have spec : ∀ y, Outer G c y → G.Adj c (par y) ∧ G.Adj (par y) y := by
    intro y hy
    simp only [par, dif_pos hy]
    exact (OMAGraph133RadiusLayers.outer_has_unique_parent G hC hc hy).exists.choose_spec
  let NO := univ.filter (fun y => Outer G c y ∧ G.Adj x y)
  have hmaps : ∀ y ∈ NO, par y ∈ ((G.neighborFinset c).erase a0).erase a := by
    intro y hy
    simp only [NO, mem_filter, mem_univ, true_and] at hy
    obtain ⟨h1, h2⟩ := spec y hy.1
    simp only [mem_erase, mem_neighborFinset]
    refine ⟨?_, ?_, h1⟩
    · intro h; rw [h] at h2; exact hno y hy.1 hy.2 h2
    · exact (OMAGraph133RadiusLayers.outer_edge_parents_ne G hT ⟨hc0, h0x⟩ ⟨h1, h2⟩ hy.2).symm
  have hinj : Set.InjOn par NO := by
    intro y1 hy1 y2 hy2 he
    simp only [NO, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hy1 hy2
    obtain ⟨p1, q1⟩ := spec y1 hy1.1
    obtain ⟨p2, q2⟩ := spec y2 hy2.1
    rw [he] at p1 q1
    exact OMAGraph133RadiusLayers.fixed_fiber_neighbor_unique G hC hx ⟨p1, q1⟩ ⟨p2, q2⟩ hy1.2 hy2.2
  have hle := card_le_card_of_injOn par hmaps hinj
  have ha_mem : a ∈ (G.neighborFinset c).erase a0 := by simp [hne, ha]
  have ha0_mem : a0 ∈ G.neighborFinset c := by simp [hc0]
  rw [card_erase_of_mem ha_mem, card_erase_of_mem ha0_mem] at hle
  have : 2 ≤ (G.neighborFinset c).card := by
    have := card_le_card (show {a, a0} ⊆ G.neighborFinset c by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [ha, hc0])
    rwa [card_pair hne] at this
  change NO.card = _ at hfull
  omega

/-- Core: degree `d ≥ 4` center with more than `d(d-1)` full outer vertices gives `d + 3 ≤ p`. -/
theorem core (hT : ¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (hC : ¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)
    {c : V} (hc : G.eccent c ≤ 2) [DecidableRel G.Adj]
    (hd : 4 ≤ (G.neighborFinset c).card)
    (hfull : (G.neighborFinset c).card * ((G.neighborFinset c).card - 1) <
      (univ.filter (fun x => Outer G c x ∧ (univ.filter (fun y => Outer G c y ∧ G.Adj x y)).card =
        (G.neighborFinset c).card - 1)).card) :
    (G.neighborFinset c).card + 3 ≤ G.path := by
  classical
  let par : V → V := fun y =>
    if h : Outer G c y then (OMAGraph133RadiusLayers.outer_has_unique_parent G hC hc h).exists.choose
    else c
  have spec : ∀ y, Outer G c y → G.Adj c (par y) ∧ G.Adj (par y) y := by
    intro y hy
    simp only [par, dif_pos hy]
    exact (OMAGraph133RadiusLayers.outer_has_unique_parent G hC hc hy).exists.choose_spec
  set Full := univ.filter (fun x => Outer G c x ∧
    (univ.filter (fun y => Outer G c y ∧ G.Adj x y)).card = (G.neighborFinset c).card - 1)
  have memFull : ∀ x ∈ Full, Outer G c x ∧
      (univ.filter (fun y => Outer G c y ∧ G.Adj x y)).card = (G.neighborFinset c).card - 1 := by
    intro x hx
    exact (mem_filter.mp hx).2
  obtain ⟨i, hi, hbig⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := Full) (t := G.neighborFinset c) (f := par) (n := (G.neighborFinset c).card - 1)
    (fun x hx => by simpa using (spec x (memFull x hx).1).1) hfull
  have hci : G.Adj c i := by simpa using hi
  set X := Full.filter (fun y => par y = i)
  have hX : ∀ x ∈ X, Outer G c x ∧ G.Adj i x := by
    intro x hx
    obtain ⟨hxF, hpx⟩ := mem_filter.mp hx
    have := spec x (memFull x hxF).1
    exact ⟨(memFull x hxF).1, hpx ▸ this.2⟩
  have hXf : ∀ x ∈ X, ∀ a, G.Adj c a → a ≠ i → ∃ y, Outer G c y ∧ G.Adj x y ∧ G.Adj a y := by
    intro x hx a ha hai
    obtain ⟨hxF, -⟩ := mem_filter.mp hx
    exact full_hits hT hC hc (memFull x hxF).1 (memFull x hxF).2 hci (hX x hx).2 ha hai
  exact long_path hT hC hc hci hX hXf hd (by omega)

end OursH1

open OursH1 SimpleGraph in
/-- Leaf `R1.H1.R1.H2.R1.H4.R1.H1.R1.H1`: its hypotheses are contradictory. -/
theorem OMA.solution :
    OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro α _ _ _ G _ hC _ hT hr hp6 _ _ _ hex
  classical
  exfalso
  obtain ⟨c, hc, hd, hfull⟩ := hex
  have hr' : G.radius = 2 := (ENat.toNat_eq_iff (by decide : (2 : ℕ) ≠ 0)).mp hr
  have hc2 : G.eccent c ≤ 2 := by rw [hc, hr']
  have hdc : (G.neighborFinset c).card = G.path - 2 := by
    rw [card_neighborFinset_eq_degree, ← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, hd]
  rw [hd] at hfull
  simp only at hfull
  have key : (G.neighborFinset c).card * ((G.neighborFinset c).card - 1) <
      (Finset.univ.filter (fun x => Outer G c x ∧
        (Finset.univ.filter (fun y => Outer G c y ∧ G.Adj x y)).card =
          (G.neighborFinset c).card - 1)).card := by
    rw [hdc]
    refine lt_of_lt_of_le hfull ?_
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective
      (fun x => ⟨x.1.1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨x.1.2, by rw [← card_outer_nbr G c x.1.1 x.1.2]; exact x.2⟩⟩) ?_
    intro a b h
    simp only [Subtype.mk.injEq] at h
    exact Subtype.ext (Subtype.ext h)
  have := core hT hC hc2 (by omega) key
  omega

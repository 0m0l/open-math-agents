import OMAStatements.S_mo_237187

/-!
Each nonzero term has a nearby matching term in each direction because the
endpoint contribution to the cleared recurrence must cancel. Hence every
component of a finite interval meets each full window inside it. If every
late window contains a close pair from different summands, its graph has
fewer components than there are summands. We color alternate windows
directly and use the components of three consecutive windows to color
each intervening window. The two assignments agree whenever the same
color is used across a boundary. Paths in these bounded-size graphs give
a uniform finite set of ratios for the new decomposition.
-/

open OMA.S_mo_237187
open scoped Pointwise Classical

namespace OMA.P_mo_237187

noncomputable section
open Classical

private lemma term_matches {G : Type*} [AddCommGroup G]
    (u : ℕ → Option G) {d n : ℕ} (q : Fin (d + 1) → G →₀ ℤ)
    (eqn : ∀ a : G, (∑ j : Fin (d + 1), (u (n + j.val)).elim 0
      (fun b => q j (a - b))) = 0)
    (i : Fin (d + 1)) (a : G) (hi : u (n + i.val) = some a)
    (hqi : q i ≠ 0) :
    ∃ j : Fin (d + 1), j ≠ i ∧ ∃ b x y : G,
      u (n + j.val) = some b ∧ x ∈ (q i).support ∧ y ∈ (q j).support ∧ a - b = y - x := by
  obtain ⟨x, hx⟩ : ∃ x, q i x ≠ 0 := by
    by_contra! h
    exact hqi (Finsupp.ext (by simpa using h))
  let f := fun j : Fin (d + 1) =>
    (u (n + j.val)).elim 0 (fun b => q j (a + x - b))
  have hfi : f i ≠ 0 := by simpa [f, hi] using hx
  obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ f j ≠ 0 := by
    by_contra! h
    apply hfi
    rw [← Finset.sum_eq_single (s := Finset.univ) i (fun j _ hj => h j hj)
      (fun hi => (hi (Finset.mem_univ i)).elim)]
    exact eqn (a + x)
  cases hb : u (n + j.val) with
  | none => simp [f, hb] at hj
  | some b =>
    refine ⟨j, hji, b, x, a + x - b, hb, by simpa using hx, ?_, by abel⟩
    simpa [f, hb] using hj

private abbrev Vertex {G : Type*} (u : ℕ → Option G) (l h : ℕ) :=
  {i : ℕ // (l ≤ i ∧ i < h) ∧ (u i).isSome}

private def vertexValue {G : Type*} (u : ℕ → Option G) {l h : ℕ}
    (v : Vertex u l h) : G := (u v.val).get v.property.2

private lemma vertexValue_eq {G : Type*} {u : ℕ → Option G} {l h : ℕ}
    (v : Vertex u l h) : u v.val = some (vertexValue u v) := by
  cases he : u v.val with
  | none => have := v.property.2; simp [he] at this
  | some a => simp [vertexValue, he]

private def vertexEmbedding {G : Type*} {u : ℕ → Option G} (l h : ℕ) :
    Vertex u l h ↪ Fin (h - l) where
  toFun v := ⟨v.val - l, by have := v.property.1; omega⟩
  inj' := by
    intro v w he
    have hd := congrArg Fin.val he
    have hv := v.property.1
    have hw := w.property.1
    apply Subtype.ext
    dsimp at hd
    omega

private noncomputable instance vertexFintype {G : Type*} {u : ℕ → Option G} (l h : ℕ) :
    Fintype (Vertex u l h) := Fintype.ofInjective _ (vertexEmbedding l h).injective

private def windowGraph {G : Type*} [AddCommGroup G]
    (u : ℕ → Option G) (E : Finset G) (m l h : ℕ) : SimpleGraph (Vertex u l h) where
  Adj i j := i ≠ j ∧ i.val ≤ j.val + m ∧ j.val ≤ i.val + m ∧
    (vertexValue u i - vertexValue u j ∈ E ∨ vertexValue u j - vertexValue u i ∈ E)
  symm := ⟨by intro i j; tauto⟩
  loopless := ⟨by intro i h; exact h.1 rfl⟩

private abbrev comp {G : Type*} [AddCommGroup G] (u : ℕ → Option G)
    (E : Finset G) (m l h : ℕ) := (windowGraph u E m l h).ConnectedComponent

private def windowInclusion {G : Type*} [AddCommGroup G] {u : ℕ → Option G}
    {E : Finset G} {m l h L H : ℕ} (hl : L ≤ l) (hh : h ≤ H) :
    windowGraph u E m l h →g windowGraph u E m L H where
  toFun i := ⟨i.val, ⟨⟨by have := i.property.1; omega, by have := i.property.1; omega⟩,
    i.property.2⟩⟩
  map_rel' := by
    intro i j hij
    exact ⟨fun h => hij.1 (Subtype.ext (congrArg (fun v : Vertex u L H => v.val) h)),
      hij.2.1, hij.2.2.1, hij.2.2.2⟩

private lemma windowInclusion_val {G : Type*} [AddCommGroup G] {u : ℕ → Option G}
    {E : Finset G} {m l h L H : ℕ} (hl : L ≤ l) (hh : h ≤ H) (i : Vertex u l h) :
    (windowInclusion (E := E) (m := m) hl hh i).val = i.val := rfl

private lemma connected_of_ratio {G : Type*} [AddCommGroup G] {u : ℕ → Option G}
    {E : Finset G} {m l h : ℕ} (i j : Vertex u l h)
    (h₁ : i.val ≤ j.val + m) (h₂ : j.val ≤ i.val + m)
    (he : vertexValue u i - vertexValue u j ∈ E ∨
      vertexValue u j - vertexValue u i ∈ E) :
    (windowGraph u E m l h).connectedComponentMk i =
      (windowGraph u E m l h).connectedComponentMk j := by
  by_cases heq : i = j
  · rw [heq]
  · exact SimpleGraph.ConnectedComponent.eq.mpr
      (SimpleGraph.Adj.reachable (G := windowGraph u E m l h) ⟨heq, h₁, h₂, he⟩)

private lemma move_to_interval {G : Type*} [AddCommGroup G] {u : ℕ → Option G}
    {E : Finset G} {d m N : ℕ} (hd : d ≤ m)
    (fw : ∀ i ≥ N, ∀ a, u i = some a →
      ∃ j b, i < j ∧ j ≤ i + d ∧ u j = some b ∧ a - b ∈ E)
    (bw : ∀ i ≥ N + d, ∀ a, u i = some a →
      ∃ j b, j < i ∧ i ≤ j + d ∧ u j = some b ∧ a - b ∈ E)
    {l h L H : ℕ} (hN : N ≤ L) (hl : L ≤ l) (hh : h ≤ H) (hlen : l + d < h) :
    ∀ z : comp u E m L H, ∃ i : Vertex u L H,
      l ≤ i.val ∧ i.val < h ∧ (windowGraph u E m L H).connectedComponentMk i = z := by
  intro z
  obtain ⟨i, rfl⟩ := Quot.exists_rep z
  let g := windowGraph u E m L H
  let dist := fun i : Vertex u L H => l - i.val + (i.val + 1 - h)
  suffices ∀ n (j : Vertex u L H), dist j = n →
      ∃ k : Vertex u L H, l ≤ k.val ∧ k.val < h ∧
        g.connectedComponentMk k = g.connectedComponentMk j from this _ i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro j hn
    have hj := j.property.1
    by_cases hlow : j.val < l
    · obtain ⟨p,b,hp,hpd,hu,hE⟩ := fw j.val (by omega) _ (vertexValue_eq j)
      let k : Vertex u L H := ⟨p, ⟨⟨by omega, by omega⟩, by simp [hu]⟩⟩
      have hb : vertexValue u k = b :=
        Option.some.inj ((vertexValue_eq k).symm.trans hu)
      have hk : dist k < n := by dsimp [dist,k] at *; omega
      obtain ⟨i,h₁,h₂,heq⟩ := ih _ hk k rfl
      refine ⟨i,h₁,h₂,heq.trans (connected_of_ratio k j (by dsimp [k]; omega)
        (by dsimp [k]; omega) (Or.inr ?_))⟩
      rwa [hb]
    · by_cases hhigh : h ≤ j.val
      · obtain ⟨p,b,hp,hpd,hu,hE⟩ := bw j.val (by omega) _ (vertexValue_eq j)
        let k : Vertex u L H := ⟨p, ⟨⟨by omega, by omega⟩, by simp [hu]⟩⟩
        have hb : vertexValue u k = b :=
          Option.some.inj ((vertexValue_eq k).symm.trans hu)
        have hk : dist k < n := by dsimp [dist,k] at *; omega
        obtain ⟨i,h₁,h₂,heq⟩ := ih _ hk k rfl
        refine ⟨i,h₁,h₂,heq.trans (connected_of_ratio k j (by dsimp [k]; omega)
          (by dsimp [k]; omega) (Or.inr ?_))⟩
        rwa [hb]
      · exact ⟨j, by omega, by omega, rfl⟩

end
end OMA.P_mo_237187

namespace OMA.P_mo_237187
noncomputable section
open Classical

private lemma componentMap_surjective {G : Type*} [AddCommGroup G] {u : ℕ → Option G}
    {E : Finset G} {d m N : ℕ} (hd : d ≤ m)
    (fw : ∀ i ≥ N, ∀ a, u i = some a →
      ∃ j b, i < j ∧ j ≤ i + d ∧ u j = some b ∧ a - b ∈ E)
    (bw : ∀ i ≥ N + d, ∀ a, u i = some a →
      ∃ j b, j < i ∧ i ≤ j + d ∧ u j = some b ∧ a - b ∈ E)
    {l h L H : ℕ} (hN : N ≤ L) (hl : L ≤ l) (hh : h ≤ H) (hlen : l + d < h) :
    Function.Surjective (SimpleGraph.ConnectedComponent.map
      (windowInclusion (u := u) (E := E) (m := m) hl hh)) := by
  intro z
  obtain ⟨i, hil, hih, hiz⟩ := move_to_interval hd fw bw hN hl hh hlen z
  let j : Vertex u l h := ⟨i.val, ⟨⟨hil, hih⟩, i.property.2⟩⟩
  refine ⟨(windowGraph u E m l h).connectedComponentMk j, ?_⟩
  rw [SimpleGraph.ConnectedComponent.map_mk]
  exact hiz

private def ratioBox {G : Type*} [AddCommGroup G] (E : Finset G) : ℕ → Finset G
  | 0 => {0}
  | n + 1 => ratioBox E n ∪ (E + ratioBox E n)

private lemma walkRatio {G : Type*} [AddCommGroup G] {u : ℕ → Option G}
    {E : Finset G} {m l h : ℕ} {i j : Vertex u l h}
    (p : (windowGraph u E m l h).Walk i j) :
    vertexValue u i - vertexValue u j ∈ ratioBox (E ∪ -E) p.length := by
  induction p with
  | nil => simp [ratioBox]
  | @cons i j k he p ih =>
    apply Finset.mem_union_right
    apply Finset.mem_add.mpr
    refine ⟨vertexValue u i - vertexValue u j, ?_,
      vertexValue u j - vertexValue u k, ih, by abel⟩
    rcases he.2.2.2 with hn | hn
    · exact Finset.mem_union_left _ hn
    · apply Finset.mem_union_right
      simpa using hn

private lemma compRatio {G : Type*} [AddCommGroup G] {u : ℕ → Option G}
    {E : Finset G} {m l h bound : ℕ} {i j : Vertex u l h} (hlen : h - l ≤ bound)
    (heq : (windowGraph u E m l h).connectedComponentMk i =
      (windowGraph u E m l h).connectedComponentMk j) :
    vertexValue u i - vertexValue u j ∈ ratioBox (E ∪ -E) bound := by
  obtain ⟨walk⟩ := SimpleGraph.ConnectedComponent.eq.mp heq
  let p := walk.toPath
  have hlt := p.property.length_lt
  have hcard := Fintype.card_le_of_embedding (vertexEmbedding (u := u) l h)
  rw [Fintype.card_fin] at hcard
  have mono : Monotone (ratioBox (E ∪ -E)) := monotone_nat_of_le_succ
    (fun n => Finset.subset_union_left)
  exact mono (by omega) (walkRatio p.val)

private lemma coreCard {G : Type*} [AddCommGroup G] {u : ℕ → Option G}
    {E K S : Finset G} {m l r : ℕ} (c : ℕ → Fin r)
    (hK : K ⊆ E) (hS : S ⊆ E)
    (hc : ∀ i j a b, i ≤ j + m → j ≤ i + m →
      u i = some a → u j = some b → c i = c j → a - b ∈ K)
    (hbad : ∃ i j a b, l ≤ i ∧ i ≤ l + m ∧ l ≤ j ∧ j ≤ l + m ∧
      u i = some a ∧ u j = some b ∧ c i ≠ c j ∧ a - b ∈ S) :
    @Fintype.card (comp u E m l (l + m + 1)) (Fintype.ofFinite _) < r := by
  let g := windowGraph u E m l (l+m+1)
  let inst : Fintype g.ConnectedComponent := Fintype.ofFinite _
  let rep : g.ConnectedComponent → Vertex u l (l+m+1) :=
    fun z => Classical.choose (Quot.exists_rep z)
  have hrep (z : g.ConnectedComponent) : g.connectedComponentMk (rep z) = z :=
    Classical.choose_spec (Quot.exists_rep z)
  have same (i j : Vertex u l (l+m+1)) (heq : c i.val = c j.val) :
      g.connectedComponentMk i = g.connectedComponentMk j := by
    have hi := i.property.1
    have hj := j.property.1
    exact connected_of_ratio i j (by omega) (by omega)
      (Or.inl (hK (hc _ _ _ _ (by omega) (by omega) (vertexValue_eq i) (vertexValue_eq j) heq)))
  let lab := fun z : g.ConnectedComponent => c (rep z).val
  have hinj : Function.Injective lab := by
    intro x y he
    exact (hrep x).symm.trans ((same _ _ he).trans (hrep y))
  have hns : ¬ Function.Surjective lab := by
    intro h
    obtain ⟨i,j,a,b,hil,hih,hjl,hjh,hi,hj,hij,hSij⟩ := hbad
    let v : Vertex u l (l+m+1) := ⟨i, ⟨⟨hil, by omega⟩, by simp [hi]⟩⟩
    let w : Vertex u l (l+m+1) := ⟨j, ⟨⟨hjl, by omega⟩, by simp [hj]⟩⟩
    have hv : vertexValue u v = a := Option.some.inj ((vertexValue_eq v).symm.trans hi)
    have hw : vertexValue u w = b := Option.some.inj ((vertexValue_eq w).symm.trans hj)
    have hcomp : g.connectedComponentMk v = g.connectedComponentMk w :=
      connected_of_ratio v w (by dsimp [v,w]; omega) (by dsimp [v,w]; omega)
        (Or.inl (by rw [hv, hw]; exact hS hSij))
    obtain ⟨x, hx⟩ := h (c i)
    obtain ⟨y, hy⟩ := h (c j)
    have heq : x = y := (hrep x).symm.trans ((same _ v hx).trans
      (hcomp.trans ((same _ w hy).symm.trans (hrep y))))
    exact hij (hx.symm.trans (heq ▸ hy))
  simpa using Fintype.card_lt_of_injective_not_surjective lab hinj hns

end
end OMA.P_mo_237187


namespace OMABridgeColoring

private noncomputable def extendEmbedding {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (source : β ↪ α) (target : β ↪ γ) (hcard : Fintype.card α ≤ Fintype.card γ) :
    { f : α ↪ γ // ∀ b : β, f (source b) = target b } := by
  classical
  let sourceRange := Set.range source
  let targetRange := Set.range target
  have hcompl : Fintype.card (↥sourceRangeᶜ) ≤ Fintype.card (↥targetRangeᶜ) := by
    rw [Fintype.card_compl_set, Fintype.card_compl_set]
    change Fintype.card α - Fintype.card (Set.range source) ≤
      Fintype.card γ - Fintype.card (Set.range target)
    rw [Fintype.card_range source, Fintype.card_range target]
    exact Nat.sub_le_sub_right hcard _
  let outside := Classical.choice (Function.Embedding.nonempty_of_card_le hcompl)
  let inside := (Equiv.ofInjective source source.injective).symm.trans
    (Equiv.ofInjective target target.injective)
  refine ⟨(Equiv.Set.sumCompl sourceRange).symm.toEmbedding.trans
    ((inside.toEmbedding.sumMap outside).trans (Equiv.Set.sumCompl targetRange).toEmbedding), ?_⟩
  intro b
  have hb : source b ∈ sourceRange := ⟨b, rfl⟩
  change Equiv.Set.sumCompl targetRange
    (Sum.map inside outside ((Equiv.Set.sumCompl sourceRange).symm (source b))) = target b
  rw [Equiv.Set.sumCompl_symm_apply_of_mem hb]
  change (inside ⟨source b, hb⟩ : γ) = target b
  change ((Equiv.ofInjective target target.injective)
    ((Equiv.ofInjective source source.injective).symm ⟨source b, hb⟩) : γ) = target b
  rw [Equiv.ofInjective_symm_apply]
  rfl

theorem exists_compatible_embeddings {k : ℕ} (A B : ℕ → Type*)
    [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]
    (left : ∀ n, A n → B n) (right : ∀ n, A (n+1) → B n)
    (hleft : ∀ n, Function.Surjective (left n)) (hright : ∀ n, Function.Surjective (right n))
    (hcard : ∀ n, Fintype.card (A n) ≤ k) :
    ∃ (ac : ∀ n, A n ↪ Fin k) (bc : ∀ n, B n ↪ Fin k),
      (∀ n a b, ac n a = bc n b → left n a = b) ∧
      (∀ n a b, ac (n+1) a = bc n b → right n a = b) := by
  classical
  let leftSection (n : ℕ) : B n ↪ A n :=
    ⟨fun b => Classical.choose (hleft n b),
      fun {b c} h => (Classical.choose_spec (hleft n b)).symm.trans
        ((congrArg (left n) h).trans (Classical.choose_spec (hleft n c)))⟩
  let rightSection (n : ℕ) : B n ↪ A (n+1) :=
    ⟨fun b => Classical.choose (hright n b),
      fun {b c} h => (Classical.choose_spec (hright n b)).symm.trans
        ((congrArg (right n) h).trans (Classical.choose_spec (hright n c)))⟩
  have hfin (n : ℕ) : Fintype.card (A n) ≤ Fintype.card (Fin k) := by simpa using hcard n
  let start := Classical.choice (Function.Embedding.nonempty_of_card_le (hfin 0))
  let advance (n : ℕ) (previous : A n ↪ Fin k) :=
    extendEmbedding (rightSection n) ((leftSection n).trans previous) (hfin (n+1))
  let ac : ∀ n, A n ↪ Fin k := Nat.rec start (fun n previous => (advance n previous).val)
  let bc (n : ℕ) := (leftSection n).trans (ac n)
  refine ⟨ac, bc, ?_, ?_⟩
  · intro n a b h
    have ha : a = leftSection n b := (ac n).injective h
    rw [ha]
    exact Classical.choose_spec (hleft n b)
  · intro n a b h
    have hc : ac (n+1) (rightSection n b) = bc n b := (advance n (ac n)).property b
    have ha : a = rightSection n b := (ac (n+1)).injective (h.trans hc.symm)
    rw [ha]
    exact Classical.choose_spec (hright n b)

end OMABridgeColoring

namespace OMA.P_mo_237187
noncomputable section

private lemma shorten {G : Type*} [AddCommGroup G] {u : ℕ → Option G}
    {E K S : Finset G} {d m N T r : ℕ} (c : ℕ → Fin r) (hd : d ≤ m)
    (fw : ∀ i ≥ N, ∀ a, u i = some a →
      ∃ j b, i < j ∧ j ≤ i + d ∧ u j = some b ∧ a - b ∈ E)
    (bw : ∀ i ≥ N + d, ∀ a, u i = some a →
      ∃ j b, j < i ∧ i ≤ j + d ∧ u j = some b ∧ a - b ∈ E)
    (hK : K ⊆ E) (hS : S ⊆ E)
    (hc : ∀ i j a b, i ≤ j + m → j ≤ i + m →
      u i = some a → u j = some b → c i = c j → a - b ∈ K)
    (bad : ∀ l ≥ T, ∃ i j a b, l ≤ i ∧ i ≤ l + m ∧ l ≤ j ∧ j ≤ l + m ∧
      u i = some a ∧ u j = some b ∧ c i ≠ c j ∧ a - b ∈ S) :
    ∃ e : ℕ → Fin (r - 1), BoundedRatios u m e := by
  let start := max N T
  let pos := fun k : ℕ => start + k * (m + 1)
  have pm : Monotone pos := fun _ _ h => Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  have ps (k : ℕ) : pos (k+1) = pos k + m + 1 := by
    simp only [pos, Nat.add_mul, Nat.one_mul]
    omega
  have p3 (k : ℕ) : pos (k+3) = pos k + 3 * (m+1) := by
    simp only [pos, Nat.add_mul, Nat.add_assoc]
  have before (k : ℕ) : start ≤ pos k := Nat.le_add_right _ _
  have hn (k : ℕ) : N ≤ pos k := le_trans (le_max_left _ _) (before k)
  have ht (k : ℕ) : T ≤ pos k := le_trans (le_max_right _ _) (before k)
  have hr : 1 < r := by
    obtain ⟨i,j,a,b,_,_,_,_,_,_,hne,_⟩ := bad T le_rfl
    have hvi := (c i).isLt
    have hvj := (c j).isLt
    have huv : (c i).val ≠ (c j).val := fun h => hne (Fin.ext h)
    omega
  let A := fun k => comp u E m (pos (2*k)) (pos (2*k+1))
  let B := fun k => comp u E m (pos (2*k)) (pos (2*k+3))
  let instA (k : ℕ) : Fintype (A k) := Fintype.ofFinite _
  let instB (k : ℕ) : Fintype (B k) := Fintype.ofFinite _
  let left (k : ℕ) : A k → B k := SimpleGraph.ConnectedComponent.map
    (windowInclusion le_rfl (pm (by omega)))
  let right (k : ℕ) : A (k+1) → B k := SimpleGraph.ConnectedComponent.map
    (windowInclusion (pm (by omega)) (pm (by omega)))
  have hleft (k : ℕ) : Function.Surjective (left k) :=
    componentMap_surjective hd fw bw (hn _) le_rfl (pm (by omega))
      (by rw [ps]; omega)
  have hright (k : ℕ) : Function.Surjective (right k) :=
    componentMap_surjective hd fw bw (hn _) (pm (by omega)) (pm (by omega))
      (by rw [ps]; omega)
  have hcard (k : ℕ) : Fintype.card (A k) ≤ r - 1 := by
    have h := coreCard c hK hS hc (bad (pos (2*k)) (ht _))
    change @Fintype.card (comp u E m (pos (2*k)) (pos (2*k+1))) (Fintype.ofFinite _) ≤ _
    rw [ps]
    omega
  obtain ⟨ac, bc, haleft, haright⟩ :=
    OMABridgeColoring.exists_compatible_embeddings A B left right hleft hright hcard
  let even (k : ℕ) (i : Vertex u (pos (2*k)) (pos (2*k+1))) : Fin (r-1) :=
    ac k ((windowGraph u E m _ _).connectedComponentMk i)
  let odd (k : ℕ) (i : Vertex u (pos (2*k)) (pos (2*k+3))) : Fin (r-1) :=
    bc k ((windowGraph u E m _ _).connectedComponentMk i)
  let cell := fun i : ℕ => (i-start) / (m+1)
  have cell_start (i : ℕ) (hi : start ≤ i) : pos (cell i) ≤ i := by
    dsimp [cell, pos]
    have := Nat.div_mul_le_self (i-start) (m+1)
    omega
  have cell_end (i : ℕ) (hi : start ≤ i) : i < pos (cell i+1) := by
    rw [ps]
    dsimp [cell, pos]
    have h := Nat.mod_add_div (i-start) (m+1)
    rw [Nat.mul_comm] at h
    have := Nat.mod_lt (i-start) (by omega : 0 < m+1)
    omega
  have cell_close (i j : ℕ) (hi : start ≤ i) (hj : start ≤ j)
      (hij : i ≤ j) (hji : j ≤ i+m) : cell i ≤ cell j ∧ cell j ≤ cell i + 1 := by
    refine ⟨Nat.div_le_div_right (by omega), ?_⟩
    by_contra! hd
    have h := le_trans (pm (show cell i + 2 ≤ cell j by omega)) (cell_start j hj)
    have hi' := cell_end i hi
    rw [show cell i+2 = (cell i+1)+1 by omega, ps] at h
    omega
  let e (i : ℕ) : Fin (r-1) :=
    if hi : start ≤ i ∧ (u i).isSome then
      if ht : cell i % 2 = 0 then
        even (cell i / 2) ⟨i, ⟨⟨by
          rw [show 2*(cell i/2) = cell i by omega]
          exact cell_start _ hi.1, by
          rw [show 2*(cell i/2)+1 = cell i+1 by omega]
          exact cell_end _ hi.1⟩, hi.2⟩⟩
      else
        odd (cell i / 2) ⟨i, ⟨⟨
          le_trans (pm (by omega)) (cell_start _ hi.1),
          lt_of_lt_of_le (cell_end _ hi.1) (pm (by omega))⟩, hi.2⟩⟩
    else ⟨0, by omega⟩
  have e_even (k : ℕ) (i : Vertex u (pos (2*k)) (pos (2*k+1)))
      (he : cell i.val = 2*k) : e i.val = even k i := by
    have hi : start ≤ i.val ∧ (u i.val).isSome :=
      ⟨le_trans (before _) i.property.1.1, i.property.2⟩
    simp only [e, dif_pos hi, dif_pos (show cell i.val % 2 = 0 by omega)]
    have hk : cell i.val / 2 = k := by omega
    have aux (j : ℕ) (hjk : j = k) (v : Vertex u (pos (2*j)) (pos (2*j+1)))
        (hvi : v.val = i.val) : even j v = even k i := by
      subst j
      exact congrArg (even k) (Subtype.ext hvi)
    exact aux _ hk _ rfl
  have e_odd (k : ℕ) (i : Vertex u (pos (2*k)) (pos (2*k+3)))
      (he : cell i.val = 2*k+1) : e i.val = odd k i := by
    have hi : start ≤ i.val ∧ (u i.val).isSome :=
      ⟨le_trans (before _) i.property.1.1, i.property.2⟩
    simp only [e, dif_pos hi, dif_neg (show ¬ cell i.val % 2 = 0 by omega)]
    have hk : cell i.val / 2 = k := by omega
    have aux (j : ℕ) (hjk : j = k) (v : Vertex u (pos (2*j)) (pos (2*j+3)))
        (hvi : v.val = i.val) : odd j v = odd k i := by
      subst j
      exact congrArg (odd k) (Subtype.ext hvi)
    exact aux _ hk _ rfl
  let W := 3*(m+1)
  let D := ratioBox (E ∪ -E) W
  have lenEven (k : ℕ) : pos (2*k+1) - pos (2*k) ≤ W := by rw [ps]; dsimp [W]; omega
  have lenOdd (k : ℕ) : pos (2*k+3) - pos (2*k) ≤ W := by rw [p3]; dsimp [W]; omega
  have tail (i j : ℕ) (hi : start ≤ i) (hj : start ≤ j) (hij : i ≤ j)
      (hji : j ≤ i + m) (hu : (u i).isSome) (hv : (u j).isSome)
      (he : e i = e j) : (u i).get hu - (u j).get hv ∈ D := by
    obtain ⟨h₁,h₂⟩ := cell_close i j hi hj hij hji
    let k := cell i / 2
    have core (t : ℕ) (x : ℕ) (hx : cell x = 2*t) (hxs : start ≤ x)
        (hxu : (u x).isSome) : ∃ v : Vertex u (pos (2*t)) (pos (2*t+1)),
        v.val = x ∧ even t v = e x := by
      have hl := cell_start x hxs
      have hh := cell_end x hxs
      rw [hx] at hl hh
      exact ⟨⟨x, ⟨⟨hl, hh⟩, hxu⟩⟩, rfl, (e_even _ _ hx).symm⟩
    have bridge (t x : ℕ) (hx : cell x = 2*t+1) (hxs : start ≤ x)
        (hxu : (u x).isSome) : ∃ v : Vertex u (pos (2*t)) (pos (2*t+3)),
        v.val = x ∧ odd t v = e x := by
      have hl := cell_start x hxs
      have hh := cell_end x hxs
      rw [hx] at hl hh
      exact ⟨⟨x, ⟨⟨le_trans (pm (by omega)) hl, lt_of_lt_of_le hh (pm (by omega))⟩, hxu⟩⟩,
        rfl, (e_odd _ _ hx).symm⟩
    by_cases p : cell i % 2 = 0
    · have hki : cell i = 2*k := by dsimp [k]; omega
      obtain ⟨x,hx,hxc⟩ := core k i hki hi hu
      by_cases same : cell j = cell i
      · obtain ⟨y,hy,hyc⟩ := core k j (same.trans hki) hj hv
        have hxye := (ac k).injective (hxc.trans (he.trans hyc.symm))
        simpa [vertexValue, hx, hy] using compRatio (lenEven k) hxye
      · obtain ⟨y,hy,hyc⟩ := bridge k j (by omega) hj hv
        have hxye := haleft k _ _ (hxc.trans (he.trans hyc.symm))
        simp only [left, SimpleGraph.ConnectedComponent.map_mk] at hxye
        simpa only [windowInclusion_val, vertexValue, hx, hy, D] using compRatio (lenOdd k) hxye
    · have hki : cell i = 2*k+1 := by dsimp [k]; omega
      obtain ⟨x,hx,hxc⟩ := bridge k i hki hi hu
      by_cases same : cell j = cell i
      · obtain ⟨y,hy,hyc⟩ := bridge k j (same.trans hki) hj hv
        have hxye := (bc k).injective (hxc.trans (he.trans hyc.symm))
        simpa [vertexValue, hx, hy] using compRatio (lenOdd k) hxye
      · obtain ⟨y,hy,hyc⟩ := core (k+1) j (by omega) hj hv
        have hxye := haright k _ _ (hyc.trans (he.symm.trans hxc.symm))
        simp only [right, SimpleGraph.ConnectedComponent.map_mk] at hxye
        simpa only [windowInclusion_val, vertexValue, hx, hy, D] using compRatio (lenOdd k) hxye.symm
  let P := (Finset.range (start+m+1)).image (fun i => (u i).getD 0)
  refine ⟨e, D ∪ -D ∪ (P - P), ?_⟩
  intro i j a b hij hji hu hv he
  have hs (x : ℕ) (z : G) (h : x < start+m+1) (hz : u x = some z) : z ∈ P := by
    exact Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr h, by simp [hz]⟩
  by_cases hi : start ≤ i
  · by_cases hj : start ≤ j
    · have hua : (u i).isSome := by simp [hu]
      have hvb : (u j).isSome := by simp [hv]
      by_cases hh : i ≤ j
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (by simpa [hu,hv] using tail i j hi hj hh hji hua hvb he))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by
          have hd' : b - a ∈ D := by simpa [hu,hv] using
            (tail j i hj hi (by omega) hij hvb hua he.symm)
          exact Finset.mem_neg.mpr ⟨b-a, hd', by abel⟩))
    · exact Finset.mem_union_right _ (Finset.mem_sub.mpr
        ⟨a, hs i a (by omega) hu, b, hs j b (by omega) hv, rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_sub.mpr
      ⟨a, hs i a (by omega) hu, b, hs j b (by omega) hv, rfl⟩)

end
end OMA.P_mo_237187

open OMA.P_mo_237187 in
theorem OMA.solution : type_of% @OMA.S_mo_237187.main := by
  classical
  intro G _ u m r c rec bounded minimal S T
  obtain ⟨d,N,q,hd,hq0,hqd,heqn⟩ := rec
  obtain ⟨K,hK⟩ := bounded
  by_contra! bad
  let Q := (Finset.univ : Finset (Fin (d+1))).biUnion (fun j => (q j).support)
  let E := K ∪ S ∪ (Q-Q)
  have hQ (j : Fin (d+1)) (z : G) (h : z ∈ (q j).support) : z ∈ Q :=
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, h⟩
  have fw (i : ℕ) (hi : N ≤ i) (a : G) (hu : u i = some a) :
      ∃ j b, i < j ∧ j ≤ i+d ∧ u j = some b ∧ a-b ∈ E := by
    obtain ⟨j,hj,b,x,y,hb,hx,hy,hxy⟩ :=
      term_matches u q (heqn i hi) 0 a (by simpa using hu) hq0
    have hj0 : 0 < j.val := by
      by_contra! hn
      exact hj (Fin.ext (by simpa using hn))
    exact ⟨i+j.val,b,by omega,by have := j.isLt; omega,hb,
      Finset.mem_union_right _ (Finset.mem_sub.mpr ⟨y,hQ _ _ hy,x,hQ _ _ hx,hxy.symm⟩)⟩
  have bw (i : ℕ) (hi : N+d ≤ i) (a : G) (hu : u i = some a) :
      ∃ j b, j < i ∧ i ≤ j+d ∧ u j = some b ∧ a-b ∈ E := by
    obtain ⟨j,hj,b,x,y,hb,hx,hy,hxy⟩ :=
      term_matches u q (heqn (i-d) (by omega)) (Fin.last d) a
        (by simpa [show i-d+d=i by omega] using hu) hqd
    have hjd : j.val < d := by
      by_contra! hn
      have := j.isLt
      exact hj (Fin.ext (show j.val = d by omega))
    exact ⟨i-d+j.val,b,by omega,by omega,hb,
      Finset.mem_union_right _ (Finset.mem_sub.mpr ⟨y,hQ _ _ hy,x,hQ _ _ hx,hxy.symm⟩)⟩
  obtain ⟨e,he⟩ := shorten c hd fw bw
    (fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h))
    (fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ h)) hK bad
  have h := minimal (r-1) e he
  have hpos := (c 0).isLt
  omega

import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R1_H1_R1

-- Step AlspachConjecture.alspach_conjecture.variants.even.R1.H1.R1.H1: hypothesis H1 of reduction AlspachConjecture.alspach_conjecture.variants.even.R1.H1.R1
-- Credit: @circular-reference-101

namespace AlspachH1

open SimpleGraph Equiv

/-- Transport a cycle along a graph isomorphism. -/
def cmap {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (c : Cycle G) :
    Cycle H :=
  ⟨φ c.base, c.walk.map φ.toHom, c.isCycle.map φ.injective⟩

theorem cmap_edges {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (c : Cycle G) : (cmap φ c).edges = c.edges.map (Sym2.map φ) := by
  show (Walk.map φ.toHom c.walk).edges = _
  rw [Walk.edges_map]
  rfl

theorem cmap_length {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (c : Cycle G) : (cmap φ c).length = c.length := by
  show (Walk.map φ.toHom c.walk).length = _
  rw [Walk.length_map]
  rfl

theorem transport {V W : Type*} {_ : Fintype V} {_ : Fintype W} {_ : DecidableEq V}
    {_ : DecidableEq W}
    {G : SimpleGraph V} {H : SimpleGraph W} {_ : DecidableRel G.Adj} {_ : DecidableRel H.Adj}
    (φ : G ≃g H) (C : Multiset (Cycle G)) (hC : AlspachConjecture.IsCycleDecomposition G C) :
    AlspachConjecture.IsCycleDecomposition H (C.map (cmap φ)) ∧
      AlspachConjecture.lengths (C.map (cmap φ)) = AlspachConjecture.lengths C := by
  constructor
  · intro e he
    set e' := Sym2.map φ.symm e with he'_def
    have hee : e = Sym2.map φ e' := by
      rw [he'_def, Sym2.map_map]
      have : (⇑φ ∘ ⇑φ.symm) = id := by funext x; simp
      rw [this, Sym2.map_id, id]
    have he' : e' ∈ G.edgeFinset := by
      rw [mem_edgeFinset] at he ⊢
      induction e using Sym2.ind with
      | h x y =>
        simp only [he'_def, Sym2.map_mk, mem_edgeSet] at he ⊢
        exact (φ.symm.map_adj_iff).mpr he
    have key : ∀ c : Cycle G, e ∈ (cmap φ c).edges ↔ e' ∈ c.edges := by
      intro c
      rw [cmap_edges, hee]
      exact List.mem_map_of_injective (Sym2.map.injective φ.injective)
    have h1 := hC e' he'
    rw [Multiset.filter_map, Multiset.card_map]
    convert h1 using 2
    exact Multiset.filter_congr (fun c _ => key c)
  · simp only [AlspachConjecture.lengths, Multiset.map_map]
    congr 1
    funext c
    exact cmap_length φ c

/-- A fixed-point-free involution of `Fin n` has cycle type `replicate (n / 2) 2`. -/
theorem cycleType_inv {n : ℕ} (hn : 0 < n) (σ : Perm (Fin n)) (hinv : ∀ x, σ (σ x) = x)
    (hfix : ∀ x, σ x ≠ x) : σ.cycleType = Multiset.replicate (n / 2) 2 := by
  have h2 : σ ^ 2 = 1 := by
    ext x
    simp [sq, Perm.mul_apply, hinv]
  have hne : σ ≠ 1 := fun h => hfix ⟨0, hn⟩ (by rw [h]; rfl)
  have ho : orderOf σ = 2 := orderOf_eq_prime h2 hne
  obtain ⟨k, hk⟩ := Perm.cycleType_prime_order (ho ▸ Nat.prime_two)
  have hs := Perm.sum_cycleType σ
  have hsupp : σ.support = Finset.univ :=
    Finset.eq_univ_of_forall (fun x => Perm.mem_support.mpr (hfix x))
  rw [hk, ho, hsupp, Multiset.sum_replicate, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hs
  rw [hk, ho]
  congr 1
  omega

/-- The standard pairing `2i ↔ 2i+1` on `Fin n`, `n` even. -/
def sfun {n : ℕ} (hn : Even n) (k : Fin n) : Fin n :=
  ⟨if k.val % 2 = 0 then k.val + 1 else k.val - 1, by
    obtain ⟨j, hj⟩ := hn
    have := k.isLt
    split_ifs <;> omega⟩

theorem sfun_val {n : ℕ} (hn : Even n) (k : Fin n) :
    (sfun hn k).val = if k.val % 2 = 0 then k.val + 1 else k.val - 1 := rfl

theorem sfun_inv {n : ℕ} (hn : Even n) (k : Fin n) : sfun hn (sfun hn k) = k := by
  apply Fin.ext
  rw [sfun_val, sfun_val]
  split_ifs <;> omega

theorem sfun_ne {n : ℕ} (hn : Even n) (k : Fin n) : sfun hn k ≠ k := by
  intro h
  have := congrArg Fin.val h
  rw [sfun_val] at this
  split_ifs at this <;> omega

/-- The cocktail-party graph. -/
def cocktail (n : ℕ) : SimpleGraph (Fin n) where
  Adj a b := a.val / 2 ≠ b.val / 2
  symm := ⟨fun _ _ h e => h e.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

theorem cocktail_adj_iff {n : ℕ} (hn : Even n) (a b : Fin n) :
    (cocktail n).Adj a b ↔ a ≠ b ∧ b ≠ sfun hn a := by
  show a.val / 2 ≠ b.val / 2 ↔ _
  simp only [ne_eq, Fin.ext_iff, sfun_val]
  split_ifs <;> omega

theorem iso_exists (n : ℕ) (hn : Even n) (I : (completeGraph (Fin n)).Subgraph)
    (hI : I.IsPerfectMatching) :
    Nonempty (cocktail n ≃g (completeGraph (Fin n) \ I.spanningCoe)) := by
  rw [Subgraph.isPerfectMatching_iff] at hI
  choose f hf hfu using hI
  have hfinv : ∀ v, f (f v) = v := fun v => (hfu (f v) v (I.adj_symm (hf v))).symm
  have hffix : ∀ v, f v ≠ v := fun v h => by
    have := I.adj_sub (hf v)
    rw [h] at this
    exact (completeGraph (Fin n)).loopless.irrefl v this
  let fp : Perm (Fin n) := Function.Involutive.toPerm f hfinv
  let sp : Perm (Fin n) := Function.Involutive.toPerm (sfun hn) (sfun_inv hn)
  obtain ⟨c, hc⟩ : ∃ c : Perm (Fin n), c * sp * c⁻¹ = fp := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      exact ⟨1, Subsingleton.elim _ _⟩
    · apply isConj_iff.mp
      rw [Perm.isConj_iff_cycleType_eq,
        cycleType_inv hpos sp (sfun_inv hn) (sfun_ne hn),
        cycleType_inv hpos fp hfinv hffix]
  have hcf : ∀ x, f (c x) = c (sfun hn x) := by
    intro x
    have := congrArg (fun g : Perm (Fin n) => g (c x)) hc
    have h2 : fp (c x) = c (sp x) := by simpa [Perm.mul_apply] using this.symm
    exact h2
  refine ⟨⟨c, fun {a b} => ?_⟩⟩
  rw [cocktail_adj_iff hn]
  simp only [sdiff_adj, completeGraph_eq_top, top_adj, Subgraph.spanningCoe_adj, ne_eq,
    EmbeddingLike.apply_eq_iff_eq]
  constructor
  · rintro ⟨hab, hI⟩
    refine ⟨hab, fun hb => hI ?_⟩
    rw [hb, ← hcf]
    exact hf (c a)
  · rintro ⟨hab, hb⟩
    refine ⟨hab, fun hI => hb ?_⟩
    have := hfu (c a) (c b) hI
    rw [hcf] at this
    exact (c.injective this)

end AlspachH1

open AlspachH1 in
theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R1_H1_R1.H1 := by
  intro n hn I hI m hex
  obtain ⟨C, hC, hCm⟩ := hex
  obtain ⟨φ⟩ := iso_exists n hn I hI
  obtain ⟨h1, h2⟩ := transport φ C hC
  exact ⟨C.map (cmap φ), h1, h2.trans hCm⟩

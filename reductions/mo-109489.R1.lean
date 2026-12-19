import OMAStatements.S_mo_109489
import Mathlib

/-! Tobias Fritz asks whether an induced well-covered enlargement preserves
both independence number and zero-error Shannon capacity (MathOverflow 109489).
H1 concerns only finite graphs: each added symbol has an independent set of
distinguishable neighbors. H2 asks about the repeated-use capacity cost of adding
just one such symbol. In a chain of induced intermediate graphs the independence
number is squeezed between the two equal endpoint values. -/
namespace OMA.R_mo_109489_R1

open OMA.S_mo_109489
variable {V W : Type*}

/-- A map of distinguishable pairs preserves the size of every finite zero-error code. -/
theorem independent_map_bound [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : Gᶜ →g Hᶜ) : G.indepNum ≤ H.indepNum := by
  classical
  obtain ⟨s,hs⟩ := G.exists_isNIndepSet_indepNum
  have edge {x y : V} (hx : x ∈ s) (hy : y ∈ s) (ne : x ≠ y) :
      Hᶜ.Adj (f x) (f y) := f.map_rel ⟨ne,hs.isIndepSet hx hy ne⟩
  have inj : Set.InjOn f (s : Set V) := fun _ hx _ hy eq => by
    by_contra ne
    exact (edge hx hy ne).ne eq
  have independent : H.IsIndepSet (s.image f : Finset W) := by
    intro x hx y hy ne
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact (edge hu hv (fun h => ne (congrArg f h))).2
  have upper := independent.card_le_indepNum
  rwa [Finset.card_image_of_injOn inj, hs.card_eq] at upper

/-- A distinguishable pair of words differs in a distinguishable coordinate. -/
theorem strong_compl {G : SimpleGraph V} {n : ℕ} {x y : Fin n → V} :
    (strongPower G n)ᶜ.Adj x y ↔ ∃ i, Gᶜ.Adj (x i) (y i) := by
  classical
  constructor
  · intro h
    by_contra! no
    apply h.2
    refine ⟨h.1,fun i => ?_⟩
    by_cases eq : x i = y i
    · exact Or.inl eq
    · exact Or.inr (Classical.byContradiction (fun hn => no i ⟨eq,hn⟩))
  · rintro ⟨i,hi⟩
    exact ⟨fun eq => hi.ne (congrFun eq i), fun h => (h.2 i).elim hi.ne hi.2⟩

theorem power_bound [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : Gᶜ →g Hᶜ) (n : ℕ) : (strongPower G n).indepNum ≤ (strongPower H n).indepNum := by
  apply independent_map_bound (f := {
    toFun := fun word i => f (word i)
    map_rel' := by
      intro x y h
      obtain ⟨i,hi⟩ := strong_compl.mp h
      exact strong_compl.mpr ⟨i,f.map_rel hi⟩ })

theorem capacity_mono [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : Gᶜ →g Hᶜ) : shannonCapacity G ≤ shannonCapacity H := by
  classical
  let := Fintype.ofFinite W
  unfold shannonCapacity
  apply ciSup_mono
  · refine ⟨(Fintype.card W : ℝ), ?_⟩
    rintro _ ⟨n,rfl⟩
    obtain ⟨s,hs⟩ := (strongPower H (n+1)).exists_isNIndepSet_indepNum
    have b : (strongPower H (n+1)).indepNum ≤ Fintype.card W ^ (n+1) := by
      simpa [← hs.card_eq, Fintype.card_fun] using s.card_le_univ
    have b' : ((strongPower H (n+1)).indepNum : ℝ) ≤ (Fintype.card W : ℝ) ^ (n+1) := by
      exact_mod_cast b
    exact (Real.rpow_le_rpow (by positivity) b' (by positivity : 0 ≤ 1 / ((n+1 : ℕ) : ℝ))).trans
      (by rw [one_div, Real.pow_rpow_inv_natCast (by positivity) (by omega)])
  · intro n
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast power_bound f (n+1)) (by positivity)

theorem capacity_of_embedding [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ↪g H) :
    shannonCapacity G ≤ shannonCapacity H :=
  capacity_mono (SimpleGraph.Embedding.complEquiv e).toRelHom


/-- Complete a finite graph to a well-covered graph without increasing its
independence number, using only vertices simplicial in the complement. -/
def H1 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ∃ (m : ℕ) (K : SimpleGraph (Fin m)) (e : G ↪g K),
      WellCovered K ∧ K.indepNum = G.indepNum ∧
      ∀ v ∉ Set.range e, K.IsIndepSet (Kᶜ.neighborSet v)

/-- Adding a single symbol with pairwise distinguishable zero-error neighbors,
at unchanged independence number, does not increase repeated-use capacity. -/
def H2 : Prop := ∀ (m : ℕ) (K : SimpleGraph (Fin m)) (s : Set (Fin m)) (v : Fin m),
    v ∉ s → K.IsIndepSet (Kᶜ.neighborSet v ∩ s) →
    (K.induce (insert v s)).indepNum = (K.induce s).indepNum →
    shannonCapacity (K.induce (insert v s)) ≤ shannonCapacity (K.induce s)

theorem main : H1 → H2 → type_of% @OMA.S_mo_109489.main := by
  classical
  intro construct step X _ G
  let := Fintype.ofFinite X
  let eqv := Fintype.equivFin X
  let g := SimpleGraph.Iso.map eqv G
  obtain ⟨m,K,j,cover,count,tips⟩ := construct _ (G.map eqv)
  let e := SimpleGraph.Embedding.comp j g.toRelEmbedding
  have size : K.indepNum = G.indepNum := count.trans (le_antisymm
    (independent_map_bound (SimpleGraph.Embedding.complEquiv g.symm.toRelEmbedding).toRelHom)
    (independent_map_bound (SimpleGraph.Embedding.complEquiv g.toRelEmbedding).toRelHom))
  have neighbors (v : Fin m) (fresh : v ∉ Set.range e) : K.IsIndepSet (Kᶜ.neighborSet v) := by
    apply tips v
    rintro ⟨w,rfl⟩
    exact fresh ⟨g.symm w,congrArg j (g.apply_symm_apply w)⟩
  let old := Set.range e
  let e₀ : G ≃g K.induce old := SimpleGraph.Embedding.isoInduceRange e
  have sandwich (t : Set (Fin m)) (sub : old ⊆ t) :
      (K.induce t).indepNum = G.indepNum := by
    let left := SimpleGraph.Embedding.comp (K.induceHomOfLE sub) e₀.toRelEmbedding
    let right : K.induce t ↪g K := SimpleGraph.Embedding.induce t
    apply le_antisymm
    · exact (independent_map_bound (SimpleGraph.Embedding.complEquiv right).toRelHom).trans size.le
    · exact independent_map_bound (SimpleGraph.Embedding.complEquiv left).toRelHom
  let cap (t : Set (Fin m)) := shannonCapacity (K.induce t)
  have bound (u : Finset (Fin m)) : cap (old ∪ (u : Set _)) ≤ shannonCapacity G := by
    induction u using Finset.induction_on with
    | empty =>
      simp only [Finset.coe_empty, Set.union_empty]
      exact capacity_of_embedding e₀.symm.toRelEmbedding
    | @insert v u hv ih =>
      let s := old ∪ (u : Set _)
      have sets : old ∪ ((insert v u : Finset (Fin m)) : Set _) = insert v s := by
        ext w
        simp [s, or_comm]
      rw [sets]
      by_cases mem : v ∈ s
      · rwa [Set.insert_eq_of_mem mem]
      · have fresh : v ∉ old := fun h => mem (Or.inl h)
        have base : old ⊆ s := Set.subset_union_left
        have bigger : old ⊆ insert v s := base.trans (Set.subset_insert v s)
        apply (step m K s v mem ?_ ((sandwich _ bigger).trans (sandwich _ base).symm)).trans ih
        intro x hx y hy ne
        exact neighbors v fresh hx.1 hy.1 ne
  have all := bound Finset.univ
  simp only [Finset.coe_univ, Set.union_univ] at all
  exact ⟨m,K,⟨e⟩,cover,size,le_antisymm
    ((capacity_of_embedding K.induceUnivIso.symm.toRelEmbedding).trans all)
    (capacity_of_embedding e)⟩

end OMA.R_mo_109489_R1

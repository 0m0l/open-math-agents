import OMAStatements.S_mo_432230
import Mathlib.Data.Fintype.Perm

namespace OMA.S_mo_432230
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

lemma second_eq (hG : G.IsAcyclic) {u v b w x : V} (h : G.Adj u v) (q : G.Walk v b)
    (hq : q.IsPath) (hu : u ∉ q.support) (hx : x ∈ q.support) (huw : G.Adj u w)
    (P : G.Walk w x) (hP : (Walk.cons huw P).IsPath) : w = v := by
  classical
  have hr : (Walk.cons h (q.takeUntil x hx)).IsPath := by
    rw [Walk.cons_isPath_iff]
    exact ⟨hq.takeUntil hx, fun hm => hu (q.support_takeUntil_subset_support hx hm)⟩
  have := (hG.subsingleton_path u x).elim ⟨_, hP⟩ ⟨_, hr⟩
  have h2 := congrArg (fun p : G.Path u x => p.1.support) this
  simp only [Walk.support_cons, List.cons.injEq, true_and] at h2
  rw [← P.cons_tail_support, ← (q.takeUntil x hx).cons_tail_support] at h2
  exact (List.cons.inj h2).1

lemma spine_card [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (hG : G.IsAcyclic) {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) :
    (spineNeighborhood p).card + p.support.toFinset.card
      = 2 + ∑ v ∈ p.support.toFinset, G.degree v := by
  induction p with
  | nil =>
    rename_i v
    have : spineNeighborhood (Walk.nil : G.Walk v v) = insert v (G.neighborFinset v) := by
      ext y; simp [spineNeighborhood]
    rw [this, Finset.card_insert_of_notMem (by simp), card_neighborFinset_eq_degree]
    simp; omega
  | cons h q ih =>
    rename_i u v b
    rw [Walk.cons_isPath_iff] at hp
    obtain ⟨hq, hu⟩ := hp
    have ih := ih hq
    have hA : spineNeighborhood (Walk.cons h q)
        = spineNeighborhood q ∪ insert u (G.neighborFinset u) := by
      ext y; simp [spineNeighborhood, Walk.support_cons]; aesop
    have hB : insert u (G.neighborFinset u) \ spineNeighborhood q = (G.neighborFinset u).erase v := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_insert, mem_neighborFinset, Finset.mem_erase,
        spineNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hy | hy, hn⟩
        · subst hy
          exact absurd (Or.inr ⟨v, q.start_mem_support, h.symm⟩) hn
        · refine ⟨?_, hy⟩
          rintro rfl
          exact hn (Or.inl q.start_mem_support)
      · rintro ⟨hyv, hy⟩
        refine ⟨Or.inr hy, ?_⟩
        have case1 : y ∉ q.support := by
          intro hys
          apply hyv
          refine second_eq hG h q hq hu hys hy Walk.nil ?_
          rw [Walk.cons_isPath_iff]
          simp [hy.ne]
        rintro (hys | ⟨x, hx, hxy⟩)
        · exact case1 hys
        · apply hyv
          refine second_eq hG h q hq hu hx hy (Walk.cons hxy.symm Walk.nil) ?_
          rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
          refine ⟨⟨Walk.IsPath.nil, by simpa using hxy.ne.symm⟩, ?_⟩
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, not_or]
          exact ⟨hy.ne, fun e => by subst e; exact hu hx, List.not_mem_nil⟩
    have hcard : (spineNeighborhood (Walk.cons h q)).card + 1
        = (spineNeighborhood q).card + G.degree u := by
      rw [hA, Finset.union_comm, ← Finset.card_sdiff_add_card, hB,
        Finset.card_erase_of_mem (by simpa using h), card_neighborFinset_eq_degree]
      have : 0 < G.degree u := by
        rw [← card_neighborFinset_eq_degree]; exact Finset.card_pos.2 ⟨v, by simpa using h⟩
      omega
    have hu' : u ∉ q.support.toFinset := by simpa using hu
    rw [Walk.support_cons, List.toFinset_cons, Finset.card_insert_of_notMem hu',
      Finset.sum_insert hu']
    omega

lemma pathWeight_eq [Fintype V] [DecidableEq V] (hG : G.IsAcyclic) {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) :
    pathWeight G p.support.toFinset = (spineNeighborhood p).card := by
  classical
  have := spine_card hG p hp
  unfold pathWeight
  convert (show 2 + ∑ v ∈ p.support.toFinset, G.degree v - p.support.toFinset.card
    = (spineNeighborhood p).card by omega) using 3

lemma spine_connected [Fintype V] {a b : V} (p : G.Walk a b) :
    (G.induce (spineNeighborhood p : Set V)).Connected := by
  have hsub : {v | v ∈ p.support} ⊆ (spineNeighborhood p : Set V) := by
    intro v hv
    simp only [spineNeighborhood, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact Or.inl hv
  have ha : a ∈ (spineNeighborhood p : Set V) := hsub p.start_mem_support
  have hsupp : ∀ y (hy : y ∈ p.support),
      (G.induce (spineNeighborhood p : Set V)).Reachable ⟨a, ha⟩ ⟨y, hsub hy⟩ := by
    intro y hy
    have := (p.connected_induce_support).preconnected ⟨a, p.start_mem_support⟩ ⟨y, hy⟩
    exact this.map (G.induceHomOfLE hsub).toHom
  have key : ∀ x : (spineNeighborhood p : Set V),
      (G.induce (spineNeighborhood p : Set V)).Reachable ⟨a, ha⟩ x := by
    rintro ⟨x, hx⟩
    have hx' := hx
    simp only [spineNeighborhood, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hx'
    rcases hx' with hx' | ⟨u, hu, hux⟩
    · exact hsupp x hx'
    · exact (hsupp u hu).trans (Adj.reachable (by simpa using hux))
  have : Nonempty (spineNeighborhood p : Set V) := ⟨⟨a, ha⟩⟩
  exact Connected.mk (fun x y => (key x).symm.trans (key y))

lemma spine_isCat [Fintype V] (hG : G.IsTree) {a b : V} (p : G.Walk a b) (hp : p.IsPath) :
    IsCaterpillarSet G (spineNeighborhood p) := by
  refine ⟨⟨spine_connected p, hG.isAcyclic.induce _⟩, a, b, p, hp, ?_, subset_rfl⟩
  intro v hv
  simp only [spineNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inl hv

lemma cat_eq [Fintype V] (hG : G.IsTree) : caterpillarDistance G = weightedPathFormula G := by
  classical
  unfold caterpillarDistance weightedPathFormula
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro s hs
    obtain ⟨-, a, b, p, hp, -, hsub⟩ := (Finset.mem_filter.1 hs).2
    calc s.card ≤ (spineNeighborhood p).card := Finset.card_le_card hsub
      _ = pathWeight G p.support.toFinset := (pathWeight_eq hG.isAcyclic p hp).symm
      _ ≤ _ := Finset.le_sup (Finset.mem_filter.2 ⟨Finset.mem_univ _, a, b, p, hp, rfl⟩)
  · apply Finset.sup_le
    intro s hs
    obtain ⟨a, b, p, hp, rfl⟩ := (Finset.mem_filter.1 hs).2
    rw [pathWeight_eq hG.isAcyclic p hp]
    exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, spine_isCat hG p hp⟩)

lemma wpf_iso [Fintype V] {H : SimpleGraph V} (f : G ≃g H) :
    weightedPathFormula H = weightedPathFormula G := by
  classical
  have key : ∀ {G H : SimpleGraph V} (f : G ≃g H),
      ((Finset.univ : Finset (Finset V)).filter fun s =>
        ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ s = p.support.toFinset).sup (pathWeight G) ≤
      ((Finset.univ : Finset (Finset V)).filter fun s =>
        ∃ (a b : V) (p : H.Walk a b), p.IsPath ∧ s = p.support.toFinset).sup (pathWeight H) := by
    intro G H f
    apply Finset.sup_le
    intro s hs
    obtain ⟨a, b, p, hp, rfl⟩ := (Finset.mem_filter.1 hs).2
    have hmem : (p.map f.toHom).support.toFinset ∈ ((Finset.univ : Finset (Finset V)).filter fun s =>
        ∃ (a b : V) (p : H.Walk a b), p.IsPath ∧ s = p.support.toFinset) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, f a, f b, p.map f.toHom,
        (Walk.isPath_map_iff_of_injective f.injective).2 hp, rfl⟩
    refine le_trans (le_of_eq ?_) (Finset.le_sup hmem)
    have e : (p.map f.toHom).support.toFinset = p.support.toFinset.image f := by
      ext x; simp [Walk.support_map]
    rw [e]
    unfold pathWeight
    rw [Finset.card_image_of_injective _ f.injective,
      Finset.sum_image (fun x _ y _ h => f.injective h)]
    congr 2
    apply Finset.sum_congr rfl
    intro x _
    exact (f.degree_eq x).symm
  unfold weightedPathFormula
  congr 1
  exact le_antisymm (key f.symm) (key f)

lemma wpf_smul {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : LabelledTree n) :
    weightedPathFormula (σ • T).val = weightedPathFormula T.val :=
  wpf_iso (SimpleGraph.Iso.comap σ.symm T.val).symm

open MulAction in
lemma orbit_sum {Gp X : Type*} [Group Gp] [MulAction Gp X] [Fintype Gp] [Fintype X]
    [Fintype (orbitRel.Quotient Gp X)] (φ : X → ℚ) (hφ : ∀ (g : Gp) x, φ (g • x) = φ x) :
    ∑ x, (Nat.card (stabilizer Gp x) : ℚ) * φ x
      = Fintype.card Gp * ∑ t : orbitRel.Quotient Gp X, φ t.out := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ
    (fun x => (Quotient.mk _ x : orbitRel.Quotient Gp X)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have hmem : ∀ x, (Quotient.mk _ x : orbitRel.Quotient Gp X) = t ↔ x ∈ orbit Gp t.out := by
    intro x
    conv_lhs => rw [← Quotient.out_eq t]
    rw [Quotient.eq]
    exact orbitRel_apply
  have hO : ((orbit Gp t.out).ncard : ℚ) ≠ 0 := by
    exact_mod_cast Set.ncard_ne_zero_of_mem (mem_orbit_self t.out) (Set.toFinite _)
  have hterm : ∀ x ∈ Finset.univ.filter (fun x => (Quotient.mk _ x : orbitRel.Quotient Gp X) = t),
      (Nat.card (stabilizer Gp x) : ℚ) * φ x
        = (Fintype.card Gp / (orbit Gp t.out).ncard : ℚ) * φ t.out := by
    intro x hx
    have hx' : x ∈ orbit Gp t.out := (hmem x).1 (Finset.mem_filter.1 hx).2
    obtain ⟨g, rfl⟩ := hx'
    have h1 := (stabilizer Gp (g • t.out)).card_mul_index
    rw [index_stabilizer, orbit_eq_iff.2 ⟨g, rfl⟩, Nat.card_eq_fintype_card (α := Gp)] at h1
    rw [hφ, ← h1, Nat.cast_mul, mul_div_cancel_right₀ _ hO]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.univ.filter (fun x => (Quotient.mk _ x : orbitRel.Quotient Gp X) = t)).card
      = (orbit Gp t.out).ncard := by
    rw [Finset.filter_congr (fun x _ => hmem x), Set.filter_mem_univ_eq_toFinset,
      ← Set.ncard_eq_toFinset_card']
  rw [hc, ← mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ hO]

end OMA.S_mo_432230

open OMA.S_mo_432230 MulAction in
theorem OMA.solution : type_of% @OMA.S_mo_432230.main := by
  intro n hn b
  classical
  unfold OMA.S_mo_432230.freeMean OMA.S_mo_432230.weightedMean
  dsimp only
  have hdel : ∀ t : FreeTree n, deletion t = weightedPathFormula t.out.val :=
    fun t => cat_eq t.out.property
  simp only [hdel]
  rw [Finset.sum_filter, Finset.natCast_card_filter, Finset.sum_filter, Finset.sum_filter]
  simp_rw [show ∀ T : LabelledTree n, (if (b = false ∨ 0 < weightedPathFormula T.val)
      then (automorphisms T : ℚ) * (weightedPathFormula T.val : ℚ) else 0)
      = (Nat.card (stabilizer (Equiv.Perm (Fin n)) T) : ℚ) *
        (if (b = false ∨ 0 < weightedPathFormula T.val)
          then (weightedPathFormula T.val : ℚ) else 0) from
      fun T => by split_ifs <;> simp [automorphisms]]
  simp_rw [show ∀ T : LabelledTree n, (if (b = false ∨ 0 < weightedPathFormula T.val)
      then (automorphisms T : ℚ) else 0)
      = (Nat.card (stabilizer (Equiv.Perm (Fin n)) T) : ℚ) *
        (if (b = false ∨ 0 < weightedPathFormula T.val) then (1 : ℚ) else 0) from
      fun T => by split_ifs <;> simp [automorphisms]]
  have instP : Fintype (Equiv.Perm (Fin n)) := inferInstance
  have h1 := orbit_sum (Gp := Equiv.Perm (Fin n)) (fun T : LabelledTree n =>
    if (b = false ∨ 0 < weightedPathFormula T.val)
      then (weightedPathFormula T.val : ℚ) else 0) (by intro g x; simp only [wpf_smul])
  have h2 := orbit_sum (Gp := Equiv.Perm (Fin n)) (fun T : LabelledTree n =>
    if (b = false ∨ 0 < weightedPathFormula T.val)
      then (1 : ℚ) else 0) (by intro g x; simp only [wpf_smul])
  have hG : (Fintype.card (Equiv.Perm (Fin n)) : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have key : ∀ (A B C D : ℚ), C = (Fintype.card (Equiv.Perm (Fin n)) : ℚ) * A →
      D = (Fintype.card (Equiv.Perm (Fin n)) : ℚ) * B → A / B = C / D := by
    intro A B C D hC hD
    rw [hC, hD, mul_div_mul_left _ _ hG]
  apply key
  · convert h1 using 3 <;> (congr 1; exact Subsingleton.elim _ _)
  · convert h2 using 3 <;> (congr 1; exact Subsingleton.elim _ _)

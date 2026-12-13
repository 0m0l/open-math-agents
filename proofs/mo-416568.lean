import OMAStatements.S_mo_416568

namespace OMA.Mo416568

open S_mo_416568
open Filter Finset
open scoped Topology

private lemma code_iff {n : ℕ} (G : Graph n) (i j : Fin n) :
    code G i j = 1 ↔ G.Adj i j := by
  classical
  by_cases h : G.Adj i j <;> simp [code, SimpleGraph.adjMatrix_apply, h]

private lemma iso_code {n : ℕ} {G H : Graph n} (e : G ≃g H) (i j : Fin n) :
    code G i j = code H (e i) (e j) := by
  classical
  rcases em (G.Adj i j) with h | h
  · rw [(code_iff G i j).2 h, (code_iff H _ _).2 (e.map_rel_iff.mpr h)]
  · have hh : ¬ H.Adj (e i) (e j) := fun hh => h (e.map_rel_iff.mp hh)
    simp [code, SimpleGraph.adjMatrix_apply, h, hh]

/-- A common transmission is equivalent to an isomorphism of decks. -/
private lemma deck_iff_decoder (n : ℕ) :
    DeckDetermines n ↔
      ∃ decode : (Fin (n + 1) → Word n) → Graph (n + 1),
        ∀ G W, FullTransmission G W → Nonempty (decode W ≃g G) := by
  classical
  constructor
  · intro hd
    let decode (W : Fin (n + 1) → Word n) : Graph (n + 1) :=
      if h : ∃ G, FullTransmission G W then h.choose else ⊥
    refine ⟨decode, ?_⟩
    intro G W hG
    let h : ∃ K, FullTransmission K W := ⟨G, hG⟩
    have hD : FullTransmission (decode W) W := by
      simpa only [decode, dif_pos h] using h.choose_spec
    obtain ⟨p, hp⟩ := hD
    obtain ⟨q, hq⟩ := hG
    apply hd
    refine ⟨p.symm.trans q, ?_⟩
    intro v
    obtain ⟨a, ha⟩ := hp (p.symm v)
    obtain ⟨b, hb⟩ := hq (p.symm v)
    have hcode (x y : Fin n) :
        code (card (decode W) v) x y =
          code (card G ((p.symm.trans q) v)) ((a.symm.trans b) x) ((a.symm.trans b) y) := by
      simpa using (ha (a.symm x) (a.symm y)).symm.trans (hb (a.symm x) (a.symm y))
    refine ⟨⟨a.symm.trans b, ?_⟩⟩
    intro x y
    simp only [← code_iff, hcode]
  · rintro ⟨decode, hd⟩ G H ⟨p, hp⟩
    let W (i : Fin (n + 1)) := code (card G i)
    obtain ⟨a⟩ := hd G W ⟨Equiv.refl _, fun _ => ⟨Equiv.refl _, fun _ _ => rfl⟩⟩
    have hH : FullTransmission H W := by
      refine ⟨p, ?_⟩
      intro i
      obtain ⟨e⟩ := hp i
      exact ⟨e.toEquiv, iso_code e⟩
    obtain ⟨b⟩ := hd H W hH
    exact ⟨a.symm.trans b⟩

private def Rigid {N : ℕ} (G : Graph N) : Prop :=
  ∀ (a b : Fin N) (p : Equiv.Perm (Fin N)),
    (∀ x y, x ≠ a → x ≠ b → y ≠ a → y ≠ b →
      (G.Adj (p x) (p y) ↔ G.Adj x y)) →
    ∀ x, x ≠ a → x ≠ b → p x = x

private noncomputable def extendCard {n : ℕ} {G H : Graph (n + 1)} {a b : Fin (n + 1)}
    (e : card H b ≃g card G a) : Equiv.Perm (Fin (n + 1)) := by
  classical
  let f (x : Fin (n + 1)) := if h : x = b then a
    else a.succAbove (e (Fin.exists_succAbove_eq h).choose)
  have f_apply (i : Fin n) : f (b.succAbove i) = a.succAbove (e i) := by
    have h := Fin.succAbove_ne b i
    simp only [f, dif_neg h, Fin.succAbove_right_inj.mp (Fin.exists_succAbove_eq h).choose_spec]
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y hxy
    by_cases hx : x = b
    · subst x
      by_contra hy
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Ne.symm hy)
      subst y
      simp only [f_apply, f, dif_pos rfl] at hxy
      exact Fin.ne_succAbove _ _ hxy
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hx
      by_cases hy : y = b
      · subst y
        simp only [f_apply, f, dif_pos rfl] at hxy
        exact (Fin.succAbove_ne _ _ hxy).elim
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hy
        rw [f_apply, f_apply] at hxy
        exact congrArg b.succAbove (e.injective (Fin.succAbove_right_inj.mp hxy))
  · intro y
    by_cases hy : y = a
    · subst y
      exact ⟨b, dif_pos rfl⟩
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hy
      exact ⟨b.succAbove (e.symm i), by rw [f_apply, e.apply_symm_apply]⟩

private lemma extendCard_deleted {n : ℕ} {G H : Graph (n + 1)} {a b : Fin (n + 1)}
    (e : card H b ≃g card G a) : extendCard e b = a := by
  classical
  exact dif_pos rfl

private lemma extendCard_adj {n : ℕ} {G H : Graph (n + 1)} {a b : Fin (n + 1)}
    (e : card H b ≃g card G a) {x y : Fin (n + 1)} (hx : x ≠ b) (hy : y ≠ b) :
    G.Adj (extendCard e x) (extendCard e y) ↔ H.Adj x y := by
  classical
  change G.Adj (if h : x = b then a else a.succAbove (e (Fin.exists_succAbove_eq h).choose))
    (if h : y = b then a else a.succAbove (e (Fin.exists_succAbove_eq h).choose)) ↔ _
  rw [dif_neg hx, dif_neg hy]
  have he := e.map_rel_iff (a := (Fin.exists_succAbove_eq hx).choose)
    (b := (Fin.exists_succAbove_eq hy).choose)
  change G.Adj (a.succAbove _) (a.succAbove _) ↔ H.Adj (b.succAbove _) (b.succAbove _) at he
  simpa only [(Fin.exists_succAbove_eq hx).choose_spec,
    (Fin.exists_succAbove_eq hy).choose_spec] using he

/-- Rigidity makes the three card isomorphisms agree on their overlaps. -/
private lemma rigid_anyThree {n : ℕ} {G : Graph (n + 1)} (hg : Rigid G) :
    AnyThreeDetermine G := by
  classical
  intro H u v h
  let e (i : Fin 3) := (h i).some.symm
  let p (i : Fin 3) := extendCard (e i)
  have p_del (i : Fin 3) : p i (v i) = u i := extendCard_deleted _
  have p_adj (i : Fin 3) {x y : Fin (n + 1)} (hx : x ≠ v i) (hy : y ≠ v i) :
      G.Adj (p i x) (p i y) ↔ H.Adj x y := extendCard_adj _ hx hy
  have agree (i j : Fin 3) {x : Fin (n + 1)} (hi : x ≠ v i) (hj : x ≠ v j) :
      p i x = p j x := by
    let a := u i
    let b := p i (v j)
    let q := (p i).symm.trans (p j)
    have step {z : Fin (n + 1)} (hza : z ≠ a) (hzb : z ≠ b) :
        (p i).symm z ≠ v i ∧ (p i).symm z ≠ v j := by
      constructor
      · intro he
        apply hza
        simpa [p_del] using congrArg (p i) he
      · intro he
        apply hzb
        simpa [b] using congrArg (p i) he
    have hq : ∀ z w, z ≠ a → z ≠ b → w ≠ a → w ≠ b →
        (G.Adj (q z) (q w) ↔ G.Adj z w) := by
      intro z w hz hz' hw hw'
      have hs := p_adj i (step hz hz').1 (step hw hw').1
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hs
      exact (p_adj j (step hz hz').2 (step hw hw').2).trans hs.symm
    simpa [q, b] using hg a b q hq (p i x)
      (fun hh => hi ((p i).injective (hh.trans (p_del i).symm)))
      (fun hh => hj ((p i).injective hh)) |>.symm
  have common (x y : Fin (n + 1)) : ∃ i : Fin 3, x ≠ v i ∧ y ≠ v i := by
    by_contra! h'
    have h01 : v 0 ≠ v 1 := fun hh => (by decide : (0 : Fin 3) ≠ 1) (v.injective hh)
    have h02 : v 0 ≠ v 2 := fun hh => (by decide : (0 : Fin 3) ≠ 2) (v.injective hh)
    have h12 : v 1 ≠ v 2 := fun hh => (by decide : (1 : Fin 3) ≠ 2) (v.injective hh)
    have step (i : Fin 3) : x = v i ∨ y = v i := by
      by_cases he : x = v i
      · exact Or.inl he
      · exact Or.inr (h' i he)
    rcases step 0 with h0 | h0 <;> rcases step 1 with h1 | h1 <;> rcases step 2 with h2 | h2 <;> grind
  let f (x : Fin (n + 1)) := p ((common x x).choose) x
  have f_eq (x : Fin (n + 1)) (i : Fin 3) (hi : x ≠ v i) : f x = p i x :=
    agree _ _ (common x x).choose_spec.1 hi
  have hf : Function.Injective f := by
    intro x y he
    obtain ⟨i, hx, hy⟩ := common x y
    rw [f_eq x i hx, f_eq y i hy] at he
    exact (p i).injective he
  refine ⟨(⟨Equiv.ofBijective f ⟨hf, Finite.injective_iff_surjective.mp hf⟩, ?_⟩ : H ≃g G).symm⟩
  intro x y
  obtain ⟨i, hx, hy⟩ := common x y
  change G.Adj (f x) (f y) ↔ H.Adj x y
  rw [f_eq x i hx, f_eq y i hy]
  exact p_adj i hx hy


/-- Each selected arrow rules out at most three sources for the matching. -/
private lemma select_arrows {E : Type*} [DecidableEq E] (q : Equiv.Perm E)
    (s : Finset E) (hm : ∀ x ∈ s, q x ≠ x) :
    ∃ t : Finset E, t ⊆ s ∧ s.card ≤ 3 * t.card ∧ ∀ x ∈ t, q x ∉ t := by
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨x, hx⟩ := hs
      let D : Finset E := {x, q x, q.symm x}
      let R := s \ D
      have hxD : x ∈ D := by simp [D]
      have hR : R ⊂ s :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨sdiff_subset, fun he => (mem_sdiff.mp (he ▸ hx : x ∈ R)).2 hxD⟩
      obtain ⟨t, hts, ht, hq⟩ := ih R hR (fun z hz => hm z (sdiff_subset hz))
      have htD (z : E) (hz : z ∈ t) : z ∉ D := (mem_sdiff.mp (hts hz)).2
      have hxt : x ∉ t := fun hh => htD x hh hxD
      refine ⟨insert x t, ?_, ?_, ?_⟩
      · intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact hx
        · exact sdiff_subset (hts hz)
      · rw [card_insert_of_notMem hxt]
        have hD : D.card ≤ 3 := card_le_three
        have h : s.card ≤ (s \ D).card + D.card := card_le_card_sdiff_add_card
        change s.card ≤ R.card + D.card at h
        omega
      · intro z hz hqz
        rcases mem_insert.mp hz with rfl | hz
        · rcases mem_insert.mp hqz with he | he
          · exact hm z hx he
          · exact htD (q z) he (by simp [D])
        · rcases mem_insert.mp hqz with he | he
          · have hz' : z = q.symm x := by rw [← he, q.symm_apply_apply]
            exact htD z hz (by simp [D, hz'])
          · exact hq z hz he
    · have he := not_nonempty_iff_eq_empty.mp hs
      subst s
      exact ⟨∅, Subset.rfl, by simp, by simp⟩

private abbrev Edge (N : ℕ) := {e : Sym2 (Fin N) // ¬ e.IsDiag}

private def pair {N : ℕ} (x y : Fin N) (h : x ≠ y) : Edge N :=
  ⟨s(x,y), by simpa using h⟩

private noncomputable def edgePerm {N : ℕ} (p : Equiv.Perm (Fin N)) :
    Equiv.Perm (Edge N) where
  toFun e := ⟨e.val.map p, fun h => e.prop ((Sym2.isDiag_map p.injective).mp h)⟩
  invFun e := ⟨e.val.map p.symm, fun h => e.prop ((Sym2.isDiag_map p.symm.injective).mp h)⟩
  left_inv e := Subtype.ext (by simp [Sym2.map_map])
  right_inv e := Subtype.ext (by simp [Sym2.map_map])

private noncomputable def graphBits (N : ℕ) : Graph N ≃ (Edge N → Bool) := by
  classical
  refine ⟨fun G e => decide (e.val ∈ G.edgeSet),
    fun f => SimpleGraph.fromEdgeSet {e | ∃ h : ¬ e.IsDiag, f ⟨e,h⟩ = true}, ?_, ?_⟩
  · intro G
    ext x y
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, decide_eq_true_eq,
      SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨⟨_, h⟩, _⟩
      exact h
    · intro h
      exact ⟨⟨(pair x y h.ne).prop, h⟩, h.ne⟩
  · intro f
    funext e
    apply Bool.eq_iff_iff.mpr
    simp [SimpleGraph.edgeSet_fromEdgeSet, e.prop]

private def Preserves {N : ℕ} (a b : Fin N) (p : Equiv.Perm (Fin N)) (G : Graph N) : Prop :=
  ∀ x y, x ≠ a → x ≠ b → y ≠ a → y ≠ b → (G.Adj (p x) (p y) ↔ G.Adj x y)

private noncomputable def support {N : ℕ} (p : Equiv.Perm (Fin N)) : Finset (Fin N) :=
  Finset.univ.filter (fun x => p x ≠ x)

private lemma mem_support {N : ℕ} (p : Equiv.Perm (Fin N)) (x : Fin N) :
    x ∈ support p ↔ p x ≠ x := by simp [support]

private lemma support_card_bound {N : ℕ} (p : Equiv.Perm (Fin N)) (a b : Fin N)
    (h : (support p \ {a,b}).Nonempty) :
    (support p).card ≤ 3 * (support p \ {a,b}).card := by
  have hc : (support p).card ≤ (support p \ {a,b}).card + ({a,b} : Finset _).card :=
    card_le_card_sdiff_add_card
  have hd : ({a,b} : Finset (Fin N)).card ≤ 2 := card_le_two
  have he := h.card_pos
  omega

private lemma card_support_perms (N k : ℕ) :
    Nat.card {p : Equiv.Perm (Fin N) // (support p).card = k} ≤ N ^ (2 * k) := by
  classical
  let enum (p : {p : Equiv.Perm (Fin N) // (support p).card = k}) :=
    (Finset.equivFinOfCardEq p.prop).symm
  let f (p : {p : Equiv.Perm (Fin N) // (support p).card = k}) :
      (Fin k → Fin N) × (Fin k → Fin N) :=
    (fun i => (enum p i).val, fun i => p.val (enum p i).val)
  have he (p : {p : Equiv.Perm (Fin N) // (support p).card = k}) (x : Fin N) :
      x ∈ support p.val ↔ ∃ i, (f p).1 i = x := by
    constructor
    · intro hx
      exact ⟨(enum p).symm ⟨x,hx⟩, congrArg Subtype.val ((enum p).apply_symm_apply _)⟩
    · rintro ⟨i, rfl⟩
      exact (enum p i).prop
  have hf : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    apply Equiv.ext
    intro x
    by_cases hx : x ∈ support p.val
    · obtain ⟨i, hi⟩ := (he p x).mp hx
      have hj : (f q).1 i = x := by rw [← hpq, hi]
      change p.val x = q.val x
      calc
        p.val x = (f p).2 i := by rw [← hi]
        _ = (f q).2 i := by rw [hpq]
        _ = q.val x := by rw [← hj]
    · have hy : x ∉ support q.val := by
        rw [he p, hpq, ← he q] at hx
        exact hx
      exact (not_ne_iff.mp (fun hh => hx ((mem_support _ _).mpr hh))).trans
        (not_ne_iff.mp (fun hh => hy ((mem_support _ _).mpr hh))).symm
  simpa [Nat.card_eq_fintype_card, pow_mul', pow_two] using Nat.card_le_card_of_injective f hf

private noncomputable def movedEdges {N : ℕ} (a b : Fin N) (p : Equiv.Perm (Fin N)) :
    Finset (Edge N) := by
  classical
  exact univ.filter (fun e => ∃ (x y : Fin N) (h : x ≠ y), x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧
    e = pair x y h ∧ edgePerm p e ≠ e)

/-- Each moved vertex outside the two deletions yields at least `N - 4` ordered pairs. -/
private lemma movedEdges_bound {N : ℕ} (a b : Fin N) (p : Equiv.Perm (Fin N)) :
    (N - 4) * (support p \ {a,b}).card ≤ 2 * (movedEdges a b p).card := by
  classical
  let M := support p \ {a,b}
  let D (x : Fin N) : Finset (Fin N) := {a,b,x,p x}
  let P := (M.product univ).filter (fun xy => xy.2 ∉ D xy.1)
  have memP (x y : Fin N) : (x,y) ∈ P ↔ x ∈ M ∧ y ∉ D x := by simp [P]
  have low : (N - 4) * M.card ≤ P.card := by
    refine mul_card_image_le_card_of_maps_to (f := Prod.fst)
      (fun xy hxy => ((memP xy.1 xy.2).mp hxy).1) _ ?_
    intro x hx
    have hc : N - 4 ≤ (univ \ D x).card := by
      have hh := le_card_sdiff (D x) univ
      have hd : (D x).card ≤ 4 := card_le_four
      simp only [card_univ, Fintype.card_fin] at hh
      omega
    refine hc.trans (card_le_card_of_injOn (fun y => (x,y)) ?_ ?_)
    · intro y hy
      exact mem_filter.mpr ⟨(memP _ _).mpr ⟨hx, (mem_sdiff.mp hy).2⟩, rfl⟩
    · exact fun _ _ _ _ he => congrArg Prod.snd he
  let T := (movedEdges a b p).image Subtype.val
  have high : P.card ≤ 2 * T.card := by
    let f (xy : Fin N × Fin N) : Sym2 (Fin N) := s(xy.1,xy.2)
    refine card_le_mul_card_image_of_maps_to (f := f) ?_ 2 ?_
    · rintro ⟨x,y⟩ hxy
      obtain ⟨hx, hy⟩ := (memP x y).mp hxy
      have hpx : p x ≠ x := (mem_support _ _).mp (mem_sdiff.mp hx).1
      have hxa : x ≠ a := fun he => (mem_sdiff.mp hx).2 (by simp [he])
      have hxb : x ≠ b := fun he => (mem_sdiff.mp hx).2 (by simp [he])
      have hya : y ≠ a := fun he => hy (by simp [D, he])
      have hyb : y ≠ b := fun he => hy (by simp [D, he])
      have hyx : y ≠ x := fun he => hy (by simp [D, he])
      have hyp : y ≠ p x := fun he => hy (by simp [D, he])
      refine mem_image.mpr ⟨pair x y hyx.symm, ?_, rfl⟩
      simp only [movedEdges, mem_filter, mem_univ, true_and]
      refine ⟨x,y,hyx.symm,hxa,hxb,hya,hyb,rfl,?_⟩
      intro he
      have hh : s(p x,p y) = s(x,y) := congrArg Subtype.val he
      exact (Sym2.eq_iff.mp hh).elim (fun h => hpx h.1) (fun h => hyp h.1.symm)
    · intro e _
      obtain ⟨x,y,rfl⟩ := Sym2.exists.mp (show ∃ z, e = z from ⟨e,rfl⟩)
      refine le_trans (card_le_card (t := ({(x,y),(y,x)} : Finset _)) ?_) card_le_two
      rintro ⟨z,w⟩ hz
      have hh : s(z,w) = s(x,y) := (mem_filter.mp hz).2
      rcases Sym2.eq_iff.mp hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  rw [show T.card = (movedEdges a b p).card from card_image_of_injective _ Subtype.val_injective] at high
  exact low.trans high

private lemma preserves_bits {N : ℕ} {a b : Fin N} {p : Equiv.Perm (Fin N)}
    {G : Graph N} (h : Preserves a b p G) {e : Edge N} (he : e ∈ movedEdges a b p) :
    graphBits N G (edgePerm p e) = graphBits N G e := by
  classical
  simp only [movedEdges, mem_filter, mem_univ, true_and] at he
  obtain ⟨x,y,hxy,hxa,hxb,hya,hyb,rfl,_⟩ := he
  apply Bool.eq_iff_iff.mpr
  simpa [graphBits, edgePerm, pair] using h x y hxa hxb hya hyb

/-- After imposing the matching equalities, the source bits can be recovered from their targets. -/
private lemma constraints_bound {N : ℕ} (a b : Fin N) (p : Equiv.Perm (Fin N))
    (h : (support p \ {a,b}).Nonempty) (d : ℕ) (hd : 18 * d ≤ N - 4) :
    Nat.card {G : Graph N // Preserves a b p G} * 2 ^ (d * (support p).card) ≤
      Nat.card (Graph N) := by
  classical
  let s := movedEdges a b p
  let q := edgePerm p
  have hm : ∀ x ∈ s, q x ≠ x := by
    intro x hx
    simp only [s, movedEdges, mem_filter, mem_univ, true_and] at hx
    obtain ⟨_,_,_,_,_,_,_,_,h⟩ := hx
    exact h
  obtain ⟨t, hts, ht, hq⟩ := select_arrows q s hm
  have hsize : d * (support p).card ≤ t.card := by
    let k := (support p).card
    let m := (support p \ {a,b}).card
    have hm' : k ≤ 3 * m := support_card_bound p a b h
    have he : (N - 4) * m ≤ 2 * s.card := movedEdges_bound a b p
    have hh : 18 * d * m ≤ 2 * (3 * t.card) :=
      (Nat.mul_le_mul_right m hd).trans (he.trans (Nat.mul_le_mul_left 2 ht))
    have hj := Nat.mul_le_mul_left d hm'
    simp only [← mul_assoc, mul_comm d 3] at hj
    nlinarith only [hh, hj]
  let f (z : {G : Graph N // Preserves a b p G} × (t → Bool)) (e : Edge N) : Bool :=
    if h : e ∈ t then z.2 ⟨e,h⟩ else graphBits N z.1.val e
  have hf : Function.Injective f := by
    intro z w he
    have hG : z.1 = w.1 := by
      apply Subtype.ext
      apply (graphBits N).injective
      funext e
      by_cases h : e ∈ t
      · have hb := congrFun he (q e)
        simp only [f, dif_neg (hq e h)] at hb
        rwa [preserves_bits z.1.prop (hts h), preserves_bits w.1.prop (hts h)] at hb
      · simpa only [f, dif_neg h] using congrFun he e
    have hBits : z.2 = w.2 := by
      funext e
      simpa only [f, dif_pos e.prop] using congrFun he e.val
    exact Prod.ext hG hBits
  have hc := Nat.card_le_card_of_injective f hf
  rw [← Nat.card_congr (graphBits N)] at hc
  have he : Nat.card (t → Bool) = 2 ^ t.card := by
    simp [Nat.card_eq_fintype_card, Fintype.card_pi]
  rw [Nat.card_prod, he] at hc
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hsize)).trans hc

private abbrev BadPerm {N : ℕ} (a b : Fin N) (k : ℕ) :=
  {p : Equiv.Perm (Fin N) // (support p).card = k ∧ (support p \ {a,b}).Nonempty}

private abbrev Witnesses {N : ℕ} (a b : Fin N) (k : ℕ) :=
  Σ p : BadPerm a b k, {G : Graph N // Preserves a b p.val G}

private lemma slice_bound {N : ℕ} (a b : Fin N) (k d : ℕ) (hd : 18 * d ≤ N - 4)
    (hbase : (N : ℝ)^2 / (2 : ℝ)^d ≤ 1) :
    (Nat.card (Witnesses a b k) : ℝ) ≤
      (Nat.card (Graph N) : ℝ) * ((N : ℝ)^2 / (2 : ℝ)^d) := by
  classical
  by_cases hk : k = 0
  · subst k
    have : IsEmpty (BadPerm a b 0) := ⟨fun p => by
      have hh := p.prop.2.card_pos
      have hsub := card_le_card (sdiff_subset (s := support p.val) (t := {a,b}))
      rw [p.prop.1] at hsub
      omega⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
    positivity
  let : Fintype (BadPerm a b k) := Fintype.ofFinite _
  have hp : Nat.card (BadPerm a b k) ≤ N ^ (2 * k) := by
    let f (p : BadPerm a b k) : {p : Equiv.Perm (Fin N) // (support p).card = k} :=
      ⟨p.val,p.prop.1⟩
    have hf : Function.Injective f := by
      intro p q he
      apply Subtype.ext
      exact congrArg (fun t : {p : Equiv.Perm (Fin N) // (support p).card = k} => t.val) he
    exact (Nat.card_le_card_of_injective f hf).trans (card_support_perms N k)
  have hc (p : BadPerm a b k) :
      (Nat.card {G : Graph N // Preserves a b p.val G} : ℝ) ≤
        (Nat.card (Graph N) : ℝ) / (2 : ℝ) ^ (d * k) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hh := constraints_bound a b p.val p.prop.2 d hd
    rw [p.prop.1] at hh
    exact_mod_cast hh
  have hp' : (Fintype.card (BadPerm a b k) : ℝ) ≤ ((N : ℝ)^2)^k := by
    rw [← Nat.card_eq_fintype_card, ← pow_mul]
    exact_mod_cast hp
  rw [Nat.card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ _p : BadPerm a b k, (Nat.card (Graph N) : ℝ) / (2 : ℝ) ^ (d * k) :=
      sum_le_sum (fun p _ => hc p)
    _ = (Fintype.card (BadPerm a b k) : ℝ) *
        ((Nat.card (Graph N) : ℝ) / (2 : ℝ) ^ (d * k)) := by simp
    _ ≤ ((N : ℝ)^2)^k * ((Nat.card (Graph N) : ℝ) / (2 : ℝ) ^ (d * k)) :=
      mul_le_mul_of_nonneg_right hp' (by positivity)
    _ = (Nat.card (Graph N) : ℝ) * ((N : ℝ)^2 / (2 : ℝ)^d)^k := by
      rw [div_pow, ← pow_mul]
      ring
    _ ≤ (Nat.card (Graph N) : ℝ) * ((N : ℝ)^2 / (2 : ℝ)^d) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [pow_one] using
        pow_le_pow_of_le_one (by positivity : 0 ≤ (N : ℝ)^2 / (2 : ℝ)^d) hbase
          (show 1 ≤ k by omega)

/-- A graph failing rigidity has a witness indexed by two excluded vertices and a support size. -/
private lemma bad_bound (N d : ℕ) (hd : 18 * d ≤ N - 4)
    (hbase : (N : ℝ)^2 / (2 : ℝ)^d ≤ 1) :
    (Nat.card {G : Graph N // ¬ Rigid G} : ℝ) ≤
      (N : ℝ)^2 * (N + 1 : ℝ) *
        ((Nat.card (Graph N) : ℝ) * ((N : ℝ)^2 / (2 : ℝ)^d)) := by
  classical
  let I := Fin N × Fin N × Fin (N + 1)
  let W (i : I) := Witnesses i.1 i.2.1 i.2.2.val
  have hex (G : {G : Graph N // ¬ Rigid G}) :
      ∃ (i : I) (w : W i), w.2.val = G.val := by
    have h := G.prop
    simp only [Rigid, not_forall] at h
    obtain ⟨a,b,p,hp,x,hxa,hxb,hpx⟩ := h
    have hx : x ∈ support p \ {a,b} := by
      exact mem_sdiff.mpr ⟨(mem_support p x).mpr hpx, by simp [hxa,hxb]⟩
    have hk : (support p).card ≤ N := by
      simpa using card_le_univ (s := support p)
    exact ⟨⟨a,b,⟨(support p).card, by omega⟩⟩, ⟨⟨p,rfl,⟨x,hx⟩⟩,G.val,hp⟩,rfl⟩
  let f (G : {G : Graph N // ¬ Rigid G}) : Σ i : I, W i :=
    ⟨(hex G).choose, (hex G).choose_spec.choose⟩
  have hf : Function.Injective f := by
    intro G H he
    apply Subtype.ext
    have hh := congrArg (fun w : Σ i : I, W i => w.2.2.val) he
    exact (hex G).choose_spec.choose_spec.symm.trans (hh.trans (hex H).choose_spec.choose_spec)
  calc
    _ ≤ (Nat.card (Σ i : I, W i) : ℝ) := by exact_mod_cast Nat.card_le_card_of_injective f hf
    _ = ∑ i : I, (Nat.card (W i) : ℝ) := by rw [Nat.card_sigma, Nat.cast_sum]
    _ ≤ ∑ _i : I, (Nat.card (Graph N) : ℝ) * ((N : ℝ)^2 / (2 : ℝ)^d) :=
      sum_le_sum (fun i _ => slice_bound i.1 i.2.1 i.2.2.val d hd hbase)
    _ = _ := by simp [I, Fintype.card_prod, pow_two, mul_assoc]

private def block (N : ℕ) : ℕ := (N - 4) / 18

private lemma block_atTop : Tendsto block atTop atTop := by
  refine tendsto_atTop.mpr (fun k => ?_)
  filter_upwards [eventually_ge_atTop (18 * k + 4)] with N hN
  dsimp [block]
  omega

private lemma polynomial_exp : Tendsto (fun m : ℕ => ((m : ℝ) + 1)^5 / (2 : ℝ)^m)
    atTop (𝓝 0) := by
  have hs : Tendsto (fun m : ℕ => m + 1) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_succ m) tendsto_id
  have ht := ((tendsto_pow_const_div_const_pow_of_one_lt 5 (show (1 : ℝ) < 2 by norm_num)).comp
    hs).const_mul 2
  simp only [mul_zero] at ht
  refine ht.congr (fun m => ?_)
  change 2 * (((m + 1 : ℕ) : ℝ)^5 / (2 : ℝ)^(m + 1)) = _
  rw [Nat.cast_add, Nat.cast_one, pow_succ]
  ring

private lemma envelope_zero : Tendsto
    (fun N : ℕ => ((N : ℝ) + 1)^5 / (2 : ℝ) ^ block N) atTop (𝓝 0) := by
  have ht := (polynomial_exp.comp block_atTop).const_mul ((23 : ℝ)^5)
  simp only [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ ht
  filter_upwards [eventually_ge_atTop 4] with N hN
  have hb : N + 1 ≤ 23 * (block N + 1) := by
    dsimp [block]
    omega
  have hb' : (N : ℝ) + 1 ≤ 23 * ((block N : ℝ) + 1) := by exact_mod_cast hb
  dsimp
  rw [← mul_div_assoc, ← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb' _) (by positivity)

private lemma nonrigid_zero : Tendsto
    (fun N : ℕ => (Nat.card {G : Graph N // ¬ Rigid G} : ℝ) / Nat.card (Graph N))
    atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ envelope_zero
  have he := (tendsto_order.mp envelope_zero).2 1 (by norm_num)
  filter_upwards [he] with N hN
  let d := block N
  have hd : 18 * d ≤ N - 4 := by
    dsimp [d, block]
    omega
  have hm : (N : ℝ)^2 ≤ ((N : ℝ) + 1)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hone : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hm' : ((N : ℝ) + 1)^2 ≤ ((N : ℝ) + 1)^5 :=
    pow_le_pow_right₀ hone (by norm_num)
  have hbase : (N : ℝ)^2 / (2 : ℝ)^d ≤ 1 :=
    (div_le_div_of_nonneg_right (hm.trans hm') (by positivity)).trans (le_of_lt hN)
  have hpos : (0 : ℝ) < Nat.card (Graph N) := by
    exact_mod_cast (Nat.card_pos (α := Graph N))
  calc
    _ ≤ (N : ℝ)^2 * ((N : ℝ) + 1) * ((N : ℝ)^2 / (2 : ℝ)^d) := by
      apply (div_le_iff₀ hpos).mpr
      calc
        _ ≤ _ := bad_bound N d hd hbase
        _ = _ := by ring
    _ ≤ ((N : ℝ) + 1)^5 / (2 : ℝ)^d := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc
        _ = ((N : ℝ)^2 * (N : ℝ)^2) * ((N : ℝ) + 1) := by ring
        _ ≤ (((N : ℝ) + 1)^2 * ((N : ℝ) + 1)^2) * ((N : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hm hm (by positivity) (by positivity)) (by positivity)
        _ = _ := by ring

private lemma anyThree_full_density : Tendsto (fun n : ℕ =>
    (Nat.card {G : Graph (n + 1) // AnyThreeDetermine G} : ℝ) /
      Nat.card (Graph (n + 1))) atTop (𝓝 1) := by
  classical
  let f (n : ℕ) := (Nat.card {G : Graph (n + 1) // AnyThreeDetermine G} : ℝ) /
    Nat.card (Graph (n + 1))
  have hN : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have hZ : Tendsto (fun n => 1 - f n) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (nonrigid_zero.comp hN)
    · apply Eventually.of_forall
      intro n
      have hh : Nat.card {G : Graph (n + 1) // AnyThreeDetermine G} ≤ Nat.card (Graph (n + 1)) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      have hp : (0 : ℝ) < Nat.card (Graph (n + 1)) := by
        exact_mod_cast (Nat.card_pos (α := Graph (n + 1)))
      have hh' : (Nat.card {G : Graph (n + 1) // AnyThreeDetermine G} : ℝ) ≤
          (Nat.card (Graph (n + 1)) : ℝ) := by exact_mod_cast hh
      exact sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa only [one_mul] using hh'))
    · apply Eventually.of_forall
      intro n
      let g (G : {G : Graph (n + 1) // ¬ AnyThreeDetermine G}) :
          {G : Graph (n + 1) // ¬ Rigid G} :=
        ⟨G.val, fun h => G.prop (rigid_anyThree h)⟩
      have hh := Nat.card_le_card_of_injective g (fun G H he => Subtype.ext (congrArg
        (fun T : {G : Graph (n + 1) // ¬ Rigid G} => T.val) he))
      have hc : Nat.card {G : Graph (n + 1) // ¬ AnyThreeDetermine G} =
          Nat.card (Graph (n + 1)) - Nat.card {G : Graph (n + 1) // AnyThreeDetermine G} := by
        simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
      have hp : (0 : ℝ) < Nat.card (Graph (n + 1)) := by
        exact_mod_cast (Nat.card_pos (α := Graph (n + 1)))
      have hs : Nat.card {G : Graph (n + 1) // AnyThreeDetermine G} ≤ Nat.card (Graph (n + 1)) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      rw [hc] at hh
      have hh' : (Nat.card (Graph (n + 1)) : ℝ) -
          (Nat.card {G : Graph (n + 1) // AnyThreeDetermine G} : ℝ) ≤
          (Nat.card {G : Graph (n + 1) // ¬ Rigid G} : ℝ) := by
        exact_mod_cast hh
      change 1 - f n ≤ _
      dsimp [f]
      rw [← div_self hp.ne', ← sub_div]
      exact div_le_div_of_nonneg_right hh' hp.le
  have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa only [sub_zero, sub_sub_cancel] using hOne.sub hZ

end OMA.Mo416568

theorem OMA.solution : type_of% @OMA.S_mo_416568.main := by
  exact ⟨fun n _ => OMA.Mo416568.deck_iff_decoder n, OMA.Mo416568.anyThree_full_density⟩


import OMAReductions.R_arxiv_2509_13432_R1

open OMA.S_arxiv_2509_13432

private theorem cycle_coordinates {n : ℕ} (hn : 0 < n) (edge : Fin n → Fin n → Prop)
    (hloop : ∀ v, ¬ edge v v) (hc : ∀ x y, Relation.ReflTransGen edge x y)
    (hdeg : ∀ v, {u | edge v u}.ncard = 2) (hs : ∀ v u, edge v u → edge u v) :
    ∃ m, 3 ≤ m ∧ ∃ e : ZMod m ≃ Fin n, ∀ x, edge (e x) (e (x + 1)) := by
  classical
  let G : SimpleGraph (Fin n) := ⟨edge, ⟨hs⟩, ⟨hloop⟩⟩
  let v : Fin n := ⟨0, hn⟩
  let c := G.connectedComponentMk v
  have hmem (u : Fin n) : u ∈ c.supp :=
    SimpleGraph.ConnectedComponent.sound ((G.reachable_iff_reflTransGen u v).mpr (hc u v))
  have hcycles : G.IsCycles := fun u _ ↦ hdeg u
  have hne : (G.neighborSet v).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [show (G.neighborSet v).ncard = 2 from hdeg v]; decide)
  obtain ⟨p, hp, hverts⟩ :=
    hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp (hmem v) hne
  have hl := hp.three_le_length
  let : NeZero p.length := ⟨by omega⟩
  let f (x : ZMod p.length) := p.getVert x.val
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      apply ZMod.val_injective
      exact hp.getVert_injOn' (show a.val ≤ p.length - 1 by have := a.val_lt; omega)
        (show b.val ≤ p.length - 1 by have := b.val_lt; omega) hab
    · intro u
      have hu : u ∈ p.support := p.mem_verts_toSubgraph.mp (hverts ▸ hmem u)
      obtain ⟨i, hi, hil⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hu
      rcases hil.lt_or_eq with h | rfl
      · exact ⟨(i : ZMod p.length), by simpa [f, ZMod.val_natCast_of_lt h] using hi⟩
      · exact ⟨0, by simpa [f] using hi⟩
  refine ⟨p.length, hl, Equiv.ofBijective f hf, ?_⟩
  intro x
  change G.Adj (p.getVert x.val) (p.getVert (x + 1).val)
  have hx := x.val_lt
  have hadj := p.adj_getVert_succ hx
  rw [ZMod.val_add, ZMod.val_one'' (by omega)]
  rcases (Nat.succ_le_of_lt hx).lt_or_eq with h | h
  · simpa [Nat.mod_eq_of_lt h] using hadj
  · have hwrap : x.val + 1 = p.length := h
    simpa [hwrap] using hadj

theorem OMA.solution : OMA.R_arxiv_2509_13432_R1.H1 := by
  classical
  intro n hn edge hloop hc _ hdeg _ hs
  obtain ⟨m, hm, e, hedge⟩ := cycle_coordinates hn edge hloop hc hdeg hs
  let : NeZero m := ⟨by omega⟩
  have hdiff : (1 : ZMod m) ≠ -1 := by
    intro h
    have hz : (2 : ZMod m) = 0 := by linear_combination h
    have hv := congrArg ZMod.val hz
    simp [ZMod.val_two_eq_two_mod, Nat.mod_eq_of_lt (show 2 < m by omega)] at hv
  let step (i : Fin 2) : ZMod m := if i = 0 then 1 else -1
  let F (i : Fin 2) : Equiv.Perm (Fin n) :=
    (e.symm.trans (Equiv.addRight (step i))).trans e
  have happ (i : Fin 2) (x : ZMod m) : F i (e x) = e (x + step i) := by simp [F]
  have hadj (v i) : edge v (F i v) := by
    obtain ⟨x, rfl⟩ := e.surjective v
    rw [happ]
    fin_cases i
    · exact hedge x
    · simpa [step, sub_eq_add_neg] using hs _ _ (hedge (x - 1))
  have hsep (v) : F 0 v ≠ F 1 v := by
    obtain ⟨x, rfl⟩ := e.surjective v
    simpa [happ, step] using hdiff
  let word (d : ZMod m) : List (Fin 2) :=
    if d = -1 then [1] else List.replicate d.val 0
  have hzero : (0 : ZMod m) ≠ -1 := by
    intro h
    have hv := congrArg ZMod.val (neg_eq_zero.mp h.symm)
    simp [ZMod.val_one'' (show m ≠ 1 by omega)] at hv
  have heval (d x : ZMod m) : endpoint F (word d) (e x) = e (x + d) := by
    have hrep (k : ℕ) : endpoint F (List.replicate k 0) (e x) = e (x + k) := by
      induction k with
      | zero => simp [endpoint]
      | succ k ih =>
        rw [List.replicate_succ]
        change F 0 (endpoint F (List.replicate k 0) (e x)) = _
        rw [ih, happ]
        simp [step, add_assoc]
    by_cases hd : d = -1
    · subst d
      simpa [word, endpoint, step] using happ 1 x
    · simpa [word, hd] using hrep d.val
  refine ⟨F, hadj, ?_, Finset.univ.image word, ?_, ?_, ?_⟩
  · intro v u hu
    have heq : ({F 0 v, F 1 v} : Set (Fin n)) = {w | edge v w} := by
      apply Set.eq_of_subset_of_ncard_le
      · intro w hw
        rcases Set.mem_insert_iff.mp hw with rfl | hw
        · exact hadj v 0
        · exact (Set.mem_singleton_iff.mp hw) ▸ hadj v 1
      · rw [hdeg, Set.ncard_pair (hsep v)]
      · exact Set.toFinite _
    have hu' : u ∈ ({F 0 v, F 1 v} : Set (Fin n)) := heq.symm ▸ hu
    rcases Set.mem_insert_iff.mp hu' with rfl | hu'
    · refine ⟨0, rfl, ?_⟩
      intro i hi
      fin_cases i
      · rfl
      · exact (hsep v hi.symm).elim
    · obtain rfl := Set.mem_singleton_iff.mp hu'
      refine ⟨1, rfl, ?_⟩
      intro i hi
      fin_cases i
      · exact (hsep v hi).elim
      · rfl
  · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [word, hzero]⟩
  · intro i
    fin_cases i
    · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _,
        by simp [word, hdiff, ZMod.val_one'' (show m ≠ 1 by omega)]⟩
    · exact Finset.mem_image.mpr ⟨-1, Finset.mem_univ _, by simp [word]⟩
  · intro v u
    obtain ⟨x, rfl⟩ := e.surjective v
    obtain ⟨y, rfl⟩ := e.surjective u
    refine ⟨word (y - x), ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
      by simp [heval]⟩, ?_⟩
    intro w hw
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hw.1
    have hd := e.injective ((heval d x).symm.trans hw.2)
    exact congrArg word (by linear_combination hd)

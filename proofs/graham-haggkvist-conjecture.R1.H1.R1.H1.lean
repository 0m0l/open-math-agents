import OMAReductions.R_graham_haggkvist_conjecture_R1_H1_R1

-- Credit: @Cameron-Lyons
/-!
Graham–Häggkvist for the path with four edges in an 8-regular bipartite graph.
The general result is due to Botler and Talon, arXiv:1607.01456,
Corollary 3.4. Here is a direct argument for this bipartite step.

Split a one-factorization into four inner and four outer colors. At each
vertex on the center side, pair the four inner edges in two prescribed
pairs. At each middle vertex choose a bijection from its four inner edges
to its four outer edges. We can arrange that no paired arms reach the
same endpoint. Indeed, on choosing a new local bijection each inner
edge forbids at most one outer edge, and no outer edge can be forbidden
by all four. Hall's theorem then applies. The resulting paths cover each
edge once, and the five vertices are distinct by the two-coloring and
the distinctness of their incident matching colors.
-/

namespace FourEdgePaths
open OMA.S_graham_haggkvist_conjecture

abbrev Bit := Fin 2
abbrev Port := Bit × Bit
abbrev Place := Option Port
abbrev Tag := Bit × Port

/-- An arm has an inner and an outer edge. The place 'none' is the center. -/
def edge (r : Port) : Sym2 Place :=
  s(some (r.1,0), if r.2 = 0 then none else some (r.1,1))

def pos : Place → Fin 5
  | none => 2
  | some (i,j) => if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 3 else 4)

def mate (i : Port) : Port := (i.1, 1-i.2)

lemma mate_ne : ∀ i, mate i ≠ i := by decide +kernel
lemma mate_invol : Function.Involutive mate := by
  exact (by decide +kernel : ∀ i, mate (mate i) = i)

lemma pos_inj : Function.Injective pos := by
  intro i j
  exact (by decide +kernel : ∀ i j, pos i = pos j → i = j) i j
lemma edge_inj : Function.Injective edge := by
  intro i j
  exact (by decide +kernel : ∀ i j, edge i = edge j → i = j) i j

lemma order_tree (T : SimpleGraph (Fin 5)) (ht : T.IsTree)
    (hd : ∃ u v, T.dist u v = 4) :
    ∃ f : Place ≃ Fin 5, ∀ e : Sym2 (Fin 5),
      e ∈ T.edgeSet ↔ ∃ r, Sym2.map f (edge r) = e := by
  classical
  obtain ⟨u,v,huv⟩ := hd
  obtain ⟨p, hp, hl⟩ := ht.connected.exists_path_of_dist u v
  rw [huv] at hl
  let g : Place → Fin 5 := fun t => p.getVert (pos t).val
  have inj : Function.Injective g := by
    intro i j he
    exact pos_inj (Fin.ext (hp.getVert_injOn
      (show (pos i).val ≤ p.length by omega) (show (pos j).val ≤ p.length by omega) he))
  let f := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj, by decide⟩)
  have steps (j : ℕ) (h : j < 4) : T.Adj (p.getVert j) (p.getVert (j+1)) :=
    p.adj_getVert_succ (by omega)
  have mem (r : Port) : Sym2.map f (edge r) ∈ T.edgeSet := by
    obtain ⟨i,j⟩ := r
    fin_cases i <;> fin_cases j
    · exact steps 1 (by decide)
    · exact (steps 0 (by decide)).symm
    · exact (steps 2 (by decide)).symm
    · exact steps 3 (by decide)
  let e : Port → ↥T.edgeFinset := fun r =>
    ⟨_, SimpleGraph.mem_edgeFinset.mpr (mem r)⟩
  have he : Function.Injective e := by
    intro r s h
    exact edge_inj (Sym2.map.injective f.injective (congrArg Subtype.val h))
  have sur : Function.Surjective e := by
    apply ((Fintype.bijective_iff_injective_and_card e).mpr ⟨he, ?_⟩).2
    rw [Fintype.card_coe]
    have ht' := ht.card_edgeFinset
    rw [Fintype.card_fin] at ht'
    change 4 = _
    omega
  refine ⟨f, fun a => ⟨fun ha => ?_, ?_⟩⟩
  · obtain ⟨r,h⟩ := sur ⟨a,SimpleGraph.mem_edgeFinset.mpr ha⟩
    exact ⟨r,congrArg Subtype.val h⟩
  · rintro ⟨r,rfl⟩
    exact mem r

variable {V : Type} {G : SimpleGraph V} {χ : G.Coloring Bit}

structure Paint (G : SimpleGraph V) (χ : G.Coloring Bit) where
  act : Tag → Equiv.Perm V
  rev : ∀ t v, act t (act t v) = v
  adj : ∀ t v, G.Adj v (act t v)
  flip : ∀ t v, χ (act t v) ≠ χ v
  distinct : ∀ v, Function.Injective (fun t => act t v)
  cover : ∀ u v, G.Adj u v → ∃ t, act t u = v

namespace Paint
variable (F : Paint G χ)

def partner (v : V) (i : Port) : V := F.act (0,mate i) (F.act (0,i) v)

lemma partner_ne (v : V) (i : Port) : F.partner v i ≠ v := by
  intro h
  have a : ((0,mate i) : Tag) = (0,i) :=
    F.distinct (F.act (0,i) v) (h.trans (F.rev (0,i) v).symm)
  exact mate_ne i (congrArg Prod.snd a)

lemma partner_back (v : V) (i : Port) : F.partner (F.partner v i) (mate i) = v := by
  unfold partner
  rw [mate_invol i, F.rev, F.rev]

def tip (π : V → Equiv.Perm Port) (v : V) (i : Port) : V :=
  F.act (1, π v i) v

/-- At one middle vertex, choose four distinct outer neighbors, avoiding
the current opposite tips. Each row forbids at most one choice. If a
column were forbidden throughout, the opposite tips would use all four
outer colors at that same endpoint, including the color leading here. -/
lemma local_choice (π : V → Equiv.Perm Port) (v : V) :
    ∃ f : Equiv.Perm Port, ∀ i,
      F.act (1, f i) v ≠ F.tip π (F.partner v i) (mate i) := by
  classical
  let alt := fun i => F.tip π (F.partner v i) (mate i)
  let t : Port → Finset Port := fun i => Finset.univ.filter fun j => F.act (1,j) v ≠ alt i
  have col (j : Port) : ∃ i, j ∈ t i := by
    by_contra! h
    let k := fun i => π (F.partner v i) (mate i)
    have eq (i : Port) : F.act (1,j) v = F.act (1,k i) (F.partner v i) := by
      by_contra hn
      exact h i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
    have ki : Function.Injective k := by
      intro i i' hk
      have ee := (eq i).symm.trans (eq i')
      rw [hk] at ee
      have hp : F.partner v i = F.partner v i' := (F.act _).injective ee
      unfold k at hk
      rw [hp] at hk
      exact mate_invol.injective ((π _).injective hk)
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective ki j
    have eh := eq i
    rw [hi] at eh
    exact F.partner_ne v i ((F.act _).injective eh.symm)
  have card : Fintype.card Port = 4 := by decide
  have big (i : Port) : 3 ≤ (t i).card := by
    by_cases h : ∃ j, F.act (1,j) v = alt i
    · obtain ⟨j,hj⟩ := h
      have sm : Finset.univ.erase j ⊆ t i := by
        intro l hl
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => ?_⟩
        exact (Finset.mem_erase.mp hl).1 (congrArg Prod.snd (F.distinct v (e.trans hj.symm)))
      exact le_trans (by simp [card]) (Finset.card_le_card sm)
    · push Not at h
      have hu : t i = Finset.univ := Finset.filter_true_of_mem fun l _ => h l
      rw [hu,Finset.card_univ,card]
      decide
  have hall (s : Finset Port) : s.card ≤ (s.biUnion t).card := by
    by_cases hs : s = Finset.univ
    · apply Finset.card_le_card
      intro j _
      obtain ⟨i,hi⟩ := col j
      exact Finset.mem_biUnion.mpr ⟨i,by rw [hs]; exact Finset.mem_univ _,hi⟩
    rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · simp
    have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hs)
    rw [Finset.card_univ, card] at hlt
    refine le_trans (by omega : s.card ≤ 3) ((big i).trans (Finset.card_le_card ?_))
    exact fun j hj => Finset.mem_biUnion.mpr ⟨i,hi,hj⟩
  obtain ⟨f, hf, hm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  exact ⟨Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩,
    fun i => (Finset.mem_filter.mp (hm i)).2⟩

lemma arrange [Fintype V] :
    ∃ π : V → Equiv.Perm Port, ∀ v i,
      F.tip π v i ≠ F.tip π (F.partner v i) (mate i) := by
  classical
  have aux (s : Finset V) :
      ∃ π : V → Equiv.Perm Port, ∀ v ∈ s, ∀ i,
        F.tip π v i ≠ F.tip π (F.partner v i) (mate i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => Equiv.refl _, by simp⟩
    | @insert v s hv ih =>
      obtain ⟨π, good⟩ := ih
      obtain ⟨f, hf⟩ := F.local_choice π v
      let π' := Function.update π v f
      have here (i : Port) : F.tip π' v i ≠ F.tip π' (F.partner v i) (mate i) := by
        simpa only [tip, π', Function.update_self, Function.update_of_ne (F.partner_ne v i)]
          using hf i
      refine ⟨π', fun w hw i => ?_⟩
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact here i
      have hne : w ≠ v := fun e => hv (e ▸ hw)
      by_cases eq : F.partner w i = v
      · have h := here (mate i)
        rw [← eq, F.partner_back w i, mate_invol i] at h
        exact Ne.symm h
      · simpa only [tip, π', Function.update_of_ne hne, Function.update_of_ne eq]
          using good w hw i
  obtain ⟨π,h⟩ := aux Finset.univ
  exact ⟨π, fun v => h v (Finset.mem_univ v)⟩

end Paint

theorem from_copies {I : Type} [Fintype I] (T : SimpleGraph (Fin 5))
    (ht : T.IsTree) (hd : ∃ u v, T.dist u v = 4)
    (f : I → Place → V) (hinj : ∀ i, Function.Injective (f i))
    (hadj : ∀ i r, Sym2.map (f i) (edge r) ∈ G.edgeSet)
    (hcover : ∀ e ∈ G.edgeSet, ∃! p : I × Port, Sym2.map (f p.1) (edge p.2) = e) :
    HasTDecomposition T G := by
  obtain ⟨q, eq⟩ := order_tree T ht hd
  let eI := Fintype.equivFin I
  have cancel (i : I) (r : Port) :
      Sym2.map (f i ∘ q.symm) (Sym2.map q (edge r)) = Sym2.map (f i) (edge r) := by
    rw [Sym2.map_map]
    simp [Function.comp_def]
  let φ : Fin (Fintype.card I) → (T →g G) := fun j =>
    ⟨f (eI.symm j) ∘ q.symm, by
      intro u v h
      change Sym2.map (f (eI.symm j) ∘ q.symm) s(u,v) ∈ G.edgeSet
      obtain ⟨r,hr⟩ := (eq s(u,v)).mp h
      rw [← hr, cancel]
      exact hadj _ _⟩
  refine ⟨Fintype.card I, φ, fun j => (hinj _).comp q.symm.injective, ?_⟩
  intro e he
  obtain ⟨⟨i,r⟩, hi, hu⟩ := hcover e he
  change Sym2.map (f i) (edge r) = e at hi
  refine ⟨(eI i, Sym2.map q (edge r)), ⟨(eq _).mpr ⟨r,rfl⟩, ?_⟩, ?_⟩
  · change Sym2.map (f (eI.symm (eI i)) ∘ q.symm) (Sym2.map q (edge r)) = e
    rw [eI.symm_apply_apply, cancel, hi]
  · rintro ⟨j,e'⟩ ⟨he',hj⟩
    obtain ⟨s,rfl⟩ := (eq e').mp he'
    change Sym2.map (f (eI.symm j) ∘ q.symm) (Sym2.map q (edge s)) = e at hj
    rw [cancel] at hj
    have pair := hu (eI.symm j, s) hj
    have e1 : eI.symm j = i := congrArg Prod.fst pair
    have e2 : s = r := congrArg Prod.snd pair
    rw [← e1, eI.apply_symm_apply, e2]

abbrev Center (χ : G.Coloring Bit) := {v : V // χ v = 0}
abbrev Idx (χ : G.Coloring Bit) := Center χ × Bit

namespace Paint
variable (F : Paint G χ) (π : V → Equiv.Perm Port)

def middle (a : Idx χ) (i : Bit) : V := F.act (0,a.2,i) a.1.val

def outside (a : Idx χ) (i : Bit) : V := F.tip π (F.middle a i) (a.2,i)

def copy (a : Idx χ) : Place → V
  | none => a.1.val
  | some (i,j) => if j = 0 then F.middle a i else F.outside π a i

lemma from_left (t : Tag) {v : V} (h : χ v = 0) : χ (F.act t v) = 1 := by
  have hh := F.flip t v
  rw [h] at hh
  exact (by decide : ∀ i : Fin 2, i ≠ 0 → i = 1) _ hh

lemma from_right (t : Tag) {v : V} (h : χ v = 1) : χ (F.act t v) = 0 := by
  have hh := F.flip t v
  rw [h] at hh
  exact (by decide : ∀ i : Fin 2, i ≠ 1 → i = 0) _ hh

lemma middle_color (a : Idx χ) (i : Bit) : χ (F.middle a i) = 1 := F.from_left _ a.1.property

lemma outside_color (a : Idx χ) (i : Bit) : χ (F.outside π a i) = 0 :=
  F.from_right _ (F.middle_color a i)

lemma outside_ne (a : Idx χ) (i : Bit) : F.outside π a i ≠ a.1.val := by
  intro h
  have h0 : F.act (0,a.2,i) (F.middle a i) = a.1.val := F.rev _ _
  have htag : ((1, π (F.middle a i) (a.2,i)) : Tag) = (0,a.2,i) :=
    F.distinct (F.middle a i) (h.trans h0.symm)
  exact (by decide : (1 : Bit) ≠ 0) (congrArg Prod.fst htag)

lemma outside_inj (good : ∀ v i, F.tip π v i ≠ F.tip π (F.partner v i) (mate i))
    (a : Idx χ) : Function.Injective (F.outside π a) := by
  intro i j h
  by_contra hn
  have m : mate (a.2,i) = (a.2,j) := by
    have h' := (by decide : ∀ i j : Bit, i ≠ j → 1-i = j) i j hn
    simp [mate,h']
  have e : F.partner (F.middle a i) (a.2,i) = F.middle a j := by
    unfold partner middle
    rw [F.rev, m]
  have ne := good (F.middle a i) (a.2,i)
  rw [e, m] at ne
  exact ne h

lemma copy_inj (good : ∀ v i, F.tip π v i ≠ F.tip π (F.partner v i) (mate i))
    (a : Idx χ) : Function.Injective (F.copy π a) := by
  have cn (i : Bit) : F.middle a i ≠ a.1.val := by
    intro e
    exact F.flip (0,a.2,i) a.1.val (congrArg χ e)
  have mn (i j : Bit) : F.middle a i ≠ F.outside π a j := by
    intro e
    have h := F.middle_color a i
    rw [e, F.outside_color π] at h
    exact (by decide : (0 : Bit) ≠ 1) h
  have mi : Function.Injective (F.middle a) := by
    intro i j e
    have ee : ((0,a.2,i) : Tag) = (0,a.2,j) := F.distinct a.1.val e
    exact congrArg (fun t : Tag => t.2.2) ee
  have cs (p : Port) : F.copy π a (some p) ≠ F.copy π a none := by
    obtain ⟨i,j⟩ := p
    fin_cases j
    · exact cn i
    · exact F.outside_ne π a i
  rintro (_ | ⟨i,j⟩) (_ | ⟨k,l⟩) e
  · rfl
  · exact (cs (k,l) e.symm).elim
  · exact (cs (i,j) e).elim
  · fin_cases j <;> fin_cases l
    · rw [mi e]
    · exact (mn i k e).elim
    · exact (mn k i e.symm).elim
    · rw [F.outside_inj π good a e]

def perm (v : V) (j : Bit) : Equiv.Perm Port := if j = 0 then Equiv.refl _ else π v

def label (a : Idx χ) (r : Port) : Tag :=
  (r.2, perm π (F.middle a r.1) r.2 (a.2,r.1))

lemma edge_eq (a : Idx χ) (r : Port) :
    Sym2.map (F.copy π a) (edge r) =
      s(F.middle a r.1, F.act (F.label π a r) (F.middle a r.1)) := by
  obtain ⟨i,j⟩ := r
  fin_cases j
  · change s(F.middle a i,a.1.val) = s(F.middle a i,F.act (0,a.2,i) (F.middle a i))
    unfold middle
    rw [F.rev]
  · rfl

end Paint

namespace Paint
variable (F : Paint G χ) (π : V → Equiv.Perm Port)

/-- A middle vertex belongs to color class 1. Together with the matching
color it specifies the edge uniquely, and the local permutation recovers
its arm and path. -/
lemma unique_edge {a b : Idx χ} {r s : Port}
    (h : Sym2.map (F.copy π a) (edge r) = Sym2.map (F.copy π b) (edge s)) :
    (a,r) = (b,s) := by
  rw [F.edge_eq, F.edge_eq] at h
  rcases Sym2.eq_iff.mp h with ⟨hm,he⟩ | ⟨hm,_⟩
  · rw [hm] at he
    have lab : F.label π a r = F.label π b s := F.distinct _ he
    have h2 : r.2 = s.2 := congrArg Prod.fst lab
    have hk : (a.2,r.1) = (b.2,s.1) := by
      have m := congrArg Prod.snd lab
      simp only [label,hm,h2] at m
      exact (perm π _ _).injective m
    have hc : a.1.val = b.1.val := by
      unfold middle at hm
      rw [hk] at hm
      exact (F.act _).injective hm
    exact Prod.ext (Prod.ext (Subtype.ext hc) (congrArg Prod.fst hk))
      (Prod.ext (congrArg Prod.snd hk) h2)
  · have c := F.middle_color a r.1
    rw [hm, F.from_right _ (F.middle_color b s.1)] at c
    exact ((by decide : (0 : Bit) ≠ 1) c).elim

lemma all_edges (v w : V) (hv : χ v = 1) (h : G.Adj v w) :
    ∃ p : Idx χ × Port, Sym2.map (F.copy π p.1) (edge p.2) = s(v,w) := by
  obtain ⟨⟨j,l⟩,hl⟩ := F.cover v w h
  let k := (perm π v j).symm l
  let c : Center χ := ⟨F.act (0,k) v,F.from_right _ hv⟩
  let a : Idx χ := (c,k.1)
  let r : Port := (k.2,j)
  have hm : F.middle a r.1 = v := F.rev (0,k) v
  have he : F.label π a r = (j,l) := by
    unfold label
    rw [hm]
    exact Prod.ext rfl ((perm π v j).apply_symm_apply l)
  refine ⟨(a,r),?_⟩
  change Sym2.map (F.copy π a) (edge r) = s(v,w)
  rw [F.edge_eq, hm, he, hl]

lemma cover_once (e : Sym2 V) (he : e ∈ G.edgeSet) :
    ∃! p : Idx χ × Port, Sym2.map (F.copy π p.1) (edge p.2) = e := by
  have some_copy : ∃ p : Idx χ × Port, Sym2.map (F.copy π p.1) (edge p.2) = e := by
    induction e using Sym2.inductionOn with
    | _ v w =>
      change G.Adj v w at he
      by_cases h : χ v = 1
      · exact F.all_edges π v w h he
      · have hw : χ w = 1 :=
          (by decide : ∀ i j : Bit, i ≠ 1 → i ≠ j → j = 1) _ _ h (χ.valid he)
        rw [Sym2.eq_swap]
        exact F.all_edges π w v hw he.symm
  obtain ⟨p,hp⟩ := some_copy
  exact ⟨p,hp,fun q hq => F.unique_edge π (hq.trans hp.symm)⟩

end Paint

-- The one-factorization lemmas below, through bipartite_regular_involutions,
-- are from @andreafulcheri's parent reduction (private there).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2427c2fc02fa6569d7c5f4d713f66166003eb1f7/reductions/graham-haggkvist-conjecture.R1.H1.R1.lean

private lemma fin2_eq_one_of_ne_zero {a : Fin 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a <;> simp_all

private lemma fin2_eq_zero_of_ne_one {a : Fin 2} (h : a ≠ 1) : a = 0 := by
  fin_cases a <;> simp_all

private lemma regular_bipartite_card_eq {A B : Type} [Fintype A] [Fintype B]
    (R : A → B → Prop) [DecidableRel R] {d : ℕ} (hd : 0 < d)
    (hA : ∀ a : A, (Finset.univ.filter fun b : B => R a b).card = d)
    (hB : ∀ b : B, (Finset.univ.filter fun a : A => R a b).card = d) :
    Fintype.card A = Fintype.card B := by
  have hsumA : ∑ a : A, (Finset.univ.filter fun b : B => R a b).card = Fintype.card A * d := by
    calc ∑ a : A, (Finset.univ.filter fun b : B => R a b).card
        = ∑ _a : A, d := Finset.sum_congr rfl (fun a _ => hA a)
      _ = Fintype.card A * d := by simp
  have hsumB : ∑ b : B, (Finset.univ.filter fun a : A => R a b).card = Fintype.card B * d := by
    calc ∑ b : B, (Finset.univ.filter fun a : A => R a b).card
        = ∑ _b : B, d := Finset.sum_congr rfl (fun b _ => hB b)
      _ = Fintype.card B * d := by simp
  have hswap : ∑ a : A, (Finset.univ.filter fun b : B => R a b).card =
      ∑ b : B, (Finset.univ.filter fun a : A => R a b).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hmul : Fintype.card A * d = Fintype.card B * d := by rw [← hsumA, hswap, hsumB]
  exact Nat.eq_of_mul_eq_mul_right hd hmul

private lemma exists_perfect_matching {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (R : A → B → Prop) [DecidableRel R] {d : ℕ} (hd : 0 < d)
    (hA : ∀ a : A, (Finset.univ.filter fun b : B => R a b).card = d)
    (hB : ∀ b : B, (Finset.univ.filter fun a : A => R a b).card = d) :
    ∃ f : A ≃ B, ∀ a : A, R a (f a) := by
  let t : A → Finset B := fun a => Finset.univ.filter fun b : B => R a b
  have hHall : ∀ s : Finset A, s.card ≤ (s.biUnion t).card := by
    intro s
    let U : Finset B := s.biUnion t
    have hlow : s.card * d = ∑ a ∈ s, (U.filter fun b => R a b).card := by
      have heq : ∀ a ∈ s, (U.filter fun b => R a b).card = d := by
        intro a ha
        have hsub : U.filter (fun b => R a b) = t a := by
          ext b
          simp only [Finset.mem_filter, t, Finset.mem_univ, true_and]
          constructor
          · exact And.right
          · intro hRab
            refine ⟨Finset.mem_biUnion.mpr ⟨a, ha, ?_⟩, hRab⟩
            simp [t, hRab]
        rw [hsub]
        exact hA a
      calc s.card * d
          = ∑ _a ∈ s, d := by simp
        _ = ∑ a ∈ s, (U.filter fun b => R a b).card :=
            Finset.sum_congr rfl (fun a ha => (heq a ha).symm)
    have hup : ∑ a ∈ s, (U.filter fun b => R a b).card ≤ U.card * d := by
      have hswap : ∑ a ∈ s, (U.filter fun b => R a b).card =
          ∑ b ∈ U, (s.filter fun a => R a b).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap]
      calc ∑ b ∈ U, (s.filter fun a => R a b).card
          ≤ ∑ b ∈ U, (Finset.univ.filter fun a : A => R a b).card := by
            refine Finset.sum_le_sum fun b _ => Finset.card_le_card ?_
            intro a ha
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2⟩
        _ = ∑ _b ∈ U, d := Finset.sum_congr rfl (fun b _ => hB b)
        _ = U.card * d := by simp
    exact Nat.le_of_mul_le_mul_right (hlow.le.trans hup) hd
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  have hcard : Fintype.card A = Fintype.card B := regular_bipartite_card_eq R hd hA hB
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard⟩
  refine ⟨Equiv.ofBijective f hfbij, fun a => ?_⟩
  exact (Finset.mem_filter.mp (hfmem a)).2

private lemma one_factorization {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] :
    ∀ (d : ℕ) (R : A → B → Prop) [DecidableRel R],
      (∀ a : A, (Finset.univ.filter fun b : B => R a b).card = d) →
      (∀ b : B, (Finset.univ.filter fun a : A => R a b).card = d) →
      ∃ σ : Fin d → (A ≃ B),
        (∀ i a, R a (σ i a)) ∧
        (∀ i j a, σ i a = σ j a → i = j) ∧
        (∀ a b, R a b → ∃ i, σ i a = b) := by
  intro d
  induction d with
  | zero =>
    intro R _ hA _
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    intro a b hRab
    have hmem : b ∈ Finset.univ.filter (fun b' : B => R a b') := by simp [hRab]
    have hpos : 0 < (Finset.univ.filter fun b' : B => R a b').card := Finset.card_pos.mpr ⟨b, hmem⟩
    have hz := hA a
    omega
  | succ d ih =>
    intro R _ hA hB
    obtain ⟨f, hfR⟩ := exists_perfect_matching R (Nat.succ_pos d) hA hB
    let R' : A → B → Prop := fun a b => R a b ∧ b ≠ f a
    have hA' : ∀ a : A, (Finset.univ.filter fun b : B => R' a b).card = d := by
      intro a
      have hset : (Finset.univ.filter fun b : B => R' a b) =
          (Finset.univ.filter fun b : B => R a b).erase (f a) := by
        ext b
        simp [R', and_comm]
      rw [hset, Finset.card_erase_of_mem (by simp [hfR a]), hA a]
      omega
    have hB' : ∀ b : B, (Finset.univ.filter fun a : A => R' a b).card = d := by
      intro b
      have hset : (Finset.univ.filter fun a : A => R' a b) =
          (Finset.univ.filter fun a : A => R a b).erase (f.symm b) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, R']
        constructor
        · rintro ⟨hRab, hne⟩
          refine ⟨fun heq => hne ?_, hRab⟩
          rw [heq, Equiv.apply_symm_apply]
        · rintro ⟨hne, hRab⟩
          refine ⟨hRab, fun heq => hne ?_⟩
          have := congrArg f.symm heq
          simpa using this.symm
      have hmem : f.symm b ∈ Finset.univ.filter (fun a : A => R a b) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa using hfR (f.symm b)
      rw [hset, Finset.card_erase_of_mem hmem, hB b]
      omega
    obtain ⟨σ', hσ'R, hσ'inj, hσ'cov⟩ := ih R' hA' hB'
    refine ⟨Fin.cons f σ', ?_, ?_, ?_⟩
    · intro i a
      cases i using Fin.cases with
      | zero => simpa using hfR a
      | succ j => simpa using (hσ'R j a).1
    · intro i j a hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j' =>
          simp only [Fin.cons_zero, Fin.cons_succ] at hij
          exact absurd hij.symm (hσ'R j' a).2
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ] at hij
          exact absurd hij (hσ'R i' a).2
        | succ j' =>
          simp only [Fin.cons_succ] at hij
          exact congrArg Fin.succ (hσ'inj i' j' a hij)
    · intro a b hRab
      by_cases hbeq : b = f a
      · exact ⟨0, by simp [hbeq]⟩
      · obtain ⟨j, hj⟩ := hσ'cov a b ⟨hRab, hbeq⟩
        exact ⟨j.succ, by simpa using hj⟩

private lemma bipartite_regular_involutions {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (col : G.Coloring (Fin 2)) (d : ℕ)
    (hreg : ∀ v : V, (G.neighborSet v).ncard = d) :
    ∃ inv : Fin d → (V ≃ V),
      (∀ k v, inv k (inv k v) = v) ∧
      (∀ k v, G.Adj v (inv k v)) ∧
      (∀ k v, col (inv k v) ≠ col v) ∧
      (∀ k₁ k₂ v, inv k₁ v = inv k₂ v → k₁ = k₂) ∧
      (∀ u v, G.Adj u v → ∃ k, inv k u = v) := by
  classical
  let A := {v : V // col v = 0}
  let B := {v : V // col v = 1}
  let R : A → B → Prop := fun a b => G.Adj a.1 b.1
  have hA : ∀ a : A, (Finset.univ.filter fun b : B => R a b).card = d := by
    intro a
    have himg : Subtype.val '' ((Finset.univ.filter fun b : B => R a b) : Set B) =
        G.neighborSet a.1 := by
      ext w
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborSet, Subtype.exists]
      constructor
      · rintro ⟨w', _, haw, rfl⟩; exact haw
      · intro haw
        have hw1 : col w = 1 := by
          have hne : col a.1 ≠ col w := col.valid haw
          rw [a.2] at hne
          exact fin2_eq_one_of_ne_zero (Ne.symm hne)
        exact ⟨w, hw1, haw, rfl⟩
    have hcard : (Finset.univ.filter fun b : B => R a b).card = (G.neighborSet a.1).ncard := by
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
    rw [hcard, hreg a.1]
  have hB : ∀ b : B, (Finset.univ.filter fun a : A => R a b).card = d := by
    intro b
    have himg : Subtype.val '' ((Finset.univ.filter fun a : A => R a b) : Set A) =
        G.neighborSet b.1 := by
      ext w
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborSet, Subtype.exists]
      constructor
      · rintro ⟨w', _, hwb, rfl⟩; exact hwb.symm
      · intro hbw
        have hw0 : col w = 0 := by
          have hne : col b.1 ≠ col w := col.valid hbw
          rw [b.2] at hne
          exact fin2_eq_zero_of_ne_one (Ne.symm hne)
        exact ⟨w, hw0, hbw.symm, rfl⟩
    have hcard : (Finset.univ.filter fun a : A => R a b).card = (G.neighborSet b.1).ncard := by
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
    rw [hcard, hreg b.1]
  obtain ⟨τ, hτR, hτinj, hτcov⟩ := one_factorization d R hA hB
  let f : Fin d → V → V := fun k v =>
    if h0 : col v = 0 then (τ k ⟨v, h0⟩).1
    else ((τ k).symm ⟨v, fin2_eq_one_of_ne_zero h0⟩).1
  have hfinv : ∀ k v, f k (f k v) = v := by
    intro k v
    by_cases h0 : col v = 0
    · have h1 : col (τ k ⟨v, h0⟩).1 = 1 := (τ k ⟨v, h0⟩).2
      have hne0 : col (τ k ⟨v, h0⟩).1 ≠ 0 := by rw [h1]; decide
      simp [f, h0, hne0]
    · have h1 : col v = 1 := fin2_eq_one_of_ne_zero h0
      have h0' : col ((τ k).symm ⟨v, h1⟩).1 = 0 := ((τ k).symm ⟨v, h1⟩).2
      simp [f, h0, h0']
  let inv : Fin d → (V ≃ V) := fun k =>
    { toFun := f k
      invFun := f k
      left_inv := hfinv k
      right_inv := hfinv k }
  refine ⟨inv, hfinv, ?_, ?_, ?_, ?_⟩
  · intro k v
    by_cases h0 : col v = 0
    · change G.Adj v (f k v)
      simp only [f, h0, dif_pos]
      exact hτR k ⟨v, h0⟩
    · change G.Adj v (f k v)
      simp only [f, h0, dif_neg, not_false_eq_true]
      have h := hτR k ((τ k).symm ⟨v, fin2_eq_one_of_ne_zero h0⟩)
      have h' : G.Adj ((τ k).symm ⟨v, fin2_eq_one_of_ne_zero h0⟩).1 v := by simpa [R] using h
      exact h'.symm
  · intro k v
    by_cases h0 : col v = 0
    · change col (f k v) ≠ col v
      simp only [f, h0, dif_pos]
      rw [(τ k ⟨v, h0⟩).2]; decide
    · change col (f k v) ≠ col v
      simp only [f, h0, dif_neg, not_false_eq_true]
      rw [((τ k).symm ⟨v, fin2_eq_one_of_ne_zero h0⟩).2, fin2_eq_one_of_ne_zero h0]; decide
  · intro k₁ k₂ v heq
    by_cases h0 : col v = 0
    · change f k₁ v = f k₂ v at heq
      simp only [f, h0, dif_pos] at heq
      have heq' : τ k₁ ⟨v, h0⟩ = τ k₂ ⟨v, h0⟩ := Subtype.ext heq
      exact hτinj k₁ k₂ ⟨v, h0⟩ heq'
    · have h1 : col v = 1 := fin2_eq_one_of_ne_zero h0
      change f k₁ v = f k₂ v at heq
      simp only [f, h0, dif_neg, not_false_eq_true] at heq
      set a := (τ k₁).symm ⟨v, h1⟩
      have ha2 : (τ k₂).symm ⟨v, h1⟩ = a := Subtype.ext heq.symm
      have hval1 : τ k₁ a = ⟨v, h1⟩ := Equiv.apply_symm_apply _ _
      have hval2 : τ k₂ a = ⟨v, h1⟩ := by rw [← ha2, Equiv.apply_symm_apply]
      exact hτinj k₁ k₂ a (hval1.trans hval2.symm)
  · intro u v huv
    by_cases h0 : col u = 0
    · have hv1 : col v = 1 := by
        have hne : col u ≠ col v := col.valid huv
        rw [h0] at hne
        exact fin2_eq_one_of_ne_zero (Ne.symm hne)
      obtain ⟨k, hk⟩ := hτcov ⟨u, h0⟩ ⟨v, hv1⟩ huv
      refine ⟨k, ?_⟩
      change f k u = v
      simp only [f, h0, dif_pos, hk]
    · have hu1 : col u = 1 := fin2_eq_one_of_ne_zero h0
      have hv0 : col v = 0 := by
        have hne : col u ≠ col v := col.valid huv
        rw [hu1] at hne
        exact fin2_eq_zero_of_ne_one (Ne.symm hne)
      obtain ⟨k, hk⟩ := hτcov ⟨v, hv0⟩ ⟨u, hu1⟩ huv.symm
      refine ⟨k, ?_⟩
      change f k u = v
      simp only [f, h0, dif_neg, not_false_eq_true]
      have hsymm : (τ k).symm ⟨u, hu1⟩ = ⟨v, hv0⟩ := by
        rw [← hk, Equiv.symm_apply_apply]
      simpa using congrArg Subtype.val hsymm

-- End of the factorization lemmas.

theorem decompose (T : SimpleGraph (Fin 5)) (ht : T.IsTree) (hd : ∃ u v, T.dist u v = 4)
    [Finite V] (χ : G.Coloring Bit) (hr : ∀ v, (G.neighborSet v).ncard = 8) :
    HasTDecomposition T G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨σ,hrv,had,hflip,hdis,hcov⟩ := bipartite_regular_involutions G χ 8 hr
  let p : Tag ≃ Fin 8 := Fintype.equivFinOfCardEq (by decide)
  let F : Paint G χ :=
    { act := fun t => σ (p t)
      rev := fun t => hrv (p t)
      adj := fun t => had (p t)
      flip := fun t => hflip (p t)
      distinct := fun v _ _ e => p.injective (hdis _ _ v e)
      cover := by
        intro v w h
        obtain ⟨k,hk⟩ := hcov v w h
        exact ⟨p.symm k, by rw [p.apply_symm_apply]; exact hk⟩ }
  obtain ⟨π,good⟩ := F.arrange
  refine from_copies T ht hd (F.copy π) (F.copy_inj π good) ?_ (F.cover_once π)
  intro a r
  rw [F.edge_eq]
  exact F.adj _ _

end FourEdgePaths

theorem OMA.solution : OMA.R_graham_haggkvist_conjecture_R1_H1_R1.H1 := by
  rintro T ht hd V _ G _ ⟨χ⟩ hr _
  exact FourEdgePaths.decompose T ht hd χ hr


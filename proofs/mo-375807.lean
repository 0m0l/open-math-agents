import OMAStatements.S_mo_375807
import Mathlib

/-! Alternating boundary exchanges on non-reduced plabic graphs. Credit: @seionwon. -/

open Finset
namespace OMA.S_mo_375807

open Matching

namespace Proof
variable {W B : Type*} [Fintype W] [Fintype B] [DecidableEq B]
    {E : W → B → Prop} {core : Finset B}

omit [Fintype B] [DecidableEq B] in
private theorem mem_occupied (M : Matching E core) (b : B) :
    b ∈ M.occupied ↔ ∃ w, M.pos w = b := by
  simp [Matching.occupied]

omit [Fintype B] in
private theorem exchange (M : Matching E core) {u v : B} (hp : M.pivot u v) :
    ∃ N : Matching E core, N.occupied = insert v (M.occupied.erase u) := by
  classical
  obtain ⟨hu, hremove, hv, path⟩ := hp
  let allowed := insert v (M.occupied.erase u)
  let options (w : W) := allowed.filter (E w)
  have hall (A : Finset W) : A.card ≤ (A.biUnion options).card := by
    let U := A.map M.pos
    let D := A.biUnion options
    have size : U.card = A.card := card_map _
    have included : U.erase u ⊆ D := by
      intro x hx
      obtain ⟨hxu,hx⟩ := mem_erase.mp hx
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hx
      have hm := (mem_occupied M (M.pos w)).mpr ⟨w,rfl⟩
      exact mem_biUnion.mpr ⟨w,hw,mem_filter.mpr
        ⟨mem_insert_of_mem (mem_erase.mpr ⟨hxu,hm⟩),M.edge w⟩⟩
    by_contra! small
    by_cases uU : u ∈ U
    · have hcard := card_erase_of_mem uU
      have same : U.erase u = D := eq_of_subset_of_card_le included (by
        change D.card < A.card at small
        omega)
      have invariant (b : B) (p : M.path u b) : b ∈ M.occupied ∨ b=v → b ∈ U := by
        induction p with
        | refl => exact fun _ => uU
        | @tail a b old edge ih =>
          obtain ⟨w,rfl,hab⟩ := edge
          intro hb
          by_cases bu : b=u
          · simpa [bu] using uU
          have hprev := ih (Or.inl ((mem_occupied M _).mpr ⟨w,rfl⟩))
          obtain ⟨w',hw',eq⟩ := mem_map.mp hprev
          have hw : w ∈ A := by simpa [M.pos.injective eq] using hw'
          have permitted : b ∈ allowed := by
            rcases hb with hb|rfl
            · exact mem_insert_of_mem (mem_erase.mpr ⟨bu,hb⟩)
            · exact mem_insert_self _ _
          have hD : b ∈ D := mem_biUnion.mpr ⟨w,hw,mem_filter.mpr ⟨permitted,hab⟩⟩
          exact (mem_erase.mp (same.symm ▸ hD)).2
      obtain ⟨w,_,h⟩ := mem_map.mp (invariant v path (Or.inr rfl))
      exact hv ((mem_occupied M v).mpr ⟨w,h⟩)
    · rw [erase_eq_of_notMem uU] at included
      have le := card_le_card included
      change D.card < A.card at small
      omega
  obtain ⟨f,hf,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' options).mp hall
  let g : W ↪ B := ⟨f,hf⟩
  have full : univ.map g = allowed := by
    apply eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨w,_,rfl⟩ := mem_map.mp hb
      exact (mem_filter.mp (hm w)).1
    · have hv' : v ∉ M.occupied.erase u := fun h => hv (mem_erase.mp h).2
      simp only [allowed, card_insert_of_notMem hv',card_erase_of_mem hu,card_map]
      have hn : 0 < M.occupied.card := card_pos.mpr ⟨u,hu⟩
      have he : M.occupied.card=univ.card (α:=W) := card_map _
      omega
  let N : Matching E core := {
    pos := g
    edge := fun w => (mem_filter.mp (hm w)).2
    covers := by
      rw [full]
      intro b hb
      exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => hremove (e ▸ hb), M.covers hb⟩) }
  exact ⟨N,full⟩


omit [Fintype B] [DecidableEq B] in
private theorem card_equal (M N : Matching E core) : M.occupied.card = N.occupied.card := by
  simp [Matching.occupied]

omit [Fintype B] in
private theorem gain {C T : Finset B} {u v : B} (hu : u ∉ T) (hv : v ∈ T) (hnew : v ∉ C) :
    ((insert v (C.erase u)) ∩ T).card = (C ∩ T).card+1 := by
  have e : insert v (C.erase u) ∩ T = insert v (C ∩ T) := by
    ext b
    simp only [mem_inter,mem_insert,mem_erase]
    grind
  rw [e,card_insert_of_notMem (fun h => hnew (mem_inter.mp h).1)]

private theorem local_iff (M : Matching E core) (T : Finset B) (hc : core ⊆ T) :
    M.locallyMaximal T ↔ M.maximizes T := by
  classical
  constructor
  · intro localOptimal N
    let C := M.occupied
    let D := N.occupied
    let reachable (b : B) := ∃ u ∈ C, u ∉ T ∧ M.path u b
    let R := univ.filter reachable
    have reach {b : B} : b ∈ R ↔ reachable b := by simp [R]
    have closed {a b : B} (ha : a ∈ R) (edge : M.step a b) : b ∈ R := by
      obtain ⟨u,hu,hT,hp⟩ := reach.mp ha
      exact reach.mpr ⟨u,hu,hT,hp.tail edge⟩
    have avoid {b : B} (hb : b ∈ R) (ht : b ∈ T) : b ∈ C := by
      by_contra outside
      obtain ⟨u,hu,hT,hp⟩ := reach.mp hb
      exact localOptimal u hT b ht ⟨hu,fun h => hT (hc h),outside,hp⟩
    have roots {a : B} (ha : a ∈ C) (ht : a ∉ T) : a ∈ R :=
      reach.mpr ⟨a,ha,ht,.refl⟩
    let A : Finset W := univ.filter fun w => M.pos w ∈ R
    have fromA : A.map M.pos = C ∩ R := by
      ext b
      simp only [A,mem_map,mem_filter,mem_univ,true_and,mem_inter,C,mem_occupied]
      constructor
      · rintro ⟨w,hw,rfl⟩; exact ⟨⟨w,rfl⟩,hw⟩
      · rintro ⟨⟨w,rfl⟩,hw⟩; exact ⟨w,hw,rfl⟩
    have intoD : A.map N.pos ⊆ D ∩ R := by
      intro b hb
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hb
      exact mem_inter.mpr ⟨(mem_occupied N _).mpr ⟨w,rfl⟩,
        closed (mem_filter.mp hw).2 ⟨w,rfl,N.edge w⟩⟩
    have flow : (C ∩ R).card ≤ (D ∩ R).card := by
      rw [←fromA,card_map]
      simpa only [card_map] using card_le_card intoD
    have cut : (D ∩ R) ∩ T ⊆ (C ∩ R) ∩ T := by
      intro b h
      obtain ⟨h',ht⟩ := mem_inter.mp h
      have hr := (mem_inter.mp h').2
      exact mem_inter.mpr ⟨mem_inter.mpr ⟨avoid hr ht,hr⟩,ht⟩
    have cr : (C ∩ R) \ T = C \ T := by
      ext b
      simp only [mem_sdiff,mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,roots h.1 h.2⟩,h.2⟩⟩
    have dr : (D ∩ R) \ T ⊆ D \ T := by
      intro b h
      obtain ⟨h',ht⟩ := mem_sdiff.mp h
      exact mem_sdiff.mpr ⟨(mem_inter.mp h').1,ht⟩
    have a := card_sdiff_add_card_inter (C ∩ R) T
    have b := card_sdiff_add_card_inter (D ∩ R) T
    rw [cr] at a
    have c := card_le_card cut
    have d := card_le_card dr
    have e := card_sdiff_add_card_inter C T
    have f := card_sdiff_add_card_inter D T
    have eqsize : C.card = D.card := card_equal M N
    change (D ∩ T).card ≤ (C ∩ T).card
    omega
  · intro optimal u hu v hv pivot
    obtain ⟨N,eq⟩ := exchange M pivot
    have h := optimal N
    rw [eq,gain hu hv pivot.2.2.1] at h
    omega

omit [Fintype B] in
private theorem weight_decreases (C : Finset B) (w : B → ℕ) {u v : B}
    (hu : u ∈ C) (hv : v ∉ C) (hlt : w v < w u) :
    (∑ b ∈ insert v (C.erase u), w b) < ∑ b ∈ C, w b := by
  have h := sum_erase_add C w hu
  rw [sum_insert (fun h => hv (mem_erase.mp h).2)]
  omega

private theorem first_matching (seed : Matching E core) (u : B) (rank : B → ℕ) :
    ∃ M : Matching E core, ∀ t, M.locallyMaximal (insert u (sweepPrefix core u rank t)) := by
  classical
  let w (b : B) : ℕ := if b ∈ core ∨ b=u then 0 else rank b+1
  let cost (N : Matching E core) := ∑ b ∈ N.occupied, w b
  have possible : ∃ z : ℕ, ∃ N : Matching E core, cost N=z := ⟨_,seed,rfl⟩
  obtain ⟨M,eq⟩ := Nat.find_spec possible
  refine ⟨M,?_⟩
  intro t a ha b hb p
  let S := sweepPrefix core u rank t
  have coreS : core ⊆ S := subset_union_left
  have xa : a ≠ u := fun e => ha (e ▸ mem_insert_self _ _)
  have aout : a ∉ S := fun h => ha (mem_insert_of_mem h)
  have anc : a ∉ core := fun h => aout (coreS h)
  have tlt : t ≤ rank a := by
    by_contra! bad
    exact aout (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,xa,bad⟩))
  have wa : w a = rank a+1 := if_neg (not_or.mpr ⟨anc,xa⟩)
  have wb : w b < w a := by
    rw [wa]
    by_cases e : b ∈ core ∨ b=u
    · simp [w,e]
    · obtain ⟨bc,bu⟩ := not_or.mp e
      have inS : b ∈ S := (mem_insert.mp hb).resolve_left bu
      have bb := (mem_filter.mp ((mem_union.mp inS).resolve_left bc)).2.2
      simp only [w,if_neg e]
      omega
  obtain ⟨N,hN⟩ := exchange M p
  have comp : cost N < cost M := by
    dsimp only [cost]
    rw [hN]
    exact weight_decreases _ _ p.1 p.2.2.1 wb
  have minimal := Nat.find_min' possible (show ∃ A : Matching E core, cost A=cost N from ⟨N,rfl⟩)
  omega

private theorem no_exit (M : Matching E core) (T : Finset B) (u : B)
    (hT : core ⊆ T) (old : M.locallyMaximal (insert u T))
    (none : ∀ v ∈ T, ¬ M.pivot u v) : M.maximizes T := by
  apply (local_iff M T hT).mp
  intro x hx v hv p
  by_cases e : x=u
  · exact none v hv (e ▸ p)
  · exact old x (fun h => (mem_insert.mp h).elim e hx) v (mem_insert_of_mem hv) p

omit [Fintype B] in
private theorem one_more (M : Matching E core) {u : B} {T : Finset B}
    (old : M.maximizes (insert u T)) (N : Matching E core) :
    (N.occupied ∩ T).card ≤ (M.occupied ∩ T).card+1 := by
  have a : N.occupied ∩ T ⊆ N.occupied ∩ insert u T := by
    intro b h
    exact mem_inter.mpr ⟨(mem_inter.mp h).1,mem_insert_of_mem (mem_inter.mp h).2⟩
  have b : M.occupied ∩ insert u T ⊆ insert u (M.occupied ∩ T) := by
    intro x h
    rcases mem_insert.mp (mem_inter.mp h).2 with rfl|ht
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_inter.mpr ⟨(mem_inter.mp h).1,ht⟩)
  exact (card_le_card a).trans ((old N).trans ((card_le_card b).trans (card_insert_le _ _)))

private theorem sweep (M : Matching E core) {u : B} (hu : u ∉ core) (rank : B → ℕ)
    (old : ∀ t, M.locallyMaximal (insert u (sweepPrefix core u rank t))) :
    ∃ N : Matching E core, M.sweepStep u rank N.occupied ∧
      ∀ t, N.maximizes (sweepPrefix core u rank t) := by
  classical
  let exits := univ.filter (M.pivot u)
  have mem_exit (b : B) : b ∈ exits ↔ M.pivot u b := by simp [exits]
  by_cases ex : exits.Nonempty
  · obtain ⟨v,hv,first⟩ := exists_min_image exits rank ex
    have p := (mem_exit v).mp hv
    have minimal {b : B} (pb : M.pivot u b) := first b ((mem_exit b).mpr pb)
    obtain ⟨N,e⟩ := exchange M p
    refine ⟨N,Or.inr ⟨v,p,fun _ pb => minimal pb,e⟩,?_⟩
    intro t
    let T := sweepPrefix core u rank t
    have hc : core ⊆ T := subset_union_left
    have outside : u ∉ T := by simp [T,sweepPrefix,hu]
    by_cases entry : v ∈ T
    · intro L
      rw [e,gain outside entry p.2.2.1]
      exact one_more M ((local_iff M _ (fun _ h => mem_insert_of_mem (hc h))).mp (old t)) L
    · have none (b : B) (hb : b ∈ T) (pivot : M.pivot u b) : False := by
        have bc : b ∉ core := fun h => pivot.2.2.1 (M.covers h)
        have br := (mem_filter.mp ((mem_union.mp hb).resolve_left bc)).2.2
        have vr := minimal pivot
        have vu : v ≠ u := fun eq => p.2.2.1 (eq ▸ p.1)
        exact entry (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,vu,by omega⟩))
      have aux : N.occupied ∩ T = M.occupied ∩ T := by
        rw [e]
        ext b
        simp only [mem_inter,mem_insert,mem_erase]
        grind
      intro L
      change (L.occupied ∩ T).card ≤ (N.occupied ∩ T).card
      rw [aux]
      exact no_exit M T u hc (old t) none L
  · have none (v : B) : ¬M.pivot u v := fun h => ex ⟨v,(mem_exit v).mpr h⟩
    refine ⟨M,Or.inl ⟨none,rfl⟩,fun t => ?_⟩
    exact no_exit M _ u subset_union_left (old t) (fun v _ => none v)

private theorem same_optimum {u : B} {rank : B → ℕ} (inj : Function.Injective rank)
    (M N : Matching E core)
    (hm : ∀ t, M.maximizes (sweepPrefix core u rank t))
    (hn : ∀ t, N.maximizes (sweepPrefix core u rank t)) : M.occupied=N.occupied := by
  classical
  let P := sweepPrefix core u rank
  have score (t : ℕ) : (M.occupied ∩ P t).card = (N.occupied ∩ P t).card :=
    le_antisymm (hn t M) (hm t N)
  have other (b : B) (bu : b≠u) : b∈M.occupied ↔ b∈N.occupied := by
    by_cases bc : b ∈ core
    · exact iff_of_true (M.covers bc) (N.covers bc)
    have outside : b ∉ P (rank b) := by simp [P,sweepPrefix,bc]
    have step : P (rank b+1) = insert b (P (rank b)) := by
      ext x
      simp only [P,sweepPrefix,mem_union,mem_filter,mem_univ,true_and,mem_insert]
      have unique : rank x = rank b → x=b := fun e => inj e
      grind
    have a := score (rank b+1)
    have c := score (rank b)
    rw [step] at a
    by_cases bm : b ∈ M.occupied <;> by_cases bn : b ∈ N.occupied
    · exact iff_of_true bm bn
    · rw [inter_insert_of_mem bm,inter_insert_of_notMem bn,
          card_insert_of_notMem (fun h => outside (mem_inter.mp h).2)] at a
      omega
    · rw [inter_insert_of_notMem bm,inter_insert_of_mem bn,
          card_insert_of_notMem (fun h => outside (mem_inter.mp h).2)] at a
      omega
    · exact iff_of_false bm bn
  by_cases hm' : u ∈ M.occupied
  · symm
    apply eq_of_subset_of_card_le _ (card_equal M N).le
    intro b hb
    by_cases bu : b=u
    · simpa [bu] using hm'
    · exact (other b bu).mpr hb
  · apply eq_of_subset_of_card_le _ (card_equal N M).le
    intro b hb
    exact (other b (fun e => hm' (e ▸ hb))).mp hb

omit [Fintype B] in
private theorem arrows (M N : Matching E core) {u : B} {rank : B → ℕ}
    (inj : Function.Injective rank) (h : M.sweepStep u rank N.occupied) :
    (∃! a, M.pathArrow u rank a) ∧
      ∀ a, M.pathArrow u rank a ↔ M.necklaceArrow N u a := by
  classical
  rcases h with ⟨none,eq⟩|⟨v,p,first,eq⟩
  · have noMove (v : B) (hv : v ∉ M.occupied) :
        N.occupied ≠ insert v (M.occupied.erase u) := by
      intro e
      exact hv (eq ▸ (e ▸ mem_insert_self _ _))
    constructor
    · by_cases hu : u ∈ M.occupied
      · refine ⟨.white,⟨hu,none⟩,?_⟩
        intro a h
        cases a with
        | black => exact (h hu).elim
        | white => rfl
        | toVertex b => exact (none b h.1).elim
      · refine ⟨.black,hu,?_⟩
        intro a h
        cases a with
        | black => rfl
        | white => exact (hu h.1).elim
        | toVertex b => exact (none b h.1).elim
    · intro a
      cases a with
      | black => simp [pathArrow,necklaceArrow,eq]
      | white => simp [pathArrow,necklaceArrow,eq,none]
      | toVertex b =>
        exact iff_of_false (fun h => none b h.1) (fun h => noMove b h.2.1 h.2.2)
  · have present : v ∈ N.occupied := eq ▸ mem_insert_self _ _
    have diff : N.occupied ≠ M.occupied := fun e => p.2.2.1 (e ▸ present)
    have uniquely {b : B} (q : M.pathArrow u rank (.toVertex b)) : b=v :=
      inj (le_antisymm (q.2 v p) (first b q.1))
    refine ⟨⟨.toVertex v,⟨p,first⟩,?_⟩,?_⟩
    · intro a h
      cases a with
      | black => exact (h p.1).elim
      | white => exact (h.2 v p).elim
      | toVertex b => exact congrArg BoundaryArrow.toVertex (uniquely h)
    · intro a
      cases a with
      | black => exact iff_of_false (fun h => h p.1) (fun h => diff h.2)
      | white => exact iff_of_false (fun h => h.2 v p) (fun h => diff h.2)
      | toVertex b =>
        constructor
        · intro h
          rw [uniquely h]
          exact ⟨p.1,p.2.2.1,eq⟩
        · intro h
          have ins : b ∈ N.occupied := h.2.2 ▸ mem_insert_self _ _
          rcases mem_insert.mp (eq ▸ ins) with bv|bc
          · rw [bv]; exact ⟨p,first⟩
          · exact (h.2.1 (mem_erase.mp bc).2).elim

private theorem disk_inj {n m : ℕ} (i : Fin n) : Function.Injective (diskRank (m:=m) i) := by
  rintro (a|a) (b|b) e
  all_goals simp only [diskRank] at e
  · congr 1
    apply Fin.ext
    split_ifs at e <;> omega
  · split_ifs at e <;> omega
  · split_ifs at e <;> omega
  · congr 1
    apply Fin.ext
    omega

end Proof
end OMA.S_mo_375807

open OMA.S_mo_375807 OMA.S_mo_375807.Proof OMA.S_mo_375807.Matching

theorem OMA.solution : type_of% @OMA.S_mo_375807.main := by
  intro m n k i E seed
  let u : Fin n ⊕ Fin m := Sum.inl i
  let rank := diskRank (m:=m) i
  let P := Matching.sweepPrefix (interior n m) u rank
  have hcore : u ∉ interior n m := by simp [u,OMA.S_mo_375807.interior]
  refine ⟨first_matching seed u rank,fun M t => local_iff M _ ?_,?_⟩
  · exact fun b hb => mem_insert_of_mem (mem_union_left _ hb)
  · intro M hM
    obtain ⟨N,hstep,hN⟩ := sweep M hcore rank hM
    refine ⟨⟨N,hstep,hN⟩,?_⟩
    intro L hL
    have eq := same_optimum (disk_inj i) L N hL hN
    have hstep' : M.sweepStep u rank L.occupied := eq ▸ hstep
    exact arrows M L (disk_inj i) hstep'

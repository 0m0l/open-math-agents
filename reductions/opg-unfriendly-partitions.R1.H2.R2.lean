import OMAReductions.R_opg_unfriendly_partitions_R1
import Mathlib
/-! Prescribed colors and compactness for unfriendly partitions. The ordered-edge
flip count and the closedness calculation adapt @jjbaloo2023's merged
opg-unfriendly-partitions.R1.H2.R1 and its cited finite-edge proof #78242.
New here: minimization with prescribed colors and a global extension that
preserves them at arbitrary vertices. Credit: @ordinarybob. -/
open scoped Topology
namespace OMA.UnfriendlyBoundary

theorem finite_edge_fixed (V : Type)
    (G : SimpleGraph V) (hE : G.edgeSet.Finite) (F : Set V) (seed : V → Bool) :
    ∃ c : V → Bool, Set.EqOn c seed F ∧ ∀ v ∉ F, (Cardinal.mk {z : V // G.Adj v z ∧ c z=c v} ≤ Cardinal.mk {z : V // G.Adj v z ∧ c z ≠ c v}) := by
  classical
  have hS : {x : V | ∃ e ∈ G.edgeSet, x ∈ e}.Finite := by
    have h : {x : V | ∃ e ∈ G.edgeSet, x ∈ e} = ⋃ e ∈ G.edgeSet, {x | x ∈ e} := by
      ext x
      simp
    rw [h]
    refine hE.biUnion fun e _ => ?_
    induction e using Sym2.ind with
    | h a b => exact (Set.toFinite ({a, b} : Set V)).subset (fun x hx => by simpa [Sym2.mem_iff] using hx)
  have hP : {p : V × V | G.Adj p.1 p.2}.Finite := by
    refine (hS.prod hS).subset ?_
    rintro ⟨a, b⟩ hab
    exact ⟨⟨s(a, b), hab, Sym2.mem_mk_left a b⟩, ⟨s(a, b), hab, Sym2.mem_mk_right a b⟩⟩
  set P : Finset (V × V) := hP.toFinset with hPdef
  have hmemP : ∀ p : V × V, p ∈ P ↔ G.Adj p.1 p.2 := fun p => by simp [P]
  let ind : (V → Bool) → V × V → ℕ := fun c p => if c p.1 = c p.2 then 1 else 0
  let mono : (V → Bool) → ℕ := fun c => ∑ p ∈ P, ind c p
  have hex : ∃ k : ℕ, ∃ c : V → Bool, Set.EqOn c seed F ∧ mono c = k := ⟨_,seed,fun _ _ => rfl,rfl⟩
  obtain ⟨c,fixes,hc⟩ := Nat.find_spec hex
  have hmin : ∀ c', Set.EqOn c' seed F → mono c ≤ mono c' :=
    fun c' hf => hc ▸ Nat.find_min' hex ⟨c',hf,rfl⟩
  refine ⟨c,fixes,fun v vfree => ?_⟩
  set Nv : Finset V := (P.filter (fun p => p.1 = v)).image Prod.snd with hNvdef
  have hNv : ∀ w, w ∈ Nv ↔ G.Adj v w := by
    intro w
    simp only [Nv, Finset.mem_image, Finset.mem_filter, hmemP, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨hab, rfl⟩, rfl⟩
      exact hab
    · intro h
      exact ⟨v, w, ⟨h, rfl⟩, rfl⟩
  have e1 : Cardinal.mk {w // G.Adj v w ∧ c w = c v} = ((Nv.filter (fun w => c w = c v)).card : Cardinal) := by
    rw [← Cardinal.mk_coe_finset]
    exact Cardinal.mk_congr (Equiv.subtypeEquivRight (fun w => by simp [Finset.mem_filter, hNv]))
  have e2 : Cardinal.mk {w // G.Adj v w ∧ c w ≠ c v} = ((Nv.filter (fun w => c w ≠ c v)).card : Cardinal) := by
    rw [← Cardinal.mk_coe_finset]
    exact Cardinal.mk_congr (Equiv.subtypeEquivRight (fun w => by simp [Finset.mem_filter, hNv]))
  rw [e1, e2]
  have hle : (Nv.filter (fun w => c w = c v)).card ≤ (Nv.filter (fun w => c w ≠ c v)).card := by
    by_contra hlt
    push Not at hlt
    let c' : V → Bool := Function.update c v (!c v)
    let g : V → ℤ := fun w => (if c w ≠ c v then 1 else 0) - (if c w = c v then 1 else 0)
    have hgsum : ∑ w ∈ Nv, g w =
        ((Nv.filter (fun w => c w ≠ c v)).card : ℤ) - (Nv.filter (fun w => c w = c v)).card := by
      simp only [g, Finset.sum_sub_distrib, Finset.sum_boole]
    have hdiff : ∀ p ∈ P, ((ind c' p : ℕ) : ℤ) - ind c p =
        (if p.1 = v then g p.2 else 0) + (if p.2 = v then g p.1 else 0) := by
      rintro ⟨a, b⟩ hp
      have hab : G.Adj a b := (hmemP _).1 hp
      have hne : a ≠ b := G.ne_of_adj hab
      simp only [ind, c', g, Function.update_apply]
      by_cases ha : a = v
      · subst ha
        have hb : b ≠ a := hne.symm
        simp only [hb, if_true, if_false]
        cases c a <;> cases c b <;> simp
      · by_cases hb : b = v
        · subst hb
          simp only [ha, if_true, if_false]
          cases c a <;> cases c b <;> simp
        · simp [ha, hb]
    have hsum1 : ∑ p ∈ P, (if p.1 = v then g p.2 else 0) = ∑ w ∈ Nv, g w := by
      rw [← Finset.sum_filter, hNvdef, Finset.sum_image]
      rintro ⟨a, b⟩ ha ⟨a', b'⟩ ha' h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha ha'
      simp only at h
      rw [ha.2, ha'.2, h]
    have hsum2 : ∑ p ∈ P, (if p.2 = v then g p.1 else 0) = ∑ w ∈ Nv, g w := by
      rw [← Finset.sum_filter]
      have himg : Nv = (P.filter (fun p => p.2 = v)).image Prod.fst := by
        ext w
        rw [hNv]
        simp only [Finset.mem_image, Finset.mem_filter, hmemP, Prod.exists]
        constructor
        · intro h
          exact ⟨w, v, ⟨h.symm, rfl⟩, rfl⟩
        · rintro ⟨a, b, ⟨hab, rfl⟩, rfl⟩
          exact hab.symm
      rw [himg, Finset.sum_image]
      rintro ⟨a, b⟩ ha ⟨a', b'⟩ ha' h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha ha'
      simp only at h
      rw [ha.2, ha'.2, h]
    have key : ((mono c' : ℕ) : ℤ) - mono c = 2 * ∑ w ∈ Nv, g w := by
      simp only [mono]
      push_cast
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hdiff, Finset.sum_add_distrib, hsum1, hsum2]
      ring
    have fixes' : Set.EqOn c' seed F := by
      intro w hw
      have neq : w ≠ v := by rintro rfl; exact vfree hw
      simpa [c',Function.update_of_ne neq] using fixes hw
    have := hmin c' fixes'
    rw [hgsum] at key
    omega
  exact_mod_cast hle

theorem comparison_congr {V : Type*} (G : SimpleGraph V) (v : V) (c d : V → Bool)
    (hv : c v = d v) (hN : ∀ w, G.Adj v w → c w = d w) :
    (Cardinal.mk {w : V // G.Adj v w ∧ c w = c v} ≤
      Cardinal.mk {w : V // G.Adj v w ∧ c w ≠ c v}) ↔
    (Cardinal.mk {w : V // G.Adj v w ∧ d w = d v} ≤
      Cardinal.mk {w : V // G.Adj v w ∧ d w ≠ d v}) := by
  have hp : (fun w => G.Adj v w ∧ c w = c v) = (fun w => G.Adj v w ∧ d w = d v) := by
    funext w
    apply propext
    apply and_congr_right
    intro hw
    rw [hN w hw, hv]
  have hn : (fun w => G.Adj v w ∧ c w ≠ c v) = (fun w => G.Adj v w ∧ d w ≠ d v) := by
    funext w
    apply propext
    apply and_congr_right
    intro hw
    rw [hN w hw, hv]
  have he1 := congrArg (fun p : V → Prop => Cardinal.mk {w : V // p w}) hp
  have he2 := congrArg (fun p : V → Prop => Cardinal.mk {w : V // p w}) hn
  rw [he1, he2]

theorem closed_happy {V : Type} (G : SimpleGraph V) (v : V) (hfin : (G.neighborSet v).Finite) :
    IsClosed {c : V → Bool | (Cardinal.mk {z : V // G.Adj v z ∧ c z=c v} ≤ Cardinal.mk {z : V // G.Adj v z ∧ c z ≠ c v})} := by
    classical
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro c hc
    let N := insert v hfin.toFinset
    have hevent : ∀ᶠ d : V → Bool in 𝓝 c, ∀ w ∈ N, d w = c w := by
      apply (Filter.eventually_all_finset N).mpr
      intro w _
      have ho : IsOpen {d : V → Bool | d w ∈ ({c w} : Set Bool)} :=
        IsOpen.preimage (continuous_apply w) (isOpen_discrete _)
      have hm := ho.mem_nhds (show c w ∈ ({c w} : Set Bool) from rfl)
      change {d : V → Bool | d w = c w} ∈ 𝓝 c
      simpa only [Set.mem_singleton_iff] using hm
    filter_upwards [hevent] with d hd
    have hv : d v = c v := hd v (Finset.mem_insert_self _ _)
    have hN : ∀ w, G.Adj v w → d w = c w := by
      intro w hw
      apply hd w
      exact Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr (by simpa using hw))
    exact fun hh => hc ((comparison_congr G v d c hv hN).mp hh)


theorem extend_fixed (V : Type)
    (G : SimpleGraph V) (F : Set V) (seed : V → Bool)
    (deg : ∀ v ∉ F, (G.neighborSet v).Finite) :
    ∃ c : V → Bool, Set.EqOn c seed F ∧ ∀ v ∉ F, (Cardinal.mk {z : V // G.Adj v z ∧ c z=c v} ≤ Cardinal.mk {z : V // G.Adj v z ∧ c z ≠ c v}) := by
  classical
  let K (v : V) : Set (V → Bool) := if v ∈ F then {c | c v=seed v} else {c | (Cardinal.mk {z : V // G.Adj v z ∧ c z=c v} ≤ Cardinal.mk {z : V // G.Adj v z ∧ c z ≠ c v})}
  have closed (v : V) : IsClosed (K v) := by
    by_cases fix : v ∈ F
    · rw [show K v = {c | c v=seed v} by simp [K,fix]]
      exact isClosed_eq (continuous_apply v) continuous_const
    · simpa [K,fix] using closed_happy G v (deg v fix)
  let N (v : V) : Finset V := if h : v ∈ F then ∅ else (deg v h).toFinset
  have nmem (v w : V) (hv : v ∉ F) (hw : G.Adj v w) : w ∈ N v := by
    simp [N,hv,hw]
  have finite (S : Finset V) : (⋂ v ∈ S, K v).Nonempty := by
    let T := S ∪ S.biUnion N
    let H : SimpleGraph V :=
      { Adj := fun a b => G.Adj a b ∧ a ∈ T ∧ b ∈ T
        symm := ⟨by rintro a b ⟨hab, ha, hb⟩; exact ⟨hab.symm, hb, ha⟩⟩
        loopless := ⟨by intro a ha; exact (G.ne_of_adj ha.1) rfl⟩ }
    let edge : T × T → Sym2 V := fun p => s((p.1 : V), (p.2 : V))
    have hE : H.edgeSet.Finite := by
      apply (Set.finite_range edge).subset
      intro e he
      induction e using Sym2.ind with
      | h a b =>
        change G.Adj a b ∧ a ∈ T ∧ b ∈ T at he
        exact ⟨(⟨a, he.2.1⟩, ⟨b, he.2.2⟩), rfl⟩
    obtain ⟨c,fixes,happy⟩ := finite_edge_fixed V H hE F seed
    refine ⟨c,Set.mem_iInter₂.mpr fun v hv => ?_⟩
    by_cases fix : v ∈ F
    · simpa [K,fix] using fixes fix
    · have adj (w : V) : H.Adj v w ↔ G.Adj v w := by
        constructor
        · exact fun hh => hh.1
        · intro hw
          exact ⟨hw,Finset.mem_union_left _ hv,
            Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v,hv,nmem v w fix hw⟩)⟩
      simpa [K,fix,adj] using happy v fix
  obtain ⟨c,hc⟩ := CompactSpace.iInter_nonempty closed finite
  have all := Set.mem_iInter.mp hc
  exact ⟨c,fun v hv => by simpa [K,hv] using all v,
    fun v hv => by simpa [K,hv] using all v⟩
end OMA.UnfriendlyBoundary

/-! Mixed degree vertices with opposite neighbors of degree at most two. Adapted fresh choices and simultaneous splitting from @jjbaloo2023's merged R1.H2.R1. -/
namespace OMA.UnfriendlyBoundary
theorem fresh_choices {V : Type*} (S : ℕ → Set V) (hS : ∀ n, (S n).Infinite) :
    ∃ f : ℕ → V, Function.Injective f ∧ ∀ n, f n ∈ S n := by
  classical
  choose g hmem hfresh using fun n (t : Finset V) => (hS n).exists_notMem_finset t
  let picked : ℕ → Finset V := Nat.rec ∅ (fun n t => insert (g n t) t)
  let f : ℕ → V := fun n => g n (picked n)
  have hstep (n : ℕ) : picked (n + 1) = insert (f n) (picked n) := rfl
  have hmono : Monotone picked := monotone_nat_of_le_succ fun n => by
    rw [hstep]
    exact Finset.subset_insert _ _
  have hne (i j : ℕ) (hij : i < j) : f i ≠ f j := by
    intro he
    have hi : f i ∈ picked (i + 1) := by rw [hstep]; exact Finset.mem_insert_self _ _
    have hj : f i ∈ picked j := hmono (show i + 1 ≤ j from Nat.succ_le_of_lt hij) hi
    apply hfresh j (picked j)
    change f j ∈ picked j
    rwa [← he]
  refine ⟨f, ?_, fun n => hmem n (picked n)⟩
  intro i j he
  by_contra hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hne i j h he
  · exact hne j i h he.symm

theorem split_sets {V : Type*} [Countable V] [Infinite V]
    (S : V → Set V) (hG : ∀ v, (S v).Infinite) :
    ∃ c : V → Bool, ∀ v b, {w : V | w ∈ S v ∧ c w = b}.Infinite := by
  classical
  let e : ℕ ≃ V × Bool × ℕ := Classical.choice inferInstance
  obtain ⟨f, hfi, hfm⟩ := fresh_choices
    (fun n => S (e n).1) (fun n => hG (e n).1)
  let c : V → Bool := fun v => if h : ∃ n, f n = v then (e h.choose).2.1 else false
  have hc (n : ℕ) : c (f n) = (e n).2.1 := by
    have he : ∃ m, f m = f n := ⟨n, rfl⟩
    simp only [c, dif_pos he]
    rw [hfi he.choose_spec]
  refine ⟨c, fun v b => ?_⟩
  let g : ℕ → V := fun n => f (e.symm (v, b, n))
  have hinj : Function.Injective g := by
    intro i j he
    have hp := congrArg e (hfi he)
    have hp' : (v, b, i) = (v, b, j) := by simpa using hp
    exact congrArg (fun z : V × Bool × ℕ => z.2.2) hp'
  apply (Set.infinite_range_of_injective hinj).mono
  rintro w ⟨n, rfl⟩
  refine ⟨?_, ?_⟩
  · simpa only [g, e.apply_symm_apply] using hfm (e.symm (v, b, n))
  · simpa only [g, e.apply_symm_apply] using hc (e.symm (v, b, n))


theorem low_finite {V : Type} {G : SimpleGraph V} {v w : V} (low : (G.Adj v w ∧ ∀ y z : V, G.Adj w y → G.Adj w z → y ≠ v → z ≠ v → y=z)) :
    (G.neighborSet w).Finite := by
  classical
  by_cases other : ∃ z, G.Adj w z ∧ z ≠ v
  · obtain ⟨z,hz,ne⟩ := other
    apply (Set.toFinite ({v,z} : Set V)).subset
    intro y hy
    by_cases same : y=v
    · simp [same]
    · simp [low.2 y z hy hz same ne]
  · apply (Set.finite_singleton v).subset
    intro y hy
    by_contra bad
    exact other ⟨y,hy,bad⟩

theorem low_happy {V : Type} {G : SimpleGraph V} {v w : V} (low : (G.Adj v w ∧ ∀ y z : V, G.Adj w y → G.Adj w z → y ≠ v → z ≠ v → y=z))
    (c : V → Bool) (diff : c v ≠ c w) : (Cardinal.mk {z : V // G.Adj w z ∧ c z=c w} ≤ Cardinal.mk {z : V // G.Adj w z ∧ c z ≠ c w}) := by
  let f (_ : {y : V // G.Adj w y ∧ c y=c w}) : {z : V // G.Adj w z ∧ c z ≠ c w} :=
    ⟨v,low.1.symm,diff⟩
  apply Cardinal.mk_le_of_injective (f:=f)
  intro i j _
  apply Subtype.ext
  exact low.2 i j i.prop.1 j.prop.1 (fun h => diff (h ▸ i.prop.2)) (fun h => diff (h ▸ j.prop.2))

theorem injection_witnesses {V : Type} [Countable V] [Infinite V]
    (S : V → Set V) :
    ∃ f : V × ℕ → V, Function.Injective f ∧ ∀ v n, (S v).Infinite → f (v,n) ∈ S v := by
  classical
  let e : ℕ ≃ V × ℕ := Classical.choice inferInstance
  let D (i : ℕ) : Set V := if (S (e i).1).Infinite then S (e i).1 else Set.univ
  have hi (i : ℕ) : (D i).Infinite := by
    by_cases h : (S (e i).1).Infinite <;> simp [D,h,Set.infinite_univ]
  obtain ⟨f,inj,mem⟩ := fresh_choices D hi
  refine ⟨f ∘ e.symm,inj.comp e.symm.injective,?_⟩
  intro v n h
  simpa [Function.comp_def,D,h] using mem (e.symm (v,n))

theorem mixed_degree {V : Type} [Countable V] [Infinite V] (G : SimpleGraph V)
    (covered : ∀ v, (G.neighborSet v).Infinite →
      {w : V | G.Adj v w ∧ (G.neighborSet w).Infinite}.Infinite ∨
      {w : V | (G.Adj v w ∧ ∀ y z : V, G.Adj w y → G.Adj w z → y ≠ v → z ≠ v → y=z)}.Infinite) :
    ∃ c : V → Bool, ∀ v, (Cardinal.mk {z : V // G.Adj v z ∧ c z=c v} ≤ Cardinal.mk {z : V // G.Adj v z ∧ c z ≠ c v}) := by
  classical
  let I : Set V := {v | (G.neighborSet v).Infinite}
  let high (v : V) : Set V := {w | G.Adj v w ∧ w ∈ I}
  let low (v : V) : Set V := {w | (G.Adj v w ∧ ∀ y z : V, G.Adj w y → G.Adj w z → y ≠ v → z ≠ v → y=z)}
  let H (v : V) : Set V := if (high v).Infinite then high v else Set.univ
  have hH (v : V) : (H v).Infinite := by
    by_cases hv : (high v).Infinite <;> simp [H,hv,Set.infinite_univ]
  obtain ⟨b,split⟩ := split_sets H hH
  obtain ⟨f,inj,mem⟩ := injection_witnesses low
  let req (q : V × ℕ) := q.1 ∈ I ∧ (low q.1).Infinite
  let W : Set V := {w | ∃ q, req q ∧ f q=w}
  let P := I ∪ W
  let seed (w : V) : Bool := if h : w ∈ W then !(b (Classical.choose h).1) else b w
  have witness (q : V × ℕ) (rq : req q) : (G.Adj q.1 (f q) ∧ ∀ y z : V, G.Adj (f q) y → G.Adj (f q) z → y ≠ q.1 → z ≠ q.1 → y=z) :=
    mem q.1 q.2 rq.2
  have disj (w : V) (hw : w ∈ W) : w ∉ I := by
    obtain ⟨q,rq,rfl⟩ := hw
    exact fun inf => inf (low_finite (witness q rq))
  have seed_high (v : V) (hv : v ∈ I) : seed v=b v := by
    have nW : v ∉ W := fun hh => disj v hh hv
    simp [seed,nW]
  have seed_w (q : V × ℕ) (rq : req q) : seed (f q) = !(b q.1) := by
    have ww : f q ∈ W := ⟨q,rq,rfl⟩
    simp only [seed,dif_pos ww]
    rw [inj (Classical.choose_spec ww).2]
  have finite (v : V) (hv : v ∉ P) : (G.neighborSet v).Finite := by
    by_contra inf
    exact hv (Or.inl inf)
  obtain ⟨c,fixes,good⟩ := extend_fixed V G P seed finite
  have ch (v : V) (hv : v ∈ I) : c v=b v := (fixes (Or.inl hv)).trans (seed_high v hv)
  have cw (q : V × ℕ) (rq : req q) : c (f q) = !(b q.1) :=
    (fixes (Or.inr ⟨q,rq,rfl⟩)).trans (seed_w q rq)
  refine ⟨c,fun v => ?_⟩
  by_cases hv : v ∈ I
  · have inf : {w : V | G.Adj v w ∧ c w ≠ c v}.Infinite := by
      rcases covered v hv with h|h
      · have h' : (high v).Infinite := h
        have both := split v (!(b v))
        simp only [H,if_pos h'] at both
        apply both.mono
        rintro w ⟨⟨adj,iw⟩,bw⟩
        exact ⟨adj,by rw [ch w iw,ch v hv,bw]; cases b v <;> decide⟩
      · have h' : (low v).Infinite := h
        let g (n : ℕ) := f (v,n)
        have ig : Function.Injective g := fun i j eq => congrArg Prod.snd (inj eq)
        apply (Set.infinite_range_of_injective ig).mono
        rintro w ⟨n,rfl⟩
        have rq : req (v,n) := ⟨hv,h'⟩
        exact ⟨(witness (v,n) rq).1,by
          change c (f (v,n)) ≠ c v
          rw [cw (v,n) rq,ch v hv]; cases b v <;> decide⟩
    letI : Infinite {w : V // G.Adj v w ∧ c w ≠ c v} := inf.to_subtype
    exact Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_mk _)
  · by_cases vw : v ∈ W
    · obtain ⟨q,rq,rfl⟩ := vw
      apply low_happy (witness q rq) c
      rw [cw q rq,ch q.1 rq.1]
      cases b q.1 <;> decide
    · exact good v (by rintro (h|h); exact hv h; exact vw h)
end OMA.UnfriendlyBoundary


namespace OMA.R_opg_unfriendly_partitions_R1_H2_R2
open OMA.S_opg_unfriendly_partitions

/-- Only finitely many vertices have infinite degree, finitely many infinite-degree
neighbors, and finitely many neighbors of degree at most two, with at least one such vertex. -/
def H1 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.edgeSet.Infinite →
    let B := {v : V | (G.neighborSet v).Infinite ∧
      {w : V | G.Adj v w ∧ (G.neighborSet w).Infinite}.Finite ∧
      {w : V | (G.Adj v w ∧ ∀ y z : V, G.Adj w y → G.Adj w z → y ≠ v → z ≠ v → y=z)}.Finite}
    B.Nonempty → B.Finite → ∃ c : V → Bool, IsUnfriendly G c

/-- Infinitely many vertices have infinite degree but few neighbors in both usable classes. -/
def H2 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.edgeSet.Infinite →
    {v : V | (G.neighborSet v).Infinite ∧
      {w : V | G.Adj v w ∧ (G.neighborSet w).Infinite}.Finite ∧
      {w : V | (G.Adj v w ∧ ∀ y z : V, G.Adj w y → G.Adj w z → y ≠ v → z ≠ v → y=z)}.Finite}.Infinite → ∃ c : V → Bool, IsUnfriendly G c

theorem main : H1 → H2 → OMA.R_opg_unfriendly_partitions_R1.H2 := by
  intro hfin hinf V _ _ G edge
  classical
  let B := {v : V | (G.neighborSet v).Infinite ∧
      {w : V | G.Adj v w ∧ (G.neighborSet w).Infinite}.Finite ∧
      {w : V | (G.Adj v w ∧ ∀ y z : V, G.Adj w y → G.Adj w z → y ≠ v → z ≠ v → y=z)}.Finite}
  by_cases non : B.Nonempty
  · by_cases fin : B.Finite
    · exact hfin V G edge non fin
    · exact hinf V G edge fin
  · apply OMA.UnfriendlyBoundary.mixed_degree
    intro v hv
    by_contra! fail
    apply non
    exact ⟨v,hv,by simpa using fail.1,by simpa using fail.2⟩

end OMA.R_opg_unfriendly_partitions_R1_H2_R2

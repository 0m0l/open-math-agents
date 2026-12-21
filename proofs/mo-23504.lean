import OMAStatements.S_mo_23504
import Mathlib

namespace OMA.S_mo_23504

noncomputable section

open Finset
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23/reductions/Erdos1052.erdos_1052.R2.H2.R1.H2.R3.lean#L195-L216 (via LTS Wiki)
/-- Adapt the strict cardinality growth argument to the set of deleted values. -/
theorem prune_fixed {V : Type} [Fintype V] (F : CNF V) (D : Dom V) :
    prune F ((prune F)^[2 * Fintype.card V] D) =
      (prune F)^[2 * Fintype.card V] D := by
  let P := fun n : ℕ => (prune F)^[n] D
  let N := 2 * Fintype.card V
  let killed := fun n : ℕ => univ.filter fun p : V × Bool => ¬P n p.1 p.2
  have hs (n : ℕ) : P (n + 1) = prune F (P n) :=
    Function.iterate_succ_apply' (prune F) n D
  by_contra hn
  have hstrict : ∀ n ≤ N, (killed n).card < (killed (n + 1)).card := by
    intro n h
    apply card_lt_card
    refine ⟨?_,?_⟩
    · intro p hp
      simp only [killed,mem_filter,hs,mem_univ,true_and] at hp ⊢
      exact fun h' => hp h'.1
    · intro h'
      have he : prune F (P n) = P n := by
        funext v b
        apply propext
        refine ⟨fun h => h.1,?_⟩
        intro hb
        by_contra hh
        have hm : (v,b) ∈ killed (n+1) :=
          mem_filter.mpr ⟨mem_univ _, by rw [hs]; exact hh⟩
        exact (mem_filter.mp (h' hm)).2 hb
      have eq : P N = P n := by
        obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
        rw [hk, Nat.add_comm]
        exact (Function.iterate_add_apply (prune F) k n D).trans
          (Function.iterate_fixed he k)
      apply hn
      change prune F (P N) = P N
      rwa [eq]
  have hgrow : ∀ n ≤ N + 1, n ≤ (killed n).card := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro h
      have h1 := ih (by omega)
      have h2 := hstrict n (by omega)
      omega
  have hbig := hgrow (N+1) le_rfl
  have hle : (killed (N+1)).card ≤ N := by
    apply (card_le_univ _).trans
    simp [N,Nat.mul_comm]
  omega

theorem pruning (V : Type) [Fintype V] (F : CNF V) (D : Dom V) :
    let P := (prune F)^[2 * Fintype.card V] D
    prune F P = P ∧ P ≤ D ∧
      (Live F D ↔ ∀ v, ∃ b, P v b) ∧
      (Live F D → Stable F P ∧ ∀ A, Stable F A → A ≤ D → A ≤ P) := by
  intro P
  have hf : prune F P = P := prune_fixed F D
  have hd : ∀ n : ℕ, (prune F)^[n] D ≤ D := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact fun v b h => ih v b h.1
  have hmax (A : Dom V) (ha : Stable F A) (had : A ≤ D) : A ≤ P := by
    suffices ∀ n : ℕ, A ≤ (prune F)^[n] D from this _
    intro n
    induction n with
    | zero => exact had
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro v b hb
      refine ⟨ih v b hb, fun C hc => ?_⟩
      obtain ⟨p,hp,hp',he⟩ := ha.2 C hc v b hb
      exact ⟨p,hp,ih _ _ hp',he⟩
  have hstable (hne : ∀ v, ∃ b, P v b) : Stable F P := by
    refine ⟨hne, fun C hc v b hb => ?_⟩
    have hh : prune F P v b := by rwa [hf]
    exact hh.2 C hc
  have hl (h : Live F D) : ∀ v, ∃ b, P v b := by
    obtain ⟨A,hA,hD⟩ := h
    intro v
    obtain ⟨b,hb⟩ := hA.1 v
    exact ⟨b,hmax A hA hD _ _ hb⟩
  exact ⟨hf,hd _,⟨hl,fun h => ⟨P,hstable h,hd _⟩⟩,fun h => ⟨hstable (hl h),hmax⟩⟩

/-- A refutation exposes at most k distinct decision variables. Fixing
these all to singletons in a stable subdomain would leave one path alive. -/
theorem tree_labels {V : Type} {F : CNF V} {D : Dom V} {k : ℕ} (h : Tree F D k) :
    ∃ H : Finset V, H.card ≤ k ∧ ∀ A, Stable F A → A ≤ D →
      (∀ v ∈ H, ∀ a b, A v a → A v b → a = b) → False := by
  induction h with
  | conflict h =>
    exact ⟨∅, by simp, fun A hA hd _ => h ⟨A,hA,hd⟩⟩
  | @split D v l r _ _ _ ih₁ ih₂ =>
    obtain ⟨L,hL,h₁⟩ := ih₁
    obtain ⟨R,hR,h₂⟩ := ih₂
    refine ⟨insert v (L ∪ R), ?_, ?_⟩
    · exact (card_insert_le ..).trans
        (Nat.add_le_add_right ((card_union_le ..).trans (Nat.add_le_add hL hR)) 1)
    intro A hA hd hu
    obtain ⟨b,hb⟩ := hA.1 v
    have hsub : A ≤ restrict D v b := by
      intro w t ht
      refine ⟨hd w t ht, ?_⟩
      rintro rfl
      exact hu _ (mem_insert_self ..) t b ht hb
    cases b
    · exact h₁ A hA hsub (fun w hw => hu w (mem_insert_of_mem (mem_union_left _ hw)))
    · exact h₂ A hA hsub (fun w hw => hu w (mem_insert_of_mem (mem_union_right _ hw)))

theorem tree_unsat (V : Type) (F : CNF V) (k : ℕ) (h : Tree F ⊤ k) : unsat F := by
  obtain ⟨_,_,hh⟩ := tree_labels h
  rintro ⟨x,hx⟩
  apply hh (fun v b => x v = b) _ le_top (fun _ _ _ _ ha hb => ha.symm.trans hb)
  refine ⟨fun v => ⟨x v,rfl⟩, ?_⟩
  intro C hc v b hb
  obtain ⟨p,hp,he⟩ := hx C hc
  exact ⟨p,hp,he,fun h' => he.symm.trans ((congrArg x h').trans hb)⟩

namespace Lower

def aux {n : ℕ} (H : Finset (Fin n)) (s : Fin n → Prop) : Dom (Var n) :=
  fun v b => if v.2 = 4 then b = decide (s v.1) else v.1 ∈ H → b = true

def Supported {V : Type} (A : Dom V) (C : Clause V) :=
  ∀ v b, A v b → ∃ p ∈ C, A p.1 p.2 ∧ (p.1 = v → p.2 = b)

theorem forced {V : Type} {A : Dom V} {C : Clause V} {w : V} {t : Bool}
    (hm : (w,t) ∈ C) (h : ∀ b, A w b ↔ b = t) : Supported A C := by
  intro v b hv
  refine ⟨(w,t),hm,(h _).mpr rfl,?_⟩
  change w = v → t = b
  rintro rfl
  exact ((h b).mp hv).symm

theorem free {V : Type} {A : Dom V} {C : Clause V} {w v : V} {t u : Bool}
    (hm : (w,t) ∈ C) (hn : (v,u) ∈ C) (hne : w ≠ v)
    (hw : A w t) (hv : A v u) : Supported A C := by
  intro z b _
  by_cases e : w = z
  · exact ⟨(v,u),hn,hv,fun h => (hne (e.trans h.symm)).elim⟩
  · exact ⟨(w,t),hm,hw,fun h => (e h).elim⟩

theorem stable {n : ℕ} (C : Circuit n) (H : Finset (Fin n)) (s : Fin n → Prop)
    (hs : Closed C s) (hin : ∀ i ∈ C.inputs ∩ H, s i) (ho : ¬ s C.out) :
    Stable (formula C) (aux H s) := by
  constructor
  · intro v
    by_cases hv : v.2 = 4
    · exact ⟨decide (s v.1),by simp [aux,hv]⟩
    · exact ⟨true, by simp [aux,hv]⟩
  intro K hK
  change Supported (aux H s) K
  simp only [formula, mem_insert, mem_union, mem_image, mem_biUnion] at hK
  rcases hK with rfl | ⟨p,hp,rfl⟩ | ⟨i,hi,hK⟩
  · exact forced (w := (C.out,4)) (t := false) (by simp) (by simp [aux,ho])
  · by_cases ha : s p.1
    · by_cases hb : s p.2.1
      · exact forced (w := (p.2.2,4)) (t := true) (by simp [gate])
          (by simp [aux,hs p hp ha hb])
      · exact forced (w := (p.2.1,4)) (t := false) (by simp [gate]) (by simp [aux,hb])
    · exact forced (w := (p.1,4)) (t := false) (by simp [gate]) (by simp [aux,ha])
  simp only [gadget, mem_insert, mem_singleton] at hK
  by_cases hiH : i ∈ H
  · have hs' := hin i (mem_inter.mpr ⟨hi, hiH⟩)
    rcases hK with rfl|rfl|rfl|rfl|rfl
    · exact forced (w := (i,0)) (t := true) (by simp) (by simp [aux,hiH])
    · exact forced (w := (i,0)) (t := true) (by simp) (by simp [aux,hiH])
    · exact forced (w := (i,2)) (t := true) (by simp) (by simp [aux,hiH])
    · exact forced (w := (i,3)) (t := true) (by simp) (by simp [aux,hiH])
    · exact forced (w := (i,4)) (t := true) (by simp) (by simp [aux,hs'])
  rcases hK with rfl|rfl|rfl|rfl|rfl
  all_goals
    first
    | refine free (mem_insert_self ..) (mem_insert_of_mem (mem_singleton_self _)) ?_ ?_ ?_
    | refine free (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..)) ?_ ?_ ?_
  all_goals simp [aux,hiH]

end Lower

theorem lower {n : ℕ} (C : Circuit n) {k : ℕ} (h : Tree (formula C) ⊤ k) :
    ∃ S ⊆ C.inputs, S.card ≤ k ∧ Accepts C S := by
  obtain ⟨W,hW,hfail⟩ := tree_labels h
  let H := W.image Prod.fst
  refine ⟨C.inputs ∩ H, inter_subset_left, (card_le_card inter_subset_right).trans
    (card_image_le.trans hW), ?_⟩
  intro s hs hin
  by_contra ho
  apply hfail (Lower.aux H s) (Lower.stable C H s hs hin ho) le_top
  intro v hv a b ha hb
  have hi : v.1 ∈ H := mem_image_of_mem _ hv
  simp only [Lower.aux] at ha hb
  split at ha <;> rename_i hv' <;> simp [hv',hi] at ha hb <;> exact ha.trans hb.symm

private theorem gadget_clause {n : ℕ} {C : Circuit n} {i : Fin n}
    (hi : i ∈ C.inputs) {K : Clause (Var n)} (hk : K ∈ gadget i) : K ∈ formula C :=
  mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨i,hi,hk⟩))

/-- The input can never be forced low. For any surviving helper value,
consider the clause in which the helper has the opposite sign. -/
theorem input_live {n : ℕ} {C : Circuit n} {A : Dom (Var n)}
    (hA : Stable (formula C) A) {i : Fin n} (hi : i ∈ C.inputs) : A (i,0) true := by
  obtain ⟨b,hb⟩ := hA.1 (i,1)
  have hl : {((i,0),true), ((i,1),!b)} ∈ formula C :=
    gadget_clause hi (by cases b <;> simp [gadget])
  obtain ⟨p,hp,ha,he⟩ := hA.2 _ hl _ _ hb
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact ha
  · have h : (!b) = b := he rfl
    cases b <;> contradiction

private theorem unit_two {V : Type} [DecidableEq V] {F : CNF V} {A : Dom V}
    (hA : Stable F A) {x y : V} (h : {(x,false),(y,true)} ∈ F)
    (hx : ¬ A x false) : ¬ A y false := by
  intro hy
  obtain ⟨p,hp,ha,he⟩ := hA.2 _ h _ _ hy
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact hx ha
  · exact Bool.noConfusion (show true = false from he rfl)

private theorem unit_three {V : Type} [DecidableEq V] {F : CNF V} {A : Dom V}
    (hA : Stable F A) {x y z : V} (h : {(x,false),(y,false),(z,true)} ∈ F)
    (hx : ¬ A x false) (hy : ¬ A y false) : ¬ A z false := by
  intro hz
  obtain ⟨p,hp,ha,he⟩ := hA.2 _ h _ _ hz
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact hx ha
  · exact hy ha
  · exact Bool.noConfusion (show true = false from he rfl)

/-- Signals forced high in a stable domain form a rule-closed set.
It contains the marked inputs but cannot contain the output. -/
theorem forced_accept {n : ℕ} {C : Circuit n} {A : Dom (Var n)}
    (hA : Stable (formula C) A) {S : Finset (Fin n)}
    (hs : S ⊆ C.inputs) (h : Accepts C S) (hu : ∀ i ∈ S, ¬ A (i,0) false) : False := by
  have excl : ¬ A (C.out,4) false := by
    apply h (fun i => ¬ A (i,4) false)
    · intro p hp
      have hmem : gate p ∈ formula C :=
        mem_insert_of_mem (mem_union_left _ (mem_image_of_mem gate hp))
      exact unit_three hA hmem
    · intro i hi
      have hg := hs hi
      have a : ¬ A (i,2) false := unit_two hA (gadget_clause hg (by simp [gadget])) (hu i hi)
      have b : ¬ A (i,3) false := unit_two hA (gadget_clause hg (by simp [gadget])) (hu i hi)
      exact unit_three hA (gadget_clause hg (by simp [gadget])) a b
  obtain ⟨v,hv⟩ := hA.1 (C.out,4)
  have ho : {((C.out,4),false)} ∈ formula C := mem_insert_self _ _
  obtain ⟨p,hp,ha,_⟩ := hA.2 _ ho _ _ hv
  rw [mem_singleton] at hp
  subst p
  exact excl ha

/-- Branch at most once per chosen input. A low branch closes immediately.
If propagation has already settled the input, omit this decision. -/
theorem comb {n : ℕ} (C : Circuit n) (S : Finset (Fin n)) (hs : S ⊆ C.inputs)
    (D : Dom (Var n))
    (h : ∀ A, Stable (formula C) A → A ≤ D → (∀ i ∈ S, ¬ A (i,0) false) → False) :
    ∃ k ≤ S.card, Tree (formula C) D k := by
  induction S using Finset.induction_on generalizing D with
  | empty =>
    refine ⟨0, Nat.zero_le _, .conflict ?_⟩
    rintro ⟨A,hA,hD⟩
    exact h A hA hD (by simp)
  | @insert i S hi ih =>
    have hi' := hs (mem_insert_self i S)
    have hs' : S ⊆ C.inputs := fun j hj => hs (mem_insert_of_mem hj)
    rw [card_insert_of_notMem hi]
    by_cases he : ∃ A, Stable (formula C) A ∧ A ≤ D ∧ A (i,0) false
    · obtain ⟨k,hk,ht⟩ := ih hs' (restrict D (i,0) true) (by
        intro A hA hD ha
        refine h A hA (fun v b hb => (hD v b hb).1) ?_
        intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · intro hz
          exact Bool.noConfusion ((hD _ _ hz).2 rfl)
        · exact ha j hj)
      refine ⟨0+k+1, by omega, .split (i,0) ?_ (.conflict ?_) ht⟩
      · obtain ⟨A,hA,hD,ha⟩ := he
        rintro (_|_)
        · exact ⟨A,hA,hD,ha⟩
        · exact ⟨A,hA,hD,input_live hA hi'⟩
      · rintro ⟨A,hA,hD⟩
        exact Bool.noConfusion ((hD _ _ (input_live hA hi')).2 rfl)
    · obtain ⟨k,hk,ht⟩ := ih hs' D (by
        intro A hA hD ha
        refine h A hA hD ?_
        intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · exact fun hz => he ⟨A,hA,hD,hz⟩
        · exact ha j hj)
      exact ⟨k,hk.trans (Nat.le_succ _),ht⟩

theorem upper {n : ℕ} (C : Circuit n) {S : Finset (Fin n)}
    (hs : S ⊆ C.inputs) (h : Accepts C S) :
    ∃ k ≤ S.card, Tree (formula C) ⊤ k :=
  comb C S hs ⊤ (fun _ hA _ hu => forced_accept hA hs h hu)

namespace CycleProof

variable {V : Type} {F : CNF V}

/-- To project a search node, retain a value only if all copies allow it. -/
def pull (D : Dom (V × ↥F)) : Dom V := fun v b => ∀ i, D (v,i) b

theorem pull_split (D : Dom (V × ↥F)) (q : V × ↥F) (b : Bool) :
    pull (restrict D q b) = restrict (pull D) q.1 b := by
  rcases q with ⟨v,i⟩
  funext w t
  apply propext
  exact ⟨fun h => ⟨fun j => (h j).1, fun e => (h i).2 (Prod.ext e rfl)⟩,
    fun h j => ⟨h.1 j, fun e => h.2 (congrArg Prod.fst e)⟩⟩

theorem pull_top : pull (F := F) ⊤ = ⊤ := by
  funext w t
  exact propext ⟨fun _ => trivial, fun _ _ => trivial⟩

variable [Fintype V]

theorem all_copies {A : Dom (V × ↥F)} (ha : Stable (cycle F) A) (v : V)
    (i : ↥F) (b : Bool) (h : A (v,i) b) : pull A v b := by
  have cyc : (clauseNext F).IsCycleOn (↑(univ : Finset (↥F)) : Set (↥F)) := by
    unfold clauseNext
    convert! (univ : Finset (↥F)).nodup_toList.isCycleOn_formPerm using 1
    ext
    simp
  have adj (j : ↥F) : (A (v,j) true → A (v,clauseNext F j) true) ∧
      (A (v,clauseNext F j) false → A (v,j) false) := by
    have hm : wireClause F (v,j) ∈ cycle F :=
      mem_union_right _ (mem_image_of_mem _ (mem_univ _))
    constructor
    · intro e
      obtain ⟨p,hp,hq,hs⟩ := ha.2 _ hm _ _ e
      rw [wireClause, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · cases hs rfl
      · exact hq
    · intro e
      obtain ⟨p,hp,hq,hs⟩ := ha.2 _ hm _ _ e
      rw [wireClause, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact hq
      · cases hs rfl
  have chain (j k : ↥F) : (A (v,j) true → A (v,k) true) ∧
      (A (v,k) false → A (v,j) false) := by
    obtain ⟨n,hn,rfl⟩ := cyc.exists_pow_eq (mem_univ j) (mem_univ k)
    clear hn
    induction n with
    | zero => exact ⟨id,id⟩
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ⟨fun y => (adj _).1 (ih.1 y), fun y => ih.2 ((adj _).2 y)⟩
  intro j
  cases b
  · exact (chain j i).2 h
  · exact (chain i j).1 h

theorem pull_stable (hi : ↥F) {A : Dom (V × ↥F)} (ha : Stable (cycle F) A) :
    Stable F (pull A) := by
  constructor
  · intro v
    obtain ⟨b,hb⟩ := ha.1 (v,hi)
    exact ⟨b,all_copies ha v hi b hb⟩
  · intro C hC v b hb
    let i : ↥F := ⟨C,hC⟩
    have hm : localClause F i ∈ cycle F :=
      mem_union_left _ (mem_image_of_mem _ (mem_univ _))
    obtain ⟨p,hp,hq,hs⟩ := ha.2 _ hm _ _ (hb i)
    obtain ⟨⟨w,t⟩,hw,rfl⟩ := mem_image.mp hp
    exact ⟨(w,t),hw,all_copies ha w i t hq,fun e => hs (Prod.ext e rfl)⟩

theorem lift_stable {A : Dom V} (ha : Stable F A) :
    Stable (cycle F) (fun q b => A q.1 b) := by
  refine ⟨fun q => ha.1 q.1, ?_⟩
  rintro C hC ⟨v,i⟩ b hb
  rcases mem_union.mp hC with h | h
  · obtain ⟨j,_,rfl⟩ := mem_image.mp h
    obtain ⟨⟨w,t⟩,hw,hq,hs⟩ := ha.2 j.val j.property v b hb
    exact ⟨((w,j),t),mem_image_of_mem (fun p => ((p.1,j),p.2)) hw,
      hq, fun e => hs (congrArg Prod.fst e)⟩
  · obtain ⟨⟨w,j⟩,_,rfl⟩ := mem_image.mp h
    have witness : ∃ t, A w t ∧ (w = v → t = b) := by
      by_cases e : w = v
      · exact ⟨b,e.symm ▸ hb,fun _ => rfl⟩
      · obtain ⟨t,ht⟩ := ha.1 w
        exact ⟨t,ht,fun h => False.elim (e h)⟩
    obtain ⟨t,ht,hs⟩ := witness
    cases t
    · exact ⟨((w,j),false),mem_insert_self ..,ht,fun e => hs (congrArg Prod.fst e)⟩
    · exact ⟨((w,clauseNext F j),true),by simp [wireClause],ht,
        fun e => hs (congrArg Prod.fst e)⟩

theorem pull_tree (i : ↥F) {D : Dom (V × ↥F)} {k : ℕ}
    (h : Tree (cycle F) D k) : Tree F (pull D) k := by
  induction h with
  | conflict h =>
    apply Tree.conflict
    rintro ⟨A,ha,hle⟩
    exact h ⟨_,lift_stable ha, fun q b hb => hle _ _ hb q.2⟩
  | split q h _ _ hl hr =>
    rw [pull_split] at hl hr
    refine Tree.split q.1 ?_ hl hr
    intro b
    obtain ⟨A,ha,hle,hb⟩ := h b
    exact ⟨_, pull_stable i ha, fun v t ht j => hle (v,j) t (ht j),
      all_copies ha q.1 q.2 b hb⟩

theorem lift_tree (i : ↥F) {E : Dom V} {k : ℕ} (h : Tree F E k)
    (D : Dom (V × ↥F)) (he : pull D = E) : Tree (cycle F) D k := by
  induction h generalizing D with
  | conflict h =>
    apply Tree.conflict
    rintro ⟨A,ha,hle⟩
    apply h
    rw [← he]
    exact ⟨_,pull_stable i ha,fun v t ht j => hle (v,j) t (ht j)⟩
  | split v h _ _ hl hr =>
    refine Tree.split (v,i) ?_ (hl _ (by rw [pull_split,he])) (hr _ (by rw [pull_split,he]))
    intro b
    obtain ⟨A,ha,hle,hb⟩ := h b
    rw [← he] at hle
    exact ⟨_,lift_stable ha,fun q t ht => hle _ _ ht q.2,hb⟩

theorem size_bound (F : CNF V) : (cycle F).card ≤ F.card + Fintype.card V * F.card := by
  unfold cycle
  refine (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans ?_) (card_image_le.trans ?_))
  · simp
  · simp

theorem thin (hw : ∀ C ∈ F, C.card ≤ 3) : Thin (cycle F) := by
  constructor
  · intro C hC
    rcases mem_union.mp hC with h | h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact card_image_le.trans (hw i.val i.property)
    · obtain ⟨q,_,rfl⟩ := mem_image.mp h
      exact (card_insert_le _ _).trans (by simp)
  · rintro ⟨v,i⟩
    let j := (clauseNext F).symm i
    let S : CNF (V × ↥F) := {localClause F i, wireClause F (v,i), wireClause F (v,j)}
    have small : S.card ≤ 3 := by
      have pair : ({wireClause F (v,i), wireClause F (v,j)} : CNF (V × ↥F)).card ≤ 2 :=
        (card_insert_le _ _).trans (by simp)
      exact (card_insert_le _ _).trans (Nat.add_le_add_right pair 1)
    refine (card_le_card ?_).trans small
    intro C hC
    simp only [mem_filter] at hC
    obtain ⟨hC,b,hb⟩ := hC
    rcases mem_union.mp hC with h | h
    · obtain ⟨r,_,rfl⟩ := mem_image.mp h
      obtain ⟨p,_,he⟩ := mem_image.mp hb
      have e : r = i := congrArg (fun z : (V × ↥F) × Bool => z.1.2) he
      subst r
      exact mem_insert_self ..
    · obtain ⟨⟨w,r⟩,_,rfl⟩ := mem_image.mp h
      simp only [wireClause,mem_insert,mem_singleton,Prod.mk.injEq] at hb
      rcases hb with ⟨⟨rfl,rfl⟩,_⟩ | ⟨⟨rfl,he⟩,_⟩
      · simp [S]
      · have e : j = r := (clauseNext F).symm_apply_eq.mpr he
        simp [S,e]

end CycleProof

open CycleProof in
theorem thin_cycle {V : Type} [Fintype V] (F : CNF V) (hF : F.Nonempty)
    (hw : ∀ C ∈ F, C.card ≤ 3) :
    Thin (cycle F) ∧ (cycle F).card ≤ F.card + Fintype.card V * F.card ∧
      ∀ k, Tree F ⊤ k ↔ Tree (cycle F) ⊤ k := by
  obtain ⟨C,hC⟩ := hF
  refine ⟨thin hw, size_bound F, fun _ => ⟨fun h => lift_tree ⟨C,hC⟩ h ⊤ pull_top, ?_⟩⟩
  intro h
  simpa only [pull_top] using pull_tree ⟨C,hC⟩ h

theorem form_width {n : ℕ} (C : Circuit n) : ∀ K ∈ formula C, K.card ≤ 3 := by
  intro K hK
  rcases mem_insert.mp hK with rfl | h
  · simp
  rcases mem_union.mp h with h | h
  · obtain ⟨p,_,rfl⟩ := mem_image.mp h
    exact card_le_three
  · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    simp only [gadget,mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact card_le_two.trans (by decide)
    · exact card_le_two.trans (by decide)
    · exact card_le_two.trans (by decide)
    · exact card_le_two.trans (by decide)
    · exact card_le_three

theorem form_size {n : ℕ} (C : Circuit n) :
    (formula C).card ≤ 1 + C.rules.card + 5 * C.inputs.card := by
  have hs : (C.inputs.biUnion gadget).card ≤ C.inputs.card * 5 :=
    card_biUnion_le_card_mul _ _ _ (fun _ _ => card_le_five)
  have hr : (C.rules.image gate).card ≤ C.rules.card := card_image_le
  have hu := card_union_le (C.rules.image gate) (C.inputs.biUnion gadget)
  unfold formula
  refine (card_insert_le _ _).trans ?_
  omega

/-- A stable domain always admits a model when each variable occurs in at most
two clauses. For Hall's theorem we match only those clauses that some allowed
assignment can falsify, leaving already guaranteed clauses alone. -/
theorem two_model {V : Type} [Nonempty V] (F : CNF V)
    (h : ∀ v : V, (F.filter fun C => ∃ b, (v,b) ∈ C).card ≤ 2)
    {A : Dom V} (ha : Stable F A) :
    ∃ x : V → Bool, (∀ v, A v (x v)) ∧ ∀ C ∈ F, ∃ p ∈ C, x p.1 = p.2 := by
  let bad (C : Clause V) := ∃ x : V → Bool, (∀ v, A v (x v)) ∧ ∀ p ∈ C, x p.1 ≠ p.2
  let K := F.filter bad
  let choices (C : ↥K) := (C.val.filter (fun p => A p.1 p.2)).image Prod.fst
  have edge (C : ↥K) {v : V} : v ∈ choices C ↔ ∃ b, (v,b) ∈ C.val ∧ A v b := by
    constructor
    · intro hv
      obtain ⟨⟨w,b⟩,hw,he⟩ := mem_image.mp hv
      change w = v at he
      subst w
      exact ⟨b,mem_filter.mp hw⟩
    · rintro ⟨b,hb,he⟩
      exact mem_image.mpr ⟨(v,b),mem_filter.mpr ⟨hb,he⟩,rfl⟩
  have deg (C : ↥K) : 2 ≤ (choices C).card := by
    obtain ⟨hc,x,hx,he⟩ := mem_filter.mp C.property
    obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨⟨w,b⟩,hw,ha',_⟩ := ha.2 _ hc _ _ (hx v)
    obtain ⟨⟨u,t⟩,hu,ht,hs⟩ := ha.2 _ hc _ _ (hx w)
    refine one_lt_card.mpr ⟨w,(edge C).mpr ⟨b,hw,ha'⟩,u,(edge C).mpr ⟨t,hu,ht⟩,?_⟩
    intro e
    subst u
    exact he _ hu (hs rfl).symm
  have hall (s : Finset (↥K)) : s.card ≤ (s.biUnion choices).card := by
    let r (C : ↥K) (v : V) := v ∈ choices C
    have dbl : s.card * 2 ≤ (s.biUnion choices).card * 2 := by
      apply card_mul_le_card_mul r
      · intro C hc
        refine (deg C).trans (card_le_card ?_)
        exact fun v hv => (mem_bipartiteAbove r).mpr ⟨mem_biUnion.mpr ⟨C,hc,hv⟩,hv⟩
      · intro v _
        refine le_trans ?_ (h v)
        apply card_le_card_of_injOn (fun C => C.val) _ (Subtype.val_injective.injOn)
        intro C hc
        obtain ⟨b,hb,_⟩ := (edge C).mp ((mem_bipartiteBelow r).mp hc).2
        change C.val ∈ F.filter (fun B => ∃ b, (v,b) ∈ B)
        simp only [mem_filter]
        exact ⟨(mem_filter.mp C.property).1,b,hb⟩
    omega
  obtain ⟨f,hf,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' choices).mp hall
  choose sign hs using fun C => (edge C).mp (hm C)
  choose y hy using ha.1
  let x (v : V) := if hu : ∃ C, f C = v then sign hu.choose else y v
  have placed (C : ↥K) : x (f C) = sign C := by
    have he : ∃ D, f D = f C := ⟨C,rfl⟩
    simp only [x,dif_pos he,hf he.choose_spec]
  have allowed (v : V) : A v (x v) := by
    by_cases he : ∃ C, f C = v
    · obtain ⟨C,rfl⟩ := he
      rw [placed]
      exact (hs C).2
    · simp only [x,dif_neg he,hy]
  refine ⟨x,allowed,?_⟩
  intro C hc
  by_contra hn
  push Not at hn
  let D : ↥K := ⟨C,mem_filter.mpr ⟨hc,x,allowed,hn⟩⟩
  exact hn (f D,sign D) (hs D).1 (placed D)

theorem two_occurrence {V : Type} [Nonempty V] (F : CNF V)
    (h : ∀ v : V, (F.filter fun C => ∃ b, (v,b) ∈ C).card ≤ 2)
    (hu : unsat F) : Tree F ⊤ 0 := by
  apply Tree.conflict
  rintro ⟨A,ha,_⟩
  obtain ⟨x,_,hx⟩ := two_model F h ha
  exact hu ⟨x,hx⟩

end

end OMA.S_mo_23504

open OMA.S_mo_23504
open Finset
open scoped Classical

theorem OMA.solution : type_of% @OMA.S_mo_23504.main := by
  refine ⟨pruning,tree_unsat,?_⟩
  intro n C
  have hne : (formula C).Nonempty := ⟨_,mem_insert_self ..⟩
  obtain ⟨hthin,hsize,he⟩ := thin_cycle (formula C) hne (form_width C)
  refine ⟨hthin, ?_, ?_, ?_⟩
  · refine hsize.trans ?_
    rw [show Fintype.card (Var n) = 5 * n by simp [Var,Nat.mul_comm], ← one_add_mul]
    exact Nat.mul_le_mul_left _ (form_size C)
  · intro ha
    obtain ⟨k,_,hk⟩ := upper C (Subset.refl _) ha
    exact tree_unsat _ _ _ ((he k).mp hk)
  intro k
  constructor
  · rintro ⟨m,hm,ht⟩
    obtain ⟨S,hs,hn,h⟩ := lower C ((he m).mpr ht)
    exact ⟨S,hs,hn.trans hm,h⟩
  · rintro ⟨S,hs,hn,h⟩
    obtain ⟨m,hm,ht⟩ := upper C hs h
    exact ⟨m,hm.trans hn,(he _).mp ht⟩


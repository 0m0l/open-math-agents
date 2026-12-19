import OMAReductions.R_opg_packing_t_joins_R1

/-!
Exact integral packing in grafts excluding an odd K₂,₃ branch model.
The minimal-counterexample argument follows Codato, Conforti and Serafini,
Packing T-joins, Journal of Graph Theory 22 (1996), 293–296, and the exposition
in Matt DeVos, Packing T-joins and T-cuts, section MFMC for T-joins.

The finite Menger proof is from the merged proofs/Erdos599.erdos_599.R2.H2.lean
by @yhay81, with finite restriction from reductions/Erdos599.erdos_599.R2.lean.
The degree-filter conversion is adapted from reductions/opg-packing-t-joins.R1.lean.
All reused repository code is under Apache-2.0.
-/

-- Finite Menger and its restriction from proofs/Erdos599.erdos_599.R2.H2.lean
-- and reductions/Erdos599.erdos_599.R2.lean (Apache-2.0).
namespace JoinMenger
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A B : Set V),
    let paths : Set (Finset V) := {s | ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b,
      p.IsPath ∧ p.support.toFinset = s}
    ∃ (F : Finset (Finset V)) (C : Finset V), ↑F ⊆ paths ∧
      (F : Set (Finset V)).Pairwise Disjoint ∧ C.card ≤ F.card ∧
      ∀ s ∈ paths, ∃ v ∈ C, v ∈ s

theorem finite_region (hdual : H2) {V : Type} [DecidableEq V]
    (G : SimpleGraph V) (A B : Set V) (U : Finset V) :
    let P : Set (Finset V) := {s | ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b,
      p.IsPath ∧ p.support.toFinset = s}
    ∃ (F : Finset (Finset V)) (C : Finset V),
      (∀ s ∈ F, s ∈ P ∧ s ⊆ U) ∧ (F : Set (Finset V)).Pairwise Disjoint ∧
      C ⊆ U ∧ C.card ≤ F.card ∧ ∀ s ∈ P, s ⊆ U → ∃ v ∈ C, v ∈ s := by
  classical
  intro P
  let incl : G.induce (U : Set V) ↪g G := SimpleGraph.Embedding.induce _
  let e : U ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let liftSet : Finset U ↪ Finset V := ⟨Finset.map e, Finset.map_injective e⟩
  have support {a b : U} (p : (G.induce (U : Set V)).Walk a b) :
      (p.map incl.toHom).support.toFinset = p.support.toFinset.map e := by
    ext v
    simp only [SimpleGraph.Walk.support_map, List.mem_toFinset, List.mem_map, Finset.mem_map]
    rfl
  have inside (s : Finset U) : s.map e ⊆ U := by
    intro v hv
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv
    exact u.2
  obtain ⟨F, C, hF, hd, hcard, hcut⟩ :=
    hdual U (G.induce (U : Set V)) (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B)
  refine ⟨F.map liftSet, C.map e, ?_, ?_, inside C, by simpa using hcard, ?_⟩
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hs
    obtain ⟨a, ha, b, hb, p, hp, rfl⟩ := hF ht
    exact ⟨⟨a.1, ha, b.1, hb, p.map incl.toHom, hp.map incl.injective, support p⟩, inside _⟩
  · intro s hs t ht hne
    obtain ⟨s', hs', rfl⟩ := Finset.mem_map.mp hs
    obtain ⟨t', ht', rfl⟩ := Finset.mem_map.mp ht
    exact (Finset.disjoint_map e).mpr (hd hs' ht' (fun h => hne (congrArg liftSet h)))
  · rintro s ⟨a, ha, b, hb, p, hp, rfl⟩ hsU
    have hw (v) (hv : v ∈ p.support) : v ∈ (U : Set V) := hsU (List.mem_toFinset.mpr hv)
    let q := p.induce (U : Set V) hw
    have hq : q.map incl.toHom = p := p.map_induce hw
    have hpath : q.IsPath :=
      (SimpleGraph.Walk.isPath_map_iff_of_injective incl.injective).mp (hq.symm ▸ hp)
    obtain ⟨v, hvC, hv⟩ := hcut q.support.toFinset ⟨_, ha, _, hb, q, hpath, rfl⟩
    refine ⟨v.1, Finset.mem_map.mpr ⟨v, hvC, rfl⟩, ?_⟩
    have heq : p.support.toFinset = q.support.toFinset.map e :=
      (congrArg (fun w : G.Walk a b => w.support.toFinset) hq.symm).trans (support q)
    exact heq.symm ▸ (show v.1 ∈ q.support.toFinset.map e from Finset.mem_map.mpr ⟨v, hv, rfl⟩)

namespace Erdos599R2H2

private inductive Node (V : Type) where
  | src : Node V
  | snk : Node V
  | vin : V → Node V
  | vout : V → Node V
  deriving DecidableEq

private def nodeEquiv (V : Type) : (Unit ⊕ Unit ⊕ V ⊕ V) ≃ Node V where
  toFun
    | .inl () => .src
    | .inr (.inl ()) => .snk
    | .inr (.inr (.inl v)) => .vin v
    | .inr (.inr (.inr v)) => .vout v
  invFun
    | .src => .inl ()
    | .snk => .inr (.inl ())
    | .vin v => .inr (.inr (.inl v))
    | .vout v => .inr (.inr (.inr v))
  left_inv := by rintro (⟨⟩ | ⟨⟩ | v | v) <;> rfl
  right_inv := by rintro (_ | _ | v | v) <;> rfl

private def arc {V : Type} (G : SimpleGraph V) (A B : Set V) : Node V → Node V → Prop
  | .src, .vin a => a ∈ A
  | .vin v, .vout w => v = w
  | .vout u, .vin v => G.Adj u v
  | .vout b, .snk => b ∈ B
  | _, _ => False

private lemma arc_not_to_src {V : Type} (G : SimpleGraph V) (A B : Set V) (x : Node V) :
    ¬ arc G A B x .src := by
  cases x <;> simp [arc]

private lemma arc_not_from_snk {V : Type} (G : SimpleGraph V) (A B : Set V) (y : Node V) :
    ¬ arc G A B .snk y := by
  cases y <;> simp [arc]

private lemma arc_asymm {V : Type} (G : SimpleGraph V) (A B : Set V) {x y : Node V}
    (h : arc G A B x y) : ¬ arc G A B y x := by
  cases x <;> cases y <;> simp [arc] at h ⊢
  · subst h; exact G.loopless.irrefl _
  · rintro rfl; exact G.loopless.irrefl _ h

private lemma arc_ne {V : Type} (G : SimpleGraph V) (A B : Set V) {x y : Node V}
    (h : arc G A B x y) : x ≠ y := by
  cases x <;> cases y <;> simp [arc] at h ⊢

private def indeg {U : Type} [DecidableEq U] (E : Finset (U × U)) (x : U) : ℕ :=
  (E.filter (fun e => e.2 = x)).card

private def outdeg {U : Type} [DecidableEq U] (E : Finset (U × U)) (x : U) : ℕ :=
  (E.filter (fun e => e.1 = x)).card

private def net {U : Type} [DecidableEq U] (E : Finset (U × U)) (x : U) : ℤ :=
  (outdeg E x : ℤ) - (indeg E x : ℤ)

private def IsFlow {V : Type} [DecidableEq V] (G : SimpleGraph V) (A B : Set V)
    (E : Finset (Node V × Node V)) : Prop :=
  (∀ e ∈ E, arc G A B e.1 e.2) ∧
  (∀ x : Node V, x ≠ .src → x ≠ .snk → indeg E x = outdeg E x)

private lemma isFlow_empty {V : Type} [DecidableEq V] (G : SimpleGraph V) (A B : Set V) :
    IsFlow G A B ∅ := by
  refine ⟨fun _ h => (Finset.notMem_empty _ h).elim, fun x _ _ => ?_⟩
  simp [indeg, outdeg]

private lemma indeg_src_eq_zero {V : Type} [DecidableEq V] {G : SimpleGraph V} {A B : Set V}
    {E : Finset (Node V × Node V)} (hE : ∀ e ∈ E, arc G A B e.1 e.2) :
    indeg E .src = 0 := by
  unfold indeg
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he h2
  have ha := hE e he
  rw [h2] at ha
  exact arc_not_to_src G A B e.1 ha

private lemma outdeg_snk_eq_zero {V : Type} [DecidableEq V] {G : SimpleGraph V} {A B : Set V}
    {E : Finset (Node V × Node V)} (hE : ∀ e ∈ E, arc G A B e.1 e.2) :
    outdeg E .snk = 0 := by
  unfold outdeg
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he h1
  have ha := hE e he
  rw [h1] at ha
  exact arc_not_from_snk G A B e.2 ha

private lemma outdeg_vin_le_one {V : Type} [DecidableEq V] {G : SimpleGraph V} {A B : Set V}
    {E : Finset (Node V × Node V)} (hE : ∀ e ∈ E, arc G A B e.1 e.2) (v : V) :
    outdeg E (.vin v) ≤ 1 := by
  have hsub : E.filter (fun e => e.1 = .vin v) ⊆ {(.vin v, .vout v)} := by
    intro e he
    rcases e with ⟨x, y⟩
    rcases Finset.mem_filter.mp he with ⟨he1, he2⟩
    dsimp only at he2
    subst he2
    rw [Finset.mem_singleton]
    have ha := hE _ he1
    cases y with
    | vout w =>
      simp only [arc] at ha
      subst ha; rfl
    | _ => simp [arc] at ha
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma indeg_vout_le_one {V : Type} [DecidableEq V] {G : SimpleGraph V} {A B : Set V}
    {E : Finset (Node V × Node V)} (hE : ∀ e ∈ E, arc G A B e.1 e.2) (v : V) :
    indeg E (.vout v) ≤ 1 := by
  have hsub : E.filter (fun e => e.2 = .vout v) ⊆ {(.vin v, .vout v)} := by
    intro e he
    rcases e with ⟨x, y⟩
    rcases Finset.mem_filter.mp he with ⟨he1, he2⟩
    dsimp only at he2
    subst he2
    rw [Finset.mem_singleton]
    have ha := hE _ he1
    cases x with
    | vin u =>
      simp only [arc] at ha
      subst ha; rfl
    | _ => simp [arc] at ha
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma indeg_vin_le_one {V : Type} [DecidableEq V] {G : SimpleGraph V} {A B : Set V}
    {E : Finset (Node V × Node V)} (hE : IsFlow G A B E) (v : V) :
    indeg E (.vin v) ≤ 1 := by
  rw [hE.2 (.vin v) (by simp) (by simp)]
  exact outdeg_vin_le_one hE.1 v

private lemma outdeg_vout_le_one {V : Type} [DecidableEq V] {G : SimpleGraph V} {A B : Set V}
    {E : Finset (Node V × Node V)} (hE : IsFlow G A B E) (v : V) :
    outdeg E (.vout v) ≤ 1 := by
  rw [← hE.2 (.vout v) (by simp) (by simp)]
  exact indeg_vout_le_one hE.1 v

/- ### Part 1: Residual graph and augmenting-path toggle -/

private def res {V : Type} [DecidableEq V] (G : SimpleGraph V) (A B : Set V)
    (E : Finset (Node V × Node V)) (x y : Node V) : Prop :=
  (arc G A B x y ∧ (x, y) ∉ E) ∨ (arc G A B y x ∧ (y, x) ∈ E)

private def IsResPath {V : Type} [DecidableEq V] (G : SimpleGraph V) (A B : Set V)
    (E : Finset (Node V × Node V)) : List (Node V) → Prop
  | [] => False
  | [_] => True
  | x :: y :: rest => res G A B E x y ∧ IsResPath G A B E (y :: rest)

private lemma isResPath_suffix {V : Type} [DecidableEq V] {G : SimpleGraph V} {A B : Set V}
    {E : Finset (Node V × Node V)} :
    ∀ {L₁ L₂ : List (Node V)}, L₂ ≠ [] → IsResPath G A B E (L₁ ++ L₂) → IsResPath G A B E L₂
  | [], _, _, h => h
  | [_], L₂, hne, h => by
    cases L₂ with
    | nil => exact (hne rfl).elim
    | cons y rest => exact h.2
  | _ :: y :: t, L₂, hne, h =>
    isResPath_suffix (L₁ := y :: t) hne h.2

private lemma exists_resPath_of_reflTransGen {V : Type} [DecidableEq V]
    {G : SimpleGraph V} {A B : Set V} {E : Finset (Node V × Node V)} {u w : Node V}
    (h : Relation.ReflTransGen (res G A B E) u w) :
    ∃ L : List (Node V), IsResPath G A B E L ∧ L.head? = some u ∧ L.getLast? = some w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[w], trivial, rfl, rfl⟩
  | @head a b hab _ ih =>
    obtain ⟨L, hL, hhead, hlast⟩ := ih
    cases L with
    | nil => simp at hhead
    | cons x rest =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      exact ⟨a :: x :: rest, ⟨hab, hL⟩, rfl, by simpa using hlast⟩

private lemma exists_nodup_resPath {V : Type} [DecidableEq V]
    {G : SimpleGraph V} {A B : Set V} {E : Finset (Node V × Node V)} :
    ∀ (n : ℕ) (L : List (Node V)), L.length ≤ n → IsResPath G A B E L →
      ∃ L' : List (Node V), L'.Nodup ∧ IsResPath G A B E L' ∧
        L'.head? = L.head? ∧ L'.getLast? = L.getLast? ∧ ∀ z ∈ L', z ∈ L
  | 0, L, hlen, hL => by
    cases L with
    | nil => exact hL.elim
    | cons _ _ => simp at hlen
  | n + 1, L, hlen, hL => by
    cases L with
    | nil => exact hL.elim
    | cons x rest =>
      cases rest with
      | nil => exact ⟨[x], List.nodup_singleton x, trivial, rfl, rfl, fun _ h => h⟩
      | cons y tail =>
        by_cases hx : x ∈ y :: tail
        · obtain ⟨p₁, p₂, hp⟩ := List.append_of_mem hx
          have hsub : IsResPath G A B E (x :: p₂) := by
            have h1 : IsResPath G A B E (p₁ ++ x :: p₂) := hp ▸ hL.2
            exact isResPath_suffix (List.cons_ne_nil x p₂) h1
          have hlen' : (x :: p₂).length ≤ n := by
            have := congrArg List.length hp
            simp only [List.length_cons, List.length_append] at this hlen ⊢
            omega
          obtain ⟨L', hnd, hres, hhd, hlt, hmem⟩ := exists_nodup_resPath n (x :: p₂) hlen' hsub
          refine ⟨L', hnd, hres, by simpa using hhd, ?_, ?_⟩
          · rw [hlt]
            have hlast1 : (x :: y :: tail).getLast? = (y :: tail).getLast? := by simp
            rw [hlast1, hp, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x p₂)]
          · intro z hz
            have hz' := hmem z hz
            exact List.mem_cons_of_mem x (hp ▸ List.mem_append_right p₁ hz')
        · have hlen' : (y :: tail).length ≤ n := by simp at hlen ⊢; omega
          obtain ⟨L', hnd, hres, hhd, hlt, hmem⟩ := exists_nodup_resPath n (y :: tail) hlen' hL.2
          cases L' with
          | nil => simp at hhd
          | cons y' rest' =>
            simp only [List.head?_cons, Option.some.injEq] at hhd
            subst hhd
            have hx' : x ∉ y' :: rest' := fun h => hx (hmem x h)
            refine ⟨x :: y' :: rest', List.nodup_cons.mpr ⟨hx', hnd⟩, ⟨hL.1, hres⟩, rfl, ?_, ?_⟩
            · simpa using hlt
            · intro z hz
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem x (hmem z hz')

private noncomputable def toggleEdge {V : Type} [DecidableEq V]
    (G : SimpleGraph V) (A B : Set V) (E : Finset (Node V × Node V))
    (x y : Node V) : Finset (Node V × Node V) :=
  by classical exact if arc G A B x y then insert (x, y) E else E.erase (y, x)

private noncomputable def togglePath {V : Type} [DecidableEq V]
    (G : SimpleGraph V) (A B : Set V) (E : Finset (Node V × Node V)) :
    List (Node V) → Finset (Node V × Node V)
  | [] => E
  | [_] => E
  | x :: y :: rest => togglePath G A B (toggleEdge G A B E x y) (y :: rest)

private lemma outdeg_insert_of_notMem {U : Type} [DecidableEq U] (E : Finset (U × U))
    {x y : U} (hnot : (x, y) ∉ E) (z : U) :
    outdeg (insert (x, y) E) z = outdeg E z + if z = x then 1 else 0 := by
  unfold outdeg
  rw [Finset.filter_insert]
  by_cases hzx : z = x
  · subst hzx
    simp only [ite_true]
    rw [Finset.card_insert_of_notMem (by simp [hnot])]
  · have hne : x ≠ z := Ne.symm hzx
    simp [hzx, hne]

private lemma indeg_insert_of_notMem {U : Type} [DecidableEq U] (E : Finset (U × U))
    {x y : U} (hnot : (x, y) ∉ E) (z : U) :
    indeg (insert (x, y) E) z = indeg E z + if z = y then 1 else 0 := by
  unfold indeg
  rw [Finset.filter_insert]
  by_cases hzy : z = y
  · subst hzy
    simp only [ite_true]
    rw [Finset.card_insert_of_notMem (by simp [hnot])]
  · have hne : y ≠ z := Ne.symm hzy
    simp [hzy, hne]

private lemma outdeg_erase_of_mem {U : Type} [DecidableEq U] (E : Finset (U × U))
    {x y : U} (hmem : (x, y) ∈ E) (z : U) :
    (outdeg (E.erase (x, y)) z : ℤ) = (outdeg E z : ℤ) - if z = x then 1 else 0 := by
  unfold outdeg
  rw [Finset.filter_erase]
  by_cases hzx : z = x
  · subst hzx
    simp only [ite_true]
    have hm : (z, y) ∈ E.filter (fun e => e.1 = z) := Finset.mem_filter.mpr ⟨hmem, rfl⟩
    have hcard := Finset.card_erase_add_one hm
    omega
  · have hnot : (x, y) ∉ E.filter (fun e => e.1 = z) := by simp [Ne.symm hzx]
    rw [Finset.erase_eq_of_notMem hnot]
    simp [hzx]

private lemma indeg_erase_of_mem {U : Type} [DecidableEq U] (E : Finset (U × U))
    {x y : U} (hmem : (x, y) ∈ E) (z : U) :
    (indeg (E.erase (x, y)) z : ℤ) = (indeg E z : ℤ) - if z = y then 1 else 0 := by
  unfold indeg
  rw [Finset.filter_erase]
  by_cases hzy : z = y
  · subst hzy
    simp only [ite_true]
    have hm : (x, z) ∈ E.filter (fun e => e.2 = z) := Finset.mem_filter.mpr ⟨hmem, rfl⟩
    have hcard := Finset.card_erase_add_one hm
    omega
  · have hnot : (x, y) ∉ E.filter (fun e => e.2 = z) := by simp [Ne.symm hzy]
    rw [Finset.erase_eq_of_notMem hnot]
    simp [hzy]

private lemma toggleEdge_spec {V : Type} [DecidableEq V] {G : SimpleGraph V} {A B : Set V}
    {E : Finset (Node V × Node V)} (hE : ∀ e ∈ E, arc G A B e.1 e.2)
    {x y : Node V} (hres : res G A B E x y) :
    (∀ e ∈ toggleEdge G A B E x y, arc G A B e.1 e.2) ∧
    (∀ z : Node V, net (toggleEdge G A B E x y) z =
      net E z + (if z = x then 1 else 0) - (if z = y then 1 else 0)) ∧
    (∀ u v : Node V, u ≠ x → v ≠ x →
      (res G A B (toggleEdge G A B E x y) u v ↔ res G A B E u v)) := by
  classical
  unfold toggleEdge
  rcases hres with ⟨hxy, hnot⟩ | ⟨hyx, hmem⟩
  · rw [if_pos hxy]
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact hxy
      · exact hE e he'
    · intro z
      unfold net
      rw [outdeg_insert_of_notMem E hnot z, indeg_insert_of_notMem E hnot z]
      push_cast; ring
    · intro u v hu hv
      have h1 : (u, v) ≠ (x, y) := fun h => hu (congrArg Prod.fst h)
      have h2 : (v, u) ≠ (x, y) := fun h => hv (congrArg Prod.fst h)
      simp [res, h1, h2]
  · have hnot_xy : ¬ arc G A B x y := fun h => arc_asymm G A B hyx h
    rw [if_neg hnot_xy]
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      exact hE e (Finset.mem_of_mem_erase he)
    · intro z
      unfold net
      rw [outdeg_erase_of_mem E hmem z, indeg_erase_of_mem E hmem z]
      ring
    · intro u v hu hv
      have h1 : (u, v) ≠ (y, x) := fun h => hv (congrArg Prod.snd h)
      have h2 : (v, u) ≠ (y, x) := fun h => hu (congrArg Prod.snd h)
      simp [res, h1, h2]

private lemma isResPath_congr_of_nodup {V : Type} [DecidableEq V]
    {G : SimpleGraph V} {A B : Set V} {E₁ E₂ : Finset (Node V × Node V)} :
    ∀ {L : List (Node V)},
      (∀ u ∈ L, ∀ v ∈ L, res G A B E₁ u v ↔ res G A B E₂ u v) →
      IsResPath G A B E₁ L → IsResPath G A B E₂ L
  | [], _, h => h
  | [_], _, _ => trivial
  | a :: b :: _rest, hiff, ⟨hab, hrest⟩ =>
    ⟨(hiff a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ (List.mem_cons_self ..))).mp hab,
     isResPath_congr_of_nodup
       (fun u hu v hv => hiff u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv)) hrest⟩

private lemma togglePath_spec {V : Type} [DecidableEq V] {G : SimpleGraph V} {A B : Set V} :
    ∀ (L : List (Node V)) (E : Finset (Node V × Node V)) (u w : Node V),
      (∀ e ∈ E, arc G A B e.1 e.2) →
      L.Nodup → IsResPath G A B E L → L.head? = some u → L.getLast? = some w →
      (∀ e ∈ togglePath G A B E L, arc G A B e.1 e.2) ∧
      (∀ z : Node V, net (togglePath G A B E L) z =
        net E z + (if z = u then 1 else 0) - (if z = w then 1 else 0))
  | [], _, _, _, _, _, hL, _, _ => hL.elim
  | [a], E, u, w, hE, _, _, hhd, hlt => by
    simp only [List.head?_cons, Option.some.injEq] at hhd
    simp only [List.getLast?_singleton, Option.some.injEq] at hlt
    subst hhd; subst hlt
    refine ⟨hE, fun z => by simp [togglePath]⟩
  | x :: y :: rest, E, u, w, hE, hnd, hres, hhd, hlt => by
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    have hlt' : (y :: rest).getLast? = some w := by simpa using hlt
    have ⟨hx_not, hnd'⟩ := List.nodup_cons.mp hnd
    have ⟨hE₁_arc, hE₁_net, hE₁_res⟩ := toggleEdge_spec hE hres.1
    have hres₁ : IsResPath G A B (toggleEdge G A B E x y) (y :: rest) :=
      isResPath_congr_of_nodup
        (fun a ha b hb => (hE₁_res a b (fun h : a = x => hx_not (h ▸ ha))
          (fun h : b = x => hx_not (h ▸ hb))).symm)
        hres.2
    have ⟨hE'_arc, hE'_net⟩ :=
      togglePath_spec (y :: rest) (toggleEdge G A B E x y) y w hE₁_arc hnd' hres₁ rfl hlt'
    refine ⟨hE'_arc, fun z => ?_⟩
    change net (togglePath G A B (toggleEdge G A B E x y) (y :: rest)) z = _
    rw [hE'_net z, hE₁_net z]
    ring

private lemma augment_flow {V : Type} [DecidableEq V] {G : SimpleGraph V} {A B : Set V}
    {E : Finset (Node V × Node V)} (hE : IsFlow G A B E)
    (hreach : Relation.ReflTransGen (res G A B E) .src .snk) :
    ∃ E' : Finset (Node V × Node V), IsFlow G A B E' ∧ outdeg E' .src = outdeg E .src + 1 := by
  obtain ⟨L, hL, hhd, hlt⟩ := exists_resPath_of_reflTransGen hreach
  obtain ⟨L', hnd, hres, hhd', hlt', _⟩ := exists_nodup_resPath L.length L le_rfl hL
  rw [hhd] at hhd'
  rw [hlt] at hlt'
  have ⟨harc', hnet'⟩ := togglePath_spec L' E .src .snk hE.1 hnd hres hhd' hlt'
  refine ⟨togglePath G A B E L', ⟨harc', ?_⟩, ?_⟩
  · intro x hx1 hx2
    have h1 := hnet' x
    simp only [hx1, hx2, ite_false, add_zero, sub_zero] at h1
    have h0 : net E x = 0 := by unfold net; rw [hE.2 x hx1 hx2]; ring
    rw [h0] at h1
    unfold net at h1
    omega
  · have h1 := hnet' .src
    have hne : (Node.src : Node V) ≠ .snk := by simp
    simp only [ite_true, hne, ite_false, sub_zero] at h1
    unfold net at h1
    rw [indeg_src_eq_zero hE.1, indeg_src_eq_zero harc'] at h1
    omega

/- ### Part 2: Min-cut equality and vertex hitting set -/

private lemma sum_outdeg_eq {U : Type} [DecidableEq U] (E : Finset (U × U)) (R : Finset U) :
    ∑ x ∈ R, (outdeg E x : ℤ) = ∑ e ∈ E, if e.1 ∈ R then (1 : ℤ) else 0 := by
  have h1 : ∀ x ∈ R, (outdeg E x : ℤ) = ∑ e ∈ E, if e.1 = x then (1 : ℤ) else 0 := by
    intro x _
    unfold outdeg
    rw [Finset.card_filter]
    simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hm : e.1 ∈ R
  · rw [if_pos hm, Finset.sum_eq_single e.1]
    · simp
    · intro x _ hne; simp [Ne.symm hne]
    · intro h; exact (h hm).elim
  · rw [if_neg hm]
    apply Finset.sum_eq_zero
    intro x hx
    have hne : e.1 ≠ x := fun h => hm (h ▸ hx)
    simp [hne]

private lemma sum_indeg_eq {U : Type} [DecidableEq U] (E : Finset (U × U)) (R : Finset U) :
    ∑ x ∈ R, (indeg E x : ℤ) = ∑ e ∈ E, if e.2 ∈ R then (1 : ℤ) else 0 := by
  have h1 : ∀ x ∈ R, (indeg E x : ℤ) = ∑ e ∈ E, if e.2 = x then (1 : ℤ) else 0 := by
    intro x _
    unfold indeg
    rw [Finset.card_filter]
    simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hm : e.2 ∈ R
  · rw [if_pos hm, Finset.sum_eq_single e.2]
    · simp
    · intro x _ hne; simp [Ne.symm hne]
    · intro h; exact (h hm).elim
  · rw [if_neg hm]
    apply Finset.sum_eq_zero
    intro x hx
    have hne : e.2 ≠ x := fun h => hm (h ▸ hx)
    simp [hne]

private def edgeVert {V : Type} : Node V × Node V → Finset V
  | (.src, .vin a) => {a}
  | (.vin v, .vout _) => {v}
  | (.vout u, .vin _) => {u}
  | (.vout b, .snk) => {b}
  | _ => ∅

private lemma edgeVert_card_le_one {V : Type} (e : Node V × Node V) :
    (edgeVert e).card ≤ 1 := by
  rcases e with ⟨x, y⟩
  cases x <;> cases y <;> simp [edgeVert]

private lemma cut_from_unreach {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B : Set V}
    {E : Finset (Node V × Node V)} (hE : IsFlow G A B E)
    (hunreach : ¬ Relation.ReflTransGen (res G A B E) .src .snk) :
    ∃ C : Finset V, C.card ≤ outdeg E .src ∧
      ∀ a ∈ A, ∀ b ∈ B, ∀ p : G.Walk a b, ∃ v ∈ C, v ∈ p.support := by
  classical
  let : Fintype (Node V) := Fintype.ofEquiv _ (nodeEquiv V)
  let R : Finset (Node V) := Finset.univ.filter (fun x => Relation.ReflTransGen (res G A B E) .src x)
  have hsrcR : (Node.src : Node V) ∈ R := by
    simp [R, Relation.ReflTransGen.refl]
  have hsnkR : (Node.snk : Node V) ∉ R := by
    simp [R, hunreach]
  have hclosed_arc : ∀ x y : Node V, arc G A B x y → x ∈ R → y ∉ R → (x, y) ∈ E := by
    intro x y ha hxR hyR
    by_contra hnot
    have hrx : Relation.ReflTransGen (res G A B E) .src x := (Finset.mem_filter.mp hxR).2
    have hry : Relation.ReflTransGen (res G A B E) .src y :=
      hrx.tail (Or.inl ⟨ha, hnot⟩)
    exact hyR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hry⟩)
  have hback_E : ∀ e ∈ E, e.2 ∈ R → e.1 ∈ R := by
    intro e he h2
    have hr2 : Relation.ReflTransGen (res G A B E) .src e.2 := (Finset.mem_filter.mp h2).2
    have hr1 : Relation.ReflTransGen (res G A B E) .src e.1 :=
      hr2.tail (Or.inr ⟨hE.1 e he, he⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1⟩
  let K : Finset (Node V × Node V) := E.filter (fun e => e.1 ∈ R ∧ e.2 ∉ R)
  have hK_card : K.card = outdeg E .src := by
    have hLHS : ∑ x ∈ R, net E x = (outdeg E .src : ℤ) := by
      rw [Finset.sum_eq_single .src]
      · unfold net; rw [indeg_src_eq_zero hE.1]; simp
      · intro x hxR hxsrc
        have hxsnk : x ≠ .snk := fun h => hsnkR (h ▸ hxR)
        unfold net; rw [hE.2 x hxsrc hxsnk]; ring
      · intro h; exact (h hsrcR).elim
    have hRHS : ∑ x ∈ R, net E x = (K.card : ℤ) := by
      calc ∑ x ∈ R, net E x
          = ∑ x ∈ R, (outdeg E x : ℤ) - ∑ x ∈ R, (indeg E x : ℤ) := by
              simp only [net, Finset.sum_sub_distrib]
        _ = (∑ e ∈ E, if e.1 ∈ R then (1 : ℤ) else 0) -
              (∑ e ∈ E, if e.2 ∈ R then (1 : ℤ) else 0) := by
              rw [sum_outdeg_eq, sum_indeg_eq]
        _ = ∑ e ∈ E, ((if e.1 ∈ R then (1 : ℤ) else 0) - (if e.2 ∈ R then (1 : ℤ) else 0)) := by
              rw [Finset.sum_sub_distrib]
        _ = ∑ e ∈ E, if e.1 ∈ R ∧ e.2 ∉ R then (1 : ℤ) else 0 := by
              apply Finset.sum_congr rfl
              intro e he
              by_cases h1 : e.1 ∈ R <;> by_cases h2 : e.2 ∈ R
              · simp [h1, h2]
              · simp [h1, h2]
              · exact (h1 (hback_E e he h2)).elim
              · simp [h1, h2]
        _ = (K.card : ℤ) := by
              unfold K
              rw [Finset.card_filter]
              simp
    omega
  let C : Finset V := K.biUnion edgeVert
  have hC_card : C.card ≤ outdeg E .src := by
    calc C.card ≤ ∑ e ∈ K, (edgeVert e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ K, 1 := Finset.sum_le_sum (fun e _ => edgeVert_card_le_one e)
      _ = K.card := by simp
      _ = outdeg E .src := hK_card
  refine ⟨C, hC_card, ?_⟩
  have hwalk : ∀ {a b : V} (p : G.Walk a b), b ∈ B → Node.vin a ∈ R →
      ∃ v ∈ C, v ∈ p.support := by
    intro a b p hb
    induction p with
    | @nil u =>
      intro hu_in
      by_cases hu_out : Node.vout u ∈ R
      · have he : (Node.vout u, Node.snk) ∈ K :=
          Finset.mem_filter.mpr ⟨hclosed_arc _ _ hb hu_out hsnkR, hu_out, hsnkR⟩
        exact ⟨u, Finset.mem_biUnion.mpr ⟨_, he, by simp [edgeVert]⟩, by simp⟩
      · have he : (Node.vin u, Node.vout u) ∈ K :=
          Finset.mem_filter.mpr ⟨hclosed_arc _ _ rfl hu_in hu_out, hu_in, hu_out⟩
        exact ⟨u, Finset.mem_biUnion.mpr ⟨_, he, by simp [edgeVert]⟩, by simp⟩
    | @cons u c b hadj q ih =>
      intro hu_in
      by_cases hu_out : Node.vout u ∈ R
      · by_cases hc_in : Node.vin c ∈ R
        · obtain ⟨v, hvC, hvq⟩ := ih hb hc_in
          exact ⟨v, hvC, List.mem_cons_of_mem u hvq⟩
        · have he : (Node.vout u, Node.vin c) ∈ K :=
            Finset.mem_filter.mpr ⟨hclosed_arc _ _ hadj hu_out hc_in, hu_out, hc_in⟩
          exact ⟨u, Finset.mem_biUnion.mpr ⟨_, he, by simp [edgeVert]⟩, by simp⟩
      · have he : (Node.vin u, Node.vout u) ∈ K :=
          Finset.mem_filter.mpr ⟨hclosed_arc _ _ rfl hu_in hu_out, hu_in, hu_out⟩
        exact ⟨u, Finset.mem_biUnion.mpr ⟨_, he, by simp [edgeVert]⟩, by simp⟩
  intro a ha b hb p
  by_cases ha_in : Node.vin a ∈ R
  · exact hwalk p hb ha_in
  · have he : (Node.src, Node.vin a) ∈ K :=
      Finset.mem_filter.mpr ⟨hclosed_arc _ _ ha hsrcR ha_in, hsrcR, ha_in⟩
    exact ⟨a, Finset.mem_biUnion.mpr ⟨_, he, by simp [edgeVert]⟩, p.start_mem_support⟩

/- ### Part 3: Flow decomposition into vertex-disjoint A-B paths -/

private def IsFlowChain {V : Type} [DecidableEq V] (G : SimpleGraph V) (A B : Set V)
    (E : Finset (Node V × Node V)) : List V → Prop
  | [] => False
  | [v] => (Node.vin v, Node.vout v) ∈ E
  | u :: v :: rest =>
      (Node.vin u, Node.vout u) ∈ E ∧ (Node.vout u, Node.vin v) ∈ E ∧
      IsFlowChain G A B E (v :: rest)

private lemma isFlowChain_mem_vin_vout {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {A B : Set V} {E : Finset (Node V × Node V)} :
    ∀ {L : List V}, IsFlowChain G A B E L → ∀ v ∈ L, (Node.vin v, Node.vout v) ∈ E
  | [], h => h.elim
  | [a], h => fun v hv => by rw [List.mem_singleton.mp hv]; exact h
  | u :: v :: rest, ⟨h1, _, hrest⟩ => fun w hw => by
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact h1
    · exact isFlowChain_mem_vin_vout hrest w hw'

private lemma isFlowChain_append_one {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {A B : Set V} {E : Finset (Node V × Node V)} :
    ∀ {L : List V} {u w : V},
      IsFlowChain G A B E L → L.getLast? = some u →
      (Node.vout u, Node.vin w) ∈ E → (Node.vin w, Node.vout w) ∈ E →
      IsFlowChain G A B E (L ++ [w])
  | [], _, _, h, _, _, _ => h.elim
  | [a], u, w, h, hlt, huv, hww => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hlt
    subst hlt
    exact ⟨h, huv, hww⟩
  | a :: b :: rest, u, w, ⟨h1, h2, hrest⟩, hlt, huv, hww => by
    have hlt' : (b :: rest).getLast? = some u := by simpa using hlt
    exact ⟨h1, h2, isFlowChain_append_one hrest hlt' huv hww⟩

private lemma isFlowChain_prev_mem {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {A B : Set V} {E : Finset (Node V × Node V)} :
    ∀ {L : List V} {x : V},
      IsFlowChain G A B E L → x ∈ L → L.head? ≠ some x →
      ∃ u ∈ L, u ≠ x ∧ (Node.vout u, Node.vin x) ∈ E ∧
        (L.Nodup → L.getLast? = some u → False)
  | [], _, h, _, _ => h.elim
  | [a], x, _, hx, hhd => by
    have hxa : x = a := List.mem_singleton.mp hx
    subst hxa; exact (hhd rfl).elim
  | a :: b :: rest, x, ⟨_, hab, hrest⟩, hx, hhd => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact (hhd rfl).elim
    · by_cases hxb : x = b
      · subst hxb
        refine ⟨a, List.mem_cons_self .., ?_, hab, ?_⟩
        · intro heq
          -- Wait: if a = x, then hhd already ruled out some x = some a!
          exact hhd (by simp [heq])
        · intro hnd hlast
          have hlast' : (x :: rest).getLast? = some a := by simpa using hlast
          have ha_mem : a ∈ x :: rest := List.mem_of_getLast? hlast'
          exact (List.nodup_cons.mp hnd).1 ha_mem
      · have hhd' : (b :: rest).head? ≠ some x := by simp [Ne.symm hxb]
        obtain ⟨u, huL, hux, huv, hnotlast⟩ := isFlowChain_prev_mem hrest hx' hhd'
        refine ⟨u, List.mem_cons_of_mem a huL, hux, huv, ?_⟩
        intro hnd hlast
        have hlast' : (b :: rest).getLast? = some u := by simpa using hlast
        exact hnotlast (List.nodup_cons.mp hnd).2 hlast'

private lemma chain_to_walk {V : Type} [DecidableEq V] {G : SimpleGraph V} {A B : Set V}
    {E : Finset (Node V × Node V)} (hE : ∀ e ∈ E, arc G A B e.1 e.2) :
    ∀ {L : List V} {a b : V},
      IsFlowChain G A B E L → L.head? = some a → L.getLast? = some b →
      ∃ p : G.Walk a b, p.support = L
  | [], _, _, h, _, _ => h.elim
  | [u], a, b, _, hhd, hlt => by
    simp only [List.head?_cons, Option.some.injEq] at hhd
    simp only [List.getLast?_singleton, Option.some.injEq] at hlt
    subst hhd; subst hlt
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | u :: v :: rest, a, b, ⟨_, huv, hrest⟩, hhd, hlt => by
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    have hlt' : (v :: rest).getLast? = some b := by simpa using hlt
    obtain ⟨q, hq⟩ := chain_to_walk hE hrest rfl hlt'
    have hadj : G.Adj u v := hE _ huv
    exact ⟨SimpleGraph.Walk.cons hadj q, by simp [hq]⟩

private def chainEdges {V : Type} [DecidableEq V] : List V → Finset (Node V × Node V)
  | [] => ∅
  | [v] => {(Node.vin v, Node.vout v)}
  | u :: v :: rest =>
      insert (Node.vin u, Node.vout u) (insert (Node.vout u, Node.vin v) (chainEdges (v :: rest)))

private lemma mem_chainEdges_of_mem {V : Type} [DecidableEq V] :
    ∀ {L : List V} {v : V}, v ∈ L → (Node.vin v, Node.vout v) ∈ chainEdges L
  | [], _, hv => by simp at hv
  | [x], v, hv => by
    simp only [List.mem_singleton] at hv
    subst hv; simp [chainEdges]
  | x :: y :: tail, v, hv => by
    rcases List.mem_cons.mp hv with rfl | hv'
    · simp [chainEdges]
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_chainEdges_of_mem hv'))

private lemma chainEdges_subset {V : Type} [DecidableEq V] {G : SimpleGraph V} {A B : Set V}
    {E : Finset (Node V × Node V)} :
    ∀ {L : List V}, IsFlowChain G A B E L → chainEdges L ⊆ E
  | [], h => h.elim
  | [v], h => by simpa [chainEdges, IsFlowChain] using h
  | u :: v :: rest, ⟨h1, h2, hrest⟩ => by
    intro e he
    simp only [chainEdges, Finset.mem_insert] at he
    rcases he with rfl | rfl | he'
    · exact h1
    · exact h2
    · exact chainEdges_subset hrest he'

private lemma chainEdges_node_mem {V : Type} [DecidableEq V] :
    ∀ {L : List V} {e : Node V × Node V}, e ∈ chainEdges L →
      (∃ u ∈ L, e.1 = Node.vin u ∨ e.1 = Node.vout u) ∧
      (∃ v ∈ L, e.2 = Node.vin v ∨ e.2 = Node.vout v)
  | [], _, h => (Finset.notMem_empty _ h).elim
  | [a], e, h => by
    simp only [chainEdges, Finset.mem_singleton] at h
    subst h
    exact ⟨⟨a, List.mem_cons_self .., Or.inl rfl⟩, ⟨a, List.mem_cons_self .., Or.inr rfl⟩⟩
  | u :: v :: rest, e, h => by
    simp only [chainEdges, Finset.mem_insert] at h
    rcases h with rfl | rfl | h'
    · exact ⟨⟨u, List.mem_cons_self .., Or.inl rfl⟩, ⟨u, List.mem_cons_self .., Or.inr rfl⟩⟩
    · exact ⟨⟨u, List.mem_cons_self .., Or.inr rfl⟩,
             ⟨v, List.mem_cons_of_mem u (List.mem_cons_self ..), Or.inl rfl⟩⟩
    · obtain ⟨⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩ := chainEdges_node_mem h'
      exact ⟨⟨a, List.mem_cons_of_mem u ha, hae⟩, ⟨b, List.mem_cons_of_mem u hb, hbe⟩⟩

private lemma chainEdges_deg {V : Type} [DecidableEq V] :
    ∀ {L : List V} {a b : V}, L.Nodup → L.head? = some a → L.getLast? = some b →
      ∀ x : Node V,
        outdeg (chainEdges L) x = (if ∃ v ∈ L, x = Node.vin v then 1 else 0) +
          (if ∃ v ∈ L, x = Node.vout v ∧ v ≠ b then 1 else 0) ∧
        indeg (chainEdges L) x = (if ∃ v ∈ L, x = Node.vout v then 1 else 0) +
          (if ∃ v ∈ L, x = Node.vin v ∧ v ≠ a then 1 else 0)
  | [], _, _, _, hhd, _ => by simp at hhd
  | [u], a, b, _, hhd, hlt => by
    simp only [List.head?_cons, Option.some.injEq] at hhd
    simp only [List.getLast?_singleton, Option.some.injEq] at hlt
    subst hhd; subst hlt
    intro x
    cases x with
    | vin w =>
      by_cases hw : w = u
      · subst hw; simp [chainEdges, outdeg, indeg, Finset.filter_singleton]
      · simp [chainEdges, outdeg, indeg, Finset.filter_singleton, hw, Ne.symm hw]
    | vout w =>
      by_cases hw : w = u
      · subst hw; simp [chainEdges, outdeg, indeg, Finset.filter_singleton]
      · simp [chainEdges, outdeg, indeg, Finset.filter_singleton, hw, Ne.symm hw]
    | _ => simp [chainEdges, outdeg, indeg, Finset.filter_singleton]
  | u :: v :: rest, a, b, hnd, hhd, hlt => by
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    have hlt' : (v :: rest).getLast? = some b := by simpa using hlt
    have ⟨hu_not, hnd'⟩ := List.nodup_cons.mp hnd
    have hub : u ≠ b := fun h => hu_not (h ▸ List.mem_of_getLast? hlt')
    have huv : u ≠ v := fun h => hu_not (h ▸ List.mem_cons_self ..)
    have hu_not_rest : u ∉ rest := fun h => hu_not (List.mem_cons_of_mem v h)
    have hnot1 : (Node.vout u, Node.vin v) ∉ chainEdges (v :: rest) := by
      intro hm
      obtain ⟨⟨w, hw, hw1⟩, _⟩ := chainEdges_node_mem hm
      rcases hw1 with h | h
      · simp at h
      · simp only [Node.vout.injEq] at h; exact hu_not (h ▸ hw)
    have hnot2 : (Node.vin u, Node.vout u) ∉ insert (Node.vout u, Node.vin v) (chainEdges (v :: rest)) := by
      intro hm
      rcases Finset.mem_insert.mp hm with h | h
      · simp at h
      · obtain ⟨⟨w, hw, hw1⟩, _⟩ := chainEdges_node_mem h
        rcases hw1 with h' | h'
        · simp only [Node.vin.injEq] at h'; exact hu_not (h' ▸ hw)
        · simp at h'
    have hih := chainEdges_deg hnd' rfl hlt'
    intro x
    have hce : chainEdges (u :: v :: rest) =
        insert (Node.vin u, Node.vout u) (insert (Node.vout u, Node.vin v) (chainEdges (v :: rest))) := rfl
    have hout : outdeg (chainEdges (u :: v :: rest)) x =
        outdeg (chainEdges (v :: rest)) x +
        (if x = Node.vout u then 1 else 0) + (if x = Node.vin u then 1 else 0) := by
      rw [hce, outdeg_insert_of_notMem _ hnot2, outdeg_insert_of_notMem _ hnot1]
    have hin : indeg (chainEdges (u :: v :: rest)) x =
        indeg (chainEdges (v :: rest)) x +
        (if x = Node.vin v then 1 else 0) + (if x = Node.vout u then 1 else 0) := by
      rw [hce, indeg_insert_of_notMem _ hnot2, indeg_insert_of_notMem _ hnot1]
    rw [hout, hin, (hih x).1, (hih x).2]
    cases x with
    | vin w =>
      by_cases hwu : w = u
      · subst hwu; simp [huv, hu_not_rest]
      · by_cases hwv : w = v
        · subst hwv; simp [Ne.symm huv]
        · simp [hwu, hwv]
    | vout w =>
      by_cases hwu : w = u
      · subst hwu; simp [huv, hu_not_rest, hub]
      · by_cases hwv : w = v
        · subst hwv
          by_cases hwb : w = b
          · subst hwb; simp [hwu]
          · simp [hwu, hwb]
        · simp [hwu, hwv]
    | _ => simp

private lemma outdeg_sdiff {U : Type} [DecidableEq U] {E P : Finset (U × U)}
    (hsub : P ⊆ E) (x : U) :
    outdeg (E \ P) x + outdeg P x = outdeg E x := by
  unfold outdeg
  have hEq : (E \ P).filter (fun e => e.1 = x) =
      E.filter (fun e => e.1 = x) \ P.filter (fun e => e.1 = x) := by
    ext e; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
  rw [hEq]
  exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter _ hsub)

private lemma indeg_sdiff {U : Type} [DecidableEq U] {E P : Finset (U × U)}
    (hsub : P ⊆ E) (x : U) :
    indeg (E \ P) x + indeg P x = indeg E x := by
  unfold indeg
  have hEq : (E \ P).filter (fun e => e.2 = x) =
      E.filter (fun e => e.2 = x) \ P.filter (fun e => e.2 = x) := by
    ext e; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
  rw [hEq]
  exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter _ hsub)

private lemma extract_path_from_flow {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B : Set V}
    {E : Finset (Node V × Node V)} (hE : IsFlow G A B E) (hpos : 0 < outdeg E .src) :
    ∃ (a b : V) (p : G.Walk a b) (E' : Finset (Node V × Node V)),
      a ∈ A ∧ b ∈ B ∧ p.IsPath ∧
      IsFlow G A B E' ∧ E' ⊆ E ∧ outdeg E' .src + 1 = outdeg E .src ∧
      (∀ v ∈ p.support, (Node.vin v, Node.vout v) ∈ E ∧ (Node.vin v, Node.vout v) ∉ E') := by
  classical
  -- Pick a₀ ∈ A with (.src, .vin a₀) ∈ E
  have hne_src : (E.filter (fun e => e.1 = Node.src)).Nonempty :=
    Finset.card_pos.mp hpos
  obtain ⟨⟨x₀, y₀⟩, he₀⟩ := hne_src
  rcases Finset.mem_filter.mp he₀ with ⟨he₀1, he₀2⟩
  dsimp only at he₀2
  subst he₀2
  have ha₀_arc := hE.1 _ he₀1
  cases y₀ with
  | vin a₀ =>
    have ha₀A : a₀ ∈ A := ha₀_arc
    have hsrc_a₀ : (Node.src, Node.vin a₀) ∈ E := he₀1
    have ha₀_out_pos : 0 < outdeg E (.vin a₀) := by
      rw [← hE.2 (.vin a₀) (by simp) (by simp)]
      exact Finset.card_pos.mpr ⟨(Node.src, Node.vin a₀), Finset.mem_filter.mpr ⟨hsrc_a₀, rfl⟩⟩
    have ha₀_edge : (Node.vin a₀, Node.vout a₀) ∈ E := by
      obtain ⟨⟨x, y⟩, he⟩ := Finset.card_pos.mp ha₀_out_pos
      rcases Finset.mem_filter.mp he with ⟨he1, he2⟩
      dsimp only at he2
      subst he2
      have ha := hE.1 _ he1
      cases y with
      | vout w =>
        simp only [arc] at ha
        subst ha; exact he1
      | _ => simp [arc] at ha
    -- Pick a maximum-length Nodup flow chain starting at a₀
    let Good (k : ℕ) : Prop :=
      ∃ L : List V, L.length = k ∧ L.Nodup ∧ IsFlowChain G A B E L ∧ L.head? = some a₀
    have hgood1 : Good 1 := ⟨[a₀], rfl, List.nodup_singleton a₀, ha₀_edge, rfl⟩
    have hbound : ∀ k, Good k → k ≤ Fintype.card V := by
      rintro k ⟨L, rfl, hnd, _, _⟩
      exact hnd.length_le_card
    let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter Good
    have h1S : 1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbound 1 hgood1)), hgood1⟩
    obtain ⟨kmax, hkmax_mem, hkmax_ge⟩ := S.exists_max_image id ⟨1, h1S⟩
    obtain ⟨L, hLlen, hLnd, hLchain, hLhd⟩ := (Finset.mem_filter.mp hkmax_mem).2
    have hLne : L ≠ [] := by intro h; rw [h] at hLhd; simp at hLhd
    have ⟨b, hb_last⟩ : ∃ b, L.getLast? = some b := by
      have aux : ∀ l : List V, l ≠ [] → ∃ b, l.getLast? = some b := by
        intro l
        induction l with
        | nil => intro h; exact (h rfl).elim
        | cons x xs ih =>
          intro _
          cases xs with
          | nil => exact ⟨x, rfl⟩
          | cons y ys =>
            obtain ⟨b, hb⟩ := ih (List.cons_ne_nil y ys)
            exact ⟨b, by simpa using hb⟩
      exact aux L hLne
    have hb_mem : b ∈ L := List.mem_of_getLast? hb_last
    have hb_vv : (Node.vin b, Node.vout b) ∈ E := isFlowChain_mem_vin_vout hLchain b hb_mem
    have hb_out_pos : 0 < outdeg E (.vout b) := by
      rw [← hE.2 (.vout b) (by simp) (by simp)]
      exact Finset.card_pos.mpr ⟨(Node.vin b, Node.vout b), Finset.mem_filter.mpr ⟨hb_vv, rfl⟩⟩
    obtain ⟨⟨xb, yb⟩, heb⟩ := Finset.card_pos.mp hb_out_pos
    rcases Finset.mem_filter.mp heb with ⟨heb1, heb2⟩
    dsimp only at heb2
    subst heb2
    have heb_arc := hE.1 _ heb1
    -- yb must be .snk (cannot be .vin w since either w ∈ L contradicts indeg ≤ 1 or w ∉ L contradicts maximality)
    cases yb with
    | snk =>
      have hbB : b ∈ B := heb_arc
      have hb_snk : (Node.vout b, Node.snk) ∈ E := heb1
      obtain ⟨p, hp_supp⟩ := chain_to_walk hE.1 hLchain hLhd hb_last
      have hp_path : p.IsPath := (SimpleGraph.Walk.isPath_def p).mpr (hp_supp ▸ hLnd)
      let P : Finset (Node V × Node V) :=
        insert (Node.src, Node.vin a₀) (insert (Node.vout b, Node.snk) (chainEdges L))
      have hP_sub : P ⊆ E := by
        intro e he
        simp only [P, Finset.mem_insert] at he
        rcases he with rfl | rfl | he'
        · exact hsrc_a₀
        · exact hb_snk
        · exact chainEdges_subset hLchain he'
      have hnot_snk : (Node.vout b, Node.snk) ∉ chainEdges L := by
        intro hm
        obtain ⟨_, ⟨_, _, h2⟩⟩ := chainEdges_node_mem hm
        rcases h2 with h | h <;> simp at h
      have hnot_src : (Node.src, Node.vin a₀) ∉ insert (Node.vout b, Node.snk) (chainEdges L) := by
        intro hm
        rcases Finset.mem_insert.mp hm with h | h
        · simp at h
        · obtain ⟨⟨_, _, h1⟩, _⟩ := chainEdges_node_mem h
          rcases h1 with h' | h' <;> simp at h'
      have hP_deg : ∀ x : Node V,
          outdeg P x = (if x = Node.src then 1 else 0) +
            (if ∃ v ∈ L, x = Node.vin v then 1 else 0) +
            (if ∃ v ∈ L, x = Node.vout v then 1 else 0) ∧
          indeg P x = (if x = Node.snk then 1 else 0) +
            (if ∃ v ∈ L, x = Node.vin v then 1 else 0) +
            (if ∃ v ∈ L, x = Node.vout v then 1 else 0) := by
        intro x
        have hch := chainEdges_deg hLnd hLhd hb_last x
        have hout : outdeg P x = outdeg (chainEdges L) x +
            (if x = Node.vout b then 1 else 0) + (if x = Node.src then 1 else 0) := by
          unfold P
          rw [outdeg_insert_of_notMem _ hnot_src, outdeg_insert_of_notMem _ hnot_snk]
        have hin : indeg P x = indeg (chainEdges L) x +
            (if x = Node.snk then 1 else 0) + (if x = Node.vin a₀ then 1 else 0) := by
          unfold P
          rw [indeg_insert_of_notMem _ hnot_src, indeg_insert_of_notMem _ hnot_snk]
        rw [hout, hin, hch.1, hch.2]
        have ha₀_mem : a₀ ∈ L := List.mem_of_head? hLhd
        cases x with
        | src => simp
        | snk => simp
        | vin w =>
          by_cases hwa : w = a₀
          · subst hwa; simp [ha₀_mem]
          · simp [hwa]
        | vout w =>
          by_cases hwb : w = b
          · subst hwb; simp [hb_mem]
          · simp [hwb]
      let E' : Finset (Node V × Node V) := E \ P
      refine ⟨a₀, b, p, E', ha₀A, hbB, hp_path, ⟨?_, ?_⟩, Finset.sdiff_subset, ?_, ?_⟩
      · intro e he; exact hE.1 e (Finset.sdiff_subset he)
      · intro x hx1 hx2
        change indeg (E \ P) x = outdeg (E \ P) x
        have ho := outdeg_sdiff hP_sub x
        have hi := indeg_sdiff hP_sub x
        have hcons := hE.2 x hx1 hx2
        have hpd := hP_deg x
        simp only [hx1, hx2, ite_false, zero_add] at hpd
        omega
      · change outdeg (E \ P) .src + 1 = outdeg E .src
        have ho := outdeg_sdiff hP_sub .src
        have hps := (hP_deg .src).1
        simp only [ite_true] at hps
        have h0 : ¬ ∃ v ∈ L, (Node.src : Node V) = Node.vin v := by simp
        have h1 : ¬ ∃ v ∈ L, (Node.src : Node V) = Node.vout v := by simp
        simp only [h0, h1, ite_false, add_zero] at hps
        omega
      · intro v hv
        rw [hp_supp] at hv
        refine ⟨isFlowChain_mem_vin_vout hLchain v hv, ?_⟩
        intro hm
        have hmem_P : (Node.vin v, Node.vout v) ∈ P :=
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_chainEdges_of_mem hv))
        exact (Finset.mem_sdiff.mp hm).2 hmem_P
    | vin w =>
      -- Contradiction: either w ∈ L (violates indeg ≤ 1) or w ∉ L (violates maximality of kmax)
      by_cases hwL : w ∈ L
      · by_cases hwa : w = a₀
        · subst hwa
          have h2 : 2 ≤ indeg E (.vin w) := by
            unfold indeg
            have hsub : {(Node.src, Node.vin w), (Node.vout b, Node.vin w)} ⊆
                E.filter (fun e => e.2 = Node.vin w) := by
              intro e he
              simp only [Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨hsrc_a₀, rfl⟩
              · exact Finset.mem_filter.mpr ⟨heb1, rfl⟩
            have hcard2 : ({(Node.src, Node.vin w), (Node.vout b, Node.vin w)} :
                Finset (Node V × Node V)).card = 2 := by
              rw [Finset.card_pair]; simp
            exact hcard2 ▸ Finset.card_le_card hsub
          have h1 := indeg_vin_le_one hE w
          omega
        · have hhd_ne : L.head? ≠ some w := by rw [hLhd]; simp [Ne.symm hwa]
          obtain ⟨u, _, _, huv, hnotlast⟩ := isFlowChain_prev_mem hLchain hwL hhd_ne
          have hub : u ≠ b := fun h => hnotlast hLnd (h ▸ hb_last)
          have h2 : 2 ≤ indeg E (.vin w) := by
            unfold indeg
            have hsub : {(Node.vout u, Node.vin w), (Node.vout b, Node.vin w)} ⊆
                E.filter (fun e => e.2 = Node.vin w) := by
              intro e he
              simp only [Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨huv, rfl⟩
              · exact Finset.mem_filter.mpr ⟨heb1, rfl⟩
            have hcard2 : ({(Node.vout u, Node.vin w), (Node.vout b, Node.vin w)} :
                Finset (Node V × Node V)).card = 2 := by
              rw [Finset.card_pair]; simp [hub]
            exact hcard2 ▸ Finset.card_le_card hsub
          have h1 := indeg_vin_le_one hE w
          omega
      · have hw_out_pos : 0 < outdeg E (.vin w) := by
          rw [← hE.2 (.vin w) (by simp) (by simp)]
          exact Finset.card_pos.mpr ⟨(Node.vout b, Node.vin w), Finset.mem_filter.mpr ⟨heb1, rfl⟩⟩
        have hw_edge : (Node.vin w, Node.vout w) ∈ E := by
          obtain ⟨⟨x, y⟩, he⟩ := Finset.card_pos.mp hw_out_pos
          rcases Finset.mem_filter.mp he with ⟨he1, he2⟩
          dsimp only at he2
          subst he2
          have ha := hE.1 _ he1
          cases y with
          | vout z => simp only [arc] at ha; subst ha; exact he1
          | _ => simp [arc] at ha
        have hgood_next : Good (kmax + 1) := by
          refine ⟨L ++ [w], by simp [hLlen], ?_,
            isFlowChain_append_one hLchain hb_last heb1 hw_edge, ?_⟩
          · rw [List.nodup_append]
            refine ⟨hLnd, List.nodup_singleton w, fun x hx y hy => ?_⟩
            rw [List.mem_singleton.mp hy]
            exact fun h => hwL (h ▸ hx)
          · cases L with
            | nil => exact (hLne rfl).elim
            | cons x rest => simpa using hLhd
        have hmem_S : kmax + 1 ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbound _ hgood_next)), hgood_next⟩
        have hle := hkmax_ge (kmax + 1) hmem_S
        simp only [id_eq] at hle
        omega
    | _ => simp [arc] at heb_arc
  | _ => simp [arc] at ha₀_arc

private lemma flow_decomp {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B : Set V} :
    ∀ (k : ℕ) (E : Finset (Node V × Node V)),
      IsFlow G A B E → outdeg E .src = k →
      let paths : Set (Finset V) := {s | ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b,
        p.IsPath ∧ p.support.toFinset = s}
      ∃ F : Finset (Finset V),
        (↑F ⊆ paths) ∧
        (F : Set (Finset V)).Pairwise Disjoint ∧
        F.card = k ∧
        ∀ s ∈ F, ∀ v ∈ s, (Node.vin v, Node.vout v) ∈ E
  | 0, E, _, _ => ⟨∅, by simp, by simp, rfl, by simp⟩
  | k + 1, E, hE, hval => by
    obtain ⟨a, b, p, E', ha, hb, hp, hE', hsub, hval', hvv⟩ :=
      extract_path_from_flow hE (by omega)
    have hvalE' : outdeg E' .src = k := by omega
    obtain ⟨F', hF'_sub, hF'_disj, hF'_card, hF'_vv⟩ := flow_decomp k E' hE' hvalE'
    let s : Finset V := p.support.toFinset
    have hs_disj : ∀ t ∈ F', Disjoint s t := by
      intro t ht
      rw [Finset.disjoint_left]
      intro v hvs hvt
      have hv1 := (hvv v (List.mem_toFinset.mp hvs)).2
      have hv2 := hF'_vv t ht v hvt
      exact hv1 hv2
    have hs_notMem : s ∉ F' := by
      intro hmem
      have ha_s : a ∈ s := List.mem_toFinset.mpr p.start_mem_support
      exact (Finset.disjoint_left.mp (hs_disj s hmem) ha_s ha_s).elim
    refine ⟨insert s F', ?_, ?_, ?_, ?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact ⟨a, ha, b, hb, p, hp, rfl⟩
      · exact hF'_sub ht'
    · rw [Finset.coe_insert, Set.pairwise_insert]
      exact ⟨hF'_disj, fun t ht _ => ⟨hs_disj t ht, (hs_disj t ht).symm⟩⟩
    · rw [Finset.card_insert_of_notMem hs_notMem, hF'_card]
    · intro t ht v hv
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact (hvv v (List.mem_toFinset.mp hv)).1
      · exact hsub (hF'_vv t ht' v hv)

end Erdos599R2H2

theorem vertex : H2 := by
  classical
  intro V _ _ G A B paths
  let : Fintype (Erdos599R2H2.Node V) := Fintype.ofEquiv _ (Erdos599R2H2.nodeEquiv V)
  let Flows : Finset (Finset (Erdos599R2H2.Node V × Erdos599R2H2.Node V)) :=
    Finset.univ.filter (Erdos599R2H2.IsFlow G A B)
  have hne : Flows.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Erdos599R2H2.isFlow_empty G A B⟩⟩
  obtain ⟨E, hE_mem, hE_max⟩ := Flows.exists_max_image (fun E => Erdos599R2H2.outdeg E .src) hne
  have hE : Erdos599R2H2.IsFlow G A B E := (Finset.mem_filter.mp hE_mem).2
  have hunreach : ¬ Relation.ReflTransGen (Erdos599R2H2.res G A B E) .src .snk := by
    intro hreach
    obtain ⟨E', hE', hval'⟩ := Erdos599R2H2.augment_flow hE hreach
    have hE'_mem : E' ∈ Flows := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE'⟩
    have hle := hE_max E' hE'_mem
    omega
  obtain ⟨C, hC_card, hC_hit⟩ := Erdos599R2H2.cut_from_unreach hE hunreach
  obtain ⟨F, hF_sub, hF_disj, hF_card, _⟩ := Erdos599R2H2.flow_decomp (Erdos599R2H2.outdeg E .src) E hE rfl
  refine ⟨F, C, hF_sub, hF_disj, hF_card ▸ hC_card, ?_⟩
  rintro s ⟨a, ha, b, hb, p, _, rfl⟩
  obtain ⟨v, hvC, hvp⟩ := hC_hit a ha b hb p
  exact ⟨v, hvC, List.mem_toFinset.mpr hvp⟩

end JoinMenger


open Finset OMA.S_opg_packing_t_joins

-- Connected branch sets lift through contraction. A fibre is marked when its terminal count is odd.
private theorem lift_conn {W V : Type} (G : SimpleGraph W) (H : SimpleGraph V) (q : W → V)
    (fib : ∀ a, (G.induce {w | q w = a}).Connected)
    (edge : ∀ a b, H.Adj a b → ∃ x y, q x = a ∧ q y = b ∧ G.Adj x y)
    (S : Set V) (hS : (H.induce S).Connected) :
    (G.induce (q ⁻¹' S)).Connected := by
  classical
  let f (a : V) := Classical.choice (fib a).nonempty
  have hf (a : V) : q (f a).val = a := (f a).property
  let rep (a : S) : q ⁻¹' S := ⟨(f a.val).val, by
    change q (f a.val).val ∈ S
    rw [hf]
    exact a.property⟩
  have same (a : S) (x y : q ⁻¹' S) (hx : q x.val = a.val) (hy : q y.val = a.val) :
      (G.induce (q ⁻¹' S)).Reachable x y := by
    have h := (fib a.val) ⟨x.val,hx⟩ ⟨y.val,hy⟩
    have sub : {w | q w = a.val} ⊆ q ⁻¹' S := fun w hw =>
      show q w ∈ S by simpa only [show q w = a.val from hw] using a.property
    exact h.map (G.induceHomOfLE sub).toHom
  have step (a b : S) (hadj : (H.induce S).Adj a b) :
      (G.induce (q ⁻¹' S)).Reachable (rep a) (rep b) := by
    obtain ⟨x,y,hx,hy,hxy⟩ := edge _ _ hadj
    let x' : q ⁻¹' S := ⟨x,show q x ∈ S by rw [hx]; exact a.property⟩
    let y' : q ⁻¹' S := ⟨y,show q y ∈ S by rw [hy]; exact b.property⟩
    have adj : (G.induce (q ⁻¹' S)).Adj x' y' := hxy
    exact (same a _ x' (hf a.val) hx).trans (adj.reachable.trans (same b y' _ hy (hf b.val)))
  have chain (a b : S) : (G.induce (q ⁻¹' S)).Reachable (rep a) (rep b) := by
    have path := ((H.induce S).reachable_iff_reflTransGen a b).mp (hS a b)
    induction path with
    | refl => rfl
    | tail _ e ih => exact ih.trans (step _ _ e)
  have : Nonempty (q ⁻¹' S) := hS.nonempty.map rep
  refine ⟨?_⟩
  intro x y
  let a : S := ⟨q x.val,x.property⟩
  let b : S := ⟨q y.val,y.property⟩
  exact (same a x _ rfl (hf a.val)).trans ((chain a b).trans (same b _ y (hf b.val) rfl))

private theorem marked_fibres {W V : Type} [DecidableEq V] (q : W → V)
    (T : Finset W) (B : Finset V) :
    Odd (T.filter (fun w => q w ∈ B)).card ↔
      Odd (B.filter (fun v => Odd (T.filter (fun w => q w = v)).card)).card := by
  classical
  rw [← sum_card_fiberwise_eq_card_filter]
  exact odd_sum_iff_odd_card_odd _

private def badModel {W : Type} [DecidableEq W] (G : SimpleGraph W) (T : Finset W) : Prop :=
  ∃ B : Fin 5 → Finset W, Pairwise (fun i j => Disjoint (B i) (B j)) ∧
    (∀ i, (G.induce (B i : Set W)).Connected) ∧
    (∀ i, Odd (B i ∩ T).card ↔ i ≠ 1) ∧
    (∀ i j : Fin 5, i.val < 2 → 2 ≤ j.val → ∃ a ∈ B i, ∃ b ∈ B j, G.Adj a b)

private theorem lift_model {W V : Type} [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V]
    (G : SimpleGraph W) (H : SimpleGraph V) (q : W → V)
    (fib : ∀ a, (G.induce {w | q w = a}).Connected)
    (edge : ∀ a b, H.Adj a b → ∃ x y, q x = a ∧ q y = b ∧ G.Adj x y)
    (T : Finset W) :
    badModel H (univ.filter (fun a => Odd (T.filter (fun x => q x = a)).card)) → badModel G T := by
  classical
  rintro ⟨B,hd,hc,hp,ha⟩
  let liftB (i : Fin 5) := univ.filter (fun x => q x ∈ B i)
  have memB (i x) : x ∈ liftB i ↔ q x ∈ B i := by simp [liftB]
  refine ⟨liftB,?_,?_,?_,?_⟩
  · intro i j hij
    exact disjoint_left.mpr fun x hx hx' => disjoint_left.mp (hd hij) ((memB _ _).mp hx)
      ((memB _ _).mp hx')
  · intro i
    have eqB : (liftB i : Set W) = q ⁻¹' (B i : Set V) := Set.ext fun x => memB i x
    rw [eqB]
    exact lift_conn G H q fib edge _ (hc i)
  · intro i
    have eqB : liftB i ∩ T = T.filter (fun x => q x ∈ B i) := by
      ext x
      simp [liftB,and_comm]
    rw [eqB,marked_fibres]
    convert hp i using 3
    ext v
    simp
  · intro i j hi hj
    obtain ⟨a,ha,b,hb,hadj⟩ := ha i j hi hj
    obtain ⟨x,y,hx,hy,hxy⟩ := edge _ _ hadj
    exact ⟨x,(memB _ _).mpr (hx ▸ ha),y,(memB _ _).mpr (hy ▸ hb),hxy⟩



-- Graphs and cuts induced by endpoint maps. Contraction discards precisely the loops it creates.
private def supportG {W F : Type} (ends : F → Sym2 W) : SimpleGraph W :=
  SimpleGraph.fromRel fun u v => ∃ e, ends e = s(u,v)

private theorem adj_iff_edge {W F : Type} (ends : F → Sym2 W) (a b : W) :
    (supportG ends).Adj a b ↔ a ≠ b ∧ ∃ e, ends e = s(a,b) := by
  change (_ ∧ (_ ∨ _)) ↔ _
  constructor
  · rintro ⟨h,h'|⟨e,he⟩⟩
    · exact ⟨h,h'⟩
    · exact ⟨h,e,he.trans Sym2.eq_swap⟩
  · exact fun ⟨h,h'⟩ => ⟨h,Or.inl h'⟩

private def survives {W V F : Type} (ends : F → Sym2 W) (q : W → V) (e : F) : Prop :=
  ¬ ((ends e).map q).IsDiag

private def contracted {W V F : Type} (ends : F → Sym2 W) (q : W → V)
    (e : {e // survives ends q e}) : Sym2 V := (ends e.val).map q

private theorem crossing {W F : Type} [Fintype F] (ends : F → Sym2 W) (e : F) (X : Finset W)
    (a b : W) (he : ends e = s(a,b)) :
    e ∈ cutSet ends X ↔ ¬ (a ∈ X ↔ b ∈ X) := by
  classical
  simp only [cutSet, mem_filter, mem_univ, true_and, he, Sym2.eq_iff]
  constructor
  · rintro ⟨u,v,⟨rfl,rfl⟩|⟨rfl,rfl⟩,hu,hv⟩ <;> tauto
  · intro h
    by_cases ha : a ∈ X
    · exact ⟨a,b,Or.inl ⟨rfl,rfl⟩,ha,fun hb => h (iff_of_true ha hb)⟩
    · exact ⟨b,a,Or.inr ⟨rfl,rfl⟩,by tauto,ha⟩

private theorem lift_edge {W V F : Type} (ends : F → Sym2 W) (q : W → V)
    (a b : V) (h : (supportG (contracted ends q)).Adj a b) :
    ∃ x y, q x = a ∧ q y = b ∧ (supportG ends).Adj x y := by
  obtain ⟨hn,e,he⟩ := (adj_iff_edge _ _ _).mp h
  obtain ⟨⟨x,y⟩,hxy⟩ := Sym2.mk_surjective (ends e.val)
  change s(x,y) = ends e.val at hxy
  simp only [contracted, ← hxy, Sym2.map_mk, Sym2.eq_iff] at he
  rcases he with ⟨hx,hy⟩|⟨hx,hy⟩
  · refine ⟨x,y,hx,hy,(adj_iff_edge _ _ _).2 ⟨?_,e.val,hxy.symm⟩⟩
    rintro rfl
    exact hn (hx.symm.trans hy)
  · refine ⟨y,x,hy,hx,(adj_iff_edge _ _ _).2 ⟨?_,e.val,hxy.symm.trans Sym2.eq_swap⟩⟩
    rintro rfl
    exact hn (hy.symm.trans hx)

private theorem lift_cut {W V F : Type} [Fintype W] [Fintype F] (ends : F → Sym2 W) (q : W → V)
    [Fintype {e // survives ends q e}] [DecidableEq V] (Y : Finset V) :
    (cutSet (contracted ends q) Y).map (Function.Embedding.subtype _) =
        cutSet ends (univ.filter (fun w => q w ∈ Y)) := by
  classical
  ext e
  obtain ⟨⟨a,b⟩,hab⟩ := Sym2.mk_surjective (ends e)
  change s(a,b) = ends e at hab
  rw [mem_map, crossing ends e _ _ _ hab.symm]
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨e',he,rfl⟩
    change s(a,b) = ends e'.val at hab
    exact (crossing (contracted ends q) e' Y _ _ (by simp [contracted, ← hab])).mp he
  · intro h
    have good : survives ends q e := by
      simp only [survives, ← hab, Sym2.map_mk, Sym2.mk_isDiag_iff]
      rintro eq
      exact h (by rw [eq])
    refine ⟨⟨e,good⟩,?_,rfl⟩
    exact (crossing (contracted ends q) _ Y _ _ (by simp [contracted, ← hab])).mpr h

private theorem contracted_card_cut {W V F : Type} [Fintype W] [Fintype F] [DecidableEq W]
    [Fintype V] [DecidableEq V] (ends : F → Sym2 W) (q : W → V) [Fintype {e // survives ends q e}]
    (T : Finset W) (k : ℕ) (hk : ∀ X : Finset W, Odd (X ∩ T).card → k ≤ (cutSet ends X).card)
    (hf : ∀ Y : Finset V, Odd (T.filter (fun w => q w ∈ Y)).card ↔
      Odd (Y.filter (fun v => Odd (T.filter (fun w => q w = v)).card)).card) :
    ∀ Y : Finset V, Odd (Y ∩ univ.filter (fun v => Odd (T.filter (fun w => q w = v)).card)).card →
      k ≤ (cutSet (contracted ends q) Y).card := by
  classical
  intro Y h
  rw [← card_map (Function.Embedding.subtype _), lift_cut]
  apply hk
  have eqs : (univ.filter (fun w => q w ∈ Y)) ∩ T = T.filter (fun w => q w ∈ Y) := by
    ext; simp [and_comm]
  rw [eqs,hf]
  convert h using 2
  ext
  simp

private def collapse {W : Type} [DecidableEq W] (X : Finset W) (w : W) : Option X :=
  if h : w ∈ X then some ⟨w,h⟩ else none

private theorem collapse_none {W : Type} [DecidableEq W] (X : Finset W) (w : W) :
    collapse X w = none ↔ w ∉ X := by by_cases h : w ∈ X <;> simp [collapse,h]

private theorem collapse_some {W : Type} [DecidableEq W] (X : Finset W) (w : W) (a : X) :
    collapse X w = some a ↔ w = a.val := by
  by_cases h : w ∈ X
  · simp [collapse,h,Subtype.ext_iff]
  · have hn : w ≠ a.val := fun hw => h (hw ▸ a.property)
    simp [collapse,h,hn]

private theorem fibres_connected {W : Type} [DecidableEq W] (G : SimpleGraph W) (X : Finset W)
    (h : (G.induce ((X : Set W)ᶜ)).Connected) :
    ∀ a, (G.induce {w | collapse X w = a}).Connected := by
  rintro (_|a)
  · have eqs : {w | collapse X w = none} = (X : Set W)ᶜ := Set.ext fun w => collapse_none X w
    rwa [eqs]
  · have heq : {w | collapse X w = some a} = ({a.val} : Set W) :=
      Set.ext fun w => collapse_some X w a
    rw [heq]
    exact SimpleGraph.Connected.of_subsingleton

private def Packing {W F : Type} (ends : F → Sym2 W) (T : Finset W) (k : ℕ) :=
  ∃ S : Fin k → Finset F, (∀ i, IsTJoin ends T (S i)) ∧ Pairwise (fun i j => Disjoint (S i) (S j))

private def BoundaryPacking {W F : Type} [Fintype F] [DecidableEq W] (ends : F → Sym2 W)
    (T X : Finset W) (k : ℕ) : Prop :=
  ∃ P : Fin k → Finset F, Pairwise (fun i j => Disjoint (P i) (P j)) ∧
    (∀ i, ∃ e ∈ cutSet ends X, e ∈ P i) ∧ (∀ i e, e ∈ P i → ∃ w ∈ ends e, w ∈ X) ∧
    (∀ i v, v ∈ X → (Odd ((P i).filter (fun e => v ∈ ends e)).card ↔ v ∈ T))

private noncomputable def marks {W V : Type} [Fintype V] [DecidableEq V] (q : W → V)
    (T : Finset W) : Finset V := univ.filter fun v => Odd (T.filter (fun w => q w = v)).card

private theorem mark_some {W : Type} [DecidableEq W] (T X : Finset W) (a : X) :
    some a ∈ marks (collapse X) T ↔ a.val ∈ T := by
  classical
  have h : T.filter (fun w => collapse X w = some a) = ({a.val} : Finset W).filter (fun w => w ∈ T) := by
    ext w
    simp [collapse_some, and_comm]
  simp only [marks,mem_filter,mem_univ,true_and,h]
  by_cases ha : a.val ∈ T <;> simp [ha,filter_singleton]

private theorem mark_none {W : Type} [DecidableEq W] (T X : Finset W)
    (ht : Even T.card) (hx : Odd (X ∩ T).card) : none ∈ marks (collapse X) T := by
  classical
  have h : T.filter (fun w => collapse X w = none) = T \ X := by
    ext; simp [collapse_none]
  have hc := card_sdiff_add_card_inter T X
  simp only [marks,mem_filter,mem_univ,true_and,h,Nat.odd_iff]
  rw [inter_comm,Nat.odd_iff] at hx
  rw [Nat.even_iff] at ht
  omega

private theorem degree_iff {W F : Type} [DecidableEq W] (ends : F → Sym2 W)
    (T : Finset W) (J : Finset F) (h : IsTJoin ends T J) (v : W) :
    Odd (J.filter (fun e => v ∈ ends e)).card ↔ v ∈ T := by
  have hh : IsTJoin ends T J ↔ ∀ w, Odd (J.filter (fun e => w ∈ ends e)).card ↔ w ∈ T := by
    unfold IsTJoin
    refine forall_congr' fun w => ?_
    apply Iff.of_eq
    apply congrArg (fun s : Finset F => Odd s.card ↔ w ∈ T)
    exact filter_congr_decidable _ _ _
  exact hh.mp h v

private theorem to_boundary {W F : Type} [Fintype F] [DecidableEq W] (ends : F → Sym2 W)
    (T X : Finset W) (k : ℕ) (ht : Even T.card) (hx : Odd (X ∩ T).card)
    (h : Packing (contracted ends (collapse X)) (marks (collapse X) T) k) :
    BoundaryPacking ends T X k := by
  classical
  let q := collapse X
  let inc := Function.Embedding.subtype (survives ends q)
  obtain ⟨S,hj,hd⟩ := h
  let P := fun i => (S i).map inc
  refine ⟨P,fun i j hij => (disjoint_map inc).2 (hd hij),?_,?_,?_⟩
  · intro i
    have hodd := (degree_iff _ _ _ (hj i) none).2 (mark_none T X ht hx)
    obtain ⟨e,he⟩ := card_pos.mp hodd.pos
    have hmem : none ∈ (ends e.val).map q := (Finset.mem_filter.mp he).2
    have good := e.property
    obtain ⟨⟨a,b⟩,hab⟩ := Sym2.mk_surjective (ends e.val)
    change s(a,b) = ends e.val at hab
    have ne : q a ≠ q b := by simpa [survives,← hab] using good
    simp only [← hab,Sym2.map_mk,Sym2.mem_iff] at hmem
    refine ⟨e.val,(crossing ends _ X _ _ hab.symm).2 ?_,mem_map_of_mem inc (Finset.mem_filter.mp he).1⟩
    intro iff
    have eq : q a = none ↔ q b = none := by simpa only [q,collapse_none] using iff.not
    rcases hmem with ha|hb
    · exact ne (ha.symm.trans (eq.mp ha.symm).symm)
    · exact ne ((eq.mpr hb.symm).trans hb)
  · intro i e he
    obtain ⟨f,hf,rfl⟩ := mem_map.mp he
    obtain ⟨⟨a,b⟩,hab⟩ := Sym2.mk_surjective (ends f.val)
    change s(a,b) = ends f.val at hab
    have ne : q a ≠ q b := by simpa [survives,← hab] using f.property
    change ∃ w ∈ ends f.val, w ∈ X
    rw [← hab]
    by_cases ha : a ∈ X
    · exact ⟨a,Sym2.mem_mk_left _ _,ha⟩
    · refine ⟨b,Sym2.mem_mk_right _ _,?_⟩
      by_contra hb
      exact ne (((collapse_none _ _).2 ha).trans ((collapse_none _ _).2 hb).symm)
  · intro i v hv
    let a : X := ⟨v,hv⟩
    have memEq (e : {e // survives ends q e}) : some a ∈ contracted ends q e ↔ v ∈ ends e.val := by
      simp only [contracted, Sym2.mem_map, q,collapse_some]
      simp [a]
    have hEq : ((P i).filter (fun e => v ∈ ends e)) =
        ((S i).filter (fun e => some a ∈ contracted ends q e)).map inc := by
      ext e
      simp only [P, mem_filter, mem_map, memEq]
      constructor
      · rintro ⟨⟨f,hf,rfl⟩,he⟩
        exact ⟨f,⟨hf,he⟩,rfl⟩
      · rintro ⟨f,⟨hf,he⟩,rfl⟩
        exact ⟨⟨f,hf,rfl⟩,he⟩
    rw [hEq,card_map,← mark_some T X a]
    exact degree_iff _ _ _ (hj i) (some a)



-- On a tight cut, the crossing edges index each packing. Match these indices before gluing.
private theorem transversal {F : Type} (C : Finset F) (k : ℕ) (hC : C.card = k)
    (P : Fin k → Finset F) (hP : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hh : ∀ i, ∃ e ∈ C, e ∈ P i) :
    ∃ π : Fin k ≃ C, ∀ i (e : C), e.val ∈ P i ↔ e = π i := by
  classical
  choose p pc hp using hh
  let f : Fin k → C := fun i => ⟨p i,pc i⟩
  have hinj : Function.Injective f := by
    intro i j he
    by_contra hij
    exact disjoint_left.mp (hP hij) (hp i) (by rw [show p i = p j from congrArg Subtype.val he]; exact hp j)
  have hf : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2
    ⟨hinj, by simp [hC]⟩
  refine ⟨Equiv.ofBijective f hf,?_⟩
  intro i e
  obtain ⟨j,rfl⟩ := hf.2 e
  change p j ∈ P i ↔ f j = f i
  constructor
  · intro h
    by_contra h'
    exact disjoint_left.mp (hP (fun eq => h' (congrArg f eq))) (hp j) h
  · intro h
    simpa only [hinj h] using hp i

private theorem aligned {F : Type} (C : Finset F) (k : ℕ) (hC : C.card = k)
    (P Q : Fin k → Finset F) (hp : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hq : Pairwise (fun i j => Disjoint (Q i) (Q j)))
    (hp' : ∀ i, ∃ e ∈ C, e ∈ P i) (hq' : ∀ j, ∃ e ∈ C, e ∈ Q j) :
    ∃ π : Equiv.Perm (Fin k), ∀ i e, e ∈ C → (e ∈ P i ↔ e ∈ Q (π i)) := by
  obtain ⟨p,p'⟩ := transversal C k hC P hp hp'
  obtain ⟨q,q'⟩ := transversal C k hC Q hq hq'
  refine ⟨p.trans q.symm,?_⟩
  intro i e he
  rw [p' i ⟨e,he⟩, q' _ ⟨e,he⟩]
  simp

private theorem glue {W F : Type} [Fintype F] [DecidableEq W] (ends : F → Sym2 W)
    (T X : Finset W) (k : ℕ) (hC : (cutSet ends X).card = k)
    (P Q : Fin k → Finset F) (hp : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hq : Pairwise (fun i j => Disjoint (Q i) (Q j)))
    (hp' : ∀ i, ∃ e ∈ cutSet ends X, e ∈ P i) (hq' : ∀ j, ∃ e ∈ cutSet ends X, e ∈ Q j)
    (ps : ∀ i e, e ∈ P i → ∃ w ∈ ends e, w ∈ X)
    (qs : ∀ j e, e ∈ Q j → ∃ w ∈ ends e, w ∉ X)
    (pp : ∀ i v, v ∈ X → (Odd ((P i).filter (fun e => v ∈ ends e)).card ↔ v ∈ T))
    (qp : ∀ j v, v ∉ X → (Odd ((Q j).filter (fun e => v ∈ ends e)).card ↔ v ∈ T)) :
    ∃ S : Fin k → Finset F, (∀ i, IsTJoin ends T (S i)) ∧
      Pairwise (fun i j => Disjoint (S i) (S j)) := by
  classical
  obtain ⟨π,hπ⟩ := aligned _ k hC P Q hp hq hp' hq'
  have crosses (e : F) (v w : W) (hv : v ∈ ends e) (hw : w ∈ ends e) (h₁ : v ∈ X)
      (h₂ : w ∉ X) : e ∈ cutSet ends X := by
    obtain ⟨⟨a,b⟩,hab⟩ := Sym2.mk_surjective (ends e)
    change s(a,b) = ends e at hab
    simp only [← hab,Sym2.mem_iff] at hv hw
    simp only [cutSet, mem_filter, mem_univ, true_and]
    refine ⟨v,w,?_,h₁,h₂⟩
    rcases hv with rfl|rfl <;> rcases hw with rfl|rfl <;>
      first | contradiction | exact hab.symm | exact hab.symm.trans Sym2.eq_swap
  have both {i j : Fin k} {e : F} (h₁ : e ∈ P i) (h₂ : e ∈ Q j) : e ∈ cutSet ends X := by
    obtain ⟨v,hv,hv'⟩ := ps i e h₁
    obtain ⟨w,hw,hw'⟩ := qs j e h₂
    exact crosses e v w hv hw hv' hw'
  refine ⟨fun i => P i ∪ Q (π i),?_,?_⟩
  · intro i v
    by_cases hv : v ∈ X
    · have sub (e : F) (he : e ∈ Q (π i)) (he' : v ∈ ends e) : e ∈ P i := by
        obtain ⟨w,hw,hw'⟩ := qs _ _ he
        exact (hπ i e (crosses e v w he' hw hv hw')).2 he
      convert pp i v hv using 3
      ext e
      simp only [mem_filter, mem_union]
      tauto
    · have sub (e : F) (he : e ∈ P i) (he' : v ∈ ends e) : e ∈ Q (π i) := by
        obtain ⟨w,hw,hw'⟩ := ps _ _ he
        exact (hπ i e (crosses e w v hw he' hw' hv)).1 he
      convert qp (π i) v hv using 3
      ext e
      simp only [mem_filter, mem_union]
      tauto
  · intro i j hij
    apply disjoint_left.mpr
    intro e he he'
    rcases mem_union.mp he with h|h <;> rcases mem_union.mp he' with h'|h'
    · exact disjoint_left.mp (hp hij) h h'
    · exact disjoint_left.mp (hp hij) h ((hπ j e (both h h')).2 h')
    · exact disjoint_left.mp (hp hij) ((hπ i e (both h' h)).2 h) h'
    · exact disjoint_left.mp (hq (π.injective.ne hij)) h h'


open scoped BigOperators

-- Over the field with two elements, separation from the span of incidence columns gives an uncovered odd cut.
private theorem one_or_zero : ∀ z : ZMod 2, z = 1 ∨ z = 0 := by decide

private theorem mod_sum (V : Type*) (s : Finset V) (f : V → ZMod 2) :
    ∑ x ∈ s, f x = ((s.filter fun x => f x = 1).card : ZMod 2) := by
  trans ∑ x ∈ s, if f x = 1 then (1 : ZMod 2) else 0
  · apply sum_congr rfl
    intro x _
    rcases one_or_zero (f x) with hx|hx <;> simp [hx]
  · simp

private theorem join_of_hits {W F : Type} [Fintype W] [Fintype F] [DecidableEq W]
    (ends : F → Sym2 W) (hloop : ∀ e, ¬ (ends e).IsDiag) (T : Finset W) (A : Finset F)
    (hhit : ∀ X : Finset W, Odd (X ∩ T).card → ∃ e ∈ A, e ∈ cutSet ends X) :
    ∃ S ⊆ A, IsTJoin ends T S := by
  classical
  let δ (v : W) : W → ZMod 2 := fun w => if v = w then 1 else 0
  let col (e : F) : W → ZMod 2 := fun w => if w ∈ ends e then 1 else 0
  let target := ∑ v ∈ T, δ v
  have splitCol (e : F) (a b : W) (he : ends e = s(a,b)) : col e = δ a + δ b := by
    have hab : a ≠ b := by simpa [he, Sym2.mk_isDiag_iff] using hloop e
    ext v
    by_cases h₁ : a = v <;> by_cases h₂ : b = v <;>
      simp_all [col,δ,Sym2.mem_iff, eq_comm]
  have hrow : target ∈ Submodule.span (ZMod 2) (Set.range (fun e : A => col e.val)) := by
    by_contra h
    obtain ⟨f, hne, hker⟩ := Submodule.exists_le_ker_of_notMem h
    let X := univ.filter fun v => f (δ v) = 1
    have hc : X ∩ T = T.filter (fun v => f (δ v) = 1) := by
      ext v
      simp [X, and_comm]
    have oddT : Odd (X ∩ T).card := by
      apply ZMod.natCast_ne_zero_iff_odd.mp
      rw [hc, ← mod_sum]
      simpa only [target, map_sum] using hne
    obtain ⟨e,he,hcross⟩ := hhit X oddT
    obtain ⟨a,b,hab,ha,hb⟩ : ∃ a b, ends e = s(a,b) ∧ a ∈ X ∧ b ∉ X := by
      simpa [cutSet] using hcross
    have hz : f (col e) = 0 :=
      hker (Submodule.subset_span (Set.mem_range_self (⟨e,he⟩ : A)))
    have ha' : f (δ a) = 1 := (mem_filter.mp ha).2
    have hb' : f (δ b) = 0 := (one_or_zero _).resolve_left fun h => hb (by simp [X,h])
    simp [splitCol e a b hab, ha', hb'] at hz
  obtain ⟨x,hx⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hrow
  let S := (univ.filter fun i : A => x i = 1).map (Function.Embedding.subtype (· ∈ A))
  refine ⟨S,?_,?_⟩
  · intro e he
    obtain ⟨a,_,rfl⟩ := mem_map.mp he
    exact a.property
  · intro v
    have hc := congrFun hx v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, target, δ, col] at hc
    have valT : (∑ x ∈ T, if x = v then (1 : ZMod 2) else 0) = if v ∈ T then 1 else 0 := by simp
    rw [valT] at hc
    let Q := univ.filter (fun i : A => x i = 1 ∧ v ∈ ends i.val)
    have heq : S.filter (fun e => v ∈ ends e) = Q.map (Function.Embedding.subtype (· ∈ A)) := by
      ext e
      simp [S,Q]
    have hsum : ∑ i : A, x i * (if v ∈ ends i.val then 1 else 0) = (Q.card : ZMod 2) := by
      rw [mod_sum]
      congr 2
      ext i
      rcases one_or_zero (x i) with hi|hi <;> by_cases hv : v ∈ ends i.val <;> simp [Q,hi,hv]
    have eqc : (Q.card : ZMod 2) = if v ∈ T then 1 else 0 := hsum.symm.trans hc
    have same : ∀ (p q : DecidablePred (fun e => v ∈ ends e)),
        @filter F _ p S = @filter F _ q S := fun _ _ => filter_congr_decidable _ _ _
    rw [same _ (inferInstance : DecidablePred (fun e => v ∈ ends e)),heq,card_map,← ZMod.natCast_eq_one_iff_odd,eqc]
    by_cases hv : v ∈ T <;> simp [hv]

-- The induction parameter is the total number of edges and vertices, with arbitrary even terminal sets.
private def exactFor {W F : Type} [Fintype F] [DecidableEq W]
    (ends : F → Sym2 W) (T : Finset W) (k : ℕ) : Prop :=
  (∀ e, ¬(ends e).IsDiag) → Even T.card → ¬ badModel (supportG ends) T →
  (∀ Y : Finset W, Odd (Y ∩ T).card → k ≤ (cutSet ends Y).card) → Packing ends T k

private def smaller (n k : ℕ) : Prop :=
  ∀ (W F : Type) [Fintype W] [Fintype F] [DecidableEq W] (ends : F → Sym2 W) (T : Finset W),
    Fintype.card W + Fintype.card F < n → exactFor ends T k

private theorem get_side {W F : Type} [Fintype W] [Fintype F] [DecidableEq W]
    (ends : F → Sym2 W) (T X : Finset W) (k : ℕ) (ih : smaller (Fintype.card W + Fintype.card F) k)
    (ht : Even T.card) (ho : ¬ badModel (supportG ends) T)
    (hc : ∀ Y : Finset W, Odd (Y ∩ T).card → k ≤ (cutSet ends Y).card)
    (he : Odd (X ∩ T).card) (hn : 2 ≤ Xᶜ.card) (conn : ((supportG ends).induce ((X : Set W)ᶜ)).Connected) :
    BoundaryPacking ends T X k := by
  classical
  let q := collapse X
  let d := contracted ends q
  have sizeV : Fintype.card (Option X) < Fintype.card W := by
    have hu := card_add_card_compl X
    simp only [Fintype.card_option,Fintype.card_coe]
    omega
  have sizeF := Fintype.card_subtype_le (survives ends q)
  apply to_boundary ends T X k ht he
  apply ih _ _ d _ (by omega)
  · exact fun e => e.property
  · rw [← Nat.not_odd_iff_even]
    intro h
    apply Nat.not_odd_iff_even.mpr ht
    have := (marked_fibres q T univ).mpr h
    simpa using this
  · exact fun h => ho (lift_model _ _ q (fibres_connected _ _ conn) (lift_edge ends q) T h)
  · exact contracted_card_cut ends q T k hc (marked_fibres q T)

private theorem cut_complement {W F : Type} [Fintype W] [Fintype F] [DecidableEq W]
    (ends : F → Sym2 W) (X : Finset W) : cutSet ends Xᶜ = cutSet ends X := by
  ext e
  obtain ⟨⟨a,b⟩,he⟩ := Sym2.mk_surjective (ends e)
  rw [crossing _ _ _ a b he.symm,crossing _ _ _ a b he.symm]
  simp only [mem_compl]
  tauto

private theorem from_tight {W F : Type} [Fintype W] [Fintype F] [DecidableEq W]
    (ends : F → Sym2 W) (T X : Finset W) (k : ℕ) (ih : smaller (Fintype.card W + Fintype.card F) k)
    (ht : Even T.card) (ho : ¬ badModel (supportG ends) T)
    (hc : ∀ Y : Finset W, Odd (Y ∩ T).card → k ≤ (cutSet ends Y).card)
    (he : Odd (X ∩ T).card) (hx : 2 ≤ X.card) (hy : 2 ≤ Xᶜ.card) (hsize : (cutSet ends X).card = k)
    (hcon : ((supportG ends).induce (X : Set W)).Connected)
    (hcon' : ((supportG ends).induce ((X : Set W)ᶜ)).Connected) : Packing ends T k := by
  classical
  obtain ⟨P,pd,ph,ps,pp⟩ := get_side ends T X k ih ht ho hc he hy hcon'
  have he' : Odd (Xᶜ ∩ T).card := by
    have h : Xᶜ ∩ T = T \ X := by ext w; simp [and_comm]
    rw [h]
    have hh := card_sdiff_add_card_inter T X
    rw [inter_comm,Nat.odd_iff] at he
    rw [Nat.even_iff] at ht
    rw [Nat.odd_iff]
    omega
  have cc : ((Xᶜ : Finset W) : Set W)ᶜ = (X : Set W) := by
    ext v
    change (¬ v ∈ Xᶜ) ↔ v ∈ X
    rw [mem_compl,not_not]
  obtain ⟨Q,qd,qh,qs,qp⟩ := get_side ends T Xᶜ k ih ht ho hc he' (by simpa using hx) (by rw [cc]; exact hcon)
  apply glue ends T X k hsize P Q pd qd ph
  · simpa only [cut_complement] using qh
  · exact ps
  · simpa only [mem_compl] using qs
  · exact pp
  · simpa only [mem_compl] using qp

-- In a minimal counterexample each edge belongs to a tight cut, and one fewer join can always be packed.
private def removeEdge {W F : Type} (ends : F → Sym2 W) (e : F) :
    {f : F // f ≠ e} → Sym2 W := fun f => ends f.val

private theorem monotone_model {W : Type} [DecidableEq W] {G H : SimpleGraph W}
    (hg : G ≤ H) (T : Finset W) : badModel G T → badModel H T := by
  rintro ⟨B,hd,hc,hp,ha⟩
  refine ⟨B,hd,fun i => (hc i).mono (fun _ _ h => hg h),hp,?_⟩
  intro i j hi hj
  obtain ⟨x,hx,y,hy,hxy⟩ := ha i j hi hj
  exact ⟨x,hx,y,hy,hg hxy⟩

private theorem remove_le {W F : Type} (ends : F → Sym2 W) (e : F) :
    supportG (removeEdge ends e) ≤ supportG ends := by
  intro a b hab
  obtain ⟨hn,f,hf⟩ := (adj_iff_edge _ _ _).mp hab
  exact (adj_iff_edge _ _ _).2 ⟨hn,f.val,hf⟩

private theorem mem_cross {W F : Type} [Fintype F] (ends : F → Sym2 W) (e : F) (X : Finset W) :
    e ∈ cutSet ends X ↔ ∃ a b, ends e = s(a,b) ∧ a ∈ X ∧ b ∉ X := by
  classical
  simp [cutSet]

private theorem deleted_cuts {W F : Type} [Fintype F] [DecidableEq F] (ends : F → Sym2 W)
    (e : F) (X : Finset W) :
    (cutSet (removeEdge ends e) X).map (Function.Embedding.subtype _) = (cutSet ends X).erase e := by
  classical
  ext f
  simp only [mem_erase,mem_map]
  constructor
  · rintro ⟨⟨f,hf⟩,h,rfl⟩
    refine ⟨hf,?_⟩
    rw [mem_cross] at h ⊢
    exact h
  · intro ⟨hf,h⟩
    refine ⟨⟨f,hf⟩,?_,rfl⟩
    rw [mem_cross] at h ⊢
    exact h

private theorem packing_map_subtype {W F : Type} [DecidableEq W] (ends : F → Sym2 W)
    (p : F → Prop) (T : Finset W) (k : ℕ) :
    Packing (fun f : Subtype p => ends f.val) T k → Packing ends T k := by
  classical
  rintro ⟨P,hj,hd⟩
  let inc := Function.Embedding.subtype p
  refine ⟨fun i => (P i).map inc,?_,fun i j hij => (disjoint_map inc).2 (hd hij)⟩
  intro i v
  have eqs : ((P i).map inc).filter (fun e => v ∈ ends e) =
      ((P i).filter (fun e => v ∈ ends e.val)).map inc := by
    ext e
    simp [inc]
  have h := degree_iff _ _ _ (hj i) v
  have hc : Odd (((P i).map inc).filter (fun e => v ∈ ends e)).card ↔ v ∈ T := by
    rwa [eqs,card_map]
  apply (Iff.of_eq (congrArg (fun s : Finset F => Odd s.card ↔ v ∈ T)
    (filter_congr_decidable _ _ _))).2 hc

private theorem delete_safe {W F : Type} [Fintype W] [Fintype F] [DecidableEq W]
    (ends : F → Sym2 W) (T : Finset W) (k : ℕ) (ih : smaller (Fintype.card W + Fintype.card F) k)
    (hl : ∀ e, ¬ (ends e).IsDiag) (ht : Even T.card) (ho : ¬ badModel (supportG ends) T)
    (e : F) [DecidableEq F] (hs : ∀ Y : Finset W, Odd (Y ∩ T).card → k ≤ ((cutSet ends Y).erase e).card) :
    Packing ends T k := by
  classical
  apply packing_map_subtype ends (· ≠ e) T k
  have hF := Fintype.card_subtype_lt (p := fun x : F => x ≠ e) (x := e) (fun h => h rfl)
  apply ih W {x : F // x ≠ e} (removeEdge ends e) T (by omega)
  · exact fun f => hl f.val
  · exact ht
  · exact fun h => ho (monotone_model (remove_le ends e) _ h)
  · intro Y hy
    have h := hs Y hy
    rwa [← deleted_cuts ends,card_map] at h

private theorem tight_edges {W F : Type} [Fintype W] [Fintype F] [DecidableEq W]
    (ends : F → Sym2 W) (T : Finset W) (k : ℕ) (ih : smaller (Fintype.card W + Fintype.card F) k)
    (hl : ∀ e, ¬ (ends e).IsDiag) (ht : Even T.card) (ho : ¬ badModel (supportG ends) T)
    (hc : ∀ Y : Finset W, Odd (Y ∩ T).card → k ≤ (cutSet ends Y).card)
    (hp : ¬ Packing ends T k) (e : F) :
    ∃ Y : Finset W, Odd (Y ∩ T).card ∧ (cutSet ends Y).card = k ∧ e ∈ cutSet ends Y := by
  classical
  have h := mt (delete_safe ends T k ih hl ht ho e) hp
  push Not at h
  obtain ⟨Y,hY,hd⟩ := h
  have ge := hc Y hY
  by_cases hmem : e ∈ cutSet ends Y
  · rw [card_erase_of_mem hmem] at hd
    exact ⟨Y,hY,by omega,hmem⟩
  · rw [erase_eq_of_notMem hmem] at hd
    omega

private theorem almost_packs {W F : Type} [Fintype W] [Fintype F] [DecidableEq W]
    (ends : F → Sym2 W) (T : Finset W) (k : ℕ) (ih : smaller (Fintype.card W + Fintype.card F) k)
    (hl : ∀ e, ¬ (ends e).IsDiag) (ht : Even T.card) (ho : ¬ badModel (supportG ends) T)
    (hc : ∀ Y : Finset W, Odd (Y ∩ T).card → k+1 ≤ (cutSet ends Y).card)
    (e : F) : Packing ends T k := by
  classical
  apply delete_safe ends T k ih hl ht ho e
  intro Y hy
  have ge := hc Y hy
  by_cases hm : e ∈ cutSet ends Y
  · rw [card_erase_of_mem hm]
    omega
  · rw [erase_eq_of_notMem hm]
    omega

-- The unused edges cover every tight terminal with odd degree. Their parity discrepancies occur in pairs.
private def oddVertices {W F : Type} [Fintype W] [DecidableEq W] (ends : F → Sym2 W)
    (S : Finset F) : Finset W := univ.filter (fun w => Odd (S.filter (fun e => w ∈ ends e)).card)

private theorem odd_vertices_even {W F : Type} [Fintype W] [DecidableEq W]
    (ends : F → Sym2 W) (hl : ∀ e, ¬ (ends e).IsDiag) (S : Finset F) :
    Even (oddVertices ends S).card := by
  classical
  apply (even_sum_iff_even_card_odd _).mp
  change Even (∑ v : W, (S.filter (fun e => v ∈ ends e)).card)
  have count (e : F) : ∑ v : W, (if v ∈ ends e then 1 else 0 : ℕ) = 2 := by
    obtain ⟨⟨a,b⟩,hab⟩ := Sym2.mk_surjective (ends e)
    change s(a,b) = ends e at hab
    have ne : a ≠ b := by simpa [← hab,Sym2.mk_isDiag_iff] using hl e
    have eqs : univ.filter (fun v => v ∈ ends e) = {a,b} := by
      ext v
      simp [← hab,Sym2.mem_iff]
    rw [sum_boole,eqs]
    simp [ne]
  have hsum : ∑ v : W, (S.filter (fun e => v ∈ ends e)).card =
      ∑ e ∈ S, ∑ v : W, (if v ∈ ends e then 1 else 0 : ℕ) := by
    rw [sum_comm]
    simp only [sum_boole,Nat.cast_id]
  simp only [hsum,count,sum_const,smul_eq_mul]
  exact even_two.mul_left _

private theorem append_packing {W F : Type} (ends : F → Sym2 W) (T : Finset W) (k : ℕ)
    (P : Fin k → Finset F) (R : Finset F) (hp : ∀ i, IsTJoin ends T (P i))
    (hd : Pairwise (fun i j => Disjoint (P i) (P j))) (hr : IsTJoin ends T R)
    (hrd : ∀ i, Disjoint R (P i)) : Packing ends T (k+1) := by
  refine ⟨Fin.cases R P,?_,?_⟩
  · exact Fin.cases hr hp
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact fun h => (h rfl).elim
    · exact fun _ => hrd _
    · exact fun _ => (hrd _).symm
    · exact fun h => hd (fun e => h (congrArg Fin.succ e))

private theorem residual_one {F : Type} [Fintype F] [DecidableEq F] (k : ℕ)
    (C : Finset F) (hC : C.card = k+1) (P : Fin k → Finset F)
    (hd : Pairwise (fun i j => Disjoint (P i) (P j)))
    (oddP : ∀ i, Odd (P i ∩ C).card) :
    (C \ univ.biUnion P).card = 1 := by
  classical
  let used := univ.biUnion (fun i => P i ∩ C)
  have hu : used.card = ∑ i, (P i ∩ C).card := by
    exact card_biUnion (fun i _ j _ hij => (hd hij).mono inter_subset_left inter_subset_left)
  have bound : k ≤ used.card := by
    rw [hu]
    simpa using sum_le_sum (s := (univ : Finset (Fin k)))
      (f := fun _ => 1) (g := fun i => (P i ∩ C).card) (fun i _ => (oddP i).pos)
  have evenEquiv : Even used.card ↔ Even k := by
    rw [hu,even_sum_iff_even_card_odd]
    simp [oddP]
  have sub : used ⊆ C := by
    intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    exact (mem_inter.mp hi).2
  have le := card_le_card sub
  rw [Nat.even_iff,Nat.even_iff] at evenEquiv
  have eq : used.card = k := by omega
  have eqs : C \ univ.biUnion P = C \ used := by
    ext e
    simp [used]
    tauto
  rw [eqs,card_sdiff_of_subset sub,eq,hC]
  omega

private theorem two_loose {W F : Type} [Fintype W] [Fintype F] [DecidableEq W]
    (ends : F → Sym2 W) (hl : ∀ e, ¬ (ends e).IsDiag) (T : Finset W) (ht : Even T.card)
    (k : ℕ) (prev : Packing ends T k) (noPack : ¬ Packing ends T (k+1)) :
    ∃ a b : W, a ≠ b ∧
      ¬ (a ∈ T ∧ (univ.filter (fun e => a ∈ ends e)).card = k+1) ∧
      ¬ (b ∈ T ∧ (univ.filter (fun e => b ∈ ends e)).card = k+1) := by
  classical
  obtain ⟨P,hp,hd⟩ := prev
  let R := univ \ univ.biUnion P
  let U := oddVertices ends R
  have hu : Even U.card := odd_vertices_even ends hl R
  have rdis (i : Fin k) : Disjoint R (P i) := by
    apply disjoint_left.mpr
    exact fun e he he' => (mem_sdiff.mp he).2 (mem_biUnion.mpr ⟨i,mem_univ _,he'⟩)
  have hne : U ≠ T := by
    intro h
    apply noPack (append_packing ends T k P R hp hd ?_ rdis)
    intro v
    rw [← h]
    simp only [U,oddVertices,mem_filter,mem_univ,true_and]
    apply Iff.of_eq
    apply congrArg (fun s : Finset F => Odd s.card)
    exact filter_congr_decidable _ _ _
  let D := (U \ T) ∪ (T \ U)
  have hsum : D.card = (U \ T).card + (T \ U).card := by
    apply card_union_of_disjoint
    apply disjoint_left.mpr
    intro v hv hw
    exact (mem_sdiff.mp hv).2 (mem_sdiff.mp hw).1
  have dnon : 0 < D.card := by
    by_contra! h
    have hem : D = ∅ := card_eq_zero.mp (by omega)
    apply hne
    ext x
    have hx : x ∉ D := by rw [hem]; simp
    simp only [D,mem_union,mem_sdiff] at hx
    tauto
  have dtwo : 1 < D.card := by
    have a := card_sdiff_add_card_inter U T
    have b := card_sdiff_add_card_inter T U
    rw [inter_comm T U] at b
    rw [Nat.even_iff] at hu ht
    omega
  have loose (v : W) (hv : v ∈ D) :
      ¬ (v ∈ T ∧ (univ.filter (fun e => v ∈ ends e)).card = k+1) := by
    rintro ⟨vt,hv'⟩
    let C := univ.filter (fun e => v ∈ ends e)
    have eqC (s : Finset F) : s ∩ C = s.filter (fun e => v ∈ ends e) := by ext; simp [C]
    have odds (i : Fin k) : Odd (P i ∩ C).card := by rw [eqC]; exact (degree_iff _ _ _ (hp i) v).2 vt
    have hr := residual_one k C hv' P hd odds
    have eqR : R.filter (fun e => v ∈ ends e) = C \ univ.biUnion P := by
      ext
      simp [R,C,and_comm]
    have inU : v ∈ U := by
      simp [U,oddVertices,eqR,hr]
    simp [D,vt,inU] at hv
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp dtwo
  exact ⟨a,b,hab,loose a ha,loose b hb⟩

-- Disjoint components pack independently. Consequently both sides of a tight odd cut are connected.
private theorem model_in_subtype {W : Type} [DecidableEq W] (X T : Finset W)
    (G : SimpleGraph W) (H : SimpleGraph X) (incH : ∀ a b, H.Adj a b → G.Adj a.val b.val) :
    badModel H (T.subtype (· ∈ X)) → badModel G T := by
  classical
  rintro ⟨B,hd,hc,hp,ha⟩
  let inc := Function.Embedding.subtype (· ∈ X)
  refine ⟨fun i => (B i).map inc,fun i j hij => (disjoint_map inc).2 (hd hij),?_,?_,?_⟩
  · intro i
    let h : H.induce (B i : Set X) →g G.induce ((B i).map inc : Set W) :=
      { toFun := fun v => ⟨v.val.val,mem_map_of_mem inc v.property⟩
        map_rel' := fun h => incH _ _ h }
    apply (hc i).map h
    intro v
    obtain ⟨x,hx,heq⟩ := mem_map.mp v.property
    exact ⟨⟨x,hx⟩,Subtype.ext heq⟩
  · intro i
    have eqs : (B i).map inc ∩ T = (B i ∩ T.subtype (· ∈ X)).map inc := by
      ext x
      simp only [mem_inter,mem_map,mem_subtype]
      constructor
      · rintro ⟨⟨v,hv,rfl⟩,ht⟩
        exact ⟨v,⟨hv,ht⟩,rfl⟩
      · rintro ⟨v,⟨hv,ht⟩,rfl⟩
        exact ⟨⟨v,hv,rfl⟩,ht⟩
    rw [eqs,card_map]
    exact hp i
  · intro i j hi hj
    obtain ⟨a,ha,b,hb,he⟩ := ha i j hi hj
    exact ⟨_,mem_map_of_mem inc ha,_,mem_map_of_mem inc hb,incH a b he⟩

private def inner {W F : Type} (ends : F → Sym2 W) (X : Finset W) (e : F) := ∀ v ∈ ends e, v ∈ X
private def innerEnds {W F : Type} (ends : F → Sym2 W) (X : Finset W) (f : Subtype (inner ends X)) :
    Sym2 X := (ends f.val).attachWith f.property

private theorem inner_map {W F : Type} (ends : F → Sym2 W) (X : Finset W) (f : Subtype (inner ends X)) :
    (innerEnds ends X f).map Subtype.val = ends f.val := Sym2.attachWith_map_subtypeVal _

private theorem one_component {W F : Type} [Fintype W] [Fintype F] [DecidableEq W] (ends : F → Sym2 W)
    (T X : Finset W) (k : ℕ) (ih : smaller (Fintype.card W + Fintype.card F) k)
    (hl : ∀ e, ¬(ends e).IsDiag) (ho : ¬badModel (supportG ends) T) (hpos : 0 < k)
    (hc : ∀ Y : Finset W, Odd (Y ∩ T).card → k ≤ (cutSet ends Y).card)
    (hX : X.card < Fintype.card W) (hC : cutSet ends X = ∅) :
    ∃ P : Fin k → Finset F, Pairwise (fun i j => Disjoint (P i) (P j)) ∧
      (∀ i e, e ∈ P i → inner ends X e) ∧
      (∀ i v, v ∈ X → (Odd ((P i).filter (fun e => v ∈ ends e)).card ↔ v ∈ T)) := by
  classical
  let d := innerEnds ends X
  let E := Subtype (inner ends X)
  let inc := Function.Embedding.subtype (· ∈ X)
  let incE := Function.Embedding.subtype (inner ends X)
  let t := T.subtype (· ∈ X)
  have hV : Fintype.card X < Fintype.card W := by simpa using hX
  have hF : Fintype.card E ≤ Fintype.card F := Fintype.card_subtype_le _
  have mapE (f : E) : (d f).map Subtype.val = ends f.val := inner_map ends X f
  have good : Packing d t k := by
    apply ih (↥X) E d t (show Fintype.card X + Fintype.card E < _ by omega)
    · intro f h
      exact hl f.val (mapE f ▸ h.map (f := Subtype.val))
    · apply Nat.not_odd_iff_even.mp
      intro odd
      have hh : Odd (X ∩ T).card := by
        have eqs : T.filter (fun x => x ∈ X) = X ∩ T := by ext; simp [and_comm]
        simpa [t,card_subtype,eqs] using odd
      have := hc X hh
      simp [hC] at this
      omega
    · apply mt (model_in_subtype X T _ _ ?_) ho
      intro a b hab
      obtain ⟨hn,f,hf⟩ := (adj_iff_edge _ _ _).mp hab
      exact (adj_iff_edge _ _ _).2 ⟨fun h => hn (Subtype.ext h),f.val,
        (mapE f).symm.trans (by rw [hf]; rfl)⟩
    · intro Y hy
      have eqs : (Y.map inc) ∩ T = (Y ∩ t).map inc := by
        ext v
        simp only [mem_inter,mem_map,t,mem_subtype]
        constructor
        · rintro ⟨⟨w,hw,rfl⟩,ht⟩
          exact ⟨w,⟨hw,ht⟩,rfl⟩
        · rintro ⟨w,⟨hw,ht⟩,rfl⟩
          exact ⟨⟨w,hw,rfl⟩,ht⟩
      have le := hc (Y.map inc) (by rwa [eqs,card_map])
      apply le.trans
      let C := cutSet ends (Y.map inc)
      have inside (e : F) (he : e ∈ C) : inner ends X e := by
        obtain ⟨a,b,hab,ha,hb⟩ := (mem_cross _ _ _).1 he
        obtain ⟨v,_,rfl⟩ := mem_map.mp ha
        have hv : inc v ∈ X := v.property
        have hnc : e ∉ cutSet ends X := by rw [hC]; simp
        have hb' := Classical.not_not.mp (mt (crossing ends e X _ _ hab).2 hnc)
        change ∀ v ∈ ends e, v ∈ X
        rw [hab]
        exact Sym2.forall_mem_pair.mpr ⟨hv,hb'.mp hv⟩
      let lift (e : C) : E := ⟨e.val,inside e.val e.property⟩
      have maps (e : C) : lift e ∈ cutSet d Y := by
        obtain ⟨⟨a,b⟩,hab⟩ := Sym2.mk_surjective (d (lift e))
        have orig : ends e.val = s(a.val,b.val) := (mapE (lift e)).symm.trans (by rw [← hab]; rfl)
        have hh := (crossing ends _ _ _ _ orig).1 e.property
        apply (crossing d _ _ _ _ hab.symm).2
        simpa [inc] using hh
      have lc : Fintype.card C ≤ Fintype.card (cutSet d Y) := by
        apply Fintype.card_le_of_injective (fun e : C => (⟨lift e,maps e⟩ : cutSet d Y))
        intro a b h
        exact Subtype.ext (congrArg (fun f : cutSet d Y => f.val.val) h)
      simpa [C] using lc
  obtain ⟨S,hj,hd⟩ := good
  let P := fun i => (S i).map incE
  refine ⟨P,fun i j hij => (disjoint_map incE).2 (hd hij),?_,?_⟩
  · intro i e he
    obtain ⟨f,_,rfl⟩ := mem_map.mp he
    exact f.property
  · intro i v hv
    let a : X := ⟨v,hv⟩
    have hmem (f : E) : v ∈ ends f.val ↔ a ∈ d f := by
      rw [← mapE f,Sym2.mem_map]
      constructor
      · rintro ⟨b,hb,he⟩
        have hba : b = a := Subtype.ext he
        rwa [← hba]
      · exact fun h => ⟨a,h,rfl⟩
    have eqs : (P i).filter (fun e => v ∈ ends e) =
        ((S i).filter (fun f => a ∈ d f)).map incE := by
      ext e
      simp only [P, mem_filter, mem_map]
      constructor
      · rintro ⟨⟨f,hf,rfl⟩,he⟩
        exact ⟨f,⟨hf,(hmem f).1 he⟩,rfl⟩
      · rintro ⟨f,⟨hf,he⟩,rfl⟩
        exact ⟨⟨f,hf,rfl⟩,(hmem f).2 he⟩
    rw [eqs,card_map]
    exact (degree_iff _ _ _ (hj i) a).trans mem_subtype

private theorem cut_pos {W F : Type} [Fintype W] [Fintype F] [DecidableEq W] (ends : F → Sym2 W)
    (T X : Finset W) (k : ℕ) (ih : smaller (Fintype.card W + Fintype.card F) k)
    (hl : ∀ e, ¬(ends e).IsDiag) (ho : ¬badModel (supportG ends) T) (hpos : 0 < k)
    (hc : ∀ Y : Finset W, Odd (Y ∩ T).card → k ≤ (cutSet ends Y).card)
    (hX : X.Nonempty) (hY : Xᶜ.Nonempty) (hno : ¬Packing ends T k) :
    0 < (cutSet ends X).card := by
  classical
  by_contra! hn
  have hC := card_eq_zero.mp (by omega : (cutSet ends X).card = 0)
  have ltX : X.card < Fintype.card W := by
    have := card_add_card_compl X
    have := card_pos.mpr hY
    omega
  have ltY : Xᶜ.card < Fintype.card W := by
    have := card_add_card_compl X
    have := card_pos.mpr hX
    omega
  obtain ⟨P,hp,ps,pj⟩ := one_component ends T X k ih hl ho hpos hc ltX hC
  obtain ⟨Q,hq,qs,qj⟩ := one_component ends T Xᶜ k ih hl ho hpos hc ltY (by rwa [cut_complement])
  have d (i j : Fin k) : Disjoint (P i) (Q j) := by
    apply disjoint_left.mpr
    intro e he he'
    obtain ⟨⟨a,b⟩,hab⟩ := Sym2.mk_surjective (ends e)
    have ha : a ∈ ends e := hab ▸ Sym2.mem_mk_left _ _
    exact (mem_compl.mp (qs j e he' a ha)) (ps i e he a ha)
  apply hno
  refine ⟨fun i => P i ∪ Q i,?_,?_⟩
  · intro i v
    by_cases hv : v ∈ X
    · convert pj i v hv using 3
      ext e
      simp only [mem_filter,mem_union]
      have ex (h : e ∈ Q i) (h' : v ∈ ends e) : False := (mem_compl.mp (qs i e h v h')) hv
      tauto
    · convert qj i v (mem_compl.mpr hv) using 3
      ext e
      simp only [mem_filter,mem_union]
      have ex (h : e ∈ P i) (h' : v ∈ ends e) : False := hv (ps i e h v h')
      tauto
  · intro i j hij
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hp hij,d i j⟩,
      disjoint_union_right.mpr ⟨(d j i).symm,hq hij⟩⟩

private theorem disconnected_split {W : Type} [DecidableEq W] (G : SimpleGraph W) (X : Finset W)
    (hx : X.Nonempty) (h : ¬(G.induce (X : Set W)).Connected) :
    ∃ A : Finset W, A ⊆ X ∧ A.Nonempty ∧ (X \ A).Nonempty ∧
      ∀ a ∈ A, ∀ b ∈ X \ A, ¬G.Adj a b := by
  classical
  have non : Nonempty X := by obtain ⟨a,ha⟩ := hx; exact ⟨⟨a,ha⟩⟩
  have hh : ¬∀ a b : X, (G.induce (X : Set W)).Reachable a b := fun he => h ⟨he⟩
  push Not at hh
  obtain ⟨a,b,hab⟩ := hh
  let A := X.filter (fun w => ∃ hw : w ∈ X, (G.induce (X : Set W)).Reachable a ⟨w,hw⟩)
  have ha : a.val ∈ A := mem_filter.mpr ⟨a.property,a.property,.refl _⟩
  have hb : b.val ∉ A := fun hb => hab (mem_filter.mp hb).2.choose_spec
  refine ⟨A,filter_subset _ _,⟨_,ha⟩,⟨_,mem_sdiff.mpr ⟨b.property,hb⟩⟩,?_⟩
  intro u hu v hv huv
  obtain ⟨hu',huReach⟩ := (mem_filter.mp hu).2
  obtain ⟨hv',hvA⟩ := mem_sdiff.mp hv
  have adj : (G.induce (X : Set W)).Adj ⟨u,hu'⟩ ⟨v,hv'⟩ := huv
  exact hvA (mem_filter.mpr ⟨hv',hv',huReach.trans adj.reachable⟩)

private theorem split_count {W F : Type} [Fintype F] [DecidableEq W] (ends : F → Sym2 W)
    (X A : Finset W) (hA : A ⊆ X) (h : ∀ a ∈ A, ∀ b ∈ X \ A, ¬ (supportG ends).Adj a b) :
    (cutSet ends A).card + (cutSet ends (X \ A)).card = (cutSet ends X).card := by
  classical
  have eq (e : F) : (e ∈ cutSet ends A ∨ e ∈ cutSet ends (X \ A) ↔ e ∈ cutSet ends X) ∧
      ¬ (e ∈ cutSet ends A ∧ e ∈ cutSet ends (X \ A)) := by
    obtain ⟨⟨a,b⟩,hab⟩ := Sym2.mk_surjective (ends e)
    have edge (hn : a ≠ b) := (adj_iff_edge ends a b).2 ⟨hn,e,hab.symm⟩
    have ab (ha : a ∈ A) (hb : b ∈ X \ A) : False := h _ ha _ hb (edge (by
      rintro rfl; exact (mem_sdiff.mp hb).2 ha))
    have ba (hb : b ∈ A) (ha : a ∈ X \ A) : False := h _ hb _ ha (edge (by
      rintro rfl; exact (mem_sdiff.mp ha).2 hb)).symm
    simp only [crossing ends e _ a b hab.symm,mem_sdiff] at ab ba ⊢
    have ha := @hA a
    have hb := @hA b
    by_cases aa : a ∈ A <;> by_cases ab' : b ∈ A <;> by_cases xa : a ∈ X <;> by_cases xb : b ∈ X <;> simp_all
  have heq : cutSet ends A ∪ cutSet ends (X \ A) = cutSet ends X :=
    Finset.ext fun e => mem_union.trans (eq e).1
  have dis : Disjoint (cutSet ends A) (cutSet ends (X \ A)) :=
    disjoint_left.mpr fun e he he' => (eq e).2 ⟨he,he'⟩
  rw [← heq,card_union_of_disjoint dis]

private theorem tight_side_conn {W F : Type} [Fintype W] [Fintype F] [DecidableEq W]
    (ends : F → Sym2 W) (T X : Finset W) (k : ℕ) (hodd : Odd (X ∩ T).card)
    (hC : (cutSet ends X).card = k)
    (pos : ∀ A : Finset W, A.Nonempty → Aᶜ.Nonempty → 0 < (cutSet ends A).card)
    (hc : ∀ Y : Finset W, Odd (Y ∩ T).card → k ≤ (cutSet ends Y).card) :
    ((supportG ends).induce (X : Set W)).Connected := by
  classical
  by_contra hn
  have hx : X.Nonempty := (card_pos.mp hodd.pos).mono inter_subset_left
  obtain ⟨A,ha,h₁,h₂,noedge⟩ := disconnected_split _ X hx hn
  let B := X \ A
  have cuts := split_count ends X A ha noedge
  have a_pos := pos A h₁ (by obtain ⟨b,hb⟩ := h₂; exact ⟨b,mem_compl.mpr (mem_sdiff.mp hb).2⟩)
  have b_pos := pos B h₂ (by
    obtain ⟨a,ha⟩ := h₁
    exact ⟨a,mem_compl.mpr (fun h => (mem_sdiff.mp h).2 ha)⟩)
  have pieces : X ∩ T = A ∩ T ∪ B ∩ T := by
    ext a
    simp only [B,mem_inter,mem_union,mem_sdiff]
    have := @ha a
    tauto
  have ds : Disjoint (A ∩ T) (B ∩ T) := disjoint_left.mpr fun a ha hb =>
    (mem_sdiff.mp (mem_inter.mp hb).1).2 (mem_inter.mp ha).1
  rw [pieces,card_union_of_disjoint ds,Nat.odd_add] at hodd
  by_cases ho : Odd (A ∩ T).card
  · have := hc A ho
    change 0 < (cutSet ends (X \ A)).card at b_pos
    omega
  · have := hc B (by simpa [ho] using hodd)
    change k ≤ (cutSet ends (X \ A)).card at this
    omega

private theorem otherOdd {W : Type} [Fintype W] [DecidableEq W] (X T : Finset W)
    (h : Even T.card) (ho : Odd (X ∩ T).card) : Odd (Xᶜ ∩ T).card := by
  classical
  have eqs : Xᶜ ∩ T = T \ X := by ext; simp [and_comm]
  rw [eqs,Nat.odd_iff]
  have hh := card_sdiff_add_card_inter T X
  rw [inter_comm,Nat.odd_iff] at ho
  rw [Nat.even_iff] at h
  omega

private theorem cut_at {W F : Type} [Fintype F] [DecidableEq W] (ends : F → Sym2 W)
    (hl : ∀ e, ¬(ends e).IsDiag) (v : W) :
    cutSet ends {v} = univ.filter (fun e => v ∈ ends e) := by
  classical
  ext e
  obtain ⟨⟨a,b⟩,hab⟩ := Sym2.mk_surjective (ends e)
  change s(a,b) = ends e at hab
  have ne : a ≠ b := by simpa [← hab,Sym2.mk_isDiag_iff] using hl e
  rw [crossing _ _ _ a b hab.symm]
  simp only [mem_singleton,mem_filter,mem_univ,true_and,← hab,Sym2.mem_iff]
  grind

private theorem stars_cover {W F : Type} [Fintype W] [Fintype F] [DecidableEq W]
    (ends : F → Sym2 W) (T : Finset W) (hl : ∀ e, ¬(ends e).IsDiag) (ht : Even T.card)
    (k : ℕ) (hk : 0 < k)
    (ho : ¬ badModel (supportG ends) T)
    (hc : ∀ Y : Finset W, Odd (Y ∩ T).card → k ≤ (cutSet ends Y).card)
    (small : smaller (Fintype.card W + Fintype.card F) k)
    (hn : ¬ Packing ends T k) :
    ∀ e, ∃ v ∈ ends e, v ∈ T ∧ (univ.filter (fun f => v ∈ ends f)).card = k := by
  classical
  intro e
  have pos (A : Finset W) := cut_pos ends T A k small hl ho hk hc
  obtain ⟨X,hx,hC,he⟩ := tight_edges ends T k small hl ht ho hc hn e
  have make (Y : Finset W) (hY : Odd (Y ∩ T).card) (hsize : (cutSet ends Y).card = k)
      (hedge : e ∈ cutSet ends Y) (hsmall : Y.card < 2) :
      ∃ v ∈ ends e, v ∈ T ∧ (univ.filter (fun f => v ∈ ends f)).card = k := by
    have pos := (card_pos.mp hY.pos).mono inter_subset_left
    obtain ⟨v,rfl⟩ := card_eq_one.mp (show Y.card = 1 by have := card_pos.mpr pos; omega)
    rw [cut_at ends hl v] at hedge hsize
    refine ⟨v,(mem_filter.mp hedge).2,?_,hsize⟩
    by_contra hh
    simp [hh] at hY
  by_cases h₁ : X.card < 2
  · exact make X hx hC he h₁
  have hX' := otherOdd X T ht hx
  have hC' : (cutSet ends Xᶜ).card = k := by rwa [cut_complement]
  by_cases h₂ : Xᶜ.card < 2
  · exact make Xᶜ hX' hC' (by rwa [cut_complement]) h₂
  have allpos (A : Finset W) (h₁ : A.Nonempty) (h₂ : Aᶜ.Nonempty) := pos A h₁ h₂ hn
  have conn := tight_side_conn ends T X k hx hC allpos hc
  have conn' := tight_side_conn ends T Xᶜ k hX' hC' allpos hc
  have hco : (↑(Xᶜ) : Set W) = (X : Set W)ᶜ := Set.ext fun _ => mem_compl
  rw [hco] at conn'
  exact False.elim (hn (from_tight ends T X k small ht ho hc hx (by omega) (by omega) hC conn conn'))

-- Separations of order one or two. Match at a tight vertex and recover parity at the other vertex by handshaking.
private def localPacking {W F : Type} [DecidableEq W] (ends : F → Sym2 W) (T X : Finset W) (k : ℕ) :=
  ∃ P : Fin k → Finset F, Pairwise (fun i j => Disjoint (P i) (P j)) ∧
      (∀ i e, e ∈ P i → ∃ w ∈ ends e, w ∈ X) ∧
      (∀ i v, v ∈ X → (Odd ((P i).filter (fun e => v ∈ ends e)).card ↔ v ∈ T))

private theorem except_vertex {W F : Type} [Fintype W] [DecidableEq W] (ends : F → Sym2 W)
    (hl : ∀ e, ¬ (ends e).IsDiag) (T : Finset W) (ht : Even T.card) (S : Finset F) (w : W)
    (h : ∀ v, v ≠ w → (Odd (S.filter (fun e => v ∈ ends e)).card ↔ v ∈ T)) : IsTJoin ends T S := by
  classical
  let Z := oddVertices ends S
  have he : Even Z.card := odd_vertices_even ends hl S
  have eqs : Z.erase w = T.erase w := by
    ext v
    by_cases hv : v = w
    · simp [hv]
    · simp [hv,Z,oddVertices,h v hv]
  have cardEq := congrArg Finset.card eqs
  have ha : w ∈ Z ↔ w ∈ T := by
    rw [Nat.even_iff] at ht he
    change (Z.erase w).card = (T.erase w).card at cardEq
    by_cases hz : w ∈ Z
    · by_cases hw : w ∈ T
      · exact iff_of_true hz hw
      · rw [card_erase_of_mem hz,erase_eq_of_notMem hw] at cardEq
        have := card_pos.mpr (show Z.Nonempty from ⟨w,hz⟩)
        omega
    · by_cases hw : w ∈ T
      · rw [erase_eq_of_notMem hz,card_erase_of_mem hw] at cardEq
        have := card_pos.mpr (show T.Nonempty from ⟨w,hw⟩)
        omega
      · exact iff_of_false hz hw
  have valid (v : W) : Odd (S.filter (fun e => v ∈ ends e)).card ↔ v ∈ T := by
    by_cases hv : v = w
    · subst v
      simpa only [Z,oddVertices,mem_filter,mem_univ,true_and] using ha
    · exact h v hv
  intro v
  apply (Iff.of_eq (congrArg (fun s : Finset F => Odd s.card ↔ v ∈ T)
    (filter_congr_decidable _ _ _))).2 (valid v)

private theorem vertex_glue {W F : Type} [Fintype W] [Fintype F] [DecidableEq W] (ends : F → Sym2 W)
    (hl : ∀ e, ¬ (ends e).IsDiag) (T X Y : Finset W) (ht : Even T.card) (k : ℕ) (v : W)
    (C : Finset F) (cover : ∀ x, x ≠ v → x ∈ X ∨ x ∈ Y)
    (touch : ∀ e a b, a ∈ ends e → b ∈ ends e → a ∈ X → b ∈ Y → e ∈ C)
    (hc : C = ∅ ∨ (C.card = k ∧ ∃ w ∈ X ∩ Y, w ∈ T ∧ C = univ.filter fun e => w ∈ ends e))
    (hP : localPacking ends T X k) (hQ : localPacking ends T Y k) : Packing ends T k := by
  classical
  obtain ⟨P,pd,ps,pp⟩ := hP
  obtain ⟨Q,qd,qs,qp⟩ := hQ
  have al : ∃ π : Equiv.Perm (Fin k), ∀ i e, e ∈ C → (e ∈ P i ↔ e ∈ Q (π i)) := by
    rcases hc with rfl|⟨hsize,w,hw,hT,rfl⟩
    · exact ⟨Equiv.refl _, by simp⟩
    · apply aligned _ _ hsize P Q pd qd
      · intro i
        obtain ⟨e,he⟩ := card_pos.mp ((pp i w (mem_inter.mp hw).1).2 hT).pos
        exact ⟨e,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩,(mem_filter.mp he).1⟩
      · intro i
        obtain ⟨e,he⟩ := card_pos.mp ((qp i w (mem_inter.mp hw).2).2 hT).pos
        exact ⟨e,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩,(mem_filter.mp he).1⟩
  obtain ⟨π,hπ⟩ := al
  have both {e i j} (he : e ∈ P i) (he' : e ∈ Q j) : e ∈ C := by
    obtain ⟨a,ha,ha'⟩ := ps _ _ he
    obtain ⟨b,hb,hb'⟩ := qs _ _ he'
    exact touch e a b ha hb ha' hb'
  refine ⟨fun i => P i ∪ Q (π i),?_,?_⟩
  · intro i
    apply except_vertex ends hl T ht _ v
    intro w hw
    rcases cover w hw with hx|hy
    · have sub (e) (he : e ∈ Q (π i)) (hw : w ∈ ends e) : e ∈ P i := by
        obtain ⟨b,hb,hb'⟩ := qs _ _ he
        exact (hπ i e (touch e w b hw hb hx hb')).2 he
      convert pp i w hx using 3
      ext e
      simp only [mem_filter,mem_union]
      tauto
    · have sub (e) (he : e ∈ P i) (hw : w ∈ ends e) : e ∈ Q (π i) := by
        obtain ⟨a,ha,ha'⟩ := ps _ _ he
        exact (hπ i e (touch e a w ha hw ha' hy)).1 he
      convert qp _ w hy using 3
      ext e
      simp only [mem_filter,mem_union]
      tauto
  · intro i j hij
    apply disjoint_left.mpr
    intro e he he'
    rcases mem_union.mp he with h|h <;> rcases mem_union.mp he' with h'|h'
    · exact disjoint_left.mp (pd hij) h h'
    · exact disjoint_left.mp (pd hij) h ((hπ j e (both h h')).2 h')
    · exact disjoint_left.mp (pd hij) ((hπ i e (both h' h)).2 h) h'
    · exact disjoint_left.mp (qd (π.injective.ne hij)) h h'
private theorem to_local {W F : Type} [Fintype F] [DecidableEq W] (ends : F → Sym2 W)
    (T X : Finset W) (k : ℕ)
    (h : Packing (contracted ends (collapse X)) (marks (collapse X) T) k) :
    localPacking ends T X k := by
  classical
  let q := collapse X
  let inc := Function.Embedding.subtype (survives ends q)
  obtain ⟨S,hj,hd⟩ := h
  let P := fun i => (S i).map inc
  refine ⟨P,fun i j hij => (disjoint_map inc).2 (hd hij),?_,?_⟩
  · intro i e he
    obtain ⟨f,hf,rfl⟩ := mem_map.mp he
    obtain ⟨⟨a,b⟩,hab⟩ := Sym2.mk_surjective (ends f.val)
    change s(a,b) = ends f.val at hab
    have ne : q a ≠ q b := by simpa [survives,← hab] using f.property
    change ∃ w ∈ ends f.val, w ∈ X
    rw [← hab]
    by_cases ha : a ∈ X
    · exact ⟨a,Sym2.mem_mk_left _ _,ha⟩
    · refine ⟨b,Sym2.mem_mk_right _ _,?_⟩
      by_contra hb
      exact ne (((collapse_none _ _).2 ha).trans ((collapse_none _ _).2 hb).symm)
  · intro i v hv
    let a : X := ⟨v,hv⟩
    have memEq (e : {e // survives ends q e}) : some a ∈ contracted ends q e ↔ v ∈ ends e.val := by
      simp only [contracted, Sym2.mem_map, q,collapse_some]
      simp [a]
    have hEq : ((P i).filter (fun e => v ∈ ends e)) =
        ((S i).filter (fun e => some a ∈ contracted ends q e)).map inc := by
      ext e
      simp only [P, mem_filter, mem_map, memEq]
      constructor
      · rintro ⟨⟨f,hf,rfl⟩,he⟩
        exact ⟨f,⟨hf,he⟩,rfl⟩
      · rintro ⟨f,⟨hf,he⟩,rfl⟩
        exact ⟨⟨f,hf,rfl⟩,he⟩
    rw [hEq,card_map,← mark_some T X a]
    exact degree_iff _ _ _ (hj i) (some a)



private theorem get_local {W F : Type} [Fintype W] [Fintype F] [DecidableEq W]
    (ends : F → Sym2 W) (T X : Finset W) (k : ℕ) (ih : smaller (Fintype.card W + Fintype.card F) k)
    (ht : Even T.card) (ho : ¬ badModel (supportG ends) T)
    (hc : ∀ Y : Finset W, Odd (Y ∩ T).card → k ≤ (cutSet ends Y).card)
    (hn : 2 ≤ Xᶜ.card) (conn : ((supportG ends).induce ((X : Set W)ᶜ)).Connected) :
    localPacking ends T X k := by
  classical
  let q := collapse X
  let d := contracted ends q
  have sizeV : Fintype.card (Option X) < Fintype.card W := by
    have hu := card_add_card_compl X
    simp only [Fintype.card_option,Fintype.card_coe]
    omega
  have sizeF := Fintype.card_subtype_le (survives ends q)
  apply to_local ends T X k
  apply ih _ _ d _ (by omega)
  · exact fun e => e.property
  · rw [← Nat.not_odd_iff_even]
    intro h
    apply Nat.not_odd_iff_even.mpr ht
    have := (marked_fibres q T univ).mpr h
    simpa using this
  · exact fun h => ho (lift_model _ _ q (fibres_connected _ _ conn) (lift_edge ends q) T h)
  · exact contracted_card_cut ends q T k hc (marked_fibres q T)


private theorem attached_at {W : Type} [DecidableEq W] (G : SimpleGraph W) (V S : Finset W) (v : W)
    (sub : S ⊆ V) (hv : v ∈ S) (hc : (G.induce (V : Set W)).Connected)
    (stop : ∀ a ∈ S, a ≠ v → ∀ b ∈ V, G.Adj a b → b ∈ S) :
    (G.induce (S : Set W)).Connected := by
  classical
  let f (a : V) : S := if h : a.val ∈ S then ⟨a,h⟩ else ⟨v,hv⟩
  have step (a b : V) (h : (G.induce (V : Set W)).Adj a b) :
      (G.induce (S : Set W)).Reachable (f a) (f b) := by
    change G.Adj a.val b.val at h
    by_cases ha : a.val ∈ S <;> by_cases hb : b.val ∈ S
    · simp only [f,dif_pos ha,dif_pos hb]
      exact (show (G.induce (S : Set W)).Adj ⟨a,ha⟩ ⟨b,hb⟩ from h).reachable
    · have eq : a.val = v := by by_contra ne; exact hb (stop _ ha ne _ b.property h)
      simp [f,hb,eq,hv]
    · have eq : b.val = v := by by_contra ne; exact ha (stop _ hb ne _ a.property h.symm)
      simp [f,ha,eq,hv]
    · simp [f,ha,hb]
  have allReach (a b : V) : (G.induce (S : Set W)).Reachable (f a) (f b) := by
    have path := ((G.induce (V : Set W)).reachable_iff_reflTransGen a b).mp (hc a b)
    induction path with
    | refl => rfl
    | tail _ e ih => exact ih.trans (step _ _ e)
  have : Nonempty S := ⟨⟨v,hv⟩⟩
  refine ⟨?_⟩
  intro a b
  simpa [f,a.property,b.property] using allReach ⟨a.val,sub a.property⟩ ⟨b.val,sub b.property⟩

private theorem no_separator {W F : Type} [Fintype W] [Fintype F] [DecidableEq W]
    (ends : F → Sym2 W) (T : Finset W) (k : ℕ)
    (hl : ∀ e, ¬(ends e).IsDiag) (ht : Even T.card) (ho : ¬badModel (supportG ends) T)
    (hc : ∀ Y : Finset W, Odd (Y ∩ T).card → k ≤ (cutSet ends Y).card)
    (small : smaller (Fintype.card W + Fintype.card F) k) (hno : ¬Packing ends T k)
    (V : Finset W) (hcon : ((supportG ends).induce (V : Set W)).Connected)
    (hV : V = univ ∨ ∃ u ∈ T, Vᶜ = {u} ∧ (univ.filter (fun e => u ∈ ends e)).card = k)
    (v : W) (hv : v ∈ V) (hnon : (V.erase v).Nonempty) :
    ((supportG ends).induce ((V.erase v) : Set W)).Connected := by
  classical
  by_contra h
  obtain ⟨A,ha,hA,hB,sep⟩ := disconnected_split _ _ hnon h
  let B := V.erase v \ A
  let X := A ∪ Vᶜ
  let Y := B ∪ Vᶜ
  have subA : A ⊆ V := fun x hx => (mem_erase.mp (ha hx)).2
  have subB : B ⊆ V := fun x hx => (mem_erase.mp (mem_sdiff.mp hx).1).2
  have vA : v ∉ A := fun h => (mem_erase.mp (ha h)).1 rfl
  have vB : v ∉ B := fun h => (mem_erase.mp (mem_sdiff.mp h).1).1 rfl
  have Aconn : ((supportG ends).induce (↑(insert v A) : Set W)).Connected := by
    apply attached_at _ V _ v (insert_subset hv subA) (mem_insert_self _ _) hcon
    intro a ha' han b hb hab
    have am := (mem_insert.mp ha').resolve_left han
    by_contra hh
    have bm : b ∈ B := by simpa [B,hb] using hh
    exact sep a am b bm hab
  have Bconn : ((supportG ends).induce (↑(insert v B) : Set W)).Connected := by
    apply attached_at _ V _ v (insert_subset hv subB) (mem_insert_self _ _) hcon
    intro b hb' hbn a hav hab
    have bm := (mem_insert.mp hb').resolve_left hbn
    by_contra hh
    have an : a ≠ v := fun eq => hh (mem_insert.mpr (Or.inl eq))
    have am : a ∈ A := by by_contra h'; exact hh (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_erase.mpr ⟨an,hav⟩,h'⟩))
    exact sep a am b bm hab.symm
  have cx : Xᶜ = insert v B := by
    ext w
    simp only [X,B,mem_compl,mem_union,mem_insert,mem_sdiff,mem_erase]
    have a := @ha w
    rw [mem_erase] at a
    by_cases eq : w = v <;> simp_all
    tauto
  have cy : Yᶜ = insert v A := by
    ext w
    simp only [Y,B,mem_compl,mem_union,mem_insert,mem_sdiff,mem_erase]
    have a := @ha w
    rw [mem_erase] at a
    by_cases eq : w = v <;> simp_all
    tauto
  have get (L S : Finset W) (eq : Lᶜ = insert v S) (hS : S.Nonempty)
      (vS : v ∉ S) (conn : ((supportG ends).induce (↑(insert v S) : Set W)).Connected) :
      localPacking ends T L k := by
    apply get_local ends T L k small ht ho hc
    · rw [eq,card_insert_of_notMem vS]
      have := card_pos.mpr hS
      omega
    · have hh : ((L : Set W)ᶜ) = (insert v S : Finset W) := by
        rw [← eq]
        exact Set.ext fun w => mem_compl.symm
      rwa [hh]
  have hP := get X B cx hB vB Bconn
  have hQ := get Y A cy hA vA Aconn
  let C := univ.filter (fun e => ∃ u ∈ Vᶜ, u ∈ ends e)
  apply hno (vertex_glue ends hl T X Y ht k v C ?_ ?_ ?_ hP hQ)
  · intro x hx
    by_cases xV : x ∈ V <;> by_cases xA : x ∈ A <;> simp [X,Y,B,xV,xA,hx]
  · intro e a b ha' hb' ax by'
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_union.mp ax with aA|ao
    · rcases mem_union.mp by' with bB|bo
      · exfalso
        apply sep a aA b bB
        have ne : a ≠ b := by rintro rfl; exact (mem_sdiff.mp bB).2 aA
        obtain ⟨⟨s,t⟩,hst⟩ := Sym2.mk_surjective (ends e)
        change s(s,t) = ends e at hst
        rw [← hst,Sym2.mem_iff] at ha' hb'
        rcases ha' with rfl|rfl <;> rcases hb' with rfl|rfl <;>
          first | contradiction | exact (adj_iff_edge _ _ _).2 ⟨ne,e,hst.symm⟩ |
            exact (adj_iff_edge _ _ _).2 ⟨ne,e,hst.symm.trans Sym2.eq_swap⟩
      · exact ⟨b,bo,hb'⟩
    · exact ⟨a,ao,ha'⟩
  · rcases hV with rfl|⟨u,uT,eq,hdeg⟩
    · left; simp [C]
    · have eqs : C = univ.filter (fun e => u ∈ ends e) := by
        ext e
        simp [C,eq]
      right
      refine ⟨eqs ▸ hdeg,u,?_,uT,eqs⟩
      simp [X,Y,eq]

-- Build the five marked branch sets. In a connected remainder, two connected parts can grow to cover it.
private theorem assemble {W : Type} [DecidableEq W] (G : SimpleGraph W) (T : Finset W)
    (z : Fin 3 → W) (hinj : Function.Injective z) (ht : ∀ i, z i ∈ T)
    (A B : Finset W) (hd : Disjoint A B) (ha : ∀ i, z i ∉ A) (hb : ∀ i, z i ∉ B)
    (ca : (G.induce (A : Set W)).Connected) (cb : (G.induce (B : Set W)).Connected)
    (oa : Odd (A ∩ T).card) (ob : ¬Odd (B ∩ T).card)
    (ea : ∀ i, ∃ a ∈ A, G.Adj a (z i)) (eb : ∀ i, ∃ b ∈ B, G.Adj b (z i)) : badModel G T := by
  classical
  let sets : Fin 5 → Finset W := ![A,B,{z 0},{z 1},{z 2}]
  have zne (i j : Fin 3) (h : i ≠ j) : z i ≠ z j := hinj.ne h
  have ad (i) : Disjoint A {z i} := by simp [ha]
  have bd (i) : Disjoint B {z i} := by simp [hb]
  have pair (i j : Fin 3) (h : i ≠ j) : Disjoint ({z i} : Finset W) {z j} := by simp [zne i j h]
  have sing (a : W) : (G.induce (↑({a} : Finset W) : Set W)).Connected := by
    rw [coe_singleton]
    exact SimpleGraph.Connected.of_subsingleton
  refine ⟨sets,?_,?_,?_,?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      first | exact (h rfl).elim | exact hd | exact hd.symm | exact ad _ | exact bd _ | exact (ad _).symm | exact (bd _).symm | exact pair _ _ (by decide)
  · intro i
    fin_cases i <;> first | exact ca | exact cb | exact sing _
  · intro i
    fin_cases i <;> simp [sets,oa,ob,ht,Fin.isValue]
  · have a0 (i : Fin 3) : ∃ a ∈ A, ∃ b ∈ ({z i} : Finset W), G.Adj a b := by simpa using ea i
    have b0 (i : Fin 3) : ∃ a ∈ B, ∃ b ∈ ({z i} : Finset W), G.Adj a b := by simpa using eb i
    intro i j hi hj
    fin_cases i <;> fin_cases j <;> first | exact a0 _ | exact b0 _ | solve | norm_num at hi | norm_num at hj

private theorem boundary_edge {W : Type} [DecidableEq W] (G : SimpleGraph W) (U S : Finset W)
    (hc : (G.induce (U : Set W)).Connected) (hs : S.Nonempty) (hsub : S ⊆ U) (hproper : S ≠ U) :
    ∃ a ∈ S, ∃ b ∈ U \ S, G.Adj a b := by
  classical
  by_contra! h
  have ex : ¬ U ⊆ S := fun hu => hproper (Subset.antisymm hsub hu)
  obtain ⟨b,bu,bs⟩ := not_subset.mp ex
  obtain ⟨a,ha⟩ := hs
  have r := ((G.induce (U : Set W)).reachable_iff_reflTransGen ⟨a,hsub ha⟩ ⟨b,bu⟩).mp
    (hc ⟨a,hsub ha⟩ ⟨b,bu⟩)
  apply bs
  suffices ∀ (y : U), Relation.ReflTransGen (G.induce (U : Set W)).Adj ⟨a,hsub ha⟩ y → y.val ∈ S by
    exact this _ r
  intro y path
  induction path with
  | refl => exact ha
  | @tail s t _ hst ih =>
    by_contra ht
    exact h _ ih _ (mem_sdiff.mpr ⟨t.property,ht⟩) hst

private theorem grow_one {W : Type} [DecidableEq W] (G : SimpleGraph W) (A : Finset W)
    (hc : (G.induce (A : Set W)).Connected) (a b : W) (ha : a ∈ A) (he : G.Adj a b) :
    (G.induce (↑(insert b A) : Set W)).Connected := by
  rw [coe_insert, ← Set.singleton_union]
  apply G.connected_induce_union _ hc.preconnected (Set.mem_singleton b) ha he.symm
  exact (SimpleGraph.Connected.of_subsingleton (G := G.induce {b})).preconnected

private theorem extend_two {W : Type} [DecidableEq W] (G : SimpleGraph W) (U : Finset W)
    (conn : (G.induce (U : Set W)).Connected) (A B : Finset W)
    (sub : A ∪ B ⊆ U) (hd : Disjoint A B) (ca : (G.induce (A : Set W)).Connected)
    (cb : (G.induce (B : Set W)).Connected) :
    ∃ A' B' : Finset W, A ⊆ A' ∧ B ⊆ B' ∧ A' ∪ B' = U ∧ Disjoint A' B' ∧
      (G.induce (A' : Set W)).Connected ∧ (G.induce (B' : Set W)).Connected := by
  classical
  by_cases eq : A ∪ B = U
  · exact ⟨A,B,Subset.rfl,Subset.rfl,eq,hd,ca,cb⟩
  obtain ⟨a,ha⟩ := ca.nonempty
  obtain ⟨x,hx,y,hy,hxy⟩ := boundary_edge G U _ conn ⟨a,mem_union_left _ ha⟩ sub eq
  obtain ⟨yu,yn⟩ := mem_sdiff.mp hy
  have ya : y ∉ A := fun h => yn (mem_union_left _ h)
  have yb : y ∉ B := fun h => yn (mem_union_right _ h)
  rcases mem_union.mp hx with xa|xb
  · have sub' : insert y A ∪ B ⊆ U := by rwa [insert_union,insert_subset_iff, and_iff_right yu]
    obtain ⟨L,R,hL,hR,eq',d,c₁,c₂⟩ := extend_two G U conn (insert y A) B sub'
      (by simpa [yb] using hd) (grow_one G A ca x y xa hxy) cb
    exact ⟨L,R,(subset_insert _ _).trans hL,hR,eq',d,c₁,c₂⟩
  · have sub' : A ∪ insert y B ⊆ U := by rwa [union_insert,insert_subset_iff,and_iff_right yu]
    obtain ⟨L,R,hL,hR,eq',d,c₁,c₂⟩ := extend_two G U conn A (insert y B) sub'
      (by simpa [ya] using hd) ca (grow_one G B cb x y xb hxy)
    exact ⟨L,R,hL,(subset_insert _ _).trans hR,eq',d,c₁,c₂⟩
termination_by U.card - (A ∪ B).card
decreasing_by all_goals
  have H := card_lt_card (show A ∪ B ⊂ U from Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
  first | rw [insert_union,card_insert_of_notMem yn] | rw [union_insert,card_insert_of_notMem yn]
  omega

private theorem components {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) (U : Finset W) :
    ∃ (I : Type) (_ : Fintype I) (K : I → Finset W), (∀ i, K i ⊆ U) ∧
      (∀ w ∈ U, ∃ i, w ∈ K i) ∧ Pairwise (fun i j => Disjoint (K i) (K j)) ∧
      (∀ i, (G.induce (K i : Set W)).Connected) ∧
      ∀ i a, a ∈ K i → ∀ b ∈ U, G.Adj a b → b ∈ K i := by
  classical
  let H := G.induce (U : Set W)
  let inc := Function.Embedding.subtype (· ∈ U)
  let K (i : H.ConnectedComponent) := i.supp.toFinset.map inc
  have mem (i : H.ConnectedComponent) (w : U) : w.val ∈ K i ↔ H.connectedComponentMk w = i := by
    change inc w ∈ i.supp.toFinset.map inc ↔ _
    rw [mem_map',Set.mem_toFinset]
    rfl
  have sub (i : H.ConnectedComponent) : K i ⊆ U := fun _ hw => property_of_mem_map_subtype _ hw
  refine ⟨H.ConnectedComponent,inferInstance,K,sub,?_,?_,?_,?_⟩
  · exact fun w hw => ⟨_,(mem _ ⟨w,hw⟩).2 rfl⟩
  · intro i j ne
    apply disjoint_left.mpr
    intro w hi hj
    let v : U := ⟨w,sub i hi⟩
    exact ne (((mem i v).1 hi).symm.trans ((mem j v).1 hj))
  · intro i
    let f : i.toSimpleGraph →g G.induce (K i : Set W) :=
      { toFun := fun a => ⟨a.val.val,(mem i a.val).2 a.property⟩
        map_rel' := fun h => h }
    apply i.connected_toSimpleGraph.map f
    intro w
    let a : U := ⟨w.val,sub _ w.property⟩
    exact ⟨⟨a,(mem i a).1 w.property⟩,rfl⟩
  · intro i a ha b hb hab
    let x : U := ⟨a,sub _ ha⟩
    let y : U := ⟨b,hb⟩
    have he := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (show H.Adj x y from hab)
    exact (mem i y).2 (he.symm.trans ((mem i x).1 ha))

private theorem parity_partition {W I : Type} [Fintype I] [DecidableEq W] (T U : Finset W)
    (K : I → Finset W) (sub : ∀ i, K i ⊆ U) (cov : ∀ w ∈ U, ∃ i, w ∈ K i)
    (ds : Pairwise (fun i j => Disjoint (K i) (K j))) :
    (U ∩ T).card = ∑ i, (K i ∩ T).card := by
  classical
  have eq : U ∩ T = univ.biUnion (fun i => K i ∩ T) := by
    ext w
    simp only [mem_inter,mem_biUnion,mem_univ,true_and]
    constructor
    · rintro ⟨h,h'⟩
      obtain ⟨i,hi⟩ := cov w h
      exact ⟨i,hi,h'⟩
    · rintro ⟨i,hi,h⟩
      exact ⟨sub i hi,h⟩
  rw [eq]
  exact card_biUnion (fun i _ j _ hij => (ds hij).mono inter_subset_left inter_subset_left)

private theorem reach_each_terminal {W I : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (H : W → Prop) (z : Fin 3 → W) (hz : Function.Injective z)
    (ht : ∀ i, H (z i)) (Z U : Finset W) (eqU : U = Zᶜ) (cardZ : Z.card = 3)
    (memZ : ∀ i, z i ∈ Z) (K : I → Finset W) (sub : ∀ i, K i ⊆ U)
    (con : ∀ i, (G.induce (K i : Set W)).Connected)
    (close : ∀ i a, a ∈ K i → ∀ b ∈ U, G.Adj a b → b ∈ K i)
    (safe : ∀ C : Finset W, C.card ≤ 2 → (∃ w ∈ C, H w) → Cᶜ.Nonempty →
      (G.induce (↑(Cᶜ) : Set W)).Connected) :
    ∀ i j, ∃ a ∈ K i, G.Adj a (z j) := by
  classical
  intro i j
  let C := Z.erase (z j)
  have size : C.card ≤ 2 := by simp [C,card_erase_of_mem (memZ j),cardZ]
  obtain ⟨l,hl⟩ := exists_ne j
  have other : z l ∈ C := mem_erase.mpr ⟨hz.ne hl,memZ l⟩
  have inside : K i ⊆ Cᶜ := by
    intro w hw
    have hu := sub i hw
    rw [eqU,mem_compl] at hu
    exact mem_compl.mpr fun h => hu (mem_erase.mp h).2
  have jc : z j ∈ Cᶜ := mem_compl.mpr (notMem_erase _ _)
  have ne : K i ≠ Cᶜ := by
    intro eq
    have hu := sub i (eq ▸ jc)
    rw [eqU,mem_compl] at hu
    exact hu (memZ j)
  obtain ⟨a,ha,b,hb,he⟩ := boundary_edge G Cᶜ (K i) (safe _ size ⟨_,other,ht l⟩ ⟨_,jc⟩)
    (by obtain ⟨a,ha⟩ := (con i).nonempty; exact ⟨a,ha⟩) inside ne
  have bu : b ∉ U := fun hu => (mem_sdiff.mp hb).2 (close i a ha b hu he)
  have bc := (mem_compl.mp (mem_sdiff.mp hb).1)
  have eq : b = z j := by
    by_contra h
    exact bc (mem_erase.mpr ⟨h,by simpa [eqU] using bu⟩)
  exact ⟨a,ha,eq ▸ he⟩

-- If all remaining components are odd, their cuts charge the three marked vertices at most three times the threshold in total.
private theorem cut_budget {W F I : Type} [Fintype W] [Fintype F] [Fintype I] [DecidableEq W]
    (ends : F → Sym2 W) (Z U : Finset W) (eqU : U = Zᶜ) (K : I → Finset W) (sub : ∀ i, K i ⊆ U)
    (ds : Pairwise (fun i j => Disjoint (K i) (K j)))
    (close : ∀ i a, a ∈ K i → ∀ b ∈ U, (supportG ends).Adj a b → b ∈ K i)
    (k : ℕ) (hZ : ∀ v ∈ Z, (univ.filter (fun e => v ∈ ends e)).card = k) :
    ∑ i, (cutSet ends (K i)).card ≤ Z.card * k := by
  classical
  let C i := cutSet ends (K i)
  let D (v : W) := univ.filter (fun e => v ∈ ends e)
  have noZ (i w) (hw : w ∈ K i) : w ∉ Z := mem_compl.mp (eqU ▸ sub i hw)
  have cross (i e) (he : e ∈ C i) : ∃ a ∈ K i, ∃ b ∈ Z, ends e = s(a,b) := by
    obtain ⟨a,b,hab,ha,hb⟩ := (mem_cross _ _ _).1 he
    refine ⟨a,ha,b,?_,hab⟩
    by_contra hz
    apply hb (close i a ha b (by simpa [eqU] using hz) ?_)
    exact (adj_iff_edge _ _ _).2 ⟨fun h => hb (h ▸ ha),e,hab⟩
  have dis : (↑(univ : Finset I) : Set I).PairwiseDisjoint C := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro e hi hj
    obtain ⟨a,ha,b,hb,he⟩ := cross i e hi
    obtain ⟨s,hs,t,ht,he'⟩ := cross j e hj
    rcases Sym2.eq_iff.mp (he.symm.trans he') with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact disjoint_left.mp (ds hij) ha hs
    · exact noZ i _ ha ht
  have subset : univ.biUnion C ⊆ Z.biUnion D := by
    intro e he
    obtain ⟨i,_,hc⟩ := mem_biUnion.mp he
    obtain ⟨a,ha,b,hb,h⟩ := cross i e hc
    exact mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨mem_univ _,h ▸ Sym2.mem_mk_right _ _⟩⟩
  calc
    _ = (univ.biUnion C).card := (card_biUnion dis).symm
    _ ≤ (Z.biUnion D).card := card_le_card subset
    _ ≤ ∑ v ∈ Z, (D v).card := card_biUnion_le
    _ = _ := sum_const_nat hZ

private theorem select_mixed {W F I : Type} [Fintype W] [Fintype F] [Fintype I] [DecidableEq W]
    (ends : F → Sym2 W) (hl : ∀ e, ¬ (ends e).IsDiag) (T Z U : Finset W) (k : ℕ)
    (eqU : U = Zᶜ) (cardZ : Z.card = 3) (oddU : Odd (U ∩ T).card)
    (hZ : ∀ z ∈ Z, (univ.filter (fun e => z ∈ ends e)).card = k)
    (x : W) (xu : x ∈ U) (xl : ¬ (x ∈ T ∧ (univ.filter (fun e => x ∈ ends e)).card = k))
    (K : I → Finset W) (sub : ∀ i, K i ⊆ U) (cov : ∀ w ∈ U, ∃ i, w ∈ K i)
    (ds : Pairwise (fun i j => Disjoint (K i) (K j)))
    (con : ∀ i, ((supportG ends).induce (K i : Set W)).Connected)
    (close : ∀ i a, a ∈ K i → ∀ b ∈ U, (supportG ends).Adj a b → b ∈ K i)
    (nc : ¬((supportG ends).induce (U : Set W)).Connected)
    (cut : ∀ A : Finset W, Odd (A ∩ T).card → k ≤ (cutSet ends A).card)
    (tightSmall : ∀ A : Finset W, Odd (A ∩ T).card → (cutSet ends A).card = k →
      A.card ≤ 1 ∨ Aᶜ.card ≤ 1) :
    ∃ i j, Odd (K i ∩ T).card ∧ ¬Odd (K j ∩ T).card := by
  classical
  obtain ⟨c,hc⟩ := cov x xu
  have hpar := (parity_partition T U K sub cov ds) ▸ oddU
  have someOdd : ∃ i, Odd (K i ∩ T).card := by
    by_contra! h
    have he := even_sum (s := (univ : Finset I)) (f := fun i => (K i ∩ T).card)
      (fun i _ => Nat.not_odd_iff_even.mp (h i))
    exact (Nat.not_odd_iff_even.mpr he) hpar
  obtain ⟨i,hi⟩ := someOdd
  suffices he : ∃ j, ¬Odd (K j ∩ T).card by obtain ⟨j,hj⟩ := he; exact ⟨i,j,hi,hj⟩
  by_contra! allOdd
  have countOdd : Odd (Fintype.card I) := by
    simpa [allOdd] using (odd_sum_iff_odd_card_odd _).mp hpar
  have many : 3 ≤ Fintype.card I := by
    by_contra! h
    have hle : Fintype.card I ≤ 1 := by rw [Nat.odd_iff] at countOdd; omega
    have full : K c = U := by
      apply Subset.antisymm (sub c)
      intro w hw
      obtain ⟨j,hj⟩ := cov _ hw
      rwa [Fintype.card_le_one_iff.mp hle c j]
    exact nc (full ▸ con c)
  have lower (j : I) := cut (K j) (allOdd j)
  have strict : k < (cutSet ends (K c)).card := by
    by_contra! hle
    have eq := le_antisymm hle (lower c)
    rcases tightSmall (K c) (allOdd c) eq with h|h
    · obtain ⟨v,hv⟩ := card_eq_one.mp (show (K c).card = 1 by
        have := card_pos.mpr (show (K c).Nonempty from ⟨x,hc⟩)
        omega)
      have xv : x = v := mem_singleton.mp (hv ▸ hc)
      subst v
      rw [hv,cut_at ends hl] at eq
      apply xl ⟨?_,eq⟩
      by_contra hn
      have hg := allOdd c
      simp [hv,hn] at hg
    · have zsub : Z ⊆ (K c)ᶜ := by
        intro z hz
        exact mem_compl.mpr fun hz' => (mem_compl.mp (eqU ▸ sub c hz')) hz
      have lt := card_le_card zsub
      omega
  have big := Finset.sum_lt_sum (s := (univ : Finset I)) (f := fun _ => k)
    (g := fun i => (cutSet ends (K i)).card) (fun i _ => lower i) ⟨c,mem_univ _,strict⟩
  simp only [sum_const,card_univ,smul_eq_mul] at big
  have small := cut_budget ends Z U eqU K sub ds close k hZ
  rw [cardZ] at small
  exact (not_lt_of_ge (Nat.mul_le_mul_right k many)) (big.trans_le small)

private theorem partition_case {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    (T Z U : Finset W) (eqU : U = Zᶜ) (par : Odd (U ∩ T).card)
    (z : Fin 3 → W) (inj : Function.Injective z) (ht : ∀ i, z i ∈ T) (memZ : ∀ i, z i ∈ Z)
    (x : W) (xu : x ∈ U) (D : Finset W) (du : D ⊆ U) (xd : x ∉ D)
    (cd : (G.induce (D : Set W)).Connected) (xa : ∀ i, G.Adj x (z i))
    (da : ∀ i, ∃ w ∈ D, G.Adj w (z i)) (cu : (G.induce (U : Set W)).Connected) : badModel G T := by
  classical
  have dis : Disjoint {x} D := by simpa using xd
  have sub : {x} ∪ D ⊆ U := union_subset (singleton_subset_iff.mpr xu) du
  have sing : (G.induce (↑({x} : Finset W) : Set W)).Connected := by
    rw [coe_singleton]; exact SimpleGraph.Connected.of_subsingleton
  obtain ⟨A,B,as,bs,eq,hd,cA,cB⟩ := extend_two G U cu {x} D sub dis sing cd
  have noZ : ∀ i, z i ∉ A ∧ z i ∉ B := by
    intro i
    have h : z i ∉ A ∪ B := by rw [eq,eqU,mem_compl]; exact not_not.mpr (memZ i)
    simpa using h
  have ea (i) : ∃ a ∈ A, G.Adj a (z i) := ⟨x,as (mem_singleton_self _),xa i⟩
  have eb (i) : ∃ b ∈ B, G.Adj b (z i) := by obtain ⟨w,hw,h⟩ := da i; exact ⟨w,bs hw,h⟩
  have eqc : U ∩ T = (A ∩ T) ∪ (B ∩ T) := by rw [← eq,union_inter_distrib_right]
  rw [eqc,card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left),Nat.odd_iff] at par
  by_cases h : Odd (A ∩ T).card
  · apply assemble G T z inj ht A B hd (fun i => (noZ i).1) (fun i => (noZ i).2) cA cB h _ ea eb
    rw [Nat.odd_iff] at h ⊢
    omega
  · apply assemble G T z inj ht B A hd.symm (fun i => (noZ i).2) (fun i => (noZ i).1) cB cA _ h eb ea
    rw [Nat.odd_iff] at h ⊢
    omega

-- A shortest path between loose vertices has only tight internal vertices. Menger gives three disjoint branches.
private theorem nearest_pair {W : Type} [DecidableEq W] (G : SimpleGraph W) (H : W → Prop)
    (hc : G.Preconnected) (hh : ∃ x y, x ≠ y ∧ ¬H x ∧ ¬H y) :
    ∃ x y, x ≠ y ∧ ¬H x ∧ ¬H y ∧ ∃ p : G.Walk x y, p.IsPath ∧
      ∀ w ∈ p.support, w ≠ x → w ≠ y → H w := by
  classical
  let possible (n : ℕ) := ∃ x y, x ≠ y ∧ ¬H x ∧ ¬H y ∧ ∃ p : G.Walk x y, p.IsPath ∧ p.length = n
  have ex : ∃ n, possible n := by
    obtain ⟨a,b,ne,ha,hb⟩ := hh
    obtain ⟨p,hp⟩ := (hc a b).exists_isPath
    exact ⟨_,a,b,ne,ha,hb,p,hp,rfl⟩
  obtain ⟨x,y,hxy,hx,hy,p,hp,hlen⟩ := Nat.find_spec ex
  refine ⟨x,y,hxy,hx,hy,p,hp,?_⟩
  intro w hw h₁ h₂
  by_contra wh
  have shorter := p.length_takeUntil_lt_length hw h₂
  apply (Nat.find_min ex (hlen ▸ shorter))
  exact ⟨x,w,h₁.symm,hx,wh,p.takeUntil w hw,hp.takeUntil hw,rfl⟩

private theorem avoid_middle {W : Type} [DecidableEq W] (G : SimpleGraph W) (x y : W)
    (hxy : x ≠ y) (hna : ¬G.Adj x y) (C : Finset W)
    (p : G.Walk x y) (hp : p.IsPath) (avoid : ∀ w ∈ p.support, w ≠ x → w ≠ y → w ∉ C) :
    ∃ a, G.Adj x a ∧ ∃ b, G.Adj y b ∧ ∃ q : G.Walk a b, q.IsPath ∧
      ∀ w ∈ q.support, w ≠ x ∧ w ≠ y ∧ w ∉ C := by
  have hn := SimpleGraph.Walk.not_nil_of_ne (p := p) hxy
  have h₁ := p.adj_snd hn
  have hn' := SimpleGraph.Walk.not_nil_of_ne (p := p.tail) (show p.snd ≠ y from fun h => hna (h ▸ h₁))
  let q := p.tail.dropLast
  have eq : p.support = x :: (q.support ++ [y]) := by
    rw [p.tail.support_dropLast_concat hn',p.cons_support_tail hn]
  have nd := hp.support_nodup
  rw [eq,List.nodup_cons,List.nodup_append] at nd
  refine ⟨_,h₁,_,(p.tail.adj_penultimate hn').symm,q,hp.tail.dropLast,?_⟩
  intro w hw
  have wx : w ≠ x := fun h => nd.1 (by simp [← h,hw])
  have wy : w ≠ y := nd.2.2.2 w hw y (by simp)
  exact ⟨wx,wy,avoid w (by rw [eq]; simp [hw]) wx wy⟩

private theorem three_paths {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    (H : W → Prop) (hc : G.Preconnected) (hh : ∃ x y, x ≠ y ∧ ¬H x ∧ ¬H y)
    (edge : ∀ x y, G.Adj x y → H x ∨ H y)
    (safe : ∀ C : Finset W, C.card ≤ 2 → (∃ w ∈ C, H w) → Cᶜ.Nonempty →
      (G.induce (↑(Cᶜ) : Set W)).Connected) :
    ∃ x y : W, x ≠ y ∧ ¬H x ∧ ¬H y ∧
    ∃ P : Fin 3 → Finset W, Pairwise (fun i j => Disjoint (P i) (P j)) ∧
      (∀ i, x ∉ P i ∧ y ∉ P i) ∧
      ∀ i, ∃ a, G.Adj x a ∧ ∃ b, G.Adj y b ∧ ∃ q : G.Walk a b, q.IsPath ∧ q.support.toFinset = P i := by
  classical
  obtain ⟨x,y,ne,hx,hy,p,hp,ph⟩ := nearest_pair G H hc hh
  have notadj : ¬ G.Adj x y := fun h => (edge _ _ h).elim hx hy
  let U : Finset W := {x,y}ᶜ
  obtain ⟨F,C,hF,hd,hCU,hle,hit⟩ := JoinMenger.finite_region JoinMenger.vertex G
    (G.neighborSet x) (G.neighborSet y) U
  have Cx : x ∉ C := fun h => (by simp [U] : x ∉ U) (hCU h)
  have Cy : y ∉ C := fun h => (by simp [U] : y ∉ U) (hCU h)
  have h3 : 3 ≤ C.card := by
    by_contra! hsize
    have path : ∃ r : G.Walk x y, r.IsPath ∧ ∀ w ∈ r.support, w ≠ x → w ≠ y → w ∉ C := by
      by_cases occ : ∃ w ∈ C, H w
      · have con := safe C (by omega) occ ⟨x,mem_compl.mpr Cx⟩
        obtain ⟨r,hr⟩ := con.exists_isPath ⟨x,mem_compl.mpr Cx⟩ ⟨y,mem_compl.mpr Cy⟩
        let inc := SimpleGraph.Embedding.induce (G := G) (↑(Cᶜ) : Set W)
        refine ⟨r.map inc.toHom,hr.map inc.injective,?_⟩
        intro w hw _ _
        have hm : w ∈ r.support.map inc.toHom := (SimpleGraph.Walk.support_map _ _) ▸ hw
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hm
        exact mem_compl.mp a.property
      · exact ⟨p,hp,fun w hw h₁ h₂ hC => occ ⟨w,hC,ph w hw h₁ h₂⟩⟩
    obtain ⟨r,hr,ha⟩ := path
    obtain ⟨a,xa,b,yb,q,hq,avoid⟩ := avoid_middle G x y ne notadj C r hr ha
    obtain ⟨w,wC,wq⟩ := hit q.support.toFinset ⟨a,xa,b,yb,q,hq,rfl⟩ (by
      intro w hw
      obtain ⟨w1,w2,_⟩ := avoid w (List.mem_toFinset.mp hw)
      simp [U,w1,w2])
    exact (avoid w (List.mem_toFinset.mp wq)).2.2 wC
  have kF : 3 ≤ F.card := h3.trans hle
  let f (i : Fin 3) : F := (Fintype.equivFin F).symm ⟨i.val, by simpa using i.isLt.trans_le kF⟩
  have inj : Function.Injective f := by
    intro i j h
    exact Fin.ext (congrArg (fun v : Fin (Fintype.card F) => v.val) ((Fintype.equivFin F).symm.injective h))
  refine ⟨x,y,ne,hx,hy,fun i => (f i).val,fun i j h => hd (f i).property (f j).property
    (fun eq => h (inj (Subtype.ext eq))),?_,fun i => (hF _ (f i).property).1⟩
  intro i
  have := (hF _ (f i).property).2
  exact ⟨fun h => (by simp [U] : x ∉ U) (this h), fun h => (by simp [U] : y ∉ U) (this h)⟩

private theorem seeds {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    (H : W → Prop) (hc : G.Preconnected) (hh : ∃ x y, x ≠ y ∧ ¬H x ∧ ¬H y)
    (edge : ∀ x y, G.Adj x y → H x ∨ H y)
    (safe : ∀ C : Finset W, C.card ≤ 2 → (∃ w ∈ C, H w) → Cᶜ.Nonempty →
      (G.induce (↑(Cᶜ) : Set W)).Connected) :
    ∃ (z : Fin 3 → W) (x : W) (D : Finset W), Function.Injective z ∧ (∀ i, H (z i)) ∧ ¬H x ∧
      x ∉ D ∧ (∀ i, z i ∉ D) ∧ (G.induce (D : Set W)).Connected ∧
      (∀ i, G.Adj x (z i)) ∧ ∀ i, ∃ w ∈ D, G.Adj w (z i) := by
  classical
  obtain ⟨x,y,xy,hx,hy,P,pd,avoid,paths⟩ := three_paths G H hc hh edge safe
  choose z hz b hb q hq hP using paths
  have zP (i) : z i ∈ P i := (hP i) ▸ List.mem_toFinset.mpr (q i).start_mem_support
  have zy (i) : z i ≠ y := fun he => (avoid i).2 (he ▸ zP i)
  let r (i) := (q i).concat (hb i).symm
  have notnil (i) : ¬ (r i).Nil := SimpleGraph.Walk.not_nil_of_ne (zy i)
  let K (i) := (r i).tail.support.toFinset
  let D := univ.biUnion K
  have yK (i) : y ∈ K i := List.mem_toFinset.mpr (r i).tail.end_mem_support
  have covers (i) (w : W) (hw : w ∈ K i) : w ≠ z i ∧ (w ∈ P i ∨ w = y) := by
    have hw' := List.mem_toFinset.mp hw
    have path : (r i).IsPath := (SimpleGraph.Walk.concat_isPath_iff _).2
      ⟨hq i,fun hy' => (avoid i).2 ((hP i) ▸ List.mem_toFinset.mpr hy')⟩
    have hn := path.support_nodup
    rw [← (r i).cons_support_tail (notnil i), List.nodup_cons] at hn
    refine ⟨fun h => hn.1 (h ▸ hw'),?_⟩
    have hmem : w ∈ (r i).support := by rw [← (r i).cons_support_tail (notnil i)]; exact List.mem_cons_of_mem _ hw'
    simp only [r,SimpleGraph.Walk.support_concat,List.mem_append,List.mem_singleton] at hmem
    exact hmem.imp_left (fun h => (hP i) ▸ List.mem_toFinset.mpr h)
  have yD : y ∈ D := mem_biUnion.mpr ⟨0,mem_univ _,yK 0⟩
  refine ⟨z,x,D,?_,fun i => (edge _ _ (hz i)).resolve_left hx,hx,?_,?_,?_,hz,?_⟩
  · intro i j eq
    by_contra hij
    exact disjoint_left.mp (pd hij) (zP i) (eq ▸ zP j)
  · intro hw
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hw
    exact (covers i x hi).2.elim (avoid i).1 xy
  · intro i hw
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hw
    obtain ⟨hne,hp'|hy'⟩ := covers j _ hj
    · exact disjoint_left.mp (pd (fun e => hne (congrArg z e))) (zP i) hp'
    · exact zy i hy'
  · apply G.induce_connected_of_patches y yD
    intro w hw
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hw
    have con : (G.induce (↑(K i) : Set W)).Connected := by
      have eqs : (K i : Set W) = {v | v ∈ (r i).tail.support} := Set.ext fun w => List.mem_toFinset
      rw [eqs]
      exact (r i).tail.connected_induce_support
    exact ⟨(K i : Set W),fun w h => mem_biUnion.mpr ⟨i,mem_univ _,h⟩,yK i,hi,con _ _⟩
  · intro i
    exact ⟨(r i).snd,mem_biUnion.mpr ⟨i,mem_univ _,List.mem_toFinset.mpr (r i).tail.start_mem_support⟩,
      ((r i).adj_snd (notnil i)).symm⟩

private theorem initial_conn {W F : Type} [Fintype W] [Fintype F] [DecidableEq W] (ends : F → Sym2 W)
    (non : Nonempty W) (pos : ∀ A : Finset W, A.Nonempty → Aᶜ.Nonempty → 0 < (cutSet ends A).card) :
    ((supportG ends).induce (↑(univ : Finset W) : Set W)).Connected := by
  classical
  by_contra hn
  obtain ⟨A,sub,ha,hb,sep⟩ := disconnected_split _ _ univ_nonempty hn
  have hh := split_count ends _ _ sub sep
  have hp := pos A ha (by obtain ⟨b,hb⟩ := hb; exact ⟨b,mem_compl.mpr (mem_sdiff.mp hb).2⟩)
  have empty : cutSet ends univ = ∅ := by simp [cutSet]
  rw [empty,card_empty] at hh
  omega

private theorem small_delete {W F : Type} [Fintype W] [Fintype F] [DecidableEq W]
    (ends : F → Sym2 W) (T : Finset W) (k : ℕ)
    (hl : ∀ e, ¬(ends e).IsDiag) (ht : Even T.card) (ho : ¬badModel (supportG ends) T)
    (hc : ∀ Y : Finset W, Odd (Y ∩ T).card → k ≤ (cutSet ends Y).card)
    (small : smaller (Fintype.card W + Fintype.card F) k) (hn : ¬Packing ends T k)
    (conn : ((supportG ends).induce (↑(univ : Finset W) : Set W)).Connected)
    (C : Finset W) (size : C.card ≤ 2)
    (good : ∃ u ∈ C, u ∈ T ∧ (univ.filter (fun e => u ∈ ends e)).card = k)
    (non : Cᶜ.Nonempty) : ((supportG ends).induce (↑(Cᶜ) : Set W)).Connected := by
  classical
  obtain ⟨u,hu,ut,ud⟩ := good
  obtain ⟨a,ha⟩ := non
  have ac := mem_compl.mp ha
  let V := (univ : Finset W).erase u
  have av : a ∈ V := mem_erase.mpr ⟨fun h => ac (h ▸ hu),mem_univ _⟩
  have hcon := no_separator ends T k hl ht ho hc small hn univ conn (Or.inl rfl) u (mem_univ _) ⟨a,av⟩
  have eq₁ : Vᶜ = {u} := by ext w; simp [V]
  have sz : (C.erase u).card ≤ 1 := by rw [card_erase_of_mem hu]; omega
  by_cases he : C.erase u = ∅
  · have eq : C = {u} := by simpa only [he,insert_empty_eq] using (insert_erase hu).symm
    have eq' : Cᶜ = V := by ext w; simp [eq,V]
    rwa [eq']
  · obtain ⟨b,hb⟩ := card_eq_one.mp (show (C.erase u).card = 1 by
        have := card_pos.mpr (nonempty_iff_ne_empty.mpr he); omega)
    have bC : b ∈ C.erase u := by rw [hb]; simp
    have eq : C = {u,b} := by rw [← insert_erase hu,hb]
    have eq' : Cᶜ = V.erase b := by ext w; simp [eq,V,and_comm]
    rw [eq']
    exact no_separator ends T k hl ht ho hc small hn V hcon (Or.inr ⟨u,ut,eq₁,ud⟩) b
      (mem_erase.mpr ⟨(mem_erase.mp bC).1,mem_univ _⟩) ⟨a,eq' ▸ ha⟩

-- Every minimal counterexample contains a forbidden branch model.
private theorem critical_model {W F : Type} [Fintype W] [Fintype F] [DecidableEq W]
    (ends : F → Sym2 W) (T : Finset W) (k : ℕ) (hk : 0 < k)
    (hl : ∀ e, ¬(ends e).IsDiag) (ht : Even T.card) (ho : ¬badModel (supportG ends) T)
    (hc : ∀ Y : Finset W, Odd (Y ∩ T).card → k ≤ (cutSet ends Y).card)
    (small : smaller (Fintype.card W + Fintype.card F) k) (hn : ¬ Packing ends T k)
    (loose : ∃ a b : W, a ≠ b ∧ ¬ (a ∈ T ∧ (univ.filter (fun e => a ∈ ends e)).card = k) ∧
        ¬ (b ∈ T ∧ (univ.filter (fun e => b ∈ ends e)).card = k)) : badModel (supportG ends) T := by
  classical
  let G := supportG ends
  let H (v : W) := v ∈ T ∧ (univ.filter (fun e => v ∈ ends e)).card = k
  have pos (A : Finset W) (a : A.Nonempty) (b : Aᶜ.Nonempty) := cut_pos ends T A k small hl ho hk hc a b hn
  have non : Nonempty W := ⟨loose.choose⟩
  have conn := initial_conn ends non pos
  have con : G.Preconnected := by
    intro a b
    exact (conn ⟨a,mem_univ _⟩ ⟨b,mem_univ _⟩).map (SimpleGraph.Embedding.induce _).toHom
  have safe := small_delete ends T k hl ht ho hc small hn conn
  have edge (x y : W) (ha : G.Adj x y) : H x ∨ H y := by
    obtain ⟨_,e,he⟩ := (adj_iff_edge _ _ _).1 ha
    obtain ⟨v,hv,vt,vd⟩ := stars_cover ends T hl ht k hk ho hc small hn e
    rw [he,Sym2.mem_iff] at hv
    rcases hv with rfl|rfl
    · exact Or.inl ⟨vt,vd⟩
    · exact Or.inr ⟨vt,vd⟩
  obtain ⟨z,x,D,inj,hz,hx,xd,zd,cd,xa,da⟩ := seeds G H con loose edge safe
  let Z := univ.image z
  let U := Zᶜ
  have cardZ : Z.card = 3 := by simp [Z,card_image_of_injective _ inj]
  have memZ (i) : z i ∈ Z := mem_image_of_mem _ (mem_univ _)
  have allZ (v : W) (hv : v ∈ Z) : H v := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact hz i
  have zsub : Z ⊆ T := fun w hw => (allZ w hw).1
  have oddU : Odd (U ∩ T).card := otherOdd Z T ht (by rw [inter_eq_left.mpr zsub,cardZ]; decide)
  have xu : x ∈ U := mem_compl.mpr (fun h => hx (allZ _ h))
  have du : D ⊆ U := by
    intro w hw
    apply mem_compl.mpr
    rintro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact zd i hw
  by_cases cu : (G.induce (U : Set W)).Connected
  · exact partition_case G T Z U rfl oddU z inj (fun i => (hz i).1) memZ x xu D du xd cd xa da cu
  have tightSmall (A : Finset W) (hA : Odd (A ∩ T).card) (hC : (cutSet ends A).card = k) :
      A.card ≤ 1 ∨ Aᶜ.card ≤ 1 := by
    by_contra! h
    have oa := otherOdd A T ht hA
    have hC' : (cutSet ends Aᶜ).card = k := by rwa [cut_complement]
    have hh := tight_side_conn ends T Aᶜ k oa hC' pos hc
    have heq : (↑(Aᶜ) : Set W) = (A : Set W)ᶜ := Set.ext fun _ => mem_compl
    rw [heq] at hh
    exact hn (from_tight ends T A k small ht ho hc hA h.1 h.2 hC
      (tight_side_conn ends T A k hA hC pos hc) hh)
  obtain ⟨I,fi,K,sub,cov,ds,conK,close⟩ := components G U
  obtain ⟨i,j,hi,hj⟩ := select_mixed ends hl T Z U k rfl cardZ oddU (fun v hv => (allZ v hv).2)
    x xu hx K sub cov ds conK close cu hc tightSmall
  have contacts := reach_each_terminal G H z inj hz Z U rfl cardZ memZ K sub conK close safe
  have avoid (c : I) (j : Fin 3) : z j ∉ K c := fun h => (mem_compl.mp (sub c h)) (memZ j)
  exact assemble G T z inj (fun j => (hz j).1) (K i) (K j) (ds (fun eq => hj (eq ▸ hi)))
    (avoid i) (avoid j) (conK i) (conK j) hi hj (contacts i) (contacts j)

private theorem exact_all (n : ℕ) :
    ∀ (W F : Type) [Fintype W] [Fintype F] [DecidableEq W] (ends : F → Sym2 W) (T : Finset W)
      (k : ℕ), Fintype.card W + Fintype.card F = n → exactFor ends T k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W F _ _ _ ends T k hs hl ht ho hc
    classical
    have small (m : ℕ) : smaller (Fintype.card W + Fintype.card F) m := by
      intro V E _ _ _ d U h
      exact ih _ (h.trans_eq hs) V E d U m rfl
    by_cases t0 : T = ∅
    · subst T
      refine ⟨fun _ => ∅,fun _ v => ?_,by simp [Pairwise]⟩
      simp
    cases k with
    | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
    | succ m =>
      have hits (X : Finset W) (hx : Odd (X ∩ T).card) :
          ∃ e ∈ (univ : Finset F), e ∈ cutSet ends X := by
        have h := hc X hx
        obtain ⟨e,he⟩ := card_pos.mp (by omega : 0 < (cutSet ends X).card)
        exact ⟨e,mem_univ _,he⟩
      obtain ⟨J,_,hj⟩ := join_of_hits ends hl T univ hits
      cases m with
      | zero => exact ⟨fun _ => J,fun _ => hj, fun i j hij => (hij (Fin.ext (by omega))).elim⟩
      | succ m =>
        obtain ⟨t,ht'⟩ := nonempty_iff_ne_empty.mpr t0
        have ot : Odd (({t} : Finset W) ∩ T).card := by simp [ht']
        obtain ⟨e,_,_⟩ := hits {t} ot
        by_contra noPack
        have prev := almost_packs ends T _ (small _) hl ht ho hc e
        have loose := two_loose ends hl T ht _ prev noPack
        exact ho (critical_model ends T _ (by omega) hl ht ho hc (small _) noPack loose)

theorem OMA.solution : OMA.R_opg_packing_t_joins_R1.H1 := by
  classical
  intro W F _ _ _ ends G hl he ho k hc
  apply exact_all _ W F ends univ k rfl hl (by simpa using he)
  · rintro ⟨B,hd,hcon,hp,ha⟩
    apply ho
    refine ⟨B,hd,hcon,by simpa using hp,?_⟩
    intro i j hi hj
    obtain ⟨a,ha,b,hb,h⟩ := ha i j hi hj
    exact ⟨a,ha,b,hb,((adj_iff_edge _ _ _).mp h).2⟩
  · simpa using hc

import OMAReductions.R_mo_382335_R1_H1_R1
-- Permutation expansion and evaluation from proofs/mo-382335.lean.
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

-- Crux: ∀ (n : Nat) (edges : List (Nat × Nat)), isValidGraph n edges →
--   ∀ (x y : Nat → Int), spinorIGHom n edges x y = permIGHom n edges x y.

open OMA.S_mo_382335

namespace OMA
namespace GraphProof

private theorem sum_flat {α β : Type} (l : List α) (f : α → List β) (g : β → Int) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

private theorem prod_mul {α : Type} (l : List α) (f g : α → Int) :
    (l.map (fun a => f a * g a)).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.prod_cons, ih]; ac_rfl

private theorem prod_const {α : Type} (l : List α) (c : Int) :
    (l.map (fun _ => c)).prod = c ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, pow_succ']

private theorem sum_swap {α β : Type} (l : List α) (m : List β) (f : α → β → Int) :
    (l.map fun a => (m.map (f a)).sum).sum =
    (m.map fun b => (l.map fun a => f a b).sum).sum := by
  induction l with
  | nil =>
    induction m with
    | nil => rfl
    | cons b m ih => simpa using ih
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [List.sum_map_add]

private def addRow {α : Type} (t : Nat → α) (v : Nat) (p : α) : Nat → α :=
  fun u => if u = v then p else t u

private def choices {α : Type} (D : Nat → List α) (vs : List Nat) : List (List α) :=
  vs.foldr (fun v acc => (D v).flatMap fun p => acc.map (p :: ·)) [[]]

private def tables {α : Type} (D : Nat → List α) (d : Nat → α) :
    List Nat → List (Nat → α)
  | [] => [d]
  | v :: vs => (D v).flatMap fun p => (tables D d vs).map fun t => addRow t v p

private def tableOf {α : Type} (d : Nat → α) : List Nat → List α → Nat → α
  | v :: vs, p :: ps => addRow (tableOf d vs ps) v p
  | _, _ => d

private theorem tables_eq {α : Type} (D : Nat → List α) (d : Nat → α) (vs : List Nat) :
    tables D d vs = (choices D vs).map (tableOf d vs) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [tables, choices, ih, List.map_flatMap, List.map_map, tableOf, Function.comp_def]

private theorem tables_congr {α β : Type} (D : Nat → List α) (R : Nat → α → β)
    (d : Nat → α) (vs : List Nat) :
    tables (fun v => (D v).map (R v)) (fun v => R v (d v)) vs =
      (tables D d vs).map (fun t v => R v (t v)) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [tables, List.map_flatMap, List.flatMap_map, ih, List.map_map]
    congr 1
    funext p
    congr 1
    funext t u
    simp only [Function.comp_apply, addRow]
    split <;> simp_all

private theorem tableOf_range' {α : Type} (d : Nat → α) (D : Nat → List α)
    (ps : List α) (s k : Nat) (hp : ps ∈ choices D (List.range' s k))
    (i : Nat) (hi : i < k) :
    tableOf d (List.range' s k) ps (s + i) = ps.getD i (d (s+i)) := by
  induction k generalizing s ps i with
  | zero => omega
  | succ k ih =>
    rw [List.range'_succ] at hp ⊢
    simp only [choices, List.foldr_cons, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨p, _, qs, hqs, rfl⟩ := hp
    change qs ∈ choices D (List.range' (s+1) k) at hqs
    cases i with
    | zero => simp [tableOf, addRow]
    | succ i =>
      simp only [tableOf, addRow, List.getD_cons_succ]
      rw [if_neg (by omega : s + (i+1) ≠ s)]
      simpa only [show s + (i+1) = s+1+i by omega] using
        ih qs (s+1) hqs i (by omega)

private theorem expand_tables {α : Type} (D : Nat → List α) (d : Nat → α)
    (W : Nat → α → Int) (vs : List Nat) (h : vs.Nodup) :
    ((tables D d vs).map (fun t => (vs.map fun v => W v (t v)).prod)).sum =
      (vs.map fun v => ((D v).map (W v)).sum).prod := by
  induction vs with
  | nil => simp [tables]
  | cons v vs ih =>
    obtain ⟨hv, hs⟩ := List.nodup_cons.mp h
    simp only [tables, sum_flat, List.map_map, Function.comp_apply, List.map_cons, List.prod_cons]
    have hterm (p : α) (t : Nat → α) :
        W v (addRow t v p v) * (vs.map fun u => W u (addRow t v p u)).prod =
          W v p * (vs.map fun u => W u (t u)).prod := by
      rw [show (vs.map fun u => W u (addRow t v p u)) =
          (vs.map fun u => W u (t u)) from
        List.map_congr_left fun u hu => by rw [addRow, if_neg (show u ≠ v from fun he => hv (he ▸ hu))]]
      simp [addRow]
    rw [← List.sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro p _
    rw [← ih hs, ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro t _
    exact hterm p t

private theorem insert_eq {α : Type} (x : α) (l : List α) :
    insertEverywhere x l = List.permutations'Aux x l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [insertEverywhere, List.permutations'Aux, ih]

private theorem perms_eq {α : Type} (l : List α) : perms l = l.permutations' := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [perms, List.permutations', ih, show insertEverywhere a = List.permutations'Aux a from
      funext (insert_eq a)]

private theorem lookup_absent (l p : List Nat) (j : Nat) (h : j ∉ l) :
    lookupAssoc (l.zip p) j = j := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih =>
    cases p with
    | nil => rfl
    | cons b p =>
      simp only [List.mem_cons, not_or] at h
      simp [lookupAssoc, Ne.symm h.1, ih p h.2]

private theorem lookup_zip_map (l : List Nat) (f : Nat → Nat) (j : Nat) (h : j ∈ l) :
    lookupAssoc (l.zip (l.map f)) j = f j := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases e : a = j
    · simp [lookupAssoc, e]
    · simp [lookupAssoc, e, ih (by simpa [Ne.symm e] using h)]

private theorem map_lookup_zip (l p : List Nat) (h : l.Nodup) (hl : p.length = l.length) :
    l.map (lookupAssoc (l.zip p)) = p := by
  induction l generalizing p with
  | nil => cases p <;> simp_all
  | cons a l ih =>
    cases p with
    | nil => simp at hl
    | cons b p =>
      obtain ⟨ha, hd⟩ := List.nodup_cons.mp h
      simp only [List.length_cons, Nat.succ.injEq] at hl
      simp only [List.zip_cons_cons, List.map_cons, lookupAssoc, beq_self_eq_true, if_true]
      congr 1
      calc
        _ = l.map (lookupAssoc (l.zip p)) := by
          apply List.map_congr_left
          intro j hj
          simp only [beq_iff_eq, if_neg (show a ≠ j from fun he => ha (he.symm ▸ hj))]
        _ = p := ih p hd hl

private def darts (E : List (Nat × Nat)) : List (Nat × Nat) :=
  E.flatMap fun e => [e, e.swap]

private theorem darts_cons (e : Nat × Nat) (E : List (Nat × Nat)) :
    darts (e :: E) = e :: e.swap :: darts E := rfl

private theorem dart_mem (E : List (Nat × Nat)) (i j : Nat) :
    (i,j) ∈ darts E ↔ (i,j) ∈ E ∨ (j,i) ∈ E := by
  simp only [darts, List.mem_flatMap, Prod.exists, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq, Prod.swap_prod_mk]
  constructor
  · rintro ⟨a,b,hm,he | he⟩
    · obtain ⟨rfl,rfl⟩ := he; exact Or.inl hm
    · obtain ⟨rfl,rfl⟩ := he; exact Or.inr hm
  · rintro (h|h)
    · exact ⟨i,j,h,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨j,i,h,Or.inr ⟨rfl,rfl⟩⟩

private theorem darts_nodup (n : Nat) (E : List (Nat × Nat)) (h : isValidGraph n E) :
    (darts E).Nodup := by
  induction E with
  | nil => simp [darts]
  | cons e E ih =>
    rcases e with ⟨i,j⟩
    have hn : (i,j) ∈ (i,j) :: E := by simp
    have hh : isValidGraph n E :=
      ⟨(List.nodup_cons.mp h.1).2,
        fun a ha => h.2.1 a (by simp [ha]),
        fun a ha hb => h.2.2 a (by simp [ha]) (by simp [hb])⟩
    have f := (List.nodup_cons.mp h.1).1
    have g : (j,i) ∉ E := fun hb => h.2.2 (i,j) hn (by simp [hb])
    have hg := (h.2.1 (i,j) hn).2.2
    have hd := ih hh
    simp only [darts_cons, Prod.swap_prod_mk, List.nodup_cons, List.mem_cons, dart_mem, not_or]
    exact ⟨⟨fun he => hg (congrArg Prod.fst he), f, g⟩, ⟨g, f⟩, hd⟩

private theorem neighbors_eq (E : List (Nat × Nat)) (v : Nat) (h : ∀ e ∈ E, e.1 ≠ e.2) :
    neighbors E v = ((darts E).filter (fun e => e.1 == v)).map Prod.snd := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    rcases e with ⟨i,j⟩
    have hn : i ≠ j := h (i,j) (by simp)
    have ht := ih (fun e he => h e (by simp [he]))
    by_cases hi : i = v <;> by_cases hj : j = v
    · exact (hn (hi.trans hj.symm)).elim
    all_goals
      simp only [neighbors, List.filterMap_cons, Prod.fst, Prod.snd, beq_iff_eq] at ht ⊢
      simp [darts_cons, hi, hj, ht]

private theorem neighbors_mem (n : Nat) (E : List (Nat × Nat)) (h : isValidGraph n E)
    (v j : Nat) :
    j ∈ neighbors E v ↔ (v,j) ∈ E ∨ (j,v) ∈ E := by
  rw [neighbors_eq E v (fun e he => (h.2.1 e he).2.2), ← dart_mem]
  simp [List.mem_map, Prod.exists, and_assoc, and_left_comm, and_comm]

private theorem neighbors_nodup (n : Nat) (E : List (Nat × Nat)) (h : isValidGraph n E)
    (v : Nat) : (neighbors E v).Nodup := by
  rw [neighbors_eq E v (fun e he => (h.2.1 e he).2.2)]
  refine List.Nodup.map_on ?_ ((darts_nodup n E h).filter _)
  intro a ha b hb he
  have hav : a.1 = v := beq_iff_eq.mp (List.mem_filter.mp ha).2
  have hbv : b.1 = v := beq_iff_eq.mp (List.mem_filter.mp hb).2
  exact Prod.ext (hav.trans hbv.symm) he

private theorem prod_single (vs : List Nat) (v : Nat) (c : Int)
    (h : vs.Nodup) (hv : v ∈ vs) :
    (vs.map fun u => if v = u then c else 1).prod = c := by
  induction vs with
  | nil => simp at hv
  | cons a vs ih =>
    obtain ⟨ha, hs⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hv with rfl | hv
    · simp only [List.map_cons, List.prod_cons, if_pos rfl]
      suffices (vs.map fun u => if v = u then c else 1).prod = 1 by simp [this]
      apply List.prod_eq_one
      rintro _ hm
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
      exact if_neg (show v ≠ u from fun he => ha (he.symm ▸ hu))
    · simp only [List.map_cons, List.prod_cons, if_neg (show v ≠ a from fun he => ha (he ▸ hv)),
        one_mul, ih hs hv]

private theorem prod_fibers (vs : List Nat) (D : List (Nat × Nat)) (f : Nat × Nat → Int)
    (h : vs.Nodup) (hm : ∀ e ∈ D, e.1 ∈ vs) :
    (vs.map (fun v => ((D.filter fun e => e.1 == v).map f).prod)).prod =
      (D.map f).prod := by
  induction D with
  | nil => simp
  | cons e D ih =>
    have he := hm e (by simp)
    have ht := ih (fun e he => hm e (by simp [he]))
    have hrow (v : Nat) :
        (((e :: D).filter fun e => e.1 == v).map f).prod =
        (if e.1 = v then f e else 1) * ((D.filter fun e => e.1 == v).map f).prod := by
      by_cases hh : e.1 = v <;> simp [hh]
    simp only [hrow, prod_mul, prod_single vs e.1 (f e) h he, ht, List.map_cons, List.prod_cons]

private theorem prod_darts (E : List (Nat × Nat)) (f : Nat × Nat → Int) :
    ((darts E).map f).prod = (E.map fun e => f e * f e.swap).prod := by
  induction E with
  | nil => rfl
  | cons e E ih => simp [darts_cons, ih, mul_assoc]

private theorem prod_neighbors (n : Nat) (E : List (Nat × Nat)) (F : Nat → Nat → Int)
    (h : isValidGraph n E) :
    ((List.range n).map (fun v => ((neighbors E v).map (F v)).prod)).prod =
      (E.map fun e => F e.1 e.2 * F e.2 e.1).prod := by
  change _ = (E.map fun e => F e.1 e.2 * F e.swap.1 e.swap.2).prod
  rw [← prod_darts E (fun e => F e.1 e.2), ← prod_fibers (List.range n) _
    (fun e => F e.1 e.2) List.nodup_range]
  · congr 1
    apply List.map_congr_left
    intro v _
    rw [neighbors_eq E v (fun e he => (h.2.1 e he).2.2), List.map_map]
    congr 1
    apply List.map_congr_left
    intro e he
    have hh : e.1 = v := beq_iff_eq.mp (List.mem_filter.mp he).2
    simp [Function.comp_def, hh]
  · rintro ⟨i,j⟩ hm
    rw [dart_mem] at hm
    exact List.mem_range.mpr (hm.elim (fun hm => (h.2.1 _ hm).1)
      (fun hm => (h.2.1 _ hm).2.1))

private def rowChoices (E : List (Nat × Nat)) (v : Nat) : List (Nat → Nat) :=
  (perms (neighbors E v)).map fun p => lookupAssoc ((neighbors E v).zip p)

private def bracket (x y : Nat → Int) (a b : Nat) : Int :=
  x a * y b - y a * x b

private def weight (x y : Nat → Int) (t : Nat → Nat → Nat) (e : Nat × Nat) : Int :=
  bracket x y (t e.1 e.2) (t e.2 e.1)

private def tableSum (vs : List Nat) (E : List (Nat × Nat)) (x y : Nat → Int) : Int :=
  ((tables (rowChoices E) (fun _ => id) vs).map fun t => (E.map (weight x y t)).prod).sum

private theorem vertex_expand (n : Nat) (E : List (Nat × Nat)) (h : isValidGraph n E)
    (x y : Nat → Int) (A : Nat → Nat → Bool) (v : Nat) :
    vertexTensorHom E x y A v =
      ((rowChoices E v).map fun t =>
        ((neighbors E v).map fun u => spinorHom x y (t u) (A v u)).prod).sum := by
  unfold vertexTensorHom rowChoices
  simp only [List.map_map, Function.comp_apply]
  congr 1
  apply List.map_congr_left
  intro p hp
  have hp' := List.mem_permutations'.mp (perms_eq _ ▸ hp)
  have hr := map_lookup_zip _ p (neighbors_nodup n E h v) hp'.length_eq
  congr 1
  conv_lhs => rw [← hr]
  have hzip (l : List Nat) (f : Nat → Nat) :
      (l.zip (l.map f)).map (fun jp => spinorHom x y jp.2 (A v jp.1)) =
      l.map (fun u => spinorHom x y (f u) (A v u)) := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, List.zip_cons_cons, ih]
  exact hzip _ _

private def overrideBits (A : Nat → Nat → Bool) (i j : Nat) (ab : Bool × Bool) :
    Nat → Nat → Bool :=
  fun u v =>
    if u == i && v == j then ab.1
    else if u == j && v == i then ab.2
    else A u v

private def edgeWeight (x y : Nat → Int) (t : Nat → Nat → Nat)
    (A : Nat → Nat → Bool) (e : Nat × Nat) : Int :=
  omegaForm (A e.1 e.2) (A e.2 e.1) *
    (spinorHom x y (t e.1 e.2) (A e.1 e.2) * spinorHom x y (t e.2 e.1) (A e.2 e.1))

private theorem valid_tail {n : Nat} {e : Nat × Nat} {E : List (Nat × Nat)}
    (h : isValidGraph n (e :: E)) : isValidGraph n E :=
  ⟨(List.nodup_cons.mp h.1).2, fun a ha => h.2.1 a (List.mem_cons_of_mem _ ha),
    fun a ha hb => h.2.2 a (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb)⟩

private theorem contract (n : Nat) (E : List (Nat × Nat)) (h : isValidGraph n E)
    (x y : Nat → Int) (t : Nat → Nat → Nat) :
    ((allEdgeAssignments E).map (fun A => (E.map (edgeWeight x y t A)).prod)).sum =
      (E.map (weight x y t)).prod := by
  induction E with
  | nil => simp [allEdgeAssignments]
  | cons e E ih =>
    obtain ⟨i,j⟩ := e
    have hm : (i,j) ∈ (i,j) :: E := by simp
    have hi : i ≠ j := (h.2.1 (i,j) hm).2.2
    have hd : (i,j) ∉ E := (List.nodup_cons.mp h.1).1
    have hs : (j,i) ∉ E := fun he => h.2.2 (i,j) hm (List.mem_cons_of_mem _ he)
    have ht (A : Nat → Nat → Bool) (ab : Bool × Bool) :
        (E.map (edgeWeight x y t (overrideBits A i j ab))).prod =
          (E.map (edgeWeight x y t A)).prod := by
      congr 1
      apply List.map_congr_left
      rintro ⟨u,v⟩ he
      have h₁ : ¬(u = i ∧ v = j) := fun ⟨rfl,rfl⟩ => hd he
      have h₂ : ¬(u = j ∧ v = i) := fun ⟨rfl,rfl⟩ => hs he
      have h₃ : ¬(v = i ∧ u = j) := fun ⟨hv,hu⟩ => h₂ ⟨hu,hv⟩
      have h₄ : ¬(v = j ∧ u = i) := fun ⟨hv,hu⟩ => h₁ ⟨hu,hv⟩
      simp [edgeWeight, overrideBits, Bool.and_eq_true, h₁,h₂,h₃,h₄]
    have hhead (A : Nat → Nat → Bool) (ab : Bool × Bool) :
        edgeWeight x y t (overrideBits A i j ab) (i,j) =
          omegaForm ab.1 ab.2 *
            (spinorHom x y (t i j) ab.1 * spinorHom x y (t j i) ab.2) := by
      simp [edgeWeight, overrideBits, hi, Ne.symm hi]
    change (( (allEdgeAssignments E).flatMap fun A =>
        [(false,false),(false,true),(true,false),(true,true)].map (overrideBits A i j)).map
        (fun A => (((i,j) :: E).map (edgeWeight x y t A)).prod)).sum = _
    rw [sum_flat]
    have hmap : ∀ A : Nat → Nat → Bool,
        (([(false,false),(false,true),(true,false),(true,true)].map (overrideBits A i j)).map
          (fun A => (((i,j) :: E).map (edgeWeight x y t A)).prod)).sum =
        weight x y t (i,j) * (E.map (edgeWeight x y t A)).prod := by
      intro A
      simp only [List.map_map, Function.comp_apply, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, List.prod_cons, ht, hhead, omegaForm, spinorHom, Bool.false_eq_true,
        if_false, if_true, weight, bracket]
      ring
    change _ = weight x y t (i,j) * (E.map (weight x y t)).prod
    rw [← ih (valid_tail h), ← List.sum_map_mul_left]
    congr 1
    exact List.map_congr_left (fun A _ => hmap A)

private theorem spinor_table (n : Nat) (E : List (Nat × Nat)) (h : isValidGraph n E)
    (x y : Nat → Int) :
    spinorIGHom n E x y = tableSum (List.range n) E x y := by
  let P (t : Nat → Nat → Nat) (A : Nat → Nat → Bool) :=
    ((List.range n).map fun v =>
      ((neighbors E v).map fun u => spinorHom x y (t v u) (A v u)).prod).prod
  have hfull (A : Nat → Nat → Bool) :
      fullTensorHom n E x y A = ((tables (rowChoices E) (fun _ => id) (List.range n)).map
        (fun t => P t A)).sum := by
    dsimp only [P]
    rw [expand_tables (rowChoices E) (fun _ => id) (fun v (t : Nat → Nat) =>
      ((neighbors E v).map fun u => spinorHom x y (t u) (A v u)).prod) _ List.nodup_range]
    unfold fullTensorHom
    congr 1
    exact List.map_congr_left (fun v _ => vertex_expand n E h x y A v)
  unfold spinorIGHom tableSum
  simp only [hfull, ← List.sum_map_mul_left]
  rw [sum_swap]
  congr 1
  apply List.map_congr_left
  intro t _
  have hterm (A : Nat → Nat → Bool) :
      omegaProd E A * P t A = (E.map (edgeWeight x y t A)).prod := by
    rw [show P t A = _ from prod_neighbors n E _ h, omegaProd, ← prod_mul]
    rfl
  simp only [hterm, contract n E h]

private theorem perm_table (n : Nat) (E : List (Nat × Nat)) (h : isValidGraph n E)
    (x y : Nat → Int) :
    permIGHom n E x y = tableSum (List.range n) E x y := by
  let N := List.range n
  let D (v : Nat) := perms (neighbors E v)
  have ht := tables_congr D (fun v p => lookupAssoc ((neighbors E v).zip p))
    (fun _ => []) N
  simp only [List.zip_nil_right, lookupAssoc] at ht
  change tables (rowChoices E) (fun _ => id) N = _ at ht
  unfold tableSum permIGHom
  rw [ht, tables_eq]
  simp only [List.map_map, Function.comp_apply]
  change ((choices D N).map _).sum = ((choices D N).map _).sum
  congr 1
  apply List.map_congr_left
  intro ps hp
  congr 1
  apply List.map_congr_left
  rintro ⟨i,j⟩ he
  obtain ⟨hi,hj,_⟩ := h.2.1 (i,j) he
  have hget (v : Nat) (hv : v < n) : tableOf (fun _ => []) N ps v = ps.getD v [] := by
    simpa [N, List.range_eq_range'] using
      tableOf_range' (fun _ => []) D ps 0 n (by simpa [N,List.range_eq_range'] using hp) v hv
  simp [applyLocalPerm, weight, bracket, hget i hi, hget j hj]

theorem equivalence (n : Nat) (E : List (Nat × Nat)) (h : isValidGraph n E)
    (x y : Nat → Int) : spinorIGHom n E x y = permIGHom n E x y :=
  (spinor_table n E h x y).trans (perm_table n E h x y).symm

theorem bipartite_value (x0 x1 x2 x3 : Int) :
    spinorIG 4 [(0,2),(0,3),(1,2),(1,3)] (vec4 x0 x1 x2 x3) =
      16 * x0 ^ 2 * x1 ^ 2 - 16 * x0 ^ 2 * x1 * x2 - 16 * x0 ^ 2 * x1 * x3 +
        2 * x0 ^ 2 * x2 ^ 2 + 12 * x0 ^ 2 * x2 * x3 + 2 * x0 ^ 2 * x3 ^ 2 -
        16 * x0 * x1 ^ 2 * x2 - 16 * x0 * x1 ^ 2 * x3 + 12 * x0 * x1 * x2 ^ 2 +
        40 * x0 * x1 * x2 * x3 + 12 * x0 * x1 * x3 ^ 2 - 16 * x0 * x2 ^ 2 * x3 -
        16 * x0 * x2 * x3 ^ 2 + 2 * x1 ^ 2 * x2 ^ 2 + 12 * x1 ^ 2 * x2 * x3 +
        2 * x1 ^ 2 * x3 ^ 2 - 16 * x1 * x2 ^ 2 * x3 - 16 * x1 * x2 * x3 ^ 2 +
        16 * x2 ^ 2 * x3 ^ 2 := by
  let E : List (Nat × Nat) := [(0,2),(0,3),(1,2),(1,3)]
  change spinorIG 4 E _ = _
  have hvalid : isValidGraph 4 E := by
    simp [E, isValidGraph] <;> decide
  unfold spinorIG
  rw [equivalence 4 E hvalid]
  have hV : List.range 4 = [0,1,2,3] := rfl
  have h0 : neighbors E 0 = [2,3] := rfl
  have h1 : neighbors E 1 = [2,3] := rfl
  have h2 : neighbors E 2 = [0,1] := rfl
  have h3 : neighbors E 3 = [0,1] := rfl
  simp only [permIGHom, allLocalPerms, hV, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3,
    perms, insertEverywhere, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append]
  simp only [E, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, List.sum_cons, List.sum_nil, Prod.fst, Prod.snd, applyLocalPerm, h0, h1, h2, h3,
    List.getD_cons_zero, List.getD_cons_succ, List.zip_cons_cons, List.zip_nil_right,
    lookupAssoc, Nat.reduceBEq, Bool.false_eq_true, if_false, if_true, vec4,
    one_mul, mul_one, sub_self, zero_mul, mul_zero, add_zero, zero_add, sub_zero]
  ring

end GraphProof
end OMA

theorem OMA.solution : OMA.R_mo_382335_R1_H1_R1.H4 := OMA.GraphProof.bipartite_value

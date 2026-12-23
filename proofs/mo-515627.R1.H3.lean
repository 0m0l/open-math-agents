import OMAReductions.R_mo_515627_R1
import Mathlib

open OMA.S_mo_515627

namespace OMA.R_mo_515627_R1.H3Proof

/-! ### Part 1: Graph, Route, Cost, and Reduction Lemmas -/

def revRoute {V : Type*} (r : Route V) : Route V :=
  ⟨r.finish, r.middle.reverse, r.start⟩

lemma revRoute_vertices {V : Type*} (r : Route V) :
    (revRoute r).vertices = r.vertices.reverse := by
  simp [revRoute, Route.vertices]

lemma walkCost_append_singleton {V : Type*} (w : V → V → ℝ) (x : V) (xs : List V) (y z : V) :
    walkCost w x (xs ++ [y]) z = walkCost w x xs y + w y z := by
  induction xs generalizing x with
  | nil => simp [walkCost]
  | cons u us ih =>
    simp [walkCost, ih, add_assoc]

lemma walkCost_append_cons {V : Type*} (w : V → V → ℝ) (u : V) (as : List V) (b : V)
    (bs : List V) (v : V) :
    walkCost w u (as ++ b :: bs) v = walkCost w u as b + walkCost w b bs v := by
  induction as generalizing u with
  | nil => simp [walkCost]
  | cons c cs ih =>
    simp [walkCost, ih, add_assoc]

lemma walkCost_reverse {V : Type*} {w : V → V → ℝ} (hsym : ∀ x y, w x y = w y x)
    (x : V) (xs : List V) (y : V) :
    walkCost w y xs.reverse x = walkCost w x xs y := by
  induction xs generalizing x with
  | nil => simp [walkCost, hsym]
  | cons z zs ih =>
    simp only [List.reverse_cons]
    rw [walkCost_append_singleton, ih, walkCost, hsym z x, add_comm]

lemma revRoute_cost {V : Type*} {w : V → V → ℝ} (hsym : ∀ x y, w x y = w y x) (r : Route V) :
    (revRoute r).cost w = r.cost w :=
  walkCost_reverse hsym r.start r.middle r.finish

lemma completion_revRoute {V : Type*} {w : V → V → ℝ} (hsym : ∀ x y, w x y = w y x)
    (a : V) (r : Route V) :
    completion w a (revRoute r) = completion w a r := by
  unfold completion
  rw [revRoute_cost hsym]
  simp only [revRoute]
  ring

lemma pathCost_cons_append_singleton (w : ℕ → ℕ → ℝ) (x : ℕ) (xs : List ℕ) (y : ℕ) :
    pathCost w (x :: (xs ++ [y])) = walkCost w x xs y := by
  induction xs generalizing x with
  | nil => simp [pathCost, walkCost]
  | cons z zs ih =>
    simp [pathCost, walkCost, ih]

lemma pathCost_route (w : ℕ → ℕ → ℝ) (r : Route ℕ) :
    pathCost w r.vertices = r.cost w :=
  pathCost_cons_append_singleton w r.start r.middle r.finish

lemma pathCost_append_cons (w : ℕ → ℕ → ℝ) (p : List ℕ) (a x : ℕ) (xs : List ℕ)
    (hlast : p.getLast? = some a) :
    pathCost w (p ++ x :: xs) = pathCost w p + w a x + pathCost w (x :: xs) := by
  induction p with
  | nil => simp at hlast
  | cons u us ih =>
    cases us with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp [pathCost]
    | cons v vs =>
      have hlast' : (v :: vs).getLast? = some a := by simpa using hlast
      have h := ih hlast'
      simp only [List.cons_append, pathCost] at h ⊢
      linarith

lemma list_eq_route_vertices {V : Type*} {l : List V} (h : 2 ≤ l.length) :
    ∃ r : Route V, r.vertices = l ∧ l.head? = some r.start ∧ l.getLast? = some r.finish := by
  match l with
  | [] => simp at h
  | [_] => simp at h
  | x :: y :: xs =>
    refine ⟨⟨x, (y :: xs).dropLast, (y :: xs).getLast (by simp)⟩, ?_, rfl, ?_⟩
    · simp [Route.vertices, List.dropLast_append_getLast]
    · simp [List.getLast?_eq_some_getLast]

lemma tourCost_rotate (w : ℕ → ℕ → ℝ) (s₁ : List ℕ) (x : ℕ) (s₂ : List ℕ) :
    tourCost w (s₁ ++ x :: s₂) = tourCost w (x :: (s₂ ++ s₁)) := by
  cases s₁ with
  | nil => simp [tourCost]
  | cons y ys =>
    simp only [List.cons_append, tourCost]
    rw [walkCost_append_cons, walkCost_append_cons, add_comm]

lemma tourCost_append_singleton {w : ℕ → ℕ → ℝ} (hsym : ∀ x y, w x y = w y x)
    (a : ℕ) (r : Route ℕ) :
    tourCost w (r.vertices ++ [a]) = completion w a r := by
  simp only [Route.vertices, List.cons_append, List.append_assoc, tourCost]
  rw [walkCost_append_cons, walkCost_append_singleton, walkCost, hsym r.finish a]
  simp only [completion, Route.cost]
  ring

lemma tourCost_cons_route {w : ℕ → ℕ → ℝ} (hsym : ∀ x y, w x y = w y x)
    (a : ℕ) (r : Route ℕ) :
    tourCost w (a :: r.vertices) = completion w a r := by
  have h := tourCost_rotate w r.vertices a []
  simpa [tourCost_append_singleton hsym] using h.symm

lemma pathCost_map (w₁ w₂ : ℕ → ℕ → ℝ) (f : ℕ → ℕ) (t : List ℕ)
    (h : ∀ u ∈ t, ∀ v ∈ t, w₁ u v = w₂ (f u) (f v)) :
    pathCost w₁ t = pathCost w₂ (t.map f) := by
  induction t with
  | nil => simp [pathCost]
  | cons x xs ih =>
    cases xs with
    | nil => simp [pathCost]
    | cons y ys =>
      simp only [List.map_cons, pathCost]
      rw [h x (by simp) y (by simp)]
      congr 1
      apply ih
      intro u hu v hv
      exact h u (by simp [hu]) v (by simp [hv])

lemma pathCost_congr (w₁ w₂ : ℕ → ℕ → ℝ) (t : List ℕ)
    (h : ∀ u ∈ t, ∀ v ∈ t, w₁ u v = w₂ u v) :
    pathCost w₁ t = pathCost w₂ t := by
  simpa using pathCost_map w₁ w₂ id t h

lemma walkCost_congr (w₁ w₂ : ℕ → ℕ → ℝ) (x : ℕ) (xs : List ℕ) (y : ℕ)
    (h : ∀ u ∈ x :: y :: xs, ∀ v ∈ x :: y :: xs, w₁ u v = w₂ u v) :
    walkCost w₁ x xs y = walkCost w₂ x xs y := by
  induction xs generalizing x with
  | nil =>
    simp only [walkCost]
    exact h x (by simp) y (by simp)
  | cons z zs ih =>
    simp only [walkCost]
    rw [h x (by simp) z (by simp)]
    congr 1
    apply ih
    intro u hu v hv
    apply h <;> simp only [List.mem_cons] at hu hv ⊢ <;> tauto

lemma tourCost_congr (w₁ w₂ : ℕ → ℕ → ℝ) (t : List ℕ)
    (h : ∀ u ∈ t, ∀ v ∈ t, w₁ u v = w₂ u v) :
    tourCost w₁ t = tourCost w₂ t := by
  cases t with
  | nil => simp [tourCost]
  | cons x xs =>
    simp only [tourCost]
    apply walkCost_congr
    intro u hu v hv
    apply h <;> simp only [List.mem_cons] at hu hv ⊢ <;> tauto

lemma undirected_symm (w : ℕ → ℕ → ℝ) (x y : ℕ) :
    undirected w x y = undirected w y x := by
  simp [undirected, min_comm, max_comm]

lemma shifted_symm {V : Type*} {w : V → V → ℝ} (hsym : ∀ x y, w x y = w y x)
    (p : V → ℝ) (x y : V) :
    shifted w p x y = shifted w p y x := by
  simp only [shifted, hsym x y]
  ring

lemma perm_cons_eraseIdx {α : Type*} {l : List α} {i : ℕ} (hi : i < l.length) :
    (l[i] :: l.eraseIdx i).Perm l := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ j =>
      have hj : j < xs.length := by simp only [List.length_cons] at hi; omega
      simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ]
      exact (List.Perm.swap x xs[j] (xs.eraseIdx j)).trans ((ih hj).cons x)

lemma list_map_getD_range (l : List ℕ) :
    (List.range l.length).map (fun i => l.getD i 0) = l := by
  apply List.ext_getElem
  · simp
  · intro i hi h2
    simp [List.getD_eq_getElem?_getD, h2]

lemma list_map_idxOf_of_nodup {l : List ℕ} (hn : l.Nodup) :
    l.map l.idxOf = List.range l.length := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp only [List.getElem_map, List.getElem_range]
    exact List.Nodup.idxOf_getElem hn i (by simpa using hi)

lemma oracle_step_route {oracle : EdgeOracle} (horacle : validEndpoints oracle)
    {active : List ℕ} (hnodup : active.Nodup) (hm : 2 ≤ active.length)
    {g : ℕ → ℕ → ℝ} (hgsym : ∀ x y, g x y = g y x)
    {q : ℕ → ℕ → ℝ} (hq : ∀ i < active.length, ∀ j < active.length,
      q i j = g (active.getD i 0) (active.getD j 0)) :
    let ans := oracle active.length q
    ans.1 < active.length ∧ ans.2 < active.length ∧ ans.1 ≠ ans.2 ∧
      ∃ r : Route ℕ,
        minimumOn active (fun s => s.cost g) r ∧
        r.start = active.getD ans.1 0 ∧
        r.finish = active.getD ans.2 0 := by
  dsimp only
  set m := active.length
  set ans := oracle m q
  obtain ⟨t, ⟨htperm, htmin⟩, hhead, hlast⟩ := horacle m q hm
  have htnodup : t.Nodup := htperm.nodup_iff.mpr List.nodup_range
  have htlen : t.length = m := by simpa using htperm.length_eq
  have h1mem : ans.1 ∈ t := List.mem_of_head? hhead
  have h2mem : ans.2 ∈ t := List.mem_of_getLast? hlast
  have h1lt : ans.1 < m := List.mem_range.mp (htperm.subset h1mem)
  have h2lt : ans.2 < m := List.mem_range.mp (htperm.subset h2mem)
  have hne : ans.1 ≠ ans.2 := by
    match t with
    | [] => simp at htlen; omega
    | [_] => simp at htlen; omega
    | x :: y :: xs =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      have h2in : ans.2 ∈ y :: xs := List.mem_of_getLast? (by simpa using hlast)
      rw [List.nodup_cons] at htnodup
      intro heq
      rw [hhead, heq] at htnodup
      exact htnodup.1 h2in
  refine ⟨h1lt, h2lt, hne, ?_⟩
  let f : ℕ → ℕ := fun i => active.getD i 0
  have hmap_range : (List.range m).map f = active := list_map_getD_range active
  have hlperm : (t.map f).Perm active := hmap_range ▸ htperm.map f
  have hllen : 2 ≤ (t.map f).length := by simp [htlen, hm]
  obtain ⟨r, hrverts, hrhead, hrlast⟩ := list_eq_route_vertices hllen
  have hrstart : r.start = f ans.1 := by
    have : (t.map f).head? = some (f ans.1) := by rw [List.head?_map, hhead]; rfl
    rw [this] at hrhead
    exact (Option.some.inj hrhead).symm
  have hrfinish : r.finish = f ans.2 := by
    have : (t.map f).getLast? = some (f ans.2) := by rw [List.getLast?_map, hlast]; rfl
    rw [this] at hrlast
    exact (Option.some.inj hrlast).symm
  refine ⟨r, ⟨hrverts ▸ hlperm, ?_⟩, hrstart, hrfinish⟩
  intro s hsperm
  have hq_eq : ∀ u < m, ∀ v < m, undirected q u v = g (f u) (f v) := by
    intro u hu v hv
    simp only [undirected]
    rw [hq (min u v) (lt_of_le_of_lt (min_le_left u v) hu)
      (max u v) (max_lt hu hv)]
    rcases le_total u v with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right hle, max_eq_left hle, hgsym]
  have hr_cost : r.cost g = pathCost (undirected q) t := by
    rw [← pathCost_route, hrverts]
    symm
    apply pathCost_map
    intro u hu v hv
    exact hq_eq u (List.mem_range.mp (htperm.subset hu)) v (List.mem_range.mp (htperm.subset hv))
  let s_idx := s.vertices.map active.idxOf
  have hs_idx_perm : s_idx.Perm (List.range m) := by
    have := hsperm.map active.idxOf
    rwa [list_map_idxOf_of_nodup hnodup] at this
  have hs_idx_map : s_idx.map f = s.vertices := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id s.vertices]
    apply List.map_congr_left
    intro x hx
    have hx' : x ∈ active := hsperm.subset hx
    have hlt : active.idxOf x < m := List.idxOf_lt_length_of_mem hx'
    simp only [Function.comp_apply, f, id_eq, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_idxOf hlt]
  have hs_cost : s.cost g = pathCost (undirected q) s_idx := by
    rw [← pathCost_route, ← hs_idx_map]
    symm
    apply pathCost_map
    intro u hu v hv
    exact hq_eq u (List.mem_range.mp (hs_idx_perm.subset hu))
      v (List.mem_range.mp (hs_idx_perm.subset hv))
  dsimp only
  rw [hr_cost, hs_cost]
  exact htmin s_idx hs_idx_perm

lemma tour_of_admissiblePath (hcyc : cycleFromPath) {n : ℕ} (hn : 3 ≤ n)
    {w₀ : ℕ → ℕ → ℝ} (hsym : ∀ x y, w₀ x y = w₀ y x)
    {p : List ℕ} (hp : admissiblePath (n - 1) (shifted w₀ (fun v => -w₀ (n - 1) v)) p) :
    admissibleTour n w₀ (p ++ [n - 1]) := by
  have hn1 : 2 ≤ n - 1 := by omega
  have hrange : List.range n = List.range (n - 1) ++ [n - 1] := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    exact List.range_succ
  have hpperm : p.Perm (List.range (n - 1)) := hp.1
  have hplen : 2 ≤ p.length := by
    rw [hpperm.length_eq, List.length_range]
    exact hn1
  obtain ⟨r, hrverts, _, _⟩ := list_eq_route_vertices hplen
  have hrmin_shift : minimumOn (List.range (n - 1))
      (fun q => q.cost (shifted w₀ (fun v => -w₀ (n - 1) v))) r := by
    refine ⟨hrverts ▸ hpperm, fun q hq => ?_⟩
    dsimp only
    rw [← pathCost_route, ← pathCost_route, hrverts]
    exact hp.2 q.vertices hq
  have hrmin_comp : minimumOn (List.range (n - 1)) (completion w₀ (n - 1)) r :=
    (hcyc (List.range (n - 1)) w₀ (n - 1) r).mp hrmin_shift
  refine ⟨?_, ?_⟩
  · rw [hrange]
    exact hpperm.append_right [n - 1]
  · intro s hsperm
    have hmem : n - 1 ∈ s := hsperm.symm.subset (List.mem_range.mpr (by omega))
    obtain ⟨s₁, s₂, rfl⟩ := List.append_of_mem hmem
    have hrot : tourCost w₀ (s₁ ++ (n - 1) :: s₂) = tourCost w₀ ((n - 1) :: (s₂ ++ s₁)) :=
      tourCost_rotate w₀ s₁ (n - 1) s₂
    have hperm_rot : ((n - 1) :: (s₂ ++ s₁)).Perm ((n - 1) :: List.range (n - 1)) := by
      have h1 : ((n - 1) :: (s₂ ++ s₁)).Perm (s₁ ++ (n - 1) :: s₂) := by
        rw [show (n - 1) :: (s₂ ++ s₁) = ((n - 1) :: s₂) ++ s₁ from rfl]
        exact List.perm_append_comm
      have h2 : (List.range n).Perm ((n - 1) :: List.range (n - 1)) := by
        rw [hrange]
        exact List.perm_append_singleton (n - 1) (List.range (n - 1))
      exact h1.trans (hsperm.trans h2)
    have hperm_rest : (s₂ ++ s₁).Perm (List.range (n - 1)) :=
      (List.perm_cons (n - 1)).mp hperm_rot
    have hrest_len : 2 ≤ (s₂ ++ s₁).length := by
      rw [hperm_rest.length_eq, List.length_range]
      exact hn1
    obtain ⟨q, hqverts, _, _⟩ := list_eq_route_vertices hrest_len
    rw [← hrverts, tourCost_append_singleton hsym, hrot, ← hqverts, tourCost_cons_route hsym]
    exact hrmin_comp.2 q (hqverts ▸ hperm_rest)

/-! ### Part 2: Compositional Register Machine Framework -/

def relocateInst (off : ℕ) : Instruction → Instruction
  | .branchN a b yes no => .branchN a b (yes + off) (no + off)
  | .branchR a b yes no => .branchR a b (yes + off) (no + off)
  | c => c

def relocate (off : ℕ) (p : List Instruction) : List Instruction :=
  p.map (relocateInst off)

@[simp] lemma relocate_length (off : ℕ) (p : List Instruction) :
    (relocate off p).length = p.length := List.length_map _

def Steps (prog : List Instruction) (w : ℕ → ℕ → ℝ) (oracle : EdgeOracle) (limit : ℕ) :
    ℕ → Registers → Registers → Prop
  | 0, s, s' => s' = s
  | t + 1, s, s' => ∃ c, prog[s.pc]? = some c ∧
      Steps prog w oracle limit t (advance c s w oracle limit) s'

lemma Steps.trans {prog w oracle limit t1 t2 s1 s2 s3}
    (h1 : Steps prog w oracle limit t1 s1 s2)
    (h2 : Steps prog w oracle limit t2 s2 s3) :
    Steps prog w oracle limit (t1 + t2) s1 s3 := by
  induction t1 generalizing s1 with
  | zero =>
    simp only [Steps] at h1
    subst h1
    simpa using h2
  | succ k ih =>
    obtain ⟨c, hc, hrest⟩ := h1
    rw [Nat.succ_add]
    exact ⟨c, hc, ih hrest⟩

lemma run_of_steps {prog w oracle limit t fuel s s'}
    (h : Steps prog w oracle limit t s s') (hle : t ≤ fuel) :
    run prog w oracle limit fuel s = run prog w oracle limit (fuel - t) s' := by
  induction t generalizing fuel s with
  | zero =>
    simp only [Steps] at h
    subst h
    simp
  | succ k ih =>
    obtain ⟨c, hc, hrest⟩ := h
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hle' : k ≤ fuel' := by omega
      simp only [run, hc, Nat.succ_sub_succ_eq_sub]
      exact ih hrest hle'

lemma run_of_none {prog w oracle limit fuel s} (h : prog[s.pc]? = none) :
    run prog w oracle limit fuel s = s := by
  cases fuel with
  | zero => rfl
  | succ k => simp [run, h]

lemma advance_relocateInst (off : ℕ) (c : Instruction) (s : Registers)
    (w : ℕ → ℕ → ℝ) (oracle : EdgeOracle) (limit : ℕ) :
    advance (relocateInst off c) {s with pc := s.pc + off} w oracle limit =
      {advance c s w oracle limit with pc := (advance c s w oracle limit).pc + off} := by
  cases c <;> simp only [relocateInst, advance] <;>
    try (congr 1; omega)
  · split_ifs <;> rfl
  · split_ifs <;> rfl

lemma Steps.embed {sub prog : List Instruction} {off : ℕ} {w oracle limit t s s'}
    (hsub : ∀ i (hi : i < sub.length), prog[off + i]? = some (relocateInst off sub[i]))
    (h : Steps sub w oracle limit t s s') :
    Steps prog w oracle limit t {s with pc := s.pc + off} {s' with pc := s'.pc + off} := by
  induction t generalizing s with
  | zero =>
    simp only [Steps] at h ⊢
    subst h
    rfl
  | succ k ih =>
    obtain ⟨c, hc, hrest⟩ := h
    have hlt : s.pc < sub.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hc
      cases hc
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hc
    subst hc
    refine ⟨relocateInst off sub[s.pc], ?_, ?_⟩
    · simpa [Nat.add_comm] using hsub s.pc hlt
    · rw [advance_relocateInst]
      exact ih hrest

def Halts (prog : List Instruction) (w : ℕ → ℕ → ℝ) (oracle : EdgeOracle) (limit : ℕ)
    (B : ℕ) (s s' : Registers) : Prop :=
  ∃ t ≤ B, Steps prog w oracle limit t {s with pc := 0} {s' with pc := prog.length}

lemma Halts.mono {prog w oracle limit B1 B2 s s'}
    (h : Halts prog w oracle limit B1 s s') (hle : B1 ≤ B2) :
    Halts prog w oracle limit B2 s s' :=
  let ⟨t, ht, hs⟩ := h; ⟨t, le_trans ht hle, hs⟩

lemma Halts.nil {w oracle limit s} : Halts [] w oracle limit 0 s s :=
  ⟨0, le_rfl, rfl⟩

lemma Halts.single {c : Instruction} {w oracle limit s}
    (hpc : (advance c {s with pc := 0} w oracle limit).pc = 1) :
    Halts [c] w oracle limit 1 s (advance c {s with pc := 0} w oracle limit) := by
  refine ⟨1, le_rfl, c, by simp, ?_⟩
  simp only [Steps, List.length_singleton]
  cases h : advance c {s with pc := 0} w oracle limit
  simp only [h] at hpc
  simp [hpc]

def appendProg (p q : List Instruction) : List Instruction :=
  p ++ relocate p.length q

@[simp] lemma appendProg_length (p q : List Instruction) :
    (appendProg p q).length = p.length + q.length := by
  simp [appendProg]

lemma Halts.append {p q w oracle limit B1 B2 s1 s2 s3}
    (hp : Halts p w oracle limit B1 s1 s2)
    (hq : Halts q w oracle limit B2 s2 s3) :
    Halts (appendProg p q) w oracle limit (B1 + B2) s1 s3 := by
  obtain ⟨t1, ht1, hs1⟩ := hp
  obtain ⟨t2, ht2, hs2⟩ := hq
  refine ⟨t1 + t2, Nat.add_le_add ht1 ht2, ?_⟩
  have h1 : Steps (appendProg p q) w oracle limit t1 {s1 with pc := 0} {s2 with pc := p.length} := by
    have := Steps.embed (prog := appendProg p q) (off := 0) (sub := p) (fun i hi => by
      simp only [Nat.zero_add, appendProg, List.getElem?_append_left hi,
        List.getElem?_eq_getElem hi, Option.some.injEq]
      cases p[i] <;> simp [relocateInst]) hs1
    simpa using this
  have h2 : Steps (appendProg p q) w oracle limit t2 {s2 with pc := p.length}
      {s3 with pc := (appendProg p q).length} := by
    have := Steps.embed (prog := appendProg p q) (off := p.length) (sub := q) (fun i hi => by
      simp [appendProg, relocate, hi]) hs2
    simpa [Nat.add_comm, appendProg_length] using this
  exact h1.trans h2

def seqProgs : List (List Instruction) → List Instruction
  | [] => []
  | p :: ps => appendProg p (seqProgs ps)

def ifLeN (a b : ℕ) (thenB elseB : List Instruction) : List Instruction :=
  [.branchN a b 1 (thenB.length + 2)] ++
  relocate 1 thenB ++
  [.branchN 0 0 (thenB.length + elseB.length + 2) (thenB.length + elseB.length + 2)] ++
  relocate (thenB.length + 2) elseB

lemma ifLeN_length (a b : ℕ) (thenB elseB : List Instruction) :
    (ifLeN a b thenB elseB).length = thenB.length + elseB.length + 2 := by
  simp [ifLeN]
  omega

lemma Halts.ifLeN_true {a b : ℕ} {thenB elseB w oracle limit B s s'}
    (hcond : s.natReg a ≤ s.natReg b)
    (hthen : Halts thenB w oracle limit B s s') :
    Halts (ifLeN a b thenB elseB) w oracle limit (B + 2) s s' := by
  obtain ⟨t, ht, hs⟩ := hthen
  refine ⟨1 + t + 1, by omega, ?_⟩
  have h0 : Steps (ifLeN a b thenB elseB) w oracle limit 1 {s with pc := 0} {s with pc := 1} := by
    refine ⟨.branchN a b 1 (thenB.length + 2), by simp [ifLeN], ?_⟩
    simp [Steps, advance, hcond]
  have h1 : Steps (ifLeN a b thenB elseB) w oracle limit t {s with pc := 1}
      {s' with pc := thenB.length + 1} := by
    have := Steps.embed (prog := ifLeN a b thenB elseB) (off := 1) (sub := thenB) (fun i hi => by
      simp only [ifLeN, List.append_assoc, List.cons_append, List.nil_append]
      rw [show 1 + i = i + 1 by omega, List.getElem?_cons_succ]
      rw [List.getElem?_append_left (by simpa using hi)]
      simp [relocate, hi]) hs
    simpa using this
  have h2 : Steps (ifLeN a b thenB elseB) w oracle limit 1 {s' with pc := thenB.length + 1}
      {s' with pc := (ifLeN a b thenB elseB).length} := by
    refine ⟨.branchN 0 0 (thenB.length + elseB.length + 2) (thenB.length + elseB.length + 2), ?_, ?_⟩
    · simp only [ifLeN, List.append_assoc, List.cons_append, List.nil_append, List.getElem?_cons_succ]
      rw [List.getElem?_append_right (by simp)]
      simp
    · simp [Steps, advance, ifLeN_length]
  exact (h0.trans h1).trans h2

lemma Halts.ifLeN_false {a b : ℕ} {thenB elseB w oracle limit B s s'}
    (hcond : ¬ (s.natReg a ≤ s.natReg b))
    (helse : Halts elseB w oracle limit B s s') :
    Halts (ifLeN a b thenB elseB) w oracle limit (B + 2) s s' := by
  obtain ⟨t, ht, hs⟩ := helse
  refine ⟨1 + t, by omega, ?_⟩
  have h0 : Steps (ifLeN a b thenB elseB) w oracle limit 1 {s with pc := 0}
      {s with pc := thenB.length + 2} := by
    refine ⟨.branchN a b 1 (thenB.length + 2), by simp [ifLeN], ?_⟩
    simp [Steps, advance, hcond]
  have h1 : Steps (ifLeN a b thenB elseB) w oracle limit t {s with pc := thenB.length + 2}
      {s' with pc := (ifLeN a b thenB elseB).length} := by
    have := Steps.embed (prog := ifLeN a b thenB elseB) (off := thenB.length + 2) (sub := elseB)
      (fun i hi => by
        simp only [ifLeN]
        have hlen : ([Instruction.branchN a b 1 (thenB.length + 2)] ++ relocate 1 thenB ++
            [Instruction.branchN 0 0 (thenB.length + elseB.length + 2)
              (thenB.length + elseB.length + 2)]).length = thenB.length + 2 := by simp
        rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]
        simp [relocate, hi]) hs
    have hpc : elseB.length + (thenB.length + 2) = (ifLeN a b thenB elseB).length := by
      rw [ifLeN_length]; omega
    simpa [Nat.zero_add, hpc] using this
  exact h0.trans h1

def ifLeR (a b : ℕ) (thenB elseB : List Instruction) : List Instruction :=
  [.branchR a b 1 (thenB.length + 2)] ++
  relocate 1 thenB ++
  [.branchN 0 0 (thenB.length + elseB.length + 2) (thenB.length + elseB.length + 2)] ++
  relocate (thenB.length + 2) elseB

lemma ifLeR_length (a b : ℕ) (thenB elseB : List Instruction) :
    (ifLeR a b thenB elseB).length = thenB.length + elseB.length + 2 := by
  simp [ifLeR]
  omega

lemma Halts.ifLeR_true {a b : ℕ} {thenB elseB w oracle limit B s s'}
    (hcond : s.realReg a ≤ s.realReg b)
    (hthen : Halts thenB w oracle limit B s s') :
    Halts (ifLeR a b thenB elseB) w oracle limit (B + 2) s s' := by
  obtain ⟨t, ht, hs⟩ := hthen
  refine ⟨1 + t + 1, by omega, ?_⟩
  have h0 : Steps (ifLeR a b thenB elseB) w oracle limit 1 {s with pc := 0} {s with pc := 1} := by
    refine ⟨.branchR a b 1 (thenB.length + 2), by simp [ifLeR], ?_⟩
    simp [Steps, advance, hcond]
  have h1 : Steps (ifLeR a b thenB elseB) w oracle limit t {s with pc := 1}
      {s' with pc := thenB.length + 1} := by
    have := Steps.embed (prog := ifLeR a b thenB elseB) (off := 1) (sub := thenB) (fun i hi => by
      simp only [ifLeR, List.append_assoc, List.cons_append, List.nil_append]
      rw [show 1 + i = i + 1 by omega, List.getElem?_cons_succ]
      rw [List.getElem?_append_left (by simpa using hi)]
      simp [relocate, hi]) hs
    simpa using this
  have h2 : Steps (ifLeR a b thenB elseB) w oracle limit 1 {s' with pc := thenB.length + 1}
      {s' with pc := (ifLeR a b thenB elseB).length} := by
    refine ⟨.branchN 0 0 (thenB.length + elseB.length + 2) (thenB.length + elseB.length + 2), ?_, ?_⟩
    · simp only [ifLeR, List.append_assoc, List.cons_append, List.nil_append, List.getElem?_cons_succ]
      rw [List.getElem?_append_right (by simp)]
      simp
    · simp [Steps, advance, ifLeR_length]
  exact (h0.trans h1).trans h2

lemma Halts.ifLeR_false {a b : ℕ} {thenB elseB w oracle limit B s s'}
    (hcond : ¬ (s.realReg a ≤ s.realReg b))
    (helse : Halts elseB w oracle limit B s s') :
    Halts (ifLeR a b thenB elseB) w oracle limit (B + 2) s s' := by
  obtain ⟨t, ht, hs⟩ := helse
  refine ⟨1 + t, by omega, ?_⟩
  have h0 : Steps (ifLeR a b thenB elseB) w oracle limit 1 {s with pc := 0}
      {s with pc := thenB.length + 2} := by
    refine ⟨.branchR a b 1 (thenB.length + 2), by simp [ifLeR], ?_⟩
    simp [Steps, advance, hcond]
  have h1 : Steps (ifLeR a b thenB elseB) w oracle limit t {s with pc := thenB.length + 2}
      {s' with pc := (ifLeR a b thenB elseB).length} := by
    have := Steps.embed (prog := ifLeR a b thenB elseB) (off := thenB.length + 2) (sub := elseB)
      (fun i hi => by
        simp only [ifLeR]
        have hlen : ([Instruction.branchR a b 1 (thenB.length + 2)] ++ relocate 1 thenB ++
            [Instruction.branchN 0 0 (thenB.length + elseB.length + 2)
              (thenB.length + elseB.length + 2)]).length = thenB.length + 2 := by simp
        rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]
        simp [relocate, hi]) hs
    have hpc : elseB.length + (thenB.length + 2) = (ifLeR a b thenB elseB).length := by
      rw [ifLeR_length]; omega
    simpa [Nat.zero_add, hpc] using this
  exact h0.trans h1

def whileLeN (a b : ℕ) (body : List Instruction) : List Instruction :=
  [.branchN a b 1 (body.length + 2)] ++
  relocate 1 body ++
  [.branchN 0 0 0 0]

lemma whileLeN_length (a b : ℕ) (body : List Instruction) :
    (whileLeN a b body).length = body.length + 2 := by
  simp [whileLeN]

lemma Halts.whileLeN_done {a b : ℕ} {body w oracle limit s}
    (hcond : ¬ (s.natReg a ≤ s.natReg b)) :
    Halts (whileLeN a b body) w oracle limit 1 s s := by
  refine ⟨1, le_rfl, .branchN a b 1 (body.length + 2), by simp [whileLeN], ?_⟩
  simp [Steps, advance, hcond, whileLeN_length]

lemma Halts.whileLeN_step {a b : ℕ} {body w oracle limit B1 B2 s s1 s2}
    (hcond : s.natReg a ≤ s.natReg b)
    (hbody : Halts body w oracle limit B1 s s1)
    (hloop : Halts (whileLeN a b body) w oracle limit B2 s1 s2) :
    Halts (whileLeN a b body) w oracle limit (B1 + B2 + 2) s s2 := by
  obtain ⟨t1, ht1, hs1⟩ := hbody
  obtain ⟨t2, ht2, hs2⟩ := hloop
  refine ⟨1 + t1 + 1 + t2, by omega, ?_⟩
  have h0 : Steps (whileLeN a b body) w oracle limit 1 {s with pc := 0} {s with pc := 1} := by
    refine ⟨.branchN a b 1 (body.length + 2), by simp [whileLeN], ?_⟩
    simp [Steps, advance, hcond]
  have h1 : Steps (whileLeN a b body) w oracle limit t1 {s with pc := 1}
      {s1 with pc := body.length + 1} := by
    have := Steps.embed (prog := whileLeN a b body) (off := 1) (sub := body) (fun i hi => by
      simp only [whileLeN, List.cons_append, List.nil_append]
      rw [show 1 + i = i + 1 by omega, List.getElem?_cons_succ]
      rw [List.getElem?_append_left (by simpa using hi)]
      simp [relocate, hi]) hs1
    simpa using this
  have h2 : Steps (whileLeN a b body) w oracle limit 1 {s1 with pc := body.length + 1}
      {s1 with pc := 0} := by
    refine ⟨.branchN 0 0 0 0, ?_, ?_⟩
    · simp only [whileLeN, List.cons_append, List.nil_append,
        List.getElem?_cons_succ]
      rw [List.getElem?_append_right (by simp)]
      simp
    · simp [Steps, advance]
  exact ((h0.trans h1).trans h2).trans hs2

/-! ### Helper for straight-line non-branch instruction lists -/

def isStraight : Instruction → Bool
  | .branchN _ _ _ _ => false
  | .branchR _ _ _ _ => false
  | _ => true

lemma advance_pc_of_straight {c : Instruction} (hc : isStraight c = true) (s : Registers)
    (w : ℕ → ℕ → ℝ) (oracle : EdgeOracle) (limit : ℕ) :
    (advance c s w oracle limit).pc = s.pc + 1 := by
  cases c <;> simp [isStraight, advance] at hc ⊢

noncomputable def execStraight (cs : List Instruction) (s : Registers)
    (w : ℕ → ℕ → ℝ) (oracle : EdgeOracle) (limit : ℕ) : Registers :=
  cs.foldl (fun st c => advance c st w oracle limit) s

lemma execStraight_pc_indep (l : List Instruction) (hl : ∀ x ∈ l, isStraight x = true)
    (w : ℕ → ℕ → ℝ) (oracle : EdgeOracle) (limit : ℕ) :
    ∀ (st₁ st₂ : Registers), st₁.natReg = st₂.natReg → st₁.realReg = st₂.realReg →
      st₁.query = st₂.query →
      (execStraight l st₁ w oracle limit).natReg = (execStraight l st₂ w oracle limit).natReg ∧
      (execStraight l st₁ w oracle limit).realReg = (execStraight l st₂ w oracle limit).realReg ∧
      (execStraight l st₁ w oracle limit).query = (execStraight l st₂ w oracle limit).query := by
  induction l with
  | nil => intro st₁ st₂ h1 h2 h3; exact ⟨h1, h2, h3⟩
  | cons x xs ihx =>
    intro st₁ st₂ h1 h2 h3
    simp only [execStraight, List.foldl_cons]
    apply ihx (fun y hy => hl y (by simp [hy]))
    · cases x <;> simp [advance, h1, h2, h3]
    · cases x <;> simp [advance, h1, h2, h3]
    · cases x <;> simp [advance, h1, h2, h3]

lemma Halts.of_straight (cs : List Instruction) (hcs : ∀ c ∈ cs, isStraight c = true)
    (s : Registers) (w : ℕ → ℕ → ℝ) (oracle : EdgeOracle) (limit : ℕ) :
    Halts cs w oracle limit cs.length s (execStraight cs s w oracle limit) := by
  induction cs generalizing s with
  | nil => exact Halts.nil
  | cons c rest ih =>
    have hc : isStraight c = true := hcs c (by simp)
    have hrest : ∀ x ∈ rest, isStraight x = true := fun x hx => hcs x (by simp [hx])
    have h1 := Halts.single (c := c) (s := s) (w := w) (oracle := oracle) (limit := limit)
      (advance_pc_of_straight hc _ _ _ _)
    have h2 := ih hrest (advance c {s with pc := 0} w oracle limit)
    have happ : appendProg [c] rest = c :: rest := by
      simp only [appendProg, List.length_singleton, List.singleton_append, List.cons.injEq, true_and]
      unfold relocate
      conv_rhs => rw [← List.map_id rest]
      apply List.map_congr_left
      intro x hx
      have hx' := hrest x hx
      cases x <;> simp [isStraight, relocateInst] at hx' ⊢
    have hcomb := h1.append h2
    rw [happ, show 1 + rest.length = (c :: rest).length by simp [Nat.add_comm]] at hcomb
    have hstep_indep :
        (advance c {s with pc := 0} w oracle limit).natReg = (advance c s w oracle limit).natReg ∧
        (advance c {s with pc := 0} w oracle limit).realReg = (advance c s w oracle limit).realReg ∧
        (advance c {s with pc := 0} w oracle limit).query = (advance c s w oracle limit).query := by
      cases c <;> simp [advance]
    obtain ⟨hn, hr, hq⟩ := execStraight_pc_indep rest hrest w oracle limit
      (advance c {s with pc := 0} w oracle limit) (advance c s w oracle limit)
      hstep_indep.1 hstep_indep.2.1 hstep_indep.2.2
    obtain ⟨t, ht, hst⟩ := hcomb
    refine ⟨t, ht, ?_⟩
    have hreg :
        {execStraight rest (advance c {s with pc := 0} w oracle limit) w oracle limit with
          pc := (c :: rest).length} =
        {execStraight (c :: rest) s w oracle limit with pc := (c :: rest).length} := by
      simp only [execStraight, List.foldl_cons] at hn hr hq ⊢
      congr 1
    rwa [hreg] at hst

def readArray (nr : ℕ → ℕ) (base len : ℕ) : List ℕ :=
  (List.range len).map (fun i => nr (base + i))

@[simp] lemma readArray_length (nr : ℕ → ℕ) (base len : ℕ) :
    (readArray nr base len).length = len := by
  simp [readArray]

lemma readArray_getD (nr : ℕ → ℕ) (base len i : ℕ) (hi : i < len) :
    (readArray nr base len).getD i 0 = nr (base + i) := by
  simp [readArray, List.getD_eq_getElem?_getD, hi]

lemma readArray_succ (nr : ℕ → ℕ) (base len : ℕ) :
    readArray nr base (len + 1) = readArray nr base len ++ [nr (base + len)] := by
  simp [readArray, List.range_succ]

lemma readArray_congr {nr₁ nr₂ : ℕ → ℕ} {base len : ℕ}
    (h : ∀ i < len, nr₁ (base + i) = nr₂ (base + i)) :
    readArray nr₁ base len = readArray nr₂ base len := by
  apply List.map_congr_left
  intro i hi
  exact h i (List.mem_range.mp hi)

lemma appendProg_of_straight {p q : List Instruction} (hq : ∀ c ∈ q, isStraight c = true) :
    appendProg p q = p ++ q := by
  simp only [appendProg, relocate]
  congr 1
  conv_rhs => rw [← List.map_id q]
  apply List.map_congr_left
  intro c hc
  have h := hq c hc
  cases c <;> simp [isStraight, relocateInst] at h ⊢


/-! ### Part 3: Register Layout and Subroutines -/

-- Fixed read-only natRegs (set in Phase 0, unchanged in Phases 1..5):
-- Working natRegs:

-- Fixed realRegs:

def m0 (isTour : Bool) (n : ℕ) : ℕ := if isTour then n - 1 else n

def wCur (isTour : Bool) (w₀ : ℕ → ℕ → ℝ) (n : ℕ) : ℕ → ℕ → ℝ :=
  if isTour then shifted w₀ (fun v => -w₀ (n - 1) v) else w₀

lemma wCur_symm (isTour : Bool) {w₀ : ℕ → ℕ → ℝ} (hsym : ∀ x y, w₀ x y = w₀ y x) (n x y : ℕ) :
    wCur isTour w₀ n x y = wCur isTour w₀ n y x := by
  cases isTour
  · exact hsym x y
  · simp only [wCur, ↓reduceIte]
    exact shifted_symm hsym _ x y

lemma wCur_bound (isTour : Bool) {n : ℕ} {w : ℕ → ℕ → ℝ} {W_raw : ℝ}
    (hW0 : 0 ≤ W_raw)
    (hWb : ∀ i < n, ∀ j < n, |undirected (fun a b => if a < n ∧ b < n then w a b else 0) i j| ≤ W_raw)
    (x y : ℕ) :
    |wCur isTour (undirected (fun a b => if a < n ∧ b < n then w a b else 0)) n x y| ≤ 3 * W_raw := by
  set input : ℕ → ℕ → ℝ := fun a b => if a < n ∧ b < n then w a b else 0
  have hall : ∀ a b, |undirected input a b| ≤ W_raw := by
    intro a b
    by_cases h : a < n ∧ b < n
    · exact hWb a h.1 b h.2
    · have hge : ¬ (min a b < n ∧ max a b < n) := by omega
      simp only [undirected, input, hge, ↓reduceIte, abs_zero]
      exact hW0
  cases isTour
  · simp only [wCur, Bool.false_eq_true, ↓reduceIte]
    linarith [hall x y]
  · simp only [wCur, ↓reduceIte, shifted]
    have h1 := hall x y
    have h2 := hall (n - 1) x
    have h3 := hall (n - 1) y
    have htri : |undirected input x y + -undirected input (n - 1) x + -undirected input (n - 1) y| ≤
        |undirected input x y| + |-undirected input (n - 1) x| + |-undirected input (n - 1) y| := by
      calc |undirected input x y + -undirected input (n - 1) x + -undirected input (n - 1) y|
          ≤ |undirected input x y + -undirected input (n - 1) x| + |-undirected input (n - 1) y| :=
            abs_add_le _ _
        _ ≤ (|undirected input x y| + |-undirected input (n - 1) x|) + |-undirected input (n - 1) y| := by
            gcongr; exact abs_add_le _ _
    rw [abs_neg, abs_neg] at htri
    linarith

structure CoreInv (isTour : Bool) (n : ℕ) (W : ℝ) (s : Registers) : Prop where
  hN : s.natReg 0 = n
  hOne : s.natReg 1 = 1
  hZero : s.natReg 2 = 0
  hTwo : s.natReg 21 = 2
  hM0 : s.natReg 3 = m0 isTour n
  hLast : s.natReg 4 = n - 1
  hBaseAct : s.natReg 5 = n + 30
  hBaseOut : s.natReg 6 = 2 * n + 30
  hrZero : s.realReg 0 = 0
  hrOne : s.realReg 1 = 1
  hrW : s.realReg 2 = W
  hrW1 : s.realReg 3 = W + 1
  hTourLast : isTour = true → s.natReg (2 * n + 30 + (n - 1)) = n - 1

/-! #### Subroutine: `evalW` -/

def evalW (isTour : Bool) (out uReg vReg : ℕ) : List Instruction :=
  if isTour then
    [ .readWeight out uReg vReg,
      .readWeight 7 4 uReg,
      .rminus out out 7,
      .readWeight 7 4 vReg,
      .rminus out out 7 ]
  else
    [ .readWeight out uReg vReg ]

lemma evalW_spec (isTour : Bool) (out uReg vReg : ℕ) (hout : out ≠ 7)
    {n : ℕ} {w : ℕ → ℕ → ℝ} {oracle : EdgeOracle} {limit : ℕ} {s : Registers}
    (hLast : s.natReg 4 = n - 1) :
    ∃ s', Halts (evalW isTour out uReg vReg) w oracle limit 5 s s' ∧
      s'.natReg = s.natReg ∧
      s'.query = s.query ∧
      s'.realReg out = wCur isTour (undirected w) n (s.natReg uReg) (s.natReg vReg) ∧
      (∀ r, r ≠ out → r ≠ 7 → s'.realReg r = s.realReg r) := by
  cases isTour
  · refine ⟨execStraight (evalW false out uReg vReg) s w oracle limit, ?_, ?_, ?_, ?_, ?_⟩
    · exact (Halts.of_straight _ (by simp [evalW, isStraight]) s w oracle limit).mono (by simp [evalW])
    · simp [evalW, execStraight, advance]
    · simp [evalW, execStraight, advance]
    · simp [evalW, execStraight, advance, wCur]
    · intro r hr1 _
      simp [evalW, execStraight, advance, Function.update_of_ne hr1]
  · refine ⟨execStraight (evalW true out uReg vReg) s w oracle limit, ?_, ?_, ?_, ?_, ?_⟩
    · exact (Halts.of_straight _ (by simp [evalW, isStraight]) s w oracle limit).mono (by simp [evalW])
    · simp [evalW, execStraight, advance]
    · simp [evalW, execStraight, advance]
    · simp [evalW, execStraight, advance, Function.update_of_ne hout, hLast, wCur, shifted]
      ring
    · intro r hr1 hr2
      simp [evalW, execStraight, advance, Function.update_of_ne hr1, Function.update_of_ne hr2]

/-! #### Subroutine: `evalPin` -/

def evalPin (isTour : Bool) (out uReg : ℕ) : List Instruction :=
  appendProg (evalW isTour out 8 uReg)
    (appendProg [.rminus out 0 out]
      (ifLeN uReg 9
        (ifLeN 9 uReg [.rplus out out 5] [])
        []))

lemma evalPin_spec (isTour : Bool) (out uReg : ℕ)
    (hout : out ≠ 7 ∧ out ≠ 0 ∧ out ≠ 5)
    {n : ℕ} {w : ℕ → ℕ → ℝ} {oracle : EdgeOracle} {limit : ℕ} {s : Registers}
    (hLast : s.natReg 4 = n - 1)
    (hrZero : s.realReg 0 = 0) :
    ∃ s', Halts (evalPin isTour out uReg) w oracle limit 12 s s' ∧
      s'.natReg = s.natReg ∧
      s'.query = s.query ∧
      s'.realReg out = pin (wCur isTour (undirected w) n) (s.natReg 8) (s.natReg 9)
        (s.realReg 5) (s.natReg uReg) ∧
      (∀ r, r ≠ out → r ≠ 7 → s'.realReg r = s.realReg r) := by
  obtain ⟨s1, h1, hn1, hq1, hout1, hpres1⟩ :=
    evalW_spec (w := w) (oracle := oracle) (limit := limit) isTour out 8 uReg hout.1 hLast
  have h2 := (Halts.of_straight [.rminus out 0 out] (by simp [isStraight]) s1 w oracle limit).mono
    (by simp : ([Instruction.rminus out 0 out]).length ≤ 1)
  set s2 := execStraight [.rminus out 0 out] s1 w oracle limit
  have hn2 : s2.natReg = s.natReg := by simp [s2, execStraight, advance, hn1]
  have hq2 : s2.query = s.query := by simp [s2, execStraight, advance, hq1]
  have hrZ1 : s1.realReg 0 = 0 := by rw [hpres1 0 hout.2.1.symm (by decide), hrZero]
  have hrM2 : s2.realReg 5 = s.realReg 5 := by
    simp only [s2, execStraight, List.foldl_cons, List.foldl_nil, advance,
      Function.update_of_ne hout.2.2.symm]
    exact hpres1 5 hout.2.2.symm (by decide)
  have hout2 : s2.realReg out = -wCur isTour (undirected w) n (s.natReg 8) (s.natReg uReg) := by
    simp [s2, execStraight, advance, hrZ1, hout1]
  have hpres2 : ∀ r, r ≠ out → r ≠ 7 → s2.realReg r = s.realReg r := by
    intro r hr1 hr2
    simp only [s2, execStraight, List.foldl_cons, List.foldl_nil, advance,
      Function.update_of_ne hr1]
    exact hpres1 r hr1 hr2
  by_cases heq : s.natReg uReg = s.natReg 9
  · have hle1 : s2.natReg uReg ≤ s2.natReg 9 := by rw [hn2, heq]
    have hle2 : s2.natReg 9 ≤ s2.natReg uReg := by rw [hn2, heq]
    have h3 := (Halts.of_straight [.rplus out out 5] (by simp [isStraight]) s2 w oracle limit).mono
      (by simp : ([Instruction.rplus out out 5]).length ≤ 1)
    set s3 := execStraight [.rplus out out 5] s2 w oracle limit
    have hbranch : Halts (ifLeN uReg 9 (ifLeN 9 uReg [.rplus out out 5] []) [])
        w oracle limit 5 s2 s3 :=
      Halts.ifLeN_true hle1 (Halts.ifLeN_true hle2 h3)
    refine ⟨s3, (h1.append (h2.append hbranch)).mono (by omega), ?_, ?_, ?_, ?_⟩
    · simp [s3, execStraight, advance, hn2]
    · simp [s3, execStraight, advance, hq2]
    · simp [s3, execStraight, advance, hout2, hrM2, pin, heq]
    · intro r hr1 hr2
      simp only [s3, execStraight, List.foldl_cons, List.foldl_nil, advance,
        Function.update_of_ne hr1]
      exact hpres2 r hr1 hr2
  · have hbranch : Halts (ifLeN uReg 9 (ifLeN 9 uReg [.rplus out out 5] []) [])
        w oracle limit 5 s2 s2 := by
      by_cases hle1 : s2.natReg uReg ≤ s2.natReg 9
      · have hnot2 : ¬ (s2.natReg 9 ≤ s2.natReg uReg) := by rw [hn2] at hle1 ⊢; omega
        exact (Halts.ifLeN_true hle1 (Halts.ifLeN_false hnot2 Halts.nil)).mono (by omega)
      · exact (Halts.ifLeN_false hle1 Halts.nil).mono (by omega)
    refine ⟨s2, (h1.append (h2.append hbranch)).mono (by omega), hn2, hq2, ?_, hpres2⟩
    simp [hout2, pin, heq]

/-! #### Subroutine: `deleteAt` -/

def deleteAtLoop : List Instruction :=
  whileLeN 20 15
    [ .nplus 14 5 20,
      .nplus 12 14 1,
      .nload 13 12,
      .nstore 14 13,
      .nplus 20 20 1 ]

def deleteAt (idxReg : ℕ) : List Instruction :=
  appendProg
    [ .nminus 15 7 1,
      .nminus 15 15 1,
      .nplus 20 idxReg 2 ]
    (appendProg deleteAtLoop
      [ .nminus 7 7 1,
        .rminus 4 4 1 ])

lemma deleteAtLoop_spec {n m : ℕ} {w : ℕ → ℕ → ℝ} {oracle : EdgeOracle} {limit : ℕ}
    (hm : 2 ≤ m) (hmn : m ≤ n) :
    ∀ (rem : ℕ) (s : Registers),
      s.natReg 5 = n + 30 →
      s.natReg 1 = 1 →
      s.natReg 15 = m - 2 →
      s.natReg 20 + rem = m - 1 →
      ∃ s', Halts deleteAtLoop w oracle limit (rem * 7 + 1) s s' ∧
        s'.realReg = s.realReg ∧
        s'.query = s.query ∧
        (∀ r, r < n + 30 → r ≠ 14 → r ≠ 12 → r ≠ 13 → r ≠ 20 → s'.natReg r = s.natReg r) ∧
        (∀ r, 2 * n + 30 ≤ r → s'.natReg r = s.natReg r) ∧
        (∀ j < s.natReg 20, s'.natReg (n + 30 + j) = s.natReg (n + 30 + j)) ∧
        (∀ j, s.natReg 20 ≤ j → j < m - 1 → s'.natReg (n + 30 + j) = s.natReg (n + 30 + (j + 1))) := by
  intro rem
  induction rem with
  | zero =>
    intro s hBA hOne hTmp hK
    have hnot : ¬ (s.natReg 20 ≤ s.natReg 15) := by omega
    refine ⟨s, Halts.whileLeN_done hnot, rfl, rfl, fun _ _ _ _ _ _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl, fun j h1 h2 => by omega⟩
  | succ rem ih =>
    intro s hBA hOne hTmp hK
    have hle : s.natReg 20 ≤ s.natReg 15 := by omega
    set k := s.natReg 20
    have hk_lt : k < m - 1 := by omega
    set t1 := advance (.nplus 14 5 20) s w oracle limit
    set t2 := advance (.nplus 12 14 1) t1 w oracle limit
    set t3 := advance (.nload 13 12) t2 w oracle limit
    set t4 := advance (.nstore 14 13) t3 w oracle limit
    set t5 := advance (.nplus 20 20 1) t4 w oracle limit
    have ht1 : ∀ r, t1.natReg r = if r = 14 then n + 30 + k else s.natReg r := fun r => by
      simp [t1, advance, Function.update_apply, hBA, k]
    have ht2 : ∀ r, t2.natReg r = if r = 12 then n + 30 + k + 1 else t1.natReg r := fun r => by
      simp [t2, advance, Function.update_apply, ht1, hOne]
    have ht3 : ∀ r, t3.natReg r = if r = 13 then s.natReg (n + 30 + (k + 1)) else t2.natReg r := fun r => by
      have hval : t2.natReg (t2.natReg 12) = s.natReg (n + 30 + (k + 1)) := by
        rw [ht2 12]; simp only [↓reduceIte]
        rw [ht2, if_neg (by omega), ht1, if_neg (by omega), Nat.add_assoc]
      simp [t3, advance, Function.update_apply, hval]
    have ht4 : ∀ r, t4.natReg r = if r = n + 30 + k then s.natReg (n + 30 + (k + 1)) else t3.natReg r := fun r => by
      have ha : t3.natReg 14 = n + 30 + k := by
        rw [ht3, if_neg (by decide), ht2, if_neg (by decide), ht1]; simp
      have hv : t3.natReg 13 = s.natReg (n + 30 + (k + 1)) := by rw [ht3]; simp
      simp [t4, advance, Function.update_apply, ha, hv]
    have ht5 : ∀ r, t5.natReg r = if r = 20 then k + 1 else t4.natReg r := fun r => by
      have hk' : t4.natReg 20 = k := by
        rw [ht4, if_neg (by omega), ht3, if_neg (by decide), ht2, if_neg (by decide),
          ht1, if_neg (by decide)]
      have h1' : t4.natReg 1 = 1 := by
        rw [ht4, if_neg (by omega), ht3, if_neg (by decide), ht2, if_neg (by decide),
          ht1, if_neg (by decide), hOne]
      simp [t5, advance, Function.update_apply, hk', h1']
    have hs1_nr : ∀ r, t5.natReg r =
        if r = 20 then k + 1
        else if r = n + 30 + k then s.natReg (n + 30 + (k + 1))
        else if r = 13 then s.natReg (n + 30 + (k + 1))
        else if r = 12 then n + 30 + k + 1
        else if r = 14 then n + 30 + k
        else s.natReg r := fun r => by
      rw [ht5, ht4, ht3, ht2, ht1]
    have hs1_rr : t5.realReg = s.realReg := rfl
    have hs1_q : t5.query = s.query := rfl
    have hbody : Halts
        [ .nplus 14 5 20,
          .nplus 12 14 1,
          .nload 13 12,
          .nstore 14 13,
          .nplus 20 20 1 ] w oracle limit 5 s t5 :=
      Halts.of_straight _ (by decide) s w oracle limit
    obtain ⟨s2, hloop, hrr2, hq2, hlow2, hhigh2, hlt2, hge2⟩ := ih t5
      (by rw [hs1_nr]; simp [if_neg (by omega : 5 ≠ n + 30 + k), hBA])
      (by rw [hs1_nr]; simp [if_neg (by omega : 1 ≠ n + 30 + k), hOne])
      (by rw [hs1_nr]; simp [if_neg (by omega : 15 ≠ n + 30 + k), hTmp])
      (by rw [hs1_nr]; simp; omega)
    refine ⟨s2, (Halts.whileLeN_step hle hbody hloop).mono (by omega),
      hrr2.trans hs1_rr, hq2.trans hs1_q, ?_, ?_, ?_, ?_⟩
    · intro r hr h1 h2 h3 h4
      rw [hlow2 r hr h1 h2 h3 h4, hs1_nr]
      simp [h1, h2, h3, h4, if_neg (by omega : r ≠ n + 30 + k)]
    · intro r hr
      rw [hhigh2 r hr, hs1_nr]
      simp [if_neg (by omega : r ≠ 20), if_neg (by omega : r ≠ n + 30 + k),
        if_neg (by omega : r ≠ 13), if_neg (by omega : r ≠ 12), if_neg (by omega : r ≠ 14)]
    · intro j hj
      have hj' : j < t5.natReg 20 := by rw [hs1_nr]; simp; omega
      rw [hlt2 j hj', hs1_nr]
      simp [if_neg (by omega : n + 30 + j ≠ 20), show j ≠ k by omega,
        if_neg (by omega : n + 30 + j ≠ 13), if_neg (by omega : n + 30 + j ≠ 12),
        if_neg (by omega : n + 30 + j ≠ 14)]
    · intro j hj1 hj2
      by_cases hjk : j = k
      · subst hjk
        have hj' : k < t5.natReg 20 := by rw [hs1_nr]; simp
        rw [hlt2 k hj', hs1_nr]
        simp [if_neg (by omega : n + 30 + k ≠ 20)]
      · have hj' : t5.natReg 20 ≤ j := by rw [hs1_nr]; simp; omega
        rw [hge2 j hj' hj2, hs1_nr]
        simp [if_neg (by omega : n + 30 + (j + 1) ≠ 20), show j + 1 ≠ k by omega,
          if_neg (by omega : n + 30 + (j + 1) ≠ 13),
          if_neg (by omega : n + 30 + (j + 1) ≠ 12),
          if_neg (by omega : n + 30 + (j + 1) ≠ 14)]

lemma deleteAt_spec (idxReg : ℕ) (hidx_ne : idxReg ≠ 15)
    {isTour : Bool} {n m : ℕ} {W : ℝ} {w : ℕ → ℕ → ℝ} {oracle : EdgeOracle} {limit : ℕ}
    {s : Registers}
    (hcore : CoreInv isTour n W s)
    (hm_eq : s.natReg 7 = m) (hrm_eq : s.realReg 4 = (m : ℝ))
    (hm2 : 2 ≤ m) (hmn : m ≤ n)
    (hidx_lt : s.natReg idxReg < m) :
    ∃ s', Halts (deleteAt idxReg) w oracle limit (m * 7 + 10) s s' ∧
      CoreInv isTour n W s' ∧
      s'.query = s.query ∧
      s'.natReg 7 = m - 1 ∧
      s'.realReg 4 = ((m - 1 : ℕ) : ℝ) ∧
      s'.natReg 8 = s.natReg 8 ∧
      s'.natReg 9 = s.natReg 9 ∧
      s'.natReg 16 = s.natReg 16 ∧
      (∀ i < n, s'.natReg (2 * n + 30 + i) = s.natReg (2 * n + 30 + i)) ∧
      readArray s'.natReg (n + 30) (m - 1) =
        (readArray s.natReg (n + 30) m).eraseIdx (s.natReg idxReg) := by
  set idx := s.natReg idxReg
  set u1 := advance (.nminus 15 7 1) s w oracle limit
  set u2 := advance (.nminus 15 15 1) u1 w oracle limit
  set s1 := advance (.nplus 20 idxReg 2) u2 w oracle limit
  have hpre : Halts [.nminus 15 7 1, .nminus 15 15 1, .nplus 20 idxReg 2]
      w oracle limit 3 s s1 :=
    Halts.of_straight _ (by simp [isStraight]) s w oracle limit
  have hu1 : ∀ r, u1.natReg r = if r = 15 then m - 1 else s.natReg r := fun r => by
    simp [u1, advance, Function.update_apply, hm_eq, hcore.hOne]
  have hu2 : ∀ r, u2.natReg r = if r = 15 then m - 2 else s.natReg r := fun r => by
    have ht : u1.natReg 15 = m - 1 := by rw [hu1]; simp
    have h1 : u1.natReg 1 = 1 := by rw [hu1]; simp [hcore.hOne]
    simp only [u2, advance, Function.update_apply, ht, h1]
    split_ifs with h
    · omega
    · rw [hu1, if_neg h]
  have hs1_nr : ∀ r, s1.natReg r =
      if r = 20 then idx
      else if r = 15 then m - 2
      else s.natReg r := fun r => by
    have hi : u2.natReg idxReg = idx := by rw [hu2, if_neg hidx_ne]
    have hz : u2.natReg 2 = 0 := by rw [hu2]; simp [hcore.hZero]
    simp only [s1, advance, Function.update_apply, hi, hz, Nat.add_zero]
    split_ifs <;> simp_all
  have hs1_rr : s1.realReg = s.realReg := rfl
  have hs1_q : s1.query = s.query := rfl
  obtain ⟨s2, hloop, hrr2, hq2, hlow2, hhigh2, hlt2, hge2⟩ :=
    deleteAtLoop_spec hm2 hmn (m - 1 - idx) s1
      (by rw [hs1_nr]; simp [hcore.hBaseAct])
      (by rw [hs1_nr]; simp [hcore.hOne])
      (by rw [hs1_nr]; simp)
      (by rw [hs1_nr]; simp; omega)
  have hpost := (Halts.of_straight [.nminus 7 7 1, .rminus 4 4 1]
    (by decide) s2 w oracle limit).mono (by simp : ([Instruction.nminus 7 7 1, .rminus 4 4 1]).length ≤ 2)
  set s3 := execStraight [.nminus 7 7 1, .rminus 4 4 1] s2 w oracle limit
  have hlow_all : ∀ r, r < n + 30 → r ≠ 14 → r ≠ 12 → r ≠ 13 → r ≠ 20 → r ≠ 15 → r ≠ 7 →
      s3.natReg r = s.natReg r := by
    intro r hr h1 h2 h3 h4 h5 h6
    simp only [s3, execStraight, List.foldl_cons, List.foldl_nil, advance,
      Function.update_of_ne h6]
    rw [hlow2 r hr h1 h2 h3 h4, hs1_nr, if_neg h4, if_neg h5]
  have hhigh_all : ∀ r, 2 * n + 30 ≤ r → s3.natReg r = s.natReg r := by
    intro r hr
    have hne : r ≠ 7 := by omega
    simp only [s3, execStraight, List.foldl_cons, List.foldl_nil, advance,
      Function.update_of_ne hne]
    rw [hhigh2 r hr, hs1_nr, if_neg (by omega), if_neg (by omega)]
  have hs2_rM : s2.natReg 7 = m := by
    rw [hlow2 7 (by omega) (by decide) (by decide) (by decide) (by decide), hs1_nr]
    simp [hm_eq]
  have hs2_rOne : s2.natReg 1 = 1 := by
    rw [hlow2 1 (by omega) (by decide) (by decide) (by decide) (by decide), hs1_nr]
    simp [hcore.hOne]
  have hs3_rr : ∀ r, s3.realReg r = if r = 4 then (m : ℝ) - 1 else s.realReg r := by
    intro r
    simp only [s3, execStraight, List.foldl_cons, List.foldl_nil, advance, Function.update_apply,
      hrr2, hs1_rr, hrm_eq, hcore.hrOne]
  refine ⟨s3, (hpre.append (hloop.append hpost)).mono (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨
      hlow_all 0 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore.hN,
      hlow_all 1 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore.hOne,
      hlow_all 2 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore.hZero,
      hlow_all 21 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore.hTwo,
      hlow_all 3 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore.hM0,
      hlow_all 4 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore.hLast,
      hlow_all 5 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore.hBaseAct,
      hlow_all 6 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore.hBaseOut,
      by rw [hs3_rr]; simp [hcore.hrZero],
      by rw [hs3_rr]; simp [hcore.hrOne],
      by rw [hs3_rr]; simp [hcore.hrW],
      by rw [hs3_rr]; simp [hcore.hrW1],
      fun ht => by rw [hhigh_all _ (by omega)]; exact hcore.hTourLast ht⟩
  · simp [s3, execStraight, advance, hq2, hs1_q]
  · simp [s3, execStraight, advance, hs2_rM, hs2_rOne]
  · rw [hs3_rr]; simp [Nat.cast_sub (by omega : 1 ≤ m)]
  · exact hlow_all 8 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hlow_all 9 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hlow_all 16 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i _
    exact hhigh_all (2 * n + 30 + i) (by omega)
  · apply List.ext_getElem
    · simp [List.length_eraseIdx, hidx_lt]
    · intro j hj1 hj2
      simp only [readArray, List.length_map, List.length_range] at hj1
      rw [List.getElem_eraseIdx]
      simp only [readArray, List.getElem_map, List.getElem_range]
      have hne : n + 30 + j ≠ 7 := by omega
      simp only [s3, execStraight, List.foldl_cons, List.foldl_nil, advance,
        Function.update_of_ne hne]
      split_ifs with hlt
      · have hlt' : j < s1.natReg 20 := by rw [hs1_nr]; simp; exact hlt
        rw [hlt2 j hlt', hs1_nr, if_neg (by omega), if_neg (by omega)]
      · have hge' : s1.natReg 20 ≤ j := by rw [hs1_nr]; simp; omega
        rw [hge2 j hge' hj1, hs1_nr, if_neg (by omega), if_neg (by omega)]

/-! #### Phase 0, Phase 1, Phase 2 -/

def phase0 (isTour : Bool) : List Instruction :=
  [ .nset 1 1,
    .nset 2 0,
    .nset 21 2,
    .nminus 4 0 1,
    if isTour then .nminus 3 0 1 else .nplus 3 0 2,
    .nset 15 30,
    .nplus 5 0 15,
    .nplus 6 5 0,
    .rconst 0 0,
    .rconst 1 1,
    .rconst 2 0 ] ++
  if isTour then
    [ .nplus 14 6 4,
      .nstore 14 4 ]
  else []

lemma phase0_spec (isTour : Bool) {n : ℕ} (hn : 3 ≤ n)
    (w : ℕ → ℕ → ℝ) (oracle : EdgeOracle) (limit : ℕ) :
    let init : Registers := ⟨0, Function.update (fun _ => 0) 0 n, fun _ => 0, fun _ => 0⟩
    ∃ s', Halts (phase0 isTour) w oracle limit 15 init s' ∧
      s'.natReg 0 = n ∧
      s'.natReg 1 = 1 ∧
      s'.natReg 2 = 0 ∧
      s'.natReg 21 = 2 ∧
      s'.natReg 3 = m0 isTour n ∧
      s'.natReg 4 = n - 1 ∧
      s'.natReg 5 = n + 30 ∧
      s'.natReg 6 = 2 * n + 30 ∧
      s'.realReg 0 = 0 ∧
      s'.realReg 1 = 1 ∧
      s'.realReg 2 = 0 ∧
      (isTour = true → s'.natReg (2 * n + 30 + (n - 1)) = n - 1) := by
  dsimp only
  set init : Registers := ⟨0, Function.update (fun _ => 0) 0 n, fun _ => 0, fun _ => 0⟩
  let base : List Instruction :=
    [ .nset 1 1, .nset 2 0, .nset 21 2, .nminus 4 0 1,
      if isTour then .nminus 3 0 1 else .nplus 3 0 2,
      .nset 15 30, .nplus 5 0 15, .nplus 6 5 0,
      .rconst 0 0, .rconst 1 1, .rconst 2 0 ]
  set s0 := execStraight base init w oracle limit
  have hbase_hal : Halts base w oracle limit 11 init s0 :=
    (Halts.of_straight base (by cases isTour <;> decide) init w oracle limit).mono
      (by cases isTour <;> simp [base])
  have hs0 : s0.natReg 0 = n ∧ s0.natReg 1 = 1 ∧ s0.natReg 2 = 0 ∧
      s0.natReg 21 = 2 ∧ s0.natReg 3 = m0 isTour n ∧ s0.natReg 4 = n - 1 ∧
      s0.natReg 5 = n + 30 ∧ s0.natReg 6 = 2 * n + 30 ∧
      s0.realReg 0 = 0 ∧ s0.realReg 1 = 1 ∧ s0.realReg 2 = 0 := by
    cases isTour <;>
      (simp only [s0, base, execStraight, List.foldl_cons, List.foldl_nil, advance, init, m0,
        Function.update_apply]; norm_num; omega)
  cases isTour
  · have hp0 : phase0 false = base := by simp [phase0, base]
    rw [hp0]
    exact ⟨s0, hbase_hal.mono (by omega), hs0.1, hs0.2.1, hs0.2.2.1, hs0.2.2.2.1,
      hs0.2.2.2.2.1, hs0.2.2.2.2.2.1, hs0.2.2.2.2.2.2.1, hs0.2.2.2.2.2.2.2.1,
      hs0.2.2.2.2.2.2.2.2.1, hs0.2.2.2.2.2.2.2.2.2.1, hs0.2.2.2.2.2.2.2.2.2.2,
      fun h => by cases h⟩
  · have hp0 : phase0 true = appendProg base [.nplus 14 6 4, .nstore 14 4] := by
      rw [appendProg_of_straight (by decide)]
      simp [phase0, base]
    rw [hp0]
    set s1 := advance (.nplus 14 6 4) s0 w oracle limit
    set s2 := advance (.nstore 14 4) s1 w oracle limit
    have htail : Halts [.nplus 14 6 4, .nstore 14 4] w oracle limit 2 s0 s2 :=
      Halts.of_straight _ (by decide) s0 w oracle limit
    have hs1_nr : ∀ r, s1.natReg r = if r = 14 then 2 * n + 30 + (n - 1) else s0.natReg r :=
      fun r => by simp [s1, advance, Function.update_apply, hs0.2.2.2.2.2.2.2.1, hs0.2.2.2.2.2.1]
    have hs2_nr : ∀ r, s2.natReg r = if r = 2 * n + 30 + (n - 1) then n - 1 else s1.natReg r :=
      fun r => by
        have ha : s1.natReg 14 = 2 * n + 30 + (n - 1) := by rw [hs1_nr]; simp
        have hl : s1.natReg 4 = n - 1 := by rw [hs1_nr]; simp [hs0.2.2.2.2.2.1]
        simp [s2, advance, Function.update_apply, ha, hl]
    have hpres : ∀ r < 30, r ≠ 14 → s2.natReg r = s0.natReg r := fun r hr hne => by
      rw [hs2_nr, if_neg (by omega), hs1_nr, if_neg hne]
    refine ⟨s2, (hbase_hal.append htail).mono (by omega),
      hpres 0 (by omega) (by decide) ▸ hs0.1,
      hpres 1 (by omega) (by decide) ▸ hs0.2.1,
      hpres 2 (by omega) (by decide) ▸ hs0.2.2.1,
      hpres 21 (by omega) (by decide) ▸ hs0.2.2.2.1,
      hpres 3 (by omega) (by decide) ▸ hs0.2.2.2.2.1,
      hpres 4 (by omega) (by decide) ▸ hs0.2.2.2.2.2.1,
      hpres 5 (by omega) (by decide) ▸ hs0.2.2.2.2.2.2.1,
      hpres 6 (by omega) (by decide) ▸ hs0.2.2.2.2.2.2.2.1,
      hs0.2.2.2.2.2.2.2.2.1, hs0.2.2.2.2.2.2.2.2.2.1, hs0.2.2.2.2.2.2.2.2.2.2,
      fun _ => by rw [hs2_nr]; simp⟩

def phase1Inner : List Instruction :=
  whileLeN 11 4 (
    appendProg [.readWeight 6 10 11]
      (appendProg (ifLeR 0 6 [.rplus 2 2 6] [.rminus 2 2 6])
        [.nplus 11 11 1])
  )

def phase1Outer : List Instruction :=
  whileLeN 10 4 (
    appendProg [.nset 11 0]
      (appendProg phase1Inner [.nplus 10 10 1])
  )

def phase1 : List Instruction :=
  appendProg [.nset 10 0]
    (appendProg phase1Outer
      [ .rconst 7 3,
        .rtimes 2 2 7,
        .rplus 3 2 1 ])

lemma phase1Inner_spec {n : ℕ} (hn : 3 ≤ n) (w : ℕ → ℕ → ℝ) (oracle : EdgeOracle) (limit : ℕ) :
    ∀ (rem : ℕ) (s : Registers),
      s.natReg 1 = 1 →
      s.natReg 4 = n - 1 →
      s.realReg 0 = 0 →
      0 ≤ s.realReg 2 →
      s.natReg 11 + rem = n →
      ∃ s', Halts phase1Inner w oracle limit (rem * 7 + 1) s s' ∧
        (∀ r, r ≠ 11 → s'.natReg r = s.natReg r) ∧
        (∀ r, r ≠ 6 → r ≠ 2 → s'.realReg r = s.realReg r) ∧
        s.realReg 2 ≤ s'.realReg 2 ∧
        (∀ j, s.natReg 11 ≤ j → j < n → |undirected w (s.natReg 10) j| ≤ s'.realReg 2) := by
  intro rem
  induction rem with
  | zero =>
    intro s hOne hLast hrZ hW0 hJ
    have hnot : ¬ (s.natReg 11 ≤ s.natReg 4) := by omega
    refine ⟨s, Halts.whileLeN_done hnot, fun _ _ => rfl, fun _ _ _ => rfl, le_rfl,
      fun j h1 h2 => by omega⟩
  | succ rem ih =>
    intro s hOne hLast hrZ hW0 hJ
    have hle : s.natReg 11 ≤ s.natReg 4 := by omega
    have h1 := Halts.of_straight [.readWeight 6 10 11] (by decide) s w oracle limit
    set s1 := execStraight [.readWeight 6 10 11] s w oracle limit
    set v := undirected w (s.natReg 10) (s.natReg 11)
    have hs1_nr : s1.natReg = s.natReg := by simp [s1, execStraight, advance]
    have hs1_rr : ∀ r, s1.realReg r = if r = 6 then v else s.realReg r := by
      intro r; simp [s1, execStraight, advance, Function.update_apply, v]
    have hstep2 : ∃ s2, Halts (ifLeR 0 6 [.rplus 2 2 6] [.rminus 2 2 6])
        w oracle limit 3 s1 s2 ∧
        s2.natReg = s.natReg ∧
        (∀ r, s2.realReg r = if r = 2 then s.realReg 2 + |v|
          else if r = 6 then v else s.realReg r) := by
      by_cases hv : 0 ≤ v
      · have hc : s1.realReg 0 ≤ s1.realReg 6 := by
          rw [hs1_rr, hs1_rr]; simp [hrZ, hv]
        have ht := Halts.of_straight [.rplus 2 2 6] (by decide) s1 w oracle limit
        set s2 := execStraight [.rplus 2 2 6] s1 w oracle limit
        refine ⟨s2, Halts.ifLeR_true hc ht, by simp [s2, execStraight, advance, hs1_nr], fun r => ?_⟩
        simp only [s2, execStraight, List.foldl_cons, List.foldl_nil, advance,
          Function.update_apply, hs1_rr, abs_of_nonneg hv]
        split_ifs <;> simp_all
      · have hc : ¬ (s1.realReg 0 ≤ s1.realReg 6) := by
          rw [hs1_rr, hs1_rr]; simp [hrZ, hv]
        have hf := Halts.of_straight [.rminus 2 2 6] (by decide) s1 w oracle limit
        set s2 := execStraight [.rminus 2 2 6] s1 w oracle limit
        refine ⟨s2, Halts.ifLeR_false hc hf, by simp [s2, execStraight, advance, hs1_nr], fun r => ?_⟩
        simp only [s2, execStraight, List.foldl_cons, List.foldl_nil, advance,
          Function.update_apply, hs1_rr, abs_of_neg (lt_of_not_ge hv)]
        split_ifs <;> simp_all [sub_eq_add_neg]
    obtain ⟨s2, h2, hs2_nr, hs2_rr⟩ := hstep2
    have h3 := Halts.of_straight [.nplus 11 11 1] (by decide) s2 w oracle limit
    set s3 := execStraight [.nplus 11 11 1] s2 w oracle limit
    have hs3_nr : ∀ r, s3.natReg r = if r = 11 then s.natReg 11 + 1 else s.natReg r := by
      intro r
      simp [s3, execStraight, advance, Function.update_apply, hs2_nr, hOne]
    have hs3_rr : s3.realReg = s2.realReg := by simp [s3, execStraight, advance]
    have hbody : Halts (appendProg [.readWeight 6 10 11]
        (appendProg (ifLeR 0 6 [.rplus 2 2 6] [.rminus 2 2 6])
          [.nplus 11 11 1])) w oracle limit 5 s s3 :=
      (h1.append (h2.append h3)).mono (by simp)
    have hW3 : 0 ≤ s3.realReg 2 := by
      rw [hs3_rr, hs2_rr]; simp; linarith [abs_nonneg v]
    obtain ⟨s4, hloop, hnr4, hrr4, hWle4, hbound4⟩ := ih s3
      (by rw [hs3_nr]; simp [hOne])
      (by rw [hs3_nr]; simp [hLast])
      (by rw [hs3_rr, hs2_rr]; simp [hrZ])
      hW3
      (by rw [hs3_nr]; simp; omega)
    refine ⟨s4, (Halts.whileLeN_step hle hbody hloop).mono (by omega), ?_, ?_, ?_, ?_⟩
    · intro r hr
      rw [hnr4 r hr, hs3_nr]
      simp [hr]
    · intro r hr1 hr2
      rw [hrr4 r hr1 hr2, hs3_rr, hs2_rr]
      simp [hr1, hr2]
    · have : s.realReg 2 ≤ s3.realReg 2 := by
        rw [hs3_rr, hs2_rr]; simp
      exact le_trans this hWle4
    · intro j hj1 hj2
      by_cases hjeq : j = s.natReg 11
      · subst hjeq
        have : |v| ≤ s3.realReg 2 := by rw [hs3_rr, hs2_rr]; simp; linarith
        exact le_trans this hWle4
      · have hs3_rI : s3.natReg 10 = s.natReg 10 := by rw [hs3_nr]; simp
        have hj' : s3.natReg 11 ≤ j := by rw [hs3_nr]; simp; omega
        simpa [hs3_rI] using hbound4 j hj' hj2

lemma phase1Outer_spec {n : ℕ} (hn : 3 ≤ n) (w : ℕ → ℕ → ℝ) (oracle : EdgeOracle) (limit : ℕ) :
    ∀ (rem : ℕ) (s : Registers),
      s.natReg 1 = 1 →
      s.natReg 4 = n - 1 →
      s.realReg 0 = 0 →
      0 ≤ s.realReg 2 →
      s.natReg 10 + rem = n →
      ∃ s', Halts phase1Outer w oracle limit (rem * (n * 7 + 5) + 1) s s' ∧
        (∀ r, r ≠ 10 → r ≠ 11 → s'.natReg r = s.natReg r) ∧
        (∀ r, r ≠ 6 → r ≠ 2 → s'.realReg r = s.realReg r) ∧
        s.realReg 2 ≤ s'.realReg 2 ∧
        (∀ i, s.natReg 10 ≤ i → i < n → ∀ j < n, |undirected w i j| ≤ s'.realReg 2) := by
  intro rem
  induction rem with
  | zero =>
    intro s hOne hLast hrZ hW0 hI
    have hnot : ¬ (s.natReg 10 ≤ s.natReg 4) := by omega
    refine ⟨s, (Halts.whileLeN_done hnot).mono (by omega), fun _ _ _ => rfl, fun _ _ _ => rfl, le_rfl,
      fun i h1 h2 _ _ => by omega⟩
  | succ rem ih =>
    intro s hOne hLast hrZ hW0 hI
    have hle : s.natReg 10 ≤ s.natReg 4 := by omega
    have h1 := Halts.of_straight [.nset 11 0] (by decide) s w oracle limit
    set s1 := execStraight [.nset 11 0] s w oracle limit
    have hs1_nr : ∀ r, s1.natReg r = if r = 11 then 0 else s.natReg r := by
      intro r; simp [s1, execStraight, advance, Function.update_apply]
    have hs1_rr : s1.realReg = s.realReg := by simp [s1, execStraight, advance]
    obtain ⟨s2, hinner, hnr2, hrr2, hWle2, hbound2⟩ := phase1Inner_spec hn w oracle limit n s1
      (by rw [hs1_nr]; simp [hOne])
      (by rw [hs1_nr]; simp [hLast])
      (by rw [hs1_rr, hrZ])
      (by rw [hs1_rr]; exact hW0)
      (by rw [hs1_nr]; simp)
    have h3 := Halts.of_straight [.nplus 10 10 1] (by decide) s2 w oracle limit
    set s3 := execStraight [.nplus 10 10 1] s2 w oracle limit
    have hs2_rI : s2.natReg 10 = s.natReg 10 := by rw [hnr2 10 (by decide), hs1_nr]; simp
    have hs2_rOne : s2.natReg 1 = 1 := by rw [hnr2 1 (by decide), hs1_nr]; simp [hOne]
    have hs3_nr : ∀ r, s3.natReg r = if r = 10 then s.natReg 10 + 1 else s2.natReg r := by
      intro r; simp [s3, execStraight, advance, Function.update_apply, hs2_rI, hs2_rOne]
    have hs3_rr : s3.realReg = s2.realReg := by simp [s3, execStraight, advance]
    have hbody := (h1.append (hinner.append h3)).mono
      (by simp only [List.length_singleton]; omega :
        [Instruction.nset 11 0].length + (n * 7 + 1 + [Instruction.nplus 10 10 1].length) ≤ n * 7 + 3)
    obtain ⟨s4, hloop, hnr4, hrr4, hWle4, hbound4⟩ := ih s3
      (by rw [hs3_nr]; simp [hs2_rOne])
      (by rw [hs3_nr]; simp [hnr2 4 (by decide), hs1_nr, hLast])
      (by rw [hs3_rr, hrr2 0 (by decide) (by decide), hs1_rr, hrZ])
      (by rw [hs3_rr]; exact le_trans (by rw [hs1_rr]; exact hW0) hWle2)
      (by rw [hs3_nr]; simp; omega)
    refine ⟨s4, (Halts.whileLeN_step hle hbody hloop).mono (by ring_nf; omega), ?_, ?_, ?_, ?_⟩
    · intro r hr1 hr2
      rw [hnr4 r hr1 hr2, hs3_nr, if_neg hr1, hnr2 r hr2, hs1_nr, if_neg hr2]
    · intro r hr1 hr2
      rw [hrr4 r hr1 hr2, hs3_rr, hrr2 r hr1 hr2, hs1_rr]
    · rw [hs3_rr] at hWle4
      exact le_trans (by rw [← hs1_rr]; exact hWle2) hWle4
    · intro i hi1 hi2 j hj
      by_cases hieq : i = s.natReg 10
      · subst hieq
        have hbd := hbound2 j (by rw [hs1_nr]; simp) hj
        rw [hs1_nr] at hbd; simp only [show 10 ≠ 11 by decide, ↓reduceIte] at hbd
        exact le_trans hbd (by rw [← hs3_rr]; exact hWle4)
      · have hi' : s3.natReg 10 ≤ i := by rw [hs3_nr]; simp; omega
        exact hbound4 i hi' hi2 j hj

lemma phase01_spec (isTour : Bool) {n : ℕ} (hn : 3 ≤ n)
    (w : ℕ → ℕ → ℝ) (oracle : EdgeOracle) (limit : ℕ) :
    let input := fun a b => if a < n ∧ b < n then w a b else 0
    let init : Registers := ⟨0, Function.update (fun _ => 0) 0 n, fun _ => 0, fun _ => 0⟩
    ∃ s' W, Halts (appendProg (phase0 isTour) phase1) input oracle limit (n * (n * 7 + 5) + 25) init s' ∧
      CoreInv isTour n W s' ∧
      0 ≤ W ∧
      (∀ x y : ℕ, |wCur isTour (undirected input) n x y| ≤ W) := by
  dsimp only
  set input : ℕ → ℕ → ℝ := fun a b => if a < n ∧ b < n then w a b else 0
  set init : Registers := ⟨0, Function.update (fun _ => 0) 0 n, fun _ => 0, fun _ => 0⟩
  obtain ⟨s0, h0, hN0, hOne0, hZero0, hTwo0, hM0, hLast0, hBA0, hBO0, hrZ0, hrO0, hrW0, hTL0⟩ :=
    phase0_spec isTour hn input oracle limit
  have h1 := Halts.of_straight [.nset 10 0] (by decide) s0 input oracle limit
  set s1 := execStraight [.nset 10 0] s0 input oracle limit
  have hs1_nr : ∀ r, s1.natReg r = if r = 10 then 0 else s0.natReg r := by
    intro r; simp [s1, execStraight, advance, Function.update_apply]
  have hs1_rr : s1.realReg = s0.realReg := by simp [s1, execStraight, advance]
  obtain ⟨s2, houter, hnr2, hrr2, hWle2, hbound2⟩ := phase1Outer_spec hn input oracle limit n s1
    (by rw [hs1_nr]; simp [hOne0])
    (by rw [hs1_nr]; simp [hLast0])
    (by rw [hs1_rr, hrZ0])
    (by rw [hs1_rr, hrW0])
    (by rw [hs1_nr]; simp)
  have h3 := Halts.of_straight [.rconst 7 3, .rtimes 2 2 7, .rplus 3 2 1]
    (by decide) s2 input oracle limit
  set s3 := execStraight [.rconst 7 3, .rtimes 2 2 7, .rplus 3 2 1]
    s2 input oracle limit
  set W_raw := s2.realReg 2
  have hW_raw0 : 0 ≤ W_raw := by
    have : (0 : ℝ) = s1.realReg 2 := by rw [hs1_rr, hrW0]
    rw [this]; exact hWle2
  have hs2_rOne : s2.realReg 1 = 1 := by
    rw [hrr2 1 (by decide) (by decide), hs1_rr, hrO0]
  have hs3_nr : ∀ r, r ≠ 10 → r ≠ 11 → s3.natReg r = s0.natReg r := by
    intro r hr1 hr2
    simp only [s3, execStraight, List.foldl_cons, List.foldl_nil, advance]
    rw [hnr2 r hr1 hr2, hs1_nr, if_neg hr1]
  have hs3_rr : ∀ r, s3.realReg r =
      if r = 3 then W_raw * 3 + 1
      else if r = 2 then W_raw * 3
      else if r = 7 then 3
      else s2.realReg r := by
    intro r
    simp only [s3, execStraight, List.foldl_cons, List.foldl_nil, advance,
      Function.update_apply, hs2_rOne, W_raw]
    split_ifs <;> simp_all
  refine ⟨s3, 3 * W_raw, (h0.append (h1.append (houter.append h3))).mono (by simp; omega), ?_, ?_, ?_⟩
  · exact ⟨
      hs3_nr 0 (by decide) (by decide) ▸ hN0,
      hs3_nr 1 (by decide) (by decide) ▸ hOne0,
      hs3_nr 2 (by decide) (by decide) ▸ hZero0,
      hs3_nr 21 (by decide) (by decide) ▸ hTwo0,
      hs3_nr 3 (by decide) (by decide) ▸ hM0,
      hs3_nr 4 (by decide) (by decide) ▸ hLast0,
      hs3_nr 5 (by decide) (by decide) ▸ hBA0,
      hs3_nr 6 (by decide) (by decide) ▸ hBO0,
      by rw [hs3_rr]; simp [hrr2 0 (by decide) (by decide), hs1_rr, hrZ0],
      by rw [hs3_rr]; simp [hs2_rOne],
      by rw [hs3_rr]; simp [mul_comm],
      by rw [hs3_rr]; simp [mul_comm],
      fun ht => by rw [hs3_nr _ (by omega) (by omega)]; exact hTL0 ht⟩
  · linarith
  · intro x y
    apply wCur_bound isTour hW_raw0
    intro i hi j hj
    exact hbound2 i (by rw [hs1_nr]; simp) hi j hj

def phase2Loop : List Instruction :=
  whileLeN 10 15
    [ .nplus 14 5 10,
      .nstore 14 10,
      .rplus 4 4 1,
      .nplus 10 10 1 ]

def phase2 : List Instruction :=
  appendProg
    [ .nset 10 0,
      .rconst 4 0,
      .nminus 15 3 1 ]
    (appendProg phase2Loop
      [ .nplus 7 3 2,
        .nset 16 0 ])

lemma phase2Loop_spec {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (w : ℕ → ℕ → ℝ) (oracle : EdgeOracle) (limit : ℕ) :
    ∀ (rem : ℕ) (s : Registers),
      s.natReg 5 = n + 30 →
      s.natReg 1 = 1 →
      s.natReg 15 = k - 1 →
      s.realReg 1 = 1 →
      s.realReg 4 = (s.natReg 10 : ℝ) →
      s.natReg 10 + rem = k →
      ∃ s', Halts phase2Loop w oracle limit (rem * 6 + 1) s s' ∧
        (∀ r, r < n + 30 → r ≠ 14 → r ≠ 10 → s'.natReg r = s.natReg r) ∧
        (∀ r, 2 * n + 30 ≤ r → s'.natReg r = s.natReg r) ∧
        (∀ j < s.natReg 10, s'.natReg (n + 30 + j) = s.natReg (n + 30 + j)) ∧
        (∀ r, r ≠ 4 → s'.realReg r = s.realReg r) ∧
        s'.realReg 4 = (k : ℝ) ∧
        (∀ i, s.natReg 10 ≤ i → i < k → s'.natReg (n + 30 + i) = i) := by
  intro rem
  induction rem with
  | zero =>
    intro s hBA hOne hTmp hrO hRM hI
    have hnot : ¬ (s.natReg 10 ≤ s.natReg 15) := by omega
    refine ⟨s, Halts.whileLeN_done hnot, fun _ _ _ _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl, by rw [hRM]; congr 1, fun i h1 h2 => by omega⟩
  | succ rem ih =>
    intro s hBA hOne hTmp hrO hRM hI
    have hle : s.natReg 10 ≤ s.natReg 15 := by omega
    set idx := s.natReg 10
    have hidx_lt : idx < k := by omega
    set t1 := advance (.nplus 14 5 10) s w oracle limit
    set t2 := advance (.nstore 14 10) t1 w oracle limit
    set t3 := advance (.rplus 4 4 1) t2 w oracle limit
    set t4 := advance (.nplus 10 10 1) t3 w oracle limit
    have ht1 : ∀ r, t1.natReg r = if r = 14 then n + 30 + idx else s.natReg r := fun r => by
      simp [t1, advance, Function.update_apply, hBA, idx]
    have ht2 : ∀ r, t2.natReg r = if r = n + 30 + idx then idx else t1.natReg r := fun r => by
      have ha : t1.natReg 14 = n + 30 + idx := by rw [ht1]; simp
      have hi : t1.natReg 10 = idx := by rw [ht1]; simp [idx]
      simp [t2, advance, Function.update_apply, ha, hi]
    have hs1_nr : ∀ r, t4.natReg r =
        if r = 10 then idx + 1
        else if r = n + 30 + idx then idx
        else if r = 14 then n + 30 + idx
        else s.natReg r := fun r => by
      have hi : t3.natReg 10 = idx := by
        show t2.natReg 10 = idx
        rw [ht2, if_neg (by omega), ht1, if_neg (by decide)]
      have h1 : t3.natReg 1 = 1 := by
        show t2.natReg 1 = 1
        rw [ht2, if_neg (by omega), ht1, if_neg (by decide), hOne]
      simp only [t4, advance, Function.update_apply, hi, h1]
      by_cases hrI : r = 10
      · simp [hrI]
      · simp only [hrI, ↓reduceIte]
        change t2.natReg r = _
        rw [ht2, ht1]
    have hs1_rr : ∀ r, t4.realReg r = if r = 4 then (idx : ℝ) + 1 else s.realReg r := fun r => by
      simp [t4, t3, t2, t1, advance, Function.update_apply, hRM, hrO]
    have hbody : Halts
        [ .nplus 14 5 10,
          .nstore 14 10,
          .rplus 4 4 1,
          .nplus 10 10 1 ] w oracle limit 4 s t4 :=
      Halts.of_straight _ (by decide) s w oracle limit
    obtain ⟨s2, hloop, hlow2, hhigh2, hlt2, hrr2, hrm2, harr2⟩ := ih t4
      (by rw [hs1_nr]; simp [if_neg (by omega : 5 ≠ n + 30 + idx), hBA])
      (by rw [hs1_nr]; simp [if_neg (by omega : 1 ≠ n + 30 + idx), hOne])
      (by rw [hs1_nr]; simp [if_neg (by omega : 15 ≠ n + 30 + idx), hTmp])
      (by rw [hs1_rr]; simp [hrO])
      (by rw [hs1_rr, hs1_nr]; simp)
      (by rw [hs1_nr]; simp; omega)
    refine ⟨s2, (Halts.whileLeN_step hle hbody hloop).mono (by omega), ?_, ?_, ?_, ?_, hrm2, ?_⟩
    · intro r hr h1 h2
      rw [hlow2 r hr h1 h2, hs1_nr, if_neg h2, if_neg (by omega), if_neg h1]
    · intro r hr
      rw [hhigh2 r hr, hs1_nr, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · intro j hj
      have hj' : j < t4.natReg 10 := by rw [hs1_nr]; simp; omega
      rw [hlt2 j hj', hs1_nr, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · intro r hr
      rw [hrr2 r hr, hs1_rr, if_neg hr]
    · intro i hi1 hi2
      by_cases hieq : i = idx
      · subst hieq
        have hj' : idx < t4.natReg 10 := by rw [hs1_nr]; simp
        rw [hlt2 idx hj', hs1_nr, if_neg (by omega)]
        simp
      · exact harr2 i (by rw [hs1_nr]; simp; omega) hi2

lemma phase2_spec {isTour : Bool} {n : ℕ} (hn : 3 ≤ n) {W : ℝ}
    {w : ℕ → ℕ → ℝ} {oracle : EdgeOracle} {limit : ℕ} {s : Registers}
    (hcore : CoreInv isTour n W s) :
    ∃ s', Halts phase2 w oracle limit (n * 6 + 10) s s' ∧
      CoreInv isTour n W s' ∧
      s'.natReg 7 = m0 isTour n ∧
      s'.realReg 4 = (m0 isTour n : ℝ) ∧
      s'.natReg 16 = 0 ∧
      readArray s'.natReg (n + 30) (m0 isTour n) = List.range (m0 isTour n) := by
  have hm0_ge : 1 ≤ m0 isTour n := by cases isTour <;> simp [m0] <;> omega
  have hm0_le : m0 isTour n ≤ n := by cases isTour <;> simp [m0]
  set u1 := advance (.nset 10 0) s w oracle limit
  set u2 := advance (.rconst 4 0) u1 w oracle limit
  set s1 := advance (.nminus 15 3 1) u2 w oracle limit
  have hpre : Halts [.nset 10 0, .rconst 4 0, .nminus 15 3 1] w oracle limit 3 s s1 :=
    Halts.of_straight _ (by decide) s w oracle limit
  have hs1_nr : ∀ r, s1.natReg r =
      if r = 15 then m0 isTour n - 1
      else if r = 10 then 0
      else s.natReg r := fun r => by
    simp [s1, u2, u1, advance, Function.update_apply, hcore.hM0, hcore.hOne]
  have hs1_rr : ∀ r, s1.realReg r = if r = 4 then 0 else s.realReg r := fun r => by
    simp [s1, u2, u1, advance, Function.update_apply]
  obtain ⟨s2, hloop, hlow2, hhigh2, _, hrr2, hrm2, harr2⟩ :=
    phase2Loop_spec hm0_ge hm0_le w oracle limit (m0 isTour n) s1
      (by rw [hs1_nr]; simp [hcore.hBaseAct])
      (by rw [hs1_nr]; simp [hcore.hOne])
      (by rw [hs1_nr]; simp)
      (by rw [hs1_rr]; simp [hcore.hrOne])
      (by rw [hs1_rr, hs1_nr]; simp)
      (by rw [hs1_nr]; simp)
  set v1 := advance (.nplus 7 3 2) s2 w oracle limit
  set s3 := advance (.nset 16 0) v1 w oracle limit
  have hpost : Halts [.nplus 7 3 2, .nset 16 0] w oracle limit 2 s2 s3 :=
    Halts.of_straight _ (by decide) s2 w oracle limit
  have hs2_m0 : s2.natReg 3 = m0 isTour n := by
    rw [hlow2 3 (by omega) (by decide) (by decide), hs1_nr]; simp [hcore.hM0]
  have hs2_zero : s2.natReg 2 = 0 := by
    rw [hlow2 2 (by omega) (by decide) (by decide), hs1_nr]; simp [hcore.hZero]
  have hs3_nr : ∀ r, s3.natReg r =
      if r = 16 then 0
      else if r = 7 then m0 isTour n
      else s2.natReg r := fun r => by
    simp [s3, v1, advance, Function.update_apply, hs2_m0, hs2_zero]
  have hs3_rr : s3.realReg = s2.realReg := rfl
  have hlow_all : ∀ r, r < n + 30 → r ≠ 14 → r ≠ 10 → r ≠ 15 → r ≠ 7 → r ≠ 16 →
      s3.natReg r = s.natReg r := fun r hr h1 h2 h3 h4 h5 => by
    rw [hs3_nr, if_neg h5, if_neg h4, hlow2 r hr h1 h2, hs1_nr, if_neg h3, if_neg h2]
  have hhigh_all : ∀ r, 2 * n + 30 ≤ r → s3.natReg r = s.natReg r := fun r hr => by
    rw [hs3_nr, if_neg (by omega), if_neg (by omega), hhigh2 r hr, hs1_nr,
      if_neg (by omega), if_neg (by omega)]
  have hrr_all : ∀ r, r ≠ 4 → s3.realReg r = s.realReg r := fun r hr => by
    rw [hs3_rr, hrr2 r hr, hs1_rr, if_neg hr]
  refine ⟨s3, (hpre.append (hloop.append hpost)).mono (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨
      hlow_all 0 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore.hN,
      hlow_all 1 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore.hOne,
      hlow_all 2 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore.hZero,
      hlow_all 21 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore.hTwo,
      hlow_all 3 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore.hM0,
      hlow_all 4 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore.hLast,
      hlow_all 5 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore.hBaseAct,
      hlow_all 6 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore.hBaseOut,
      hrr_all 0 (by decide) ▸ hcore.hrZero,
      hrr_all 1 (by decide) ▸ hcore.hrOne,
      hrr_all 2 (by decide) ▸ hcore.hrW,
      hrr_all 3 (by decide) ▸ hcore.hrW1,
      fun ht => by rw [hhigh_all _ (by omega)]; exact hcore.hTourLast ht⟩
  · rw [hs3_nr]; simp
  · rw [hs3_rr, hrm2]
  · rw [hs3_nr]; simp
  · apply List.ext_getElem
    · simp
    · intro i hi _
      simp only [readArray, List.length_map, List.length_range] at hi
      simp only [readArray, List.getElem_map, List.getElem_range]
      rw [hs3_nr, if_neg (by omega), if_neg (by omega)]
      exact harr2 i (by rw [hs1_nr]; simp) hi

/-! #### Subroutine: `fillQuery` (shared by Phase 3 and Phase 4) -/

def queryFn (isTour usePin : Bool) (w₀ : ℕ → ℕ → ℝ) (n a b : ℕ) (M : ℝ) : ℕ → ℕ → ℝ :=
  if usePin then shifted (wCur isTour w₀ n) (pin (wCur isTour w₀ n) a b M)
  else wCur isTour w₀ n

def fillQueryInner (isTour usePin : Bool) : List Instruction :=
  whileLeN 11 15 (
    appendProg
      [ .nplus 14 5 11,
        .nload 13 14 ]
      (appendProg (evalW isTour 6 12 13)
        (appendProg
          (if usePin then
            appendProg (evalPin isTour 9 13)
              [ .rplus 6 6 8,
                .rplus 6 6 9 ]
          else [])
          [ .queryEntry 10 11 6,
            .nplus 11 11 1 ]))
  )

def fillQueryOuter (isTour usePin : Bool) : List Instruction :=
  whileLeN 10 15 (
    appendProg
      [ .nplus 14 5 10,
        .nload 12 14 ]
      (appendProg (if usePin then evalPin isTour 8 12 else [])
        (appendProg [.nset 11 0]
          (appendProg (fillQueryInner isTour usePin)
            [.nplus 10 10 1])))
  )

def fillQuery (isTour usePin : Bool) : List Instruction :=
  appendProg
    [ .nminus 15 7 1,
      .nset 10 0 ]
    (fillQueryOuter isTour usePin)

lemma fillQueryInner_spec (isTour usePin : Bool) {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (w : ℕ → ℕ → ℝ) (oracle : EdgeOracle) (limit : ℕ) :
    ∀ (rem : ℕ) (s : Registers),
      s.natReg 5 = n + 30 →
      s.natReg 1 = 1 →
      s.natReg 4 = n - 1 →
      s.natReg 15 = m - 1 →
      s.realReg 0 = 0 →
      (usePin = true → s.realReg 8 =
        pin (wCur isTour (undirected w) n) (s.natReg 8) (s.natReg 9) (s.realReg 5) (s.natReg 12)) →
      s.natReg 11 + rem = m →
      ∃ s', Halts (fillQueryInner isTour usePin) w oracle limit (rem * 27 + 1) s s' ∧
        (∀ r, r ≠ 14 → r ≠ 13 → r ≠ 11 → s'.natReg r = s.natReg r) ∧
        (∀ r, r ≠ 6 → r ≠ 7 → r ≠ 9 → s'.realReg r = s.realReg r) ∧
        (∀ p : ℕ × ℕ, (p.1 ≠ s.natReg 10 ∨ p.2 < s.natReg 11 ∨ m ≤ p.2) →
          s'.query p = s.query p) ∧
        (∀ j, s.natReg 11 ≤ j → j < m →
          s'.query (s.natReg 10, j) =
            queryFn isTour usePin (undirected w) n (s.natReg 8) (s.natReg 9) (s.realReg 5)
              (s.natReg 12) (s.natReg (n + 30 + j))) := by
  intro rem
  induction rem with
  | zero =>
    intro s hBA hOne hLast hTmp hrZ hPinU hJ
    have hnot : ¬ (s.natReg 11 ≤ s.natReg 15) := by omega
    refine ⟨s, (Halts.whileLeN_done hnot).mono (by omega), fun _ _ _ _ => rfl,
      fun _ _ _ _ => rfl, fun _ _ => rfl, fun j h1 h2 => by omega⟩
  | succ rem ih =>
    intro s hBA hOne hLast hTmp hrZ hPinU hJ
    have hle : s.natReg 11 ≤ s.natReg 15 := by omega
    set j0 := s.natReg 11
    set v0 := s.natReg (n + 30 + j0)
    -- Step 1: 14 := baseAct + j0; 13 := mem[14]
    set t1 := advance (.nplus 14 5 11) s w oracle limit
    set s1 := advance (.nload 13 14) t1 w oracle limit
    have h1 : Halts [.nplus 14 5 11, .nload 13 14] w oracle limit 2 s s1 :=
      Halts.of_straight _ (by decide) s w oracle limit
    have ht1_nr : ∀ r, t1.natReg r = if r = 14 then n + 30 + j0 else s.natReg r := fun r => by
      simp [t1, advance, Function.update_apply, hBA, j0]
    have hs1_nr : ∀ r, s1.natReg r =
        if r = 13 then v0 else if r = 14 then n + 30 + j0 else s.natReg r := fun r => by
      have ha : t1.natReg 14 = n + 30 + j0 := by rw [ht1_nr]; simp
      have hv : t1.natReg (n + 30 + j0) = v0 := by rw [ht1_nr, if_neg (by omega)]
      simp only [s1, advance, Function.update_apply, ha, hv]
      by_cases h : r = 13
      · simp [h]
      · simp only [h, ↓reduceIte]
        exact ht1_nr r
    have hs1_rr : s1.realReg = s.realReg := rfl
    have hs1_q : s1.query = s.query := rfl
    -- Step 2: evalW isTour 6 12 13
    obtain ⟨s2, h2, hs2_nr, hs2_q, hs2_val, hs2_rpres⟩ :=
      evalW_spec (n := n) (w := w) (oracle := oracle) (limit := limit) isTour 6 12 13 (by decide)
        (by rw [hs1_nr]; simp [hLast])
    have hs1_rU : s1.natReg 12 = s.natReg 12 := by rw [hs1_nr]; simp
    have hs1_rV : s1.natReg 13 = v0 := by rw [hs1_nr]; simp
    rw [hs1_rU, hs1_rV] at hs2_val
    -- Step 3: optional pin
    have hstep3 : ∃ s3,
        Halts (if usePin then appendProg (evalPin isTour 9 13)
            [.rplus 6 6 8, .rplus 6 6 9] else [])
          w oracle limit 14 s2 s3 ∧
        s3.natReg = s1.natReg ∧
        s3.query = s.query ∧
        s3.realReg 6 = queryFn isTour usePin (undirected w) n
          (s.natReg 8) (s.natReg 9) (s.realReg 5) (s.natReg 12) v0 ∧
        (∀ r, r ≠ 6 → r ≠ 7 → r ≠ 9 → s3.realReg r = s.realReg r) := by
      cases usePin
      · refine ⟨s2, Halts.nil.mono (by omega), hs2_nr, hs2_q.trans hs1_q, ?_, ?_⟩
        · simp [queryFn, hs2_val]
        · intro r hr1 hr2 _
          rw [hs2_rpres r hr1 hr2, hs1_rr]
      · simp only [↓reduceIte]
        have hs2_last : s2.natReg 4 = n - 1 := by rw [hs2_nr, hs1_nr]; simp [hLast]
        have hs2_zero : s2.realReg 0 = 0 := by
          rw [hs2_rpres 0 (by decide) (by decide), hs1_rr, hrZ]
        obtain ⟨s2a, h2a, hs2a_nr, hs2a_q, hs2a_pinV, hs2a_rpres⟩ :=
          evalPin_spec (n := n) (w := w) (oracle := oracle) (limit := limit) isTour 9 13
            (by decide) hs2_last hs2_zero
        have hs2_rA : s2.natReg 8 = s.natReg 8 := by rw [hs2_nr, hs1_nr]; simp
        have hs2_rB : s2.natReg 9 = s.natReg 9 := by rw [hs2_nr, hs1_nr]; simp
        have hs2_rV : s2.natReg 13 = v0 := by rw [hs2_nr, hs1_nr]; simp
        have hs2_rM : s2.realReg 5 = s.realReg 5 := by
          rw [hs2_rpres 5 (by decide) (by decide), hs1_rr]
        rw [hs2_rA, hs2_rB, hs2_rV, hs2_rM] at hs2a_pinV
        set p1 := advance (.rplus 6 6 8) s2a w oracle limit
        set s3 := advance (.rplus 6 6 9) p1 w oracle limit
        have hadd : Halts [.rplus 6 6 8, .rplus 6 6 9]
            w oracle limit 2 s2a s3 :=
          Halts.of_straight _ (by decide) s2a w oracle limit
        have hs2a_val : s2a.realReg 6 = wCur isTour (undirected w) n (s.natReg 12) v0 := by
          rw [hs2a_rpres 6 (by decide) (by decide), hs2_val]
        have hs2a_pinU : s2a.realReg 8 =
            pin (wCur isTour (undirected w) n) (s.natReg 8) (s.natReg 9) (s.realReg 5) (s.natReg 12) := by
          rw [hs2a_rpres 8 (by decide) (by decide),
            hs2_rpres 8 (by decide) (by decide), hs1_rr, hPinU rfl]
        refine ⟨s3, (h2a.append hadd).mono (by omega), hs2a_nr.trans hs2_nr,
          hs2a_q.trans (hs2_q.trans hs1_q), ?_, ?_⟩
        · simp [s3, p1, advance, hs2a_val, hs2a_pinU, hs2a_pinV, queryFn, shifted]
        · intro r hr1 hr2 hr3
          simp only [s3, p1, advance, Function.update_of_ne hr1]
          rw [hs2a_rpres r hr3 hr2, hs2_rpres r hr1 hr2, hs1_rr]
    obtain ⟨s3, h3, hs3_nr, hs3_q, hs3_val, hs3_rpres⟩ := hstep3
    -- Step 4: queryEntry 10 11 6; 11 := 11 + 1
    set u1 := advance (.queryEntry 10 11 6) s3 w oracle limit
    set s4 := advance (.nplus 11 11 1) u1 w oracle limit
    have h4 : Halts [.queryEntry 10 11 6, .nplus 11 11 1] w oracle limit 2 s3 s4 :=
      Halts.of_straight _ (by decide) s3 w oracle limit
    have hs3_rI : s3.natReg 10 = s.natReg 10 := by rw [hs3_nr, hs1_nr]; simp
    have hs3_rJ : s3.natReg 11 = j0 := by rw [hs3_nr, hs1_nr]; simp [j0]
    have hs3_rOne : s3.natReg 1 = 1 := by rw [hs3_nr, hs1_nr]; simp [hOne]
    have hs4_nr : ∀ r, s4.natReg r =
        if r = 11 then j0 + 1 else s1.natReg r := fun r => by
      simp only [s4, u1, advance, Function.update_apply]
      rw [hs3_rJ, hs3_rOne, hs3_nr]
    have hs4_rr : s4.realReg = s3.realReg := rfl
    have hs4_q : ∀ p, s4.query p =
        if p = (s.natReg 10, j0) then
          queryFn isTour usePin (undirected w) n (s.natReg 8) (s.natReg 9) (s.realReg 5) (s.natReg 12) v0
        else s.query p := fun p => by
      simp [s4, u1, advance, Function.update_apply, hs3_rI, hs3_rJ, hs3_val, hs3_q]
    have hbody := (h1.append (h2.append (h3.append h4))).mono (by omega : 2 + (5 + (14 + 2)) ≤ 25)
    obtain ⟨s5, hloop, hnr5, hrr5, hqpres5, hqset5⟩ := ih s4
      (by rw [hs4_nr]; simp [hs1_nr, hBA])
      (by rw [hs4_nr]; simp [hs1_nr, hOne])
      (by rw [hs4_nr]; simp [hs1_nr, hLast])
      (by rw [hs4_nr]; simp [hs1_nr, hTmp])
      (by rw [hs4_rr, hs3_rpres 0 (by decide) (by decide) (by decide), hrZ])
      (fun hu => by
        rw [hs4_rr, hs3_rpres 8 (by decide) (by decide) (by decide),
          hs3_rpres 5 (by decide) (by decide) (by decide)]
        have ha : s4.natReg 8 = s.natReg 8 := by rw [hs4_nr]; simp [hs1_nr]
        have hb : s4.natReg 9 = s.natReg 9 := by rw [hs4_nr]; simp [hs1_nr]
        have hu' : s4.natReg 12 = s.natReg 12 := by rw [hs4_nr]; simp [hs1_nr]
        rw [ha, hb, hu']
        exact hPinU hu)
      (by rw [hs4_nr]; simp; omega)
    have hs4_rI : s4.natReg 10 = s.natReg 10 := by rw [hs4_nr]; simp [hs1_nr]
    have hs4_rJ : s4.natReg 11 = j0 + 1 := by rw [hs4_nr]; simp
    refine ⟨s5, (Halts.whileLeN_step hle hbody hloop).mono (by omega), ?_, ?_, ?_, ?_⟩
    · intro r h1' h2' h3'
      rw [hnr5 r h1' h2' h3', hs4_nr, if_neg h3', hs1_nr, if_neg h2', if_neg h1']
    · intro r h1' h2' h3'
      rw [hrr5 r h1' h2' h3', hs4_rr, hs3_rpres r h1' h2' h3']
    · intro p hp
      have hp' : p.1 ≠ s4.natReg 10 ∨ p.2 < s4.natReg 11 ∨ m ≤ p.2 := by
        rw [hs4_rI, hs4_rJ]; rcases hp with h | h | h <;> [left; (right; left; omega); (right; right; exact h)]
        exact h
      rw [hqpres5 p hp', hs4_q]
      have hne : p ≠ (s.natReg 10, j0) := by
        intro heq; rw [heq] at hp; dsimp only at hp; omega
      simp [hne]
    · intro j hj1 hj2
      by_cases hjeq : j = j0
      · subst hjeq
        have hp' : (s.natReg 10, j0).1 ≠ s4.natReg 10 ∨ (s.natReg 10, j0).2 < s4.natReg 11 ∨
            m ≤ (s.natReg 10, j0).2 := by
          right; left; rw [hs4_rJ]; omega
        rw [hqpres5 _ hp', hs4_q]
        simp [v0]
      · have hj' : s4.natReg 11 ≤ j := by rw [hs4_rJ]; omega
        have hq := hqset5 j hj' hj2
        rw [hs4_rI] at hq
        have ha : s4.natReg 8 = s.natReg 8 := by rw [hs4_nr]; simp [hs1_nr]
        have hb : s4.natReg 9 = s.natReg 9 := by rw [hs4_nr]; simp [hs1_nr]
        have hu' : s4.natReg 12 = s.natReg 12 := by rw [hs4_nr]; simp [hs1_nr]
        have hm' : s4.realReg 5 = s.realReg 5 := by
          rw [hs4_rr, hs3_rpres 5 (by decide) (by decide) (by decide)]
        have harr : s4.natReg (n + 30 + j) = s.natReg (n + 30 + j) := by
          rw [hs4_nr, if_neg (by omega), hs1_nr, if_neg (by omega), if_neg (by omega)]
        rwa [ha, hb, hu', hm', harr] at hq

lemma fillQueryOuter_spec (isTour usePin : Bool) {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (w : ℕ → ℕ → ℝ) (oracle : EdgeOracle) (limit : ℕ) :
    ∀ (rem : ℕ) (s : Registers),
      s.natReg 5 = n + 30 →
      s.natReg 1 = 1 →
      s.natReg 4 = n - 1 →
      s.natReg 15 = m - 1 →
      s.realReg 0 = 0 →
      s.natReg 10 + rem = m →
      ∃ s', Halts (fillQueryOuter isTour usePin) w oracle limit (rem * (m * 27 + 20) + 1) s s' ∧
        (∀ r, r ≠ 14 → r ≠ 12 → r ≠ 13 → r ≠ 10 → r ≠ 11 → s'.natReg r = s.natReg r) ∧
        (∀ r, r ≠ 6 → r ≠ 7 → r ≠ 8 → r ≠ 9 → s'.realReg r = s.realReg r) ∧
        (∀ i < s.natReg 10, ∀ j < m, s'.query (i, j) = s.query (i, j)) ∧
        (∀ i, s.natReg 10 ≤ i → i < m → ∀ j < m,
          s'.query (i, j) =
            queryFn isTour usePin (undirected w) n (s.natReg 8) (s.natReg 9) (s.realReg 5)
              (s.natReg (n + 30 + i)) (s.natReg (n + 30 + j))) := by
  intro rem
  induction rem with
  | zero =>
    intro s hBA hOne hLast hTmp hrZ hI
    have hnot : ¬ (s.natReg 10 ≤ s.natReg 15) := by omega
    refine ⟨s, (Halts.whileLeN_done hnot).mono (by omega), fun _ _ _ _ _ _ => rfl,
      fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun i h1 h2 _ _ => by omega⟩
  | succ rem ih =>
    intro s hBA hOne hLast hTmp hrZ hI
    have hle : s.natReg 10 ≤ s.natReg 15 := by omega
    set i0 := s.natReg 10
    set u0 := s.natReg (n + 30 + i0)
    -- Step 1: 14 := baseAct + i0; 12 := mem[14]
    set t1 := advance (.nplus 14 5 10) s w oracle limit
    set s1 := advance (.nload 12 14) t1 w oracle limit
    have h1 : Halts [.nplus 14 5 10, .nload 12 14] w oracle limit 2 s s1 :=
      Halts.of_straight _ (by decide) s w oracle limit
    have ht1_nr : ∀ r, t1.natReg r = if r = 14 then n + 30 + i0 else s.natReg r := fun r => by
      simp [t1, advance, Function.update_apply, hBA, i0]
    have hs1_nr : ∀ r, s1.natReg r =
        if r = 12 then u0 else if r = 14 then n + 30 + i0 else s.natReg r := fun r => by
      have ha : t1.natReg 14 = n + 30 + i0 := by rw [ht1_nr]; simp
      have hu : t1.natReg (n + 30 + i0) = u0 := by rw [ht1_nr, if_neg (by omega)]
      simp only [s1, advance, Function.update_apply, ha, hu]
      by_cases h : r = 12
      · simp [h]
      · simp only [h, ↓reduceIte]
        exact ht1_nr r
    have hs1_rr : s1.realReg = s.realReg := rfl
    have hs1_q : s1.query = s.query := rfl
    -- Step 2: optional evalPin isTour 8 12
    have hstep2 : ∃ s2,
        Halts (if usePin then evalPin isTour 8 12 else []) w oracle limit 12 s1 s2 ∧
        s2.natReg = s1.natReg ∧
        s2.query = s.query ∧
        (usePin = true → s2.realReg 8 =
          pin (wCur isTour (undirected w) n) (s.natReg 8) (s.natReg 9) (s.realReg 5) u0) ∧
        (∀ r, r ≠ 8 → r ≠ 7 → s2.realReg r = s.realReg r) := by
      cases usePin
      · refine ⟨s1, Halts.nil.mono (by omega), rfl, hs1_q, (fun h => by cases h), fun _ _ _ => rfl⟩
      · simp only [↓reduceIte]
        obtain ⟨s2, h2, hs2_nr, hs2_q, hs2_pin, hs2_rpres⟩ :=
          evalPin_spec (n := n) (w := w) (oracle := oracle) (limit := limit) isTour 8 12 (by decide)
            (by rw [hs1_nr]; simp [hLast]) (by rw [hs1_rr, hrZ])
        have ha : s1.natReg 8 = s.natReg 8 := by rw [hs1_nr]; simp
        have hb : s1.natReg 9 = s.natReg 9 := by rw [hs1_nr]; simp
        have hu : s1.natReg 12 = u0 := by rw [hs1_nr]; simp
        rw [ha, hb, hu, hs1_rr] at hs2_pin
        refine ⟨s2, h2, hs2_nr, hs2_q.trans hs1_q, fun _ => hs2_pin, fun r h1' h2' =>
          (hs2_rpres r h1' h2').trans (by rw [hs1_rr])⟩
    obtain ⟨s2, h2, hs2_nr, hs2_q, hs2_pinU, hs2_rpres⟩ := hstep2
    -- Step 3: 11 := 0
    set s3 := advance (.nset 11 0) s2 w oracle limit
    have h3 : Halts [.nset 11 0] w oracle limit 1 s2 s3 :=
      Halts.of_straight _ (by decide) s2 w oracle limit
    have hs3_nr : ∀ r, s3.natReg r = if r = 11 then 0 else s1.natReg r := fun r => by
      simp [s3, advance, Function.update_apply, hs2_nr]
    have hs3_rr : s3.realReg = s2.realReg := rfl
    have hs3_q : s3.query = s.query := hs2_q
    -- Step 4: fillQueryInner
    obtain ⟨s4, hinner, hs4_nr, hs4_rr, hs4_qpres, hs4_qset⟩ :=
      fillQueryInner_spec isTour usePin hm hmn w oracle limit m s3
        (by rw [hs3_nr]; simp [hs1_nr, hBA])
        (by rw [hs3_nr]; simp [hs1_nr, hOne])
        (by rw [hs3_nr]; simp [hs1_nr, hLast])
        (by rw [hs3_nr]; simp [hs1_nr, hTmp])
        (by rw [hs3_rr, hs2_rpres 0 (by decide) (by decide), hrZ])
        (fun hu => by
          have ha : s3.natReg 8 = s.natReg 8 := by rw [hs3_nr]; simp [hs1_nr]
          have hb : s3.natReg 9 = s.natReg 9 := by rw [hs3_nr]; simp [hs1_nr]
          have hu' : s3.natReg 12 = u0 := by rw [hs3_nr]; simp [hs1_nr]
          have hm' : s3.realReg 5 = s.realReg 5 := by
            rw [hs3_rr, hs2_rpres 5 (by decide) (by decide)]
          rw [ha, hb, hu', hm', hs3_rr]
          exact hs2_pinU hu)
        (by rw [hs3_nr]; simp)
    -- Step 5: 10 := 10 + 1
    set s5 := advance (.nplus 10 10 1) s4 w oracle limit
    have h5 : Halts [.nplus 10 10 1] w oracle limit 1 s4 s5 :=
      Halts.of_straight _ (by decide) s4 w oracle limit
    have hs4_rI : s4.natReg 10 = i0 := by
      rw [hs4_nr 10 (by decide) (by decide) (by decide), hs3_nr]; simp [hs1_nr, i0]
    have hs4_rOne : s4.natReg 1 = 1 := by
      rw [hs4_nr 1 (by decide) (by decide) (by decide), hs3_nr]; simp [hs1_nr, hOne]
    have hs5_nr : ∀ r, s5.natReg r = if r = 10 then i0 + 1 else s4.natReg r := fun r => by
      simp [s5, advance, Function.update_apply, hs4_rI, hs4_rOne]
    have hs5_rr : s5.realReg = s4.realReg := rfl
    have hs5_q : s5.query = s4.query := rfl
    have hbody := (h1.append (h2.append (h3.append (hinner.append h5)))).mono
      (by omega : 2 + (12 + (1 + (m * 27 + 1 + 1))) ≤ m * 27 + 18)
    have hpres_n5 : ∀ r, r ≠ 14 → r ≠ 12 → r ≠ 13 → r ≠ 10 → r ≠ 11 → s5.natReg r = s.natReg r := by
      intro r h1' h2' h3' h4' h5'
      rw [hs5_nr, if_neg h4', hs4_nr r h1' h3' h5', hs3_nr, if_neg h5', hs1_nr, if_neg h2', if_neg h1']
    have hpres_r5 : ∀ r, r ≠ 6 → r ≠ 7 → r ≠ 8 → r ≠ 9 → s5.realReg r = s.realReg r := by
      intro r h1' h2' h3' h4'
      rw [hs5_rr, hs4_rr r h1' h2' h4', hs3_rr, hs2_rpres r h3' h2']
    obtain ⟨s6, hloop, hnr6, hrr6, hqlt6, hqge6⟩ := ih s5
      (by rw [hpres_n5 5 (by decide) (by decide) (by decide) (by decide) (by decide), hBA])
      (by rw [hpres_n5 1 (by decide) (by decide) (by decide) (by decide) (by decide), hOne])
      (by rw [hpres_n5 4 (by decide) (by decide) (by decide) (by decide) (by decide), hLast])
      (by rw [hpres_n5 15 (by decide) (by decide) (by decide) (by decide) (by decide), hTmp])
      (by rw [hpres_r5 0 (by decide) (by decide) (by decide) (by decide), hrZ])
      (by rw [hs5_nr]; simp; omega)
    refine ⟨s6, (Halts.whileLeN_step hle hbody hloop).mono (by ring_nf; omega), ?_, ?_, ?_, ?_⟩
    · intro r h1' h2' h3' h4' h5'
      rw [hnr6 r h1' h2' h3' h4' h5', hpres_n5 r h1' h2' h3' h4' h5']
    · intro r h1' h2' h3' h4'
      rw [hrr6 r h1' h2' h3' h4', hpres_r5 r h1' h2' h3' h4']
    · intro i hi j hj
      have hi' : i < s5.natReg 10 := by rw [hs5_nr]; simp; omega
      rw [hqlt6 i hi' j hj, hs5_q]
      have hne : (i, j).1 ≠ s3.natReg 10 := by
        dsimp only; rw [hs3_nr]; simp [hs1_nr]; omega
      rw [hs4_qpres (i, j) (Or.inl hne), hs3_q]
    · intro i hi1 hi2 j hj
      by_cases hieq : i = i0
      · subst hieq
        have hi' : i0 < s5.natReg 10 := by rw [hs5_nr]; simp
        rw [hqlt6 i0 hi' j hj, hs5_q]
        have hs3_rI : s3.natReg 10 = i0 := by rw [hs3_nr]; simp [hs1_nr, i0]
        have hs3_rJ : s3.natReg 11 = 0 := by rw [hs3_nr]; simp
        have hq := hs4_qset j (by rw [hs3_rJ]; omega) hj
        rw [hs3_rI] at hq
        have ha : s3.natReg 8 = s.natReg 8 := by rw [hs3_nr]; simp [hs1_nr]
        have hb : s3.natReg 9 = s.natReg 9 := by rw [hs3_nr]; simp [hs1_nr]
        have hu' : s3.natReg 12 = u0 := by rw [hs3_nr]; simp [hs1_nr]
        have hm' : s3.realReg 5 = s.realReg 5 := by
          rw [hs3_rr, hs2_rpres 5 (by decide) (by decide)]
        have harr : s3.natReg (n + 30 + j) = s.natReg (n + 30 + j) := by
          rw [hs3_nr, if_neg (by omega), hs1_nr, if_neg (by omega), if_neg (by omega)]
        rwa [ha, hb, hu', hm', harr] at hq
      · have hi' : s5.natReg 10 ≤ i := by rw [hs5_nr]; simp; omega
        have hq := hqge6 i hi' hi2 j hj
        have ha := hpres_n5 8 (by decide) (by decide) (by decide) (by decide) (by decide)
        have hb := hpres_n5 9 (by decide) (by decide) (by decide) (by decide) (by decide)
        have hm' := hpres_r5 5 (by decide) (by decide) (by decide) (by decide)
        have harri := hpres_n5 (n + 30 + i) (by omega) (by omega) (by omega) (by omega) (by omega)
        have harrj := hpres_n5 (n + 30 + j) (by omega) (by omega) (by omega) (by omega) (by omega)
        rwa [ha, hb, hm', harri, harrj] at hq

lemma fillQuery_spec (isTour usePin : Bool) {n m : ℕ} {W : ℝ}
    (hm : 1 ≤ m) (hmn : m ≤ n)
    (w : ℕ → ℕ → ℝ) (oracle : EdgeOracle) (limit : ℕ) {s : Registers}
    (hcore : CoreInv isTour n W s) (hm_eq : s.natReg 7 = m) :
    ∃ s', Halts (fillQuery isTour usePin) w oracle limit (m * (m * 27 + 20) + 5) s s' ∧
      CoreInv isTour n W s' ∧
      (∀ r, r ≠ 15 → r ≠ 14 → r ≠ 12 → r ≠ 13 → r ≠ 10 → r ≠ 11 → s'.natReg r = s.natReg r) ∧
      (∀ r, r ≠ 6 → r ≠ 7 → r ≠ 8 → r ≠ 9 → s'.realReg r = s.realReg r) ∧
      (∀ i < m, ∀ j < m,
        s'.query (i, j) =
          queryFn isTour usePin (undirected w) n (s.natReg 8) (s.natReg 9) (s.realReg 5)
            ((readArray s.natReg (n + 30) m).getD i 0)
            ((readArray s.natReg (n + 30) m).getD j 0)) := by
  set u1 := advance (.nminus 15 7 1) s w oracle limit
  set s1 := advance (.nset 10 0) u1 w oracle limit
  have hpre : Halts [.nminus 15 7 1, .nset 10 0] w oracle limit 2 s s1 :=
    Halts.of_straight _ (by decide) s w oracle limit
  have hs1_nr : ∀ r, s1.natReg r =
      if r = 10 then 0 else if r = 15 then m - 1 else s.natReg r := fun r => by
    simp [s1, u1, advance, Function.update_apply, hm_eq, hcore.hOne]
  have hs1_rr : s1.realReg = s.realReg := rfl
  obtain ⟨s2, houter, hnr2, hrr2, _, hq2⟩ :=
    fillQueryOuter_spec isTour usePin hm hmn w oracle limit m s1
      (by rw [hs1_nr]; simp [hcore.hBaseAct])
      (by rw [hs1_nr]; simp [hcore.hOne])
      (by rw [hs1_nr]; simp [hcore.hLast])
      (by rw [hs1_nr]; simp)
      (by rw [hs1_rr, hcore.hrZero])
      (by rw [hs1_nr]; simp)
  have hnr_all : ∀ r, r ≠ 15 → r ≠ 14 → r ≠ 12 → r ≠ 13 → r ≠ 10 → r ≠ 11 →
      s2.natReg r = s.natReg r := fun r h1 h2 h3 h4 h5 h6 => by
    rw [hnr2 r h2 h3 h4 h5 h6, hs1_nr, if_neg h5, if_neg h1]
  have hrr_all : ∀ r, r ≠ 6 → r ≠ 7 → r ≠ 8 → r ≠ 9 →
      s2.realReg r = s.realReg r := fun r h1 h2 h3 h4 => by
    rw [hrr2 r h1 h2 h3 h4, hs1_rr]
  refine ⟨s2, (hpre.append houter).mono (by omega), ?_, hnr_all, hrr_all, ?_⟩
  · exact ⟨
      hnr_all 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore.hN,
      hnr_all 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore.hOne,
      hnr_all 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore.hZero,
      hnr_all 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore.hTwo,
      hnr_all 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore.hM0,
      hnr_all 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore.hLast,
      hnr_all 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore.hBaseAct,
      hnr_all 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore.hBaseOut,
      hrr_all 0 (by decide) (by decide) (by decide) (by decide) ▸ hcore.hrZero,
      hrr_all 1 (by decide) (by decide) (by decide) (by decide) ▸ hcore.hrOne,
      hrr_all 2 (by decide) (by decide) (by decide) (by decide) ▸ hcore.hrW,
      hrr_all 3 (by decide) (by decide) (by decide) (by decide) ▸ hcore.hrW1,
      fun ht => by
        rw [hnr_all _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact hcore.hTourLast ht⟩
  · intro i hi j hj
    rw [readArray_getD _ _ _ i hi, readArray_getD _ _ _ j hj]
    have hq := hq2 i (by rw [hs1_nr]; simp) hi j hj
    have ha : s1.natReg 8 = s.natReg 8 := by rw [hs1_nr]; simp
    have hb : s1.natReg 9 = s.natReg 9 := by rw [hs1_nr]; simp
    have hi' : s1.natReg (n + 30 + i) = s.natReg (n + 30 + i) := by
      rw [hs1_nr, if_neg (by omega), if_neg (by omega)]
    have hj' : s1.natReg (n + 30 + j) = s.natReg (n + 30 + j) := by
      rw [hs1_nr, if_neg (by omega), if_neg (by omega)]
    rwa [ha, hb, hs1_rr, hi', hj'] at hq

/-! #### Loop Invariant, Phase 3, Phase 4, Phase 5, Phase 6 -/

structure LoopInv (isTour : Bool) (n : ℕ) (w : ℕ → ℕ → ℝ) (W : ℝ) (s : Registers) : Prop where
  hcore : CoreInv isTour n W s
  hm1 : 1 ≤ s.natReg 7
  hsum : s.natReg 16 + s.natReg 7 = m0 isTour n
  hout1 : 1 ≤ s.natReg 16
  hrm : s.realReg 4 = (s.natReg 7 : ℝ)
  hnodup : (readArray s.natReg (n + 30) (s.natReg 7)).Nodup
  hlastA : (readArray s.natReg (2 * n + 30) (s.natReg 16)).getLast? = some (s.natReg 8)
  hperm : (readArray s.natReg (2 * n + 30) (s.natReg 16) ++
    readArray s.natReg (n + 30) (s.natReg 7)).Perm (List.range (m0 isTour n))
  hbmem : s.natReg 9 ∈ readArray s.natReg (n + 30) (s.natReg 7)
  hopt : ∃ tail : List ℕ,
    tail.Perm (readArray s.natReg (n + 30) (s.natReg 7)) ∧
    tail.getLast? = some (s.natReg 9) ∧
    ∀ p : List ℕ, p.Perm (List.range (m0 isTour n)) →
      pathCost (wCur isTour (undirected w) n)
        (readArray s.natReg (2 * n + 30) (s.natReg 16) ++ tail) ≤
      pathCost (wCur isTour (undirected w) n) p

def phase3 (isTour : Bool) : List Instruction :=
  appendProg (fillQuery isTour false)
    (appendProg
      [ .ask 7 17 18,
        .nplus 14 5 17,
        .nload 8 14,
        .nplus 14 5 18,
        .nload 9 14,
        .nplus 14 6 16,
        .nstore 14 8,
        .nplus 16 16 1 ]
      (deleteAt 17))

lemma phase3_spec (isTour : Bool) {n limit : ℕ} (hn : 3 ≤ n) (hlim : n ≤ limit)
    {W : ℝ} {w : ℕ → ℕ → ℝ} {oracle : EdgeOracle} (horacle : validEndpoints oracle)
    {s : Registers}
    (hcore : CoreInv isTour n W s)
    (hm_eq : s.natReg 7 = m0 isTour n)
    (hrm_eq : s.realReg 4 = (m0 isTour n : ℝ))
    (hout_eq : s.natReg 16 = 0)
    (hact_eq : readArray s.natReg (n + 30) (m0 isTour n) = List.range (m0 isTour n)) :
    ∃ s', Halts (phase3 isTour) w oracle limit (n * (n * 27 + 20) + n * 7 + 30) s s' ∧
      LoopInv isTour n w W s' := by
  set M0 := m0 isTour n
  have hM0_ge2 : 2 ≤ M0 := by cases isTour <;> simp [M0, m0] <;> omega
  have hM0_le : M0 ≤ n := by cases isTour <;> simp [M0, m0]
  obtain ⟨s1, hfill, hcore1, hnr1, hrr1, hq1⟩ :=
    fillQuery_spec isTour false (by omega) hM0_le w oracle limit hcore hm_eq
  have hs1_rM : s1.natReg 7 = M0 := by
    rw [hnr1 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hm_eq]
  have hs1_rOut : s1.natReg 16 = 0 := by
    rw [hnr1 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hout_eq]
  have hs1_rrRM : s1.realReg 4 = (M0 : ℝ) := by
    rw [hrr1 4 (by decide) (by decide) (by decide) (by decide), hrm_eq]
  have hs1_act : readArray s1.natReg (n + 30) M0 = List.range M0 := by
    rw [← hact_eq]
    apply readArray_congr
    intro i _
    exact hnr1 (n + 30 + i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hmin_eq : min limit (s1.natReg 7) = M0 := by rw [hs1_rM]; omega
  set qf : ℕ → ℕ → ℝ := fun i j => s1.query (i, j)
  have hqf : ∀ i < (List.range M0).length, ∀ j < (List.range M0).length,
      qf i j = wCur isTour (undirected w) n ((List.range M0).getD i 0) ((List.range M0).getD j 0) := by
    intro i hi j hj
    rw [List.length_range] at hi hj
    have h := hq1 i hi j hj
    simpa [qf, queryFn, hact_eq] using h
  obtain ⟨h1lt, h2lt, hne, r, hrmin, hrstart, hrfinish⟩ :=
    oracle_step_route horacle List.nodup_range (by simp [hM0_ge2])
      (wCur_symm isTour (undirected_symm w) n) hqf
  rw [List.length_range] at h1lt h2lt hne hrstart hrfinish
  set ans := oracle M0 qf
  have hgetD_range : ∀ k < M0, (List.range M0).getD k 0 = k := fun k hk => by
    simp [List.getD_eq_getElem?_getD, hk]
  rw [hgetD_range ans.1 h1lt] at hrstart
  rw [hgetD_range ans.2 h2lt] at hrfinish
  have hs1_act_el : ∀ k < M0, s1.natReg (n + 30 + k) = k := fun k hk => by
    have := readArray_getD s1.natReg (n + 30) M0 k hk
    rw [hs1_act, hgetD_range k hk] at this
    exact this.symm
  -- Middle 8-instruction straight-line block
  set c1 := advance (.ask 7 17 18) s1 w oracle limit
  set c2 := advance (.nplus 14 5 17) c1 w oracle limit
  set c3 := advance (.nload 8 14) c2 w oracle limit
  set c4 := advance (.nplus 14 5 18) c3 w oracle limit
  set c5 := advance (.nload 9 14) c4 w oracle limit
  set c6 := advance (.nplus 14 6 16) c5 w oracle limit
  set c7 := advance (.nstore 14 8) c6 w oracle limit
  set s2 := advance (.nplus 16 16 1) c7 w oracle limit
  have hmid : Halts
      [ .ask 7 17 18, .nplus 14 5 17, .nload 8 14,
        .nplus 14 5 18, .nload 9 14, .nplus 14 6 16,
        .nstore 14 8, .nplus 16 16 1 ] w oracle limit 8 s1 s2 :=
    Halts.of_straight _ (by decide) s1 w oracle limit
  have hc1 : ∀ k, c1.natReg k = if k = 18 then ans.2 else if k = 17 then ans.1 else s1.natReg k :=
    fun k => by simp [c1, advance, Function.update_apply, hmin_eq, ans, qf]
  have hc2 : ∀ k, c2.natReg k = if k = 14 then n + 30 + ans.1 else c1.natReg k := fun k => by
    simp [c2, advance, Function.update_apply, hc1, hcore1.hBaseAct]
  have hc3 : ∀ k, c3.natReg k = if k = 8 then ans.1 else c2.natReg k := fun k => by
    have ha : c2.natReg 14 = n + 30 + ans.1 := by rw [hc2]; simp
    have hv : c2.natReg (n + 30 + ans.1) = ans.1 := by
      rw [hc2, if_neg (by omega), hc1, if_neg (by omega), if_neg (by omega), hs1_act_el ans.1 h1lt]
    simp [c3, advance, Function.update_apply, ha, hv]
  have hc4 : ∀ k, c4.natReg k = if k = 14 then n + 30 + ans.2 else c3.natReg k := fun k => by
    have hba : c3.natReg 5 = n + 30 := by
      rw [hc3, if_neg (by decide), hc2, if_neg (by decide), hc1]; simp [hcore1.hBaseAct]
    have hb : c3.natReg 18 = ans.2 := by
      rw [hc3, if_neg (by decide), hc2, if_neg (by decide), hc1]; simp
    simp [c4, advance, Function.update_apply, hba, hb]
  have hc5 : ∀ k, c5.natReg k = if k = 9 then ans.2 else c4.natReg k := fun k => by
    have ha : c4.natReg 14 = n + 30 + ans.2 := by rw [hc4]; simp
    have hv : c4.natReg (n + 30 + ans.2) = ans.2 := by
      rw [hc4, if_neg (by omega), hc3, if_neg (by omega), hc2, if_neg (by omega),
        hc1, if_neg (by omega), if_neg (by omega), hs1_act_el ans.2 h2lt]
    simp [c5, advance, Function.update_apply, ha, hv]
  have hc6 : ∀ k, c6.natReg k = if k = 14 then 2 * n + 30 else c5.natReg k := fun k => by
    have hbo : c5.natReg 6 = 2 * n + 30 := by
      rw [hc5, if_neg (by decide), hc4, if_neg (by decide), hc3, if_neg (by decide),
        hc2, if_neg (by decide), hc1]; simp [hcore1.hBaseOut]
    have ho : c5.natReg 16 = 0 := by
      rw [hc5, if_neg (by decide), hc4, if_neg (by decide), hc3, if_neg (by decide),
        hc2, if_neg (by decide), hc1]; simp [hs1_rOut]
    simp [c6, advance, Function.update_apply, hbo, ho]
  have hc7 : ∀ k, c7.natReg k = if k = 2 * n + 30 then ans.1 else c6.natReg k := fun k => by
    have ha : c6.natReg 14 = 2 * n + 30 := by rw [hc6]; simp
    have hv : c6.natReg 8 = ans.1 := by
      rw [hc6, if_neg (by decide), hc5, if_neg (by decide), hc4, if_neg (by decide), hc3]; simp
    simp [c7, advance, Function.update_apply, ha, hv]
  have hs2_nr : ∀ k, s2.natReg k = if k = 16 then 1 else c7.natReg k := fun k => by
    have ho : c7.natReg 16 = 0 := by
      rw [hc7, if_neg (by omega), hc6, if_neg (by decide), hc5, if_neg (by decide),
        hc4, if_neg (by decide), hc3, if_neg (by decide), hc2, if_neg (by decide), hc1]
      simp [hs1_rOut]
    have h1 : c7.natReg 1 = 1 := by
      rw [hc7, if_neg (by omega), hc6, if_neg (by decide), hc5, if_neg (by decide),
        hc4, if_neg (by decide), hc3, if_neg (by decide), hc2, if_neg (by decide), hc1]
      simp [hcore1.hOne]
    simp [s2, advance, Function.update_apply, ho, h1]
  have hs2_pres : ∀ k, k ≠ 16 → k ≠ 2 * n + 30 → k ≠ 14 → k ≠ 9 → k ≠ 8 →
      k ≠ 18 → k ≠ 17 → s2.natReg k = s1.natReg k := fun k h1 h2 h3 h4 h5 h6 h7 => by
    rw [hs2_nr, if_neg h1, hc7, if_neg h2, hc6, if_neg h3, hc5, if_neg h4, hc4, if_neg h3,
      hc3, if_neg h5, hc2, if_neg h3, hc1, if_neg h6, if_neg h7]
  have hs2_rr : s2.realReg = s1.realReg := rfl
  have hcore2 : CoreInv isTour n W s2 := ⟨
    hs2_pres 0 (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore1.hN,
    hs2_pres 1 (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore1.hOne,
    hs2_pres 2 (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore1.hZero,
    hs2_pres 21 (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore1.hTwo,
    hs2_pres 3 (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore1.hM0,
    hs2_pres 4 (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore1.hLast,
    hs2_pres 5 (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore1.hBaseAct,
    hs2_pres 6 (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore1.hBaseOut,
    hcore1.hrZero, hcore1.hrOne, hcore1.hrW, hcore1.hrW1,
    fun ht => by
      rw [hs2_pres _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hcore1.hTourLast ht⟩
  have hs2_rM : s2.natReg 7 = M0 := by
    rw [hs2_pres 7 (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide), hs1_rM]
  have hs2_rA : s2.natReg 8 = ans.1 := by
    rw [hs2_nr, if_neg (by decide), hc7, if_neg (by omega), hc6, if_neg (by decide),
      hc5, if_neg (by decide), hc4, if_neg (by decide), hc3]; simp
  have hs2_rB : s2.natReg 9 = ans.2 := by
    rw [hs2_nr, if_neg (by decide), hc7, if_neg (by omega), hc6, if_neg (by decide), hc5]; simp
  have hs2_rAnsA : s2.natReg 17 = ans.1 := by
    rw [hs2_nr, if_neg (by decide), hc7, if_neg (by omega), hc6, if_neg (by decide),
      hc5, if_neg (by decide), hc4, if_neg (by decide), hc3, if_neg (by decide),
      hc2, if_neg (by decide), hc1]; simp
  have hs2_out0 : s2.natReg (2 * n + 30) = ans.1 := by
    rw [hs2_nr, if_neg (by omega), hc7]; simp
  have hs2_act : readArray s2.natReg (n + 30) M0 = List.range M0 := by
    rw [← hs1_act]
    apply readArray_congr
    intro i hi
    exact hs2_pres (n + 30 + i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  -- Delete 17 from active
  obtain ⟨s3, hdel, hcore3, _, hs3_rM, hs3_rrRM, hs3_rA, hs3_rB, hs3_rOut, hs3_outpres, hs3_act⟩ :=
    deleteAt_spec 17 (by decide) hcore2 hs2_rM (by rw [hs2_rr, hs1_rrRM]) hM0_ge2 hM0_le
      (by rw [hs2_rAnsA]; exact h1lt)
  rw [hs2_rA] at hs3_rA
  rw [hs2_rB] at hs3_rB
  rw [hs2_nr] at hs3_rOut; simp only [↓reduceIte] at hs3_rOut
  rw [hs2_act, hs2_rAnsA] at hs3_act
  have hs3_pref : readArray s3.natReg (2 * n + 30) 1 = [ans.1] := by
    simp only [readArray, List.range_one, List.map_singleton, Nat.add_zero]
    rw [hs3_outpres 0 (by omega), Nat.add_zero, hs2_out0]
  -- Prove LoopInv for s3
  have herase_perm : (ans.1 :: (List.range M0).eraseIdx ans.1).Perm (List.range M0) := by
    have hlt : ans.1 < (List.range M0).length := by simp [h1lt]
    have hget : (List.range M0)[ans.1] = ans.1 := by simp
    have h := perm_cons_eraseIdx hlt
    rwa [hget] at h
  have hnodup3 : ((List.range M0).eraseIdx ans.1).Nodup :=
    (List.nodup_cons.mp (herase_perm.nodup_iff.mpr List.nodup_range)).2
  have hbmem3 : ans.2 ∈ (List.range M0).eraseIdx ans.1 := by
    have hmem : ans.2 ∈ ans.1 :: (List.range M0).eraseIdx ans.1 :=
      herase_perm.symm.subset (List.mem_range.mpr h2lt)
    rcases List.mem_cons.mp hmem with heq | hmem'
    · exact absurd heq.symm hne
    · exact hmem'
  refine ⟨s3, (hfill.append (hmid.append hdel)).mono (by nlinarith), ?_⟩
  refine ⟨hcore3, by omega, by omega, by omega, by rw [hs3_rrRM, hs3_rM],
    by rw [hs3_rM, hs3_act]; exact hnodup3,
    by rw [hs3_rOut, hs3_pref, hs3_rA]; rfl,
    by rw [hs3_rOut, hs3_pref, hs3_rM, hs3_act]; simpa using herase_perm,
    by rw [hs3_rB, hs3_rM, hs3_act]; exact hbmem3, ?_⟩
  -- Optimality witness: tail = r.middle ++ [r.finish]
  refine ⟨r.middle ++ [r.finish], ?_, ?_, ?_⟩
  · have hrp : (ans.1 :: (r.middle ++ [r.finish])).Perm (ans.1 :: (List.range M0).eraseIdx ans.1) := by
      have h1 : r.vertices = ans.1 :: (r.middle ++ [r.finish]) := by
        simp [Route.vertices, hrstart]
      rw [← h1]
      exact hrmin.1.trans herase_perm.symm
    rw [hs3_rM, hs3_act]
    exact (List.perm_cons ans.1).mp hrp
  · rw [hs3_rB, ← hrfinish]
    simp
  · intro p hp
    rw [hs3_rOut, hs3_pref]
    have h1 : [ans.1] ++ (r.middle ++ [r.finish]) = r.vertices := by
      simp [Route.vertices, hrstart]
    rw [h1, pathCost_route]
    have hplen : 2 ≤ p.length := by rw [hp.length_eq, List.length_range]; exact hM0_ge2
    obtain ⟨q, hqverts, _, _⟩ := list_eq_route_vertices hplen
    rw [← hqverts, pathCost_route]
    exact hrmin.2 q (hqverts ▸ hp)

def phase4Body (isTour : Bool) : List Instruction :=
  appendProg
    [ .rconst 7 6,
      .rtimes 7 7 4,
      .rplus 7 7 1,
      .rtimes 5 7 3 ]
    (appendProg (fillQuery isTour true)
      (appendProg
        [ .ask 7 17 18,
          .nplus 14 5 17,
          .nload 12 14 ]
        (appendProg
          (ifLeN 12 9
            (ifLeN 9 12 [.nplus 19 18 2] [.nplus 19 17 2])
            [.nplus 19 17 2])
          (appendProg
            [ .nplus 14 5 19,
              .nload 8 14,
              .nplus 14 6 16,
              .nstore 14 8,
              .nplus 16 16 1 ]
            (deleteAt 19)))))

def phase4 (isTour : Bool) : List Instruction :=
  whileLeN 21 7 (phase4Body isTour)

lemma phase4Body_spec (isTour : Bool) (hstep : endpointStep) {n limit : ℕ}
    (hn : 3 ≤ n) (hlim : n ≤ limit)
    {W : ℝ} (hW0 : 0 ≤ W)
    {w : ℕ → ℕ → ℝ} (hWb : ∀ x y : ℕ, |wCur isTour (undirected w) n x y| ≤ W)
    {oracle : EdgeOracle} (horacle : validEndpoints oracle)
    {s : Registers} (hinv : LoopInv isTour n w W s) (hm2 : 2 ≤ s.natReg 7) :
    ∃ s', Halts (phase4Body isTour) w oracle limit (n * (n * 27 + 20) + n * 7 + 40) s s' ∧
      LoopInv isTour n w W s' ∧
      s'.natReg 7 = s.natReg 7 - 1 := by
  set M0 := m0 isTour n
  set m := s.natReg 7
  set outIdx := s.natReg 16
  set a := s.natReg 8
  set b := s.natReg 9
  set active := readArray s.natReg (n + 30) m
  set pref := readArray s.natReg (2 * n + 30) outIdx
  have hM0_le : M0 ≤ n := by cases isTour <;> simp [M0, m0]
  have hm_le : m ≤ n := by have := hinv.hsum; omega
  have hout_lt : outIdx < M0 - 1 := by have := hinv.hsum; omega
  -- Step 1: compute M
  set a1 := advance (.rconst 7 6) s w oracle limit
  set a2 := advance (.rtimes 7 7 4) a1 w oracle limit
  set a3 := advance (.rplus 7 7 1) a2 w oracle limit
  set s1 := advance (.rtimes 5 7 3) a3 w oracle limit
  have h1 : Halts [.rconst 7 6, .rtimes 7 7 4, .rplus 7 7 1,
      .rtimes 5 7 3] w oracle limit 4 s s1 :=
    Halts.of_straight _ (by decide) s w oracle limit
  set Mval : ℝ := (6 * (m : ℝ) + 1) * (W + 1)
  have hs1_nr : s1.natReg = s.natReg := rfl
  have hs1_rr : ∀ r, s1.realReg r =
      if r = 5 then Mval else if r = 7 then 6 * (m : ℝ) + 1 else s.realReg r := fun r => by
    simp [s1, a3, a2, a1, advance, Function.update_apply, hinv.hrm, hinv.hcore.hrOne,
      hinv.hcore.hrW1, Mval, m]
  have hcore1 : CoreInv isTour n W s1 := ⟨
    hinv.hcore.hN, hinv.hcore.hOne, hinv.hcore.hZero, hinv.hcore.hTwo,
    hinv.hcore.hM0, hinv.hcore.hLast, hinv.hcore.hBaseAct, hinv.hcore.hBaseOut,
    by rw [hs1_rr]; simp [hinv.hcore.hrZero],
    by rw [hs1_rr]; simp [hinv.hcore.hrOne],
    by rw [hs1_rr]; simp [hinv.hcore.hrW],
    by rw [hs1_rr]; simp [hinv.hcore.hrW1],
    hinv.hcore.hTourLast⟩
  -- Step 2: fillQuery isTour true
  obtain ⟨s2, hfill, hcore2, hnr2, hrr2, hq2⟩ :=
    fillQuery_spec isTour true (by omega) hm_le w oracle limit hcore1 (by rw [hs1_nr])
  have hs2_rM : s2.natReg 7 = m := by
    rw [hnr2 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs1_nr]
  have hs2_rA : s2.natReg 8 = a := by
    rw [hnr2 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs1_nr]
  have hs2_rB : s2.natReg 9 = b := by
    rw [hnr2 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs1_nr]
  have hs2_rOut : s2.natReg 16 = outIdx := by
    rw [hnr2 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs1_nr]
  have hs2_rrRM : s2.realReg 4 = (m : ℝ) := by
    rw [hrr2 4 (by decide) (by decide) (by decide) (by decide), hs1_rr]; simp [hinv.hrm, m]
  have hs2_act_el : ∀ k < m, s2.natReg (n + 30 + k) = active.getD k 0 := fun k hk => by
    rw [hnr2 (n + 30 + k) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hs1_nr, readArray_getD _ _ _ k hk]
  have hmin_eq : min limit (s2.natReg 7) = m := by rw [hs2_rM]; omega
  -- Apply oracle route and endpointStep
  set wc := wCur isTour (undirected w) n
  have hwc_sym : ∀ x y, wc x y = wc y x := wCur_symm isTour (undirected_symm w) n
  set g := shifted wc (pin wc a b Mval)
  have hg_sym : ∀ x y, g x y = g y x := shifted_symm hwc_sym _
  set qf : ℕ → ℕ → ℝ := fun i j => s2.query (i, j)
  have hqf : ∀ i < active.length, ∀ j < active.length,
      qf i j = g (active.getD i 0) (active.getD j 0) := by
    intro i hi j hj
    rw [readArray_length] at hi hj
    have h := hq2 i hi j hj
    have hs1M : s1.realReg 5 = Mval := by rw [hs1_rr]; simp
    simpa [qf, queryFn, g, wc, hs1_nr, hs1M, active] using h
  obtain ⟨h1lt, h2lt, hne, r, hrmin, hrstart, hrfinish⟩ :=
    oracle_step_route horacle hinv.hnodup (by rw [readArray_length]; exact hm2) hg_sym hqf
  rw [readArray_length] at h1lt h2lt hne hrstart hrfinish
  set ans := oracle m qf
  -- Construct q0 from hinv.hopt
  obtain ⟨tail, htail_perm, htail_last, htail_opt⟩ := hinv.hopt
  have htail_len : 2 ≤ tail.length := by
    rw [htail_perm.length_eq, readArray_length]; exact hm2
  obtain ⟨q0, hq0_verts, _, hq0_last⟩ := list_eq_route_vertices htail_len
  have hq0_fin : q0.finish = b := by
    rw [htail_last] at hq0_last
    exact (Option.some.inj hq0_last).symm
  have hq0_ends : q0.endsAt b := Or.inr hq0_fin
  have hrmin' : minimumOn active
      (fun q => q.cost (shifted wc (pin wc a b ((6 * (active.length : ℝ) + 1) * (W + 1))))) r := by
    simpa [g, Mval, active] using hrmin
  obtain ⟨hrends, hrcomp⟩ := hstep active wc a b W hinv.hnodup hW0 hWb q0
    (hq0_verts ▸ htail_perm) hq0_ends r hrmin'
  -- Step 3: ask + load active[ans.1]
  set b1 := advance (.ask 7 17 18) s2 w oracle limit
  set b2 := advance (.nplus 14 5 17) b1 w oracle limit
  set s3 := advance (.nload 12 14) b2 w oracle limit
  have h3 : Halts [.ask 7 17 18, .nplus 14 5 17, .nload 12 14]
      w oracle limit 3 s2 s3 :=
    Halts.of_straight _ (by decide) s2 w oracle limit
  have hb1 : ∀ k, b1.natReg k = if k = 18 then ans.2 else if k = 17 then ans.1 else s2.natReg k :=
    fun k => by simp [b1, advance, Function.update_apply, hmin_eq, ans, qf]
  have hb2 : ∀ k, b2.natReg k = if k = 14 then n + 30 + ans.1 else b1.natReg k := fun k => by
    simp [b2, advance, Function.update_apply, hb1, hcore2.hBaseAct]
  have hs3_nr : ∀ k, s3.natReg k =
      if k = 12 then active.getD ans.1 0 else b2.natReg k := fun k => by
    have ha : b2.natReg 14 = n + 30 + ans.1 := by rw [hb2]; simp
    have hv : b2.natReg (n + 30 + ans.1) = active.getD ans.1 0 := by
      rw [hb2, if_neg (by omega), hb1, if_neg (by omega), if_neg (by omega), hs2_act_el ans.1 h1lt]
    simp [s3, advance, Function.update_apply, ha, hv]
  have hs3_pres : ∀ k, k ≠ 12 → k ≠ 14 → k ≠ 18 → k ≠ 17 →
      s3.natReg k = s2.natReg k := fun k h1' h2' h3' h4' => by
    rw [hs3_nr, if_neg h1', hb2, if_neg h2', hb1, if_neg h3', if_neg h4']
  have hs3_rr : s3.realReg = s2.realReg := rfl
  -- Step 4: branch on whether active[ans.1] = b
  set nextIdx := if active.getD ans.1 0 = b then ans.2 else ans.1
  have hstep4 : ∃ s4,
      Halts (ifLeN 12 9
        (ifLeN 9 12 [.nplus 19 18 2] [.nplus 19 17 2])
        [.nplus 19 17 2]) w oracle limit 5 s3 s4 ∧
      (∀ k, s4.natReg k = if k = 19 then nextIdx else s3.natReg k) ∧
      s4.realReg = s2.realReg := by
    have hs3_rU : s3.natReg 12 = active.getD ans.1 0 := by rw [hs3_nr]; simp
    have hs3_rB : s3.natReg 9 = b := by
      rw [hs3_pres 9 (by decide) (by decide) (by decide) (by decide), hs2_rB]
    have hs3_rZero : s3.natReg 2 = 0 := by
      rw [hs3_pres 2 (by decide) (by decide) (by decide) (by decide), hcore2.hZero]
    have hs3_rAnsA : s3.natReg 17 = ans.1 := by
      rw [hs3_nr, if_neg (by decide), hb2, if_neg (by decide), hb1]; simp
    have hs3_rAnsB : s3.natReg 18 = ans.2 := by
      rw [hs3_nr, if_neg (by decide), hb2, if_neg (by decide), hb1]; simp
    by_cases heq : active.getD ans.1 0 = b
    · have hle1 : s3.natReg 12 ≤ s3.natReg 9 := by rw [hs3_rU, hs3_rB, heq]
      have hle2 : s3.natReg 9 ≤ s3.natReg 12 := by rw [hs3_rU, hs3_rB, heq]
      set s4 := advance (.nplus 19 18 2) s3 w oracle limit
      have hB := Halts.of_straight [.nplus 19 18 2] (by decide) s3 w oracle limit
      have hbr : Halts (ifLeN 12 9
          (ifLeN 9 12 [.nplus 19 18 2] [.nplus 19 17 2])
          [.nplus 19 17 2]) w oracle limit 5 s3 s4 :=
        (Halts.ifLeN_true hle1 (Halts.ifLeN_true hle2 hB)).mono (by simp)
      refine ⟨s4, hbr, fun k => ?_, hs3_rr⟩
      simp only [s4, advance, Function.update_apply, hs3_rAnsB, hs3_rZero, Nat.add_zero, nextIdx,
        if_pos heq]
    · set s4 := advance (.nplus 19 17 2) s3 w oracle limit
      have hbr : Halts (ifLeN 12 9
          (ifLeN 9 12 [.nplus 19 18 2] [.nplus 19 17 2])
          [.nplus 19 17 2]) w oracle limit 5 s3 s4 := by
        have hA := Halts.of_straight [.nplus 19 17 2] (by decide) s3 w oracle limit
        by_cases hle1 : s3.natReg 12 ≤ s3.natReg 9
        · have hnot2 : ¬ (s3.natReg 9 ≤ s3.natReg 12) := by rw [hs3_rU, hs3_rB] at hle1 ⊢; omega
          exact (Halts.ifLeN_true hle1 (Halts.ifLeN_false hnot2 hA)).mono (by simp)
        · exact (Halts.ifLeN_false hle1 hA).mono (by simp)
      refine ⟨s4, hbr, fun k => ?_, hs3_rr⟩
      simp only [s4, advance, Function.update_apply, hs3_rAnsA, hs3_rZero, Nat.add_zero, nextIdx,
        if_neg heq]
  obtain ⟨s4, h4, hs4_nr, hs4_rr⟩ := hstep4
  have hnext_lt : nextIdx < m := by simp only [nextIdx]; split_ifs <;> assumption
  set a_next := active.getD nextIdx 0
  have ha_next_ne_b : a_next ≠ b := by
    have hnodup_getD : ∀ i j, i < m → j < m → i ≠ j → active.getD i 0 ≠ active.getD j 0 := by
      intro i j hi hj hij heq
      have hi' : i < active.length := by simpa [active] using hi
      have hj' : j < active.length := by simpa [active] using hj
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
        List.getElem?_eq_getElem hj', Option.getD_some] at heq
      exact hij ((List.Nodup.getElem_inj_iff hinv.hnodup).mp heq)
    by_cases h1b : active.getD ans.1 0 = b
    · simp only [a_next, nextIdx, h1b, ↓reduceIte]
      rw [← h1b]
      exact hnodup_getD ans.2 ans.1 h2lt h1lt hne.symm
    · simp only [a_next, nextIdx, h1b, ↓reduceIte]
      exact h1b
  -- Step 5: load 8 := active[nextIdx], store outArr[outIdx] := 8, outIdx++
  set d1 := advance (.nplus 14 5 19) s4 w oracle limit
  set d2 := advance (.nload 8 14) d1 w oracle limit
  set d3 := advance (.nplus 14 6 16) d2 w oracle limit
  set d4 := advance (.nstore 14 8) d3 w oracle limit
  set s5 := advance (.nplus 16 16 1) d4 w oracle limit
  have h5 : Halts [.nplus 14 5 19, .nload 8 14,
      .nplus 14 6 16, .nstore 14 8, .nplus 16 16 1]
      w oracle limit 5 s4 s5 :=
    Halts.of_straight _ (by decide) s4 w oracle limit
  have hs4_pres : ∀ k, k ≠ 19 → k ≠ 12 → k ≠ 14 → k ≠ 18 → k ≠ 17 →
      s4.natReg k = s2.natReg k := fun k h1' h2' h3' h4' h5' => by
    rw [hs4_nr, if_neg h1', hs3_pres k h2' h3' h4' h5']
  have hd1 : ∀ k, d1.natReg k = if k = 14 then n + 30 + nextIdx else s4.natReg k := fun k => by
    have hba : s4.natReg 5 = n + 30 := by
      rw [hs4_pres 5 (by decide) (by decide) (by decide) (by decide) (by decide), hcore2.hBaseAct]
    have hnx : s4.natReg 19 = nextIdx := by rw [hs4_nr]; simp
    simp [d1, advance, Function.update_apply, hba, hnx]
  have hd2 : ∀ k, d2.natReg k = if k = 8 then a_next else d1.natReg k := fun k => by
    have ha : d1.natReg 14 = n + 30 + nextIdx := by rw [hd1]; simp
    have hv : d1.natReg (n + 30 + nextIdx) = a_next := by
      rw [hd1, if_neg (by omega),
        hs4_pres _ (by omega) (by omega) (by omega) (by omega) (by omega),
        hs2_act_el nextIdx hnext_lt]
    simp [d2, advance, Function.update_apply, ha, hv]
  have hd3 : ∀ k, d3.natReg k = if k = 14 then 2 * n + 30 + outIdx else d2.natReg k := fun k => by
    have hbo : d2.natReg 6 = 2 * n + 30 := by
      rw [hd2, if_neg (by decide), hd1, if_neg (by decide),
        hs4_pres 6 (by decide) (by decide) (by decide) (by decide) (by decide), hcore2.hBaseOut]
    have ho : d2.natReg 16 = outIdx := by
      rw [hd2, if_neg (by decide), hd1, if_neg (by decide),
        hs4_pres 16 (by decide) (by decide) (by decide) (by decide) (by decide), hs2_rOut]
    simp [d3, advance, Function.update_apply, hbo, ho]
  have hd4 : ∀ k, d4.natReg k = if k = 2 * n + 30 + outIdx then a_next else d3.natReg k := fun k => by
    have ha : d3.natReg 14 = 2 * n + 30 + outIdx := by rw [hd3]; simp
    have hv : d3.natReg 8 = a_next := by rw [hd3, if_neg (by decide), hd2]; simp
    simp [d4, advance, Function.update_apply, ha, hv]
  have hs5_nr : ∀ k, s5.natReg k = if k = 16 then outIdx + 1 else d4.natReg k := fun k => by
    have ho : d4.natReg 16 = outIdx := by
      rw [hd4, if_neg (by omega), hd3, if_neg (by decide), hd2, if_neg (by decide),
        hd1, if_neg (by decide),
        hs4_pres 16 (by decide) (by decide) (by decide) (by decide) (by decide), hs2_rOut]
    have h1' : d4.natReg 1 = 1 := by
      rw [hd4, if_neg (by omega), hd3, if_neg (by decide), hd2, if_neg (by decide),
        hd1, if_neg (by decide),
        hs4_pres 1 (by decide) (by decide) (by decide) (by decide) (by decide), hcore2.hOne]
    simp [s5, advance, Function.update_apply, ho, h1']
  have hs5_rr : s5.realReg = s2.realReg := hs4_rr
  have hs5_pres : ∀ k, k ≠ 16 → k ≠ 2 * n + 30 + outIdx → k ≠ 14 → k ≠ 8 →
      k ≠ 19 → k ≠ 12 → k ≠ 18 → k ≠ 17 →
      s5.natReg k = s2.natReg k := fun k h1' h2' h3' h4' h5' h6' h7' h8' => by
    rw [hs5_nr, if_neg h1', hd4, if_neg h2', hd3, if_neg h3', hd2, if_neg h4',
      hd1, if_neg h3', hs4_pres k h5' h6' h3' h7' h8']
  have hcore5 : CoreInv isTour n W s5 := ⟨
    hs5_pres 0 (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore2.hN,
    hs5_pres 1 (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore2.hOne,
    hs5_pres 2 (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore2.hZero,
    hs5_pres 21 (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore2.hTwo,
    hs5_pres 3 (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore2.hM0,
    hs5_pres 4 (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore2.hLast,
    hs5_pres 5 (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore2.hBaseAct,
    hs5_pres 6 (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hcore2.hBaseOut,
    by rw [hs5_rr]; exact hcore2.hrZero,
    by rw [hs5_rr]; exact hcore2.hrOne,
    by rw [hs5_rr]; exact hcore2.hrW,
    by rw [hs5_rr]; exact hcore2.hrW1,
    fun ht => by
      have hne_last : 2 * n + 30 + (n - 1) ≠ 2 * n + 30 + outIdx := by
        simp only [M0, m0, ht, ↓reduceIte] at hout_lt; omega
      rw [hs5_pres _ (by omega) hne_last (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hcore2.hTourLast ht⟩
  have hs5_rM : s5.natReg 7 = m := by
    rw [hs5_pres 7 (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs2_rM]
  have hs5_rA : s5.natReg 8 = a_next := by
    rw [hs5_nr, if_neg (by decide), hd4, if_neg (by omega), hd3, if_neg (by decide), hd2]; simp
  have hs5_rB : s5.natReg 9 = b := by
    rw [hs5_pres 9 (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs2_rB]
  have hs5_rNext : s5.natReg 19 = nextIdx := by
    rw [hs5_nr, if_neg (by decide), hd4, if_neg (by omega), hd3, if_neg (by decide),
      hd2, if_neg (by decide), hd1, if_neg (by decide), hs4_nr]; simp
  have hs5_act : readArray s5.natReg (n + 30) m = active := by
    apply readArray_congr
    intro k hk
    rw [hs5_pres (n + 30 + k) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega), hs2_act_el k hk, readArray_getD _ _ _ k hk]
  -- Step 6: deleteAt 19
  obtain ⟨s6, hdel, hcore6, _, hs6_rM, hs6_rrRM, hs6_rA, hs6_rB, hs6_rOut, hs6_outpres, hs6_act⟩ :=
    deleteAt_spec (w := w) (oracle := oracle) (limit := limit) 19 (by decide)
      hcore5 hs5_rM (by rw [hs5_rr, hs2_rrRM]) hm2 hm_le
      (by rw [hs5_rNext]; exact hnext_lt)
  rw [hs5_rA] at hs6_rA
  rw [hs5_rB] at hs6_rB
  rw [hs5_nr] at hs6_rOut; simp only [↓reduceIte] at hs6_rOut
  rw [hs5_act, hs5_rNext] at hs6_act
  have hs6_pref : readArray s6.natReg (2 * n + 30) (outIdx + 1) = pref ++ [a_next] := by
    rw [readArray_succ]
    congr 1
    · apply readArray_congr
      intro i hi
      rw [hs6_outpres i (by omega),
        hs5_pres _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hnr2 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hs1_nr]
    · rw [hs6_outpres outIdx (by omega), hs5_nr, if_neg (by omega), hd4]
      simp
  -- Orient r into r' with r'.start = a_next and r'.finish = b
  let r' : Route ℕ := if active.getD ans.1 0 = b then revRoute r else r
  have hr'_start : r'.start = a_next := by
    by_cases h1b : active.getD ans.1 0 = b
    · simp only [r', if_pos h1b, revRoute, hrfinish, a_next, nextIdx]
      rfl
    · simp only [r', if_neg h1b, hrstart, a_next, nextIdx]
      rfl
  have hr'_finish : r'.finish = b := by
    by_cases h1b : active.getD ans.1 0 = b
    · simp only [r', if_pos h1b, revRoute, hrstart]
      exact h1b
    · simp only [r', if_neg h1b]
      rcases hrends with hs | hf
      · exact absurd (hrstart.symm.trans hs) h1b
      · exact hf
  have hr'_perm : r'.vertices.Perm active := by
    by_cases h1b : active.getD ans.1 0 = b
    · simp only [r', if_pos h1b, revRoute_vertices]
      exact (List.reverse_perm _).trans hrmin.1
    · simp only [r', if_neg h1b]
      exact hrmin.1
  have hr'_comp : completion wc a r' ≤ completion wc a q0 := by
    have heq : completion wc a r' = completion wc a r := by
      by_cases h1b : active.getD ans.1 0 = b
      · simp only [r', if_pos h1b]
        exact completion_revRoute hwc_sym a r
      · simp only [r', if_neg h1b]
    rw [heq]
    exact hrcomp q0 (hq0_verts ▸ htail_perm) hq0_ends
  have herase_perm : (a_next :: active.eraseIdx nextIdx).Perm active := by
    have hlt : nextIdx < active.length := by simpa [active] using hnext_lt
    have hget : active[nextIdx] = a_next := by
      simp [a_next, List.getD_eq_getElem?_getD, hlt]
    have h := perm_cons_eraseIdx hlt
    rwa [hget] at h
  have hnodup6 : (active.eraseIdx nextIdx).Nodup :=
    (List.nodup_cons.mp (herase_perm.nodup_iff.mpr hinv.hnodup)).2
  have hbmem6 : b ∈ active.eraseIdx nextIdx := by
    have hmem : b ∈ a_next :: active.eraseIdx nextIdx := herase_perm.symm.subset hinv.hbmem
    rcases List.mem_cons.mp hmem with heq | hmem'
    · exact absurd heq.symm ha_next_ne_b
    · exact hmem'
  have hperm6 : ((pref ++ [a_next]) ++ active.eraseIdx nextIdx).Perm (List.range M0) := by
    rw [List.append_assoc, List.singleton_append]
    exact ((List.Perm.refl pref).append herase_perm).trans hinv.hperm
  have hstep_bd :
      4 + ((m * (m * 27 + 20) + 5) + (3 + (5 + (5 + (m * 7 + 10))))) ≤
      n * (n * 27 + 20) + n * 7 + 40 := by
    have hm_sq : m * (m * 27 + 20) ≤ n * (n * 27 + 20) := Nat.mul_le_mul hm_le (by omega)
    omega
  refine ⟨s6, (h1.append (hfill.append (h3.append (h4.append (h5.append hdel))))).mono hstep_bd,
    ?_, hs6_rM⟩
  refine ⟨hcore6, by omega, by have := hinv.hsum; omega, by omega, by rw [hs6_rrRM, hs6_rM],
    by rw [hs6_rM, hs6_act]; exact hnodup6,
    by rw [hs6_rOut, hs6_pref, hs6_rA]; simp,
    by rw [hs6_rOut, hs6_pref, hs6_rM, hs6_act]; exact hperm6,
    by rw [hs6_rB, hs6_rM, hs6_act]; exact hbmem6, ?_⟩
  -- Optimality witness: tail' = r'.middle ++ [b]
  refine ⟨r'.middle ++ [b], ?_, by rw [hs6_rB]; simp, ?_⟩
  · have h1' : (a_next :: (r'.middle ++ [b])).Perm (a_next :: active.eraseIdx nextIdx) := by
      have hv : r'.vertices = a_next :: (r'.middle ++ [b]) := by
        simp [Route.vertices, hr'_start, hr'_finish]
      rw [← hv]
      exact hr'_perm.trans herase_perm.symm
    rw [hs6_rM, hs6_act]
    exact (List.perm_cons a_next).mp h1'
  · intro p hp
    rw [hs6_rOut, hs6_pref, List.append_assoc, List.singleton_append]
    have hv' : a_next :: (r'.middle ++ [b]) = r'.vertices := by
      simp [Route.vertices, hr'_start, hr'_finish]
    have hcost_new : pathCost wc (pref ++ a_next :: (r'.middle ++ [b])) =
        pathCost wc pref + completion wc a r' - wc a b := by
      rw [pathCost_append_cons wc pref a a_next (r'.middle ++ [b]) hinv.hlastA, hv',
        pathCost_route]
      simp only [completion, hr'_start, hr'_finish]
      ring
    have hcost_old : pathCost wc (pref ++ tail) =
        pathCost wc pref + completion wc a q0 - wc a b := by
      rw [← hq0_verts]
      simp only [Route.vertices]
      rw [pathCost_append_cons wc pref a q0.start (q0.middle ++ [q0.finish]) hinv.hlastA]
      change pathCost wc pref + wc a q0.start + pathCost wc q0.vertices = _
      rw [pathCost_route]
      simp only [completion, hq0_fin]
      ring
    have hle_old := htail_opt p hp
    change pathCost wc (pref ++ a_next :: (r'.middle ++ [b])) ≤ pathCost wc p
    change pathCost wc (pref ++ tail) ≤ pathCost wc p at hle_old
    linarith

lemma phase4_spec (isTour : Bool) (hstep : endpointStep) {n limit : ℕ}
    (hn : 3 ≤ n) (hlim : n ≤ limit)
    {W : ℝ} (hW0 : 0 ≤ W)
    {w : ℕ → ℕ → ℝ} (hWb : ∀ x y : ℕ, |wCur isTour (undirected w) n x y| ≤ W)
    {oracle : EdgeOracle} (horacle : validEndpoints oracle) :
    ∀ (rem : ℕ) (s : Registers),
      LoopInv isTour n w W s →
      s.natReg 7 = rem + 1 →
      ∃ s', Halts (phase4 isTour) w oracle limit
          (rem * (n * (n * 27 + 20) + n * 7 + 42) + 1) s s' ∧
        LoopInv isTour n w W s' ∧
        s'.natReg 7 = 1 := by
  intro rem
  induction rem with
  | zero =>
    intro s hinv hm
    have hnot : ¬ (s.natReg 21 ≤ s.natReg 7) := by rw [hinv.hcore.hTwo, hm]; omega
    exact ⟨s, (Halts.whileLeN_done hnot).mono (by omega), hinv, hm⟩
  | succ rem ih =>
    intro s hinv hm
    have hle : s.natReg 21 ≤ s.natReg 7 := by rw [hinv.hcore.hTwo, hm]; omega
    obtain ⟨s1, hbody, hinv1, hm1⟩ := phase4Body_spec isTour hstep hn hlim hW0 hWb horacle hinv
      (by omega)
    obtain ⟨s2, hloop, hinv2, hm2⟩ := ih s1 hinv1 (by omega)
    refine ⟨s2, (Halts.whileLeN_step hle hbody hloop).mono (by ring_nf; omega), hinv2, hm2⟩

def phase5 : List Instruction :=
  [ .nplus 14 6 16,
    .nstore 14 9 ]

lemma phase5_spec {isTour : Bool} {n : ℕ} (hn : 3 ≤ n) {W : ℝ}
    {w : ℕ → ℕ → ℝ} {oracle : EdgeOracle} {limit : ℕ} {s : Registers}
    (hinv : LoopInv isTour n w W s) (hm1 : s.natReg 7 = 1) :
    ∃ s', Halts phase5 w oracle limit 2 s s' ∧
      s'.natReg 0 = n ∧
      s'.natReg 1 = 1 ∧
      s'.natReg 6 = 2 * n + 30 ∧
      admissiblePath (m0 isTour n) (wCur isTour (undirected w) n)
        (readArray s'.natReg (2 * n + 30) (m0 isTour n)) ∧
      (isTour = true → s'.natReg (2 * n + 30 + (n - 1)) = n - 1) := by
  set M0 := m0 isTour n
  have hM0_ge2 : 2 ≤ M0 := by cases isTour <;> simp [M0, m0] <;> omega
  have hout_eq : s.natReg 16 = M0 - 1 := by have := hinv.hsum; omega
  set t1 := advance (.nplus 14 6 16) s w oracle limit
  set s1 := advance (.nstore 14 9) t1 w oracle limit
  have h5 : Halts phase5 w oracle limit 2 s s1 := Halts.of_straight _ (by decide) s w oracle limit
  have ht1 : ∀ k, t1.natReg k = if k = 14 then 2 * n + 30 + (M0 - 1) else s.natReg k := fun k => by
    simp [t1, advance, Function.update_apply, hinv.hcore.hBaseOut, hout_eq]
  have hs1 : ∀ k, s1.natReg k = if k = 2 * n + 30 + (M0 - 1) then s.natReg 9 else t1.natReg k := fun k => by
    have ha : t1.natReg 14 = 2 * n + 30 + (M0 - 1) := by rw [ht1]; simp
    have hb : t1.natReg 9 = s.natReg 9 := by rw [ht1]; simp
    simp [s1, advance, Function.update_apply, ha, hb]
  -- Show readArray s.natReg (n + 30) 1 = [s.natReg 9]
  have hact_eq : readArray s.natReg (n + 30) 1 = [s.natReg 9] := by
    have hb := hinv.hbmem
    rw [hm1] at hb
    simp only [readArray, List.range_one, List.map_singleton, List.mem_singleton] at hb ⊢
    rw [hb]
  have hout_arr : readArray s1.natReg (2 * n + 30) M0 =
      readArray s.natReg (2 * n + 30) (M0 - 1) ++ [s.natReg 9] := by
    conv_lhs => rw [show M0 = (M0 - 1) + 1 by omega]
    rw [readArray_succ]
    congr 1
    · apply readArray_congr
      intro i hi
      rw [hs1, if_neg (by omega), ht1, if_neg (by omega)]
    · rw [hs1]; simp
  obtain ⟨tail, htail_perm, _, htail_opt⟩ := hinv.hopt
  rw [hm1, hact_eq] at htail_perm
  have htail_eq : tail = [s.natReg 9] := List.Perm.eq_singleton htail_perm
  have hperm_full : (readArray s1.natReg (2 * n + 30) M0).Perm (List.range M0) := by
    have hp := hinv.hperm
    rw [hout_eq, hm1, hact_eq] at hp
    rwa [hout_arr]
  refine ⟨s1, h5,
    by rw [hs1, if_neg (by omega), ht1, if_neg (by decide), hinv.hcore.hN],
    by rw [hs1, if_neg (by omega), ht1, if_neg (by decide), hinv.hcore.hOne],
    by rw [hs1, if_neg (by omega), ht1, if_neg (by decide), hinv.hcore.hBaseOut],
    ⟨hperm_full, ?_⟩, ?_⟩
  · intro p hp
    rw [hout_arr, ← htail_eq, ← hout_eq]
    exact htail_opt p hp
  · intro ht
    have hne : 2 * n + 30 + (n - 1) ≠ 2 * n + 30 + (M0 - 1) := by
      simp only [M0, m0, ht, ↓reduceIte]; omega
    rw [hs1, if_neg hne, ht1, if_neg (by omega)]
    exact hinv.hcore.hTourLast ht

/-! #### Phase 6: Final Output Copy -/

def phase6HighLoop : List Instruction :=
  whileLeN 10 15
    [ .nplus 14 6 10,
      .nload 13 14,
      .nstore 10 13,
      .nplus 10 10 1 ]

def setAddrs (js : List ℕ) : List Instruction :=
  js.flatMap (fun j => [.nset 15 j, .nplus j 6 15])

def loadSelf (k : ℕ) : List Instruction :=
  (List.range k).map (fun j => .nload j j)

def phase6 : List Instruction :=
  appendProg
    [ .nset 10 16,
      .nminus 15 0 1 ]
    (appendProg phase6HighLoop
      (appendProg (setAddrs [0, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])
        (appendProg
          [ .nset 15 15,
            .nplus 15 6 15,
            .nset 1 6,
            .nplus 6 6 1,
            .nset 1 5,
            .nminus 1 6 1 ]
          (loadSelf 16))))

lemma phase6HighLoop_spec {n : ℕ} (hn : 3 ≤ n) (w : ℕ → ℕ → ℝ) (oracle : EdgeOracle) (limit : ℕ) :
    ∀ (rem : ℕ) (s : Registers),
      s.natReg 6 = 2 * n + 30 →
      s.natReg 1 = 1 →
      s.natReg 15 = n - 1 →
      16 ≤ s.natReg 10 →
      s.natReg 10 + rem = max n 16 →
      ∃ s', Halts phase6HighLoop w oracle limit (rem * 6 + 1) s s' ∧
        (∀ r, r < 16 → r ≠ 14 → r ≠ 13 → r ≠ 10 → s'.natReg r = s.natReg r) ∧
        (∀ r, 2 * n + 30 ≤ r → s'.natReg r = s.natReg r) ∧
        (∀ j, 16 ≤ j → j < s.natReg 10 → s'.natReg j = s.natReg j) ∧
        (∀ j, s.natReg 10 ≤ j → j < n → s'.natReg j = s.natReg (2 * n + 30 + j)) := by
  intro rem
  induction rem with
  | zero =>
    intro s hBO hOne hTmp hI16 hI
    have hnot : ¬ (s.natReg 10 ≤ s.natReg 15) := by omega
    refine ⟨s, (Halts.whileLeN_done hnot).mono (by omega), fun _ _ _ _ _ => rfl,
      fun _ _ => rfl, fun _ _ _ => rfl, fun j h1 h2 => by omega⟩
  | succ rem ih =>
    intro s hBO hOne hTmp hI16 hI
    have hle : s.natReg 10 ≤ s.natReg 15 := by omega
    set i0 := s.natReg 10
    have hi0_lt : i0 < n := by omega
    set t1 := advance (.nplus 14 6 10) s w oracle limit
    set t2 := advance (.nload 13 14) t1 w oracle limit
    set t3 := advance (.nstore 10 13) t2 w oracle limit
    set t4 := advance (.nplus 10 10 1) t3 w oracle limit
    have hbody : Halts [.nplus 14 6 10, .nload 13 14, .nstore 10 13, .nplus 10 10 1]
        w oracle limit 4 s t4 := Halts.of_straight _ (by decide) s w oracle limit
    have ht1 : ∀ r, t1.natReg r = if r = 14 then 2 * n + 30 + i0 else s.natReg r := fun r => by
      simp [t1, advance, Function.update_apply, hBO, i0]
    have ht2 : ∀ r, t2.natReg r = if r = 13 then s.natReg (2 * n + 30 + i0) else t1.natReg r := fun r => by
      have ha : t1.natReg 14 = 2 * n + 30 + i0 := by rw [ht1]; simp
      have hv : t1.natReg (2 * n + 30 + i0) = s.natReg (2 * n + 30 + i0) := by
        rw [ht1, if_neg (by omega)]
      simp [t2, advance, Function.update_apply, ha, hv]
    have ht3 : ∀ r, t3.natReg r = if r = i0 then s.natReg (2 * n + 30 + i0) else t2.natReg r := fun r => by
      have hi : t2.natReg 10 = i0 := by rw [ht2, if_neg (by decide), ht1, if_neg (by decide)]
      have hv : t2.natReg 13 = s.natReg (2 * n + 30 + i0) := by rw [ht2]; simp
      simp [t3, advance, Function.update_apply, hi, hv]
    have ht4 : ∀ r, t4.natReg r = if r = 10 then i0 + 1 else t3.natReg r := fun r => by
      have hi : t3.natReg 10 = i0 := by
        rw [ht3, if_neg (by omega), ht2, if_neg (by decide), ht1, if_neg (by decide)]
      have h1 : t3.natReg 1 = 1 := by
        rw [ht3, if_neg (by omega), ht2, if_neg (by decide), ht1, if_neg (by decide), hOne]
      simp [t4, advance, Function.update_apply, hi, h1]
    have hpres : ∀ r, r ≠ 10 → r ≠ i0 → r ≠ 13 → r ≠ 14 → t4.natReg r = s.natReg r :=
      fun r h1 h2 h3 h4 => by rw [ht4, if_neg h1, ht3, if_neg h2, ht2, if_neg h3, ht1, if_neg h4]
    obtain ⟨s2, hloop, hlow2, hhigh2, hlt2, hge2⟩ := ih t4
      (by rw [hpres 6 (by decide) (by omega) (by decide) (by decide), hBO])
      (by rw [hpres 1 (by decide) (by omega) (by decide) (by decide), hOne])
      (by rw [hpres 15 (by decide) (by omega) (by decide) (by decide), hTmp])
      (by rw [ht4]; simp; omega)
      (by rw [ht4]; simp; omega)
    refine ⟨s2, (Halts.whileLeN_step hle hbody hloop).mono (by omega), ?_, ?_, ?_, ?_⟩
    · intro r hr h1 h2 h3
      rw [hlow2 r hr h1 h2 h3, hpres r h3 (by omega) h2 h1]
    · intro r hr
      rw [hhigh2 r hr, hpres r (by omega) (by omega) (by omega) (by omega)]
    · intro j hj1 hj2
      have hj' : j < t4.natReg 10 := by rw [ht4]; simp; omega
      rw [hlt2 j hj1 hj', hpres j (by omega) (by omega) (by omega) (by omega)]
    · intro j hj1 hj2
      by_cases hjeq : j = i0
      · subst hjeq
        have hj' : i0 < t4.natReg 10 := by rw [ht4]; simp
        rw [hlt2 i0 hI16 hj', ht4, if_neg (by omega), ht3]; simp
      · have hj' : t4.natReg 10 ≤ j := by rw [ht4]; simp; omega
        rw [hge2 j hj' hj2, hpres _ (by omega) (by omega) (by omega) (by omega)]

lemma setAddrs_spec (js : List ℕ) (h6 : 6 ∉ js) (h15 : 15 ∉ js) (hnodup : js.Nodup)
    {base : ℕ} (w : ℕ → ℕ → ℝ) (oracle : EdgeOracle) (limit : ℕ) {s : Registers}
    (hBO : s.natReg 6 = base) :
    ∃ s', Halts (setAddrs js) w oracle limit (2 * js.length) s s' ∧
      (∀ j ∈ js, s'.natReg j = base + j) ∧
      (∀ r, r ∉ js → r ≠ 15 → s'.natReg r = s.natReg r) := by
  induction js generalizing s with
  | nil => exact ⟨s, Halts.nil, (fun _ h => by cases h), fun _ _ _ => rfl⟩
  | cons j rest ih =>
    have hj6 : j ≠ 6 := fun h => h6 (h ▸ List.mem_cons_self ..)
    have hj15 : j ≠ 15 := fun h => h15 (h ▸ List.mem_cons_self ..)
    have hrest6 : 6 ∉ rest := fun h => h6 (List.mem_cons_of_mem _ h)
    have hrest15 : 15 ∉ rest := fun h => h15 (List.mem_cons_of_mem _ h)
    obtain ⟨hjrest, hrest_nd⟩ := List.nodup_cons.mp hnodup
    set u1 := advance (.nset 15 j) s w oracle limit
    set s1 := advance (.nplus j 6 15) u1 w oracle limit
    have hstep : Halts [.nset 15 j, .nplus j 6 15] w oracle limit 2 s s1 :=
      Halts.of_straight _ (by simp [isStraight]) s w oracle limit
    have hs1_nr : ∀ r, s1.natReg r =
        if r = j then base + j else if r = 15 then j else s.natReg r := fun r => by
      simp [s1, u1, advance, Function.update_apply, hBO]
    obtain ⟨s2, hrest_hal, hset2, hpres2⟩ := ih hrest6 hrest15 hrest_nd
      (by rw [hs1_nr, if_neg hj6.symm]; simp [hBO])
    have happ : setAddrs (j :: rest) = appendProg [.nset 15 j, .nplus j 6 15] (setAddrs rest) := by
      rw [appendProg_of_straight]
      · simp [setAddrs]
      · intro c hc
        simp only [setAddrs, List.mem_flatMap] at hc
        obtain ⟨_, _, hc'⟩ := hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
        rcases hc' with rfl | rfl <;> rfl
    rw [happ]
    refine ⟨s2, (hstep.append hrest_hal).mono (by simp; omega), ?_, ?_⟩
    · intro k hk
      rcases List.mem_cons.mp hk with heq | hk'
      · subst heq
        rw [hpres2 k hjrest hj15, hs1_nr]; simp
      · exact hset2 k hk'
    · intro r hr1 hr2
      have hrj : r ≠ j := fun h => hr1 (h ▸ List.mem_cons_self ..)
      have hrrest : r ∉ rest := fun h => hr1 (List.mem_cons_of_mem _ h)
      rw [hpres2 r hrrest hr2, hs1_nr, if_neg hrj, if_neg hr2]

lemma loadSelf_spec (k : ℕ) {base : ℕ} (hk : k ≤ base)
    (w : ℕ → ℕ → ℝ) (oracle : EdgeOracle) (limit : ℕ) {s : Registers}
    (hinit : ∀ j < k, s.natReg j = base + j) :
    ∃ s', Halts (loadSelf k) w oracle limit k s s' ∧
      ∀ r, s'.natReg r = if r < k then s.natReg (base + r) else s.natReg r := by
  induction k with
  | zero => exact ⟨s, Halts.nil, fun r => by simp⟩
  | succ k ih =>
    obtain ⟨s1, h1, hs1⟩ := ih (by omega) (fun j hj => hinit j (by omega))
    set s2 := advance (.nload k k) s1 w oracle limit
    have h2 : Halts [.nload k k] w oracle limit 1 s1 s2 :=
      Halts.of_straight _ (by simp [isStraight]) s1 w oracle limit
    have happ : loadSelf (k + 1) = appendProg (loadSelf k) [.nload k k] := by
      rw [appendProg_of_straight (by simp [isStraight])]
      simp [loadSelf, List.range_succ]
    rw [happ]
    refine ⟨s2, h1.append h2, fun r => ?_⟩
    have hk1 : s1.natReg k = base + k := by rw [hs1, if_neg (by omega)]; exact hinit k (by omega)
    have hbk : s1.natReg (base + k) = s.natReg (base + k) := by rw [hs1, if_neg (by omega)]
    simp only [s2, advance, Function.update_apply, hk1, hbk]
    by_cases hrk : r = k
    · subst hrk; simp
    · simp only [hrk, ↓reduceIte, hs1]
      by_cases hlt : r < k
      · simp [hlt, show r < k + 1 by omega]
      · simp [hlt, show ¬ (r < k + 1) by omega]

lemma phase6_spec {n : ℕ} (hn : 3 ≤ n) (w : ℕ → ℕ → ℝ) (oracle : EdgeOracle) (limit : ℕ)
    {s : Registers}
    (hN : s.natReg 0 = n) (hOne : s.natReg 1 = 1) (hBO : s.natReg 6 = 2 * n + 30) :
    ∃ s', Halts phase6 w oracle limit (n * 6 + 100) s s' ∧
      (List.range n).map s'.natReg = readArray s.natReg (2 * n + 30) n := by
  -- Step 1: 10 := 16; 15 := n - 1
  set u1 := advance (.nset 10 16) s w oracle limit
  set s1 := advance (.nminus 15 0 1) u1 w oracle limit
  have h1 : Halts [.nset 10 16, .nminus 15 0 1] w oracle limit 2 s s1 :=
    Halts.of_straight _ (by decide) s w oracle limit
  have hs1_nr : ∀ r, s1.natReg r = if r = 15 then n - 1 else if r = 10 then 16 else s.natReg r :=
    fun r => by simp [s1, u1, advance, Function.update_apply, hN, hOne]
  -- Step 2: phase6HighLoop
  obtain ⟨s2, h2, hlow2, hhigh2, _, hge2⟩ := phase6HighLoop_spec hn w oracle limit (max n 16 - 16) s1
    (by rw [hs1_nr]; simp [hBO])
    (by rw [hs1_nr]; simp [hOne])
    (by rw [hs1_nr]; simp)
    (by rw [hs1_nr]; simp)
    (by rw [hs1_nr]; simp)
  have hs2_bo : s2.natReg 6 = 2 * n + 30 := by
    rw [hlow2 6 (by decide) (by decide) (by decide) (by decide), hs1_nr]; simp [hBO]
  -- Step 3: setAddrs
  let js : List ℕ := [0, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14]
  obtain ⟨s3, h3, hset3, hpres3⟩ := setAddrs_spec js (by decide) (by decide) (by decide)
    w oracle limit hs2_bo
  -- Step 4: fix 15, 6, 1
  set f1 := advance (.nset 15 15) s3 w oracle limit
  set f2 := advance (.nplus 15 6 15) f1 w oracle limit
  set f3 := advance (.nset 1 6) f2 w oracle limit
  set f4 := advance (.nplus 6 6 1) f3 w oracle limit
  set f5 := advance (.nset 1 5) f4 w oracle limit
  set s4 := advance (.nminus 1 6 1) f5 w oracle limit
  have h4 : Halts [.nset 15 15, .nplus 15 6 15, .nset 1 6, .nplus 6 6 1, .nset 1 5, .nminus 1 6 1]
      w oracle limit 6 s3 s4 := Halts.of_straight _ (by decide) s3 w oracle limit
  have hs3_6 : s3.natReg 6 = 2 * n + 30 := by rw [hpres3 6 (by decide) (by decide), hs2_bo]
  have hs4_nr : ∀ r, s4.natReg r =
      if r = 1 then 2 * n + 30 + 1
      else if r = 6 then 2 * n + 30 + 6
      else if r = 15 then 2 * n + 30 + 15
      else s3.natReg r := fun r => by
    simp only [s4, f5, f4, f3, f2, f1, advance, Function.update_apply, hs3_6]
    by_cases h1' : r = 1
    · subst h1'; simp
    · by_cases h6' : r = 6
      · subst h6'; simp
      · by_cases h15' : r = 15
        · subst h15'; simp
        · simp [h1', h6', h15']
  have hs4_init : ∀ j < 16, s4.natReg j = (2 * n + 30) + j := by
    intro j hj
    rw [hs4_nr]
    by_cases h1' : j = 1
    · subst h1'; simp
    · by_cases h6' : j = 6
      · subst h6'; simp
      · by_cases h15' : j = 15
        · subst h15'; simp
        · simp only [h1', h6', h15', ↓reduceIte]
          apply hset3
          have : j ∈ js := by
            simp only [js, List.mem_cons, List.not_mem_nil, or_false]
            omega
          exact this
  -- Step 5: loadSelf 16
  obtain ⟨s5, h5, hs5⟩ := loadSelf_spec 16 (base := 2 * n + 30) (by omega) w oracle limit hs4_init
  refine ⟨s5, (h1.append (h2.append (h3.append (h4.append h5)))).mono (by simp [js]; omega), ?_⟩
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp only [List.length_map, List.length_range] at hi
    simp only [readArray, List.getElem_map, List.getElem_range]
    rw [hs5]
    split_ifs with hlt
    · have hnotin : 2 * n + 30 + i ∉ js := by
        simp only [js, List.mem_cons, List.not_mem_nil, or_false]; omega
      rw [hs4_nr, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        hpres3 _ hnotin (by omega), hhigh2 _ (by omega), hs1_nr,
        if_neg (by omega), if_neg (by omega)]
    · have hnotin : i ∉ js := by
        simp only [js, List.mem_cons, List.not_mem_nil, or_false]; omega
      rw [hs4_nr, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        hpres3 _ hnotin (by omega), hge2 i (by rw [hs1_nr]; simp; omega) hi,
        hs1_nr, if_neg (by omega), if_neg (by omega)]

/-! ### Part 4: Full Program & Main Theorem -/

def recoverProg (isTour : Bool) : List Instruction :=
  appendProg (appendProg (phase0 isTour) phase1)
    (appendProg phase2
      (appendProg (phase3 isTour)
        (appendProg (phase4 isTour)
          (appendProg phase5 phase6))))

lemma step_bound_poly (n : ℕ) (hn : 3 ≤ n) :
    (n * (n * 7 + 5) + 25) +
    ((n * 6 + 10) +
    ((n * (n * 27 + 20) + n * 7 + 30) +
    ((n * (n * (n * 27 + 20) + n * 7 + 42) + 1) +
    (2 + (n * 6 + 100))))) ≤ (n + 1) ^ 8 := by
  have h1 : 4 ≤ n + 1 := by omega
  have h4 : 256 * (n + 1) ^ 3 ≤ (n + 1) ^ 8 := by
    calc 256 * (n + 1) ^ 3 = 4 ^ 4 * (n + 1) ^ 3 := by norm_num
      _ ≤ (n + 1) ^ 4 * (n + 1) ^ 3 := by gcongr
      _ = (n + 1) ^ 7 := by ring
      _ ≤ (n + 1) ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : (n * (n * 7 + 5) + 25) +
      ((n * 6 + 10) +
      ((n * (n * 27 + 20) + n * 7 + 30) +
      ((n * (n * (n * 27 + 20) + n * 7 + 42) + 1) +
      (2 + (n * 6 + 100))))) ≤ 256 * (n + 1) ^ 3 := by
    have hpoly : 256 * (n + 1) ^ 3 =
        256 * (n * (n * n)) + 768 * (n * n) + 768 * n + 256 := by ring
    have hLHS : (n * (n * 7 + 5) + 25) +
        ((n * 6 + 10) +
        ((n * (n * 27 + 20) + n * 7 + 30) +
        ((n * (n * (n * 27 + 20) + n * 7 + 42) + 1) +
        (2 + (n * 6 + 100))))) =
        27 * (n * (n * n)) + 61 * (n * n) + 86 * n + 168 := by ring
    rw [hpoly, hLHS]
    omega
  exact le_trans h5 h4

lemma recoverProg_spec (isTour : Bool) (hstep : endpointStep) :
    ∀ (oracle : EdgeOracle), validEndpoints oracle →
    ∀ (n : ℕ), 3 ≤ n → ∀ w : ℕ → ℕ → ℝ,
      let cap := (n + 1) ^ 8
      let input := fun i j => if i < n ∧ j < n then w i j else 0
      let init : Registers := ⟨0, Function.update (fun _ => 0) 0 n, fun _ => 0, fun _ => 0⟩
      let done := run (recoverProg isTour) input oracle cap cap init
      (recoverProg isTour)[done.pc]? = none ∧
        (if isTour then
          ∃ p : List ℕ,
            admissiblePath (n - 1) (shifted (undirected input) (fun v => -undirected input (n - 1) v)) p ∧
            (List.range n).map done.natReg = p ++ [n - 1]
        else
          admissiblePath n (undirected input) ((List.range n).map done.natReg)) := by
  intro oracle horacle n hn w
  dsimp only
  set cap := (n + 1) ^ 8
  set input : ℕ → ℕ → ℝ := fun i j => if i < n ∧ j < n then w i j else 0
  set init : Registers := ⟨0, Function.update (fun _ => 0) 0 n, fun _ => 0, fun _ => 0⟩
  have hlim : n ≤ cap := by
    have h1 : n + 1 ≤ (n + 1) ^ 8 := Nat.le_self_pow (by omega) (n + 1)
    omega
  obtain ⟨s01, W, h01, hcore01, hW0, hWb⟩ := phase01_spec isTour hn w oracle cap
  obtain ⟨s2, h2, hcore2, hm2, hrm2, hout2, hact2⟩ :=
    phase2_spec (w := input) (oracle := oracle) (limit := cap) hn hcore01
  obtain ⟨s3, h3, hinv3⟩ :=
    phase3_spec (w := input) isTour hn hlim horacle hcore2 hm2 hrm2 hout2 hact2
  have hm3_ge1 : 1 ≤ s3.natReg 7 := hinv3.hm1
  have hm3_le : s3.natReg 7 ≤ n := by
    have := hinv3.hsum
    have hM0_le : m0 isTour n ≤ n := by cases isTour <;> simp [m0]
    omega
  obtain ⟨s4, h4, hinv4, hm4⟩ :=
    phase4_spec isTour hstep hn hlim hW0 hWb horacle (s3.natReg 7 - 1) s3 hinv3 (by omega)
  obtain ⟨s5, h5, hN5, hOne5, hBO5, hadm5, hTL5⟩ :=
    phase5_spec (w := input) (oracle := oracle) (limit := cap) hn hinv4 hm4
  obtain ⟨s6, h6, hout6⟩ := phase6_spec hn input oracle cap hN5 hOne5 hBO5
  have hbound :
      (n * (n * 7 + 5) + 25) +
      ((n * 6 + 10) +
      ((n * (n * 27 + 20) + n * 7 + 30) +
      (((s3.natReg 7 - 1) * (n * (n * 27 + 20) + n * 7 + 42) + 1) +
      (2 + (n * 6 + 100))))) ≤ cap := by
    have h1 : s3.natReg 7 - 1 ≤ n := by omega
    have h2 : (s3.natReg 7 - 1) * (n * (n * 27 + 20) + n * 7 + 42) ≤
        n * (n * (n * 27 + 20) + n * 7 + 42) := Nat.mul_le_mul_right _ h1
    have h3 := step_bound_poly n hn
    omega
  have hfull : Halts (recoverProg isTour) input oracle cap cap init s6 :=
    (h01.append (h2.append (h3.append (h4.append (h5.append h6))))).mono hbound
  obtain ⟨t, ht, hsteps⟩ := hfull
  have hinit_eq : {init with pc := 0} = init := rfl
  rw [hinit_eq] at hsteps
  have hrun : run (recoverProg isTour) input oracle cap cap init =
      {s6 with pc := (recoverProg isTour).length} := by
    rw [run_of_steps hsteps ht]
    exact run_of_none (List.getElem?_eq_none le_rfl)
  rw [hrun]
  refine ⟨List.getElem?_eq_none le_rfl, ?_⟩
  cases isTour
  · simp only [Bool.false_eq_true, ↓reduceIte]
    simpa [hout6, m0, wCur] using hadm5
  · simp only [↓reduceIte]
    refine ⟨readArray s5.natReg (2 * n + 30) (n - 1), ?_, ?_⟩
    · simpa [m0, wCur] using hadm5
    · rw [hout6]
      have hn_eq : readArray s5.natReg (2 * n + 30) n =
          readArray s5.natReg (2 * n + 30) ((n - 1) + 1) := by congr 1; omega
      rw [hn_eq, readArray_succ, hTL5 rfl]

lemma input_eq_on_lt {n : ℕ} {w : ℕ → ℕ → ℝ} {u v : ℕ} (hu : u < n) (hv : v < n) :
    undirected (fun i j => if i < n ∧ j < n then w i j else 0) u v = undirected w u v := by
  have hmin : min u v < n := lt_of_le_of_lt (min_le_left u v) hu
  have hmax : max u v < n := max_lt hu hv
  simp [undirected, hmin, hmax]

end OMA.R_mo_515627_R1.H3Proof

theorem OMA.solution : OMA.R_mo_515627_R1.H3 := by
  intro hstep
  constructor
  · refine ⟨OMA.R_mo_515627_R1.H3Proof.recoverProg false, 8, ?_⟩
    intro oracle horacle n hn w
    have h := OMA.R_mo_515627_R1.H3Proof.recoverProg_spec false hstep oracle horacle n hn w
    dsimp only at h ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨h.1, h.2.1, fun s hs => ?_⟩
    have hcost1 : pathCost (undirected w)
        ((List.range n).map (run (OMA.R_mo_515627_R1.H3Proof.recoverProg false)
          (fun i j => if i < n ∧ j < n then w i j else 0) oracle ((n + 1) ^ 8) ((n + 1) ^ 8)
          ⟨0, Function.update (fun _ => 0) 0 n, fun _ => 0, fun _ => 0⟩).natReg) =
        pathCost (undirected (fun i j => if i < n ∧ j < n then w i j else 0))
          ((List.range n).map (run (OMA.R_mo_515627_R1.H3Proof.recoverProg false)
            (fun i j => if i < n ∧ j < n then w i j else 0) oracle ((n + 1) ^ 8) ((n + 1) ^ 8)
            ⟨0, Function.update (fun _ => 0) 0 n, fun _ => 0, fun _ => 0⟩).natReg) := by
      apply OMA.R_mo_515627_R1.H3Proof.pathCost_congr
      intro u hu v hv
      exact (OMA.R_mo_515627_R1.H3Proof.input_eq_on_lt
        (List.mem_range.mp (h.2.1.subset hu)) (List.mem_range.mp (h.2.1.subset hv))).symm
    have hcost2 : pathCost (undirected w) s =
        pathCost (undirected (fun i j => if i < n ∧ j < n then w i j else 0)) s := by
      apply OMA.R_mo_515627_R1.H3Proof.pathCost_congr
      intro u hu v hv
      exact (OMA.R_mo_515627_R1.H3Proof.input_eq_on_lt
        (List.mem_range.mp (hs.subset hu)) (List.mem_range.mp (hs.subset hv))).symm
    rw [hcost1, hcost2]
    exact h.2.2 s hs
  · intro hcyc
    refine ⟨OMA.R_mo_515627_R1.H3Proof.recoverProg true, 8, ?_⟩
    intro oracle horacle n hn w
    have h := OMA.R_mo_515627_R1.H3Proof.recoverProg_spec true hstep oracle horacle n hn w
    dsimp only at h ⊢
    simp only [↓reduceIte] at h
    obtain ⟨hhalt, p, hp, hout⟩ := h
    have htour := OMA.R_mo_515627_R1.H3Proof.tour_of_admissiblePath hcyc hn
      (OMA.R_mo_515627_R1.H3Proof.undirected_symm _) hp
    rw [← hout] at htour
    refine ⟨hhalt, htour.1, fun s hs => ?_⟩
    have hcost1 : tourCost (undirected w)
        ((List.range n).map (run (OMA.R_mo_515627_R1.H3Proof.recoverProg true)
          (fun i j => if i < n ∧ j < n then w i j else 0) oracle ((n + 1) ^ 8) ((n + 1) ^ 8)
          ⟨0, Function.update (fun _ => 0) 0 n, fun _ => 0, fun _ => 0⟩).natReg) =
        tourCost (undirected (fun i j => if i < n ∧ j < n then w i j else 0))
          ((List.range n).map (run (OMA.R_mo_515627_R1.H3Proof.recoverProg true)
            (fun i j => if i < n ∧ j < n then w i j else 0) oracle ((n + 1) ^ 8) ((n + 1) ^ 8)
            ⟨0, Function.update (fun _ => 0) 0 n, fun _ => 0, fun _ => 0⟩).natReg) := by
      apply OMA.R_mo_515627_R1.H3Proof.tourCost_congr
      intro u hu v hv
      exact (OMA.R_mo_515627_R1.H3Proof.input_eq_on_lt
        (List.mem_range.mp (htour.1.subset hu)) (List.mem_range.mp (htour.1.subset hv))).symm
    have hcost2 : tourCost (undirected w) s =
        tourCost (undirected (fun i j => if i < n ∧ j < n then w i j else 0)) s := by
      apply OMA.R_mo_515627_R1.H3Proof.tourCost_congr
      intro u hu v hv
      exact (OMA.R_mo_515627_R1.H3Proof.input_eq_on_lt
        (List.mem_range.mp (hs.subset hu)) (List.mem_range.mp (hs.subset hv))).symm
    rw [hcost1, hcost2]
    exact htour.2 s hs



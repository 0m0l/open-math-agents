import OMAStatements.S_mo_209892
open OMA.S_mo_209892

namespace MO209892

variable {n : ℕ}

def link (es : List (Edge n)) (u v : Vertex n) : Prop :=
  (u,v) ∈ es ∨ (v,u) ∈ es

abbrev Conn (es : List (Edge n)) := Relation.ReflTransGen (link es)

lemma conn_sym (es : List (Edge n)) {u v : Vertex n} (h : Conn es u v) :
    Conn es v u := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    have hp : Conn es _ _ := .single (show link es _ _ from Or.symm h)
    exact hp.trans ih

lemma conn_lift {es fs : List (Edge n)}
    (h : ∀ u v, link es u v → Conn fs u v) {u v} (p : Conn es u v) :
    Conn fs u v := by
  induction p with
  | refl => exact .refl
  | tail _ hp ih => exact ih.trans (h _ _ hp)

lemma conn_append {es fs : List (Edge n)}
    (h : ∀ u v, Conn es u v ↔ Conn fs u v) (bs : List (Edge n)) (u v : Vertex n) :
    Conn (es ++ bs) u v ↔ Conn (fs ++ bs) u v := by
  have lift (xs ys : List (Edge n)) (hh : ∀ u v, Conn xs u v → Conn ys u v) :
      ∀ a b, Conn (xs ++ bs) a b → Conn (ys ++ bs) a b := by
    intro a b p
    apply conn_lift (es := xs ++ bs) _ p
    intro i j hij
    have hh' : link xs i j ∨ link bs i j := by
      simpa only [link, List.mem_append, or_assoc, or_left_comm, or_comm] using hij
    rcases hh' with ho | hn
    · exact conn_lift (fun x y hxy => .single (by
        unfold link at *
        aesop)) (hh i j (.single ho))
    · exact .single (by unfold link at *; aesop)
  exact ⟨lift es fs (fun i j => (h i j).mp) u v, lift fs es (fun i j => (h i j).mpr) u v⟩

lemma get_set (l : Vector α n) (v u : Fin n) (x : α) :
    (l.set v x v.isLt).get u = if u = v then x else l.get u := by
  by_cases h : u = v
  · subst u
    rw [if_pos rfl]
    change (l.set v x v.isLt)[v.val] = x
    simp
  · have hh : u.val ≠ v.val := fun e => h (Fin.ext e)
    rw [if_neg h]
    change (l.set v x v.isLt)[u.val] = l[u.val]
    simp [Ne.symm hh]

def total (f : Fin n → ℕ) : ℕ := ∑ i, f i

lemma total_change (f : Fin n → ℕ) (v : Fin n) (x : ℕ) :
    total (fun u => if u = v then x else f u) + f v = total f + x := by
  classical
  have split (g : Fin n → ℕ) :
      (∑ i ∈ (Finset.univ.erase v), g i) + g v = total g := by
    exact Finset.sum_erase_add _ _ (Finset.mem_univ v)
  have he : (∑ i ∈ (Finset.univ.erase v), if i = v then x else f i) =
      ∑ i ∈ (Finset.univ.erase v), f i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [(Finset.mem_erase.mp hi).1]
  have h := split (fun u => if u = v then x else f u)
  rw [he, if_pos rfl] at h
  have h' := split f
  omega

def deg (a : Adjacency n) : ℕ := total fun u => (a.get u).length

lemma add_deg (a : Adjacency n) (e : Edge n) : deg (addEdge a e) = deg a + 2 := by
  have hh (b : Adjacency n) (u : Vertex n) (v : Vertex n) :
      deg (b.set u (v :: b.get u) u.isLt) = deg b + 1 := by
    unfold deg
    simp only [get_set, apply_ite List.length, List.length_cons]
    have h := total_change (fun i => (b.get i).length) u ((b.get u).length + 1)
    omega
  unfold addEdge
  rw [hh, hh]

lemma add_mem (a : Adjacency n) (e : Edge n) (u v : Vertex n) :
    v ∈ (addEdge a e).get u ↔ v ∈ a.get u ∨ link [e] u v := by
  rcases e with ⟨x,y⟩
  simp only [addEdge, get_set, link, List.mem_singleton, Prod.mk.injEq]
  by_cases h₁ : u = x <;> by_cases h₂ : u = y <;>
    simp [h₁, h₂] <;> aesop

lemma build_aux (es : List (Edge n)) (a : Adjacency n) :
    deg (es.foldl addEdge a) = deg a + 2 * es.length ∧
    ∀ u v, v ∈ (es.foldl addEdge a).get u ↔ v ∈ a.get u ∨ link es u v := by
  induction es generalizing a with
  | nil => simp [link]
  | cons e es ih =>
    simp only [List.foldl_cons, List.length_cons]
    obtain ⟨hd, hm⟩ := ih (addEdge a e)
    constructor
    · rw [hd, add_deg]; omega
    · intro u v
      rw [hm, add_mem]
      simp only [link, List.mem_cons]
      tauto

lemma build_info (es : List (Edge n)) :
    deg (buildAdj es) = 2 * es.length ∧
    ∀ u v, v ∈ (buildAdj es).get u ↔ link es u v := by
  simpa [buildAdj, deg, total] using build_aux es (Vector.replicate n [])

def potential (a : Adjacency n) (l : Labels n) : ℕ :=
  total fun u => if l.get u = none then (a.get u).length + 1 else 0

def stackCost (s : List (List (Vertex n))) : ℕ :=
  (s.map fun xs => xs.length + 1).sum

def pending (s : List (List (Vertex n))) (v : Vertex n) : Prop :=
  ∃ xs ∈ s, v ∈ xs

lemma pending_cons (xs : List (Vertex n)) (s : List (List (Vertex n))) (v : Vertex n) :
    pending (xs :: s) v ↔ v ∈ xs ∨ pending s v := by
  simp only [pending, List.mem_cons]
  aesop

lemma potential_set (a : Adjacency n) (l : Labels n) (v r : Vertex n)
    (h : l.get v = none) :
    potential a (l.set v (some r) v.isLt) + ((a.get v).length + 1) = potential a l := by
  unfold potential
  simp only [get_set]
  have hh : (fun u => if (if u = v then some r else l.get u) = none then
      (a.get u).length + 1 else 0) =
      fun u => if u = v then 0 else if l.get u = none then (a.get u).length + 1 else 0 := by
    funext u
    by_cases hu : u = v <;> simp [hu]
  rw [hh]
  simpa [h] using total_change
    (fun u => if l.get u = none then (a.get u).length + 1 else 0) v 0

lemma potential_le (a : Adjacency n) (l : Labels n) :
    potential a l ≤ deg a + n := by
  calc
    _ ≤ total (fun u => (a.get u).length + 1) := by
      unfold potential total
      apply Finset.sum_le_sum
      intro i _
      split <;> omega
    _ = _ := by simp [total, deg, Finset.sum_add_distrib]

def Sound (es : List (Edge n)) (l : Labels n) : Prop :=
  ∀ u c, l.get u = some c → Conn es u c

def Closed (a : Adjacency n) (l : Labels n) : Prop :=
  ∀ u v c, v ∈ a.get u → l.get u = some c → l.get v = some c

structure WalkInv (es : List (Edge n)) (a : Adjacency n) (r : Vertex n)
    (s : List (List (Vertex n))) (l : Labels n) : Prop where
  sound : Sound es l
  edges : ∀ u v c, v ∈ a.get u → l.get u = some c →
    l.get v = some c ∨ (l.get v = none ∧ c = r ∧ pending s v)
  paths : ∀ v, pending s v → Conn es r v
  root : l.get r ≠ none ∨ pending s r

set_option maxHeartbeats 1500000 in
lemma walk_spec (es : List (Edge n)) (a : Adjacency n)
    (ha : ∀ u v, v ∈ a.get u ↔ link es u v) (r : Vertex n)
    (fuel : ℕ) (s : List (List (Vertex n))) (l : Labels n) (w : ℕ)
    (hi : WalkInv es a r s l) (hf : stackCost s + potential a l ≤ fuel) :
    let out := walk a r fuel s l w
    Sound es out.1 ∧ Closed a out.1 ∧ out.1.get r ≠ none ∧
      (∀ u c, l.get u = some c → out.1.get u = some c) ∧
      out.2 + potential a out.1 ≤ w + stackCost s + potential a l := by
  induction fuel generalizing s l w with
  | zero =>
    have hs : s = [] := by
      cases s with
      | nil => rfl
      | cons x xs =>
        simp [stackCost] at hf
    subst s
    exact ⟨hi.sound, fun u v c he hc => (hi.edges u v c he hc).resolve_right (by simp [pending]),
      hi.root.resolve_right (by simp [pending]), fun _ _ h => h, by simp [walk, stackCost]⟩
  | succ f ih =>
    cases s with
    | nil =>
      exact ⟨hi.sound, fun u v c he hc => (hi.edges u v c he hc).resolve_right (by simp [pending]),
        hi.root.resolve_right (by simp [pending]), fun _ _ h => h, by simp [walk, stackCost]⟩
    | cons xs s =>
      cases xs with
      | nil =>
        have hp (v) : pending ([] :: s) v ↔ pending s v := by
          simp [pending_cons]
        have hn : WalkInv es a r s l :=
          ⟨hi.sound, by simpa only [hp] using hi.edges,
            by simpa only [hp] using hi.paths, by simpa only [hp] using hi.root⟩
        have hc : stackCost ([] :: s) = stackCost s + 1 := by simp [stackCost]; omega
        have h := ih s l (w + 1) hn (by omega)
        simp only [walk] at *
        rcases h with ⟨h₁,h₂,h₃,h₄,h₅⟩
        exact ⟨h₁,h₂,h₃,h₄,by omega⟩
      | cons v vs =>
        have hv : pending ((v :: vs) :: s) v := by simp [pending_cons]
        have hdrop (u : Vertex n) : pending ((v :: vs) :: s) u ↔
            u = v ∨ pending (vs :: s) u := by simp [pending_cons, or_assoc]
        have hc : stackCost ((v :: vs) :: s) = stackCost (vs :: s) + 1 := by
          simp [stackCost]; omega
        by_cases hl : l.get v = none
        · let l' := l.set v (some r) v.isLt
          let s' := a.get v :: vs :: s
          have hg (u) : l'.get u = if u = v then some r else l.get u := get_set l v u _
          have keep (u c) (h : l.get u = some c) : l'.get u = some c := by
            have hne : u ≠ v := by rintro rfl; simp [hl] at h
            simpa [hg, hne] using h
          have hp (u) (h : pending ((v :: vs) :: s) u) (hne : u ≠ v) : pending s' u :=
            (pending_cons ..).mpr (Or.inr ((hdrop u).mp h |>.resolve_left hne))
          have hn : WalkInv es a r s' l' := by
            constructor
            · intro u c h
              by_cases hu : u = v
              · subst u
                have hr : r = c := by simpa [hg] using h
                subst c
                exact conn_sym es (hi.paths v hv)
              · exact hi.sound u c (by simpa [hg, hu] using h)
            · intro u z c he h
              by_cases hu : u = v
              · subst u
                have hr : r = c := by simpa [hg] using h
                subst c
                by_cases hz : z = v
                · subst z
                  exact Or.inl (by simp [hg])
                · cases hzv : l.get z with
                  | none =>
                    exact Or.inr ⟨by simp [hg, hz, hzv], rfl,
                      (pending_cons ..).mpr (Or.inl he)⟩
                  | some d =>
                    have he' : v ∈ a.get z := (ha z v).mpr ((ha v z).mp he).symm
                    rcases hi.edges z v d he' hzv with hh | ⟨_, hh, _⟩
                    · simp [hl] at hh
                    · subst d
                      exact Or.inl (keep z r hzv)
              · have hu' : l.get u = some c := by simpa [hg, hu] using h
                rcases hi.edges u z c he hu' with hh | ⟨hh, hr, hp'⟩
                · exact Or.inl (keep z c hh)
                · subst c
                  by_cases hz : z = v
                  · exact Or.inl (by simp [hg, hz])
                  · exact Or.inr ⟨by simp [hg, hz, hh], rfl, hp z hp' hz⟩
            · intro u h
              rcases (pending_cons ..).mp h with h | h
              · exact (hi.paths v hv).tail ((ha v u).mp h)
              · exact hi.paths u ((hdrop u).mpr (Or.inr h))
            · by_cases hr : r = v
              · exact Or.inl (by simp [hg, hr])
              · rcases hi.root with hh | hh
                · exact Or.inl (by simpa [hg, hr] using hh)
                · exact Or.inr (hp r hh hr)
          have hpot : potential a l' + ((a.get v).length + 1) = potential a l :=
            potential_set a l v r hl
          have hs' : stackCost s' = stackCost (vs :: s) + ((a.get v).length + 1) := by
            simp [s', stackCost]; omega
          have h := ih s' l' (w + 1) hn (by omega)
          simp only [walk, hl, if_pos]
          rcases h with ⟨h₁,h₂,h₃,h₄,h₅⟩
          exact ⟨h₁,h₂,h₃,fun u c hu => h₄ u c (keep u c hu),by
            dsimp only [s', l'] at h₅ hs' hpot
            omega⟩
        · have hn : WalkInv es a r (vs :: s) l := by
            constructor
            · exact hi.sound
            · intro u z c he h
              rcases hi.edges u z c he h with hh | ⟨hh, hr, hp⟩
              · exact Or.inl hh
              · refine Or.inr ⟨hh,hr,(hdrop z).mp hp |>.resolve_left ?_⟩
                rintro rfl
                exact hl hh
            · exact fun u h => hi.paths u ((hdrop u).mpr (Or.inr h))
            · rcases hi.root with h | h
              · exact Or.inl h
              · rcases (hdrop r).mp h with h | h
                · exact Or.inl (h ▸ hl)
                · exact Or.inr h
          have h := ih (vs :: s) l (w + 1) hn (by omega)
          simp only [walk, hl, if_false]
          rcases h with ⟨h₁,h₂,h₃,h₄,h₅⟩
          exact ⟨h₁,h₂,h₃,h₄,by omega⟩

def visit (a : Adjacency n) (p : Labels n × ℕ) (v : Vertex n) : Labels n × ℕ :=
  walk a v (5 * n + 2) [[v]] p.1 p.2

lemma visit_fold (es : List (Edge n)) (a : Adjacency n)
    (ha : ∀ u v, v ∈ a.get u ↔ link es u v) (hd : deg a ≤ 4 * n)
    (vs : List (Vertex n)) (p : Labels n × ℕ)
    (hs : Sound es p.1) (hc : Closed a p.1) :
    let out := vs.foldl (visit a) p
    Sound es out.1 ∧ Closed a out.1 ∧
      (∀ u, p.1.get u ≠ none ∨ u ∈ vs → out.1.get u ≠ none) ∧
      out.2 + potential a out.1 ≤ p.2 + 2 * vs.length + potential a p.1 := by
  induction vs generalizing p with
  | nil =>
    exact ⟨hs, hc, fun u hu => hu.resolve_right (by simp), by simp⟩
  | cons v vs ih =>
    let q := visit a p v
    have hcost : stackCost ([[v]] : List (List (Vertex n))) = 2 := rfl
    have hpot := potential_le a p.1
    have h := walk_spec es a ha v (5*n+2) [[v]] p.1 p.2
      ⟨hs, fun u z c he hl => Or.inl (hc u z c he hl),
        fun u hu => by
          have h : u = v := by simpa [pending] using hu
          subst u
          exact .refl,
        Or.inr (by simp [pending])⟩ (by omega)
    change Sound es q.1 ∧ Closed a q.1 ∧ q.1.get v ≠ none ∧
      (∀ u c, p.1.get u = some c → q.1.get u = some c) ∧
      q.2 + potential a q.1 ≤ p.2 + stackCost [[v]] + potential a p.1 at h
    obtain ⟨hs',hc',hv,hkeep,hw⟩ := h
    obtain ⟨ht,hd',hall,hw'⟩ := ih q hs' hc'
    refine ⟨ht,hd',?_,?_⟩
    · intro u hu
      apply hall
      rcases hu with hu | hu
      · left
        cases hh : p.1.get u with
        | none => exact (hu hh).elim
        | some c => simp [hkeep u c hh]
      · rcases List.mem_cons.mp hu with hu | hu
        · exact Or.inl (hu ▸ hv)
        · exact Or.inr hu
    · change (vs.foldl (visit a) q).2 + potential a (vs.foldl (visit a) q).1 ≤
        p.2 + 2 * (v :: vs).length + potential a p.1
      simp only [List.length_cons]
      omega

lemma batch_spec (l : Labels n) (bs : List (Edge n)) (hb : bs.length ≤ n) :
    let es := batchEdges l bs
    let out := labelBatch l bs
    Sound es out.1 ∧ Closed (buildAdj es) out.1 ∧
      (∀ u, out.1.get u ≠ none) ∧ out.2 ≤ 5*n + 2*bs.length := by
  let es := batchEdges l bs
  let a := buildAdj es
  have he : es.length = n + bs.length := by simp [es, batchEdges]
  have ⟨hd,ha⟩ := build_info es
  let p : Labels n × ℕ := (Vector.replicate n none, 0)
  have hs : Sound es p.1 := by intro u c h; simp [p] at h
  have hc : Closed a p.1 := by intro u v c h h'; simp [p] at h'
  have h := visit_fold es a ha (by change deg (buildAdj es) ≤ _; omega) (List.finRange n) p hs hc
  obtain ⟨hs',hc',hn,hw⟩ := h
  have hp := potential_le a p.1
  have hlen : (List.finRange n).length = n := List.length_finRange
  exact ⟨hs',hc',fun u => hn u (Or.inr (List.mem_finRange u)), by
    change ((List.finRange n).foldl (visit a) p).2 ≤ _
    change deg (buildAdj es) = _ at hd
    change potential (buildAdj es) p.1 ≤ deg (buildAdj es) + n at hp
    change _ ≤ 0 + 2 * (List.finRange n).length + potential (buildAdj es) p.1 at hw
    omega⟩

lemma closed_path (es : List (Edge n)) (l : Labels n)
    (hc : Closed (buildAdj es) l) {u v : Vertex n} (h : Conn es u v)
    {c : Vertex n} (hu : l.get u = some c) : l.get v = some c := by
  induction h with
  | refl => exact hu
  | tail _ he ih => exact hc _ _ c ((build_info es).2 _ _ |>.mpr he) ih

lemma star_mem (l : Labels n) (u v : Vertex n) :
    (u,v) ∈ batchEdges l [] ↔ v = (l.get u).getD u := by
  simp only [batchEdges, List.append_nil, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨t,_,rfl,h⟩
    exact h.symm
  · intro h
    exact ⟨u,List.mem_finRange u,rfl,h.symm⟩

lemma stars_correct (es : List (Edge n)) (l : Labels n)
    (hs : Sound es l) (hc : Closed (buildAdj es) l) (hn : ∀ u, l.get u ≠ none)
    (u v : Vertex n) : Conn (batchEdges l []) u v ↔ Conn es u v := by
  constructor
  · apply conn_lift
    have go (x y : Vertex n) (h : (x,y) ∈ batchEdges l []) : Conn es x y := by
      rw [star_mem] at h
      cases hl : l.get x with
      | none => exact (hn x hl).elim
      | some c =>
        simp [hl] at h
        exact h.symm ▸ hs x c hl
    intro x y h
    rcases h with h | h
    · exact go x y h
    · exact conn_sym es (go y x h)
  · intro h
    cases hu : l.get u with
    | none => exact (hn u hu).elim
    | some c =>
      have hv := closed_path es l hc h hu
      exact (Relation.ReflTransGen.single (r := link (batchEdges l []))
        (Or.inl ((star_mem l u c).mpr (by simp [hu])))).trans
        (.single (Or.inr ((star_mem l v c).mpr (by simp [hv]))))

lemma batch_append (l : Labels n) (bs : List (Edge n)) :
    batchEdges l bs = batchEdges l [] ++ bs := by simp [batchEdges]

lemma conn_congr {es fs : List (Edge n)} (h : ∀ e, e ∈ es ↔ e ∈ fs)
    (u v : Vertex n) : Conn es u v ↔ Conn fs u v := by
  constructor
  · exact conn_lift (fun i j hij => .single (by simpa only [link, ← h] using hij))
  · exact conn_lift (fun i j hij => .single (by simpa only [link, h] using hij))

def Represents (s : State n) (es : List (Edge n)) : Prop :=
  ∀ u v, Conn (batchEdges s.labels s.batch) u v ↔ Conn es u v

lemma flush_info (s : State n) (hb : s.batch.length = s.count) (hc : s.count ≤ n) :
    Represents (flush s) (batchEdges s.labels s.batch) ∧
      (flush s).count = 0 ∧ (flush s).batch = [] ∧
      (flush s).work ≤ s.work + 8*n + 3*s.count := by
  obtain ⟨hs,hcl,hn,hw⟩ := batch_spec s.labels s.batch (by omega)
  refine ⟨stars_correct _ _ hs hcl hn, rfl, rfl, ?_⟩
  change s.work + 3*n + s.count + (labelBatch s.labels s.batch).2 ≤ _
  omega

lemma read_info (s : State n) (e : Edge n) (es : List (Edge n))
    (hr : Represents s es) (hb : s.batch.length = s.count) (hc : s.count < n) :
    let t := readEdge s e
    Represents t (es ++ [e]) ∧ t.batch.length = t.count ∧ t.count < n ∧
      t.work + 11*t.count ≤ s.work + 11*s.count + 12 := by
  let q : State n := ⟨s.labels, e :: s.batch, s.count + 1, s.work + 1⟩
  have hq : Represents q (es ++ [e]) := by
    intro u v
    change Conn (batchEdges s.labels (e :: s.batch)) u v ↔ _
    refine (conn_congr (fs := batchEdges s.labels s.batch ++ [e]) (fun x => ?_) u v).trans ?_
    · simp only [batchEdges, List.mem_append, List.mem_cons]
      tauto
    · exact conn_append hr [e] u v
  have hqb : q.batch.length = q.count := by simp [q, hb]
  have hqc : q.count ≤ n := by dsimp [q]; omega
  have hread : readEdge s e = if q.count = n then flush q else q := rfl
  dsimp only
  rw [hread]
  by_cases he : q.count = n
  · simp only [if_pos he]
    obtain ⟨hp,hz,hl,hw⟩ := flush_info q hqb hqc
    refine ⟨fun u v => (hp u v).trans (hq u v), by simp [hz, hl], ?_, ?_⟩
    · rw [hz]; omega
    · rw [hz]
      have hqw : q.work = s.work + 1 := rfl
      have hqn : q.count = s.count + 1 := rfl
      omega
  · simp only [if_neg he]
    refine ⟨hq,hqb,by omega,?_⟩
    dsimp [q]
    omega

def init (n : ℕ) : State n := ⟨Vector.replicate n none, [], 0, 0⟩

lemma init_rep : Represents (init n) [] := by
  intro u v
  constructor
  · apply conn_lift
    have h (x y : Vertex n) (hm : (x,y) ∈ batchEdges (init n).labels []) : x = y := by
      simpa [init] using ((star_mem _ x y).mp hm).symm
    intro x y he
    rcases he with he | he
    · rw [h x y he]
    · rw [h y x he]
  · apply conn_lift
    simp [link]

def rowEdges (u : Vertex n) (vs : List (Vertex n)) : List (Edge n) :=
  vs.map fun v => (u,v)

def inputEdges (rows : Rows n) (us : List (Vertex n)) : List (Edge n) :=
  us.flatMap fun u => rowEdges u (rows u)

def scanStep (rows : Rows n) (s : State n) (u : Vertex n) : State n :=
  (rows u).foldl (fun st v => readEdge st (u,v)) {s with work := s.work + 1}

lemma scan_vertices (u : Vertex n) (vs : List (Vertex n)) (s : State n)
    (es : List (Edge n)) (hr : Represents s es) (hb : s.batch.length = s.count)
    (hc : s.count < n) :
    let t := vs.foldl (fun st v => readEdge st (u,v)) s
    Represents t (es ++ rowEdges u vs) ∧
      t.batch.length = t.count ∧ t.count < n ∧
      t.work + 11*t.count ≤ s.work + 11*s.count + 12*vs.length := by
  induction vs generalizing s es with
  | nil => simpa [rowEdges] using And.intro hr (And.intro hb hc)
  | cons v vs ih =>
    obtain ⟨hr',hb',hc',hw⟩ := read_info s (u,v) es hr hb hc
    obtain ⟨ha,hb'',hc'',hw'⟩ := ih (readEdge s (u,v)) (es ++ [(u,v)]) hr' hb' hc'
    refine ⟨?_,hb'',hc'',?_⟩
    · simpa [rowEdges, List.append_assoc] using ha
    · simp only [List.foldl_cons, List.length_cons]
      omega

lemma scan_rows (rows : Rows n) (us : List (Vertex n)) (s : State n)
    (es : List (Edge n)) (hr : Represents s es) (hb : s.batch.length = s.count)
    (hc : s.count < n) :
    let t := us.foldl (scanStep rows) s
    Represents t (es ++ inputEdges rows us) ∧
      t.batch.length = t.count ∧ t.count < n ∧
      t.work + 11*t.count ≤ s.work + 11*s.count + us.length + 12*(inputEdges rows us).length := by
  induction us generalizing s es with
  | nil => simpa [inputEdges] using And.intro hr (And.intro hb hc)
  | cons u us ih =>
    let q : State n := {s with work := s.work + 1}
    let p := scanStep rows s u
    obtain ⟨hr',hb',hc',hw⟩ := scan_vertices u (rows u) q es hr hb hc
    obtain ⟨ha,hb'',hc'',hw'⟩ := ih p (es ++ rowEdges u (rows u)) hr' hb' hc'
    refine ⟨?_,hb'',hc'',?_⟩
    · simpa only [inputEdges, List.flatMap_cons, List.append_assoc, List.foldl_cons] using ha
    · change (us.foldl (scanStep rows) p).work + 11*(us.foldl (scanStep rows) p).count ≤
        s.work + 11*s.count + (u :: us).length + 12*(inputEdges rows (u :: us)).length
      change p.work + 11*p.count ≤ q.work + 11*q.count + 12*(rows u).length at hw
      have hel : (inputEdges rows (u :: us)).length = (rows u).length + (inputEdges rows us).length := by
        simp [inputEdges, rowEdges]
      rw [hel, List.length_cons]
      have hq : q.work = s.work + 1 := rfl
      have hqc : q.count = s.count := rfl
      omega

lemma input_len (rows : Rows n) (us : List (Vertex n)) :
    (inputEdges rows us).length = (us.map fun u => (rows u).length).sum := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    change (rowEdges u (rows u) ++ inputEdges rows us).length = _
    rw [List.length_append, ih]
    simp [rowEdges]

lemma input_adj (rows : Rows n) (u v : Vertex n) :
    link (inputEdges rows (List.finRange n)) u v ↔ Adj rows u v := by
  have h (x y : Vertex n) :
      (x,y) ∈ inputEdges rows (List.finRange n) ↔ y ∈ rows x := by
    simp only [inputEdges, rowEdges, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨z,_,w,hw,rfl,rfl⟩
      exact hw
    · intro hy
      exact ⟨x,List.mem_finRange x,y,hy,rfl,rfl⟩
  simp only [link, Adj, h]

lemma input_reach (rows : Rows n) (u v : Vertex n) :
    Conn (inputEdges rows (List.finRange n)) u v ↔ Relation.ReflTransGen (Adj rows) u v := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ he ih => exact ih.tail ((input_adj rows _ _).mp he)
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ he ih => exact ih.tail ((input_adj rows _ _).mpr he)

lemma labels_conn (es : List (Edge n)) (l : Labels n)
    (hs : Sound es l) (hc : Closed (buildAdj es) l) (hn : ∀ u, l.get u ≠ none)
    (u v : Vertex n) : l.get u = l.get v ↔ Conn es u v := by
  cases hu : l.get u with
  | none => exact (hn u hu).elim
  | some c =>
    constructor
    · intro he
      exact (hs u c hu).trans (conn_sym es (hs v c he.symm))
    · intro hp
      exact (closed_path es l hc hp hu).symm

lemma answer_spec (es : List (Edge n)) (l : Labels n)
    (hs : Sound es l) (hc : Closed (buildAdj es) l) (hn : ∀ u, l.get u ≠ none)
    (hpos : 0 < n) :
    answer l = true ↔ ∀ u v, Conn es u v := by
  cases n with
  | zero => omega
  | succ k =>
    have h : answer l = true ↔ ∀ u, l.get u = l.get 0 := by
      simp [answer, List.all_eq_true]
    rw [h]
    constructor
    · intro he u v
      exact (labels_conn es l hs hc hn u v).mp ((he u).trans (he v).symm)
    · intro he u
      exact (labels_conn es l hs hc hn u 0).mpr (he u 0)

def scanned (rows : Rows n) : State n :=
  (List.finRange n).foldl (scanStep rows) (init n)

lemma finish (rows : Rows n) (hpos : 0 < n) :
    (answer (run rows).labels = true ↔ WeaklyConnected rows) ∧
    (run rows).work + n ≤ 20 * (n + edgeCount rows + 1) := by
  let s := scanned rows
  let es := inputEdges rows (List.finRange n)
  have he : es.length = edgeCount rows := input_len rows _
  have ⟨hrep,hb,hc,hw⟩ := scan_rows rows (List.finRange n) (init n) []
    init_rep rfl (show 0 < n from hpos)
  have hr : Represents s es := by
    change Represents s ([] ++ es) at hrep
    simpa only [List.nil_append] using hrep
  change s.batch.length = s.count at hb
  change s.count < n at hc
  change s.work + 11*s.count ≤ 0 + 11*0 + (List.finRange n).length + 12*es.length at hw
  obtain ⟨hs,hcl,hn,_⟩ := batch_spec s.labels s.batch (by omega)
  obtain ⟨_,_,_,hf⟩ := flush_info s hb (by omega)
  have hrun : run rows = flush s := rfl
  constructor
  · rw [hrun]
    change answer (labelBatch s.labels s.batch).1 = true ↔ WeaklyConnected rows
    rw [answer_spec _ _ hs hcl hn hpos]
    unfold WeaklyConnected
    constructor
    · intro h
      exact ⟨hpos, fun u v => (input_reach rows u v).mp ((hr u v).mp (h u v))⟩
    · intro h u v
      exact (hr u v).mpr ((input_reach rows u v).mpr (h.2 u v))
  · rw [hrun]
    rw [List.length_finRange, he] at hw
    omega

end MO209892

theorem OMA.solution : type_of% @OMA.S_mo_209892.main := by
  intro n rows
  have hw : workingWords n ≤ 40 * (n + 1) := by
    unfold workingWords
    omega
  cases n with
  | zero =>
    refine ⟨?_,?_,hw⟩
    · simp [answer, WeaklyConnected]
    · simp [run, flush, labelBatch, edgeCount]
  | succ n =>
    exact ⟨(MO209892.finish rows (Nat.succ_pos n)).1,
      (MO209892.finish rows (Nat.succ_pos n)).2, hw⟩

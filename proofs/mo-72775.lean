import OMAStatements.S_mo_72775

namespace Subcubic
open OMA.S_mo_72775
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)}

def Twins (G : SimpleGraph (Fin n)) (a b : Fin n) : Prop :=
  ∀ x, (a = x ∨ G.Adj a x) ↔ (b = x ∨ G.Adj b x)

structure LocalOrder (G : SimpleGraph (Fin n)) (r : Fin n → Fin n → Prop) : Prop where
  edge : ∀ a b, G.Adj a b ↔ r a b ∨ r b a
  asym : ∀ {a b}, r a b → ¬r b a
  chord : ∀ {a b c}, r a b → r b c → G.Adj a c

theorem three_neighbors (d : G.maxDegree ≤ 3) {a b c x : Fin n}
    (ab : G.Adj a b) (ac : G.Adj a c) (ax : G.Adj a x)
    (bc : b ≠ c) (bx : b ≠ x) (cx : c ≠ x) :
    ∀ y, G.Adj a y → y = b ∨ y = c ∨ y = x := by
  intro y ay
  by_contra! h
  have hs : ({y, b, c, x} : Finset _) ⊆ G.neighborFinset a := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [G.mem_neighborFinset]
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have he := (Finset.card_le_card hs).trans
    ((G.card_neighborFinset_eq_degree a).le.trans ((G.degree_le_maxDegree a).trans d))
  simp [h.1, h.2.1, h.2.2, bc, bx, cx] at he

theorem shared_neighbor (d : G.maxDegree ≤ 3) {a b c x : Fin n}
    (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c)
    (ax : G.Adj a x) (bx : G.Adj b x) (cx : c ≠ x) : Twins G a b := by
  intro y
  constructor
  · rintro (rfl | ay)
    · exact .inr ab.symm
    rcases three_neighbors d ab ac ax bc.ne bx.ne cx y ay with rfl | rfl | rfl
    exacts [.inl rfl, .inr bc, .inr bx]
  · rintro (rfl | by')
    · exact .inr ab
    rcases three_neighbors d ab.symm bc bx ac.ne ax.ne cx y by' with rfl | rfl | rfl
    exacts [.inl rfl, .inr ac, .inr ax]

variable {r : Fin n → Fin n → Prop}

theorem triangle_side (d : G.maxDegree ≤ 3) (h : LocalOrder G r)
    {a b c : Fin n} (ab : r a b) (bc : r b c) (ca : r c a)
    (nab : ¬Twins G a b) (nac : ¬Twins G a c)
    (x : Fin n) (ax : G.Adj a x) : x = b ∨ x = c := by
  by_contra! hn
  have e := (h.edge a b).mpr (.inl ab)
  have f := (h.edge a c).mpr (.inr ca)
  have g := (h.edge b c).mpr (.inl bc)
  rcases (h.edge a x).mp ax with rx | xr
  · exact nac (shared_neighbor d f e g.symm ax (h.chord ca rx) hn.1.symm)
  · exact nab (shared_neighbor d e f g ax (h.chord xr ab).symm hn.2.symm)

theorem triangle (d : G.maxDegree ≤ 3) (h : LocalOrder G r)
    {a b c : Fin n} (ab : r a b) (bc : r b c) (ca : r c a) :
    Twins G a b ∨ Twins G b c ∨ Twins G c a := by
  by_contra! hn
  obtain ⟨ha, hb, hc⟩ := hn
  apply ha
  intro x
  constructor
  · rintro (rfl | ax)
    · exact .inr ((h.edge _ _).mpr (.inr ab))
    rcases triangle_side d h ab bc ca ha (fun t => hc fun y => (t y).symm) x ax with rfl | rfl
    exacts [.inl rfl, .inr ((h.edge _ _).mpr (.inl bc))]
  · rintro (rfl | bx)
    · exact .inr ((h.edge _ _).mpr (.inl ab))
    rcases triangle_side d h bc ca ab hb (fun t => ha fun y => (t y).symm) x bx with rfl | rfl
    exacts [.inr ((h.edge _ _).mpr (.inr ca)), .inl rfl]

theorem orient (d : G.maxDegree ≤ 3) (h : LocalOrder G r) : IsComparability G := by
  let C := fun a => {x | a = x ∨ G.Adj a x}
  let pick (s : Set (Fin n)) (hs : ∃ a, C a = s) := hs.choose
  let p := fun a => pick (C a) ⟨a, rfl⟩
  have hp (a) : C (p a) = C a := Exists.choose_spec (show ∃ b, C b = C a from ⟨a, rfl⟩)
  have key {a b} (ht : Twins G (p a) (p b)) : p a = p b := by
    have e : C a = C b := (hp a).symm.trans ((Set.ext ht).trans (hp b))
    unfold p
    congr 1
  have link (a b) : (a = b ∨ G.Adj a b) ↔ (p a = p b ∨ G.Adj (p a) (p b)) := by
    have f (x y) : (p x = y ∨ G.Adj (p x) y) ↔ (x = y ∨ G.Adj x y) :=
      Set.ext_iff.mp (hp x) y
    have swap (x y) : (x = y ∨ G.Adj x y) ↔ (y = x ∨ G.Adj y x) :=
      or_congr eq_comm (G.adj_comm x y)
    rw [← f a b, swap (p a) b, ← f b (p a), swap (p b)]
  have ne {x y} (e : r x y) : x ≠ y := ((h.edge _ _).mpr (.inl e)).ne
  refine ⟨fun a b => r (p a) (p b) ∨ p a = p b ∧ a < b, ?_, ?_⟩
  · refine @IsStrictOrder.mk _ _ ?_ ?_
    · exact ⟨fun a e => e.elim (fun t => h.asym t t) (fun t => lt_irrefl _ t.2)⟩
    · constructor
      intro a b c x y
      rcases x with x | ⟨e, u⟩ <;> rcases y with y | ⟨f, v⟩
      · left
        rcases (h.edge _ _).mp (h.chord x y) with z | z
        · exact z
        rcases triangle d h x y z with t | t | t
        exacts [False.elim (ne x (key t)), False.elim (ne y (key t)), False.elim (ne z (key t))]
      · exact .inl (f ▸ x : r (p a) (p c))
      · left
        rwa [e]
      · exact .inr ⟨e.trans f, lt_trans u v⟩
  · intro a b
    have w := link a b
    rw [h.edge (p a) (p b)] at w
    by_cases e : a = b
    · subst b
      simp [show ¬r (p a) (p a) from fun t => h.asym t t]
    have l := lt_or_gt_of_ne e
    rw [or_iff_right e] at w
    simp only [w, @eq_comm _ (p b) (p a)]
    tauto

end Subcubic

namespace Subcubic
open OMA.S_mo_72775
open scoped Classical

variable {α : Type} [Fintype α] (R : α → α → Prop)

def rounds : ℕ → α → α → Prop
  | 0, x, y => x = y
  | t+1, x, y => rounds t x y ∨ ∃ z, R x z ∧ rounds t z y

theorem stable (x y : α) (h : R x y) {z : α}
    (e : rounds R (Fintype.card α) y z) : rounds R (Fintype.card α) x z := by
  let s (t : ℕ) := Finset.univ.filter fun w => rounds R t w z
  have mem (w t) : w ∈ s t ↔ rounds R t w z := by simp [s]
  have inc (t) : s t ⊆ s (t+1) := by
    intro w hw
    rw [mem, rounds]
    exact .inl ((mem w t).mp hw)
  have fix (t) (ht : s t = s (t+1)) : s (t+1) = s (t+2) := by
    have he (w) : rounds R t w z ↔ rounds R (t+1) w z := by rw [← mem, ht, mem]
    ext w
    rw [mem, mem]
    conv_lhs => rw [rounds]
    conv_rhs => rw [rounds]
    simp only [he]
  have growth (t) (ht : s t ≠ s (t+1)) : t < (s t).card := by
    induction t with
    | zero => exact Finset.card_pos.mpr ⟨z, by rw [mem, rounds]⟩
    | succ t ih =>
      have hn : s t ≠ s (t+1) := mt (fix t) ht
      exact Nat.succ_lt_succ (ih hn) |>.trans_le
          (Finset.card_lt_card (ssubset_of_subset_of_ne (inc t) hn))
  have eq : s (Fintype.card α) = s (Fintype.card α + 1) := by
    by_contra hn
    exact (growth _ hn).not_ge (Finset.card_le_univ _)
  rw [← mem, eq, mem, rounds]
  exact .inr ⟨y, h, e⟩

noncomputable def tag (x : α) : Fin (Fintype.card α) :=
  let s := Finset.univ.filter (rounds R (Fintype.card α) x)
  (s.image (Fintype.equivFin α)).min' (by
    refine ⟨_, Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩⟩
    suffices ∀ t, rounds R t x x from this _
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [rounds]; exact .inl ih)

theorem tag_same {x y : α} (a : R x y) (b : R y x) : tag R x = tag R y := by
  have e : rounds R (Fintype.card α) x = rounds R (Fintype.card α) y :=
    funext fun _ => propext ⟨stable R y x b, stable R x y a⟩
  unfold tag
  simp only [e]

theorem tag_mem (x : α) :
    rounds R (Fintype.card α) x ((Fintype.equivFin α).symm (tag R x)) := by
  unfold tag
  dsimp only
  generalize_proofs h
  obtain ⟨w, hw, ew⟩ := Finset.mem_image.mp (Finset.min'_mem _ h)
  rw [← ew, Equiv.symm_apply_apply]
  exact (Finset.mem_filter.mp hw).2

variable {n : ℕ} (G : SimpleGraph (Fin n))

def force (p q : Fin n × Fin n) : Prop :=
  G.Adj p.1 p.2 ∧ G.Adj q.1 q.2 ∧
    ((p.1 = q.1 ∧ ¬G.Adj p.2 q.2) ∨ (p.2 = q.2 ∧ ¬G.Adj p.1 q.1))

def consistent : Prop :=
  ∀ a b, G.Adj a b → ¬rounds (force G) (n*n) (a,b) (b,a)

theorem forced {r : Fin n → Fin n → Prop} (o : LocalOrder G r)
    {p q} (e : force G p q) (u : r p.1 p.2) : r q.1 q.2 := by
  rcases (o.edge _ _).mp e.2.1 with h | h
  · exact h
  rcases e.2.2 with ⟨f,g⟩ | ⟨f,g⟩
  · rw [← f] at h
    exact (g (o.chord h u).symm).elim
  · rw [← f] at h
    exact (g (o.chord u h)).elim

theorem invariant {r : Fin n → Fin n → Prop} (o : LocalOrder G r)
    {p q} {t} (e : rounds (force G) t p q) : r p.1 p.2 ↔ r q.1 q.2 := by
  induction t generalizing p with
  | zero => rw [rounds] at e; rw [e]
  | succ t ih =>
    rw [rounds] at e
    rcases e with e | ⟨z,f,g⟩
    · exact ih e
    have rev : force G z p := by
      refine ⟨f.2.1, f.1, ?_⟩
      rcases f.2.2 with ⟨a,b⟩ | ⟨a,b⟩
      · exact .inl ⟨a.symm, fun h => b h.symm⟩
      · exact .inr ⟨a.symm, fun h => b h.symm⟩
    exact Iff.trans ⟨forced G o f, forced G o rev⟩ (ih g)

theorem recognition (d : G.maxDegree ≤ 3) : IsComparability G ↔ consistent G := by
  constructor
  · rintro ⟨r, s, e⟩ a b ab f
    have o : LocalOrder G r :=
      ⟨e, fun u v => s.irrefl _ (s.trans _ _ _ u v),
       fun u v => (e _ _).mpr (.inl (s.trans _ _ _ u v))⟩
    have w : r a b ↔ r b a := invariant G o f
    rcases (e _ _).mp ab with u | u
    exacts [o.asym u (w.mp u), o.asym u (w.mpr u)]
  · intro h
    let T (a b : Fin n) := tag (force G) (a,b)
    have neq (a b) (ab : G.Adj a b) : T a b ≠ T b a := by
      intro e
      have f := tag_mem (force G) (a,b)
      have g := tag_mem (force G) (b,a)
      change tag (force G) (a,b) = tag (force G) (b,a) at e
      rw [e] at f
      have aux : ∀ {t p q}, rounds (force G) t p q →
          ∀ {w}, rounds (force G) (Fintype.card (Fin n × Fin n)) p w →
          rounds (force G) (Fintype.card (Fin n × Fin n)) q w := by
        intro t p q pq w pw
        induction t generalizing p with
        | zero => rw [rounds] at pq; rwa [← pq]
        | succ t ih =>
          rw [rounds] at pq
          rcases pq with pq | ⟨z,i,j⟩
          · exact ih pq pw
          apply ih j
          apply stable _ _ _ _ pw
          refine ⟨i.2.1, i.1, ?_⟩
          rcases i.2.2 with ⟨u,v⟩ | ⟨u,v⟩
          · exact .inl ⟨u.symm, fun l => v l.symm⟩
          · exact .inr ⟨u.symm, fun l => v l.symm⟩
      have back : ∀ {t p q}, rounds (force G) t p q →
          rounds (force G) (Fintype.card (Fin n × Fin n)) q (b,a) →
          rounds (force G) (Fintype.card (Fin n × Fin n)) p (b,a) := by
        intro t p q pq w
        induction t generalizing p with
        | zero => rw [rounds] at pq; rwa [pq]
        | succ t ih =>
          rw [rounds] at pq
          rcases pq with pq | ⟨z,i,j⟩
          · exact ih pq
          exact stable _ _ _ i (ih j)
      have self (t) : rounds (force G) t (b,a) (b,a) := by
        induction t with
        | zero => rfl
        | succ t ih => rw [rounds]; exact .inl ih
      apply h a b ab
      simpa using back f (aux g (self _))
    apply orient d (r := fun a b => G.Adj a b ∧ T a b < T b a)
    constructor
    · intro a b
      constructor
      · intro ab
        exact (lt_or_gt_of_ne (neq a b ab)).imp (fun u => ⟨ab,u⟩) (fun u => ⟨ab.symm,u⟩)
      · exact fun e => e.elim And.left (fun u => u.1.symm)
    · exact fun u v => u.2.not_gt v.2
    · intro a b c u v
      by_contra w
      have i : T a b = T c b := tag_same (force G)
        ⟨u.1,v.1.symm,.inr ⟨rfl,w⟩⟩ ⟨v.1.symm,u.1,.inr ⟨rfl,fun t => w t.symm⟩⟩
      have j : T b a = T b c := tag_same (force G)
        ⟨u.1.symm,v.1,.inl ⟨rfl,w⟩⟩ ⟨v.1,u.1.symm,.inl ⟨rfl,fun t => w t.symm⟩⟩
      exact v.2.not_ge (by rw [← i, ← j]; exact u.2.le)

end Subcubic

namespace Subcubic
open OMA.S_mo_72775
open scoped Classical

def size (x : Bits) := (x.takeWhile id).length

theorem size_prefix (n : ℕ) (l : Bits) :
    size (List.replicate n true ++ false :: l) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold size at *
    rw [List.replicate_succ, List.cons_append, List.takeWhile_cons]
    simp

theorem matrix_entry {m n : ℕ} (A : Fin m → Fin n → Bool) (i : Fin m) (j : Fin n) :
    (List.ofFn fun u => List.ofFn (A u)).flatten[i.val*n+j.val]? = some (A i j) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    cases i using Fin.cases with
    | zero =>
      rw [List.getElem?_append_left (by simp)]
      simp [j.isLt]
    | succ i =>
      rw [Fin.val_succ, Nat.succ_mul, List.getElem?_append_right (by simp; omega)]
      rw [List.length_ofFn, show i.val*n+n+j.val-n = i.val*n+j.val by omega]
      exact ih (fun k => A k.succ) i

def parse (x : Bits) (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j => (x.drop (n+1))[i.val*n+j.val]? = some true

variable {n : ℕ} (G : SimpleGraph (Fin n))

theorem parsed : parse (encodeGraph G) n = G := by
  let A (i j : Fin n) := decide (G.Adj i j)
  have drop : (encodeGraph G).drop (n+1) = (List.ofFn fun u => List.ofFn (A u)).flatten := by
    let pre := List.replicate n true ++ [false]
    have le : pre.length = n+1 := by simp [pre]
    rw [← le]
    exact List.drop_left
  ext i j
  rw [parse, SimpleGraph.fromRel_adj, drop, matrix_entry, matrix_entry]
  simp only [A, Option.some.injEq, decide_eq_true_eq]
  exact ⟨fun h => h.2.elim id SimpleGraph.Adj.symm, fun h => ⟨h.ne, .inl h⟩⟩

theorem encoded_size : size (encodeGraph G) = n := by
  rw [encodeGraph, List.append_assoc]
  exact size_prefix _ _

theorem space : n ≤ (encodeGraph G).length := by
  simp only [encodeGraph, List.length_append, List.length_replicate]
  omega

def legal (x : Bits) (H : SimpleGraph (Fin n)) : Prop :=
  x = encodeGraph H ∧ H.maxDegree = 3 ∧ consistent H

theorem legal_iff (x : Bits) (k : ℕ) :
    GraphCount x k ↔
    legal x (parse x (size x)) ∧
    k = Nat.card {s : Set (Fin (size x)) // (parse x (size x)).IsIndepSet s} := by
  constructor
  · rintro ⟨m, H, rfl, hc, hd, rfl⟩
    rw [encoded_size, parsed]
    exact ⟨⟨rfl, hd, (recognition H hd.le).mp hc⟩, rfl⟩
  · rintro ⟨⟨he, hd, hc⟩, hk⟩
    exact ⟨_, _, he, (recognition _ hd.le).mpr hc, hd, hk⟩

theorem unique_count {x k j} (a : GraphCount x k) (b : GraphCount x j) : k = j :=
  ((legal_iff _ _).mp a).2.trans ((legal_iff _ _).mp b).2.symm

theorem oracle_eq {x k} (h : GraphCount x k) : graphOracle x = some (Nat.bits k) := by
  have e : ∃ j, GraphCount x j := ⟨k, h⟩
  rw [graphOracle, dif_pos e, unique_count e.choose_spec h]

end Subcubic

namespace Subcubic
open OMA.S_mo_72775
open scoped Classical
variable {n m : ℕ}

def selected (n : ℕ) (w : Bits) : Set (Fin n) := {i | w[i.val]? = some true}

noncomputable def padded (m : ℕ) (s : Set (Fin n)) (i : Fin m) : Bool :=
  if h : i.val < n then decide (⟨i.val, h⟩ ∈ s) else false

theorem unpack (h : n ≤ m) (s : Set (Fin n)) :
    selected n (List.ofFn (padded m s)) = s := by
  ext i
  have le := i.isLt.trans_le h
  simp [selected, List.getElem?_ofFn, le, padded]

noncomputable def verify (x w : Bits) : Bool :=
  let G := parse x (size x)
  let s := selected (size x) w
  decide (legal x G ∧ G.IsIndepSet s ∧ w = List.ofFn (padded x.length s))

noncomputable def total (x : Bits) : ℕ :=
  Nat.card {w : Fin x.length → Bool // verify x (List.ofFn w) = true}

theorem verify_iff (x : Bits) (w : Fin x.length → Bool) :
    verify x (List.ofFn w) = true ↔
      legal x (parse x (size x)) ∧
      (parse x (size x)).IsIndepSet (selected (size x) (List.ofFn w)) ∧
      w = padded x.length (selected (size x) (List.ofFn w)) := by
  simp [verify, List.ofFn_inj]

theorem total_count {x k} (h : GraphCount x k) : total x = k := by
  obtain ⟨l, eq⟩ := (legal_iff _ _).mp h
  have le : size x ≤ x.length := (space (parse x (size x))).trans (congrArg List.length l.1.symm).le
  rw [eq]
  apply Nat.card_congr
  exact {
    toFun := fun w => ⟨_, ((verify_iff _ _).mp w.2).2.1⟩
    invFun := fun s => ⟨padded x.length s.val,
      (verify_iff _ _).mpr (by rw [unpack le]; exact ⟨l, s.property, rfl⟩)⟩
    left_inv := fun w => Subtype.ext ((verify_iff _ _).mp w.2).2.2.symm
    right_inv := fun s => Subtype.ext (unpack le s.val)
  }

theorem total_zero (x) (h : ¬∃ k, GraphCount x k) : total x = 0 := by
  have emp : IsEmpty {w : Fin x.length → Bool // verify x (List.ofFn w) = true} := by
    constructor
    intro w
    exact h ⟨_, (legal_iff _ _).mpr ⟨((verify_iff _ _).mp w.2).1, rfl⟩⟩
  unfold total
  simp

def VerifierRuns : Prop :=
  ∃ (M : Machine) (t : Polynomial ℕ), ∀ x w : Bits,
    w.length = x.length →
    run M (fun _ => none) (t.eval x.length) x w = some [verify x w]

theorem membership (h : VerifierRuns) :
    ∃ f : Bits → ℕ, InSharpP f ∧
      (∀ x k, GraphCount x k → f x = k) ∧
      (∀ x, (¬ ∃ k, GraphCount x k) → f x = 0) := by
  obtain ⟨M,t,ht⟩ := h
  refine ⟨total, ⟨M, Polynomial.X, t, verify, ?_⟩, fun _ _ => total_count, total_zero⟩
  intro x
  rw [Polynomial.eval_X]
  exact ⟨ht x, rfl⟩

end Subcubic

namespace StackCode
open OMA.S_mo_72775

abbrev Store := Fin 3 → Bits
abbrev Heads := Fin 3 → Option Bool
abbrev Oracle := Bits → Option Bits
def tops (s : Store) : Heads := fun i => (s i).head?

structure Code where
  Label : Type
  finite : Fintype Label
  start : Label
  emit : ∀ {Q : Type}, (Label → Q) → Q → Label → Heads → Instruction Q

def Installs (M : Machine) (p : Code) (loc : p.Label → Fin M.states)
    (out : Fin M.states) : Prop :=
  ∀ i h, M.step (loc i) h = p.emit loc out i h

def Runs (p : Code) (o : Oracle) (s t : Store) (k : ℕ) : Prop :=
  ∀ (M : Machine) (loc : p.Label → Fin M.states) (out : Fin M.states),
    Installs M p loc out → ∀ n,
      execute M o (n+k) (loc p.start) s = execute M o n out t

noncomputable def index (p : Code) :
    Option p.Label ≃ Fin (@Fintype.card (Option p.Label) (by letI := p.finite; infer_instance)) :=
  letI := p.finite
  Fintype.equivFin _

noncomputable def compile (p : Code) : Machine where
  states := by letI := p.finite; exact Fintype.card (Option p.Label)
  start := index p (some p.start)
  step q h := match (index p).symm q with
    | none => .halt
    | some i => p.emit (fun j => index p (some j)) (index p none) i h

variable {p q : Code} {s t u : Store} {k l : ℕ} {o : Oracle}

theorem correct (p : Code) (x w : Bits) (h : Runs p o ![x,w,[]] t k)
    {fuel} (hf : k < fuel) : run (compile p) o fuel x w = some (t 2) := by
  let loc : p.Label → Fin (compile p).states := fun j => index p (some j)
  let out : Fin (compile p).states := index p none
  have a : Installs (compile p) p loc out := by
    intro i b
    simp only [compile, loc, out, Equiv.symm_apply_apply]
  have b : (compile p).step out (tops t) = .halt := by
    simp only [compile, out, Equiv.symm_apply_apply]
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hf
  change execute (compile p) o fuel (loc p.start) ![x,w,[]] = _
  rw [show fuel = j+1+k by omega, h _ loc out a, execute]
  unfold tops at b
  rw [b]

def atom (a : ∀ {Q : Type}, Heads → Q → Instruction Q) : Code where
  Label := Unit
  finite := inferInstance
  start := ()
  emit _ out _ h := a h out

def push (i : Fin 3) (b : Heads → Bool) := atom fun h out => .push i (b h) out
def pop (i : Fin 3) := atom fun _ out => .pop i out
def ask := atom fun _ out => .query out

theorem push_runs (i b) : Runs (push i b) o s
    (Function.update s i (b (tops s) :: s i)) 1 := by
  intro M loc out a n
  rw [execute, a]
  rfl

theorem pop_runs (i) : Runs (pop i) o s (Function.update s i (s i).tail) 1 := by
  intro M loc out a n
  rw [execute, a]
  rfl

theorem ask_runs {ans} (h : o (s 2) = some ans) :
    Runs ask o s (Function.update s 2 ans) 1 := by
  intro M loc out a n
  rw [execute, a]
  simp only [ask, atom, h]

def seq (p q : Code) : Code where
  Label := p.Label ⊕ q.Label
  finite := by letI := p.finite; letI := q.finite; infer_instance
  start := .inl p.start
  emit loc out i h := match i with
    | .inl j => p.emit (fun r => loc (.inl r)) (loc (.inr q.start)) j h
    | .inr j => q.emit (fun r => loc (.inr r)) out j h

theorem Runs.seq (a : Runs p o s t k) (b : Runs q o t u l) :
    Runs (StackCode.seq p q) o s u (k+l) := by
  intro M loc out e n
  have f := a M (fun i => loc (Sum.inl i)) (loc (Sum.inr q.start))
    (fun i h => e (Sum.inl i) h) (n+l)
  have g := b M (fun i => loc (Sum.inr i)) out (fun i h => e (Sum.inr i) h) n
  rw [show n+(k+l) = n+l+k by omega]
  exact f.trans g

end StackCode

namespace StackCode
open OMA.S_mo_72775

variable {o : Oracle} {s t u : Store} {p q : Code} {k l : ℕ}

def test (b : Heads → Bool) {Q : Type} (mid yes no : Q) (i : Bool) (h : Heads) :
    Instruction Q :=
  if i then .pop 0 (if h 0 = some true then yes else no) else .push 0 (b h) mid

theorem test_runs {M : Machine} {start mid yes no : Fin M.states}
    (b : Heads → Bool) (a : ∀ h, M.step start h = test b mid yes no false h)
    (c : ∀ h, M.step mid h = test b mid yes no true h) (n : ℕ) :
    execute M o (n+2) start s = execute M o n (if b (tops s) then yes else no) s := by
  rw [execute, a]
  simp only [test, Bool.false_eq_true, ↓reduceIte]
  rw [execute, c]
  simp [test]
  rfl

def branch (b : Heads → Bool) (p q : Code) : Code where
  Label := Bool ⊕ (p.Label ⊕ q.Label)
  finite := by letI := p.finite; letI := q.finite; infer_instance
  start := .inl false
  emit loc out i h := match i with
    | .inl j => test b (loc (.inl true)) (loc (.inr (.inl p.start))) (loc (.inr (.inr q.start))) j h
    | .inr (.inl j) => p.emit (fun r => loc (.inr (.inl r))) out j h
    | .inr (.inr j) => q.emit (fun r => loc (.inr (.inr r))) out j h

theorem branch_runs {b : Heads → Bool} (a : Runs (if b (tops s) then p else q) o s t k) :
    Runs (branch b p q) o s t (k+2) := by
  intro M loc out e n
  rw [← Nat.add_assoc]
  refine (test_runs (s := s) (o := o) (M := M) (start := loc (Sum.inl false))
    (mid := loc (Sum.inl true)) (yes := loc (Sum.inr (Sum.inl p.start)))
    (no := loc (Sum.inr (Sum.inr q.start))) b (e _) (e _) (n+k)).trans ?_
  split at a
  · rename_i h
    rw [if_pos h]
    exact a M (fun i => loc (Sum.inr (Sum.inl i))) out (fun i => e _) n
  · rename_i h
    rw [if_neg h]
    exact a M (fun i => loc (Sum.inr (Sum.inr i))) out (fun i => e _) n

def loop (b : Heads → Bool) (p : Code) : Code where
  Label := Bool ⊕ p.Label
  finite := by letI := p.finite; infer_instance
  start := .inl false
  emit loc out i h := match i with
    | .inl j => test b (loc (.inl true)) (loc (.inr p.start)) out j h
    | .inr j => p.emit (fun r => loc (.inr r)) (loc (.inl false)) j h

theorem stop {b : Heads → Bool} (h : b (tops s) = false) : Runs (loop b p) o s s 2 := by
  intro M loc out e n
  refine (test_runs (s := s) (o := o) (M := M) (start := loc (Sum.inl false))
    (mid := loc (Sum.inl true)) (yes := loc (Sum.inr p.start))
    (no := out) b (e _) (e _) n).trans ?_
  simp [h]

theorem repeat_step {b : Heads → Bool} (h : b (tops s) = true)
    (a : Runs p o s t k) (c : Runs (loop b p) o t u l) :
    Runs (loop b p) o s u (k+l+2) := by
  intro M loc out e n
  rw [show n+(k+l+2) = n+l+k+2 by omega]
  refine (test_runs (s := s) (o := o) (M := M) (start := loc (Sum.inl false))
    (mid := loc (Sum.inl true)) (yes := loc (Sum.inr p.start))
    (no := out) b (e _) (e _) (n+l+k)).trans ?_
  rw [if_pos h]
  exact (a M (fun i => loc (Sum.inr i)) (loc (Sum.inl false))
    (fun i => e (Sum.inr i)) (n+l)).trans (c M loc out e n)

end StackCode

namespace StackCode
open OMA.S_mo_72775
variable {o : Oracle} {a b c : Bits}

def transfer (i j : Fin 3) : Code :=
  StackCode.seq (push j (fun h => (h i).getD false)) (pop i)

theorem transfer01 (v : Bool) : Runs (transfer 0 1) o ![v::a,b,c] ![a,v::b,c] 2 := by
  have p := (push_runs (o := o) (s := ![v::a,b,c]) 1 (fun h => (h 0).getD false)).seq
    (pop_runs 0)
  have eq : Function.update (Function.update (![v::a,b,c] : Store) 1 (v::b)) 0 a =
      ![a,v::b,c] := by funext i; fin_cases i <;> rfl
  rw [← eq]
  exact p

theorem transfer10 (v : Bool) : Runs (transfer 1 0) o ![a,v::b,c] ![v::a,b,c] 2 := by
  have p := (push_runs (o := o) (s := ![a,v::b,c]) 0 (fun h => (h 1).getD false)).seq
    (pop_runs 1)
  have eq : Function.update (Function.update (![a,v::b,c] : Store) 0 (v::a)) 1 b =
      ![v::a,b,c] := by funext i; fin_cases i <;> rfl
  rw [← eq]
  exact p

def restore := loop (fun h => (h 1).isSome) (transfer 1 0)

theorem restore_runs : Runs restore o ![a,b,c] ![b.reverse ++ a,[],c] (4*b.length+2) := by
  induction b generalizing a with
  | nil => exact stop rfl
  | cons v b ih =>
    have e := repeat_step (b := fun h => (h 1).isSome) rfl
      (transfer10 (o := o) (a := a) (b := b) (c := c) v) (ih (a := v::a))
    rw [show 4*(v::b).length+2 = 2+(4*b.length+2)+2 by rw [List.length_cons]; omega]
    simpa [restore] using e

def pairs : Bits → Bits
  | [] => []
  | v :: rest => true :: v :: pairs rest

def word (x : Bits) := pairs x ++ [false]

def tape (xs : List Bits) : Bits := (xs.map word).flatten

def more (h : Heads) := (h 0).getD false

def seekEnd := loop more (StackCode.seq (transfer 0 1) (transfer 0 1))

theorem seek_runs (x : Bits) : Runs seekEnd o ![word x ++ a,b,c]
    ![false :: a,(pairs x).reverse ++ b,c] (6*x.length+2) := by
  induction x generalizing b with
  | nil => exact stop rfl
  | cons v x ih =>
    have e := repeat_step (b := more) rfl
      ((transfer01 (o := o) (a := v::(word x ++ a)) (b := b) (c := c) true).seq
        (transfer01 v)) (ih (b := v::true::b))
    rw [show 6*(v::x).length+2 = (2+2)+(6*x.length+2)+2 by rw [List.length_cons]; omega]
    simpa [seekEnd,word,pairs] using e


def skip : Code := StackCode.seq (push 0 (fun _ => false)) (pop 0)

theorem skip_runs {s : Store} : Runs skip o s s 2 := by
  have h := (push_runs (o := o) (s := s) 0 (fun _ => false)).seq (pop_runs 0)
  simpa [skip] using h

def scan : ℕ → Code
  | 0 => skip
  | n+1 => StackCode.seq (StackCode.seq seekEnd (transfer 0 1)) (scan n)

theorem word_length (x : Bits) : (word x).length = 2*x.length+1 := by
  have e : (pairs x).length = 2*x.length := by
    induction x with
    | nil => rfl
    | cons v x ih => simp [pairs,ih,Nat.mul_succ]
  simp [word,e]

theorem scan_runs (xs : List Bits) :
    Runs (scan xs.length) o ![tape xs ++ a,b,c] ![a,(tape xs).reverse ++ b,c]
      (3*(tape xs).length + xs.length + 2) := by
  induction xs generalizing b with
  | nil => exact skip_runs
  | cons x xs ih =>
    have e := ((seek_runs (o := o) (a := tape xs ++ a) (b := b) (c := c) x).seq
      (transfer01 false)).seq (ih (b := false :: ((pairs x).reverse ++ b)))
    have r : tape (x::xs) = word x ++ tape xs := rfl
    rw [r,List.length_append,word_length,List.length_cons,scan]
    rw [show 3*(2*x.length+1+(tape xs).length)+(xs.length+1)+2 =
      (6*x.length+2+2)+(3*(tape xs).length+xs.length+2) by omega]
    simpa [word] using e

def focus (i : ℕ) (p : Code) := StackCode.seq (StackCode.seq (scan i) p) restore

theorem focus_runs {p : Code} {k : ℕ} {x y d : Bits} (xs : List Bits)
    (h : Runs p o ![x,(tape xs).reverse,c] ![y,(tape xs).reverse,d] k) :
    Runs (focus xs.length p) o ![tape xs ++ x,[],c] ![tape xs ++ y,[],d]
      (7*(tape xs).length + xs.length + k + 4) := by
  have w := scan_runs (o := o) (a := x) (b := []) (c := c) xs
  rw [List.append_nil] at w
  have e := (w.seq h).seq restore_runs
  rw [List.reverse_reverse,List.length_reverse] at e
  rw [show 7*(tape xs).length + xs.length + k + 4 =
    (3*(tape xs).length+xs.length+2+k)+(4*(tape xs).length+2) by omega]
  exact e

end StackCode

namespace StackCode
open OMA.S_mo_72775

variable {a b c : Bits} {o : Oracle} {x : Bool}

theorem cons_zero (v : Heads → Bool) :
    Runs (push 0 v) o ![a,b,c] ![v (tops ![a,b,c]) :: a,b,c] 1 := by
  have e : Function.update (![a,b,c] : Store) 0 (v (tops ![a,b,c]) :: a) =
      ![v (tops ![a,b,c]) :: a,b,c] := by funext i; fin_cases i <;> rfl
  rw [← e]
  exact push_runs _ _

theorem tail_zero : Runs (pop 0) o ![x::a,b,c] ![a,b,c] 1 := by
  have e : Function.update (![x::a,b,c] : Store) 0 a = ![a,b,c] := by
    funext i; fin_cases i <;> rfl
  rw [← e]
  exact pop_runs _

theorem save (v : Heads → Bool) :
    Runs (push 2 v) o ![a,b,c] ![a,b,v (tops ![a,b,c])::c] 1 := by
  have e : Function.update (![a,b,c] : Store) 2 (v (tops ![a,b,c])::c) =
      ![a,b,v (tops ![a,b,c])::c] := by funext i; fin_cases i <;> rfl
  rw [← e]
  exact push_runs _ _

theorem discard : Runs (pop 2) o ![a,b,x::c] ![a,b,c] 1 := by
  have e : Function.update (![a,b,x::c] : Store) 2 c = ![a,b,c] := by
    funext i; fin_cases i <;> rfl
  rw [← e]
  exact pop_runs _

def writeBit (i : ℕ) (v : Bool) :=
  focus i (StackCode.seq (push 0 (fun _ => v)) (push 0 (fun _ => true)))

def readBit (i : ℕ) := focus i
  (StackCode.seq (pop 0) (StackCode.seq (push 2 more) (pop 0)))

def nonemptyBit (i : ℕ) := focus i (push 2 more)

def overhead (xs : List Bits) := 7*(tape xs).length + xs.length + 4

variable (xs ys : List Bits) (v : Bool)

theorem write_runs :
    Runs (writeBit xs.length v) o ![tape (xs ++ a::ys),[],c] ![tape (xs ++ (v::a)::ys),[],c]
      (overhead xs + 2) := by
  have e := focus_runs (o := o) (x := word a ++ tape ys) (c := c) xs
    ((cons_zero (fun _ => v)).seq (cons_zero (fun _ => true)))
  rw [overhead, show 7*(tape xs).length+xs.length+4+2 =
    7*(tape xs).length+xs.length+(1+1)+4 by omega]
  simpa [writeBit,tape,word,pairs] using e

theorem read_runs :
    Runs (readBit xs.length) o ![tape (xs ++ (v::a)::ys),[],c] ![tape (xs ++ a::ys),[],v::c]
      (overhead xs + 3) := by
  have e := focus_runs (o := o) (x := true::v::(word a ++ tape ys)) (c := c) xs
    (tail_zero.seq ((save more).seq tail_zero))
  rw [overhead, show 7*(tape xs).length+xs.length+4+3 =
    7*(tape xs).length+xs.length+(1+(1+1))+4 by omega]
  simpa [readBit,tape,word,pairs,more,tops] using e

theorem nonempty_runs :
    Runs (nonemptyBit xs.length) o ![tape (xs ++ a::ys),[],c]
      ![tape (xs ++ a::ys),[],(!a.isEmpty)::c] (overhead xs + 1) := by
  have e := focus_runs (o := o) (x := word a ++ tape ys) (c := c) xs (save more)
  rw [overhead,show 7*(tape xs).length+xs.length+4+1 =
    7*(tape xs).length+xs.length+1+4 by omega]
  cases a <;> simpa [nonemptyBit,tape,word,pairs,more,tops] using e

end StackCode

namespace Counting
open Nat (fib)
open scoped Classical

def ok (a b : Bool) := ¬ (a = true ∧ b = true)

def path : (n : ℕ) → Bool → Bool → (Fin n → Bool) → Prop
  | 0, a, b, _ => ok a b
  | n+1, a, b, f => ok a (f 0) ∧ path n (f 0) b (fun i => f i.succ)

noncomputable def ways (n : ℕ) (a b : Bool) : ℕ :=
  ∑ f : Fin n → Bool, if path n a b f then 1 else 0

theorem ways_step (n : ℕ) (a b : Bool) :
    ways (n+1) a b = ways n false b + if a then 0 else ways n true b := by
  unfold ways
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)), Fintype.sum_prod_type,
    Fintype.sum_bool, add_comm]
  cases a <;> simp [path, Fin.consEquiv, ok]

theorem weights (n : ℕ) :
    ways n false false = fib (n+2) ∧ ways n false true = fib (n+1) ∧
    ways n true false = fib (n+1) ∧ ways n true true = fib n := by
  induction n with
  | zero => simp [ways, path, ok]
  | succ n ih =>
    obtain ⟨a,b,c,d⟩ := ih
    simp only [ways_step, Bool.false_eq_true, ↓reduceIte, a, b, c, d, add_zero]
    rw [Nat.fib_add_two (n := n+1), Nat.fib_add_two (n := n)]
    simp [add_comm]

theorem cassini (m : ℕ) :
    fib (2*m+1) ^ 2 = fib (2*m) * fib (2*m+2) + 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.mul_succ, Nat.fib_add_two (n := 2*m+2), Nat.fib_add_two (n := 2*m+1),
      Nat.fib_add_two (n := 2*m)]
    rw [Nat.fib_add_two] at ih
    nlinarith

def modulus (m : ℕ) := fib (2*m+2)

theorem grows (m : ℕ) : 2^m ≤ modulus m := by
  induction m with
  | zero => decide
  | succ m ih =>
    unfold modulus at *
    rw [pow_succ, Nat.mul_succ 2 m, Nat.fib_add_two (n := 2*m+2),
      Nat.fib_add_two (n := 2*m+1)]
    change _ ≤ fib (2*m+2) + (fib (2*m+1) + fib (2*m+2))
    omega

def inside (m : ℕ) := (2*m+1)+(2*m+1)+1

theorem equality_path (m : ℕ) (a b : Bool) :
    ways (inside m) a b ≡ (if a = b then 1 else 0) [MOD modulus m] := by
  let n := 2*m+1
  have z : fib (n+1) ≡ 0 [MOD modulus m] := Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  have e : fib (n+n+1) ≡ 1 [MOD modulus m] := by
    rw [Nat.fib_add, ← pow_two, show fib n ^ 2 = _ from cassini m]
    have h := ((Nat.ModEq.refl (fib (2*m))).mul z).add (Nat.ModEq.refl 1)
    simpa [n] using h.add (z.mul z)
  have f : fib (n+n+1+1) ≡ 0 [MOD modulus m] := by
    rw [show n+n+1+1 = n+(n+1)+1 by omega, Nat.fib_add]
    simpa using ((Nat.ModEq.refl (fib n)).mul z).add (z.mul (Nat.ModEq.refl (fib (n+1+1))))
  obtain ⟨ff,ft,tf,tt⟩ := weights (inside m)
  cases a <;> cases b
  · rw [ff, Nat.fib_add_two]
    exact e.add f
  · rw [ft]; exact f
  · rw [tf]; exact f
  · rw [tt]; exact e

end Counting

namespace Counting
open scoped Classical

variable {X Y I V : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype V]

noncomputable def mass (p : X → Prop) : ℕ := ∑ x, if p x then 1 else 0

theorem mass_card (p : X → Prop) : mass p = Nat.card {x // p x} := by
  rw [mass, Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.cast_id]

theorem mass_equiv {p : X → Prop} {q : Y → Prop} (e : X ≃ Y)
    (h : ∀ x, p x ↔ q (e x)) : mass p = mass q := by
  apply Fintype.sum_equiv e
  intro x
  simp only [h]

theorem indicator (p : I → Prop) :
    (if ∀ i, p i then 1 else 0 : ℕ) = ∏ i, if p i then 1 else 0 := by
  split
  · rename_i h
    simp [h]
  · rename_i h
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm

theorem fibers (p : X → Prop) (q : X → I → Y → Prop) :
    mass (fun w : X × (I → Y) => p w.1 ∧ ∀ i, q w.1 i (w.2 i)) =
    ∑ x, if p x then ∏ i, mass (q x i) else 0 := by
  unfold mass
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : p x
  · simp only [h, true_and, ↓reduceIte, indicator (I := I), Fintype.prod_sum]
  · simp [h]

theorem path_reduction (p : X → Prop) (a b : X → I → Bool) (m : ℕ) :
    mass (fun w : X × (I → Fin (inside m) → Bool) =>
      p w.1 ∧ ∀ i, path (inside m) (a w.1 i) (b w.1 i) (w.2 i)) ≡
      mass (fun x => p x ∧ ∀ i, a x i = b x i) [MOD modulus m] := by
  rw [fibers p (fun x i => path (inside m) (a x i) (b x i)), mass]
  apply Nat.ModEq.sum
  intro x _
  by_cases h : p x
  · simp only [h, true_and, ↓reduceIte]
    refine (Nat.ModEq.prod (s := Finset.univ) (fun i _ => equality_path m (a x i) (b x i))).trans ?_
    by_cases e : ∀ i, a x i = b x i
    · simp [e, Nat.ModEq]
    · rw [if_neg e]
      push Not at e
      obtain ⟨i,hi⟩ := e
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)]
  · simp [h, Nat.ModEq]

noncomputable def ind (G : SimpleGraph V) :=
  Nat.card {s : Set V // G.IsIndepSet s}

def valid (G : SimpleGraph V) (f : V → Bool) : Prop :=
  ∀ a b, G.Adj a b → ok (f a) (f b)

theorem count (G : SimpleGraph V) : ind G = mass (valid G) := by
  unfold ind
  rw [mass_card]
  apply Nat.card_congr
  exact {
    toFun := fun s => ⟨fun x => decide (x ∈ s.val), by
      intro a b e h
      exact s.2 (of_decide_eq_true h.1) (of_decide_eq_true h.2) e.ne e⟩
    invFun := fun f => ⟨{x | f.val x = true}, by
      intro a ha b hb _ e
      exact f.2 a b e ⟨ha,hb⟩⟩
    left_inv := by intro s; ext; simp
    right_inv := by intro f; ext; simp
  }

theorem ind_le (G : SimpleGraph V) : ind G ≤ 2 ^ Fintype.card V := by
  rw [ind, Nat.card_eq_fintype_card, ← Fintype.card_set]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

omit [Fintype V] in
theorem valid_rel (r : V → V → Prop) (ir : ∀ x, ¬ r x x) (f : V → Bool) :
    valid (SimpleGraph.fromRel r) f ↔ ∀ x y, r x y → ok (f x) (f y) := by
  constructor
  · exact fun h x y e => h x y ⟨fun t => ir x (t ▸ e), .inl e⟩
  · intro h x y e
    rcases e.2 with t | t
    · exact h _ _ t
    exact fun z => h y x t z.symm

end Counting

namespace Counting
open scoped Classical

variable {V I : Type} (G : SimpleGraph V) (C : I → V → Prop) (k : ℕ)

def rel : V ⊕ (I × Fin k) → V ⊕ (I × Fin k) → Prop
  | .inl x, .inl y => G.Adj x y
  | .inl x, .inr (i, _) => C i x
  | .inr _, _ => False

def pack := SimpleGraph.fromRel (rel G C k)

def hit (x : V → Bool) (i : I) : Prop := ∃ v, C i v ∧ x v = true

def free (x : V → Bool) (i : I) (f : Fin k → Bool) : Prop :=
  hit C x i → f = fun _ => false

theorem free_mass (x : V → Bool) (i : I) :
    mass (free C k x i) = if hit C x i then 1 else 2^k := by
  by_cases h : hit C x i
  · simp [mass, free, h]
  · simp [mass, free, h]

def splitWords (V I J : Type) :
    (V ⊕ (I × J) → Bool) ≃ (V → Bool) × (I → J → Bool) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.curry _ _ _))

theorem pack_valid (f : V ⊕ (I × Fin k) → Bool) :
    valid (pack G C k) f ↔
    valid G (fun x => f (.inl x)) ∧
      ∀ i, free C k (fun x => f (.inl x)) i (fun j => f (.inr (i,j))) := by
  rw [pack, valid_rel _ (by rintro (x | x) <;> simp [rel])]
  constructor
  · intro h
    refine ⟨fun a b e => h (.inl a) (.inl b) e, ?_⟩
    rintro i ⟨v,hv,he⟩
    funext j
    exact Bool.eq_false_iff.mpr fun e => h (.inl v) (.inr (i,j)) hv ⟨he,e⟩
  · rintro ⟨h,g⟩ (v | u) (w | ⟨i,j⟩) e
    · exact h _ _ e
    · intro z
      have bad := congrFun (g i ⟨v,e,z.1⟩) j
      exact Bool.noConfusion (z.2.symm.trans bad)
    · exact False.elim e
    · exact False.elim e

variable [Fintype V] [Fintype I]

noncomputable def solutions := mass fun x => valid G x ∧ ∀ i, hit C x i

theorem count_equiv {X : Type} [Fintype X] (e : (V → Bool) ≃ X)
    (p : X → Prop) (h : ∀ f, valid G f ↔ p (e f)) : ind G = mass p := by
  rw [count]
  exact mass_equiv e h

theorem packing :
    ind (pack G C k) ≡ solutions G C [MOD 2^k] := by
  have hf := fibers (valid G) (free C k)
  trans ∑ x, if valid G x then ∏ i, mass (free C k x i) else 0
  · have eqmod {a b : ℕ} (e : a = b) : a ≡ b [MOD 2^k] := congrArg (· % 2^k) e
    apply eqmod
    refine Eq.trans ?_ hf
    exact count_equiv _ (splitWords V I (Fin k)) _ (pack_valid G C k)
  unfold solutions mass
  apply Nat.ModEq.sum
  intro x _
  by_cases h : valid G x
  · simp only [h, true_and, ↓reduceIte]
    by_cases e : ∀ i, hit C x i
    · have l (i) : mass (free C k x i) = 1 := by rw [free_mass, if_pos (e i)]
      change (∏ i, mass (free C k x i)) ≡ _ [MOD 2^k]
      simp [l, e, Nat.ModEq]
    · rw [if_neg e, Nat.modEq_zero_iff_dvd]
      push Not at e
      obtain ⟨i,hi⟩ := e
      exact dvd_trans (show 2^k ∣ mass (free C k x i) by rw [free_mass, if_neg hi])
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  · simp [h, Nat.ModEq]

theorem unpacking : ind (pack G C (Fintype.card V + 1)) % 2^(Fintype.card V+1) =
    solutions G C := by
  have b : solutions G C ≤ 2^Fintype.card V := by
    rw [solutions, mass_card, Nat.card_eq_fintype_card]
    have e := Fintype.card_le_of_injective
      (fun x : {x // valid G x ∧ ∀ i, hit C x i} => x.val) Subtype.val_injective
    simpa [Fintype.card_fun] using e
  have lt : solutions G C < 2^(Fintype.card V+1) := by
    apply b.trans_lt
    rw [pow_succ]
    have : 0 < 2^Fintype.card V := by positivity
    omega
  exact Eq.trans (packing G C (Fintype.card V+1)) (Nat.mod_eq_of_lt lt)

end Counting

namespace Counting
open scoped Classical
open OMA.S_mo_72775
variable {V : Type} (G : SimpleGraph V)

def TwoColor (H : SimpleGraph V) : Prop :=
  ∃ c : V → Bool, ∀ a b, H.Adj a b → c a ≠ c b

theorem comparable {n} {H : SimpleGraph (Fin n)} (h : TwoColor H) : IsComparability H := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun a b => H.Adj a b ∧ c a = false, ?_, ?_⟩
  · refine @IsStrictOrder.mk _ _ ⟨fun a u => u.1.ne rfl⟩ ⟨?_⟩
    intro a b d u v
    exact (hc a b u.1 (u.2.trans v.2.symm)).elim
  · intro a b
    constructor
    · intro e
      have f := hc a b e
      cases ha : c a <;> cases hb : c b <;> simp_all [e.symm]
    exact fun e => e.elim And.left (fun u => u.1.symm)

abbrev Arc := {p : V × V // G.Adj p.1 p.2}

def ends (e : Arc G) (x : V) := x = e.val.1 ∨ x = e.val.2

def double (k : ℕ) := pack ⊥ (ends G) k

theorem double_color (k : ℕ) : TwoColor (double G k) := by
  refine ⟨Sum.isLeft, ?_⟩
  rintro (a|a) (b|b) h <;> simp [double, pack, SimpleGraph.fromRel_adj, rel] at *

def flipWords (V : Type) : (V → Bool) ≃ (V → Bool) where
  toFun x a := !(x a)
  invFun x a := !(x a)
  left_inv x := by ext; simp
  right_inv x := by ext; simp

theorem covers (x : V → Bool) :
    valid G x ↔ valid ⊥ (flipWords V x) ∧ ∀ e, hit (ends G) (flipWords V x) e := by
  constructor
  · intro h
    refine ⟨fun _ _ e => False.elim e, ?_⟩
    rintro ⟨⟨a,b⟩,e⟩
    by_cases f : x a = true
    · have u : x b = false := Bool.eq_false_iff.mpr fun g => h a b e ⟨f,g⟩
      exact ⟨b,.inr rfl,by simp [flipWords,u]⟩
    · exact ⟨a,.inl rfl,by simp [flipWords,f]⟩
  · rintro ⟨_,h⟩ a b e ⟨f,g⟩
    obtain ⟨v,hv,w⟩ := h ⟨(a,b),e⟩
    change v = a ∨ v = b at hv
    rcases hv with rfl | rfl
    · simp [flipWords,f] at w
    · simp [flipWords,g] at w

variable [Fintype V]

theorem to_bipartite :
    ind (double G (Fintype.card V+1)) % 2^(Fintype.card V+1) = ind G := by
  rw [double, unpacking]
  exact (count_equiv G (flipWords V) _ (covers G)).symm

end Counting

namespace Counting
open scoped Classical

variable {V I : Type} (C : I → V × Bool → Prop)

def satisfies (x : V → Bool) : Prop := ∀ i, ∃ v, C i (v, x v)

def polar (V : Type) : SimpleGraph (V × Bool) :=
  SimpleGraph.fromRel fun u v => u.1 = v.1

def req : V ⊕ I → V × Bool → Prop
  | .inl v, a => v = a.1
  | .inr i, a => C i a

def chooseBit (x : V → Bool) (a : V × Bool) := x a.1 == a.2

theorem code_ok (x : V → Bool) (h : satisfies C x) :
    valid (polar V) (chooseBit x) ∧ ∀ i, hit (req C) (chooseBit x) i := by
  constructor
  · rintro ⟨u,a⟩ ⟨v,b⟩ e ⟨f,g⟩
    simp only [chooseBit, beq_iff_eq] at f g
    have t : u = v := e.2.elim id Eq.symm
    subst v
    exact e.ne (Prod.ext rfl (f.symm.trans g))
  · rintro (v|i)
    · exact ⟨(v,x v),rfl,by simp [chooseBit]⟩
    obtain ⟨v,hv⟩ := h i
    exact ⟨(v,x v),hv,by simp [chooseBit]⟩

def decodeBit (f : V × Bool → Bool) (v : V) := f (v,true)

theorem decode_eq {f : V × Bool → Bool}
    (h : valid (polar V) f ∧ ∀ i, hit (req C) f i)
    (v : V) (b : Bool) (e : f (v,b) = true) : decodeBit f v = b := by
  cases b
  · exact Bool.eq_false_iff.mpr fun t =>
      h.1 (v,true) (v,false) ⟨by simp, .inl rfl⟩ ⟨t,e⟩
  · exact e

theorem decode_ok {f : V × Bool → Bool}
    (h : valid (polar V) f ∧ ∀ i, hit (req C) f i) : satisfies C (decodeBit f) := by
  intro i
  obtain ⟨⟨v,b⟩,c,e⟩ := h.2 (.inr i)
  exact ⟨v, by rw [decode_eq C h v b e]; exact c⟩

theorem encode_decode {f : V × Bool → Bool}
    (h : valid (polar V) f ∧ ∀ i, hit (req C) f i) : chooseBit (decodeBit f) = f := by
  funext ⟨v,b⟩
  rw [Bool.eq_iff_iff]
  simp only [chooseBit, beq_iff_eq]
  refine ⟨?_, decode_eq C h v b⟩
  intro hb
  obtain ⟨⟨w,c⟩,d,e⟩ := h.2 (.inl v)
  change v = w at d
  subst w
  rw [← hb, decode_eq C h v c e]
  exact e

theorem solutions_card {A J : Type} [Fintype A] (G : SimpleGraph A) (D : J → A → Prop) :
    solutions G D = Nat.card {x // valid G x ∧ ∀ i, hit D x i} :=
  mass_card _

theorem literal_count [Fintype V] :
    solutions (polar V) (req C) = Nat.card {x // satisfies C x} := by
  rw [solutions_card]
  apply Nat.card_congr
  exact {
    toFun := fun f => ⟨decodeBit f.val, decode_ok C f.2⟩
    invFun := fun x => ⟨chooseBit x.val, code_ok C _ x.2⟩
    left_inv := fun f => Subtype.ext (encode_decode C f.2)
    right_inv := by intro x; ext; simp [chooseBit,decodeBit]
  }

variable [Fintype V] [Fintype I]

def formulaGraph := pack (polar V) (req C) (Fintype.card (V × Bool)+1)

theorem cnf_to_ind :
    ind (formulaGraph C) % 2^(Fintype.card (V × Bool)+1) =
    Nat.card {x // satisfies C x} := by
  rw [formulaGraph, unpacking, literal_count]

theorem cnf_to_bipartite :
    let H := formulaGraph C
    let k := Fintype.card (V × Bool ⊕ ((V ⊕ I) × Fin (Fintype.card (V × Bool)+1))) + 1
    ind (double H k) % 2^k % 2^(Fintype.card (V × Bool)+1) =
      Nat.card {x // satisfies C x} := by
  dsimp only
  rw [to_bipartite, cnf_to_ind]

end Counting

namespace Counting
open scoped Classical
variable {A I : Type} (G : SimpleGraph A) (s t : I → A) (n : ℕ)

def wireRel : A ⊕ (I × Fin (n+1)) → A ⊕ (I × Fin (n+1)) → Prop
  | .inl a, .inl b => G.Adj a b
  | .inl a, .inr (i,j) => a = s i ∧ j.val = 0
  | .inr (i,j), .inl a => a = t i ∧ j.val = n
  | .inr (i,j), .inr (k,l) => i = k ∧ j.val+1 = l.val

def wires := SimpleGraph.fromRel (wireRel G s t n)

theorem path_iff (a b : Bool) (f : Fin (n+1) → Bool) :
    path (n+1) a b f ↔ ok a (f 0) ∧ ok (f (Fin.last n)) b ∧
      ∀ i j, i.val+1 = j.val → ok (f i) (f j) := by
  induction n generalizing a with
  | zero =>
    rw [path, path]
    simp [Fin.last]
  | succ n ih =>
    rw [path, ih]
    apply and_congr_right
    intro _
    rw [Fin.succ_last]
    constructor
    · rintro ⟨e,u,h⟩
      refine ⟨u,?_⟩
      intro i j w
      cases j using Fin.cases with
      | zero => simp at w
      | succ j =>
        have r : i = j.castSucc := Fin.ext (Nat.succ.inj w)
        subst i
        cases j using Fin.cases with
        | zero => exact e
        | succ j => exact h j.castSucc j.succ rfl
    · rintro ⟨e,h⟩
      exact ⟨h 0 (Fin.succ 0) rfl,e,fun i j hij => h i.succ j.succ (congrArg Nat.succ hij)⟩

theorem wire_valid (f : A ⊕ (I × Fin (n+1)) → Bool) :
    valid (wires G s t n) f ↔
    valid G (fun x => f (.inl x)) ∧ ∀ i,
    path (n+1) (f (.inl (s i))) (f (.inl (t i))) (fun j => f (.inr (i,j))) := by
  rw [wires, valid_rel _ (by rintro (x|⟨i,j⟩) <;> simp [wireRel])]
  simp only [path_iff]
  constructor
  · intro h
    exact ⟨fun a b e => h (.inl a) (.inl b) e, fun i =>
      ⟨h (.inl (s i)) (.inr (i,0)) ⟨rfl,rfl⟩,
       h (.inr (i,Fin.last n)) (.inl (t i)) ⟨rfl,rfl⟩,
       fun j l w => h (.inr (i,j)) (.inr (i,l)) ⟨rfl,w⟩⟩⟩
  · rintro ⟨h,u⟩ (a|⟨i,j⟩) (b|⟨k,l⟩) e
    · exact h _ _ e
    · obtain ⟨rfl,w⟩ := e
      rw [show l = 0 from Fin.ext w]
      exact (u k).1
    · obtain ⟨rfl,w⟩ := e
      rw [show j = Fin.last n from Fin.ext w]
      exact (u i).2.1
    · obtain ⟨rfl,w⟩ := e
      exact (u i).2.2 j l w

theorem wire_count [Fintype A] [Fintype I] (m : ℕ) :
    ind (wires G s t ((2*m+1)+(2*m+1))) ≡
      mass (fun x => valid G x ∧ ∀ i, x (s i) = x (t i)) [MOD modulus m] := by
  have h := path_reduction (valid G) (fun x i => x (s i)) (fun x i => x (t i)) m
  refine Nat.ModEq.trans ?_ h
  exact congrArg (· % modulus m) (count_equiv _ (splitWords A I (Fin (inside m))) _
    (wire_valid G s t ((2*m+1)+(2*m+1))))

def tint (c : A → Bool) : A ⊕ (I × Fin (n+1)) → Bool
  | .inl a => c a
  | .inr (i,j) => if j.val % 2 = 0 then !(c (s i)) else c (s i)

theorem wire_color (c : A → Bool) (hc : ∀ a b, G.Adj a b → c a ≠ c b)
    (he : ∀ i, c (s i) = c (t i)) (hn : n % 2 = 0) : TwoColor (wires G s t n) := by
  have aux : ∀ x y, wireRel G s t n x y → tint s n c x ≠ tint s n c y := by
    rintro (a|⟨i,j⟩) (b|⟨k,l⟩) h
    · exact hc a b h
    · obtain ⟨rfl,w⟩ := h
      simp [tint,w]
    · obtain ⟨rfl,w⟩ := h
      simp [tint,w,hn,he]
    · obtain ⟨rfl,w⟩ := h
      simp only [tint]
      split <;> split <;> first | omega | simp
  exact ⟨tint s n c,fun x y e => e.2.elim (aux x y) (fun h => (aux y x h).symm)⟩

end Counting

namespace Counting
open scoped Classical

variable {A I : Type}

theorem one_slot (a : A) (p : A → Prop) (h : ∀ x y, p x → p y → x = y) :
    ∃ b, ∀ x, p x → x = b := by
  by_cases e : ∃ x, p x
  · obtain ⟨b,hb⟩ := e
    exact ⟨b,fun x hx => h x b hx hb⟩
  exact ⟨a,fun x hx => (e ⟨x,hx⟩).elim⟩

variable (G : SimpleGraph A) (s t : I → A) (n : ℕ)

def Matching (G : SimpleGraph A) : Prop := ∀ a b c, G.Adj a b → G.Adj a c → b = c

theorem next_unique (hs : Function.Injective s) (x y z)
    (a : wireRel ⊥ s t n x y) (b : wireRel ⊥ s t n x z) : y = z := by
  rcases x with x | ⟨i,j⟩ <;> rcases y with y | ⟨k,l⟩ <;> rcases z with z | ⟨u,v⟩ <;>
    simp [wireRel] at a b ⊢
  · exact ⟨hs (a.1.symm.trans b.1), a.2.trans b.2.symm⟩
  · exact a.1.trans b.1.symm
  · omega
  · omega
  · exact ⟨a.1.symm.trans b.1, Fin.ext (a.2.symm.trans b.2)⟩

theorem prev_unique (ht : Function.Injective t) (x y z)
    (a : wireRel ⊥ s t n y x) (b : wireRel ⊥ s t n z x) : y = z := by
  rcases x with x | ⟨i,j⟩ <;> rcases y with y | ⟨k,l⟩ <;> rcases z with z | ⟨u,v⟩ <;>
    simp [wireRel] at a b ⊢
  · exact ⟨ht (a.1.symm.trans b.1), Fin.ext (a.2.trans b.2.symm)⟩
  · exact a.1.trans b.1.symm
  · obtain ⟨_,e⟩ := a; rw [e] at b; simp at b
  · obtain ⟨_,e⟩ := b; rw [e] at a; simp at a
  · exact ⟨a.1.trans b.1.symm, Fin.ext (Nat.succ.inj (a.2.trans b.2.symm))⟩

variable [Fintype A] [Fintype I]

theorem wire_bound (h : Matching G) (hs : Function.Injective s) (ht : Function.Injective t) :
    (wires G s t n).maxDegree ≤ 3 := by
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  intro x
  obtain ⟨a,ha⟩ := one_slot x _ (next_unique s t n hs x)
  obtain ⟨b,hb⟩ := one_slot x _ (prev_unique s t n ht x)
  have ex : ∃ c, ∀ y, (wires G s t n).Adj x y → y = a ∨ y = b ∨ y = c := by
    rcases x with x | ⟨i,j⟩
    · obtain ⟨d,hd⟩ := one_slot x _ (h x)
      refine ⟨.inl d, ?_⟩
      rintro (y | ⟨k,l⟩) e
      · have f : G.Adj x y := e.2.elim id (fun r : G.Adj y x => r.symm)
        exact .inr (.inr (congrArg Sum.inl (hd _ f)))
      exact e.2.imp (ha _) (fun f => .inl (hb _ f))
    · refine ⟨.inr (i,j), ?_⟩
      rintro (y | ⟨k,l⟩) e <;> exact e.2.imp (ha _) (fun f => .inl (hb _ f))
  obtain ⟨c,hc⟩ := ex
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have sub : (wires G s t n).neighborFinset x ⊆ {a,b,c} := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hc y ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)
  apply (Finset.card_le_card sub).trans
  have w := Finset.card_insert_le a ({b,c} : Finset _)
  have v := Finset.card_insert_le b ({c} : Finset _)
  rw [Finset.card_singleton] at v
  omega

theorem wire_exact (h : Matching G) (hs : Function.Injective s) (ht : Function.Injective t)
    {i j : I} (link : s i = t j) {a} (edge : G.Adj (s i) a) (hn : 0 < n) :
    (wires G s t n).maxDegree = 3 := by
  apply le_antisymm (wire_bound G s t n h hs ht)
  let H := wires G s t n
  let x : A ⊕ (I × Fin (n+1)) := .inl (s i)
  apply le_trans _ (H.degree_le_maxDegree x)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have sub : ({.inl a,.inr (i,0),.inr (j,Fin.last n)} : Finset _) ⊆ H.neighborFinset x := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [SimpleGraph.mem_neighborFinset]
    rcases hy with rfl|rfl|rfl
    · exact ⟨fun e => edge.ne (Sum.inl.inj e), .inl edge⟩
    · exact ⟨by simp [x],.inl ⟨rfl,rfl⟩⟩
    · exact ⟨by simp [x],.inr ⟨link,rfl⟩⟩
  apply le_trans _ (Finset.card_le_card sub)
  have ne : (0 : Fin (n+1)) ≠ Fin.last n := by intro e; have := congrArg Fin.val e; simp at this; omega
  simp [ne]

end Counting

namespace Counting
open scoped Classical
variable {V : Type} [Fintype V]

abbrev Slot (V : Type) [Fintype V] := V × Fin (Fintype.card V + 1)
abbrev Port (V : Type) [Fintype V] := V × Fin (Fintype.card V + 2)

def src (i : Slot V) : Port V := (i.1,i.2.castSucc)
def dst (i : Slot V) : Port V := (i.1,i.2.succ)

class Numbering (A : Type) [Fintype A] where
  rank : A ≃ Fin (Fintype.card A)

def number (A : Type) [Fintype A] [Numbering A] := Numbering.rank (A := A)

abbrev SplitV (A : Type) [Fintype A] :=
  Port A ⊕ (Slot A × Fin (inside (Fintype.card A+1)))

def pin [Numbering V] (a b : V) : Port V := src (a,(number V b).succ)

theorem src_inj : Function.Injective (src (V := V)) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  exact Prod.ext (congrArg (fun u : Port V => u.1) h) (Fin.ext (congrArg (fun u : Port V => u.2.val) h))

theorem dst_inj : Function.Injective (dst (V := V)) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  exact Prod.ext (congrArg (fun u : Port V => u.1) h) (Fin.ext (Nat.succ.inj (congrArg (fun u : Port V => u.2.val) h)))

variable (G : SimpleGraph V) [Numbering V]

def links : SimpleGraph (Port V) where
  Adj u v := G.Adj u.1 v.1 ∧ u = pin u.1 v.1 ∧ v = pin v.1 u.1
  symm := by constructor; rintro u v ⟨e,f,g⟩; exact ⟨e.symm,g,f⟩
  loopless := ⟨fun u h => h.1.ne rfl⟩

theorem pins {a b : V} (e : G.Adj a b) : (links G).Adj (pin a b) (pin b a) :=
  ⟨e,rfl,rfl⟩

theorem links_match : Matching (links G) := by
  rintro x y z ⟨_,a,b⟩ ⟨_,c,d⟩
  have eq : y.1 = z.1 := (number V).injective (Fin.succ_injective _
    (congrArg Prod.snd (src_inj (a.symm.trans c))))
  exact b.trans ((congrArg (fun w => pin w x.1) eq).trans d.symm)

omit [Numbering V] in
theorem row {x : Port V → Bool} (h : ∀ i, x (src i) = x (dst i))
    (v : V) (j : Fin (Fintype.card V + 2)) : x (v,0) = x (v,j) := by
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih => exact ih.trans (h (v,i))

theorem linked_mass :
    Nat.card {x // valid (links G) x ∧ ∀ i, x (src i) = x (dst i)} = ind G := by
  rw [count, mass_card]
  apply Nat.card_congr
  exact {
    toFun := fun x => ⟨fun a => x.val (a,0), by
      intro a b e
      dsimp only
      rw [row x.2.2 a (pin a b).2, row x.2.2 b (pin b a).2]
      exact x.2.1 _ _ (pins G e)⟩
    invFun := fun f => ⟨fun a => f.val a.1, fun u v e => f.2 _ _ e.1, fun i => rfl⟩
    left_inv := fun x => Subtype.ext (funext fun u => row x.2.2 u.1 u.2)
    right_inv := fun _ => rfl
  }

def splitGraph :=
  wires (links G) src dst
    ((2*(Fintype.card V+1)+1)+(2*(Fintype.card V+1)+1))

theorem split_degree {a b} (e : G.Adj a b) : (splitGraph G).maxDegree = 3 := by
  let j := number V b
  exact wire_exact (links G) src dst _ (links_match G) src_inj dst_inj
    (i := (a,j.succ)) (j := (a,j.castSucc)) (Prod.ext rfl (Fin.ext rfl)) (pins G e) (by omega)

theorem split_color (h : TwoColor G) : TwoColor (splitGraph G) := by
  obtain ⟨c,hc⟩ := h
  exact wire_color (links G) src dst _ (fun u => c u.1) (fun _ _ e => hc _ _ e.1)
    (fun _ => rfl) (by omega)

theorem wire_card {A I : Type} [Fintype A] [Fintype I] (H : SimpleGraph A)
    (s t : I → A) (m : ℕ) :
    ind (wires H s t ((2*m+1)+(2*m+1))) ≡
      Nat.card {x // valid H x ∧ ∀ i, x (s i) = x (t i)} [MOD modulus m] := by
  rw [← mass_card]
  exact wire_count H s t m

theorem split_count :
    ind (splitGraph G) % modulus (Fintype.card V+1) = ind G := by
  have lt : ind G < modulus (Fintype.card V+1) := by
    apply lt_of_lt_of_le _ (grows _)
    apply (ind_le G).trans_lt
    rw [pow_succ]
    have : 0 < 2^Fintype.card V := by positivity
    omega
  have eq := wire_card (links G) src dst (Fintype.card V+1)
  rw [linked_mass] at eq
  exact Eq.trans eq (Nat.mod_eq_of_lt lt)

end Counting

namespace Counting
open scoped Classical
open OMA.S_mo_72775
variable {V : Type} [Fintype V] (G : SimpleGraph V)

section
variable [Numbering V]

def numbered : SimpleGraph (Fin (Fintype.card V)) :=
  G.comap (number V).symm

omit [Numbering V] in
theorem ind_card : ind G = Nat.card {x // valid G x} := (count G).trans (mass_card _)

theorem numbered_count : ind (numbered G) = ind G := by
  rw [ind_card, ind_card]
  symm
  apply Nat.card_congr
  refine ((number V).arrowCongr (Equiv.refl Bool)).subtypeEquiv ?_
  intro f
  constructor
  · exact fun h a b e => h _ _ e
  · intro h a b e
    have w : (numbered G).Adj (number V a) (number V b) := by
      simpa [numbered] using e
    simpa using h _ _ w

theorem numbered_legal (hc : TwoColor G) (hd : G.maxDegree = 3) :
    GraphCount (encodeGraph (numbered G)) (ind G) := by
  obtain ⟨c,h⟩ := hc
  exact ⟨_,numbered G,rfl,comparable ⟨fun a => c ((number V).symm a),
    fun _ _ e => h _ _ e⟩,
    ((SimpleGraph.Iso.comap (number V).symm G).maxDegree_eq).trans hd,
    (numbered_count G).symm⟩

theorem query_split [Numbering (SplitV V)] (hc : TwoColor G) {a b} (e : G.Adj a b) :
    GraphCount (encodeGraph (numbered (V := SplitV V) (splitGraph G))) (ind (splitGraph G)) :=
  numbered_legal (V := SplitV V) _ (split_color G hc) (split_degree G e)

end

omit [Fintype V] in
theorem double_edge {a b} (e : G.Adj a b) (k : ℕ) :
    ∃ x y, (double G (k+1)).Adj x y := by
  exact ⟨.inl a,.inr (⟨(a,b),e⟩,0),⟨by simp,.inl (.inl rfl)⟩⟩

variable {I : Type} [Fintype I] (C : I → V × Bool → Prop)

omit [Fintype I] in
theorem formula_edge (v : V) : ∃ x y, (formulaGraph C).Adj x y := by
  have h : (polar V).Adj (v,true) (v,false) := ⟨by simp,.inl rfl⟩
  exact ⟨.inl (v,true),.inl (v,false),⟨by simp,.inl h⟩⟩

abbrev LiteralGraphV (V I : Type) [Fintype V] :=
  V × Bool ⊕ ((V ⊕ I) × Fin (Fintype.card (V × Bool)+1))

def bipGraph := double (formulaGraph C) (Fintype.card (LiteralGraphV V I)+1)

abbrev BipV := LiteralGraphV V I ⊕
  (Arc (formulaGraph C) × Fin (Fintype.card (LiteralGraphV V I)+1))

variable [Numbering (BipV C)] [Numbering (SplitV (BipV C))]

noncomputable def cnfQuery := encodeGraph (numbered (V := SplitV (BipV C)) (splitGraph (bipGraph C)))

noncomputable def extract (k : ℕ) :=
  k % modulus (Fintype.card (BipV C)+1) %
    2^(Fintype.card (LiteralGraphV V I)+1) % 2^(Fintype.card (V × Bool)+1)

theorem cnf_query [Nonempty V] :
    ∃ k, GraphCount (cnfQuery C) k ∧ graphOracle (cnfQuery C) = some (Nat.bits k) ∧
    extract C k = Nat.card {x // satisfies C x} := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨_,_,e⟩ := formula_edge C v
  obtain ⟨_,_,u⟩ := double_edge _ e (Fintype.card (LiteralGraphV V I))
  have g := query_split (bipGraph C) (double_color _ _) u
  refine ⟨_,g,Subcubic.oracle_eq g,?_⟩
  unfold extract
  rw [split_count (bipGraph C)]
  exact cnf_to_bipartite C

end Counting

namespace Tableau
open Counting
open scoped Classical

variable {K S J D : Type} (ports : J → D → K) (test : J → (D → S) → Prop)

def meets (f : K → S) := ∀ j, test j (f ∘ ports j)

abbrev Clause (K S J D : Type) := K ⊕ (K × S × S) ⊕ (J × (D → S))

def cnf : Clause K S J D → ((K × S) × Bool) → Prop
  | .inl k, ((i,_),b) => k = i ∧ b = true
  | .inr (.inl (k,s,t)), ((i,a),b) =>
      s = t ∨ (k = i ∧ (a = s ∨ a = t) ∧ b = false)
  | .inr (.inr (j,w)), ((i,a),b) =>
      test j w ∨ ∃ d, ports j d = i ∧ a = w d ∧ b = false

noncomputable def bits (f : K → S) (x : K × S) := decide (f x.1 = x.2)

theorem bits_correct [Nonempty K] (f : K → S) (h : meets ports test f) :
    satisfies (cnf ports test) (bits f) := by
  obtain ⟨v⟩ := ‹Nonempty K›
  rintro (k | ⟨k,s,t⟩ | ⟨j,w⟩)
  · exact ⟨(k,f k),rfl,by simp [bits]⟩
  · by_cases e : f k = s
    · refine ⟨(k,t),?_⟩
      by_cases u : s = t
      · exact .inl u
      exact .inr ⟨rfl,.inr rfl,by simp [bits,e,u]⟩
    exact ⟨(k,s),.inr ⟨rfl,.inl rfl,by simp [bits,e]⟩⟩
  · by_cases e : f ∘ ports j = w
    · exact ⟨(v,f v),.inl (e ▸ h j)⟩
    obtain ⟨d,hd⟩ := Function.ne_iff.mp e
    exact ⟨(ports j d,w d),.inr ⟨d,rfl,rfl,by simpa [bits] using hd⟩⟩

theorem one_hot (y : K × S → Bool) (h : satisfies (cnf ports test) y) :
    ∃ f, bits f = y ∧ meets ports test f := by
  have pos (k : K) : ∃ a, y (k,a) = true := by
    obtain ⟨⟨i,a⟩,rfl,e⟩ := h (.inl k)
    exact ⟨a,e⟩
  choose f hf using pos
  refine ⟨f, ?_, ?_⟩
  · funext ⟨k,t⟩
    by_cases e : f k = t
    · subst t
      simp [bits,hf]
    have g : y (k,t) = false := by
      obtain ⟨⟨i,a⟩,d⟩ := h (.inr (.inl (k,f k,t)))
      rcases d with d | ⟨rfl, u | u, b⟩
      · exact (e d).elim
      · subst a
        exact Bool.noConfusion ((hf _).symm.trans b)
      · subst a
        exact b
    simp [bits,e,g]
  · intro j
    obtain ⟨⟨i,a⟩,d⟩ := h (.inr (.inr (j,f ∘ ports j)))
    rcases d with d | ⟨l,rfl,rfl,b⟩
    · exact d
    exact Bool.noConfusion ((hf _).symm.trans b)

theorem parsimonious [Nonempty K] :
    Nat.card {y // satisfies (cnf ports test) y} = Nat.card {f // meets ports test f} := by
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective (fun f => ⟨bits f.val,bits_correct ports test _ f.2⟩) ?_
  constructor
  · intro f g e
    apply Subtype.ext
    funext k
    have h : bits f.val (k,g.val k) = bits g.val (k,g.val k) :=
      congrFun (congrArg Subtype.val e) _
    simpa [bits] using h
  · intro y
    obtain ⟨f,e,h⟩ := one_hot ports test y.val y.2
    exact ⟨⟨f,h⟩,Subtype.ext e⟩

end Tableau

namespace Tableau
open OMA.S_mo_72775

abbrev Cell (M : Machine) := Option (Fin M.states) × (Fin 3 → Option Bool)
abbrev Row (M : Machine) (N : ℕ) := Fin (N+2) → Cell M

variable (M : Machine) {N : ℕ}

def prev (i : Fin (N+2)) : Fin (N+2) := ⟨i.val-1, by omega⟩
def next (i : Fin (N+2)) : Fin (N+2) := ⟨min (i.val+1) (N+1), by omega⟩

def localStep (i : Fin (N+2)) (top left here right : Cell M) : Cell M :=
  match top.1 with
  | none => here
  | some q =>
    match M.step q top.2 with
    | .halt => (none,here.2)
    | .push j b r => (some r, Function.update here.2 j (if i.val = 0 then some b else left.2 j))
    | .pop j r => (some r, Function.update here.2 j (right.2 j))
    | .query _ => here

def tick (r : Row M N) : Row M N :=
  fun i => localStep M i (r 0) (r (prev i)) (r i) (r (next i))

def cell (q : Fin M.states) (s : Fin 3 → Bits) (i : ℕ) : Cell M :=
  (some q,fun j => (s j)[i]?)

def agrees (r : Row M N) (q : Fin M.states) (s : Fin 3 → Bits) (t : ℕ) :=
  ∀ i, i.val < t+2 → r i = cell M q s i.val

def final (r : Row M N) : Prop :=
  (r 0).1 = none ∧ (r 0).2 2 = some true ∧ (r 1).2 2 = none

variable {M} {r : Row M N} {s : Fin 3 → Bits} {q : Fin M.states} {t : ℕ}

theorem head_zero (x : Bits) : x[0]? = x.head? := by cases x <;> rfl

theorem push_agrees (a : agrees M r q s (t+1))
    {j b u} (e : M.step q (fun i => (s i).head?) = .push j b u) :
    agrees M (tick M r) u (Function.update s j (b :: s j)) t := by
  intro i hi
  rw [tick, localStep, a 0 (by simp), a i (by omega), a (prev i) (by simp [prev]; omega)]
  simp only [cell, Fin.val_zero, head_zero, e, Prod.mk.injEq, true_and]
  funext k
  by_cases h : k = j
  · subst k
    simp only [Function.update_self,prev]
    cases i with
    | mk i _ => cases i <;> simp
  · simp [Function.update_of_ne h]

theorem pop_agrees (a : agrees M r q s (t+1)) (ht : t+1 ≤ N)
    {j u} (e : M.step q (fun i => (s i).head?) = .pop j u) :
    agrees M (tick M r) u (Function.update s j (s j).tail) t := by
  intro i hi
  have f : (next i).val = i.val+1 := min_eq_left (by omega)
  rw [tick, localStep, a 0 (by simp), a i (by omega), a (next i) (by omega), f]
  simp only [cell, Fin.val_zero, head_zero, e, Prod.mk.injEq, true_and]
  funext k
  by_cases h : k = j
  · subst k
    simp [List.getElem?_tail]
  · simp [Function.update_of_ne h]

theorem frozen (a : (r 0).1 = none) (k : ℕ) : (tick M)^[k] r = r := by
  have f : tick M r = r := by funext i; simp [tick,localStep,a]
  exact Function.iterate_fixed f k

theorem two_cells (w : Bits) :
    (w[0]? = some true ∧ w[1]? = none) ↔ w = [true] := by
  rcases w with _ | ⟨v,_ | ⟨u,w⟩⟩ <;> simp

theorem simulate {out : Bits} (ht : t ≤ N) (a : agrees M r q s t)
    (e : execute M (fun _ => none) t q s = some out) :
    final M ((tick M)^[t] r) ↔ out = [true] := by
  induction t generalizing q s r with
  | zero => simp [execute] at e
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    rw [execute] at e
    cases f : M.step q (fun i => (s i).head?) with
    | query u => simp [f] at e
    | push j b u =>
      rw [f] at e
      exact ih (by omega) (push_agrees a f) e
    | pop j u =>
      rw [f] at e
      exact ih (by omega) (pop_agrees a ht f) e
    | halt =>
      rw [f] at e
      have he : s 2 = out := Option.some.inj e
      have g (i : Fin (N+2)) : tick M r i = (none, (r i).2) := by
        simp only [tick, localStep, a 0 (by simp), cell, Fin.val_zero, head_zero, f]
      rw [frozen (r := tick M r) (by rw [g]) t, final, g, g, a 0 (by simp), a 1 (by simp)]
      simpa [cell,← he] using two_cells (s 2)

end Tableau

namespace Tableau
open OMA.S_mo_72775
variable (M : Machine) (x : Bits) (L T : ℕ)

abbrev Col (L T : ℕ) := Fin (L+T+2)
abbrev Key (L T : ℕ) := Fin (T+1) × Col L T
abbrev Rule (L T : ℕ) := Col L T ⊕ (Fin T × Col L T) ⊕ Unit
abbrev Grid := Key L T → Cell M

def inputs : Rule L T → Fin 5 → Key L T
  | .inl i => fun _ => (0,i)
  | .inr (.inl (t,i)) =>
    ![(t.castSucc,0), (t.castSucc,prev i), (t.castSucc,i), (t.castSucc,next i), (t.succ,i)]
  | .inr (.inr _) => ![(Fin.last T,0),(Fin.last T,1),(Fin.last T,0),(Fin.last T,0),(Fin.last T,0)]

def initial (i : ℕ) (b : Option Bool) : Cell M := (some M.start, ![x[i]?,b,none])

def begins (i : Col L T) (a : Cell M) : Prop :=
  if i.val < L then ∃ b, a = initial M x i.val (some b) else a = initial M x i.val none

def rules : Rule L T → (Fin 5 → Cell M) → Prop
  | .inl i, f => begins M x L T i (f 0)
  | .inr (.inl (_,i)), f => f 4 = localStep M i (f 0) (f 1) (f 2) (f 3)
  | .inr (.inr _), f => (f 0).1 = none ∧ (f 0).2 2 = some true ∧ (f 1).2 2 = none

def startRow (w : Fin L → Bool) : Row M (L+T) :=
  fun i => initial M x i.val (List.ofFn w)[i.val]?

def track (w : Fin L → Bool) : Grid M L T :=
  fun p => ((tick M)^[p.1.val] (startRow M x L T w)) p.2

def readWord (f : Grid M L T) : Fin L → Bool :=
  fun i => ((f (0,⟨i.val,by omega⟩)).2 1).getD false

theorem read_track (w : Fin L → Bool) : readWord M L T (track M x L T w) = w := by
  funext i
  change (List.ofFn w)[i.val]?.getD false = _
  simp

theorem row_agrees (w : Fin L → Bool) :
    agrees M (startRow M x L T w) M.start ![x,List.ofFn w,[]] T := by
  intro i _
  refine Prod.ext rfl ?_
  funext j
  fin_cases j
  · rfl
  · rfl
  · change none = ([] : Bits)[i.val]?
    simp

theorem first_row (f : Grid M L T) (h : meets (inputs L T) (rules M x L T) f) :
    (fun i => f (0,i)) = startRow M x L T (readWord M L T f) := by
  funext i
  have b : begins M x L T i (f (0,i)) := h (.inl i)
  unfold begins at b
  rw [startRow,List.getElem?_ofFn]
  split
  · rename_i hi
    rw [if_pos hi] at b
    obtain ⟨u,hu⟩ := b
    have r : readWord M L T f ⟨i.val,hi⟩ = u := by
      change ((f (0,i)).2 1).getD false = _
      rw [hu]
      rfl
    rw [r]
    exact hu
  · rename_i hi
    rwa [if_neg hi] at b

theorem trace_unique (f : Grid M L T) (h : meets (inputs L T) (rules M x L T) f) :
    track M x L T (readWord M L T f) = f := by
  funext ⟨t,i⟩
  induction t using Fin.induction generalizing i with
  | zero => exact congrFun (first_row M x L T f h).symm i
  | succ t ih =>
    have eq : (tick M)^[t.val] (startRow M x L T (readWord M L T f)) =
        (fun j => f (t.castSucc,j)) := funext ih
    rw [track, Fin.val_succ, Function.iterate_succ_apply',eq]
    exact Eq.symm (show f (t.succ,i) = tick M (fun j => f (t.castSucc,j)) i from
      h (.inr (.inl (t,i))))

theorem trace_iff (w : Fin L → Bool) :
    meets (inputs L T) (rules M x L T) (track M x L T w) ↔
      final M ((tick M)^[T] (startRow M x L T w)) := by
  constructor
  · exact fun h => h (.inr (.inr ()))
  · rintro h (i|⟨t,i⟩|u)
    · change begins M x L T i (startRow M x L T w i)
      unfold begins startRow
      rw [List.getElem?_ofFn]
      split
      · exact ⟨_,rfl⟩
      · rfl
    · change (tick M)^[t.val+1] (startRow M x L T w) i =
        tick M ((tick M)^[t.val] (startRow M x L T w)) i
      rw [Function.iterate_succ_apply']
    · exact h

end Tableau

namespace Tableau
open OMA.S_mo_72775 Counting
open scoped Classical
variable (M : Machine) (x : Bits) (L T : ℕ)

def formula := cnf (inputs L T) (rules M x L T)

theorem cook (accept : Bits → Bool)
    (h : ∀ w : Bits, w.length = L →
      run M (fun _ => none) T x w = some [accept w]) :
    Nat.card {y // satisfies (formula M x L T) y} =
      Nat.card {w : Fin L → Bool // accept (List.ofFn w) = true} := by
  rw [formula, parsimonious]
  have eq (w : Fin L → Bool) :
      meets (inputs L T) (rules M x L T) (track M x L T w) ↔
      accept (List.ofFn w) = true := by
    rw [trace_iff, simulate (by omega) (row_agrees M x L T w) (h _ (List.length_ofFn))]
    simp
  symm
  apply Nat.card_congr
  exact {
    toFun := fun w => ⟨track M x L T w.val,(eq _).mpr w.2⟩
    invFun := fun f => ⟨readWord M L T f.val,(eq _).mp (by
      rw [trace_unique M x L T f.val f.2]; exact f.2)⟩
    left_inv := fun w => Subtype.ext (read_track M x L T w.val)
    right_inv := fun f => Subtype.ext (trace_unique M x L T f.val f.2)
  }

abbrev Base := BipV (formula M x L T)

set_option synthInstance.maxSize 4096 in
noncomputable def question [Counting.Numbering (Base M x L T)] [Counting.Numbering (SplitV (Base M x L T))] := cnfQuery (formula M x L T)
noncomputable def answer := extract (formula M x L T)

set_option synthInstance.maxSize 4096 in
theorem reduction {f : Bits → ℕ} (h : InSharpP f) :
    ∃ (P : Machine) (l t : Polynomial ℕ), ∀ (y : Bits)
      [Counting.Numbering (Base P y (l.eval y.length) (t.eval y.length))]
      [Counting.Numbering (SplitV (Base P y (l.eval y.length) (t.eval y.length)))],
      ∃ k, GraphCount (question P y (l.eval y.length) (t.eval y.length)) k ∧
        graphOracle (question P y (l.eval y.length) (t.eval y.length)) = some (Nat.bits k) ∧
        answer P y (l.eval y.length) (t.eval y.length) k = f y := by
  obtain ⟨P,l,t,a,h⟩ := h
  refine ⟨P,l,t,?_⟩
  intro y _ _
  obtain ⟨k,hk,g,e⟩ := cnf_query (formula P y (l.eval y.length) (t.eval y.length))
  exact ⟨k,hk,g,e.trans ((cook P y _ _ (a y) (h y).1).trans (h y).2.symm)⟩

end Tableau

namespace Tableau
open Counting OMA.S_mo_72775 Polynomial
open scoped Classical

theorem encoded_length {n} (G : SimpleGraph (Fin n)) :
    (encodeGraph G).length = n+1+n*n := by
  simp [encodeGraph, List.length_flatten, List.map_ofFn, Function.comp_def]; omega

def boundLit (v i : ℕ) := v*2+(v+i)*(v*2+1)
def boundBip (h : ℕ) := h+h*h*(h+1)
def boundSplit (h : ℕ) := h*(h+2)+h*(h+1)*inside (h+1)

theorem bip_size {V I : Type} [Fintype V] [Fintype I] (C : I → V × Bool → Prop) :
    Fintype.card (BipV C) ≤ boundBip (boundLit (Fintype.card V) (Fintype.card I)) := by
  have e : Fintype.card (LiteralGraphV V I) = boundLit (Fintype.card V) (Fintype.card I) := by
    simp [LiteralGraphV,boundLit]
  have b : Fintype.card (Arc (formulaGraph C)) ≤
      Fintype.card (LiteralGraphV V I) * Fintype.card (LiteralGraphV V I) := by
    rw [← Fintype.card_prod]
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  rw [← e, boundBip]
  unfold BipV
  rw [Fintype.card_sum, Fintype.card_prod (Arc (formulaGraph C)) _, Fintype.card_fin (Fintype.card (LiteralGraphV V I)+1)]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ b) _

theorem split_size (V : Type) [Fintype V] {m} (e : Fintype.card V ≤ m) :
    Fintype.card (SplitV V) ≤ boundSplit m := by
  unfold SplitV
  rw [Fintype.card_sum, Fintype.card_prod (Slot V) _, Fintype.card_fin (inside _)]
  have p : Fintype.card (Port V) = Fintype.card V * (Fintype.card V+2) := by simp [Port]
  have q : Fintype.card (Slot V) = Fintype.card V * (Fintype.card V+1) := by simp [Slot]
  rw [p,q]
  unfold boundSplit inside
  gcongr

variable (M : Machine) (l t : Polynomial ℕ)

noncomputable def vertexPoly : Polynomial ℕ :=
  let s := C (Fintype.card (Cell M))
  let d := l+t+C 2
  let k := (t+1)*d
  let j := d+(t*d+1)
  let v := k*s
  let i := k+(k*(s*s)+j*s^5)
  let h := v*C 2+(v+i)*(v*C 2+1)
  let b := h+h*h*(h+1)
  let r := C 2*(b+1)+1
  b*(b+C 2)+b*(b+1)*(r+r+1)

set_option synthInstance.maxSize 4096 in
theorem vertices (x : Bits) :
    Fintype.card (SplitV (Base M x (l.eval x.length) (t.eval x.length))) ≤
    (vertexPoly M l t).eval x.length := by
  have h := split_size _ (bip_size (formula M x (l.eval x.length) (t.eval x.length)))
  apply h.trans
  simp only [vertexPoly, eval_add, eval_mul, eval_C, eval_pow, eval_one, boundSplit,
    boundBip, boundLit, inside, Key, Rule, Clause, Col, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fun, Fintype.card_unit, le_refl]

set_option synthInstance.maxSize 4096 in
theorem query_size (x : Bits)
    [Counting.Numbering (Base M x (l.eval x.length) (t.eval x.length))]
    [Counting.Numbering (SplitV (Base M x (l.eval x.length) (t.eval x.length)))] :
    (question M x (l.eval x.length) (t.eval x.length)).length ≤
      (vertexPoly M l t + 1 + vertexPoly M l t * vertexPoly M l t).eval x.length := by
  rw [question, cnfQuery, encoded_length, eval_add, eval_add, eval_one, eval_mul]
  have h := vertices M l t x
  exact Nat.add_le_add (Nat.add_le_add_right h _) (Nat.mul_le_mul h h)

end Tableau

namespace Tableau
open OMA.S_mo_72775 Counting StackCode
open scoped Classical

theorem bits_bound {z k} (h : GraphCount z k) : k.bits.length ≤ z.length := by
  obtain ⟨n,G,rfl,_,_,rfl⟩ := h
  have b : ind G ≤ 2^n := by simpa using ind_le G
  rw [Nat.size_eq_bits_len, encoded_length]
  exact (Nat.size_le_size b).trans (by rw [Nat.size_pow]; omega)

def Checks : Prop :=
  ∃ (p : Code) (b : Polynomial ℕ), ∀ x w : Bits, w.length = x.length →
    ∃ s k, Runs p (fun _ => none) ![x,w,[]] s k ∧ k < b.eval x.length ∧
      s 2 = [Subcubic.verify x w]

theorem check_compile (h : Checks) : Subcubic.VerifierRuns := by
  obtain ⟨p,b,h⟩ := h
  refine ⟨compile p,b,?_⟩
  intro x w e
  obtain ⟨s,k,u,v,r⟩ := h x w e
  exact (correct _ _ _ u v).trans (congrArg some r)

set_option synthInstance.maxSize 4096 in
def Prepare (M : Machine) (l t : Polynomial ℕ) : Prop :=
  ∃ (p : Code) (b : Polynomial ℕ), ∀ x : Bits,
    let L := l.eval x.length
    let T := t.eval x.length
    ∃ (e : Counting.Numbering (Base M x L T)) (d : Counting.Numbering (SplitV (Base M x L T)))
      (k : ℕ), Runs p graphOracle ![x,[],[]] ![x,[],@question M x L T e d] k ∧ k < b.eval x.length

def Decode (M : Machine) (l t : Polynomial ℕ) : Prop :=
  ∃ (p : Code) (b : Polynomial ℕ), ∀ (x : Bits) (k : ℕ),
    k.bits.length ≤ (vertexPoly M l t + 1 + vertexPoly M l t * vertexPoly M l t).eval x.length →
    ∃ s j, Runs p graphOracle ![x,[],k.bits] s j ∧ j < b.eval x.length ∧
      s 2 = Nat.bits (answer M x (l.eval x.length) (t.eval x.length) k)

theorem oracle_step (x z : Bits) (k : ℕ) (h : graphOracle z = some (Nat.bits k)) :
    Runs ask graphOracle ![x,[],z] ![x,[],k.bits] 1 := by
  have e : Function.update (![x,[],z] : Store) 2 k.bits = ![x,[],k.bits] := by
    funext i
    fin_cases i <;> rfl
  rw [← e]
  exact ask_runs h

set_option synthInstance.maxSize 4096 in
theorem hardness (build : ∀ M l t, Prepare M l t) (decode : ∀ M l t, Decode M l t)
    {f : Bits → ℕ} (h : InSharpP f) : ReducesToGraphCount f := by
  obtain ⟨M,l,t,g⟩ := reduction h
  obtain ⟨p,a,u⟩ := build M l t
  obtain ⟨q,b,v⟩ := decode M l t
  refine ⟨compile (StackCode.seq (StackCode.seq p ask) q), a+b+1, ?_⟩
  intro x
  obtain ⟨e,d,i,hp,hi⟩ := u x
  obtain ⟨k,hk,o,r⟩ := @g x e d
  have sz := @query_size M l t x e d
  obtain ⟨s,j,hq,hj,out⟩ := v x k ((bits_bound hk).trans sz)
  have exec := (hp.seq (oracle_step x _ k o)).seq hq
  rw [r] at out
  apply Eq.trans _ (congrArg some out)
  apply correct _ _ _ exec
  rw [Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one]
  omega

theorem sufficient (check : Checks) (build : ∀ M l t, Prepare M l t)
    (decode : ∀ M l t, Decode M l t) : type_of% @OMA.S_mo_72775.main :=
  ⟨Subcubic.membership (check_compile check), fun _ => hardness build decode⟩

end Tableau

namespace StackCode
open OMA.S_mo_72775
variable {a b c : Bits} {o : Oracle}

def collect := loop more (StackCode.seq (transfer 0 1)
  (StackCode.seq (saveCode) (transfer 0 1)))
where saveCode := push 2 more

theorem collecting (x : Bits) : Runs collect o ![word x ++ a,b,c]
    ![false::a,(pairs x).reverse ++ b,x.reverse ++ c] (7*x.length+2) := by
  induction x generalizing b c with
  | nil => exact stop rfl
  | cons v x ih =>
    have h := repeat_step (b := more) rfl
      ((transfer01 (o := o) (a := v::(word x ++ a)) (b := b) (c := c) true).seq
        ((save more).seq (transfer01 v))) (ih (b := v::true::b) (c := v::c))
    rw [show 7*(v::x).length+2 = (2+(1+2))+(7*x.length+2)+2 by rw [List.length_cons]; omega]
    simpa [collect,collect.saveCode,word,pairs] using h

def fetch (n : ℕ) := focus n collect

theorem fetching (xs ys : List Bits) (x : Bits) :
    Runs (fetch xs.length) o ![tape (xs ++ x::ys),[],[]]
      ![tape (xs ++ x::ys),[],x.reverse]
      (3*(tape xs).length + xs.length + 2 + (7*x.length+2) +
        (4*((pairs x).length+(tape xs).length)+2)) := by
  have h := scan_runs (o := o) (a := word x ++ tape ys) (b := []) (c := []) xs
  rw [List.append_nil] at h
  have r := (h.seq (collecting x)).seq restore_runs
  simpa [tape,word,fetch,focus] using r

def eraseTop := StackCode.seq (loop more (StackCode.seq (pop 0) (pop 0))) (pop 0)

theorem erasing (x : Bits) :
    Runs eraseTop o ![word x ++ a,b,c] ![a,b,c] (4*x.length+2+1) := by
  suffices Runs (loop more (StackCode.seq (pop 0) (pop 0))) o ![word x ++ a,b,c]
      ![false::a,b,c] (4*x.length+2) from this.seq tail_zero
  induction x with
  | nil => exact stop rfl
  | cons v x ih =>
    rw [show 4*(v::x).length+2 = (1+1)+(4*x.length+2)+2 by rw [List.length_cons]; omega]
    exact repeat_step rfl (tail_zero.seq tail_zero) ih

def live (h : Heads) := (h 2).isSome
def peek (h : Heads) := (h 2).getD false

def packLoop := loop live (StackCode.seq (consCode)
  (StackCode.seq (push 0 (fun _ => true)) (pop 2)))
where consCode := push 0 peek

theorem packingLoop (x : Bits) : Runs packLoop o ![a,b,x] ![pairs x.reverse ++ a,b,[]]
    (5*x.length+2) := by
  induction x generalizing a with
  | nil => exact stop rfl
  | cons v x ih =>
    have h := repeat_step (b := live) rfl
      ((cons_zero (o := o) (a := a) (b := b) (c := v::x) peek).seq
        ((cons_zero (fun _ => true)).seq discard)) (ih (a := true::v::a))
    have ap (l : Bits) : pairs (l ++ [v]) = pairs l ++ [true,v] := by
      induction l <;> simp_all only [List.nil_append,List.cons_append,pairs]
    rw [show 5*(v::x).length+2 = (1+(1+1))+(5*x.length+2)+2 by rw [List.length_cons]; omega]
    simpa [packLoop,packLoop.consCode,List.reverse_cons,ap] using h

def pack := StackCode.seq (push 0 (fun _ => false)) packLoop

theorem packing (x : Bits) : Runs pack o ![a,b,x.reverse] ![word x ++ a,b,[]]
    (1+(5*x.length+2)) := by
  have h := (cons_zero (o := o) (a := a) (b := b) (c := x.reverse) (fun _ => false)).seq
    (packingLoop _)
  simpa [word,pack] using h

end StackCode

namespace Poly
open StackCode OMA.S_mo_72775 Polynomial

structure Env where
  I : Type
  size : I → ℕ
  data : I → List Bits
  bound : ∃ p : Polynomial ℕ, ∀ i, (tape (data i)).length ≤ p.eval (size i)

variable {E F G : Env}

structure Map (F E : Env) where
  run : F.I → E.I
  eq : ∀ i, E.size (run i) = F.size i
  pre : F.I → List Bits
  split : ∀ i, F.data i = pre i ++ E.data (run i)
  fixed : ∃ n, ∀ i, (pre i).length = n

instance : CoeFun (Map F E) (fun _ => F.I → E.I) := ⟨Map.run⟩

def Map.refl (E : Env) : Map E E :=
  ⟨id,fun _ => rfl,fun _ => [],fun _ => rfl,0,fun _ => rfl⟩

def Map.comp (u : Map F E) (v : Map G F) : Map G E where
  run i := u (v i)
  eq i := (u.eq _).trans (v.eq i)
  pre i := v.pre i ++ u.pre (v i)
  split i := by rw [v.split,u.split,List.append_assoc]
  fixed := by
    obtain ⟨a,h⟩ := u.fixed
    obtain ⟨b,k⟩ := v.fixed
    exact ⟨b+a,by simp [h,k]⟩

def Small (E : Env) (n : E.I → ℕ) := ∃ p : Polynomial ℕ, ∀ i, n i ≤ p.eval (E.size i)

theorem Small.weaken {n : E.I → ℕ} (h : Small E n) (u : Map F E) :
    Small F (fun i => n (u i)) := by
  obtain ⟨p,h⟩ := h
  exact ⟨p,fun i => by rw [← u.eq]; exact h _⟩

def Eval (E : Env) (f : E.I → Bits) :=
  ∃ (p : Code) (b : Polynomial ℕ), ∀ i (o : Oracle), ∃ k,
    Runs p o ![tape (E.data i),[],[]] ![tape (E.data i),[],f i] k ∧
      k + (f i).length ≤ b.eval (E.size i)

def Fast (E : Env) (f : E.I → Bits) := ∀ ⦃F : Env⦄ (u : Map F E), Eval F (fun i => f (u i))

variable {f g : E.I → Bits}

theorem Fast.w (h : Fast E f) (u : Map F E) : Fast F (fun i => f (u i)) :=
  fun _ v => h (u.comp v)

theorem Fast.eval (h : Fast E f) : Eval E f := h (.refl E)

theorem Fast.small (h : Fast E f) : Small E (fun i => (f i).length) := by
  obtain ⟨_,b,h⟩ := h.eval
  refine ⟨b,fun i => ?_⟩
  obtain ⟨_,_,r⟩ := h i (fun _ => none)
  exact le_trans (Nat.le_add_left _ _) r

theorem Fast.congr (h : Fast E f) (e : ∀ i, f i = g i) : Fast E g := funext e ▸ h

theorem get (xs ys : E.I → List Bits) (d : ℕ) (hd : ∀ i, (xs i).length = d)
    (e : ∀ i, E.data i = xs i ++ f i :: ys i) : Fast E (fun i => (f i).reverse) := by
  intro F u
  obtain ⟨n,hn⟩ := u.fixed
  obtain ⟨p,hp⟩ := F.bound
  refine ⟨fetch (n+d), C 30*p + C (n+d+10), fun i o => ?_⟩
  let l := u.pre i ++ xs (u i)
  have a : F.data i = l ++ f (u i) :: ys (u i) := by rw [u.split,e,List.append_assoc]
  have b : l.length = n+d := by simp [l,hn,hd]
  have r := fetching (o := o) l (ys (u i)) (f (u i))
  rw [b] at r
  rw [a]
  refine ⟨_,r,?_⟩
  have t := hp i
  rw [a,show tape (l ++ f (u i) :: ys (u i)) =
      tape l ++ (word (f (u i)) ++ tape (ys (u i))) by simp [tape],
    List.length_append,List.length_append] at t
  have z := word_length (f (u i))
  have y : (word (f (u i))).length = (pairs (f (u i))).length+1 := by simp [word]
  rw [eval_add,eval_mul,eval_C,eval_C]
  simp only [List.length_reverse]
  omega

theorem nil : Fast E (fun _ => []) := by
  intro F u
  exact ⟨skip,C 2,fun _ _ => ⟨_,skip_runs,by simp⟩⟩

theorem Fast.cons (h : Fast E f) (v : Bool) : Fast E (fun i => v :: f i) := by
  intro F u
  obtain ⟨p,b,hp⟩ := h u
  refine ⟨StackCode.seq p (push 2 (fun _ => v)), b+C 2,fun i o => ?_⟩
  obtain ⟨k,r,t⟩ := hp i o
  simp only [List.length_cons,eval_add,eval_C]
  dsimp only at t
  exact ⟨_,r.seq (save (fun _ => v)),by omega⟩

end Poly

namespace Poly
open OMA.S_mo_72775 StackCode Polynomial

def unary (n : ℕ) : Bits := List.replicate n true

theorem ulen (n) : (unary n).length = n := List.length_replicate
theorem urev (n) : (unary n).reverse = unary n := List.reverse_replicate ..
theorem usucc (n) : unary (n+1) = true :: unary n := List.replicate_succ

variable {E F : Env}

def NatP (E : Env) (n : E.I → ℕ) := Fast E (fun i => unary (n i))

variable {n : E.I → ℕ}

theorem NatP.small (h : NatP E n) : Small E n := by
  unfold NatP at h
  simpa only [ulen] using Fast.small h

theorem NatP.w (h : NatP E n) (u : Map F E) : NatP F (fun i => n (u i)) := by unfold NatP at *; exact h.w u

def extend (E : Env) (f : E.I → Bits) (h : Small E (fun i => (f i).length)) : Env where
  I := E.I
  size := E.size
  data i := (f i).reverse :: E.data i
  bound := by
    obtain ⟨p,hp⟩ := h
    obtain ⟨q,hq⟩ := E.bound
    refine ⟨C 2*p+1+q,fun i => ?_⟩
    change (word (f i).reverse ++ tape (E.data i)).length ≤ _
    rw [List.length_append,word_length,List.length_reverse,eval_add,eval_add,eval_mul,eval_C,eval_one]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hp i)) _) (hq i)

def above {f : E.I → Bits} (h : Small E (fun i => (f i).length)) : Map (extend E f h) E :=
  ⟨id,fun _ => rfl,fun i => [(f i).reverse],fun _ => rfl,1,fun _ => rfl⟩

theorem top {f : E.I → Bits} (h : Small E (fun i => (f i).length)) :
    Fast (extend E f h) (fun i => f i) :=
  (get (E := extend E f h) (f := fun i => (f i).reverse) (fun _ => []) E.data 0
    (fun _ => rfl) (fun _ => rfl)).congr (fun _ => List.reverse_reverse _)

def restrict (E : Env) (α : Type) (v : α → E.I) : Env where
  I := α
  size i := E.size (v i)
  data i := E.data (v i)
  bound := by obtain ⟨p,h⟩ := E.bound; exact ⟨p,fun _ => h _⟩

def pull {α : Type} (E : Env) (v : α → E.I) : Map (restrict E α v) E :=
  ⟨v,fun _ => rfl,fun _ => [],fun _ => rfl,0,fun _ => rfl⟩

theorem storeRev (x : Bits) {a : Bits} {o : Oracle} :
    Runs pack o ![a,[],x] ![word x.reverse ++ a,[],[]] (1+(5*x.length+2)) := by
  simpa using packing (o := o) (a := a) (b := []) x.reverse

def cycleCode (p : Code) := StackCode.seq (StackCode.seq (pop 0) (pop 0))
  (StackCode.seq pack (StackCode.seq p eraseTop))

def state (a : Bits) (m : ℕ) (x : Bits) : Store := ![word (unary m) ++ a,[],x]

theorem cycleRun {o : Oracle} {a : Bits} {p : Code} {B N : ℕ} (f : ℕ → Bits)
    (step : ∀ j, j < N → ∃ k, Runs p o
      ![word (f (j+1)).reverse ++ (word (unary j) ++ a),[],[]]
      ![word (f (j+1)).reverse ++ (word (unary j) ++ a),[],f j] k ∧
      k + 9*(f (j+1)).length + 10 ≤ B) :
    ∃ k, Runs (loop more (cycleCode p)) o (state a N (f N)) (state a 0 (f 0)) k ∧
      k ≤ N*B + 2 := by
  induction N with
  | zero => exact ⟨_,stop rfl,by simp⟩
  | succ n ih =>
    obtain ⟨k,h,s⟩ := step n (by omega)
    obtain ⟨l,r,t⟩ := ih (fun j hj => step j (by omega))
    have d : Runs (StackCode.seq (pop 0) (pop 0)) o (state a (n+1) (f (n+1)))
        (state a n (f (n+1))) (1+1) := by
      rw [state,usucc]
      exact tail_zero.seq tail_zero
    have z := d.seq ((storeRev _).seq (h.seq (erasing _)))
    refine ⟨_,repeat_step ?_ z r,?_⟩
    · rw [state,usucc]; rfl
    · rw [Nat.succ_mul n B,List.length_reverse]; omega

end Poly

namespace Poly
open OMA.S_mo_72775 StackCode Polynomial
variable {E : Env} {n : E.I → ℕ}

theorem down (hn : NatP E n) (f : E.I → ℕ → Bits)
    (bound : ∃ b : Polynomial ℕ, ∀ i j, j ≤ n i → (f i j).length ≤ b.eval (E.size i))
    (base : Fast E (fun i => f i (n i)))
    (step : ∀ {G : Env} (v : Map G E) (j : G.I → ℕ), (∀ i, j i < n (v i)) →
      NatP G j → Fast G (fun i => f (v i) (j i+1)) → Fast G (fun i => f (v i) (j i))) :
    Fast E (fun i => f i 0) := by
  intro F u
  obtain ⟨b,hb⟩ := bound
  have ns := hn.small
  unfold NatP at hn
  obtain ⟨p,c,hp⟩ := Fast.w hn u |>.eval
  have sc := (Fast.w hn u).small
  obtain ⟨q,d,hq⟩ := base (u.comp (above sc))
  let A := {ij : F.I × ℕ // ij.2 < n (u ij.1)}
  let r : A → F.I := fun z => z.val.1
  let R := restrict F A r
  let j : R.I → ℕ := fun z => z.val.2
  let t := u.comp (pull F r)
  have sj : Small R (fun i => (unary (j i)).length) := by
    obtain ⟨l,h⟩ := ns.weaken t
    exact ⟨l,fun i => (ulen _).le.trans (i.property.le.trans (h i))⟩
  let a := above sj
  have sf : Small (extend R _ sj) (fun i => (f (t (a i)) (j (a i)+1)).length) := by
    refine ⟨b,fun i => ?_⟩
    rw [← (t.comp a).eq]
    exact hb _ _ i.property
  let w := above sf
  obtain ⟨s,l,hs⟩ := (step ((t.comp a).comp w) (fun i => j (a (w i)))
    (fun i => i.property) ((top sj).w w) (top sf)).eval
  refine ⟨StackCode.seq (StackCode.seq p pack)
    (StackCode.seq q (StackCode.seq (loop more (cycleCode s)) (pop 0))),
    C 6*c + d + c*(l+C 9*b+C 10)+b+C 6, fun i o => ?_⟩
  let N := n (u i)
  let z := F.size i
  obtain ⟨k,hk,tk⟩ := hp i o
  obtain ⟨m,hm,tm⟩ := hq i o
  have ini := hk.seq (storeRev _)
  simp only [urev,ulen] at ini
  change Runs q o ![word (unary N).reverse ++ tape (F.data i),[],[]]
    ![word (unary N).reverse ++ tape (F.data i),[],f (u i) N] m at hm
  rw [urev] at hm
  have st (y : ℕ) (hy : y < N) : ∃ k, Runs s o
      ![word (f (u i) (y+1)).reverse ++ (word (unary y) ++ tape (F.data i)),[],[]]
      ![word (f (u i) (y+1)).reverse ++ (word (unary y) ++ tape (F.data i)),[],f (u i) y] k ∧
      k + 9*(f (u i) (y+1)).length + 10 ≤ l.eval z + 9*b.eval z + 10 := by
    obtain ⟨k,rk,sk⟩ := hs ⟨(i,y),hy⟩ o
    rw [← urev y]
    refine ⟨_,rk,?_⟩
    have bd := hb (u i) (y+1) hy
    rw [u.eq] at bd
    have kl : k ≤ l.eval z := le_trans (Nat.le_add_right _ _) sk
    unfold z at *
    omega
  obtain ⟨j',h',t'⟩ := cycleRun (N := N) (f (u i)) st
  refine ⟨_,ini.seq (hm.seq (h'.seq tail_zero)),?_⟩
  simp only [eval_add,eval_mul,eval_C]
  change k + (unary N).length ≤ c.eval z at tk
  rw [ulen] at tk
  have md : m ≤ d.eval z := le_trans (Nat.le_add_right _ _) tm
  have bd := hb (u i) 0 (Nat.zero_le _)
  rw [u.eq] at bd
  have mul := Nat.mul_le_mul_right (l.eval z + 9*b.eval z + 10)
    (show N ≤ c.eval z by omega)
  dsimp only [N,z] at *
  omega
end Poly

namespace Poly
open OMA.S_mo_72775 StackCode Polynomial
open scoped Classical
variable {E F : Env} {f g : E.I → Bits}
def Test (E : Env) (p : E.I → Prop) := Fast E (fun i => [decide (p i)])

variable {p q : E.I → Prop}
theorem Test.w (h : Test E p) (u : Map F E) : Test F (fun i => p (u i)) := by
  unfold Test at *
  exact h.w u

theorem Test.congr (h : Test E p) (e : ∀ i, p i ↔ q i) : Test E q :=
  (funext fun i => propext (e i)) ▸ h

theorem constantWord (x : Bits) : Fast E (fun _ => x) := by
  induction x with
  | nil => exact nil
  | cons b x ih => exact ih.cons b

theorem fixed (P : Prop) : Test E (fun _ => P) := constantWord _

theorem Fast.tail (h : Fast E f) : Fast E (fun i => (f i).tail) := by
  intro F u
  obtain ⟨p,b,hp⟩ := h u
  refine ⟨StackCode.seq p (pop 2), b+1,fun i o => ?_⟩
  obtain ⟨k,r,t⟩ := hp i o
  have a := r.seq (pop_runs 2)
  have eq (x y : Bits) : Function.update (![x,[],y] : Store) 2 y.tail = ![x,[],y.tail] := by
    funext i; fin_cases i <;> rfl
  dsimp only at t ⊢
  rw [eval_add,eval_one,List.length_tail]
  exact ⟨_,by rw [←eq]; exact a,by omega⟩

theorem clear {a x : Bits} {o : Oracle} :
    Runs (loop live (pop 2)) o ![a,[],x] ![a,[],[]] (3*x.length+2) := by
  induction x with
  | nil => exact stop rfl
  | cons b x ih =>
    rw [show 3*(b::x).length+2 = 1+(3*x.length+2)+2 by rw [List.length_cons];omega]
    exact repeat_step rfl discard ih

theorem Fast.inspect (h : Fast E f) (v : Heads → Bool) :
    Fast E (fun i => [v (fun j => if j = 2 then (f i).head? else none)]) := by
  intro F u
  obtain ⟨p,b,hp⟩ := h u
  let d (x : Bool) := StackCode.seq (loop live (pop 2)) (push 2 (fun _ => x))
  let t : Heads → Bool := fun w => v (fun j => if j = 2 then w 2 else none)
  refine ⟨StackCode.seq p (branch t (d true) (d false)), C 3*b+C 6,fun i o => ?_⟩
  obtain ⟨k,r,l⟩ := hp i o
  dsimp only at l ⊢
  have a (x : Bool) : Runs (d x) o ![tape (F.data i),[],f (u i)]
      ![tape (F.data i),[],[x]] (3*(f (u i)).length+2+1) :=
    clear.seq (save (fun _ => x))
  refine ⟨k+(3*(f (u i)).length+2+1+2),r.seq (branch_runs ?_),?_⟩
  · change Runs (if t (tops _) then _ else _) _ _ ![_,[],[t (tops ![tape (F.data i),[],f (u i)])]] _
    split <;> rename_i e <;> simp [e] <;> exact a _
  · rw [eval_add,eval_mul,eval_C,eval_C,List.length_singleton]; omega

theorem Fast.live (h : Fast E f) : Test E (fun i => f i ≠ []) := by
  apply (h.inspect StackCode.live).congr
  intro i
  cases e : f i <;> simp [StackCode.live,e]

theorem Fast.bit (h : Fast E f) : Test E (fun i => (f i).head? = some true) := by
  apply (h.inspect peek).congr
  intro i
  cases e : f i with
  | nil => simp [peek,e]
  | cons b _ => cases b <;> simp [peek,e]

theorem Test.ite (h : Test E p) (a : Fast E f) (b : Fast E g) :
    Fast E (fun i => if p i then f i else g i) := by
  intro F u
  obtain ⟨x,c,hx⟩ := h u
  obtain ⟨y,d,hy⟩ := a u
  obtain ⟨z,e,hz⟩ := b u
  refine ⟨StackCode.seq x (branch peek
    (StackCode.seq (pop 2) y) (StackCode.seq (pop 2) z)),c+d+e+C 3,fun i o => ?_⟩
  obtain ⟨k,r,t⟩ := hx i o
  rw [eval_add,eval_add,eval_add,eval_C]
  dsimp only at t ⊢
  by_cases w : p (u i)
  · obtain ⟨m,s,l⟩ := hy i o
    rw [if_pos w]
    dsimp only at l
    refine ⟨k+(1+m+2),r.seq (branch_runs ?_),?_⟩
    · rw [if_pos (by exact (show decide (p (u i)) = true from decide_eq_true w))]
      exact discard.seq s
    · omega
  · obtain ⟨m,s,l⟩ := hz i o
    rw [if_neg w]
    dsimp only at l
    refine ⟨k+(1+m+2),r.seq (branch_runs ?_),?_⟩
    · rw [if_neg (by change ¬decide (p (u i)) = true; simp [w])]
      exact discard.seq s
    · omega

theorem Test.neg (h : Test E p) : Test E (fun i => ¬p i) := by
  apply (h.ite (constantWord [false]) (constantWord [true])).congr
  intro i
  by_cases e : p i <;> simp [e]

theorem Test.and (h : Test E p) (k : Test E q) : Test E (fun i => p i ∧ q i) := by
  unfold Test at k
  apply (h.ite k (constantWord [false])).congr
  intro i
  by_cases e : p i <;> simp [e]

theorem Test.or (h : Test E p) (k : Test E q) : Test E (fun i => p i ∨ q i) :=
  (h.neg.and k.neg).neg.congr (fun _ => by tauto)

theorem Test.imp (h : Test E p) (k : Test E q) : Test E (fun i => p i → q i) :=
  (h.neg.or k).congr (fun _ => by tauto)

theorem Test.iff (h : Test E p) (k : Test E q) : Test E (fun i => p i ↔ q i) :=
  ((h.imp k).and (k.imp h)).congr (fun _ => by tauto)
end Poly

namespace Poly
open StackCode OMA.S_mo_72775 Polynomial
variable {a b x : Bits} {o : Oracle}

def countUp := loop live (StackCode.seq (push 1 (fun _ => true)) (pop 2))
def moveBack := loop (fun h => (h 1).isSome) (transfer 1 2)

theorem countRun : Runs countUp o ![a,b,x] ![a,unary x.length ++ b,[]] (4*x.length+2) := by
  induction x generalizing b with
  | nil => exact stop rfl
  | cons v x ih =>
    have d : Runs (StackCode.seq (push 1 (fun _ => true)) (pop 2)) o
        ![a,b,v::x] ![a,true::b,x] (1+1) := by
      have r := (push_runs (o := o) (s := ![a,b,v::x]) 1 (fun _ => true)).seq (pop_runs 2)
      have e : Function.update (Function.update (![a,b,v::x] : Store) 1 (true::b)) 2 x =
          ![a,true::b,x] := by funext i;fin_cases i <;> rfl
      rw [←e];exact r
    rw [List.length_cons, show unary (x.length+1) = unary x.length ++ [true] by
      simp [unary,List.replicate_add],List.append_assoc,List.singleton_append,
      show 4*(x.length+1)+2 = 1+1+(4*x.length+2)+2 by omega]
    exact repeat_step rfl d ih

theorem backRun : Runs moveBack o ![a,x,b] ![a,[],x.reverse ++ b] (4*x.length+2) := by
  induction x generalizing b with
  | nil => exact stop rfl
  | cons v x ih =>
    have d : Runs (transfer 1 2) o ![a,v::x,b] ![a,x,v::b] 2 := by
      have r := (save (o := o) (a := a) (b := v::x) (c := b) (fun h => (h 1).getD false)).seq
        (pop_runs 1)
      have e : Function.update (![a,v::x,v::b] : Store) 1 x = ![a,x,v::b] := by
        funext i;fin_cases i <;> rfl
      rw [←e];exact r
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      show 4*(x.length+1)+2 = 2+(4*x.length+2)+2 by omega]
    exact repeat_step rfl d ih

variable {E : Env} {f : E.I → Bits} {n m : E.I → ℕ}

theorem Fast.len (h : Fast E f) : NatP E (fun i => (f i).length) := by
  intro F u
  obtain ⟨p,b,hp⟩ := h u
  refine ⟨StackCode.seq (StackCode.seq p countUp) moveBack,C 9*b+C 4,fun i o => ?_⟩
  obtain ⟨k,r,t⟩ := hp i o
  have w := (r.seq countRun).seq backRun
  simp only [List.append_nil,ulen,urev] at w
  refine ⟨_,w,?_⟩
  simp only [eval_add,eval_mul,eval_C,ulen]
  dsimp only at t
  omega

theorem NatP.congr (h : NatP E n) (e : ∀ i, n i = m i) : NatP E m := funext e ▸ h

theorem NatP.succ (h : NatP E n) : NatP E (fun i => n i + 1) := by
  unfold NatP at *
  exact h.cons true

theorem NatP.add (h : NatP E n) (g : NatP E m) : NatP E (fun i => n i + m i) := by
  have a := h.small
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := g.small
  refine down g (fun i j => unary (n i + (m i - j))) ⟨p+q,?_⟩ ?_ ?_
  · intro i j _
    rw [ulen,eval_add]
    exact Nat.add_le_add (hp i) ((Nat.sub_le ..).trans (hq i))
  · simpa only [Nat.sub_self,Nat.add_zero] using (show Fast E _ from h)
  · intro F u j hj _ r
    exact (r.cons true).congr fun i => by
      rw [show n (u i) + (m (u i) - j i) = n (u i) + (m (u i) - (j i + 1)) + 1 by
        have := hj i; omega,usucc]

theorem NatP.mul (h : NatP E n) (g : NatP E m) : NatP E (fun i => n i * m i) := by
  obtain ⟨p,hp⟩ := h.small
  obtain ⟨q,hq⟩ := g.small
  suffices NatP E (fun i => n i * (m i - 0)) from this
  refine down g (fun i j => unary (n i * (m i - j))) ⟨p*q,?_⟩ ?_ ?_
  · intro i j _
    rw [ulen,eval_mul]
    exact Nat.mul_le_mul (hp i) ((Nat.sub_le ..).trans (hq i))
  · simp only [Nat.sub_self,Nat.mul_zero];exact nil
  · intro F u j hj _ r
    have z : NatP F (fun i => n (u i) * (m (u i) - (j i+1))) := r
    apply (z.add (h.w u)).congr
    intro i
    rw [←Nat.mul_succ,Nat.succ_eq_add_one,show m (u i) - (j i+1) + 1 = m (u i) - j i by have := hj i; omega]
end Poly

namespace Poly
open OMA.S_mo_72775 Polynomial
open scoped Classical
variable {E : Env} {f g : E.I → Bits} {n m : E.I → ℕ}

theorem num (k : ℕ) : NatP E (fun _ => k) := constantWord _

theorem Fast.drop (h : Fast E f) (a : NatP E n) : Fast E (fun i => (f i).drop (n i)) := by
  obtain ⟨p,hp⟩ := h.small
  refine down a (fun i j => (f i).drop (n i-j)) ⟨p,?_⟩ ?_ ?_
  · intro i j _
    rw [List.length_drop]
    exact (Nat.sub_le ..).trans (hp i)
  · simp only [Nat.sub_self,List.drop_zero];exact h
  · intro F u j hj _ r
    exact r.tail.congr fun i => by
      rw [List.tail_drop,show n (u i)-(j i+1)+1 = n (u i)-j i by have := hj i;omega]

theorem Fast.atBit (h : Fast E f) (a : NatP E n) :
    Test E (fun i => (f i)[n i]? = some true) :=
  (h.drop a).bit.congr fun _ => by simp [List.head?_drop]

theorem NatP.sub (h : NatP E n) (a : NatP E m) : NatP E (fun i => n i - m i) := by
  unfold NatP at h
  exact (h.drop a).len.congr fun i => by rw [List.length_drop,ulen]

theorem NatP.lt (h : NatP E n) (a : NatP E m) : Test E (fun i => n i < m i) := by
  unfold NatP at a
  apply (a.drop h).live.congr
  intro i
  simp [List.drop_eq_nil_iff,ulen]

theorem NatP.eq (h : NatP E n) (a : NatP E m) : Test E (fun i => n i = m i) :=
  ((h.lt a).neg.and (a.lt h).neg).congr fun _ => by omega

theorem Test.prepend {p : E.I → Prop} (a : Test E p) (h : Fast E f) :
    Fast E (fun i => decide (p i) :: f i) :=
  (a.ite (h.cons true) (h.cons false)).congr fun i => by by_cases e : p i <;> simp [e]

theorem Fast.append (h : Fast E f) (a : Fast E g) : Fast E (fun i => f i ++ g i) := by
  obtain ⟨p,hp⟩ := h.small
  obtain ⟨q,hq⟩ := a.small
  have e := down h.len (fun i j => (f i).drop j ++ g i)
  simp only [List.drop_zero] at e
  refine e ⟨p+q,?_⟩ ?_ ?_
  · intro i j _
    rw [List.length_append,List.length_drop,eval_add]
    exact Nat.add_le_add ((Nat.sub_le ..).trans (hp i)) (hq i)
  · simp only [List.drop_length,List.nil_append];exact a
  · intro F u j hj w r
    apply (((h.w u).atBit w).prepend r).congr
    intro i
    rw [List.drop_eq_getElem_cons (hj i),List.cons_append,List.getElem?_eq_getElem (hj i)]
    simp

theorem allFin (a : NatP E n) (P : ∀ i, Fin (n i) → Prop)
    (k : ∀ ⦃F : Env⦄ (u : Map F E) (j : ∀ i, Fin (n (u i))),
      NatP F (fun i => (j i).val) → Test F (fun i => P (u i) (j i))) :
    Test E (fun i => ∀ j, P i j) := by
  let Q (i : E.I) (b : ℕ) := ∀ j, b ≤ (j : Fin (n i)).val → P i j
  suffices Test E (fun i => Q i 0) from this.congr fun _ => by simp [Q]
  refine down a (fun i j => [@decide (Q i j) (Classical.propDecidable _)]) ⟨1,by simp⟩ ?_ ?_
  · exact (fixed True).congr fun i => by simp [Q]
  · intro F u j hj w r
    have t : Test F (fun i => Q (u i) (j i+1)) := r
    apply ((k u (fun i => ⟨_,hj i⟩) w).and t).congr
    intro i
    constructor
    · rintro ⟨v,z⟩ y hy
      rcases hy.eq_or_lt with e|e
      · rwa [show y = ⟨_,hj i⟩ from Fin.ext e.symm]
      exact z y e
    · exact fun z => ⟨z _ le_rfl,fun y hy => z y (by omega)⟩

theorem someFin (a : NatP E n) (P : ∀ i, Fin (n i) → Prop)
    (k : ∀ ⦃F : Env⦄ (u : Map F E) (j : ∀ i, Fin (n (u i))),
      NatP F (fun i => (j i).val) → Test F (fun i => P (u i) (j i))) :
    Test E (fun i => ∃ j, P i j) :=
  (allFin a (fun i j => ¬P i j) (fun _ u j w => (k u j w).neg)).neg.congr
    fun _ => by simp

theorem Fast.eq (h : Fast E f) (a : Fast E g) : Test E (fun i => f i = g i) := by
  have p := allFin h.len (fun i j => (f i)[j.val]? = some true ↔ (g i)[j.val]? = some true)
    (fun _ u _ w => ((h.w u).atBit w).iff ((a.w u).atBit w))
  apply ((h.len.eq a.len).and p).congr
  intro i
  constructor
  · rintro ⟨e,t⟩
    apply List.ext_getElem e
    intro j hj kj
    simpa [hj,kj] using t ⟨j,hj⟩
  · intro e; simp [e]
end Poly

namespace Poly
open OMA.S_mo_72775 Polynomial Subcubic
open scoped Classical
variable {E : Env} {n : E.I → ℕ}

theorem selectNat {P : E.I → Prop} {a b : E.I → ℕ} (h : Test E P)
    (x : NatP E a) (y : NatP E b) : NatP E (fun i => if P i then a i else b i) := by
  unfold NatP at *
  exact (h.ite x y).congr fun i => by dsimp only; split <;> rfl

theorem tab (h : NatP E n) (f : ∀ i, Fin (n i) → Bool)
    (step : ∀ ⦃F : Env⦄ (u : Map F E) (j : ∀ i, Fin (n (u i))),
      NatP F (fun i => (j i).val) → Test F (fun i => f (u i) (j i) = true)) :
    Fast E (fun i => List.ofFn (f i)) := by
  obtain ⟨p,hp⟩ := h.small
  have r := down h (fun i j => (List.ofFn (f i)).drop j)
  simp only [List.drop_zero] at r
  refine r ⟨p,?_⟩ ?_ ?_
  · intro i j _
    rw [List.length_drop,List.length_ofFn]
    exact (Nat.sub_le ..).trans (hp i)
  · exact nil.congr fun i => by symm;exact List.drop_eq_nil_iff.mpr (by simp)
  · intro F u j hj w a
    apply ((step u (fun i => ⟨_,hj i⟩) w).prepend a).congr
    intro i
    rw [List.drop_eq_getElem_cons (show j i < (List.ofFn (f (u i))).length by
      rw [List.length_ofFn];exact hj i),List.getElem_ofFn]
    simp

theorem matrix (h : NatP E n) (P : ∀ i, Fin (n i) → Fin (n i) → Prop)
    (step : ∀ ⦃F : Env⦄ (u : Map F E) (a b : ∀ i, Fin (n (u i))),
      NatP F (fun i => (a i).val) → NatP F (fun i => (b i).val) →
        Test F (fun i => P (u i) (a i) (b i))) :
    Fast E (fun i => (List.ofFn fun j => List.ofFn fun k => decide (P i j k)).flatten) := by
  let rows (i : E.I) := List.ofFn fun j => List.ofFn fun k => decide (P i j k)
  obtain ⟨p,hp⟩ := (h.mul h).small
  have r := down h (fun i j => ((rows i).drop j).flatten)
  simp only [List.drop_zero] at r
  refine r ⟨p,?_⟩ ?_ ?_
  · intro i j _
    have e : ((rows i).drop j).flatten.length ≤ (rows i).flatten.length := by
      conv_rhs => rw [←List.take_append_drop j (rows i),List.flatten_append,List.length_append]
      exact Nat.le_add_left .. 
    apply e.trans
    simpa [rows,List.length_flatten,List.map_ofFn,Function.comp_def] using hp i
  · have eq (i) : (rows i).drop (n i) = [] := by simp [rows]
    simp only [eq,List.flatten_nil];exact nil
  · intro F u j hj w a
    have row := tab (h.w u) (fun i k => decide (P (u i) ⟨_,hj i⟩ k))
      (fun _ v k z => (step (u.comp v) (fun i => ⟨_,hj (v i)⟩) k (w.w v) z).congr
        fun _ => by simp [Map.comp])
    apply (row.append a).congr
    intro i
    rw [List.drop_eq_getElem_cons (show j i < (rows (u i)).length by
      simp only [rows,List.length_ofFn];exact hj i),List.flatten_cons]
    simp [rows]

theorem Fast.size {x : E.I → Bits} (h : Fast E x) : NatP E (fun i => Subcubic.size (x i)) := by
  obtain ⟨p,hp⟩ := h.small
  have r := down h.len (fun i j => unary (Subcubic.size ((x i).drop j)))
  simp only [List.drop_zero] at r
  refine r ⟨p,?_⟩ ?_ ?_
  · intro i j _
    rw [ulen,Subcubic.size]
    have e := congrArg List.length (List.takeWhile_append_dropWhile (p := id) (l := (x i).drop j))
    rw [List.length_append,List.length_drop (l := x i)] at e
    have : (x i).length ≤ _ := hp i
    omega
  · simp only [List.drop_length];exact nil
  · intro F u j hj w a
    have z : NatP F (fun i => Subcubic.size ((x (u i)).drop (j i+1))) := a
    apply (selectNat ((h.w u).atBit w) z.succ (num 0)).congr
    intro i
    rw [List.drop_eq_getElem_cons (hj i),List.getElem?_eq_getElem (hj i)]
    cases (x (u i))[j i]'(hj i) <;> simp [Subcubic.size]
end Poly

namespace Poly
open OMA.S_mo_72775 Subcubic
open scoped Classical

variable {E F : Env} {n : E.I → ℕ}

def Index (E : Env) {n : E.I → ℕ} (a : ∀ i, Fin (n i)) := NatP E (fun i => (a i).val)

structure Graph (E : Env) {n : E.I → ℕ} (G : ∀ i, SimpleGraph (Fin (n i))) : Prop where
  size : NatP E n
  adj : ∀ ⦃F : Env⦄ (u : Map F E) (a b : ∀ i, Fin (n (u i))),
    NatP F (fun i => (a i).val) → NatP F (fun i => (b i).val) →
      Test F (fun i => (G (u i)).Adj (a i) (b i))

variable {G : ∀ i, SimpleGraph (Fin (n i))}

theorem Graph.w (h : Graph E G) (u : Map F E) : Graph F (fun i => G (u i)) :=
  ⟨h.size.w u,fun _ v => h.adj (u.comp v)⟩

theorem Graph.encode (h : Graph E G) : Fast E (fun i => encodeGraph (G i)) := by
  have d := h.size
  unfold NatP at d
  exact (d.append (constantWord [false])).append (matrix h.size (fun i => (G i).Adj) h.adj)

theorem parsedFast {x : E.I → Bits} (h : Fast E x) :
    Graph E (fun i => parse (x i) (Subcubic.size (x i))) := by
  refine ⟨h.size,?_⟩
  intro F u a b ha hb
  have s := h.size.w u
  have y := (h.w u).drop s.succ
  apply ((ha.eq hb).neg.and ((y.atBit ((ha.mul s).add hb)).or
    (y.atBit ((hb.mul s).add ha)))).congr
  intro i
  simp only [parse,SimpleGraph.fromRel_adj,ne_eq,Fin.ext_iff]

noncomputable def countFrom {m : ℕ} (p : Fin m → Prop) (j : ℕ) :=
  (Finset.univ.filter fun i => j ≤ i.val ∧ p i).card

theorem countSucc {m : ℕ} (p : Fin m → Prop) (j : Fin m) :
    countFrom p j.val = if p j then countFrom p (j.val+1)+1 else countFrom p (j.val+1) := by
  let s (k : ℕ) := Finset.univ.filter fun i => k ≤ i.val ∧ p i
  change (s j.val).card = if p j then (s (j.val+1)).card+1 else (s (j.val+1)).card
  split
  · rename_i e
    have eq : s j.val = insert j (s (j.val+1)) := by
      ext i
      simp only [s,Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and]
      by_cases h : i = j
      · simp [h,e]
      · have := mt Fin.ext h
        simp only [h,false_or]
        exact and_congr (by omega) Iff.rfl
    rw [eq,Finset.card_insert_of_notMem (by simp [s])]
  · rename_i e
    have eq : s j.val = s (j.val+1) := by
      ext i
      simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
      by_cases h : i = j
      · simp [h,e]
      · have := mt Fin.ext h
        exact and_congr (by omega) Iff.rfl
    rw [eq]

theorem countFin (a : NatP E n) (P : ∀ i, Fin (n i) → Prop)
    (k : ∀ ⦃F : Env⦄ (u : Map F E) (j : ∀ i, Fin (n (u i))),
      NatP F (fun i => (j i).val) → Test F (fun i => P (u i) (j i))) :
    NatP E (fun i => (Finset.univ.filter (P i)).card) := by
  obtain ⟨p,hp⟩ := a.small
  suffices NatP E (fun i => countFrom (P i) 0) from this.congr fun _ => by simp [countFrom]
  refine down a (fun i j => unary (countFrom (P i) j)) ⟨p,?_⟩ ?_ ?_
  · intro i j _
    rw [ulen,countFrom]
    exact (Finset.card_filter_le ..).trans (by simpa using hp i)
  · have e (i) : countFrom (P i) (n i) = 0 := by
      simp [countFrom,Finset.filter_eq_empty_iff]
    simp only [e];exact nil
  · intro F u j hj w r
    have z : NatP F (fun i => countFrom (P (u i)) (j i+1)) := r
    exact (selectNat (k u (fun i => ⟨_,hj i⟩) w) z.succ z).congr fun i =>
      (countSucc _ ⟨_,hj i⟩).symm

theorem Graph.degree (h : Graph E G) {a : ∀ i, Fin (n i)}
    (ha : NatP E (fun i => (a i).val)) : NatP E (fun i => (G i).degree (a i)) := by
  apply (countFin h.size (fun i => (G i).Adj (a i))
    (fun _ u b hb => h.adj u (fun i => a (u i)) b (ha.w u) hb)).congr
  intro i
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext b
  simp

theorem Graph.maxThree (h : Graph E G) : Test E (fun i => (G i).maxDegree = 3) := by
  have le (c : ℕ) : Test E (fun i => (G i).maxDegree ≤ c) := by
    apply (allFin h.size (fun i a => ¬ c < (G i).degree a)
      (fun _ u a ha => ((num c).lt ((h.w u).degree (a := a) ha)).neg)).congr
    exact fun i => ⟨fun t => (G i).maxDegree_le_of_forall_degree_le _ (fun a =>
      le_of_not_gt (t a)),fun t a => not_lt.mpr (((G i).degree_le_maxDegree a).trans t)⟩
  exact ((le 3).and (le 2).neg).congr fun _ => by omega

end Poly

namespace Poly
open OMA.S_mo_72775 Subcubic
open scoped Classical
variable {E : Env} {n : E.I → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))}

noncomputable def table {m : ℕ} (p : Fin m → Fin m → Prop) :=
  (List.ofFn fun a => List.ofFn fun b => decide (p a b)).flatten

theorem lookup {P : ∀ i, Fin (n i) → Fin (n i) → Prop}
    (h : Fast E (fun i => table (P i))) (s : NatP E n)
    (a b : ∀ i, Fin (n i)) (ha : NatP E (fun i => (a i).val))
    (hb : NatP E (fun i => (b i).val)) : Test E (fun i => P i (a i) (b i)) := by
  apply (h.atBit ((ha.mul s).add hb)).congr
  intro i
  simp only [table,matrix_entry,Option.some.injEq,decide_eq_true_eq]

theorem Graph.forcing (h : Graph E G) (a b c d : ∀ i, Fin (n i))
    (ha : NatP E (fun i => (a i).val)) (hb : NatP E (fun i => (b i).val))
    (hc : NatP E (fun i => (c i).val)) (hd : NatP E (fun i => (d i).val)) :
    Test E (fun i => force (G i) (a i,b i) (c i,d i)) := by
  apply ((h.adj (.refl E) a b ha hb).and ((h.adj (.refl E) c d hc hd).and
    (((ha.eq hc).and (h.adj (.refl E) b d hb hd).neg).or
    ((hb.eq hd).and (h.adj (.refl E) a c ha hc).neg)))).congr
  intro i
  simp only [Map.refl,id_eq,force,Fin.ext_iff]

theorem Graph.reach (h : Graph E G) (a b : ∀ i, Fin (n i))
    (ha : NatP E (fun i => (a i).val)) (hb : NatP E (fun i => (b i).val)) :
    Test E (fun i => rounds (force (G i)) (n i*n i) (a i,b i) (b i,a i)) := by
  let N (i : E.I) := n i * n i
  let R (i : E.I) (j : ℕ) (c d : Fin (n i)) :=
    rounds (force (G i)) (N i - j) (c,d) (b i,a i)
  have s : NatP E N := h.size.mul h.size
  obtain ⟨p,hp⟩ := s.small
  suffices Fast E (fun i => table (R i 0)) from lookup this h.size a b ha hb
  refine down s (fun i j => table (R i j)) ⟨p,?_⟩ ?_ ?_
  · intro i j _
    simpa [table,List.length_flatten,List.map_ofFn,Function.comp_def,N] using hp i
  · apply matrix h.size (fun i => R i (N i))
    intro F u c d hc hd
    apply ((hc.eq (hb.w u)).and (hd.eq (ha.w u))).congr
    intro i
    simp [R,rounds,Fin.ext_iff]
  · intro F u j hj _ z
    apply matrix (h.size.w u) (fun i => R (u i) (j i))
    intro K v c d hc hd
    let g := h.w (u.comp v)
    have prev := z.w v
    have here := lookup (P := fun i => R (u (v i)) (j (v i)+1)) prev g.size c d hc hd
    let Q (i : K.I) (x y : Fin (n (u (v i)))) :=
      force (G (u (v i))) (c i,d i) (x,y) ∧ R (u (v i)) (j (v i)+1) x y
    have ex : Test K (fun i => ∃ x y, Q i x y) := by
      apply someFin g.size (fun i x => ∃ y, Q i x y)
      intro L w x hx
      apply someFin (g.size.w w) (fun i y => Q (w i) (x i) y)
      intro M t y hy
      let l := w.comp t
      exact ((g.w l).forcing (fun i => c (l i)) (fun i => d (l i))
        (fun i => x (t i)) y (hc.w l) (hd.w l) (hx.w t) hy).and
        (lookup (P := fun i => R (u (v (l i))) (j (v (l i))+1))
          (prev.w l) (g.size.w l) (fun i => x (t i)) y (hx.w t) hy)
    apply (here.or ex).congr
    intro i
    dsimp only [Q,R]
    rw [show N (u (v i))-j (v i) = N (u (v i))-(j (v i)+1)+1 by have := hj (v i);omega,
      rounds]
    simp only [Prod.exists]

theorem Graph.consistent (h : Graph E G) : Test E (fun i => Subcubic.consistent (G i)) := by
  apply allFin h.size (fun i a => ∀ b, (G i).Adj a b →
    ¬rounds (force (G i)) (n i*n i) (a,b) (b,a))
  intro F u a ha
  apply allFin (h.size.w u) (fun i b => (G (u i)).Adj (a i) b →
    ¬rounds (force (G (u i))) (n (u i)*n (u i)) (a i,b) (b,a i))
  intro K v b hb
  exact (h.adj (u.comp v) (fun i => a (v i)) b (ha.w v) hb).imp
    ((h.w (u.comp v)).reach (fun i => a (v i)) b (ha.w v) hb).neg
end Poly

namespace Poly
open StackCode OMA.S_mo_72775 Polynomial
variable {a b c : Bits} {o : Oracle} {E : Env}

def shift := loop (fun h => (h 0).isSome) (transfer 0 2)

theorem shiftRun : Runs shift o ![a,b,c] ![[],b,a.reverse ++ c] (4*a.length+2) := by
  induction a generalizing c with
  | nil => exact stop rfl
  | cons v a ih =>
    have d : Runs (transfer 0 2) o ![v::a,b,c] ![a,b,v::c] 2 :=
      (save (fun h => (h 0).getD false)).seq tail_zero
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      show 4*(a.length+1)+2 = 2+(4*a.length+2)+2 by omega]
    exact repeat_step rfl d ih

def enter := StackCode.seq (StackCode.seq shift pack) (StackCode.seq moveBack pack)

theorem entering (x w : Bits) :
    Runs enter o ![x,w,[]] ![tape [w,x],[],[]]
      ((4*x.length+2+(1+(5*x.length+2))) + (4*w.length+2+(1+(5*w.length+2)))) := by
  have z := shiftRun (o := o) (a := x) (b := w) (c := [])
  rw [List.append_nil] at z
  have t := backRun (o := o) (a := word x ++ []) (x := w) (b := [])
  rw [List.append_nil w.reverse] at t
  exact (z.seq (packing x)).seq (t.seq (packing w))

theorem Fast.reverse {f : E.I → Bits} (h : Fast E f) : Fast E (fun i => (f i).reverse) := by
  let r (i : E.I) (j : Fin (f i).length) := (f i).reverse[j.val]'(by simp)
  have e (i) : List.ofFn (r i) = (f i).reverse := by
    apply List.ext_getElem (by simp)
    intro j _ _
    simp [r]
  have z : Fast E (fun i => List.ofFn (r i)) := by
    apply tab h.len
    intro F u j hj
    apply ((h.w u).atBit (((h.len.w u).sub (num 1)).sub hj)).congr
    intro i
    simp only [r,List.getElem_reverse]
    rw [List.getElem?_eq_getElem (by have := (j i).isLt;omega)]
    simp
  exact z.congr e

def pairEnv : Env where
  I := Bits × Bits
  size i := i.1.length + i.2.length
  data i := [i.2,i.1]
  bound := by
    refine ⟨C 2*X+C 2,fun i => ?_⟩
    simp [tape,word_length]
    omega

theorem firstInput : Fast pairEnv (fun i => i.1) :=
  (get (E := pairEnv) (f := fun i => i.1) (fun i => [i.2]) (fun _ => []) 1
    (fun _ => rfl) (fun _ => rfl)).reverse.congr fun _ => List.reverse_reverse _

theorem secondInput : Fast pairEnv (fun i => i.2) :=
  (get (E := pairEnv) (f := fun i => i.2) (fun _ => []) (fun i => [i.1]) 0
    (fun _ => rfl) (fun _ => rfl)).reverse.congr fun _ => List.reverse_reverse _
end Poly

namespace Poly
open StackCode OMA.S_mo_72775 Subcubic Polynomial
open scoped Classical
variable {E : Env} {n : E.I → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))}
variable {x w : E.I → Bits}

theorem Graph.independent (h : Graph E G) (hw : Fast E w) :
    Test E (fun i => (G i).IsIndepSet (selected (n i) (w i))) := by
  let P (i : E.I) (a b : Fin (n i)) :=
    (w i)[a.val]? = some true → (w i)[b.val]? = some true → ¬ (G i).Adj a b
  have q : Test E (fun i => ∀ a b, P i a b) := by
    apply allFin h.size (fun i a => ∀ b, P i a b)
    intro F u a ha
    apply allFin (h.size.w u) (fun i => P (u i) (a i))
    intro K v b hb
    let t := u.comp v
    exact ((hw.w t).atBit (ha.w v)).imp (((hw.w t).atBit hb).imp
      (h.adj t (fun i => a (v i)) b (ha.w v) hb).neg)
  apply q.congr
  intro i
  rw [SimpleGraph.isIndepSet_iff]
  exact ⟨fun p a ha b hb _ => p a b ha hb, fun p a b ha hb e => p ha hb e.ne e⟩

theorem decision (P : Prop) (d : Decidable P) : P ↔ @decide P d = true := (@decide_eq_true_iff P d).symm

theorem padding (hn : NatP E n) (hx : Fast E x) (hw : Fast E w) :
    Fast E (fun i => List.ofFn (padded (x i).length (selected (n i) (w i)))) := by
  apply tab hx.len
  intro F u j hj
  apply ((hj.lt (hn.w u)).and ((hw.w u).atBit hj)).congr
  intro i
  unfold padded
  split <;> rename_i e <;> simp only [e,true_and,false_and,Bool.false_eq_true,selected,Set.mem_ofPred_eq]
  exact decision _ _

theorem verifier (hx : Fast E x) (hw : Fast E w) : Fast E (fun i => [verify (x i) (w i)]) := by
  have g := parsedFast hx
  have l := (hx.eq g.encode).and (g.maxThree.and g.consistent)
  have v := l.and ((g.independent hw).and (hw.eq (padding hx.size hx hw)))
  unfold Test at v
  apply v.congr
  intro i
  apply congrArg (fun b => [b])
  apply Bool.eq_iff_iff.mpr
  simp only [verify,legal,decide_eq_true_eq]
  exact decision _ _

theorem checks : Tableau.Checks := by
  obtain ⟨p,b,hp⟩ := (verifier firstInput secondInput).eval
  refine ⟨StackCode.seq enter p,C 18*X+C 11 + b.comp (X+X),fun x w e => ?_⟩
  obtain ⟨k,h,t⟩ := hp (x,w) (fun _ => none)
  refine ⟨_,_,(entering x w).seq h,?_,rfl⟩
  have le : k ≤ b.eval (x.length+w.length) := le_trans (Nat.le_add_right _ _) t
  rw [eval_add,eval_add,eval_C,eval_mul,eval_C,eval_X,eval_comp,eval_add,eval_X,e]
  rw [e] at le
  omega
end Poly

namespace Poly
open Polynomial
open scoped Classical

structure Enum (A : Type) where
  size : ℕ
  idx : A ≃ Fin size

namespace Enum
variable {A B : Type}
def val (r : Enum A) (x : A) := (r.idx x).val

theorem inj (r : Enum A) : Function.Injective r.val :=
  fun _ _ e => r.idx.injective (Fin.ext e)

theorem card (r : Enum A) [Fintype A] : Fintype.card A = r.size :=
  (Fintype.card_congr r.idx).trans (Fintype.card_fin _)

def fin (n : ℕ) : Enum (Fin n) := ⟨n,Equiv.refl _⟩
noncomputable def rigid (A : Type) [Fintype A] : Enum A := ⟨_,Fintype.equivFin A⟩

def prod (r : Enum A) (s : Enum B) : Enum (A × B) :=
  ⟨r.size * s.size,(r.idx.prodCongr s.idx).trans finProdFinEquiv⟩

def sum (r : Enum A) (s : Enum B) : Enum (A ⊕ B) :=
  ⟨r.size + s.size,(r.idx.sumCongr s.idx).trans finSumFinEquiv⟩

theorem vp (r : Enum A) (s : Enum B) (a : A × B) :
    (r.prod s).val a = s.val a.2 + s.size * r.val a.1 := finProdFinEquiv_apply_val _

theorem vl (r : Enum A) (s : Enum B) (a : A) :
    (r.sum s).val (.inl a) = r.val a := by change (finSumFinEquiv (m := r.size) (n := s.size) (.inl (r.idx a))).val = _;rw [finSumFinEquiv_apply_left];rfl
theorem vr (r : Enum A) (s : Enum B) (b : B) :
    (r.sum s).val (.inr b) = r.size + s.val b := by change (finSumFinEquiv (m := r.size) (n := s.size) (.inr (s.idx b))).val = _;rw [finSumFinEquiv_apply_right];rfl

abbrev numbering (r : Enum A) [Fintype A] : Counting.Numbering A :=
  ⟨r.idx.trans (finCongr r.card.symm)⟩
end Enum

variable {E : Env} {n m : E.I → ℕ}

theorem NatP.pow (h : NatP E n) (k : ℕ) : NatP E (fun i => n i ^ k) := by
  induction k with
  | zero => simp only [pow_zero];exact num _
  | succ k ih => simp only [pow_succ];exact ih.mul h

theorem NatP.poly (h : NatP E n) (p : Polynomial ℕ) : NatP E (fun i => p.eval (n i)) := by
  induction p using Polynomial.induction_on' with
  | add p q a b => simp only [eval_add];exact a.add b
  | monomial k c => simp only [eval_monomial];exact (num c).mul (h.pow k)

theorem byLt (a : NatP E n) (le : ∀ i, m i ≤ n i)
    (t : ∀ ⦃F : Env⦄ (u : Map F E) (j : ∀ i, Fin (n (u i))),
      NatP F (fun i => (j i).val) → Test F (fun i => (j i).val < m (u i))) :
    NatP E m := by
  apply (countFin a (fun i j => j.val < m i) t).congr
  intro i
  rw [← Fintype.card_subtype]
  let e : {j : Fin (n i) // j.val < m i} ≃ Fin (m i) :=
    ⟨fun j => ⟨_,j.property⟩,fun j => ⟨⟨j.val,j.isLt.trans_le (le i)⟩,j.isLt⟩,
      fun _ => rfl,fun _ => rfl⟩
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

variable {A B : E.I → Type}
theorem unpackProd (r : ∀ i, Enum (A i)) (s : ∀ i, Enum (B i)) (x : ∀ i, A i × B i)
    (hr : NatP E (fun i => (r i).size)) (hs : NatP E (fun i => (s i).size))
    (hx : NatP E (fun i => ((r i).prod (s i)).val (x i))) :
    NatP E (fun i => (r i).val (x i).1) ∧ NatP E (fun i => (s i).val (x i).2) := by
  have l : NatP E (fun i => (r i).val (x i).1) := by
    refine byLt hr (fun i => ((r i).idx _).isLt.le) ?_
    intro F u j w
    apply ((hx.w u).lt ((hs.w u).mul w.succ)).neg.congr
    intro i
    rw [Enum.vp,Nat.mul_add,Nat.mul_one]
    have lt : (s (u i)).val (x (u i)).2 < (s (u i)).size := Fin.isLt _
    constructor
    · intro e
      by_contra! z
      have := Nat.mul_le_mul_left (s (u i)).size z
      omega
    · intro e
      have q := Nat.mul_le_mul_left (s (u i)).size e
      rw [Nat.mul_succ] at q
      omega
  exact ⟨l,(hx.sub (hs.mul l)).congr fun _ => by rw [Enum.vp,Nat.add_sub_cancel]⟩

theorem same (r : ∀ i, Enum (A i)) (x y : ∀ i, A i)
    (a : NatP E (fun i => (r i).val (x i))) (b : NatP E (fun i => (r i).val (y i))) :
    Test E (fun i => x i = y i) := (a.eq b).congr fun i => (r i).inj.eq_iff

end Poly

namespace Poly
open scoped Classical
variable {E : Env} {A B : E.I → Type}

theorem unpackSum (r : ∀ i, Enum (A i)) (s : ∀ i, Enum (B i)) (x : ∀ i, A i ⊕ B i)
    (hr : NatP E (fun i => (r i).size)) (hs : NatP E (fun i => (s i).size))
    (hx : NatP E (fun i => ((r i).sum (s i)).val (x i)))
    (P : ∀ i, A i ⊕ B i → Prop)
    (l : ∀ ⦃F : Env⦄ (u : Map F E) (a : ∀ i, A (u i)),
      NatP F (fun i => (r (u i)).val (a i)) → Test F (fun i => P (u i) (.inl (a i))))
    (k : ∀ ⦃F : Env⦄ (u : Map F E) (a : ∀ i, B (u i)),
      NatP F (fun i => (s (u i)).val (a i)) → Test F (fun i => P (u i) (.inr (a i)))) :
    Test E (fun i => P i (x i)) := by
  have left := someFin hr (fun i j => ((r i).sum (s i)).val (x i) = j.val ∧
    P i (.inl ((r i).idx.symm j))) (by
      intro F u a ha
      exact ((hx.w u).eq ha).and (l u (fun i => (r (u i)).idx.symm (a i))
        (ha.congr fun _ => by simp [Enum.val])))
  have right := someFin hs (fun i j => ((r i).sum (s i)).val (x i) = (r i).size+j.val ∧
    P i (.inr ((s i).idx.symm j))) (by
      intro F u a ha
      exact ((hx.w u).eq ((hr.w u).add ha)).and (k u (fun i => (s (u i)).idx.symm (a i))
        (ha.congr fun _ => by simp [Enum.val])))
  apply (left.or right).congr
  intro i
  constructor
  · rintro (⟨a,e,h⟩|⟨b,e,h⟩)
    · rwa [((r i).sum (s i)).inj (show ((r i).sum (s i)).val (x i) =
        ((r i).sum (s i)).val (.inl ((r i).idx.symm a)) by rw [Enum.vl,e];simp [Enum.val])]
    · rwa [((r i).sum (s i)).inj (show ((r i).sum (s i)).val (x i) =
        ((r i).sum (s i)).val (.inr ((s i).idx.symm b)) by rw [Enum.vr,e];simp [Enum.val])]
  · cases x i with
    | inl a => exact fun h => .inl ⟨(r i).idx a,Enum.vl ..,by simpa⟩
    | inr b => exact fun h => .inr ⟨(s i).idx b,Enum.vr ..,by simpa⟩

theorem finiteAny {D : Type} (s : Finset D) (P : E.I → D → Prop)
    (h : ∀ d, Test E (fun i => P i d)) : Test E (fun i => ∃ d ∈ s, P i d) := by
  induction s using Finset.induction_on with
  | empty => exact (fixed False).congr fun _ => by simp
  | insert d s _ ih => exact ((h d).or ih).congr fun _ => by simp

theorem rigidCases {D : Type} [Fintype D] (x : E.I → D)
    (h : NatP E (fun i => (Enum.rigid D).val (x i))) (P : E.I → D → Prop)
    (k : ∀ d, Test E (fun i => P i d)) : Test E (fun i => P i (x i)) := by
  apply (finiteAny Finset.univ (fun i d => x i = d ∧ P i d) (fun d =>
    (same (fun _ => Enum.rigid D) x (fun _ => d) h (num _)).and (k d))).congr
  intro i
  simp
end Poly

namespace Poly
open scoped Classical
open Counting
namespace Enum
variable {A : Type} (r : Enum A) (p : A → Prop)

noncomputable def before (j : ℕ) :=
  (Finset.univ.filter fun i : Fin r.size => p (r.idx.symm i) ∧ i.val < j).card

theorem monotoneBefore : Monotone (r.before p) := by
  intro a b ab
  apply Finset.card_le_card
  exact Finset.monotone_filter_right _ (fun i _ h => ⟨h.1,lt_of_lt_of_le h.2 ab⟩)

theorem moreBefore (a : Subtype p) : r.before p (r.val a.val) < r.before p (r.val a.val+1) := by
  apply Finset.card_lt_card
  constructor
  · exact Finset.monotone_filter_right _ (fun i _ h => ⟨h.1,by omega⟩)
  · intro h
    have t := h (show r.idx a.val ∈ Finset.univ.filter
      (fun i => p (r.idx.symm i) ∧ i.val < r.val a.val+1) by simp [val,a.property])
    simp [val] at t

theorem beforeSize [Fintype A] :
    r.before p r.size = Fintype.card (Subtype p) := by
  rw [before, ← Fintype.card_subtype]
  apply Fintype.card_congr
  exact r.idx.symm.subtypeEquiv (by intro i;simp)

theorem beforeLt (a : Subtype p) (j : ℕ) :
    j < r.val a.val ↔ ¬r.before p (r.val a.val) < r.before p (j+1) := by
  constructor
  · exact fun e => not_lt.mpr (r.monotoneBefore p e)
  · intro e
    by_contra! h
    exact e ((r.moreBefore p a).trans_le (r.monotoneBefore p (Nat.succ_le_succ h)))

noncomputable def sub [Fintype A] : Enum (Subtype p) where
  size := r.before p r.size
  idx := Equiv.ofBijective (fun x => ⟨r.before p (r.val x.val),
    (r.moreBefore p x).trans_le (r.monotoneBefore p (r.idx x.val).isLt)⟩) (by
      rw [Fintype.bijective_iff_injective_and_card,Fintype.card_fin]
      refine ⟨?_,(r.beforeSize p).symm⟩
      intro a b h
      have e : r.before p (r.val a.val) = r.before p (r.val b.val) := congrArg Fin.val h
      apply Subtype.ext
      apply r.inj
      apply le_antisymm
      · exact le_of_not_gt fun g => ((r.moreBefore p b).trans_le (r.monotoneBefore p g)).ne e.symm
      · exact le_of_not_gt fun g => ((r.moreBefore p a).trans_le (r.monotoneBefore p g)).ne e)
end Enum

variable {E : Env} {A : E.I → Type}

structure Predicate (E : Env) {A : E.I → Type} (r : ∀ i, Enum (A i))
    (p : ∀ i, A i → Prop) : Prop where
  size : NatP E (fun i => (r i).size)
  test : ∀ ⦃F : Env⦄ (u : Map F E) (x : ∀ i, A (u i)),
    NatP F (fun i => (r (u i)).val (x i)) → Test F (fun i => p (u i) (x i))

variable {r : ∀ i, Enum (A i)} {p : ∀ i, A i → Prop}

theorem Predicate.w (h : Predicate E r p) {F} (u : Map F E) :
    Predicate F (fun i => r (u i)) (fun i => p (u i)) :=
  ⟨h.size.w u,fun _ v => h.test (u.comp v)⟩

theorem Predicate.count (h : Predicate E r p) {j : E.I → ℕ} (a : NatP E j) :
    NatP E (fun i => (r i).before (p i) (j i)) := by
  refine (countFin h.size (fun i w => p i ((r i).idx.symm w) ∧ w.val < j i) ?_).congr ?_
  case refine_2 => intro i;unfold Enum.before;congr 1;ext;simp
  intro F u w hw
  exact (h.test u (fun i => (r (u i)).idx.symm (w i))
    (hw.congr fun _ => by simp [Enum.val])).and (hw.lt (a.w u))

theorem Predicate.unsub [∀ i, Fintype (A i)] (h : Predicate E r p)
    (x : ∀ i, Subtype (p i))
    (hx : NatP E (fun i => ((r i).sub (p i)).val (x i))) :
    NatP E (fun i => (r i).val (x i).val) := by
  refine byLt h.size (fun i => ((r i).idx _).isLt.le) ?_
  intro F u j w
  exact ((hx.w u).lt ((h.w u).count w.succ)).neg.congr fun i =>
    ((r (u i)).beforeLt _ (x (u i)) _).symm
end Poly

namespace Poly
open Counting
open scoped Classical
structure Drawable (E : Env) {A : E.I → Type} (r : ∀ i, Enum (A i))
    (G : ∀ i, SimpleGraph (A i)) : Prop where
  size : NatP E (fun i => (r i).size)
  test : ∀ ⦃F : Env⦄ (u : Map F E) (a b : ∀ i, A (u i)),
    NatP F (fun i => (r (u i)).val (a i)) → NatP F (fun i => (r (u i)).val (b i)) →
    Test F (fun i => (G (u i)).Adj (a i) (b i))

variable {E : Env} {A B : E.I → Type} {r : ∀ i, Enum (A i)}
  {G : ∀ i, SimpleGraph (A i)}

theorem Drawable.w (h : Drawable E r G) {F} (u : Map F E) :
    Drawable F (fun i => r (u i)) (fun i => G (u i)) :=
  ⟨h.size.w u,fun _ v => h.test (u.comp v)⟩

theorem Drawable.card [∀ i, Fintype (A i)] (h : Drawable E r G) :
    NatP E (fun i => Fintype.card (A i)) := h.size.congr fun i => (r i).card.symm

theorem Drawable.graph [∀ i, Fintype (A i)] (h : Drawable E r G) :
    Graph E (fun i => @numbered _ _ (G i) (r i).numbering) := by
  refine ⟨h.card,?_⟩
  intro F u a b ha hb
  apply h.test u (fun i => (r (u i)).numbering.rank.symm (a i))
    (fun i => (r (u i)).numbering.rank.symm (b i))
  · exact ha.congr fun i => congrArg Fin.val (((r (u i)).numbering.rank.apply_symm_apply (a i)).symm)
  · exact hb.congr fun i => congrArg Fin.val (((r (u i)).numbering.rank.apply_symm_apply (b i)).symm)

def enumPack {V I : Type} (v : Enum V) (s : Enum I) (k : ℕ) :=
  v.sum (s.prod (Enum.fin k))

theorem drawPack (h : Drawable E r G) (s : ∀ i, Enum (B i)) {k : E.I → ℕ}
    (hs : NatP E (fun i => (s i).size)) (hk : NatP E k)
    (C : ∀ i, B i → A i → Prop)
    (hc : ∀ ⦃F : Env⦄ (u : Map F E) (b : ∀ i, B (u i)) (a : ∀ i, A (u i)),
      NatP F (fun i => (s (u i)).val (b i)) → NatP F (fun i => (r (u i)).val (a i)) →
      Test F (fun i => C (u i) (b i) (a i))) :
    Drawable E (fun i => enumPack (r i) (s i) (k i))
      (fun i => pack (G i) (C i) (k i)) := by
  let t i := (s i).prod (Enum.fin (k i))
  have ht : NatP E (fun i => (t i).size) := hs.mul hk
  have one : ∀ ⦃F : Env⦄ (u : Map F E) (a b : ∀ i, A (u i) ⊕ B (u i) × Fin (k (u i))),
      NatP F (fun i => ((r (u i)).sum (t (u i))).val (a i)) →
      NatP F (fun i => ((r (u i)).sum (t (u i))).val (b i)) →
      Test F (fun i => rel (G (u i)) (C (u i)) (k (u i)) (a i) (b i)) := by
    intro F u a b ha hb
    apply unpackSum (fun i => r (u i)) (fun i => t (u i)) a (h.size.w u) (ht.w u) ha
      (fun i x => rel (G (u i)) (C (u i)) (k (u i)) x (b i))
    · intro K v x hx
      let w := u.comp v
      apply unpackSum (fun i => r (w i)) (fun i => t (w i)) (fun i => b (v i))
        (h.size.w w) (ht.w w) (hb.w v)
        (fun i y => rel (G (w i)) (C (w i)) (k (w i)) (.inl (x i)) y)
      · intro L z y hy
        exact h.test (w.comp z) (fun i => x (z i)) y (hx.w z) hy
      · intro L z y hy
        let m := w.comp z
        have q := unpackProd (fun i => s (m i)) (fun i => Enum.fin (k (m i))) y
          (hs.w m) (hk.w m) hy
        exact hc m (fun i => (y i).1) (fun i => x (z i)) q.1 (hx.w z)
    · intro K v x _
      exact fixed False
  refine ⟨h.size.add ht,?_⟩
  intro F u a b ha hb
  exact ((same (fun i => (r (u i)).sum (t (u i))) a b ha hb).neg.and
    ((one u a b ha hb).or (one u b a hb ha)))

end Poly

namespace Poly
open Counting
open scoped Classical

noncomputable def enumLit {V I : Type} [Fintype V] (r : Enum V) (s : Enum I) :=
  enumPack (r.prod (Enum.rigid Bool)) (r.sum s) (Fintype.card (V × Bool)+1)

noncomputable def enumArc {V : Type} [Fintype V] (r : Enum V) (g : SimpleGraph V) :=
  (r.prod r).sub (fun x => g.Adj x.1 x.2)

noncomputable def enumBip {V : Type} [Fintype V] (r : Enum V) (g : SimpleGraph V) :=
  enumPack r (enumArc r g) (Fintype.card V+1)

variable {E : Env} {A B : E.I → Type} [∀ i, Fintype (A i)]
  {r : ∀ i, Enum (A i)} {G : ∀ i, SimpleGraph (A i)}

theorem drawBip (h : Drawable E r G) :
    Drawable E (fun i => enumBip (r i) (G i))
      (fun i => double (G i) (Fintype.card (A i)+1)) := by
  let t i := (r i).prod (r i)
  have p : Predicate E t (fun i x => (G i).Adj x.1 x.2) := by
    refine ⟨h.size.mul h.size,?_⟩
    intro F u x hx
    let s i := r (u i)
    obtain ⟨a,b⟩ := unpackProd s s x (h.size.w u) (h.size.w u) hx
    exact h.test u (fun i => (x i).1) (fun i => (x i).2) a b
  have z : Drawable E r (fun _ => ⊥) := ⟨h.size,fun _ _ _ _ _ _ => fixed False⟩
  apply drawPack z (fun i => enumArc (r i) (G i)) (p.count p.size) h.card.succ
    (fun i => ends (G i))
  intro F u x y hx hy
  have q := (p.w u).unsub x hx
  let s i := r (u i)
  obtain ⟨a,b⟩ := unpackProd s s (fun i => (x i).val) (h.size.w u) (h.size.w u) q
  exact (same s y (fun i => (x i).val.1) hy a).or (same s y (fun i => (x i).val.2) hy b)

theorem drawLit (s : ∀ i, Enum (B i)) (hr : NatP E (fun i => (r i).size))
    (hs : NatP E (fun i => (s i).size)) (C : ∀ i, B i → A i × Bool → Prop)
    (hc : ∀ ⦃F : Env⦄ (u : Map F E) (b : ∀ i, B (u i)) (x : ∀ i, A (u i) × Bool),
      NatP F (fun i => (s (u i)).val (b i)) →
      NatP F (fun i => ((r (u i)).prod (Enum.rigid Bool)).val (x i)) →
      Test F (fun i => C (u i) (b i) (x i))) :
    Drawable E (fun i => enumLit (r i) (s i)) (fun i => formulaGraph (C i)) := by
  let t i := (r i).prod (Enum.rigid Bool)
  have pol : Drawable E t (fun i => polar (A i)) := by
    refine ⟨hr.mul (num _),?_⟩
    intro F u a b ha hb
    let v i := r (u i)
    have x := unpackProd v (fun _ => Enum.rigid Bool) a (hr.w u) (num _) ha
    have y := unpackProd v (fun _ => Enum.rigid Bool) b (hr.w u) (num _) hb
    have eq := same v (fun i => (a i).1) (fun i => (b i).1) x.1 y.1
    exact (same (fun i => t (u i)) a b ha hb).neg.and (eq.or (eq.congr fun _ => eq_comm))
  apply drawPack pol (fun i => (r i).sum (s i)) (hr.add hs) pol.card.succ
    (fun i => req (C i))
  intro F u b x hb hx
  apply unpackSum (fun i => r (u i)) (fun i => s (u i)) b (hr.w u) (hs.w u) hb
    (fun i a => req (C (u i)) a (x i))
  · intro K v y hy
    have q := unpackProd (fun i => r (u i)) (fun _ => Enum.rigid Bool) x (hr.w u) (num _) hx
    exact same (fun i => r (u (v i))) y (fun i => (x (v i)).1) hy (q.1.w v)
  · intro K v y hy
    exact hc (u.comp v) y (fun i => x (v i)) hy (hx.w v)
end Poly

namespace Poly
open Counting
open scoped Classical

variable {E : Env} {A B : E.I → Type} {r : ∀ i, Enum (A i)}
  {G : ∀ i, SimpleGraph (A i)} {n : E.I → ℕ}

theorem drawWire (h : Drawable E r G) (s : ∀ i, Enum (B i))
    (hs : NatP E (fun i => (s i).size)) (hn : NatP E n)
    (a b : ∀ i, B i → A i)
    (ends : ∀ ⦃F : Env⦄ (u : Map F E) (x : ∀ i, B (u i)),
      NatP F (fun i => (s (u i)).val (x i)) →
      NatP F (fun i => (r (u i)).val (a (u i) (x i))) ∧
      NatP F (fun i => (r (u i)).val (b (u i) (x i)))) :
    Drawable E (fun i => enumPack (r i) (s i) (n i+1))
      (fun i => wires (G i) (a i) (b i) (n i)) := by
  let t i := (s i).prod (Enum.fin (n i+1))
  have ht : NatP E (fun i => (t i).size) := hs.mul hn.succ
  let R i := wireRel (G i) (a i) (b i) (n i)
  have one : ∀ ⦃F : Env⦄ (u : Map F E) (x y : ∀ i, A (u i) ⊕ B (u i) × Fin (n (u i)+1)),
      NatP F (fun i => ((r (u i)).sum (t (u i))).val (x i)) →
      NatP F (fun i => ((r (u i)).sum (t (u i))).val (y i)) →
      Test F (fun i => R (u i) (x i) (y i)) := by
    intro F u x y hx hy
    apply unpackSum (fun i => r (u i)) (fun i => t (u i)) x (h.size.w u) (ht.w u) hx
      (fun i z => R (u i) z (y i))
    · intro K v c hc
      let w := u.comp v
      apply unpackSum (fun i => r (w i)) (fun i => t (w i)) (fun i => y (v i))
        (h.size.w w) (ht.w w) (hy.w v) (fun i z => R (w i) (.inl (c i)) z)
      · intro L z d hd
        exact h.test (w.comp z) (fun i => c (z i)) d (hc.w z) hd
      · intro L z d hd
        let m := w.comp z
        have q := unpackProd (fun i => s (m i)) (fun i => Enum.fin (n (m i)+1)) d
          (hs.w m) (hn.succ.w m) hd
        have e := ends m (fun i => (d i).1) q.1
        exact (same (fun i => r (m i)) (fun i => c (z i))
          (fun i => a (m i) (d i).1) (hc.w z) e.1).and (q.2.eq (num 0))
    · intro K v c hc
      let w := u.comp v
      have q := unpackProd (fun i => s (w i)) (fun i => Enum.fin (n (w i)+1)) c
        (hs.w w) (hn.succ.w w) hc
      apply unpackSum (fun i => r (w i)) (fun i => t (w i)) (fun i => y (v i))
        (h.size.w w) (ht.w w) (hy.w v) (fun i z => R (w i) (.inr (c i)) z)
      · intro L z d hd
        let m := w.comp z
        have e := ends w (fun i => (c i).1) q.1
        exact (same (fun i => r (m i)) d (fun i => b (m i) (c (z i)).1)
          hd (e.2.w z)).and ((q.2.w z).eq (hn.w m))
      · intro L z d hd
        let m := w.comp z
        have k := unpackProd (fun i => s (m i)) (fun i => Enum.fin (n (m i)+1)) d
          (hs.w m) (hn.succ.w m) hd
        exact (same (fun i => s (m i)) (fun i => (c (z i)).1) (fun i => (d i).1)
          (q.1.w z) k.1).and ((q.2.w z).succ.eq k.2)
  refine ⟨h.size.add ht,?_⟩
  intro F u x y hx hy
  exact (same (fun i => (r (u i)).sum (t (u i))) x y hx hy).neg.and
    ((one u x y hx hy).or (one u y x hy hx))
end Poly

namespace Poly
open Counting
open scoped Classical

def enumSplit {V : Type} [Fintype V] (r : Enum V) : Enum (SplitV V) :=
  enumPack (r.prod (Enum.fin (Fintype.card V+2))) (r.prod (Enum.fin (Fintype.card V+1)))
    (inside (Fintype.card V+1))

variable {E : Env} {A : E.I → Type} [∀ i, Fintype (A i)]
  {r : ∀ i, Enum (A i)} {G : ∀ i, SimpleGraph (A i)}

theorem drawLinks (h : Drawable E r G) :
    Drawable E (fun i => (r i).prod (Enum.fin (Fintype.card (A i)+2)))
      (fun i => @links _ _ (G i) (r i).numbering) := by
  have k := h.card.succ.succ
  refine ⟨h.size.mul k,?_⟩
  intro F u a b ha hb
  let s i := r (u i)
  let t i := Enum.fin (Fintype.card (A (u i))+2)
  obtain ⟨x,y⟩ := unpackProd s t a (h.size.w u) (k.w u) ha
  obtain ⟨z,w⟩ := unpackProd s t b (h.size.w u) (k.w u) hb
  have e := h.test u (fun i => (a i).1) (fun i => (b i).1) x z
  have f : NatP F (fun i => (s i).val (b i).1+1 + (t i).size * (s i).val (a i).1) :=
    z.succ.add ((k.w u).mul x)
  have g := x.succ.add ((k.w u).mul z)
  apply (e.and ((ha.eq f).and (hb.eq g))).congr
  intro i
  let _ := (r (u i)).numbering
  change _ ↔ (G (u i)).Adj (a i).1 (b i).1 ∧ a i = pin (a i).1 (b i).1 ∧
    b i = pin (b i).1 (a i).1
  have q (x y : Port (A (u i))) : x = y ↔ ((s i).prod (t i)).val x =
      ((s i).prod (t i)).val y := ((s i).prod (t i)).inj.eq_iff.symm
  rw [q (a i) (pin _ _),q (b i) (pin _ _),Enum.vp _ _ (pin _ _),Enum.vp _ _ (pin _ _)]
  rfl

theorem drawSplit (h : Drawable E r G) :
    Drawable E (fun i => enumSplit (r i)) (fun i => @splitGraph _ _ (G i) (r i).numbering) := by
  let s i := (r i).prod (Enum.fin (Fintype.card (A i)+1))
  have k := h.card.succ
  have z := ((num 2).mul k).succ
  apply drawWire (drawLinks h) s (h.size.mul k) (z.add z)
    (fun _ => src) (fun _ => dst)
  intro F u x hx
  obtain ⟨p,q⟩ := unpackProd (fun i => r (u i)) (fun i => Enum.fin (Fintype.card (A (u i))+1))
    x (h.size.w u) (k.w u) hx
  have t := (k.succ.w u).mul p
  exact ⟨(q.add t).congr fun _ => by rw [Enum.vp];rfl,
    (q.succ.add t).congr fun _ => by rw [Enum.vp];rfl⟩
end Poly

namespace Poly
open Counting Tableau
open scoped Classical

noncomputable def enumClause {K J : Type} (r : Enum K) (t : Enum J)
    (S D : Type) [Fintype S] [Fintype D] : Enum (Clause K S J D) :=
  r.sum ((r.prod (Enum.rigid (S × S))).sum (t.prod (Enum.rigid (D → S))))

variable {E : Env} {K J : E.I → Type} {S D : Type} [Fintype S] [Fintype D]
  {r : ∀ i, Enum (K i)} {t : ∀ i, Enum (J i)}
  {ports : ∀ i, J i → D → K i} {test : ∀ i, J i → (D → S) → Prop}

structure GridP (E : Env) {K J : E.I → Type} {S D : Type}
    (r : ∀ i, Enum (K i)) (t : ∀ i, Enum (J i))
    (ports : ∀ i, J i → D → K i) (test : ∀ i, J i → (D → S) → Prop) : Prop where
  keys : NatP E (fun i => (r i).size)
  rules : NatP E (fun i => (t i).size)
  port : ∀ ⦃F : Env⦄ (u : Map F E) (x : ∀ i, J (u i)),
    NatP F (fun i => (t (u i)).val (x i)) → ∀ d,
      NatP F (fun i => (r (u i)).val (ports (u i) (x i) d))
  check : ∀ ⦃F : Env⦄ (u : Map F E) (x : ∀ i, J (u i)),
    NatP F (fun i => (t (u i)).val (x i)) → ∀ f,
      Test F (fun i => test (u i) (x i) f)

set_option maxHeartbeats 800000 in
theorem drawCNF [∀ i, Fintype (K i)] (h : GridP E r t ports test) :
    Drawable E (fun i => enumLit ((r i).prod (Enum.rigid S)) (enumClause (r i) (t i) S D))
      (fun i => formulaGraph (cnf (ports i) (test i))) := by
  let R i := (r i).prod (Enum.rigid (S × S))
  let T i := (t i).prod (Enum.rigid (D → S))
  have sr : NatP E (fun i => (R i).size) := h.keys.mul (num _)
  have st : NatP E (fun i => (T i).size) := h.rules.mul (num _)
  have sv := h.keys.mul (num (Enum.rigid S).size)
  apply drawLit _ sv (h.keys.add (sr.add st))
  intro F u c x hc hx
  obtain ⟨hv,hb⟩ := unpackProd (fun i => (r (u i)).prod (Enum.rigid S))
    (fun _ => Enum.rigid Bool) x (sv.w u) (num _) hx
  obtain ⟨hi,ha⟩ := unpackProd (fun i => r (u i)) (fun _ => Enum.rigid S)
    (fun i => (x i).1) (h.keys.w u) (num _) hv
  have bit (b : Bool) := same (fun _ => Enum.rigid Bool) (fun i => (x i).2)
    (fun _ => b) hb (num _)
  have sym (s : S) := same (fun _ => Enum.rigid S) (fun i => (x i).1.2)
    (fun _ => s) ha (num _)
  apply unpackSum (fun i => r (u i)) (fun i => (R (u i)).sum (T (u i))) c
    (h.keys.w u) ((sr.add st).w u) hc (fun i y => cnf (ports (u i)) (test (u i)) y (x i))
  · intro H v a w
    exact (same (fun i => r (u (v i))) a (fun i => (x (v i)).1.1) w (hi.w v)).and
      ((bit true).w v)
  intro H v a w
  let m := u.comp v
  apply unpackSum (fun i => R (m i)) (fun i => T (m i)) a (sr.w m) (st.w m) w
    (fun i y => cnf (ports (m i)) (test (m i)) (.inr y) (x (v i)))
  · intro L z y hy
    let l := v.comp z
    let g := m.comp z
    obtain ⟨p,q⟩ := unpackProd (fun i => r (g i)) (fun _ => Enum.rigid (S × S))
      y (h.keys.w g) (num _) hy
    have e := same (fun i => r (g i)) (fun i => (y i).1) (fun i => (x (l i)).1.1) p (hi.w l)
    apply rigidCases (fun i => (y i).2) q (fun i b => b.1 = b.2 ∨
      ((y i).1 = (x (l i)).1.1 ∧ ((x (l i)).1.2 = b.1 ∨ (x (l i)).1.2 = b.2) ∧
        (x (l i)).2 = false))
    intro b
    exact (fixed _).or (e.and ((((sym b.1).or (sym b.2)).w l).and ((bit false).w l)))
  · intro L z y hy
    let l := v.comp z
    let g := m.comp z
    obtain ⟨p,q⟩ := unpackProd (fun i => t (g i)) (fun _ => Enum.rigid (D → S))
      y (h.rules.w g) (num _) hy
    apply rigidCases (fun i => (y i).2) q (fun i f => test (g i) (y i).1 f ∨
      ∃ d, ports (g i) (y i).1 d = (x (l i)).1.1 ∧ (x (l i)).1.2 = f d ∧ (x (l i)).2 = false)
    intro f
    apply (h.check g (fun i => (y i).1) p f).or
    apply (finiteAny Finset.univ (fun i d => ports (g i) (y i).1 d = (x (l i)).1.1 ∧
      (x (l i)).1.2 = f d ∧ (x (l i)).2 = false) ?_).congr (fun _ => by simp)
    intro d
    exact (same (fun i => r (g i)) (fun i => ports (g i) (y i).1 d)
      (fun i => (x (l i)).1.1) (h.port g (fun i => (y i).1) p d) (hi.w l)).and
      (((sym (f d)).w l).and ((bit false).w l))
end Poly

namespace Poly
open Tableau OMA.S_mo_72775
open scoped Classical

def enumKey (l t : ℕ) : Enum (Key l t) :=
  (Enum.fin (t+1)).prod (Enum.fin (l+t+2))

noncomputable def enumRule (l t : ℕ) : Enum (Rule l t) :=
  (Enum.fin (l+t+2)).sum (((Enum.fin t).prod (Enum.fin (l+t+2))).sum (Enum.rigid Unit))

variable {E : Env} {x : E.I → Bits} {l t j : E.I → ℕ}

theorem optionCases (h : Fast E x) (a : NatP E j) (P : E.I → Option Bool → Prop)
    (w : ∀ b, Test E (fun i => P i b)) : Test E (fun i => P i (x i)[j i]?) := by
  have z := a.lt h.len
  have b := h.atBit a
  apply ((z.neg.and (w none)).or (z.and
    ((b.and (w (some true))).or (b.neg.and (w (some false)))))).congr
  intro i
  by_cases e : j i < (x i).length
  · rw [List.getElem?_eq_getElem e]
    cases (x i)[j i]'e <;> simp [e]
  · simp [e]

theorem startsFast (h : Fast E x) (a : NatP E l) (b : ∀ i, Col (l i) (t i))
    (hb : NatP E (fun i => (b i).val)) (M : Machine) (c : Cell M) :
    Test E (fun i => begins M (x i) (l i) (t i) (b i) c) := by
  apply optionCases h hb (fun i v => if (b i).val < l i then
    ∃ y, c = (some M.start,![v,some y,none]) else c = (some M.start,![v,none,none]))
  intro v
  have p := hb.lt a
  apply ((p.and (fixed (∃ y, c = (some M.start,![v,some y,none])))).or
    (p.neg.and (fixed (c = (some M.start,![v,none,none]))))).congr
  intro i
  split <;> rename_i e <;> simp [e]

def advance (M : Machine) (z : Bool) (top left here right : Cell M) : Cell M :=
  match top.1 with
  | none => here
  | some q =>
    match M.step q top.2 with
    | .halt => (none,here.2)
    | .push i b r => (some r, Function.update here.2 i (if z then some b else left.2 i))
    | .pop i r => (some r, Function.update here.2 i (right.2 i))
    | .query _ => here

theorem stepFast (M : Machine) (f : Fin 5 → Cell M) {N : E.I → ℕ}
    (b : ∀ i, Fin (N i+2)) (hb : NatP E (fun i => (b i).val)) :
    Test E (fun i => f 4 = localStep M (b i) (f 0) (f 1) (f 2) (f 3)) := by
  have p := hb.eq (num 0)
  let P z := f 4 = advance M z (f 0) (f 1) (f 2) (f 3)
  apply ((p.and (fixed (P true))).or (p.neg.and (fixed (P false)))).congr
  intro i
  unfold P localStep advance
  cases (f 0).1 with
  | none => by_cases e : (b i).val = 0 <;> simp [e]
  | some q =>
    cases d : M.step q (f 0).2 <;> by_cases e : (b i).val = 0 <;> simp [e,d]

theorem keyRank (hl : NatP E l) (ht : NatP E t) (k : ∀ i, Key (l i) (t i))
    (a : NatP E (fun i => (k i).1.val)) (b : NatP E (fun i => (k i).2.val)) :
    NatP E (fun i => (enumKey (l i) (t i)).val (k i)) :=
  (b.add ((hl.add ht).succ.succ.mul a)).congr fun _ => by unfold enumKey;rw [Enum.vp];rfl

theorem portRank (hl : NatP E l) (ht : NatP E t)
    (y : ∀ i, Fin (t i) × Col (l i) (t i)) (d : Fin 5)
    (h : NatP E (fun i => ((Enum.fin (t i)).prod (Enum.fin (l i+t i+2))).val (y i))) :
    NatP E (fun i => (enumKey (l i) (t i)).val (inputs (l i) (t i) (.inr (.inl (y i))) d)) := by
  have u := (hl.add ht).succ
  obtain ⟨a,b⟩ := unpackProd (fun i => Enum.fin (t i)) (fun i => Enum.fin (l i+t i+2))
    y ht u.succ h
  have m := (selectNat (b.succ.lt u) b.succ u).congr
    (m := fun i => min ((y i).2.val+1) (l i+t i+1)) fun _ => by
      split <;> rename_i e
      · exact (min_eq_left (le_of_lt e)).symm
      · exact (min_eq_right (le_of_not_gt e)).symm
  apply keyRank hl ht
  · fin_cases d
    exacts [a,a,a,a,a.succ]
  · fin_cases d
    exacts [num 0,b.sub (num 1),b,m,b]
end Poly

namespace Poly
open Tableau OMA.S_mo_72775
open scoped Classical
variable {E : Env} {x : E.I → Bits} {l t : E.I → ℕ}

set_option maxHeartbeats 500000 in
theorem gridP (M : Machine) (h : Fast E x) (a : NatP E l) (b : NatP E t) :
    GridP E (fun i => enumKey (l i) (t i)) (fun i => enumRule (l i) (t i))
      (fun i => inputs (l i) (t i)) (fun i => rules M (x i) (l i) (t i)) := by
  have c := (a.add b).succ.succ
  have z := b.succ.mul c
  let R i := (Enum.fin (t i)).prod (Enum.fin (l i+t i+2))
  let U := Enum.rigid Unit
  have d : NatP E (fun i => (R i).size) := b.mul c
  have e := d.add (num U.size)
  refine ⟨z,c.add e,?_,?_⟩
  · intro F u y hy k
    let P (i : F.I) (j : Rule (l (u i)) (t (u i))) :=
      (enumKey (l (u i)) (t (u i))).val (inputs (l (u i)) (t (u i)) j k)
    apply byLt (z.w u) (fun i => ((enumKey (l (u i)) (t (u i))).idx _).isLt.le)
    intro H v j hj
    let w := u.comp v
    apply unpackSum (fun i => Enum.fin (l (w i)+t (w i)+2)) (fun i => (R (w i)).sum U)
      (fun i => y (v i)) (c.w w) (e.w w) (hy.w v) (fun i r => (j i).val < P (v i) r)
    · intro L s m hm
      let q := w.comp s
      exact (hj.w s).lt (keyRank (a.w q) (b.w q) (fun i => (0,m i)) (num 0) hm)
    · intro L s m hm
      let q := w.comp s
      apply unpackSum (fun i => R (q i)) (fun _ => U) m (d.w q) (num _) hm
        (fun i r => (j (s i)).val < P (v (s i)) (.inr r))
      · intro K g r hr
        exact ((hj.w s).w g).lt (portRank (a.w (q.comp g)) (b.w (q.comp g)) r k hr)
      · intro K g r _
        let f := q.comp g
        apply ((hj.w s).w g).lt
        apply keyRank (a.w f) (b.w f)
        · fin_cases k <;> exact b.w f
        · fin_cases k
          exacts [num 0,num 1,num 0,num 0,num 0]
  · intro F u y hy f
    let Q (i : E.I) (j : Rule (l i) (t i)) := rules M (x i) (l i) (t i) j f
    apply unpackSum (fun i => Enum.fin (l (u i)+t (u i)+2)) (fun i => (R (u i)).sum U)
      y (c.w u) (e.w u) hy (fun i => Q (u i))
    · intro H v m hm
      exact startsFast (h.w (u.comp v)) (a.w (u.comp v)) m hm M (f 0)
    · intro H v m hm
      let w := u.comp v
      apply unpackSum (fun i => R (w i)) (fun _ => U) m (d.w w) (num _) hm
        (fun i r => Q (w i) (.inr r))
      · intro K g r hr
        let q := w.comp g
        have p := unpackProd (fun i => Enum.fin (t (q i)))
          (fun i => Enum.fin (l (q i)+t (q i)+2)) r (b.w q) (c.w q) hr
        exact stepFast M f (N := fun i => l (q i)+t (q i)) (fun i => (r i).2) p.2
      · intro K g _ _
        exact fixed ((f 0).1 = none ∧ (f 0).2 2 = some true ∧ (f 1).2 2 = none)
end Poly

namespace Poly
open StackCode OMA.S_mo_72775 Polynomial

def unwrap := StackCode.seq (loop more (StackCode.seq (pop 0) (transfer 0 1)))
  (StackCode.seq (pop 0) restore)

theorem unwrapRun {x y : Bits} {o : Oracle} :
    Runs unwrap o ![word x,[],y] ![x,[],y] (5*x.length+2+(1+(4*x.length+2))) := by
  have z (b : Bits) : Runs (loop more (StackCode.seq (pop 0) (transfer 0 1))) o
      ![word x,b,y] ![[false],x.reverse ++ b,y] (5*x.length+2) := by
    induction x generalizing b with
    | nil => exact stop rfl
    | cons v x ih =>
      rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
        show 5*(x.length+1)+2 = 1+2+(5*x.length+2)+2 by omega]
      exact repeat_step rfl (tail_zero.seq (transfer01 v)) (ih (v::b))
  have h := (z []).seq (tail_zero.seq restore_runs)
  simpa [unwrap] using h

def input : Env where
  I := Bits
  data x := [x]
  size x := x.length
  bound := ⟨C 2*X+1,by simp [tape,word_length]⟩

theorem inputFast : Fast input (fun i => i) :=
  (get (E := input) (f := fun i => i) (fun _ => []) (fun _ => []) 0
    (fun _ => rfl) (fun _ => rfl)).reverse.congr fun _ => List.reverse_reverse _

theorem emit {f : Bits → Bits} (h : Fast input f) :
    ∃ (p : Code) (b : Polynomial ℕ), ∀ x : Bits,
      ∃ k, Runs p graphOracle ![x,[],[]] ![x,[],f x] k ∧ k < b.eval x.length := by
  obtain ⟨p,b,hp⟩ := h.eval
  refine ⟨StackCode.seq (StackCode.seq shift pack) (StackCode.seq p unwrap),
    C 18*X+C 11+b,fun x => ?_⟩
  obtain ⟨k,hk,tk⟩ := hp x graphOracle
  have r := shiftRun (o := graphOracle) (a := x) (b := []) (c := [])
  rw [List.append_nil] at r
  have s := r.seq (packing x)
  rw [List.append_nil] at s
  change Runs p graphOracle ![tape [x],[],[]] ![tape [x],[],f x] k at hk
  simp only [tape,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,
    List.append_nil] at hk
  refine ⟨_,s.seq (hk.seq unwrapRun),?_⟩
  have le : k ≤ b.eval x.length := le_trans (Nat.le_add_right _ _) tk
  rw [eval_add,eval_add,eval_C,eval_mul,eval_C,eval_X]
  omega
end Poly

namespace Poly
open StackCode OMA.S_mo_72775 Tableau Counting
open scoped Classical

noncomputable def lit (M : Machine) (l t : ℕ) :=
  enumLit ((enumKey l t).prod (Enum.rigid (Cell M)))
    (enumClause (enumKey l t) (enumRule l t) (Cell M) (Fin 5))

noncomputable def baseEnum (M : Machine) (x : Bits) (l t : ℕ) : Enum (Base M x l t) :=
  enumBip (lit M l t) (formulaGraph (formula M x l t))

variable {E : Env} {x : E.I → Bits} {l t : E.I → ℕ}

theorem drawH (M : Machine) (h : Fast E x) (a : NatP E l) (b : NatP E t) :
    Drawable E (fun i => lit M (l i) (t i))
      (fun i => formulaGraph (formula M (x i) (l i) (t i))) :=
  drawCNF (gridP M h a b)

set_option synthInstance.maxSize 4096 in
theorem drawBase (M : Machine) (h : Fast E x) (a : NatP E l) (b : NatP E t) :
    Drawable E (fun i => baseEnum M (x i) (l i) (t i))
      (fun i => bipGraph (formula M (x i) (l i) (t i))) :=
  drawBip (drawH M h a b)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 800000 in
theorem prepare (M : Machine) (l t : Polynomial ℕ) : Prepare M l t := by
  let r (x : Bits) := baseEnum M x (l.eval x.length) (t.eval x.length)
  have s := drawBase M inputFast (inputFast.len.poly l) (inputFast.len.poly t)
  have g := (drawSplit s).graph.encode
  obtain ⟨p,b,h⟩ := emit g
  exact ⟨p,b,fun x => ⟨(r x).numbering,(enumSplit (r x)).numbering,h x⟩⟩
end Poly

namespace Poly
open OMA.S_mo_72775
open scoped Classical
variable {E F : Env} {x y j n : E.I → ℕ}

def Bin (E : Env) (x : E.I → ℕ) := Fast E (fun i => (x i).bits)

theorem Bin.w (h : Bin E x) (u : Map F E) : Bin F (fun i => x (u i)) := by
  unfold Bin at *
  exact h.w u

theorem Bin.congr (h : Bin E x) (e : ∀ i, x i = y i) : Bin E y := funext e ▸ h

theorem Bin.size (h : Bin E x) : NatP E (fun i => (x i).size) := by
  unfold Bin at h
  exact h.len.congr fun _ => Nat.size_eq_bits_len _

theorem binNum (m : ℕ) : Bin E (fun _ => m) := constantWord _

theorem Bin.bit (h : Bin E x) (a : NatP E j) :
    Test E (fun i => (x i).testBit (j i) = true) := by
  unfold Bin at h
  apply (h.atBit a).congr
  intro i
  rw [Nat.testBit_eq_inth,List.getI_eq_getElem?_getD]
  cases (x i).bits[j i]? <;> simp

theorem bitStep (m k : ℕ) : m / 2^k =
    2 * (m / 2^(k+1)) + (m.testBit k).toNat := by
  rw [pow_succ,←Nat.div_div_eq_div_mul,Nat.testBit_eq_decide_div_mod_eq]
  by_cases e : m / 2^k % 2 = 1 <;> simp [e] <;> omega

theorem Bin.digit (h : Bin E x) {b : E.I → Bool} (a : Test E (fun i => b i = true)) :
    Bin E (fun i => 2*x i+(b i).toNat) := by
  unfold Bin at *
  apply (a.ite (h.cons true) (h.live.ite (h.cons false) nil)).congr
  intro i
  dsimp only
  cases b i with
  | true => simp [Nat.bit1_bits]
  | false =>
    by_cases z : x i = 0
    · simp [z,Nat.zero_bits]
    have w : (x i).bits ≠ [] := by
      intro r
      have t := Nat.size_pos.mpr (Nat.pos_of_ne_zero z)
      rw [← Nat.size_eq_bits_len,r] at t
      simp at t
    simp [w,Nat.bit0_bits _ z]

theorem assemble (a : NatP E n) (bound : ∀ i, x i < 2^n i)
    (bit : ∀ ⦃F : Env⦄ (u : Map F E) (j : F.I → ℕ), NatP F j →
      Test F (fun i => (x (u i)).testBit (j i) = true)) : Bin E x := by
  obtain ⟨p,hp⟩ := a.small
  have r := down a (fun i j => (x i / 2^j).bits)
  simp only [pow_zero,Nat.div_one] at r
  refine r ⟨p,?_⟩ ?_ ?_
  · intro i j _
    rw [Nat.size_eq_bits_len]
    exact (Nat.size_le_size (Nat.div_le_self _ _)).trans ((Nat.size_le.mpr (bound i)).trans (hp i))
  · exact nil.congr fun i => by rw [Nat.div_eq_of_lt (bound i),Nat.zero_bits]
  · intro F u k _ hk prev
    have t : Bin F (fun i => x (u i) / 2^(k i+1)) := prev
    exact (t.digit (b := fun i => (x (u i)).testBit (k i)) (bit u k hk)).congr
      fun i => (bitStep _ _).symm

theorem Bin.low (h : Bin E x) (a : NatP E n) : Bin E (fun i => x i % 2^n i) := by
  refine assemble a (fun i => Nat.mod_lt _ (by positivity)) ?_
  intro F u k hk
  exact ((hk.lt (a.w u)).and ((h.w u).bit hk)).congr fun _ => by simp

theorem Bin.flip (h : Bin E x) (a : NatP E n) (e : ∀ i, x i < 2^n i) :
    Bin E (fun i => 2^n i - (x i+1)) := by
  refine assemble a (fun i => by have := e i;omega) ?_
  intro F u k hk
  apply ((hk.lt (a.w u)).and ((h.w u).bit hk).neg).congr
  intro i
  rw [Nat.testBit_two_pow_sub_succ (e _)]
  simp
end Poly

namespace Poly
open scoped Classical

def carry (x y : ℕ) : ℕ → Bool
  | 0 => false
  | j+1 => decide (2 ≤ (x.testBit j).toNat + (y.testBit j).toNat + (carry x y j).toNat)

theorem bitBound (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

theorem carrySpec (x y j : ℕ) :
    (x+y)/2^j = x/2^j + y/2^j + (carry x y j).toNat := by
  induction j with
  | zero => simp [carry]
  | succ j ih =>
    rw [bitStep (x+y) j,bitStep x j,bitStep y j] at ih
    have a := bitBound (x.testBit j)
    have b := bitBound (y.testBit j)
    have c := bitBound (carry x y j)
    have d := bitBound ((x+y).testBit j)
    rw [carry]
    by_cases e : 2 ≤ (x.testBit j).toNat + (y.testBit j).toNat + (carry x y j).toNat <;>
      simp only [e,decide_true,decide_false,Bool.toNat_true,Bool.toNat_false] <;> omega

theorem sumBit (x y j : ℕ) :
    (x+y).testBit j = true ↔
    ((x.testBit j).toNat + (y.testBit j).toNat + (carry x y j).toNat) % 2 = 1 := by
  rw [show (x+y).testBit j = decide ((x+y)/2^j%2=1) from Nat.testBit_eq_decide_div_mod_eq,
    decide_eq_true_eq,carrySpec,bitStep x j,bitStep y j]
  omega

variable {E : Env} {x y k : E.I → ℕ}

theorem boolCases {b : E.I → Bool} (h : Test E (fun i => b i = true))
    (P : E.I → Bool → Prop) (f : ∀ z, Test E (fun i => P i z)) :
    Test E (fun i => P i (b i)) := by
  apply ((h.and (f true)).or (h.neg.and (f false))).congr
  intro i
  cases b i <;> simp

theorem gate {a b c : E.I → Bool} (ha : Test E (fun i => a i = true))
    (hb : Test E (fun i => b i = true)) (hc : Test E (fun i => c i = true))
    (P : Bool → Bool → Bool → Prop) : Test E (fun i => P (a i) (b i) (c i)) :=
  boolCases ha (fun i u => P u (b i) (c i)) fun u =>
    boolCases hb (fun i v => P u v (c i)) fun v =>
      boolCases hc (fun _ w => P u v w) fun _ => fixed _

theorem sameDecision (P : Prop) (d e : Decidable P) : @decide P d = @decide P e := by
  rw [Subsingleton.elim d e]

theorem carryFast (a : Bin E x) (b : Bin E y) (t : NatP E k) :
    Test E (fun i => carry (x i) (y i) (k i) = true) := by
  suffices Fast E (fun i => [carry (x i) (y i) (k i)]) from
    this.bit.congr fun _ => by simp
  refine down t (fun i j => [carry (x i) (y i) (k i - j)]) ⟨1,by simp⟩ ?_ ?_
  · simp only [Nat.sub_self,carry];exact constantWord _
  · intro F u j hj w r
    have s := (t.w u).sub w.succ
    have c : Test F (fun i => carry (x (u i)) (y (u i)) (k (u i)-(j i+1)) = true) :=
      r.bit.congr fun _ => by simp
    have g := gate ((a.w u).bit s) ((b.w u).bit s) c
      (fun v z p => 2 ≤ v.toNat+z.toNat+p.toNat)
    unfold Test at g
    apply g.congr
    intro i
    rw [show k (u i)-j i = k (u i)-(j i+1)+1 by have := hj i;omega,carry]
    simp only [List.cons.injEq,and_true]
    exact sameDecision _ _ _

theorem Bin.add (a : Bin E x) (b : Bin E y) : Bin E (fun i => x i+y i) := by
  refine assemble (a.size.add b.size).succ ?_ ?_
  · intro i
    have u := Nat.size_le.mp (show (x i).size ≤ (x i).size + (y i).size by omega)
    have v := Nat.size_le.mp (show (y i).size ≤ (x i).size + (y i).size by omega)
    rw [pow_succ]
    omega
  · intro F u j w
    exact (gate ((a.w u).bit w) ((b.w u).bit w) (carryFast (a.w u) (b.w u) w)
      (fun v z p => (v.toNat+z.toNat+p.toNat)%2=1)).congr fun _ => (sumBit ..).symm
end Poly

namespace Poly
open scoped Classical
variable {E : Env} {x y : E.I → ℕ}

theorem reduceFast (a : Bin E x) (b : Bin E y) (lt : ∀ i, x i < 2*y i) :
    Bin E (fun i => x i % y i) := by
  let n (i : E.I) := (x i).size + (y i).size
  have w : NatP E n := a.size.add b.size
  have l (i) : x i < 2^n i := Nat.size_le.mp (Nat.le_add_right ..)
  have r (i) : y i < 2^n i := Nat.size_le.mp (Nat.le_add_left ..)
  let z i := x i + (2^n i - (y i+1)) + 1
  have t : Bin E z := (a.add (b.flip w r)).add (binNum 1)
  have h := t.bit w
  have g := t.low w
  unfold Bin at g a
  apply (h.ite g a).congr
  intro i
  dsimp only
  have u := l i
  have v := r i
  have q := lt i
  by_cases e : x i < y i
  · rw [if_neg (by rw [Nat.testBit_eq_false_of_lt (show z i < 2^n i by unfold z;omega)];simp),
      Nat.mod_eq_of_lt e]
  · have d : z i = 2^n i + (x i-y i) := by unfold z;omega
    have s : x i-y i < 2^n i := by omega
    rw [d,Nat.testBit_two_pow_add_eq,Nat.testBit_eq_false_of_lt s]
    simp only [Bool.not_false,↓reduceIte,Nat.add_mod_left,Nat.mod_eq_of_lt s]
    rw [Nat.mod_eq_sub_mod (le_of_not_gt e),Nat.mod_eq_of_lt (show x i-y i < y i by omega)]

theorem modStep (x y j : ℕ) :
    (2 * ((x / 2^(j+1)) % y) + (x.testBit j).toNat) % y = (x / 2^j) % y := by
  conv_rhs => rw [bitStep]
  rw [Nat.add_mod,Nat.mul_mod, Nat.mod_mod,← Nat.mul_mod,← Nat.add_mod]

theorem Bin.rem (a : Bin E x) (b : Bin E y) (pos : ∀ i, 0 < y i) :
    Bin E (fun i => x i % y i) := by
  obtain ⟨p,hp⟩ := b.size.small
  have r := down a.size (fun i j => ((x i / 2^j) % y i).bits)
  simp only [pow_zero,Nat.div_one] at r
  refine r ⟨p,?_⟩ ?_ ?_
  · intro i j _
    rw [Nat.size_eq_bits_len]
    exact (Nat.size_le_size (Nat.mod_lt _ (pos i)).le).trans (hp i)
  · exact nil.congr fun i => by
      rw [Nat.div_eq_of_lt (Nat.size_le.mp le_rfl),Nat.zero_mod,Nat.zero_bits]
  · intro F u j _ w g
    have z : Bin F (fun i => (x (u i) / 2^(j i+1)) % y (u i)) := g
    have l := z.digit (b := fun i => (x (u i)).testBit (j i)) ((a.w u).bit w)
    apply (reduceFast l (b.w u) ?_).congr (fun _ => modStep ..)
    intro i
    have e := Nat.mod_lt (x (u i)/2^(j i+1)) (pos (u i))
    have d := bitBound ((x (u i)).testBit (j i))
    omega
end Poly

namespace Poly
open OMA.S_mo_72775 Polynomial
variable {E : Env} {x y : E.I → Bits} {n : E.I → ℕ}

def duo (a b : Bits) := unary a.length ++ false :: (a ++ b)

theorem Fast.duo (a : Fast E x) (b : Fast E y) :
    Fast E (fun i => Poly.duo (x i) (y i)) := by
  have h := a.len
  unfold NatP at h
  exact h.append ((a.append b).cons false)

theorem separate (h : Fast E (fun i => duo (x i) (y i))) : Fast E x ∧ Fast E y := by
  have a : NatP E (fun i => (x i).length) := h.size.congr fun _ => Subcubic.size_prefix ..
  have w : Fast E (fun i => x i ++ y i) := by
    apply (h.drop a.succ).congr
    intro i
    rw [duo,←List.singleton_append,←List.append_assoc]
    have e : (unary (x i).length ++ [false]).length = (x i).length + 1 := by simp [ulen]
    exact e ▸ List.drop_left (l₁ := unary (x i).length ++ [false]) (l₂ := x i ++ y i)
  have b := (w.len.sub a).congr (m := fun i => (y i).length) fun _ => by simp
  refine ⟨(w.reverse.drop b).reverse.congr ?_,(w.drop a).congr fun _ => List.drop_left⟩
  intro i
  rw [List.reverse_append]
  simp

theorem fibBound (j : ℕ) : (Nat.fib j).bits.length ≤ j := by
  rw [Nat.size_eq_bits_len,Nat.size_le]
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more j a b =>
    rw [Nat.fib_add_two,pow_succ]
    rw [pow_succ] at b ⊢
    omega

def fibPair (j : ℕ) := duo (Nat.fib j).bits (Nat.fib (j+1)).bits

theorem NatP.fib (a : NatP E n) : Bin E (fun i => Nat.fib (n i)) := by
  obtain ⟨p,hp⟩ := a.small
  suffices Fast E (fun i => fibPair (n i)) from
    (separate (x := fun i => (Nat.fib (n i)).bits)
      (y := fun i => (Nat.fib (n i+1)).bits) this).1
  refine down a (fun i j => fibPair (n i-j)) ⟨C 3*p+C 2,?_⟩ ?_ ?_
  · intro i j _
    simp only [fibPair,duo,List.length_append,ulen,List.length_cons,eval_add,eval_C,eval_mul]
    have v := fibBound (n i-j)
    have w := fibBound (n i-j+1)
    have := hp i
    omega
  · simp only [Nat.sub_self];exact constantWord _
  · intro F u j hj _ r
    let m (i : F.I) := n (u i)-(j i+1)
    obtain ⟨v,w⟩ := separate (x := fun i => (Nat.fib (m i)).bits)
      (y := fun i => (Nat.fib (m i+1)).bits) r
    have c : Bin F (fun i => Nat.fib (m i)) := v
    have d : Bin F (fun i => Nat.fib (m i+1)) := w
    have g := c.add d
    unfold Bin at g
    apply (w.duo g).congr
    intro i
    rw [show n (u i)-j i = m i+1 by unfold m;have := hj i;omega,fibPair,Nat.fib_add_two]
end Poly

namespace Poly
open StackCode OMA.S_mo_72775 Polynomial

def slide := loop (fun h => (h 0).isSome) (transfer 0 1)

theorem sliding {a b c : Bits} {o : Oracle} :
    Runs slide o ![a,b,c] ![[],a.reverse ++ b,c] (4*a.length+2) := by
  induction a generalizing b with
  | nil => exact stop rfl
  | cons v a ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      show 4*(a.length+1)+2 = 2+(4*a.length+2)+2 by omega]
    exact repeat_step rfl (transfer01 v) (ih (b := v::b))

def loadAnswer := StackCode.seq (StackCode.seq slide pack) (StackCode.seq moveBack pack)

theorem loading (x y : Bits) {o : Oracle} :
    Runs loadAnswer o ![x,[],y] ![tape [x.reverse,y.reverse],[],[]]
      ((4*x.length+2+(1+(5*y.length+2))) + (4*x.length+2+(1+(5*x.length+2)))) := by
  have h := sliding (o := o) (a := x) (b := []) (c := y)
  rw [List.append_nil] at h
  have w := packing (o := o) (a := []) (b := x.reverse) y.reverse
  rw [List.reverse_reverse,List.length_reverse] at w
  have t := backRun (o := o) (a := word y.reverse ++ []) (x := x.reverse) (b := [])
  rw [List.reverse_reverse,List.append_nil x,List.length_reverse] at t
  exact (h.seq w).seq (t.seq (storeRev x))

def answerEnv (q : Polynomial ℕ) : Env where
  I := {z : Bits × ℕ // z.2.bits.length ≤ q.eval z.1.length}
  size i := i.val.1.length
  data i := [i.val.1.reverse,i.val.2.bits.reverse]
  bound := by
    refine ⟨C 2*X+C 2*q+C 2,fun i => ?_⟩
    simp [tape,word_length]
    have := i.property
    omega

theorem original (q : Polynomial ℕ) : Fast (answerEnv q) (fun i => i.val.1) :=
  (get (E := answerEnv q) (f := fun i => i.val.1.reverse) (fun _ => [])
    (fun i => [i.val.2.bits.reverse]) 0 (fun _ => rfl) (fun _ => rfl)).congr
    fun _ => List.reverse_reverse _

theorem oracleBits (q : Polynomial ℕ) : Bin (answerEnv q) (fun i => i.val.2) :=
  (get (E := answerEnv q) (f := fun i => i.val.2.bits.reverse)
    (fun i => [i.val.1.reverse]) (fun _ => []) 1 (fun _ => rfl) (fun _ => rfl)).congr
    fun _ => List.reverse_reverse _

theorem finishAnswer (q : Polynomial ℕ) (f : Bits → ℕ → ℕ)
    (h : Bin (answerEnv q) (fun i => f i.val.1 i.val.2)) :
    ∃ (p : Code) (b : Polynomial ℕ), ∀ (x : Bits) (k : ℕ),
      k.bits.length ≤ q.eval x.length →
      ∃ s j, Runs p graphOracle ![x,[],k.bits] s j ∧ j < b.eval x.length ∧
        s 2 = (f x k).bits := by
  unfold Bin at h
  obtain ⟨p,b,hp⟩ := h.eval
  refine ⟨StackCode.seq loadAnswer p,C 13*X+C 5*q+C 11+b,fun x k e => ?_⟩
  obtain ⟨j,r,t⟩ := hp ⟨(x,k),e⟩ graphOracle
  refine ⟨_,_,(loading x k.bits).seq r,?_,rfl⟩
  have le : j ≤ b.eval x.length := le_trans (Nat.le_add_right _ _) t
  simp only [eval_add,eval_mul,eval_C,eval_X]
  omega
end Poly

namespace Poly
open Tableau Counting OMA.S_mo_72775
open scoped Classical

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 800000 in
theorem decodeFast {E : Env} {x : E.I → Bits} {l t k : E.I → ℕ} (M : Machine)
    (h : Fast E x) (a : NatP E l) (b : NatP E t) (w : Bin E k) :
    Bin E (fun i => answer M (x i) (l i) (t i) (k i)) := by
  have B := (drawBase M h a b).card.succ
  have H := (drawH M h a b).card.succ
  have V := (gridP M h a b).keys
  have m := ((num 2).mul B).succ.succ.fib
  have r := w.rem m (fun i => lt_of_lt_of_le (by positivity) (grows _))
  have v := (V.mul (num (Enum.rigid (Cell M)).size)).mul (num (Enum.rigid Bool).size)
  have z : NatP E (fun i => Fintype.card ((Key (l i) (t i) × Cell M) × Bool)) :=
    v.congr fun i => (((enumKey (l i) (t i)).prod (Enum.rigid (Cell M))).prod
      (Enum.rigid Bool)).card.symm
  exact (r.low H).low z.succ

theorem decode (M : Machine) (l t : Polynomial ℕ) : Decode M l t := by
  let v := vertexPoly M l t
  let q := v + 1 + v*v
  have x := original q
  exact finishAnswer q (fun y => answer M y (l.eval y.length) (t.eval y.length))
    (decodeFast M x (x.len.poly l) (x.len.poly t) (oracleBits q))
end Poly

theorem OMA.solution : type_of% @OMA.S_mo_72775.main :=
  Tableau.sufficient Poly.checks Poly.prepare Poly.decode

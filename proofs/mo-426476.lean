import OMAStatements.S_mo_426476

namespace OMA.S_mo_426476.NFProof

variable {M : Type*} (N : NFU M)

def D (n : ℕ) (P : M → Prop) : Prop :=
  ∀ {Γ f}, Term N.toLanguage Γ n f → Strat N.toLanguage Γ (fun e => P (f e))

def B (n m : ℕ) (P : M → M → Prop) : Prop :=
  ∀ {Γ f g}, Term N.toLanguage Γ n f → Term N.toLanguage Γ m g →
    Strat N.toLanguage Γ (fun e => P (f e) (g e))

variable {N}

lemma collect {n P} (d : D N n P) :
    ∃ a, N.isSet a ∧ ∀ x, N.mem x a ↔ P x :=
  N.comprehension n P (d .head)

lemma singInj {x y : M} (h : N.singleton x = N.singleton y) : x = y :=
  (N.singleton_mem y x).mp (h ▸ (N.singleton_mem x x).mpr rfl : N.mem x (N.singleton y))

lemma pairLeft {x y a b : M} (h : N.pair x y = N.pair a b) : x = a := by
  have t := (N.pair_mem x y (N.singleton x)).mpr (.inl rfl)
  rw [h] at t
  rcases (N.pair_mem a b _).mp t with e | ⟨_, e⟩
  · exact singInj e
  · exact ((N.singleton_mem x a).mp ((e a).mpr (.inl rfl))).symm

lemma pairRightAux {x y a b : M} (h : N.pair x y = N.pair a b) : y = a ∨ y = b := by
  obtain ⟨s, hs, e⟩ := N.comprehension 0 (fun z => z = x ∨ z = y)
    (.or (.eq .head (.param x)) (.eq .head (.param y)))
  have t := (N.pair_mem x y s).mpr (.inr ⟨hs, e⟩)
  rw [h] at t
  have u := (e y).mpr (.inr rfl)
  rcases (N.pair_mem a b _).mp t with rfl | ⟨_, f⟩
  · exact .inl ((N.singleton_mem a y).mp u)
  · exact (f y).mp u

lemma pairInj {x y a b : M} (h : N.pair x y = N.pair a b) : x = a ∧ y = b := by
  have := pairLeft h
  have := pairRightAux h
  have := pairRightAux h.symm
  grind

lemma graph {n P} (d : B N n n P) :
    ∃ r, N.isSet r ∧ ∀ x y, Rel N.toLanguage r x y ↔ P x y := by
  obtain ⟨r, hr, e⟩ := N.comprehension (n+2)
    (fun p => ∃ x y, p = N.pair x y ∧ P x y)
    (.ex (n := n) (.ex (n := n) (.and
      (.eq (.tail (.tail .head)) (.pair (.tail .head) .head)) (d (.tail .head) .head))))
  refine ⟨r, hr, fun x y => (e _).trans ⟨?_, fun h => ⟨x, y, rfl, h⟩⟩⟩
  rintro ⟨a, b, t, u⟩
  obtain ⟨rfl, rfl⟩ := pairInj t
  exact u

variable (N)

def up : ℕ → M → M
  | 0, x => x
  | n+1, x => N.singleton (up n x)

variable {N}

lemma upInj (n : ℕ) : Function.Injective (up N n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih => exact fun _ _ h => ih (singInj h)

lemma tu (k : ℕ) {Γ n f} (h : Term N.toLanguage Γ n f) :
    Term N.toLanguage Γ (n+k) (fun e => up N k (f e)) := by
  induction k with
  | zero => exact h
  | succ k ih => exact .singleton ih

variable (N)

def code (r i : M) := N.pair r (up N 3 i)

-- Every relation occurs as a component of this graph.
def E (x y : M) := ∃ r i j, x = code N r i ∧ y = code N r j ∧ Rel N.toLanguage r i j

lemma dE (n : ℕ) : B N (n+5) (n+5) (E N) :=
  fun x y => .ex (n := n+3) (.ex (n := n) (.ex (n := n)
    (.and (.eq (.tail (.tail (.tail x))) (.pair (.tail (.tail .head)) (tu 3 (.tail .head))))
      (.and (.eq (.tail (.tail (.tail y))) (.pair (.tail (.tail .head)) (tu 3 .head)))
        (.mem (.pair (.tail .head) .head) (.tail (.tail .head)))))))

lemma edge (u r j : M) : E N u (code N r j) ↔
    ∃ i, u = code N r i ∧ Rel N.toLanguage r i j := by
  refine ⟨?_, fun ⟨i, h, e⟩ => ⟨r, i, j, h, rfl, e⟩⟩
  rintro ⟨s, i, k, h, t, e⟩
  obtain ⟨rfl, v⟩ := pairInj t
  obtain rfl := upInj 3 v
  exact ⟨i, h, e⟩

def Sim (P : M → M → Prop) :=
  ∀ x y, P x y → ∀ u, E N u x → ∃ v, E N v y ∧ P u v

-- The greatest internal simulation compares the ranks of nodes.
def S (x y : M) := ∃ r, Rel N.toLanguage r x y ∧ Sim N (Rel N.toLanguage r)

lemma ds : B N 5 5 (S N) :=
  fun x y => .ex (n := 8) (.and (.mem (.pair (.tail x) (.tail y)) .head)
    (.all (n := 5) (.all (n := 5)
      (.imp (.mem (.pair (.tail .head) .head) (.tail (.tail .head)))
        (.all (n := 5) (.imp (dE N 0 .head (.tail (.tail .head)))
          (.ex (n := 5) (.and (dE N 0 .head (.tail (.tail .head)))
            (.mem (.pair (.tail .head) .head) (.tail (.tail (.tail (.tail .head)))))))))))))

variable {N}

lemma coind {P} (d : B N 5 5 P) (h : Sim N P) {x y} (p : P x y) : S N x y := by
  obtain ⟨r, _, e⟩ := graph d
  refine ⟨r, (e x y).mpr p, ?_⟩
  intro a b t u f
  obtain ⟨v, g, q⟩ := h a b ((e a b).mp t) u f
  exact ⟨v, g, (e u v).mpr q⟩

lemma step (N : NFU M) : Sim N (S N) := by
  rintro x y ⟨r, p, h⟩ u f
  obtain ⟨v, g, q⟩ := h x y p u f
  exact ⟨v, g, r, q, h⟩

lemma sr (N : NFU M) (x : M) : S N x x :=
  coind (P := Eq) (fun a b => .eq a b)
    (by rintro a _ rfl u h; exact ⟨u, h, rfl⟩) rfl

lemma st {x y z : M} (h : S N x y) (k : S N y z) : S N x z := by
  refine coind (P := fun a b => ∃ c, S N a c ∧ S N c b)
    (fun a b => .ex (n := 5) (.and (ds N (.tail a) .head) (ds N .head (.tail b))))
    ?_ ⟨y, h, k⟩
  rintro a b ⟨c, i, j⟩ u e
  obtain ⟨v, f, p⟩ := step N _ _ i u e
  obtain ⟨w, g, q⟩ := step N _ _ j v f
  exact ⟨w, g, v, p, q⟩

lemma build {x y : M} (h : ∀ u, E N u x → ∃ v, E N v y ∧ S N u v) : S N x y := by
  refine coind (P := fun a b => S N a b ∨ a = x ∧ b = y)
    (fun a b => .or (ds N a b) (.and (.eq a (.param x)) (.eq b (.param y))))
    ?_ (.inr ⟨rfl, rfl⟩)
  rintro a b (p | ⟨rfl, rfl⟩) u e
  · obtain ⟨v, f, i⟩ := step N _ _ p u e
    exact ⟨v, f, .inl i⟩
  · obtain ⟨v, f, i⟩ := h u e
    exact ⟨v, f, .inl i⟩

lemma flip {x y : M} (h : ¬ S N y x) : S N x y := by
  refine coind (P := fun a b => ¬ S N b a) (fun a b => .neg (ds N b a)) ?_ h
  intro a b p u e
  by_contra! q
  exact p (build fun v f => ⟨u, e, q v f⟩)

lemma below {x y : M} (h : ¬ S N y x) : ∃ v, E N v y ∧ S N x v := by
  have aux : ∀ a b, ¬ S N b a → ∃ v, E N v b ∧ ∀ u, E N u a → ¬ S N v u := by
    intro a b p
    by_contra! q
    exact p (build q)
  obtain ⟨v, e, p⟩ := aux x y h
  exact ⟨v, e, coind (P := fun a b => ∀ u, E N u a → ¬ S N b u)
    (fun a b => .all (n := 5) (.imp (dE N 0 .head (.tail a)) (.neg (ds N (.tail b) .head))))
    (fun _ b q u f => aux u b (q u f)) p⟩

lemma top {P} (d : D N 5 P) (h : ∀ y, P y → ∃ v, E N v y ∧ P v)
    {y} (p : P y) (x : M) : S N x y := by
  refine coind (P := fun _ b => P b) (fun _ b => d b) ?_ p
  exact fun _ b q _ _ => h b q

lemma loopTop {y z : M} (e : E N z y) (s : S N y z) (x : M) : S N x y := by
  refine top (P := S N y) (fun b => ds N (.param y) b) ?_ (sr N y) x
  intro b h
  obtain ⟨v, f, i⟩ := step N _ _ h z e
  exact ⟨v, f, st s i⟩

lemma least {P} (d : D N 5 P) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → S N x y := by
  by_contra! q
  obtain ⟨x, p⟩ := h
  obtain ⟨y, r, i⟩ := q x p
  refine i (top (P := fun b => ∃ a, P a ∧ S N a b)
    (fun b => .ex (n := 5) (.and (d .head) (ds N .head (.tail b)))) ?_ ⟨y, r, sr N y⟩ x)
  rintro b ⟨a, t, u⟩
  obtain ⟨c, f, g⟩ := q a t
  obtain ⟨v, j, k⟩ := below (show ¬ S N b c from fun w => g (st u w))
  exact ⟨v, j, c, f, k⟩

-- No stratified family indexed by objects covers all ranks with one rank per index.
lemma diagonal {F} (d : B N 5 0 F)
    (full : ∀ x, ∃ i, F x i)
    (uniq : ∀ x y i, F x i → F y i → S N x y) : False := by
  obtain ⟨r, _, e⟩ := graph (P := fun i j => ∃ x y, F x i ∧ F y j ∧ ¬ S N y x)
    (n := 0) (N := N) (fun i j => .ex (n := 5) (.ex (n := 5)
      (.and (d (.tail .head) (.tail (.tail i)))
        (.and (d .head (.tail (.tail j))) (.neg (ds N .head (.tail .head)))))))
  let P := fun x => ∃ i, F x i ∧ ¬ S N x (code N r i)
  have dp : D N 5 P := fun x => .ex (n := 0)
    (.and (d (.tail x) .head) (.neg (ds N (.tail x) (.pair (.param r) (tu 3 .head)))))
  -- A least counterexample would simulate one of its own predecessors.
  have good : ∀ x i, F x i → S N x (code N r i) := by
    intro a b f
    by_contra h
    obtain ⟨x, ⟨i, p, q⟩, m⟩ := least dp ⟨a, b, f, h⟩
    obtain ⟨j, g⟩ := full (code N r i)
    have t : S N (code N r i) (code N r j) :=
      Classical.byContradiction fun k => q (m _ ⟨j, g, k⟩)
    have u := (e j i).mpr ⟨_, _, g, p, q⟩
    exact q (loopTop ((edge N _ r i).mpr ⟨j, rfl, u⟩) t x)
  -- A loop must then be simulated somewhere, contradicting minimality.
  obtain ⟨s, _, l⟩ := graph (N := N) (n := 0) (P := Eq) (fun x y => .eq x y)
  let t := code N s r
  have et : E N t t := (edge N _ s r).mpr ⟨r, rfl, (l r r).mpr rfl⟩
  obtain ⟨b, f⟩ := full t
  obtain ⟨x, ⟨i, p, h⟩, m⟩ := least (N := N)
    (P := fun x => ∃ i, F x i ∧ S N t (code N r i))
    (fun x => .ex (n := 0)
      (.and (d (.tail x) .head) (ds N (.param t) (.pair (.param r) (tu 3 .head)))))
    ⟨t, b, f, good t b f⟩
  obtain ⟨u, w, v⟩ := step N _ _ h t et
  obtain ⟨j, rfl, k⟩ := (edge N _ r i).mp w
  obtain ⟨y, z, g, a, c⟩ := (e j i).mp k
  exact c (st (uniq z x i a p) (m y ⟨j, g, v⟩))

lemma realize {a : M} {R} (d : B N 0 0 R)
    (refl : ∀ x, N.mem x a → R x x)
    (trans : ∀ x y z, R x y → R y z → R x z)
    (anti : ∀ x y, R x y → R y x → x = y)
    (total : ∀ x y, N.mem x a → N.mem y a → R x y ∨ R y x)
    (minim : ∀ s, (∃ x, N.mem x s ∧ N.mem x a) →
      ∃ x, N.mem x s ∧ N.mem x a ∧ ∀ y, N.mem y s → N.mem y a → R x y) :
    WellOrderable N.toLanguage a := by
  obtain ⟨r, hr, e⟩ := graph (P := fun x y => N.mem x a ∧ N.mem y a ∧ R x y)
    (n := 0) (N := N) (fun x y => .and (.mem x (.param a))
      (.and (.mem y (.param a)) (d x y)))
  have dom : ∀ x, Dom N.toLanguage r x ↔ N.mem x a :=
    fun x => ⟨fun p => ((e x x).mp p).1, fun p => (e x x).mpr ⟨p, p, refl x p⟩⟩
  refine ⟨r, hr, ?_, dom⟩
  unfold Well
  simp only [dom, e]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ h => ⟨h.1, h.2.1⟩
  · exact fun x y z h k => ⟨h.1, k.2.1, trans x y z h.2.2 k.2.2⟩
  · exact fun x y h k => anti x y h.2.2 k.2.2
  · intro x y h k
    exact (total x y h k).imp (fun t => ⟨h, k, t⟩) (fun t => ⟨k, h, t⟩)
  · intro s p
    obtain ⟨x, h, k, t⟩ := minim s p
    exact ⟨x, h, k, fun y u v => ⟨k, v, t y u v⟩⟩

lemma dw (N : NFU M) : D N 1 (WellOrderable N.toLanguage) := by
  intro Γ f a
  unfold WellOrderable Well Dom Rel
  refine .ex (n := 3) (.and (.isSet .head) (.and ?_
    (.all (n := 0) (.iff (.mem (.pair .head .head) (.tail .head))
      (.mem .head (.tail (.tail a)))))))
  refine .and ?_ (.and ?_ (.and ?_ (.and ?_ (.all (n := 1) ?_))))
  all_goals
    repeat' first
      | apply Strat.and
      | apply Strat.imp
      | apply Strat.or
      | apply Strat.all (n := 0)
      | apply Strat.ex (n := 0)
      | apply Strat.eq
      | apply Strat.mem
      | apply Term.head
      | exact .tail .head
      | exact .tail (.tail .head)
      | exact .tail (.tail (.tail .head))
      | exact .tail (.tail (.tail (.tail .head)))
      | apply Term.pair

lemma finiteWO {a : M} (h : FiniteSet N.toLanguage a) : WellOrderable N.toLanguage a := by
  obtain ⟨s, _, e⟩ := collect (dw N)
  apply (e a).mp
  apply h
  · intro b p
    apply (e b).mpr
    exact realize (R := Eq) (fun x y => .eq x y) (fun _ _ => rfl)
      (fun _ _ _ => Eq.trans) (fun _ _ t _ => t)
      (fun x _ t => (p.2 x t).elim) (fun _ ⟨x, _, t⟩ => (p.2 x t).elim)
  · intro b z c t p
    apply (e c).mpr
    by_cases hz : N.mem z b
    · have eq : c = b := N.ext p.1 (N.member_set hz) fun y =>
        (p.2 y).trans ⟨fun q => q.elim id (fun i => i.symm ▸ hz), Or.inl⟩
      exact eq.symm ▸ (e b).mp t
    obtain ⟨r, _, ⟨bounds, tr, an, tot, mn⟩, dom⟩ := (e b).mp t
    have no : ∀ y, ¬ Rel N.toLanguage r z y :=
      fun y w => hz ((dom z).mp (bounds _ _ w).1)
    refine realize (R := fun x y => Rel N.toLanguage r x y ∨ y = z)
      (fun x y => .or (.mem (.pair x y) (.param r)) (.eq y (.param z))) ?_ ?_ ?_ ?_ ?_
    · exact fun x q => ((p.2 x).mp q).imp (dom x).mpr id
    · rintro x y u (i | rfl) (j | k)
      · exact .inl (tr x y u i j)
      · exact .inr k
      · exact (no _ j).elim
      · exact .inr k
    · rintro x y (i | rfl) (j | k)
      · exact an x y i j
      · exact (no _ (k ▸ i)).elim
      · exact (no _ j).elim
      · exact k
    · intro x y i j
      rcases (p.2 x).mp i with u | u
      · rcases (p.2 y).mp j with v | v
        · exact (tot x y ((dom _).mpr u) ((dom _).mpr v)).imp Or.inl Or.inl
        · exact .inl (.inr v)
      · exact .inr (.inr u)
    · intro u q
      by_cases f : ∃ x, N.mem x u ∧ Dom N.toLanguage r x
      · obtain ⟨x, i, j, m⟩ := mn u f
        refine ⟨x, i, (p.2 x).mpr (.inl ((dom x).mp j)), fun y k l => ?_⟩
        exact ((p.2 y).mp l).imp (fun w => m y k ((dom y).mpr w)) id
      · obtain ⟨x, i, j⟩ := q
        refine ⟨x, i, j, fun y k l => .inr ?_⟩
        exact ((p.2 y).mp l).resolve_left (fun w => f ⟨y, k, (dom y).mpr w⟩)

lemma pullFinite {b : M} (h : FiniteSet N.toLanguage b)
    (all : ∀ i, N.mem (up N 6 i) b) (a : M) : WellOrderable N.toLanguage a := by
  obtain ⟨r, _, ⟨_, tr, an, tot, mn⟩, dom⟩ := finiteWO h
  have p := fun i => (dom _).mpr (all i)
  refine realize (R := fun i j => Rel N.toLanguage r (up N 6 i) (up N 6 j))
    (fun i j => .mem (.pair (tu 6 i) (tu 6 j)) (.param r))
    (fun i _ => p i) (fun _ _ _ => tr _ _ _)
    (fun _ _ f g => upInj 6 (an _ _ f g)) (fun i j _ _ => tot _ _ (p i) (p j)) ?_
  rintro s ⟨i, u, v⟩
  obtain ⟨c, _, e⟩ := N.comprehension 6
    (fun z => ∃ j, N.mem j s ∧ N.mem j a ∧ z = up N 6 j)
    (.ex (n := 0) (.and (.mem .head (.param s))
      (.and (.mem .head (.param a)) (.eq (.tail .head) (tu 6 .head)))))
  obtain ⟨x, t, _, m⟩ := mn c ⟨_, (e _).mpr ⟨i, u, v, rfl⟩, p i⟩
  obtain ⟨j, f, g, rfl⟩ := (e x).mp t
  exact ⟨j, f, g, fun k l w => m _ ((e _).mpr ⟨k, l, w, rfl⟩) (p k)⟩

lemma pullRanks {F} (d : B N 0 5 F) (full : ∀ i, ∃ x, F i x)
    (sep : ∀ i j x y, F i x → F j y → S N x y → S N y x → i = j)
    (a : M) : WellOrderable N.toLanguage a := by
  let R := fun i j => ∀ y, F j y → ∃ x, F i x ∧ S N x y
  have dr : B N 0 0 R := fun i j => .all (n := 5) (.imp (d (.tail j) .head)
    (.ex (n := 5) (.and (d (.tail (.tail i)) .head) (ds N .head (.tail .head)))))
  refine realize dr (fun _ _ y p => ⟨y, p, sr N y⟩) ?_ ?_ ?_ ?_
  · intro i j k u v z w
    obtain ⟨y, f, g⟩ := v z w
    obtain ⟨x, b, c⟩ := u y f
    exact ⟨x, b, st c g⟩
  · intro i j u v
    obtain ⟨x, p, m⟩ := least (P := F i) (N := N) (fun x => d (.param i) x) (full i)
    obtain ⟨y, f, g⟩ := v x p
    obtain ⟨z, b, c⟩ := u y f
    exact sep i j x y p f (st (m z b) c) g
  · intro i j _ _
    by_cases h : R i j
    · exact .inl h
    · unfold R at h
      push Not at h
      obtain ⟨y, p, q⟩ := h
      exact .inr fun x f => ⟨y, p, flip (q x f)⟩
  · rintro s ⟨i, p, q⟩
    obtain ⟨x, u⟩ := full i
    obtain ⟨y, ⟨j, f, g, v⟩, m⟩ := least (N := N)
      (P := fun y => ∃ j, N.mem j s ∧ N.mem j a ∧ F j y)
      (fun y => .ex (n := 0) (.and (.mem .head (.param s))
        (.and (.mem .head (.param a)) (d .head (.tail y)))))
      ⟨x, i, p, q, u⟩
    exact ⟨j, f, g, fun k b c z w => ⟨y, v, m z ⟨k, b, c, w⟩⟩⟩

variable (N)

def Cut (x c : M) := N.isSet c ∧ ∀ y, N.mem y c ↔ S N y x

lemma dc : B N 5 6 (Cut N) :=
  fun x c => .and (.isSet c) (.all (n := 5)
    (.iff (.mem .head (.tail c)) (ds N .head (.tail x))))

lemma cutExists (x : M) : ∃ c, Cut N x c :=
  collect (N := N) (P := fun y => S N y x) (n := 5) (fun y => ds N y (.param x))

lemma cutEq {x y c d : M} (h : Cut N x c) (k : Cut N y d)
    (p : S N x y) (q : S N y x) : c = d :=
  N.ext h.1 k.1 fun z => (h.2 z).trans (Iff.trans
    ⟨fun t => st t p, fun t => st t q⟩ (k.2 z).symm)

def Hit (f a i c d : M) :=
  Rel N.toLanguage f (N.pair c a) (N.pair (up N 6 i) d)

lemma conclude (sq : Squaring N.toLanguage) (a : M) : WellOrderable N.toLanguage a := by
  obtain ⟨b, hb, e⟩ := N.comprehension 6
    (fun c => (∃ i, c = up N 6 i) ∨ ∃ x, Cut N x c)
    (.or (.ex (n := 0) (.eq (.tail .head) (tu 6 .head)))
      (.ex (n := 5) (dc N .head (.tail .head))))
  have all := fun i => (e (up N 6 i)).mpr (.inl ⟨i, rfl⟩)
  by_cases h : FiniteSet N.toLanguage b
  · exact pullFinite h all a
  obtain ⟨f, _, _, _, onto, single, _⟩ := sq b hb h a
  -- Take the ranks whose images under the bijection land in row i.
  let F := fun i x => ∃ c d, Cut N x c ∧ Hit N f a i c d
  have df : B N 0 5 F := fun i x => .ex (n := 6) (.ex (n := 6)
    (.and (dc N (.tail (.tail x)) (.tail .head))
      (.mem (.pair (.pair (.tail .head) (.param a))
        (.pair (tu 6 (.tail (.tail i))) .head)) (.param f))))
  refine pullRanks df ?_ ?_ a
  · intro i
    by_contra no
    let G := fun x j => ∃ d, Cut N x d ∧ Hit N f a i (up N 6 j) d
    have dg : B N 5 0 G := fun x j => .ex (n := 6)
      (.and (dc N (.tail x) .head)
        (.mem (.pair (.pair (tu 6 (.tail j)) (.param a))
          (.pair (.param (up N 6 i)) .head)) (.param f)))
    apply diagonal dg
    · intro x
      obtain ⟨d, k⟩ := cutExists N x
      obtain ⟨p, ⟨c, t, rfl⟩, u⟩ :=
        onto _ ⟨_, d, all i, (e d).mpr (.inr ⟨x, k⟩), rfl⟩
      rcases (e c).mp t with ⟨j, rfl⟩ | ⟨y, v⟩
      · exact ⟨j, d, k, u⟩
      · exact (no ⟨y, c, d, v, u⟩).elim
    · rintro x y j ⟨c, t, u⟩ ⟨d, v, w⟩
      obtain rfl := (pairInj (single _ _ _ u w)).2
      exact (v.2 x).mp ((t.2 x).mpr (sr N x))
  · rintro i j x y ⟨c, d, t, u⟩ ⟨k, l, v, w⟩ p q
    obtain rfl := cutEq N t v p q
    exact upInj 6 (pairLeft (single _ _ _ u w))

end OMA.S_mo_426476.NFProof

theorem OMA.solution : type_of% @OMA.S_mo_426476.main := by
  intro M N sq a _
  exact OMA.S_mo_426476.NFProof.conclude N sq a

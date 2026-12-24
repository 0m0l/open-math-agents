import OMAStatements.S_detour_different_distance_sets_hamiltonian_graphs

-- Problem: Detour different-distance sets in Hamiltonian graphs
-- Credit: @rongou
-- Source: https://arxiv.org/abs/2611.26653
-- Conjecture 4.1 of Alsinai and Ahmed. Vertices s are selected, o are outside.
-- Each gap of the Hamiltonian cycle pays for its two adjacent runs.
-- With just one run we instead compare the two ways of entering it.

open OMA.S_detour_different_distance_sets_hamiltonian_graphs Finset SimpleGraph

-- Represent simple paths by their vertex sequences and transfer to SimpleGraph.Walk.
namespace Detour
variable {V : Type} {G : SimpleGraph V} {S : Finset V} {n k b d : ℕ}

structure Route (G : SimpleGraph V) (p : ℕ → V) (d : ℕ) : Prop where
  adj : ∀ i, i < d → G.Adj (p i) (p (i+1))
  inj : ∀ i j, i ≤ d → j ≤ d → p i = p j → i = j

variable {p : ℕ → V} {u v : V}

theorem Route.walk (h : Route G p d) :
    ∃ q : G.Walk (p 0) (p d), q.IsPath ∧ q.length = d ∧
      ∀ x ∈ q.support, ∃ i ≤ d, x = p i := by
  induction d generalizing p with
  | zero =>
    refine ⟨.nil, by simp, rfl, ?_⟩
    simp
  | succ d ih =>
    have ht : Route G (fun i => p (i+1)) d :=
      ⟨fun i hi => h.adj _ (by omega), fun i j hi hj e =>
        Nat.succ.inj (h.inj _ _ (by omega) (by omega) e)⟩
    obtain ⟨q,hq,hL,hS⟩ := ih ht
    refine ⟨.cons (h.adj 0 (by omega)) q, (Walk.cons_isPath_iff ..).mpr ⟨hq, ?_⟩,
      by simp [hL], ?_⟩
    · intro hx
      obtain ⟨i,hi,he⟩ := hS _ hx
      have := h.inj 0 (i+1) (by omega) (by omega) he
      omega
    · intro x hx
      rw [Walk.support_cons, List.mem_cons] at hx
      rcases hx with hx | hx
      · exact ⟨0,by omega,hx⟩
      obtain ⟨i,hi,he⟩ := hS _ hx
      exact ⟨i+1,by omega,he⟩

theorem ofWalk (q : G.Walk u v) (h : q.IsPath) : Route G q.getVert q.length :=
  ⟨fun _ hi => q.adj_getVert_succ hi, fun _ _ hi hj e => h.getVert_injOn hi hj e⟩

theorem pathBound [Fintype V] (G : SimpleGraph V) (u v : V) :
    ∀ d ∈ {d : ℕ | ∃ q : G.Walk u v, q.IsPath ∧ q.length = d}, d < Fintype.card V := by
  rintro d ⟨q,hq,rfl⟩
  exact hq.length_lt

theorem Route.lower [Fintype V] (h : Route G p d) (hu : p 0 = u) (hv : p d = v) :
    d ≤ detourDist G u v := by
  subst u v
  obtain ⟨q,hq,hl,-⟩ := h.walk
  exact le_csSup ⟨Fintype.card V,fun a ha => (pathBound G _ _ a ha).le⟩ ⟨q,hq,hl⟩

theorem upper [Fintype V] (G : SimpleGraph V) (u v : V) :
    detourDist G u v < Fintype.card V := by
  let _ : Nonempty V := ⟨u⟩
  unfold detourDist
  by_cases he : {d : ℕ | ∃ q : G.Walk u v, q.IsPath ∧ q.length = d}.Nonempty
  · exact pathBound G u v _ (Nat.sSup_mem he
      ⟨Fintype.card V,fun a ha => (pathBound G _ _ a ha).le⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp he, csSup_empty]
    exact Fintype.card_pos

theorem distance_le [Fintype V] (G : SimpleGraph V) (u v : V) (m : ℕ)
    (h : ∀ (p : ℕ → V) (d : ℕ), Route G p d → p 0 = u → p d = v → d ≤ m) :
    detourDist G u v ≤ m := by
  apply csSup_le'
  rintro _ ⟨q,hq,rfl⟩
  exact h _ _ (ofWalk q hq) (by simp) (by simp)

end Detour

-- Count the different positive deficits n - D and index a Hamiltonian cycle.
namespace Detour
variable {V : Type} {G : SimpleGraph V} {S : Finset V} {n k b d : ℕ}

variable [Fintype V]

theorem tooMany (h : IsDetourDiffDistSet G S) {w : V} (hw : w ∉ S)
    {r : ℕ} (hr : 0 < r) (u : ℕ → V)
    (hm : ∀ i, i < r → u i ∈ S)
    (hi : ∀ i j, i < r → j < r → u i = u j → i = j)
    (hd : ∀ i, i < r → Fintype.card V < detourDist G w (u i) + r) : False := by
  have le : (range r).card ≤ (Ioo 0 r).card := by
    apply card_le_card_of_injOn (fun i => Fintype.card V - detourDist G w (u i))
    · intro i hmi
      have := hd i (mem_range.mp hmi)
      have := upper G w (u i)
      apply mem_Ioo.mpr; dsimp only; constructor <;> omega
    · intro i hmi j hmj he
      have li := mem_range.mp hmi
      have lj := mem_range.mp hmj
      apply hi i j li lj
      by_contra hn
      have := h.2.2 w hw _ (hm _ li) _ (hm _ lj) hn
      have ai := upper G w (u i)
      have aj := upper G w (u j)
      change Fintype.card V - detourDist G w (u i) =
        Fintype.card V - detourDist G w (u j) at he
      omega
  simp only [card_range, Nat.card_Ioo] at le
  omega

structure RingOrder (G : SimpleGraph V) (n : ℕ) where
  v : ℕ → V
  size : Fintype.card V = n
  adj : ∀ i, i+1 < n → G.Adj (v i) (v (i+1))
  wrap : G.Adj (v (n-1)) (v 0)
  inj : ∀ i j, i < n → j < n → v i = v j → i = j

namespace RingOrder

theorem exists_order [DecidableEq V] (hn : 5 ≤ n) (hs : Fintype.card V = n)
    (hh : G.IsHamiltonian) : Nonempty (RingOrder G n) := by
  obtain ⟨a,p,hp⟩ := hh (by omega)
  have pl : p.length = n := hp.length_eq.trans hs
  refine ⟨p.getVert, hs, fun i hi => p.adj_getVert_succ (by omega), ?_, ?_⟩
  · have e := p.adj_getVert_succ (i := n-1) (by omega)
    rw [show n-1+1=p.length by omega, Walk.getVert_length] at e
    simpa using e
  · intro i j hi hj
    exact hp.isCycle.getVert_injOn' (show i ≤ p.length-1 by omega)
      (show j ≤ p.length-1 by omega)

variable (C : RingOrder G n)

theorem all [DecidableEq V] : (range n).image C.v = univ := by
  apply eq_univ_of_card
  rw [card_image_of_injOn (by
    intro i hi j hj
    exact C.inj _ _ (mem_range.mp hi) (mem_range.mp hj)),card_range, C.size]

theorem onto [DecidableEq V] (v : V) : ∃ i < n, C.v i = v := by
  have h : v ∈ (range n).image C.v := by rw [C.all]; simp
  simpa only [mem_image, mem_range] using h

theorem longArc (i j : ℕ) (h : i < j) (hj : j < n) :
    n - (j-i) ≤ detourDist G (C.v j) (C.v i) := by
  let f (t : ℕ) := if j+t < n then j+t else j+t-n
  have b (t : ℕ) (ht : t ≤ n-(j-i)) : f t < n := by
    unfold f
    split <;> omega
  have p : Route G (fun t => C.v (f t)) (n-(j-i)) := by
    constructor
    · intro t ht
      dsimp only [f]
      split_ifs
      · exact C.adj _ (by omega)
      · convert C.wrap using 2 <;> omega
      · omega
      · rw [show j+(t+1)-n = j+t-n+1 by omega]
        exact C.adj _ (by omega)
    · intro a c ha hc e
      have := C.inj _ _ (b a ha) (b c hc) e
      unfold f at this
      split_ifs at this <;> omega
  exact p.lower (by dsimp [f]; rw [if_pos (by omega)]) (by
    dsimp [f];rw [if_neg (by omega),show j+(n-(j-i))-n = i by omega])

end RingOrder
end Detour

-- Each outside gap between two distinct runs pays for both runs.
namespace Detour
variable {V : Type} {G : SimpleGraph V} {S : Finset V} {n k b d : ℕ}

variable [Fintype V]
theorem dcomm (G : SimpleGraph V) (a b : V) :
    detourDist G a b = detourDist G b a := by
  suffices ∀ x y, detourDist G x y ≤ detourDist G y x from
    le_antisymm (this a b) (this b a)
  intro x y
  apply distance_le
  intro p d h e f
  obtain ⟨q,hq,hl,-⟩ := h.walk
  subst x y
  exact (show d = q.reverse.length by simp [hl]).trans_le
    ((ofWalk q.reverse hq.reverse).lower q.reverse.getVert_zero q.reverse.getVert_length)

namespace RingOrder
variable (C : RingOrder G n)

def turn (a : ℕ) (ha : a < n) : RingOrder G n where
  v t := C.v (if a+t < n then a+t else a+t-n)
  size := C.size
  adj := by
    intro i hi
    split_ifs
    · exact C.adj _ (by omega)
    · convert C.wrap using 2 <;> omega
    · omega
    · rw [show a+(i+1)-n = a+i-n+1 by omega]
      exact C.adj _ (by omega)
  wrap := by
    split_ifs
    · convert C.wrap using 2 <;> omega
    · omega
    · convert C.adj (a-1) (by omega) using 2 <;> omega
    · omega
  inj := by
    intro i j hi hj e
    split_ifs at e <;> have H := C.inj _ _ (by omega) (by omega) e <;> omega

theorem ordered [DecidableEq V] (hn : 5 ≤ n) (hs : Fintype.card V = n) (hh : G.IsHamiltonian)
    (h : IsDetourDiffDistSet G S) :
    ∃ C : RingOrder G n, C.v 0 ∈ S ∧ C.v (n-1) ∉ S := by
  obtain ⟨C⟩ := exists_order hn hs hh
  obtain ⟨u,hu⟩ : ∃ u, u ∉ S := by
    by_contra! h'
    exact h.2.1 (eq_univ_of_forall h')
  obtain ⟨i,hi,he⟩ := C.onto u
  let T := C.turn i hi
  have hm : T.v 0 ∉ S := by simpa [T,turn,hi,he]
  obtain ⟨w,hw⟩ := h.1
  obtain ⟨j,hj,ej⟩ := T.onto w
  have ex : ∃ j, j < n ∧ T.v j ∈ S := ⟨j,hj,ej.symm ▸ hw⟩
  let a := Nat.find ex
  obtain ⟨ha,ea⟩ : a < n ∧ T.v a ∈ S := Nat.find_spec ex
  have pa : 0 < a := Nat.pos_of_ne_zero fun e => hm (e ▸ ea)
  have prev : T.v (a-1) ∉ S := fun hx =>
    Nat.find_min ex (show a-1 < a by omega) ⟨by omega,hx⟩
  refine ⟨T.turn a ha, by simpa only [turn,add_zero,if_pos ha] using ea, ?_⟩
  change T.v (if a+(n-1) < n then a+(n-1) else a+(n-1)-n) ∉ S
  rw [if_neg (by omega),show a+(n-1)-n = a-1 by omega]
  exact prev

theorem gap (h : IsDetourDiffDistSet G S) (a g b : ℕ)
    (ha : 0 < a) (hg : 0 < g) (hb : 0 < b) (hn : a+g+b ≤ n)
    (left : ∀ i, i < a → C.v i ∈ S)
    (right : ∀ i, i < b → C.v (a+g+i) ∈ S)
    (out : ∀ i, i < g → C.v (a+i) ∉ S) : a+b ≤ g := by
  by_contra! small
  let t := g-a
  have tg : t < g := by unfold t; omega
  have tb : t < b := by unfold t; omega
  let f (i : ℕ) := if i < a then i else g+i
  have fb (i : ℕ) (hi : i < a+b) : f i < n := by unfold f; split <;> omega
  apply tooMany h (out t tg) (r:=a+b) (by omega) (fun i => C.v (f i))
  · intro i hi
    unfold f
    split
    · exact left _ (by omega)
    · rw [show g+i=a+g+(i-a) by omega]
      exact right _ (by omega)
  · intro i j hi hj e
    have ee := C.inj _ _ (fb _ hi) (fb _ hj) e
    unfold f at ee
    split_ifs at ee <;> omega
  · intro i hi
    rw [C.size]
    dsimp only [f]
    split
    · have le := C.longArc i (a+t) (by omega) (by omega)
      omega
    · rw [dcomm]
      have le := C.longArc (a+t) (g+i) (by omega) (by omega)
      unfold t at *
      omega

end RingOrder
end Detour

-- Track the marked prefix and the charge at a gap across the origin.
namespace Detour
variable {V : Type} {G : SimpleGraph V} {S : Finset V} {n k b d : ℕ}

variable [Fintype V]
namespace RingOrder
variable (C : RingOrder G n)

def count [DecidableEq V] (S : Finset V) (i : ℕ) := ∑ j ∈ range i, if C.v j ∈ S then 1 else 0

theorem full [DecidableEq V] : C.count S n = S.card := by
  have h : S = ((range n).filter (fun j => C.v j ∈ S)).image C.v := by
    ext x
    simp only [mem_image,mem_filter,mem_range]
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := C.onto x
      exact ⟨j,⟨hj,hx⟩,rfl⟩
    · rintro ⟨j,⟨-,hj⟩,rfl⟩
      exact hj
  unfold count
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  conv => rhs; rw [h]
  exact (card_image_of_injOn (by
    intro i hi j hj
    exact C.inj _ _ (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1))).symm

def Block (S : Finset V) (i a : ℕ) : Prop :=
  0 < a ∧ i+a < n ∧ (∀ t, t < a → C.v (i+t) ∈ S) ∧ C.v (i+a) ∉ S

theorem run [DecidableEq V] (last : C.v (n-1) ∉ S) {i : ℕ} (hi : i < n) (hm : C.v i ∈ S) :
    ∃ a, C.Block S i a := by
  have ex : ∃ t, C.v (i+t) ∉ S := ⟨n-1-i,by rw [show i+(n-1-i) = n-1 by omega]; exact last⟩
  let a := Nat.find ex
  have out : C.v (i+a) ∉ S := Nat.find_spec ex
  have le : a ≤ n-1-i := Nat.find_min' ex (by rw [show i+(n-1-i) = n-1 by omega]; exact last)
  refine ⟨a, Nat.pos_of_ne_zero ?_, by omega, ?_, out⟩
  · intro e
    simp [e,hm] at out
  · intro t ht
    exact of_not_not (Nat.find_min ex ht)

theorem nextGap [DecidableEq V] {i a : ℕ} (r : C.Block S i a) :
    ∃ g, 0 < g ∧ i+a+g ≤ n ∧ (∀ t, t < g → C.v (i+a+t) ∉ S) ∧
      (i+a+g < n → C.v (i+a+g) ∈ S) ∧ C.count S (i+a+g) = C.count S i + a := by
  obtain ⟨ha,hia,marked,stop⟩ := r
  have ex : ∃ g, n ≤ i+a+g ∨ C.v (i+a+g) ∈ S := ⟨n,Or.inl (by omega)⟩
  let g := Nat.find ex
  have b : g ≤ n-(i+a) := Nat.find_min' ex (Or.inl (by omega))
  have e : n ≤ i+a+g ∨ C.v (i+a+g) ∈ S := Nat.find_spec ex
  have clear : ∀ t, t < g → C.v (i+a+t) ∉ S :=
    fun t ht h => Nat.find_min ex ht (.inr h)
  refine ⟨g,Nat.pos_of_ne_zero ?_,by omega,clear,fun h => e.resolve_left (by omega),?_⟩
  · intro z
    rw [z,add_zero] at e
    exact stop (e.resolve_left (by omega))
  · unfold count
    rw [sum_range_add, sum_range_add]
    have e1 : (∑ j ∈ range a, if C.v (i+j) ∈ S then 1 else 0 : ℕ) = a := by
      rw [sum_congr (rfl : range a = _) (g := fun _ => 1)
        (fun j hj => if_pos (marked j (mem_range.mp hj)))]
      simp
    have e2 : (∑ j ∈ range g, if C.v (i+a+j) ∈ S then 1 else 0 : ℕ) = 0 :=
      sum_eq_zero fun j hj => if_neg (clear j (mem_range.mp hj))
    rw [e1,e2,add_zero]

theorem charge (h : IsDetourDiffDistSet G S) {i a g b : ℕ}
    (r : C.Block S i a) (hg : 0 < g) (le : i+a+g ≤ n)
    (clear : ∀ t, t < g → C.v (i+a+t) ∉ S)
    (r' : C.Block S (if i+a+g < n then i+a+g else 0) b)
    (disj : i+a+g = n → b ≤ i) : a+b ≤ g := by
  have hi : i < n := by have := r.2.1; omega
  have next := r'.2.1
  refine (C.turn i hi).gap h a g b r.1 hg r'.1 ?_ ?_ ?_ ?_
  · split_ifs at next
    · omega
    · have := disj (by omega)
      omega
  · intro j hj
    dsimp only [turn]
    rw [if_pos (show i+j < n by omega)]
    exact r.2.2.1 j hj
  · intro j hj
    have m := r'.2.2.1 j hj
    dsimp only [turn]
    by_cases lt : i+a+g < n
    · rw [if_pos lt] at m next
      rw [if_pos (by omega), show i+(a+g+j) = i+a+g+j by omega]
      exact m
    · rw [if_neg lt] at m
      rw [if_neg (by omega), show i+(a+g+j)-n = 0+j by omega]
      exact m
  · intro j hj
    dsimp only [turn]
    rw [if_pos (show i+(a+j) < n by omega), ← add_assoc]
    exact clear j hj

end RingOrder
end Detour

-- Sum the charges. A counterexample has a single run of selected vertices.
namespace Detour
variable {V : Type} {G : SimpleGraph V} {S : Finset V} {n k b d : ℕ}

variable [Fintype V]
structure Frame (G : SimpleGraph V) (S : Finset V) (k b : ℕ) where
  s : ℕ → V
  o : ℕ → V
  many : 3 ≤ k
  pos : 0 < b
  size : Fintype.card V = k+b
  small : b < 2*k
  ddd : IsDetourDiffDistSet G S
  sm : ∀ i, i < k → s i ∈ S
  om : ∀ i, i < b → o i ∉ S
  si : ∀ i j, i < k → j < k → s i = s j → i = j
  oi : ∀ i j, i < b → j < b → o i = o j → i = j
  cover : ∀ x, (∃ i < k, x = s i) ∨ (∃ i < b, x = o i)
  sa : ∀ i, i+1 < k → G.Adj (s i) (s (i+1))
  oa : ∀ i, i+1 < b → G.Adj (o i) (o (i+1))
  near : G.Adj (s (k-1)) (o 0)
  far : G.Adj (o (b-1)) (s 0)

namespace RingOrder
variable [DecidableEq V] (C : RingOrder G n)
theorem addGaps (h : IsDetourDiffDistSet G S) (last : C.v (n-1) ∉ S)
    {A : ℕ} (first : C.Block S 0 A) (i a : ℕ) (hi : A ≤ i)
    (r : C.Block S i a) :
    3 * C.count S n + A ≤ 3 * C.count S i + (n-i) + a := by
  obtain ⟨g,hg,le,clear,mark,cnt⟩ := C.nextGap r
  by_cases eq : i+a+g = n
  · have ch := C.charge h r hg le clear (b:=A)
      (by rw [if_neg (by omega)]; exact first) (fun _ => hi)
    rw [eq] at cnt
    omega
  · obtain ⟨e,re⟩ := C.run last (show i+a+g < n by omega) (mark (by omega))
    have ch := C.charge h r hg le clear (b:=e)
      (by rw [if_pos (by omega)]; exact re) (by omega)
    have ih := addGaps h last first (i+a+g) e (by omega) re
    omega
termination_by n-i
decreasing_by omega

theorem single (h : IsDetourDiffDistSet G S) (start : C.v 0 ∈ S)
    (last : C.v (n-1) ∉ S) (hn : 5 ≤ n) (bad : n < 3*S.card) :
    S.card < n ∧ (∀ j, j < S.card → C.v j ∈ S) ∧
      ∀ j, S.card ≤ j → j < n → C.v j ∉ S := by
  obtain ⟨a,r⟩ := C.run last (show 0 < n by omega) start
  obtain ⟨g,hg,le,clear,mark,cnt⟩ := C.nextGap r
  have c0 : C.count S 0 = 0 := by simp [count]
  have c := C.full (S:=S)
  by_cases eq : 0+a+g = n
  · rw [eq] at cnt
    have e : S.card = a := by omega
    rw [e]
    refine ⟨by omega, ?_, ?_⟩
    · intro j hj
      simpa only [zero_add] using r.2.2.1 j hj
    · intro j hj hnj
      convert clear (j-a) (by omega) using 2
      all_goals first | rfl | (congr 1; omega)
  · obtain ⟨e,re⟩ := C.run last (show 0+a+g < n by omega) (mark (by omega))
    have ch := C.charge h r hg le clear (b:=e)
      (by rw [if_pos (by omega)]; exact re) (by omega)
    have sum := C.addGaps h last r (0+a+g) e (by omega) re
    omega

theorem framing (hn : 5 ≤ n) (hs : Fintype.card V = n) (hh : G.IsHamiltonian)
    (h : IsDetourDiffDistSet G S) (hk : 3 ≤ S.card) (bad : n < 3*S.card) :
    Nonempty (Frame G S S.card (n-S.card)) := by
  obtain ⟨R,start,last⟩ := ordered hn hs hh h
  obtain ⟨lt,marked,out⟩ := R.single h start last hn bad
  refine ⟨R.v, fun i => R.v (S.card+i), hk, by omega, by omega, by omega,
    h, marked, fun i hi => out _ (by omega) (by omega),
    fun i j hi hj => R.inj i j (by omega) (by omega), ?_, ?_,
    fun i hi => R.adj i (by omega), fun i hi => R.adj (S.card+i) (by omega), ?_, ?_⟩
  · intro i j hi hj e
    exact Nat.add_left_cancel (R.inj (S.card+i) (S.card+j) (by omega) (by omega) e)
  · intro x
    obtain ⟨i,hi,e⟩ := R.onto x
    by_cases lt : i < S.card
    · exact .inl ⟨i,lt,e.symm⟩
    · exact .inr ⟨i-S.card,by omega,by rw [show S.card+(i-S.card)=i by omega,e]⟩
  · have e := R.adj (S.card-1) (by omega)
    rw [show S.card-1+1 = S.card by omega] at e
    exact e
  · rw [show S.card+(n-S.card-1)=n-1 by omega]
    exact R.wrap
end RingOrder
end Detour

-- Join disjoint path segments at a specified edge.
namespace Detour
variable {V : Type} {G : SimpleGraph V} {S : Finset V} {n k b d : ℕ}

def Link (G : SimpleGraph V) (A : V → Prop) (u v : V) (d : ℕ) : Prop :=
  ∃ p, Route G p d ∧ p 0 = u ∧ p d = v ∧ ∀ t, t ≤ d → A (p t)

def disj (A B : V → Prop) := ∀ x, A x → B x → False

def spanOf (p : ℕ → V) (a c : ℕ) (x : V) := ∃ i, a ≤ i ∧ i ≤ c ∧ x = p i

variable {A B C : V → Prop} {x y u v : V}

theorem disj.flip (h : disj A B) : disj B A := fun x a b => h x b a
theorem disj.or (h : disj A C) (g : disj B C) : disj (fun x => A x ∨ B x) C :=
  fun x ab c => ab.elim (fun a => h x a c) (fun b => g x b c)

theorem Link.lower [Fintype V] (h : Link G A u v d) : d ≤ detourDist G u v := by
  obtain ⟨p,hp,e,f,-⟩ := h
  exact hp.lower e f

theorem Link.rev (h : Link G A u v d) : Link G A v u d := by
  obtain ⟨p,hp,e,f,inc⟩ := h
  refine ⟨fun t => p (d-t), ⟨?_,?_⟩, f, by simpa using e, fun t ht => inc _ (by omega)⟩
  · intro t ht
    have a := (hp.adj (d-(t+1)) (by omega)).symm
    rwa [show d-(t+1)+1 = d-t by omega] at a
  · intro i j hi hj eq
    have := hp.inj (d-i) (d-j) (by omega) (by omega) eq
    omega

theorem Link.join {e : ℕ} (h : Link G A u v d) (edge : G.Adj v x)
    (g : Link G B x y e) (dis : disj A B) :
    Link G (fun z => A z ∨ B z) u y (d+1+e) := by
  obtain ⟨p,hp,p0,p1,ip⟩ := h
  obtain ⟨q,hq,q0,q1,iq⟩ := g
  let r t := if t ≤ d then p t else q (t-(d+1))
  refine ⟨r, ⟨?_, ?_⟩, by simp [r,p0], by simp [r,q1,show ¬d+1+e≤d by omega], ?_⟩
  · intro t ht
    unfold r
    split_ifs
    · exact hp.adj _ (by omega)
    · obtain rfl : t = d := by omega
      simpa only [Nat.sub_self,p1,q0] using edge
    · omega
    · rw [show t+1-(d+1)=t-(d+1)+1 by omega]
      exact hq.adj _ (by omega)
  · intro i j hi hj eq
    unfold r at eq
    split_ifs at eq
    · exact hp.inj i j (by omega) (by omega) eq
    · exact (dis _ (ip i (by omega)) (eq.symm ▸ iq _ (by omega))).elim
    · exact (dis _ (ip j (by omega)) (eq ▸ iq _ (by omega))).elim
    · have := hq.inj (i-(d+1)) (j-(d+1)) (by omega) (by omega) eq
      omega
  · intro t ht
    unfold r
    split
    · exact .inl (ip t (by omega))
    · exact .inr (iq _ (by omega))

theorem spanLink {p : ℕ → V} {a c : ℕ}
    (ha : ∀ i, i+1 < n → G.Adj (p i) (p (i+1)))
    (hi : ∀ i j, i < n → j < n → p i = p j → i = j)
    (ac : a ≤ c) (cn : c < n) : Link G (spanOf p a c) (p a) (p c) (c-a) := by
  refine ⟨fun t => p (a+t), ⟨?_,?_⟩, rfl, by dsimp only; rw [show a+(c-a)=c by omega], ?_⟩
  · intro i h
    exact ha (a+i) (by omega)
  · intro i j h g e
    exact Nat.add_left_cancel (hi (a+i) (a+j) (by omega) (by omega) e)
  · intro t ht
    exact ⟨a+t,by omega,by omega,rfl⟩

namespace Frame
variable [Fintype V] (F : Frame G S k b)

theorem segS (a c : ℕ) (h : a ≤ c) (g : c < k) :
    Link G (spanOf F.s a c) (F.s a) (F.s c) (c-a) := spanLink F.sa F.si h g

theorem segO (a c : ℕ) (h : a ≤ c) (g : c < b) :
    Link G (spanOf F.o a c) (F.o a) (F.o c) (c-a) := spanLink F.oa F.oi h g

theorem apart {i j l m : ℕ} (hj : j < b) (hm : m < k) :
    disj (spanOf F.o i j) (spanOf F.s l m) := by
  rintro x ⟨a,_,ha,rfl⟩ ⟨c,_,hc,e⟩
  exact F.om a (by omega) (e.symm ▸ F.sm c (by omega))

theorem ds {i j l m : ℕ} (hj : j < l) (hm : m < k) :
    disj (spanOf F.s i j) (spanOf F.s l m) := by
  rintro x ⟨a,_,ha,rfl⟩ ⟨c,h,hc,e⟩
  have := F.si a c (by omega) (by omega) e
  omega

theorem dout {i j l m : ℕ} (hj : j < l) (hm : m < b) :
    disj (spanOf F.o i j) (spanOf F.o l m) := by
  rintro x ⟨a,_,ha,rfl⟩ ⟨c,h,hc,e⟩
  have := F.oi a c (by omega) (by omega) e
  omega

end Frame
end Detour

-- Distances at the boundary leave no slack. Internal chords are impossible.
namespace Detour
variable {V : Type} {G : SimpleGraph V} {S : Finset V} {n k b d : ℕ}

namespace Frame
variable [Fintype V] (F : Frame G S k b)

def rev : Frame G S k b where
  s i := F.s (k-1-i)
  o j := F.o (b-1-j)
  many := F.many
  pos := F.pos
  small := F.small
  ddd := F.ddd
  size := F.size
  sm := fun i hi => F.sm _ (by omega)
  om := fun i hi => F.om _ (by omega)
  si := by
    intro i j hi hj e
    have := F.si (k-1-i) (k-1-j) (by omega) (by omega) e
    omega
  oi := by
    intro i j hi hj e
    have := F.oi (b-1-i) (b-1-j) (by omega) (by omega) e
    omega
  cover := by
    intro x
    rcases F.cover x with ⟨i,h,e⟩|⟨j,h,e⟩
    · exact .inl ⟨k-1-i,by omega, by rw [show k-1-(k-1-i)=i by omega,e]⟩
    · exact .inr ⟨b-1-j,by omega, by rw [show b-1-(b-1-j)=j by omega,e]⟩
  sa := by
    intro i hi
    have := (F.sa (k-1-(i+1)) (by omega)).symm
    rwa [show k-1-(i+1)+1=k-1-i by omega] at this
  oa := by
    intro i hi
    have := (F.oa (b-1-(i+1)) (by omega)).symm
    rwa [show b-1-(i+1)+1=b-1-i by omega] at this
  near := by simpa using F.far.symm
  far := by simpa using F.near.symm

theorem around (j i : ℕ) (hj : j < b) (hi : i < k) :
    b-j+i ≤ detourDist G (F.o j) (F.s i) := by
  have r := ((F.segO j (b-1) (by omega) (by omega)).join F.far
    (F.segS 0 i (by omega) hi) (F.apart (by omega) hi)).lower
  omega

theorem atStart (i : ℕ) (hi : i < k) :
    detourDist G (F.o 0) (F.s i) = b+i := by
  have bp := F.pos
  apply le_antisymm _ (by simpa using F.around 0 i bp hi)
  by_contra! big
  apply tooMany F.ddd (F.om 0 bp) (r:=k-i) (by omega) (fun t => F.s (i+t))
  · exact fun t ht => F.sm (i+t) (by omega)
  · intro t u ht hu e
    exact Nat.add_left_cancel (F.si (i+t) (i+u) (by omega) (by omega) e)
  · intro t ht
    rw [F.size]
    by_cases t0 : t = 0
    · subst t; simp only [add_zero]; omega
    have := F.around 0 (i+t) bp (by omega)
    omega

theorem noChord (i j : ℕ) (h : i+1 < j) (hj : j < k) :
    ¬ G.Adj (F.s i) (F.s j) := by
  intro e
  have bp := F.pos
  have r := (F.segO 0 (b-1) (by omega) (by omega)).join F.far
    (F.segS 0 i (by omega) (by omega)) (F.apart (by omega) (by omega))
  have d := (r.join e (F.segS (i+1) j h.le hj).rev
    ((F.apart (by omega) hj).or (F.ds (by omega) hj))).lower
  rw [F.atStart (i+1) (by omega)] at d
  omega

theorem edgeBound {a j : ℕ} (ha : a < k) (hj : j < b) (e : G.Adj (F.s a) (F.o j)) :
    k-1-a ≤ j := by
  have d := ((F.segO j (b-1) (by omega) (by omega)).rev.join e.symm
    (F.segS a (k-1) (by omega) (by omega)) (F.apart (by omega) (by omega))).lower
  have h := F.rev.atStart 0 (by omega)
  change detourDist G (F.o (b-1-0)) (F.s (k-1-0)) = b+0 at h
  simp only [Nat.sub_zero, add_zero] at h
  omega

theorem edgeBound' {a j : ℕ} (ha : a < k) (hj : j < b) (e : G.Adj (F.s a) (F.o j)) :
    a ≤ b-1-j := by
  have e' : G.Adj (F.rev.s (k-1-a)) (F.rev.o (b-1-j)) := by
    dsimp only [rev]
    rwa [show k-1-(k-1-a)=a by omega,show b-1-(b-1-j)=j by omega]
  have := F.rev.edgeBound (a:=k-1-a) (j:=b-1-j) (by omega) (by omega) e'
  omega

end Frame
end Detour

-- A crossing chord would give too many small deficits on one side of the chord.
namespace Detour
variable {V : Type} {G : SimpleGraph V} {S : Finset V} {n k b d : ℕ}

namespace Frame
variable [Fintype V] (F : Frame G S k b)

theorem bypass {i a j t : ℕ} (ai : a < i) (hi : i < k) (pt : 0 < t)
    (jt : j+t < b) (e : G.Adj (F.s a) (F.o j)) :
    b+k ≤ detourDist G (F.o (j+t)) (F.s i) + (t-1+i-a) := by
  have r := (F.segO (j+t) (b-1) (by omega) (by omega)).join F.far
    (F.segS 0 a (by omega) (by omega)) (F.apart (by omega) (by omega))
  have r' := r.join e (F.segO 0 j (by omega) (by omega)).rev
    ((F.dout (by omega) (by omega)).flip.or (F.apart (by omega) (by omega)).flip)
  have d := (r'.join F.near.symm (F.segS i (k-1) (by omega) (by omega)).rev
    (((F.apart (by omega) (by omega)).or
      (F.ds ai (by omega))).or (F.apart (by omega) (by omega)))).lower
  omega

theorem across {a j : ℕ} (ha : a+1 < k) (hj : j+1 < b) (e : G.Adj (F.s a) (F.o j)) :
    k ≤ b-1-j := by
  by_contra! small
  let t := max 1 (b-1-j+a+2-k)
  have pt : 0 < t := by unfold t; omega
  have jt : j+t < b := by unfold t; omega
  have ta : t ≤ a+1 := by unfold t; omega
  have tb : b-j-t+a < k := by unfold t; omega
  apply tooMany F.ddd (F.om (j+t) jt) (r:=k) (by omega) F.s F.sm F.si
  intro i hi
  rw [F.size]
  by_cases le : i ≤ a
  · have h := F.rev.around (b-1-(j+t)) (k-1-i) (by omega) (by omega)
    dsimp only [rev] at h
    rw [show b-1-(b-1-(j+t))=j+t by omega,show k-1-(k-1-i)=i by omega] at h
    omega
  · have := F.bypass (i:=i) (a:=a) (by omega) hi pt jt e
    omega

theorem boundary {a j : ℕ} (ha : a < k) (hj : j < b) (e : G.Adj (F.s a) (F.o j)) :
    (a = k-1 ∧ j = 0) ∨ (a = 0 ∧ j = b-1) := by
  have p := F.edgeBound ha hj e
  have q := F.edgeBound' ha hj e
  have n := F.small
  by_cases aj : a+1 < k ∧ j+1 < b
  · have c := F.across aj.1 aj.2 e
    have e' : G.Adj (F.rev.s (k-1-a)) (F.rev.o (b-1-j)) := by
      dsimp only [rev]
      rwa [show k-1-(k-1-a)=a by omega,show b-1-(b-1-j)=j by omega]
    have := F.rev.across (a:=k-1-a) (j:=b-1-j) (by omega) (by omega) e'
    omega
  · by_cases ja : 0 < a ∧ 0 < j
    · have e' : G.Adj (F.rev.s (k-1-a)) (F.rev.o (b-1-j)) := by
        dsimp only [rev]
        rwa [show k-1-(k-1-a)=a by omega,show b-1-(b-1-j)=j by omega]
      have := F.rev.across (a:=k-1-a) (j:=b-1-j) (by omega) (by omega) e'
      omega
    omega

theorem neighbors {a : ℕ} (ha : a < k) {x : V} (e : G.Adj (F.s a) x) :
    (x = if a = 0 then F.o (b-1) else F.s (a-1)) ∨
    (x = if a+1 = k then F.o 0 else F.s (a+1)) := by
  rcases F.cover x with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
  · have ne := e.ne
    have d : a ≠ j := fun eq => ne (congrArg F.s eq)
    have u : ¬ a+1 < j := fun l => F.noChord _ _ l hj e
    have v : ¬ j+1 < a := fun l => F.noChord _ _ l ha e.symm
    rcases lt_or_gt_of_ne d with lt|gt
    · exact .inr (by rw [if_neg (by omega),show a+1=j by omega])
    · exact .inl (by rw [if_neg (by omega),show a-1=j by omega])
  · rcases F.boundary ha hj e with ⟨hx,hy⟩|⟨hx,hy⟩
    · exact .inr (by rw [if_pos (by omega),hy])
    · exact .inl (by rw [if_pos hx,hy])


end Frame
end Detour

-- Longest paths confined to the outside vertices.
namespace Detour
variable {V : Type} {G : SimpleGraph V} {S : Finset V} {n k b d : ℕ}

noncomputable def outer (G : SimpleGraph V) (S : Finset V) (u v : V) : ℕ :=
  sSup {d : ℕ | Link G (fun x => x ∉ S) u v d}

theorem linkCard {p : ℕ → V} (h : Route G p d) :
    Set.InjOn p ↑(range (d+1)) := by
  intro i hi j hj
  exact h.inj i j (Nat.lt_succ_iff.mp (mem_range.mp hi)) (Nat.lt_succ_iff.mp (mem_range.mp hj))

namespace Frame
variable [Fintype V] (F : Frame G S k b) {u v : V}

theorem outside (x : V) (hx : x ∉ S) : ∃ i < b, x = F.o i := by
  rcases F.cover x with ⟨i,hi,rfl⟩|h
  · exact (hx (F.sm i hi)).elim
  · exact h

theorem capacity (F : Frame G S k b) {p : ℕ → V} (h : Route G p d)
    (hs : ∀ t, t ≤ d → p t ∉ S) :
    d < b ∧ (d+1=b → ∀ i < b, ∃ j ≤ d, p j = F.o i) := by
  classical
  have sub : (range (d+1)).image p ⊆ (range b).image F.o := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi,e⟩ := F.outside _ (hs j (by simpa using hj))
    exact mem_image.mpr ⟨i,mem_range.mpr hi,e.symm⟩
  have c1 : ((range (d+1)).image p).card = d+1 := by
    rw [card_image_of_injOn (linkCard h),card_range]
  have c2 : ((range b).image F.o).card ≤ b := by simpa using
    (card_image_le (s:=range b) (f:=F.o))
  have := card_le_card sub
  refine ⟨by omega,?_⟩
  intro eq i hi
  have same := eq_of_subset_of_card_le sub (by omega)
  have mem : F.o i ∈ (range (d+1)).image p := by
    rw [same]
    exact mem_image_of_mem _ (mem_range.mpr hi)
  simpa [Nat.lt_succ_iff] using mem

theorem outBound (F : Frame G S k b) (u v : V) :
    outer G S u v < b := by
  have bp := F.pos
  suffices outer G S u v ≤ b-1 by omega
  apply csSup_le'
  rintro d ⟨p,h,_,_,hs⟩
  have := (F.capacity h hs).1
  omega

theorem outLower (F : Frame G S k b) (r : Link G (fun x => x ∉ S) u v d) :
    d ≤ outer G S u v := by
  refine le_csSup ?_ r
  refine ⟨b,?_⟩
  rintro a ⟨p,h,_,_,hs⟩
  exact (F.capacity h hs).1.le

theorem outMax (F : Frame G S k b) (r : Link G (fun x => x ∉ S) u v d) :
    Link G (fun x => x ∉ S) u v (outer G S u v) := by
  let T := {a : ℕ | Link G (fun x => x ∉ S) u v a}
  apply Nat.sSup_mem (s:=T) ⟨d,r⟩
  exact ⟨outer G S u v,fun _ h => F.outLower h⟩

theorem horiz (i j : ℕ) (le : i ≤ j) (hj : j < b) :
    Link G (fun x => x ∉ S) (F.o i) (F.o j) (j-i) := by
  obtain ⟨p,h,x,y,inc⟩ := F.segO i j le hj
  refine ⟨p,h,x,y,?_⟩
  intro t ht
  obtain ⟨l,_,hl,e⟩ := inc t ht
  rw [e]
  exact F.om _ (by omega)

noncomputable def left (w : V) := outer G S w (F.o 0)
noncomputable def right (w : V) := outer G S w (F.o (b-1))

theorem left_max (hw : u ∉ S) : Link G (fun x => x ∉ S) u (F.o 0) (F.left u) := by
  obtain ⟨i,hi,rfl⟩ := F.outside _ hw
  exact F.outMax (F.horiz 0 i (by omega) hi).rev

theorem right_max (hw : u ∉ S) :
    Link G (fun x => x ∉ S) u (F.o (b-1)) (F.right u) := by
  obtain ⟨i,hi,rfl⟩ := F.outside _ hw
  exact F.outMax (F.horiz i (b-1) (by omega) (by omega))

theorem left_le (w : V) : F.left w < b := F.outBound _ _
theorem right_le (w : V) : F.right w < b := F.outBound _ _

theorem left_lb (i : ℕ) (hi : i < b) : i ≤ F.left (F.o i) :=
  F.outLower (F.horiz 0 i (by omega) hi).rev

theorem right_lb (i : ℕ) (hi : i < b) : b-1-i ≤ F.right (F.o i) :=
  F.outLower (F.horiz i (b-1) (by omega) (by omega))

theorem rev_left (x : V) : F.rev.left x = F.right x := rfl
theorem rev_right (x : V) : F.rev.right x = F.left x := by
  simp [right,left,rev]

end Frame
end Detour

-- Every path into the run enters at an end and must continue along it.
namespace Detour
variable {V : Type} {G : SimpleGraph V} {S : Finset V} {n k b d : ℕ}

namespace Frame
variable [Fintype V] (F : Frame G S k b)

variable {w : V} {p : ℕ → V} {m i : ℕ}

theorem follow (hp : Route G p d) (before : p m = F.o (b-1))
    (start : p (m+1) = F.s 0) (hi : i < k) (le : m+1+i ≤ d) :
    p (m+1+i) = F.s i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => exact start
    | succ j =>
      have prev : p (m+1+j) = F.s j := ih j (by omega) (by omega) (by omega)
      have edge := hp.adj (m+1+j) (by omega)
      rw [prev] at edge
      rcases F.neighbors (a:=j) (by omega) edge with bad|good
      · have back : p (m+j) = if j=0 then F.o (b-1) else F.s (j-1) := by
          split
          · subst j; exact before
          · rw [show m+j=m+1+(j-1) by omega]
            exact ih (j-1) (by omega) (by omega) (by omega)
        have := hp.inj (m+1+j+1) (m+j) (by omega) (by omega) (bad.trans back.symm)
        omega
      · rw [if_neg (by omega)] at good
        exact good

theorem viaFar (hp : Route G p d) (hi : i < k) (last : p d = F.s i)
    (hm : m < d) (outside : ∀ j, j ≤ m → p j ∉ S)
    (before : p m = F.o (b-1)) (start : p (m+1) = F.s 0) :
    d ≤ F.right (p 0) + 1 + i := by
  have l : Link G (fun x => x ∉ S) (p 0) (F.o (b-1)) m :=
    ⟨p,⟨fun t ht => hp.adj _ (by omega),
      fun t u ht hu => hp.inj t u (by omega) (by omega)⟩,rfl,before,outside⟩
  have ml : m ≤ F.right (p 0) := F.outLower l
  by_contra! big
  have visit := F.follow hp before start hi (by omega)
  have := hp.inj _ d (by omega) le_rfl (visit.trans last.symm)
  omega

theorem detour_le (hw : w ∉ S) (hi : i < k) :
    detourDist G w (F.s i) ≤ max (F.left w + (k-i)) (F.right w + 1 + i) := by
  classical
  apply distance_le
  rintro p d hp rfl he
  have ex : ∃ t, p t ∈ S := ⟨d,he.symm ▸ F.sm _ hi⟩
  let a := Nat.find ex
  have ha : p a ∈ S := Nat.find_spec ex
  have ad : a ≤ d := Nat.find_min' ex (he.symm ▸ F.sm _ hi)
  have pa : 0 < a := Nat.pos_of_ne_zero (fun z => hw (z ▸ ha))
  let m := a-1
  have ma : m+1 = a := by unfold m; omega
  have out : ∀ t, t ≤ m → p t ∉ S := fun t ht => Nat.find_min ex (show t < a by omega)
  obtain ⟨j,hj,ep⟩ := F.outside _ (out m le_rfl)
  have si : ∃ r < k, p (m+1) = F.s r := by
    rw [ma]
    rcases F.cover (p a) with h|⟨t,ht,et⟩
    · exact h
    · exact (F.om t ht (et ▸ ha)).elim
  obtain ⟨r,hr,es⟩ := si
  have edge := (hp.adj m (by omega)).symm
  rw [es,ep] at edge
  rcases F.boundary hr hj edge with ⟨er,ej⟩|⟨er,ej⟩
  · rw [er] at es
    rw [ej] at ep
    have he' : p d = F.rev.s (k-1-i) := by
      dsimp only [rev];rwa [show k-1-(k-1-i)=i by omega]
    have ep' : p m = F.rev.o (b-1) := by simpa [rev] using ep
    have d1 := F.rev.viaFar hp (by omega) he' (by omega) out ep' es
    rw [F.rev_right] at d1
    omega
  · rw [er] at es
    rw [ej] at ep
    exact le_max_of_le_right (F.viaFar hp hi he (by omega) out ep es)

theorem detour_eq (hw : w ∉ S) (hi : i < k) :
    detourDist G w (F.s i) = max (F.left w + (k-i)) (F.right w + 1 + i) := by
  apply le_antisymm (F.detour_le hw hi)
  have dis : ∀ a c, c < k → disj (fun x => x ∉ S) (spanOf F.s a c) := by
    rintro a c hc x hx ⟨j,_,hj,rfl⟩
    exact hx (F.sm j (by omega))
  have l := ((F.left_max hw).join F.near.symm
    (F.segS i (k-1) (by omega) (by omega)).rev (dis _ _ (by omega))).lower
  have r := ((F.right_max hw).join F.far
    (F.segS 0 i (by omega) hi) (dis _ _ hi)).lower
  omega

end Frame
end Detour

-- The two entry lengths are far apart. Their order switches at a narrow cut.
namespace Detour
variable {V : Type} {G : SimpleGraph V} {S : Finset V} {n k b d : ℕ}

namespace Frame
variable [Fintype V] (F : Frame G S k b)

theorem difference {w : V} (hw : w ∉ S) (e : F.right w ≤ F.left w) :
    F.right w + (k-1) ≤ F.left w := by
  by_contra! h
  let a := F.left w - F.right w
  have hk := F.many
  have lt : a < k-1 := by unfold a; omega
  have ne : F.s a ≠ F.s (k-1) :=
    fun eq => (Nat.ne_of_lt lt) (F.si _ _ (by omega) (by omega) eq)
  have neq := F.ddd.2.2 w hw _ (F.sm a (by omega)) _ (F.sm (k-1) (by omega)) ne
  rw [F.detour_eq hw (show a < k by omega), F.detour_eq hw (show k-1 < k by omega)] at neq
  unfold a at neq
  omega

theorem either (i : ℕ) (hi : i < b) :
    (k-1 ≤ i ∧ F.right (F.o i) + (k-1) ≤ F.left (F.o i)) ∨
    (i+(k-1) < b ∧ F.left (F.o i) + (k-1) ≤ F.right (F.o i)) := by
  have hw := F.om i hi
  rcases le_total (F.right (F.o i)) (F.left (F.o i)) with e|e
  · have gap := F.difference hw e
    have := F.left_le (F.o i)
    have := F.right_lb i hi
    exact .inl ⟨by omega,gap⟩
  · have gap := F.rev.difference hw (by rw [F.rev_left,F.rev_right];exact e)
    rw [F.rev_left,F.rev_right] at gap
    have := F.right_le (F.o i)
    have := F.left_lb i hi
    exact .inr ⟨by omega,gap⟩

-- Orient the order so that the first vertex after the cut has a longest
-- path to the left endpoint visiting all b outside vertices.
def Oriented : Prop :=
  F.right (F.o (k-1)) + (k-1) ≤ F.left (F.o (k-1))

theorem width (F : Frame G S k b) : 2*(k-1) ≤ b ∧ b ≤ 2*(k-1)+1 := by
  have k3 := F.many
  have b1 := F.pos
  have small := F.small
  have e := F.either 0 b1
  have := F.either (k-2) (by omega)
  omega

theorem chooseSide : F.Oriented ∨ F.rev.Oriented := by
  obtain ⟨bl,bu⟩ := F.width
  have hk := F.many
  rcases F.either (k-1) (by omega) with ⟨_,h⟩|⟨x,h⟩
  · exact .inl h
  · right
    unfold Oriented
    rw [F.rev_left, F.rev_right]
    change F.left (F.o (b-1-(k-1))) + (k-1) ≤ F.right (F.o (b-1-(k-1)))
    rwa [show b-1-(k-1)=k-1 by omega]

theorem prefix_bound {i : ℕ} (hi : i < k-1) :
    F.left (F.o i) ≤ b-k := by
  have := F.width.1
  have := F.either i (by omega)
  have := F.right_le (F.o i)
  omega

theorem suffix_bound (oriented : F.Oriented) {i : ℕ} (lo : k-1 ≤ i) (hi : i < b) :
    F.right (F.o i) ≤ b-k := by
  have k3 := F.many
  have h := F.left_le (F.o i)
  rcases eq_or_lt_of_le lo with e|e
  · unfold Oriented at oriented
    rw [e] at oriented
    omega
  have := F.width.2
  have := F.either i hi
  omega

theorem widePath (oriented : F.Oriented) : F.left (F.o (k-1)) = b-1 := by
  have := F.many
  have := F.width.1
  have := F.left_le (F.o (k-1))
  have := F.right_lb (k-1) (by omega)
  unfold Oriented at oriented
  omega

theorem separated (oriented : F.Oriented) {i j : ℕ} (hi : i < k-2) (hj : k-1 < j)
    (jb : j < b) : ¬ G.Adj (F.o i) (F.o j) := by
  intro e
  have hk := F.many
  have p := (F.segO (k-2) j (by omega) jb).join e.symm
    (F.segO 0 i (by omega) (by omega)).rev (F.dout hi jb).flip
  have q := (F.segO i (k-1) (by omega) (by omega)).rev.join e
    (F.segO j (b-1) (by omega) (by omega)) (F.dout hj (by omega))
  have l : j-(k-2)+1+(i-0) ≤ F.left (F.o (k-2)) := by
    apply F.outLower
    obtain ⟨p,r,x,y,inc⟩ := p
    refine ⟨p,r,x,y,?_⟩
    intro t ht
    rcases inc t ht with ⟨a,_,ha,ea⟩|⟨a,_,ha,ea⟩ <;>
      rw [ea] <;> exact F.om _ (by omega)
  have r : k-1-i+1+(b-1-j) ≤ F.right (F.o (k-1)) := by
    apply F.outLower
    obtain ⟨q,r,x,y,inc⟩ := q
    refine ⟨q,r,x,y,?_⟩
    intro t ht
    rcases inc t ht with ⟨a,_,ha,ea⟩|⟨a,_,ha,ea⟩ <;>
      rw [ea] <;> exact F.om _ (by omega)
  have := F.prefix_bound (show k-2 < k-1 by omega)
  have := F.suffix_bound oriented (i:=k-1) le_rfl (by omega)
  have := F.width.2
  omega

end Frame
end Detour

-- Control the part of the longest outside path after the cut.
namespace Detour
variable {V : Type} {G : SimpleGraph V} {S : Finset V} {n k b d : ℕ}

-- A path closing back to its starting vertex gives the long way around
-- from a vertex on the cycle to its predecessor, with all vertices still outside.
theorem Route.loop {p : ℕ → V} (h : Route G p d)
    (out : ∀ t, t ≤ d → p t ∉ S) {m r : ℕ}
    (md : m ≤ d) (rm : r ≤ m) (rp : 0 < r) (edge : G.Adj (p m) (p 0)) :
    Link G (fun x => x ∉ S) (p (r-1)) (p r) m := by
  have a : ∀ i, i+1 < d+1 → G.Adj (p i) (p (i+1)) := fun i hi => h.adj i (by omega)
  have inj : ∀ i j, i < d+1 → j < d+1 → p i = p j → i=j :=
    fun i j e f => h.inj i j (by omega) (by omega)
  have d1 := spanLink (a:=r) (c:=m) a inj rm (by omega)
  have d2 := spanLink (a:=0) (c:=r-1) a inj (by omega) (by omega)
  have dis : disj (spanOf p r m) (spanOf p 0 (r-1)) := by
    rintro x ⟨i,li,hi,rfl⟩ ⟨j,_,hj,e⟩
    have := h.inj i j (by omega) (by omega) e
    omega
  have arc := (d1.join edge d2 dis).rev
  rw [show m-r+1+(r-1-0)=m by omega] at arc
  obtain ⟨q,hq,x,y,inc⟩ := arc
  refine ⟨q,hq,x,y,?_⟩
  intro t ht
  rcases inc t ht with ⟨i,_,il,e⟩|⟨i,_,il,e⟩ <;> rw [e] <;> exact out _ (by omega)

namespace Frame
variable [Fintype V] (F : Frame G S k b) {p : ℕ → V} {m : ℕ}

theorem afterCut (oriented : F.Oriented) (hp : Route G p (b-1))
    (out : ∀ t, t ≤ b-1 → p t ∉ S)
    (start : p 0 = F.o (k-1)) (last : p (b-1) = F.o 0)
    (hm : m ≤ b-1) (middle : p m = F.o (k-2)) :
    ∀ t, m < t → t ≤ b-1 → ∃ i < k-2, p t = F.o i := by
  have k3 := F.many
  intro t ht htb
  induction htb using Nat.decreasingInduction with
  | self => exact ⟨0,by omega,last⟩
  | of_succ t ht' ih =>
    obtain ⟨i,hi,eq⟩ := ih (by omega)
    obtain ⟨j,hj,e⟩ := F.outside _ (out t (by omega))
    have a := (hp.adj t (by omega)).symm
    rw [eq,e] at a
    have small : j ≤ k-1 := le_of_not_gt fun big => F.separated oriented hi big hj a
    have ny : j ≠ k-2 := by
      intro h
      rw [h] at e
      have := hp.inj t m (by omega) hm (e.trans middle.symm)
      omega
    have nz : j ≠ k-1 := by
      intro h
      rw [h] at e
      have := hp.inj t 0 (by omega) (by omega) (e.trans start.symm)
      omega
    exact ⟨j, by omega, e⟩

theorem enough (F : Frame G S k b) (hp : Route G p (b-1))
    (_hm : m ≤ b-1) (tail : ∀ t, m < t → t ≤ b-1 → ∃ i < k-2, p t = F.o i) :
    b-k < m := by
  classical
  have sub : (Ioc m (b-1)).image p ⊆ (range (k-2)).image F.o := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hj
    obtain ⟨i,hi,e⟩ := tail j lo hi
    exact mem_image.mpr ⟨i,mem_range.mpr hi,e.symm⟩
  have c := (card_le_card sub).trans card_image_le
  rw [card_image_of_injOn (by
    intro i hi j hj
    exact hp.inj i j (mem_Ioc.mp hi).2 (mem_Ioc.mp hj).2),
    Nat.card_Ioc,card_range] at c
  have := F.width.1
  have := F.many
  omega

end Frame
end Detour

-- Close its initial segment into a cycle to violate the bound on the suffix.
namespace Detour
variable {V : Type} {G : SimpleGraph V} {S : Finset V} {n k b d : ℕ}

namespace Frame
variable [Fintype V] (F : Frame G S k b)

theorem impossible (oriented : F.Oriented) : False := by
  have hk := F.many
  obtain ⟨bl,bu⟩ := F.width
  have path := F.left_max (F.om (k-1) (by omega))
  rw [F.widePath oriented] at path
  obtain ⟨p,hp,start,last,out⟩ := path
  obtain ⟨_,all⟩ := F.capacity hp out
  have onto := all (by omega)
  obtain ⟨m,hm,em⟩ := onto (k-2) (by omega)
  obtain ⟨r,hr,er⟩ := onto (b-1) (by omega)
  have tail := F.afterCut oriented hp out start last hm em
  have enough := F.enough hp hm tail
  have rpos : 0 < r := by
    by_contra! h
    rw [show r=0 by omega, start] at er
    have := F.oi (k-1) (b-1) (by omega) (by omega) er
    omega
  have rm : r < m := by
    by_contra! lo
    rcases eq_or_lt_of_le lo with e|l
    · rw [← e,em] at er
      have := F.oi (k-2) (b-1) (by omega) (by omega) er
      omega
    obtain ⟨i,hi,ei⟩ := tail r l hr
    have := F.oi i (b-1) (by omega) (by omega) (ei.symm.trans er)
    omega
  obtain ⟨j,hj,ej⟩ := F.outside _ (out (r-1) (by omega))
  have edge := hp.adj (r-1) (by omega)
  rw [show r-1+1=r by omega,er,ej] at edge
  have lo : k-1 ≤ j := by
    have nb : ¬ j < k-2 := fun lt => F.separated oriented lt (by omega) (by omega) edge
    have ne : j ≠ k-2 := by
      intro h
      rw [h] at ej
      have := hp.inj (r-1) m (by omega) hm (ej.trans em.symm)
      omega
    omega
  have close : G.Adj (p m) (p 0) := by
    rw [em,start]
    convert F.oa (k-2) (by omega) using 2
    omega
  have path' := hp.loop out hm rm.le rpos close
  rw [ej,er] at path'
  have l : m ≤ F.right (F.o j) := F.outLower path'
  have u := F.suffix_bound oriented lo hj
  omega

theorem contradiction (F : Frame G S k b) : False := by
  rcases F.chooseSide with h|h
  · exact F.impossible h
  · exact F.rev.impossible h

end Frame

theorem result (n : ℕ) (hn : 5 ≤ n) (G : SimpleGraph (Fin n)) (hh : G.IsHamiltonian)
    (S : Finset (Fin n)) (h : IsDetourDiffDistSet G S) : S.card ≤ max 2 (n/3) := by
  by_contra! bad
  obtain ⟨F⟩ := RingOrder.framing hn (Fintype.card_fin n) hh h (by omega) (by omega)
  exact F.contradiction

end Detour

theorem OMA.solution : type_of% @OMA.S_detour_different_distance_sets_hamiltonian_graphs.main := by
  exact Detour.result

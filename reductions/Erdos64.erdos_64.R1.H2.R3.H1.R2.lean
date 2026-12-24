import OMAReductions.R_Erdos64_erdos_64_R1_H2_R3

-- Reduction Erdos64.erdos_64.R1.H2.R3.H1.R2 of step Erdos64.erdos_64.R1.H2.R3.H1
-- Credit: @qtyan0721

/-!
# Three-link routes and compression of disjoint pentagons

Take a finite packing of vertex-disjoint copies of C5 in a simple
graph. A port is a vertex of one copy. Select a partial matching of
ports between copies, fixing unused ports. Extra edges do no harm.

* gated_packing. Mark an entry port on each of some nonempty set
  of blocks. From each marked entry, BOTH adjacent exits start
  three-link routes to marked entries. The turns in order are
  adjacent (A), diagonal (B), adjacent (A). Then there is a cycle
  of length 2^k with k ≥ 2. Intermediate blocks can have two links.
* three_ports. It suffices to link three consecutive ports on each
  block, middle to middle and outer to outer. Take the middle ports
  as entries. No covering or connectivity assumption is made.
* lift_nonthree. If the link graph has an n-cycle with 3 not dividing
  n, then the original graph has a 2n- or 4n-cycle. This works for
  arbitrary port positions. In particular, dyadic cycles lift.
* minimal_peel. In a counterexample of minimum order among all
  finite graphs of minimum degree at least three, every such packing
  with any chosen matching has a block with at most two matched ports.

For the first result, extend a track of distinct blocks three steps
at a time. The arc lengths give 2n+b+3x+y for a ring of n blocks
with b diagonal turns. The periodic pattern leaves just two types
of blocked returns (obstruction). At a branching entry a route can
fail on its first or last link. Two immediate failures force a ring
of size two or four. Two late failures would have to use the same
final entry on the old track, hence the same penultimate block.
One of each gives a ring of size four or six (crossed_arms).

The target concerns cubic graphs, so minimality is only available
among cubic counterexamples. H1 retains the peelable case without
gated packings. H2 requires a smaller mixed graph on a smallest
packing supporting minimum degree three. Minimize its edges as well.
Every vertex then has a degree-three neighbor and every edge has a
degree-three endpoint. No cubic subgraph on a packing can survive
the induction. Both residual problems are open here.

Background includes W. Jiang, Power-of-two cycles in graphs covered
by pentagons (Zenodo 24088400) and the full-link AAB strategy of
@soyo174 (note #2409042). The track arithmetic and ring construction
build on our PRs 263620 and 267599. Matching extraction also appears
in our four-link result in PR 268882. The branching and compression
arguments here do not assume that four links are available.
-/
-- uses note #2409042
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/baea419fcbe8d789a6726ba85bfedd533d797ced/proofs/Erdos64.erdos_64.R2.H1.R1.H1.R1.H1.R2.H3.lean
-- Source: https://github.com/qtyan0721/open-math-agents/blob/65c950966845993f33422c45830959482f272bf0/reductions/Erdos64.erdos_64.R2.H1.R1.H1.R1.H1.R2.H2.R1.lean
-- Source: https://github.com/qtyan0721/open-math-agents/blob/d015725bf3e1faf86b8eb9212060a2e12811c69d/reductions/Erdos64.erdos_64.R1.H1.R7.H3.R1.lean

namespace OMA.R_Erdos64_erdos_64_R1_H2_R3_H1_R2

open SimpleGraph Finset Function
open scoped Classical

/-- With b diagonal turns among n turns, the possible lengths are
2n + b + 3i + j, with i at most n-b and j at most b. The parameter s
is the phase of the most recent turn in the backwards AAB word.
Only an all-A triangle or a five-ring with a single B can escape. -/
lemma count_returns (n b s q : ℕ) (hn : 0 < n) (hs : s < 3) (hq : q ≤ 1)
    (hb : b = (n+s)/3 + q) :
    (q = 0 ∧ ((n = 2 ∧ s = 0) ∨ (n = 4 ∧ s ≤ 1))) ∨
    ∃ i j k : ℕ, i+b ≤ n+1 ∧ j ≤ b ∧ 2 ≤ k ∧ 2*(n+1)+b+3*i+j = 2^k := by
  by_cases small : n ≤ 5
  · by_cases bad : q = 0 ∧ ((n = 2 ∧ s = 0) ∨ (n = 4 ∧ s ≤ 1))
    · exact Or.inl bad
    right
    have range : (n=1 ∧ b≤2) ∨ (n=2 ∧ 1≤b ∧ b≤2) ∨ (n=3 ∧ 1≤b ∧ b≤2) ∨
        (n=4 ∧ 2≤b ∧ b≤3) ∨ (n=5 ∧ 1≤b ∧ b≤3) := by omega
    have cases' : ∀ a : Fin 6, ∀ c : Fin 4,
        let r := a.val
        let d := c.val
        ((r=1 ∧ d≤2) ∨ (r=2 ∧ 1≤d ∧ d≤2) ∨ (r=3 ∧ 1≤d ∧ d≤2) ∨
          (r=4 ∧ 2≤d ∧ d≤3) ∨ (r=5 ∧ 1≤d ∧ d≤3)) →
        ∃ x : Fin 5, ∃ y : Fin 4, ∃ z : Fin 3,
          x.val+d ≤ r+1 ∧ y.val ≤ d ∧ 2*(r+1)+d+3*x.val+y.val = 2^(z.val+2) := by
      decide +kernel
    obtain ⟨x,y,z,hx,hy,eq⟩ := cases' ⟨n,by omega⟩ ⟨b,by omega⟩ range
    exact ⟨_,_,_,hx,hy,by omega,eq⟩
  right
  have low : 2 ≤ b := by omega
  let t := 2*(n+1)+b
  obtain ⟨r,le,lt⟩ := exists_nat_pow_near (by unfold t; omega : 1 ≤ t-1) (by decide : 1 < (2:ℕ))
  rw [pow_succ] at lt
  have hr : 1 ≤ r := by
    by_contra! hz
    rw [show r = 0 by omega,pow_zero] at lt
    unfold t at *
    omega
  -- Only a power exactly at t-1 could spoil the interval estimate.
  -- In the two borderline residue classes t-1 is 5 or 0 modulo 7.
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos64.erdos_64.R4.H2.R1.H2.R1.H1.lean#L50-L56 (via LTS Wiki)
  have residues (k : ℕ) : 2^k % 7 = 1 ∨ 2^k % 7 = 2 ∨ 2^k % 7 = 4 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod]
      omega
  have mod7 := residues r
  have bound : 2^r*2 ≤ t+3*(n+1-b)+b := by
    by_contra! gap
    have eq : 2^r = t-1 := by unfold t at *; omega
    have edge : 3*b = n+4 ∨ 3*b = n+5 := by unfold t at *; omega
    rcases edge with e|e
    · have m : 2^r = (b-1)*7 := by unfold t at *; omega
      rw [m,Nat.mul_mod_left] at mod7
      omega
    · have m : 2^r = 5 + 7*(b-2) := by unfold t at *; omega
      rw [m,Nat.add_mul_mod_self_left] at mod7
      omega
  let i := min (n+1-b) ((2^r*2-t)/3)
  refine ⟨i,2^r*2-t-3*i,r+1,by unfold i; omega,by unfold i; omega,by omega,?_⟩
  rw [pow_succ]
  unfold i t at *
  omega

lemma short_counts (n b : ℕ)
    (h : (n = 2 ∧ b ≤ 2) ∨ (n = 4 ∧ b ≤ 4) ∨ (n = 6 ∧ 1 ≤ b ∧ b ≤ 3)) :
    ∃ i j k : ℕ, i+b ≤ n ∧ j ≤ b ∧ 2 ≤ k ∧ 2*n+b+3*i+j = 2^k := by
  have cert : ∀ a : Fin 7, ∀ c : Fin 5,
      let r := a.val
      let d := c.val
      ((r=2 ∧ d≤2) ∨ (r=4 ∧ d≤4) ∨ (r=6 ∧ 1≤d ∧ d≤3)) →
      ∃ x : Fin 5, ∃ y : Fin 5, ∃ z : Fin 3,
        x.val+d ≤ r ∧ y.val ≤ d ∧ 2*r+d+3*x.val+y.val = 2^(z.val+2) := by
    decide +kernel
  obtain ⟨x,y,z,hx,hy,eq⟩ := cert ⟨n,by omega⟩ ⟨b,by omega⟩ h
  exact ⟨_,_,_,hx,hy,by omega,eq⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a940323db2da627117089ffd0895be86517d379/proofs/Erdos64.erdos_64.R4.H2.R1.H2.R1.H1.lean#L859-L1171 (via LTS Wiki)
-- List-to-cycle constructor from reductions/Erdos64.erdos_64.R4.lean, commit
-- eba74e19d7fcf238501c202d304e3f7bc3ea3435 (Apache-2.0).
lemma cycle_of_ring {V : Type} (G : SimpleGraph V) (l : List V)
    (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) : cycleGraph l.length ⊑ G := by
  let : NeZero l.length := ⟨by omega⟩
  have pos : 1 < l.length := by omega
  have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i+1)) := by
    have val : (i+1 : Fin l.length).val = (i.val+1) % l.length := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt pos]
    by_cases inside : i.val+1 < l.length
    · have eq : (i+1 : Fin l.length).val = i.val+1 := val.trans (Nat.mod_eq_of_lt inside)
      simpa only [List.get_eq_getElem,eq] using path.getElem i.val inside
    · have last : i.val=l.length-1 := by omega
      have start : (i+1 : Fin l.length).val = 0 := by rw [val,show i.val+1=l.length by omega,Nat.mod_self]
      have h := close (List.length_pos_iff.mp (by omega))
      simpa only [List.get_eq_getElem,last,start,List.head_eq_getElem,List.getLast_eq_getElem] using h
  refine ⟨⟨⟨l.get,?_⟩,distinct.injective_get⟩⟩
  intro i j adj
  have diff : i-j=1 ∨ j-i=1 := by
    simpa only [Fin.ext_iff,Fin.val_one',Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
  rcases diff with h | h
  · have eq : i=j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using (next j).symm
  · have eq : j=i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using next i

variable {V I : Type} {G : SimpleGraph V}

/-- Either cyclic arc can be used. We count vertices, so the linking
edge at the end of each arc need not be counted separately. -/
lemma arc (c : (cycleGraph 5).Copy G) (a b : Fin 5) (ne : a ≠ b)
    (d m : ℕ) (hd : d = if (cycleGraph 5).Adj a b then 0 else 1)
    (hm : m = 2+d ∨ m = 5-d) :
    ∃ l : List V, l.length = m ∧ l.Nodup ∧ l.IsChain G.Adj ∧
      l.head? = some (c a) ∧ l.getLast? = some (c b) ∧ ∀ x ∈ l, x ∈ Set.range c := by
  have small : ∀ a b : Fin 5, a ≠ b →
      let d : ℕ := if (cycleGraph 5).Adj a b then 0 else 1
      ∀ z : Bool, ∃ l ∈ [[a,b], [a,a+1,b], [a,a+4,b],
        [a,a+1,a+2,b], [a,a+4,a+3,b], [a,a+1,a+2,a+3,b], [a,a+4,a+3,a+2,b]],
        l.length = (if z then 2+d else 5-d) ∧ l.Nodup ∧
        l.IsChain (cycleGraph 5).Adj ∧ l.head? = some a ∧ l.getLast? = some b := by
    decide +kernel
  obtain ⟨l,_,e,nd,ch,ha,hb⟩ := small a b ne (decide (m = 2+d))
  refine ⟨l.map c,?_,nd.map c.injective,?_,?_,?_,?_⟩
  · rw [List.length_map,e,← hd]
    by_cases h : m = 2+d
    · simp [h]
    · simpa only [decide_eq_true_eq,h,if_false] using (hm.resolve_left h).symm
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.getElem_map]
    exact c.toHom.map_adj (ch.getElem i (by simpa using hi))
  · simp [ha]
  · simp [hb]
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨i,rfl⟩

/-- Allocate the long arcs of each kind as the last block is removed. -/
lemma peel (r b d x y : ℕ) (hd : d ≤ 1) (hb : b ≤ r)
    (hx : x+(b+d) ≤ r+1) (hy : y ≤ b+d) :
    ∃ i j m : ℕ, i+b ≤ r ∧ j ≤ b ∧ (m = 2+d ∨ m = 5-d) ∧
      2*(r+1)+(b+d)+3*x+y = 2*r+b+3*i+j+m := by
  rcases (by omega : d = 0 ∨ d = 1) with rfl|rfl
  · by_cases h : x = 0
    · exact ⟨x,y,2,by omega,by omega,by omega,by omega⟩
    · exact ⟨x-1,y,5,by omega,by omega,by omega,by omega⟩
  · by_cases h : y = 0
    · exact ⟨x,y,3,by omega,by omega,by omega,by omega⟩
    · exact ⟨x,y-1,4,by omega,by omega,by omega,by omega⟩

variable {c : I → (cycleGraph 5).Copy G} {M : I × Fin 5 → I × Fin 5}
    (apart : ∀ i j, i ≠ j → Disjoint (Set.range (c i)) (Set.range (c j)))
    (back : Involutive M)
    (wire : ∀ u, (M u).1 ≠ u.1 → G.Adj (c (M u).1 (M u).2) (c u.1 u.2))
    (no : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)

/- Realize every admissible length on distinct blocks in their given order.
At index i the path runs from a i to z i before crossing to block i-1. -/
include apart wire in
lemma realize (a z : ℕ → I × Fin 5) (f : ℕ → ℕ) (hf : f 0 = 0)
    (r : ℕ) (uniq : ∀ i j, i ≤ r → j ≤ r → (a i).1 = (a j).1 → i = j)
    (place : ∀ i, i ≤ r → (z i).1 = (a i).1)
    (cross : ∀ i, i < r → z (i+1) = M (a i))
    (diff : ∀ i, i ≤ r → a i ≠ z i)
    (cnt : ∀ i, i ≤ r → f (i+1) = f i + if (cycleGraph 5).Adj (a i).2 (z i).2 then 0 else 1)
    (x y : ℕ) (hx : x + f (r+1) ≤ r+1) (hy : y ≤ f (r+1)) :
    ∃ l : List V, l.length = 2*(r+1)+f (r+1)+3*x+y ∧ l.Nodup ∧ l.IsChain G.Adj ∧
      l.head? = some (c (a r).1 (a r).2) ∧ l.getLast? = some (c (z 0).1 (z 0).2) ∧
      ∀ v ∈ l, ∃ i, i ≤ r ∧ v ∈ Set.range (c (a i).1) := by
  have step (i : ℕ) (hi : i ≤ r) (u v : ℕ)
      (hu : u + f (i+1) ≤ i+1) (hv : v ≤ f (i+1)) :
      ∃ p q : ℕ, p + f i ≤ i ∧ q ≤ f i ∧
      ∃ l : List V, 2*(i+1)+f (i+1)+3*u+v = 2*i+f i+3*p+q+l.length ∧
        l.Nodup ∧ l.IsChain G.Adj ∧ l.head? = some (c (a i).1 (a i).2) ∧
        l.getLast? = some (c (z i).1 (z i).2) ∧ ∀ w ∈ l, w ∈ Set.range (c (a i).1) := by
    let d : ℕ := if (cycleGraph 5).Adj (a i).2 (z i).2 then 0 else 1
    have eq : f (i+1) = f i + d := cnt i hi
    have ub : f i ≤ i := by
      clear eq hu hv d
      induction i with
      | zero => exact hf.le
      | succ i ih =>
        specialize ih (by omega)
        rw [cnt i (by omega)]
        split <;> omega
    obtain ⟨p,q,m,hp,hq,hm,len⟩ := peel i (f i) d u v (by unfold d; split <;> decide)
      ub (by omega) (by omega)
    have ne : (a i).2 ≠ (z i).2 := fun e => diff i hi (Prod.ext (place i hi).symm e)
    obtain ⟨l,hl,nd,ch,s,t,mem⟩ := arc (c (a i).1) _ _ ne d m rfl hm
    exact ⟨p,q,hp,hq,l,by omega,nd,ch,s,by rw [place i hi]; exact t,mem⟩
  clear cnt diff
  induction r generalizing x y with
  | zero =>
    obtain ⟨p,q,hp,hq,l,e,nd,ch,s,t,mem⟩ := step 0 le_rfl _ _ hx hy
    exact ⟨l,by omega,nd,ch,s,t,fun v hv => ⟨0,le_rfl,mem v hv⟩⟩
  | succ r ih =>
    obtain ⟨p,q,hp,hq,l,e,nd,ch,s,t,mem⟩ := step (r+1) le_rfl _ _ hx hy
    obtain ⟨w,hw,nw,cw,sw,tw,mw⟩ := ih
      (fun i j u v => uniq i j (by omega) (by omega)) (fun i u => place i (by omega))
      (fun i u => cross i (by omega)) p q hp hq (fun i u => step i (by omega))
    refine ⟨l++w,by rw [List.length_append]; omega,
      List.nodup_append.mpr ⟨nd,nw,?_⟩,ch.append cw ?_,by simp [s],by simp [tw],?_⟩
    · rintro v hv _ hw' rfl
      obtain ⟨i,hi,hit⟩ := mw _ hw'
      exact Set.disjoint_left.mp (apart (a (r+1)).1 (a i).1
        (fun h => by have := uniq _ _ le_rfl (by omega) h; omega)) (mem _ hv) hit
    · have out : (M (a r)).1 ≠ (a r).1 := by
        rw [← cross r (by omega),place _ le_rfl]
        intro eq
        have := uniq _ _ le_rfl (by omega) eq
        omega
      simpa [t,sw,cross r (by omega)] using wire _ out
    · intro v hv
      rcases List.mem_append.mp hv with h|h
      · exact ⟨_,le_rfl,mem _ h⟩
      · obtain ⟨i,hi,hit⟩ := mw _ h
        exact ⟨i,by omega,hit⟩

/- An exit y from block zero returns to block r. The links u run
backwards along the previous track. Wrapping around uses M y as the
last entry, so the original entry of block r is immaterial. -/
include apart back wire in
lemma close_ring (r : ℕ) (u : ℕ → I × Fin 5) (w : ℕ → I) (y : I × Fin 5)
    (pos : 0 < r) (uniq : ∀ i j, i ≤ r → j ≤ r → w i = w j → i = j)
    (links : ∀ i, i < r → (u i).1 = w i ∧ (M (u i)).1 = w (i+1))
    (home : y.1 = w 0) (land : (M y).1 = w r) (ne : u 0 ≠ y)
    (hit : ∀ f : ℕ → ℕ, f 0 = 0 →
      (∀ i, i < r → f (i+1) = f i +
        if (cycleGraph 5).Adj (u i).2 (Nat.casesOn (motive := fun _ => I × Fin 5)
          i y (fun j => M (u j))).2 then 0 else 1) →
      ∀ q : ℕ, q = (if (cycleGraph 5).Adj (M y).2 (M (u (r-1))).2 then 0 else 1) →
      (∀ i j : ℕ, i+(f r+q) ≤ r+1 → j ≤ f r+q →
        cycleGraph (2*(r+1)+(f r+q)+3*i+j) ⊑ G) → False) : False := by
  let a (i : ℕ) := if i = r then M y else u i
  let z : ℕ → I × Fin 5 := fun i => Nat.casesOn i y (fun j => M (u j))
  have az : ∀ i, i ≤ r → (a i).1 = w i := by
    intro i hi
    unfold a
    split
    · subst i; exact land
    · exact (links i (by omega)).1
  have zz : ∀ i, i ≤ r → (z i).1 = w i := by
    rintro (_|i) hi
    · exact home
    · exact (links i (by omega)).2
  have diff : ∀ i, i ≤ r → a i ≠ z i := by
    rintro (_|i) hi
    · simpa [a,z,pos.ne] using ne
    change a (i+1) ≠ M (u i)
    by_cases e : i+1 = r
    · rw [show a (i+1) = M y by simp [a,e]]
      intro eq
      have h := back.injective eq
      have iz := uniq 0 i (by omega) (by omega)
        (home.symm.trans ((congrArg Prod.fst h).trans (links i (by omega)).1))
      exact ne (iz.symm ▸ h.symm)
    · rw [show a (i+1) = u (i+1) by simp [a,e]]
      intro h
      have pair := congrArg Prod.fst ((congrArg M h).trans (back _))
      have := uniq (i+1+1) i (by omega) (by omega)
        ((links _ (by omega : i+1 < r)).2.symm.trans (pair.trans (links i (by omega)).1))
      omega
  let d (i : ℕ) : ℕ := if (cycleGraph 5).Adj (a i).2 (z i).2 then 0 else 1
  let f (i : ℕ) := Nat.rec (motive := fun _ => ℕ) 0 (fun j t => t + d j) i
  have cnt (i : ℕ) : f (i+1) = f i + d i := rfl
  have endz : z r = M (u (r-1)) := by cases r <;> [omega; rfl]
  apply hit f rfl (by
    intro i hi
    rw [cnt]
    simp only [d,a,if_neg hi.ne,z]) (d r) (by simp [d,endz,a])
  intro x v hx hv
  rw [← cnt] at hx hv ⊢
  obtain ⟨l,hl,nd,ch,s,t,_⟩ := realize apart wire a z f rfl r
    (fun i j h g e => uniq i j h g ((az i h).symm.trans (e.trans (az j g))))
    (fun i hi => (zz i hi).trans (az i hi).symm)
    (fun i hi => by change M (u i) = M (a i); simp [a,hi.ne]) diff (fun i _ => cnt i)
    x v hx hv
  rw [← hl]
  apply cycle_of_ring _ l (by omega) nd ch
  intro h
  rw [List.head?_eq_some_head h] at s
  rw [List.getLast?_eq_some_getLast h] at t
  rw [Option.some.inj t, Option.some.inj s]
  have out : (M y).1 ≠ y.1 := by
    rw [land,home]
    exact fun e => pos.ne' (uniq _ _ le_rfl (by omega) e)
  rw [show a r = M y by simp [a]]
  exact (wire y out).symm

include apart back wire no in
lemma forbidden (r : ℕ) (u : ℕ → I × Fin 5) (w : ℕ → I) (y : I × Fin 5)
    (pos : 0 < r) (uniq : ∀ i j, i ≤ r → j ≤ r → w i = w j → i = j)
    (links : ∀ i, i < r → (u i).1 = w i ∧ (M (u i)).1 = w (i+1))
    (home : y.1 = w 0) (land : (M y).1 = w r) (ne : u 0 ≠ y)
    (hit : ∀ f : ℕ → ℕ, f 0 = 0 →
      (∀ i, i < r → f (i+1) = f i +
        if (cycleGraph 5).Adj (u i).2 (Nat.casesOn (motive := fun _ => I × Fin 5)
          i y (fun j => M (u j))).2 then 0 else 1) →
      ∀ q : ℕ, q = (if (cycleGraph 5).Adj (M y).2 (M (u (r-1))).2 then 0 else 1) →
      ∃ i j k : ℕ, i+(f r+q) ≤ r+1 ∧ j ≤ f r+q ∧ 2 ≤ k ∧
        2*(r+1)+(f r+q)+3*i+j = 2^k) : False := by
  apply close_ring apart back wire r u w y pos uniq links home land ne
  intro f hf cnt q hq lift
  obtain ⟨i,j,k,hi,hj,hk,e⟩ := hit f hf cnt q hq
  exact no ⟨k,hk,e ▸ lift i j hi hj⟩

/- Two distinct links between one pair, or a ring through four distinct
blocks, always give a dyadic cycle, whatever the turns. -/
include apart back wire no in
lemma small_ring (r : ℕ) (u : ℕ → I × Fin 5) (w : ℕ → I) (y : I × Fin 5)
    (size : r = 1 ∨ r = 3) (uniq : ∀ i j, i ≤ r → j ≤ r → w i = w j → i = j)
    (links : ∀ i, i < r → (u i).1 = w i ∧ (M (u i)).1 = w (i+1))
    (home : y.1 = w 0) (land : (M y).1 = w r) (ne : u 0 ≠ y) : False := by
  apply forbidden apart back wire no r u w y (by omega) uniq links home land ne
  intro f hf cnt q eq
  have ub (i : ℕ) (hi : i ≤ r) : f i ≤ i := by
    induction i with
    | zero => exact hf.le
    | succ i ih =>
      specialize ih (by omega)
      rw [cnt _ (by omega)]
      split <;> omega
  have := ub r le_rfl
  apply short_counts
  split at eq <;> omega

/- Two different links to the same block already give a short ring. -/
include apart back wire no in
lemma one_link (p q : I × Fin 5) (start : p.1 = q.1)
    (op : (M p).1 ≠ p.1) (same : (M p).1 = (M q).1) : p=q := by
  by_contra ne
  apply small_ring apart back wire no 1 (fun _ => p)
    (fun i => if i=0 then p.1 else (M p).1) q (by decide) _ _ start.symm same.symm ne
  · intro i j hi hj e
    split at e <;> split at e <;> grind
  · intro i hi
    have : i=0 := by omega
    subst i
    exact ⟨rfl,rfl⟩

section Tracks

variable {n s : ℕ} {u : ℕ → I × Fin 5}
    (uniq : ∀ i j, i ≤ n → j ≤ n → (u i).1 = (u j).1 → i = j)
    (step : ∀ i, i < n → (M (u i)).1 = (u (i+1)).1)
    (hs : s < 3)
    (run : ∀ i, i < n →
      ((cycleGraph 5).Adj (u (i+1)).2 (M (u i)).2 ↔ (i+1+s)%3 ≠ 2))

/- The entry of each block points towards the older end of the track.
Phases 1, 0, 2 in chronological order prescribe turns A, A, B. -/
include apart back wire no uniq step hs run in
lemma obstruction {y : I × Fin 5} (home : y.1 = (u 0).1) (ne : u 0 ≠ y)
    (out : (M y).1 ≠ y.1) (turn : (cycleGraph 5).Adj (u 0).2 y.2 ↔ s ≠ 2)
    (j : ℕ) (hj : j ≤ n) (land : (M y).1 = (u j).1) :
    ((j = 2 ∧ s = 0) ∨ (j = 4 ∧ s ≤ 1)) ∧
      (cycleGraph 5).Adj (M y).2 (M (u (j-1))).2 := by
  have pos : 0 < j := Nat.pos_of_ne_zero (fun e => out (land.trans (e ▸ home.symm)))
  by_contra bad
  apply forbidden apart back wire no j u (fun i => (u i).1) y pos
    (fun i k hi hk => uniq i k (by omega) (by omega))
    (fun i hi => ⟨rfl,step i (by omega)⟩) home land ne
  intro f hf cnt q hq
  have eq (i : ℕ) (hi : i ≤ j) : f i = (i+s)/3 := by
    induction i with
    | zero => omega
    | succ i ih =>
      specialize ih (by omega)
      rw [cnt i (by omega),ih]
      have rule : (cycleGraph 5).Adj (u i).2
          (Nat.casesOn (motive := fun _ => I × Fin 5) i y (fun k => M (u k))).2 ↔
          (i+s)%3 ≠ 2 := by
        cases i with
        | zero => simpa [Nat.mod_eq_of_lt hs] using turn
        | succ k => exact run k (by omega)
      rw [if_congr rule rfl rfl]
      split <;> omega
  have ub : q ≤ 1 := by split at hq <;> omega
  refine (count_returns j (f j+q) s q pos hs ub (by rw [eq _ le_rfl])).resolve_left ?_
  rintro ⟨e,h⟩
  apply bad
  refine ⟨h,?_⟩
  split at hq
  · assumption
  · omega

/- There cannot be two links from the current block to a single old
block, or to two old blocks separated by two steps. -/
include apart back wire no uniq step in
lemma two_blocked {y z : I × Fin 5} (hy : y.1 = (u 0).1) (hz : z.1 = (u 0).1)
    (ne : y ≠ z) {j k : ℕ} (hj : j ≤ n) (hk : k ≤ n)
    (a : (M y).1 = (u j).1) (b : (M z).1 = (u k).1)
    (jl : j = 2 ∨ j = 4) (kl : k = 2 ∨ k = 4) : False := by
  have same (e : j = k) : False := by
    subst k
    apply small_ring apart back wire no 1 (fun _ => y)
      (fun i => (u (if i = 0 then 0 else j)).1) z (by decide) _ _ hz b ne
    · intro i l hi hl h
      have := uniq _ _ (by split <;> omega) (by split <;> omega) h
      split at this <;> split at this <;> omega
    · intro i hi
      have : i = 0 := by omega
      subst i
      exact ⟨hy,a⟩
  have cross (x v : I × Fin 5) (hx : x.1 = (u 0).1) (hv : v.1 = (u 0).1)
      (d : x ≠ v) (xl : (M x).1 = (u 2).1) (vl : (M v).1 = (u 4).1)
      (large : 4 ≤ n) : False := by
    let p (i : ℕ) := if i = 0 then x else u (i+1)
    let w (i : ℕ) := (u (if i = 0 then 0 else i+1)).1
    apply small_ring apart back wire no 3 p w v (by decide) _ _ hv vl d
    · intro i l hi hl h
      unfold w at h
      have := uniq _ _ (by split <;> omega) (by split <;> omega) h
      split at this <;> split at this <;> omega
    · rintro (_|i) hi
      · exact ⟨hx,xl⟩
      · exact ⟨rfl,step _ (by omega)⟩
  rcases jl with rfl|rfl <;> rcases kl with rfl|rfl
  · exact same rfl
  · exact cross y z hy hz ne a b hk
  · exact cross z y hz hy ne.symm b a hj
  · exact same rfl

/- At the branch point (block 2 in the extended track), an unused
first exit z hits block 4 or 6. The chosen arm made two fresh steps
and its last exit y now hits block 4. We obtain either the four-ring
0,1,2,4 or the six-ring 0,1,2,6,5,4. In the latter the first five
turns are A,B,B,A,A, so either closing turn gives a 16-cycle. -/
include apart back wire no uniq step run in
lemma crossed_arms (phase : s=1) (hn : 4 ≤ n)
    (z y : I × Fin 5) (hz : z.1 = (u 2).1) (hy : y.1 = (u 0).1)
    (first : ((M z).1 = (u 4).1) ∨ (6 ≤ n ∧ (M z).1 = (u 6).1 ∧
      (cycleGraph 5).Adj (M z).2 (M (u 5)).2))
    (last : (M y).1 = (u 4).1)
    (ya : (cycleGraph 5).Adj (u 0).2 y.2)
    (za : (cycleGraph 5).Adj (u 2).2 z.2) : False := by
  subst s
  have ne : u 0 ≠ y := fun h => ya.ne (congrArg Prod.snd h)
  rcases first with four|⟨large,six,far⟩
  · let p (i : ℕ) := if i=2 then z else u i
    let w (i : ℕ) := (u (if i=3 then 4 else i)).1
    apply small_ring apart back wire no 3 p w y (by decide) _ _ hy last ne
    · intro i j hi hj eq
      unfold w at eq
      have := uniq _ _ (by split <;> omega) (by split <;> omega) eq
      split at this <;> split at this <;> omega
    · intro i hi
      interval_cases i
      · exact ⟨rfl,step _ (by omega)⟩
      · exact ⟨rfl,step _ (by omega)⟩
      · exact ⟨hz,four⟩
  let p (i : ℕ) := if i≤1 then u i else if i=2 then z else M (u (8-i))
  let w (i : ℕ) := (u (if i≤2 then i else 9-i)).1
  apply forbidden apart back wire no 5 p w y (by decide) _ _ hy last ne
  · intro f hf cnt q hq
    have a := (run 1 (by omega)).mpr (by decide)
    have b : ¬ (cycleGraph 5).Adj (u 1).2 (M (u 0)).2 :=
      fun h => (run 0 (by omega)).mp h (by decide)
    have c' := ((run 4 (by omega)).mpr (by decide)).symm
    have neq : z.2 ≠ (M (u 1)).2 := by
      intro h
      have he : z = M (u 1) := Prod.ext (hz.trans (step 1 (by omega)).symm) h
      rw [he,back _] at six
      have := uniq _ _ (by omega) large six
      omega
    have diag : ¬ (cycleGraph 5).Adj z.2 (M (u 1)).2 :=
      (show ∀ i j k : Fin 5, (cycleGraph 5).Adj i j → (cycleGraph 5).Adj i k →
        j ≠ k → ¬ (cycleGraph 5).Adj j k by decide) _ _ _ za a neq
    have h0 := cnt 0 (by decide)
    have h1 := cnt 1 (by decide)
    have h2 := cnt 2 (by decide)
    have h3 := cnt 3 (by decide)
    have h4 := cnt 4 (by decide)
    change f 1 = f 0 + if (cycleGraph 5).Adj (u 0).2 y.2 then 0 else 1 at h0
    change f 2 = f 1 + if (cycleGraph 5).Adj (u 1).2 (M (u 0)).2 then 0 else 1 at h1
    change f 3 = f 2 + if (cycleGraph 5).Adj z.2 (M (u 1)).2 then 0 else 1 at h2
    change f 4 = f 3 + if (cycleGraph 5).Adj (M (u 5)).2 (M z).2 then 0 else 1 at h3
    change f 5 = f 4 + if (cycleGraph 5).Adj (M (u 4)).2 (M (M (u 5))).2 then 0 else 1 at h4
    rw [if_pos ya] at h0
    rw [if_neg b] at h1
    rw [if_neg diag] at h2
    rw [if_pos far.symm] at h3
    rw [back _,if_pos c'] at h4
    apply short_counts
    split at hq <;> omega
  · intro i j hi hj eq
    unfold w at eq
    have := uniq _ _ (by split <;> omega) (by split <;> omega) eq
    split at this <;> split at this <;> omega
  · intro i hi
    interval_cases i
    · exact ⟨rfl,step _ (by omega)⟩
    · exact ⟨rfl,step _ (by omega)⟩
    · exact ⟨hz,six⟩
    · exact ⟨step 5 (by omega),congrArg Prod.fst (back _)⟩
    · exact ⟨step 4 (by omega),congrArg Prod.fst (back _)⟩

include back uniq step run hs in
lemma push_turn {y : I × Fin 5} (home : y.1 = (u 0).1)
    (turn : (cycleGraph 5).Adj (u 0).2 y.2 ↔ s ≠ 2)
    (fresh : ∀ i, i ≤ n → (M y).1 ≠ (u i).1)
    (t : ℕ) (phase : t = (s+2)%3) :
    let v : ℕ → I × Fin 5 := fun i => Nat.casesOn i (M y) u
    (∀ i j, i ≤ n+1 → j ≤ n+1 → (v i).1 = (v j).1 → i=j) ∧
    (∀ i, i < n+1 → (M (v i)).1 = (v (i+1)).1) ∧
    (∀ i, i < n+1 →
      ((cycleGraph 5).Adj (v (i+1)).2 (M (v i)).2 ↔ (i+1+t)%3 ≠ 2)) := by
  intro v
  refine ⟨?_,?_,?_⟩
  · rintro (_|i) (_|j) hi hj eq
    · rfl
    · exact (fresh j (by omega) eq).elim
    · exact (fresh i (by omega) eq.symm).elim
    · exact congrArg Nat.succ (uniq i j (by omega) (by omega) eq)
  · rintro (_|i) hi
    · exact (congrArg Prod.fst (back y)).trans home
    · exact step i (by omega)
  · rintro (_|i) hi
    · change (cycleGraph 5).Adj (u 0).2 (M (M y)).2 ↔ _
      rw [back _,turn]
      omega
    · exact (run i (by omega)).trans (by omega)

/- In the absence of two- and four-rings, two distinct first
exits cannot have a common second stop outside the start block. -/
include apart back wire no in
lemma different_stops (p q x z : I × Fin 5) (start : p.1 = q.1) (ne : p ≠ q)
    (op : (M p).1 ≠ p.1) (oq : (M q).1 ≠ q.1)
    (hx : x.1 = (M p).1) (hz : z.1 = (M q).1)
    (ox : (M x).1 ≠ x.1) (oz : (M z).1 ≠ z.1)
    (new : (M x).1 ≠ p.1) : (M x).1 ≠ (M z).1 := by
  intro same
  have diff : (M p).1 ≠ (M q).1 := by
    intro eq
    exact ne (one_link apart back wire no p q start op eq)
  let w (i : ℕ) := if i=0 then p.1 else if i=1 then x.1 else if i=2 then (M x).1 else z.1
  let a (i : ℕ) := if i=0 then p else if i=1 then x else M z
  apply small_ring apart back wire no 3 a w q (by decide) _ _ start.symm hz.symm ne
  · intro i j hi hj e
    have s : x.1 ≠ p.1 := hx.trans_ne op
    have t : z.1 ≠ p.1 := hz.trans_ne (oq.trans_eq start.symm)
    have u : x.1 ≠ z.1 := by rwa [hx,hz]
    have v : (M x).1 ≠ z.1 := same.trans_ne oz
    unfold w at e
    grind
  · intro i hi
    interval_cases i
    · exact ⟨rfl,hx.symm⟩
    · exact ⟨rfl,rfl⟩
    · exact ⟨same.symm,congrArg Prod.fst (back z)⟩

variable {S : I → Prop} {gate : I → Fin 5}
    (forks : ∀ i, S i → ∀ t, (cycleGraph 5).Adj (gate i) t →
      let p : I × Fin 5 := (i,t)
      (M p).1 ≠ i ∧ ∃ x y : I × Fin 5,
        x.1 = (M p).1 ∧ x ≠ M p ∧ ¬ (cycleGraph 5).Adj (M p).2 x.2 ∧ (M x).1 ≠ x.1 ∧
        y.1 = (M x).1 ∧ (cycleGraph 5).Adj (M x).2 y.2 ∧ (M y).1 ≠ y.1 ∧
        S (M y).1 ∧ (M y).2 = gate (M y).1)

/- An entire three-step extension. We do not require a second
choice at either of the two intermediate blocks. A failed arm
either returns immediately, or reaches the prescribed port on
the old block with index two at the very last step. -/
include apart back wire no uniq step run forks in
set_option maxHeartbeats 650000 in
lemma three_steps (phase : s=0) (inside : S (u 0).1) (ready : (u 0).2 = gate (u 0).1) :
    ∃ v : ℕ → I × Fin 5,
      (∀ i j, i ≤ n+3 → j ≤ n+3 → (v i).1 = (v j).1 → i=j) ∧
      (∀ i, i < n+3 → (M (v i)).1 = (v (i+1)).1) ∧
      (∀ i, i < n+3 → ((cycleGraph 5).Adj (v (i+1)).2 (M (v i)).2 ↔ (i+1+0)%3 ≠ 2)) ∧
      S (v 0).1 ∧ (v 0).2 = gate (v 0).1 := by
  subst s
  by_contra stuck
  let early (p : I × Fin 5) :=
    p.1 = (u 0).1 ∧ (cycleGraph 5).Adj (u 0).2 p.2 ∧
    ∃ j, j ≤ n ∧ (j=2 ∨ j=4) ∧ (M p).1 = (u j).1 ∧
      (cycleGraph 5).Adj (M p).2 (M (u (j-1))).2
  let stop := M ((u 2).1, gate (u 2).1)
  have arm (p : I × Fin 5) (hp : p.1 = (u 0).1) (ap : (cycleGraph 5).Adj (u 0).2 p.2) :
      early p ∨ ((∀ z, early z → False) ∧ (M p).1 ≠ p.1 ∧
        ∃ x : I × Fin 5, x.1 = (M p).1 ∧ (M x).1 ≠ x.1 ∧ (M x).1 ≠ p.1 ∧
          (M x).1 = stop.1) := by
    obtain ⟨op,x,y,hx,nx,dx,ox,hy,ay,oy,si,gi⟩ :=
      forks p.1 (hp.symm ▸ inside) p.2 (by rw [hp,← ready]; exact ap)
    have np : u 0 ≠ p := fun eq => ap.ne (congrArg Prod.snd eq)
    have tp : (cycleGraph 5).Adj (u 0).2 p.2 ↔ 0 ≠ (2:ℕ) := iff_of_true ap (by decide)
    by_cases first : ∀ i, i ≤ n → (M p).1 ≠ (u i).1
    · let v : ℕ → I × Fin 5 := fun i => Nat.casesOn i (M p) u
      obtain ⟨uv,sv,rv⟩ := push_turn back uniq step (by decide : 0<3) run hp tp first 2 rfl
      have tx : (cycleGraph 5).Adj (v 0).2 x.2 ↔ 2 ≠ (2:ℕ) :=
        iff_of_false dx (by decide)
      have second : ∀ i, i ≤ n+1 → (M x).1 ≠ (v i).1 := by
        intro j hj land
        have bad := (obstruction apart back wire no uv sv (by decide : 2<3) rv
          hx nx.symm ox tx j hj land).1
        omega
      let w : ℕ → I × Fin 5 := fun i => Nat.casesOn i (M x) v
      obtain ⟨uw,sw,rw'⟩ := push_turn back uv sv (by decide : 2<3) rv hx tx second 1 rfl
      have ty : (cycleGraph 5).Adj (w 0).2 y.2 ↔ 1 ≠ (2:ℕ) :=
        iff_of_true ay (by decide)
      by_cases third : ∀ i, i ≤ n+2 → (M y).1 ≠ (w i).1
      · obtain ⟨ur,sr,rr⟩ := push_turn back uw sw (by decide : 1<3) rw' hy ty third 0 rfl
        exact (stuck ⟨fun i => Nat.casesOn i (M y) w,ur,sr,rr,si,gi⟩).elim
      push Not at third
      obtain ⟨j,hj,land⟩ := third
      have ny : w 0 ≠ y := fun eq => ay.ne (congrArg Prod.snd eq)
      have bad := (obstruction apart back wire no uw sw (by decide : 1<3) rw'
        hy ny oy ty j hj land).1
      have eq : j = 4 := by omega
      subst j
      have endp : M y = ((u 2).1,gate (u 2).1) := by
        change (M y).1 = (u 2).1 at land
        exact Prod.ext land (gi.trans (congrArg gate land))
      have ys : stop=y := (congrArg M endp.symm).trans (back y)
      refine Or.inr ⟨?_,op,x,hx,ox,?_,by rw [ys,hy]⟩
      · rintro z ⟨hz,az,k,hk,hit,lz,af⟩
        apply crossed_arms apart back wire no uw sw rw' rfl hj z y hz hy _ land ay az
        rcases hit with rfl|rfl
        · exact Or.inl lz
        · exact Or.inr ⟨by omega,lz,af⟩
      · rw [hp]
        exact second 1 (by omega)
    · push Not at first
      obtain ⟨j,hj,land⟩ := first
      obtain ⟨shape,adj⟩ := obstruction apart back wire no uniq step (by decide : 0<3) run
        hp np op tp j hj land
      exact Or.inl ⟨hp,ap,j,hj,by omega,land,adj⟩
  obtain ⟨a,b,ad,bd,ne⟩ :=
    (show ∀ i : Fin 5, ∃ a b : Fin 5, (cycleGraph 5).Adj i a ∧
      (cycleGraph 5).Adj i b ∧ a ≠ b by decide) (u 0).2
  let p : I × Fin 5 := ((u 0).1,a)
  let q : I × Fin 5 := ((u 0).1,b)
  have diff : p ≠ q := fun h => ne (congrArg Prod.snd h)
  rcases arm p rfl ad with h|⟨none,op,x,hx,ox,fresh,sx⟩
  · rcases arm q rfl bd with g|⟨none,_⟩
    · obtain ⟨hp,_,j,hj,sj,lp,_⟩ := h
      obtain ⟨hq,_,k,hk,sk,lq,_⟩ := g
      exact two_blocked apart back wire no uniq step hp hq diff hj hk lp lq sj sk
    · exact none p h
  · rcases arm q rfl bd with g|⟨_,oq,z,hz,oz,_,sz⟩
    · exact none q g
    · exact different_stops apart back wire no p q x z rfl diff op oq hx hz ox oz fresh
        (sx.trans sz.symm)

/- Only a nonempty set of starting ports needs to branch. A port
outside that set may have a single continuation, even if its block
has just two links. -/
include apart back wire forks in
theorem gated_packing [Fintype I] (start : ∃ i, S i) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  by_contra no
  have tracks (m : ℕ) : ∃ u : ℕ → I × Fin 5,
      (∀ i j, i ≤ 3*m → j ≤ 3*m → (u i).1 = (u j).1 → i=j) ∧
      (∀ i, i < 3*m → (M (u i)).1 = (u (i+1)).1) ∧
      (∀ i, i < 3*m → ((cycleGraph 5).Adj (u (i+1)).2 (M (u i)).2 ↔ (i+1+0)%3 ≠ 2)) ∧
      S (u 0).1 ∧ (u 0).2 = gate (u 0).1 := by
    induction m with
    | zero =>
      obtain ⟨i,hi⟩ := start
      exact ⟨fun _ => (i,gate i),by intros; omega,by intros; omega,by intros; omega,hi,rfl⟩
    | succ m ih =>
      obtain ⟨u,uniq,step,run,hi,ready⟩ := ih
      rw [Nat.mul_succ]
      exact three_steps apart back wire no uniq step run forks rfl hi ready
  obtain ⟨u,uniq,_⟩ := tracks (Fintype.card I)
  have inj : Injective (fun i : Fin (Fintype.card I + 1) => (u i.val).1) :=
    fun i j h => Fin.ext (uniq _ _ (by omega) (by omega) h)
  simpa using Fintype.card_le_of_injective _ inj

/- Three consecutive linked vertices suffice when their middle
ports are paired together and their outer ports are paired together.
The other two vertices of every pentagon are completely free. -/
include apart back wire in
theorem three_ports [Fintype I] [Nonempty I] (middle : I → Fin 5)
    (central : ∀ p : I × Fin 5, p.2 = middle p.1 →
      (M p).1 ≠ p.1 ∧ (M p).2 = middle (M p).1)
    (side : ∀ p : I × Fin 5, (cycleGraph 5).Adj (middle p.1) p.2 →
      (M p).1 ≠ p.1 ∧ (cycleGraph 5).Adj (middle (M p).1) (M p).2) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  refine gated_packing (S:=fun _ => True) (gate:=middle) apart back wire ?_
    ⟨Classical.arbitrary I,trivial⟩
  intro i _ t h p
  obtain ⟨live,a⟩ := side p h
  obtain ⟨j,hj,ne,d⟩ := (show ∀ v w : Fin 5, (cycleGraph 5).Adj v w →
    ∃ j : Fin 5, (cycleGraph 5).Adj v j ∧ j ≠ w ∧ ¬ (cycleGraph 5).Adj w j
      by decide) _ _ a
  let x := ((M p).1,j)
  let y := ((M x).1,middle (M x).1)
  obtain ⟨ox,b⟩ := side x hj
  obtain ⟨oy,c'⟩ := central y rfl
  exact ⟨live,x,y,rfl,fun e => ne (congrArg Prod.snd e),d,ox,rfl,b.symm,oy,trivial,c'⟩

end Tracks

/- A ring with b diagonal turns gives lengths 2n+b+3x+y.
For b≥2 they fill an interval containing 4n. For b=1 it is
exactly the residue n=0 modulo 3 that would cause trouble. -/
lemma scale_lengths (n b : ℕ) (bound : b ≤ n) (res : n%3 ≠ 0) :
    ∃ x y : ℕ, x+b ≤ n ∧ y ≤ b ∧
      (2*n+b+3*x+y = 2*n ∨ 2*n+b+3*x+y = 4*n) := by
  by_cases zero : b=0
  · exact ⟨0,0,by omega,by omega,Or.inl (by omega)⟩
  let x := min (n-b) ((2*n-b)/3)
  refine ⟨x,2*n-b-3*x,?_,?_,Or.inr ?_⟩ <;> unfold x <;> omega

/- Compress each packed pentagon to one vertex. Any subgraph of
the resulting simple graph can be used as Q. No order or parity
condition on its ports is needed. -/
include apart back wire in
theorem lift_nonthree {Q : SimpleGraph I}
    (edge : ∀ i j, Q.Adj i j → ∃ p : I × Fin 5, p.1 = i ∧ (M p).1 = j)
    {l : ℕ} (len : 2 < l) (res : l%3 ≠ 0) (ring : cycleGraph l ⊑ Q) :
    cycleGraph (2*l) ⊑ G ∨ cycleGraph (4*l) ⊑ G := by
  obtain ⟨e⟩ := ring
  let : NeZero l := ⟨by omega⟩
  let v (i : ℕ) : Fin l := ⟨i%l,Nat.mod_lt _ (by omega)⟩
  let w (i : ℕ) := e (v i)
  have uniq (i j : ℕ) (hi : i ≤ l-1) (hj : j ≤ l-1) (eq : w i = w j) : i=j := by
    have := congrArg Fin.val (e.injective eq)
    change i%l = j%l at this
    rwa [Nat.mod_eq_of_lt (by omega : i<l),Nat.mod_eq_of_lt (by omega : j<l)] at this
  have path (i : ℕ) : ∃ p : I × Fin 5, p.1 = w i ∧ (M p).1 = w (i+1) := by
    apply edge
    apply e.toHom.map_adj
    have next : v (i+1) = v i + 1 := by
      apply Fin.ext
      rw [Fin.val_add,Fin.val_one']
      change (i+1)%l = (i%l+1%l)%l
      exact Nat.add_mod _ _ _
    rw [next]
    apply cycleGraph_adj'.mpr
    right
    rw [add_sub_cancel_left]
    rw [Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < l)]
  choose u hu using path
  have home : (M (u (l-1))).1 = w 0 := by
    rw [(hu _).2,Nat.sub_add_cancel (by omega : 1 ≤ l)]
    unfold w
    congr 1
    exact Fin.ext (by simp [v])
  have ne : u 0 ≠ M (u (l-1)) := by
    intro h
    have eq := congrArg Prod.fst (congrArg M h)
    rw [back _,(hu _).2,(hu _).1] at eq
    have := uniq 1 (l-1) (by omega) le_rfl eq
    omega
  by_contra fail
  have miss := not_or.mp fail
  apply close_ring apart back wire (l-1) u w (M (u (l-1))) (by omega)
    uniq (fun i _ => hu i) home (by rw [back _,(hu _).1]) ne
  intro f hf cnt q eq lift
  have ub (i : ℕ) (hi : i ≤ l-1) : f i ≤ i := by
    induction i with
    | zero => exact hf.le
    | succ i ih =>
      specialize ih (by omega)
      rw [cnt _ (by omega)]
      split <;> omega
  have hp := ub _ le_rfl
  obtain ⟨x,y,hx,hy,h⟩ := scale_lengths l (f (l-1)+q) (by split at eq <;> omega) res
  rw [Nat.sub_add_cancel (by omega : 1 ≤ l)] at lift
  have cy := lift x y hx hy
  rcases h with h|h
  · exact miss.1 (h ▸ cy)
  · exact miss.2 (h ▸ cy)

include apart back wire in
lemma lift_dyadic {Q : SimpleGraph I}
    (edge : ∀ i j, Q.Adj i j → ∃ p : I × Fin 5, p.1 = i ∧ (M p).1 = j)
    (cycle : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ Q) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  obtain ⟨k,hk,cy⟩ := cycle
  have large : 2 < 2^k := lt_of_lt_of_le (by decide : 2 < 2^2)
    (Nat.pow_le_pow_right (by decide) hk)
  have res (r : ℕ) : 2^r % 3 ≠ 0 := by
    induction r with
    | zero => decide
    | succ r ih =>
      rw [pow_succ,Nat.mul_mod]
      omega
  rcases lift_nonthree apart back wire edge large (res k) cy with h|h
  · exact ⟨k+1,by omega,by rw [pow_succ,Nat.mul_comm]; exact h⟩
  · exact ⟨k+2,by omega,by rw [pow_add,Nat.mul_comm]; exact h⟩

/-- The restriction is sharp for this choice of two target lengths.
One diagonal turn obstructs both when the ring size is a multiple
of three. This does not rule out other dyadic lengths. -/
lemma scale_lengths_iff (n : ℕ) (pos : 0 < n) :
    (∀ b : ℕ, b ≤ n → ∃ x y : ℕ, x+b ≤ n ∧ y ≤ b ∧
      (2*n+b+3*x+y = 2*n ∨ 2*n+b+3*x+y = 4*n)) ↔ n%3 ≠ 0 := by
  constructor
  · intro all
    obtain ⟨x,y,_,hy,h⟩ := all 1 pos
    omega
  · exact fun res b hb => scale_lengths n b hb res

/- In a subcubic graph there is at most one external edge at each
pentagon vertex. Thus the matching can be read off the graph. -/
include apart in
lemma external_unique [Fintype V] [DecidableRel G.Adj]
    (sub : ∀ v, G.degree v ≤ 3)
    (p q r : I × Fin 5) (hq : q.1 ≠ p.1) (hr : r.1 ≠ p.1)
    (aq : G.Adj (c p.1 p.2) (c q.1 q.2))
    (ar : G.Adj (c p.1 p.2) (c r.1 r.2)) : q = r := by
  classical
  let x := c p.1 p.2
  let a := c p.1 (p.2+1)
  let b := c p.1 (p.2+4)
  let z := c q.1 q.2
  have va : G.Adj x a := (c p.1).toHom.map_adj
    ((show ∀ i : Fin 5, (cycleGraph 5).Adj i (i+1) by decide) p.2)
  have vb : G.Adj x b := (c p.1).toHom.map_adj
    ((show ∀ i : Fin 5, (cycleGraph 5).Adj i (i+4) by decide) p.2)
  have ab : a ≠ b := (c p.1).injective.ne ((show ∀ i : Fin 5, i+1 ≠ i+4 by decide) p.2)
  have qout := Set.disjoint_left.mp (apart _ _ hq) (show z ∈ Set.range (c q.1) from ⟨_,rfl⟩)
  have az : a ≠ z := fun e => qout ⟨_,e⟩
  have bz : b ≠ z := fun e => qout ⟨_,e⟩
  have all : ({a,b,z} : Finset V) = G.neighborFinset x := by
    apply eq_of_subset_of_card_le
    · intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl|rfl <;> apply (G.mem_neighborFinset ..).mpr <;> assumption
    · rw [G.card_neighborFinset_eq_degree]
      simpa [ab,az,bz] using sub x
  have hm : c r.1 r.2 ∈ ({a,b,z} : Finset V) := all ▸ (G.mem_neighborFinset ..).mpr ar
  simp only [mem_insert,mem_singleton] at hm
  have rout := Set.disjoint_left.mp (apart _ _ hr)
    (show c r.1 r.2 ∈ Set.range (c r.1) from ⟨_,rfl⟩)
  rcases hm with ha|hb|e
  · exact (rout ⟨_,ha.symm⟩).elim
  · exact (rout ⟨_,hb.symm⟩).elim
  have same : q.1 = r.1 := by
    by_contra ne
    exact Set.disjoint_left.mp (apart _ _ ne) (show z ∈ Set.range (c q.1) from ⟨_,rfl⟩) ⟨_,e⟩
  refine Prod.ext same ((c r.1).injective ?_)
  unfold z at e
  rwa [same,eq_comm] at e

/-- Extract the matching between packed pentagons, fixing unused ports. -/
lemma read_matching [Fintype V] [DecidableRel G.Adj]
    (sub : ∀ v, G.degree v ≤ 3)
    (c : I → (cycleGraph 5).Copy G)
    (disj : ∀ i j, i ≠ j → Disjoint (Set.range (c i)) (Set.range (c j))) :
    ∃ L : I × Fin 5 → I × Fin 5, Involutive L ∧
      (∀ x, (L x).1 ≠ x.1 → G.Adj (c (L x).1 (L x).2) (c x.1 x.2)) ∧
      (∀ x y : I × Fin 5, y.1 ≠ x.1 ∧ G.Adj (c x.1 x.2) (c y.1 y.2) → L x = y) := by
  classical
  let R (x y : I × Fin 5) := y.1 ≠ x.1 ∧ G.Adj (c x.1 x.2) (c y.1 y.2)
  let L (x : I × Fin 5) := if h : ∃ y, R x y then h.choose else x
  have eq (x y : I × Fin 5) (h : R x y) : L x = y := by
    have ex : ∃ y, R x y := ⟨y,h⟩
    rw [show L x = ex.choose by exact dif_pos ex]
    exact external_unique disj sub _ _ _ ex.choose_spec.1 h.1 ex.choose_spec.2 h.2
  have rev : Involutive L := by
    intro x
    by_cases h : ∃ y, R x y
    · rw [show L x = h.choose by exact dif_pos h]
      exact eq _ _ ⟨h.choose_spec.1.symm,h.choose_spec.2.symm⟩
    · simp only [L,dif_neg h]
  have edges (x : I × Fin 5) (h : (L x).1 ≠ x.1) :
      G.Adj (c (L x).1 (L x).2) (c x.1 x.2) := by
    by_cases ex : ∃ y, R x y
    · rw [eq x _ ex.choose_spec]
      exact ex.choose_spec.2.symm
    · exact (h (congrArg Prod.fst (show L x = x by exact dif_neg ex))).elim
  exact ⟨L,rev,edges,eq⟩

include apart in
lemma packed_size [Fintype I] [Fintype V] : Fintype.card I * 5 ≤ Fintype.card V := by
  let f (p : I × Fin 5) := c p.1 p.2
  have inj : Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    change c i a = c j b at h
    by_cases eq : i=j
    · subst j
      rw [(c i).injective h]
    · exact (Set.disjoint_left.mp (apart i j eq) ⟨a,rfl⟩ ⟨b,h.symm⟩).elim
  simpa using Fintype.card_le_of_injective f inj

include no in
lemma no_square (a x b y : V) (ax : G.Adj a x) (xb : G.Adj x b)
    (by' : G.Adj b y) (ya : G.Adj y a) : a=b ∨ x=y := by
  by_contra h
  obtain ⟨ab,xy⟩ := not_or.mp h
  apply no
  refine ⟨2,le_rfl,cycle_of_ring G [a,x,b,y] (by simp) ?_ ?_ ?_⟩
  · simp [ax.ne,ab,ya.ne.symm,xb.ne,xy,by'.ne]
  · simp [List.isChain_cons_cons,ax,xb,by']
  · intro
    exact ya

/- In a subcubic graph, all the inter-block edges can be used at
once. In the absence of a dyadic cycle they count distinct neighbors. -/
include apart no in
set_option maxHeartbeats 320000 in
lemma compress [Fintype V] [DecidableRel G.Adj] [Fintype I]
    (sub : ∀ v, G.degree v ≤ 3) :
    ∃ Q : SimpleGraph I,
      (∀ i j, Q.Adj i j ↔ i ≠ j ∧ ∃ a b, G.Adj (c i a) (c j b)) ∧
      (∀ i, Q.degree i =
        #{a : Fin 5 | ∃ j, j ≠ i ∧ ∃ b, G.Adj (c i a) (c j b)}) ∧
      ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ Q := by
  classical
  obtain ⟨L,rev,links,read⟩ := read_matching sub c apart
  let Q : SimpleGraph I := {
    Adj := fun i j => i ≠ j ∧ ∃ a b, G.Adj (c i a) (c j b)
    symm := ⟨by
      rintro i j ⟨ne,a,b,e⟩
      exact ⟨ne.symm,b,a,e.symm⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  let : DecidableRel Q.Adj := fun _ _ => Classical.propDecidable _
  refine ⟨Q,fun _ _ => Iff.rfl,?_,?_⟩
  · intro i
    rw [← Q.card_neighborFinset_eq_degree]
    symm
    have live (a : Fin 5) (h : a ∈ (univ.filter fun a : Fin 5 => ∃ j, j ≠ i ∧ ∃ b, G.Adj (c i a) (c j b))) :
        (L (i,a)).1 ≠ i := by
      obtain ⟨j,ne,b,e⟩ := (mem_filter.mp h).2
      rw [read (i,a) (j,b) ⟨ne,e⟩]
      exact ne
    refine card_bij (fun a _ => (L (i,a)).1) ?_ ?_ ?_
    · intro a ha
      exact (Q.mem_neighborFinset ..).mpr ⟨(live a ha).symm,a,_,(links (i,a) (live a ha)).symm⟩
    · intro a ha b _ eq
      exact congrArg Prod.snd (one_link apart rev links no (i,a) (i,b) rfl (live a ha) eq)
    · intro j hj
      obtain ⟨ne,a,b,e⟩ := (Q.mem_neighborFinset ..).mp hj
      exact ⟨a,mem_filter.mpr ⟨mem_univ _,j,ne.symm,b,e⟩,
        congrArg Prod.fst (read (i,a) (j,b) ⟨ne.symm,e⟩)⟩
  · intro cy
    refine no (lift_dyadic apart rev links ?_ cy)
    rintro i j ⟨ne,a,b,e⟩
    exact ⟨(i,a),rfl,congrArg Prod.fst (read (i,a) (j,b) ⟨ne.symm,e⟩)⟩

/- For minimum order among ALL counterexamples of minimum degree
three the mixed exception disappears. This variant even allows high
ambient degrees, using any chosen matching on the packed vertices. -/
include apart back wire no in
theorem minimal_peel [Fintype V] [Fintype I] [Nonempty I]
    (smaller : ∀ (J : Type) [Fintype J] [Nonempty J], Fintype.card J < Fintype.card V →
      ∀ Q : SimpleGraph J, (∀ i, 3 ≤ Q.degree i) →
        ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ Q) :
    ∃ i, #{a : Fin 5 | (M (i,a)).1 ≠ i} ≤ 2 := by
  let Q : SimpleGraph I := {
    Adj := fun i j => i ≠ j ∧ ∃ a, (M (i,a)).1 = j
    symm := ⟨by
      rintro i j ⟨ne,a,rfl⟩
      exact ⟨ne.symm,(M (i,a)).2,congrArg Prod.fst (back (i,a))⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  let : DecidableRel Q.Adj := fun _ _ => Classical.propDecidable _
  have bound := packed_size apart
  have pos := Fintype.card_pos (α:=I)
  by_contra fail
  apply no
  refine lift_dyadic apart back wire ?_ (smaller I (by omega) Q ?_)
  · rintro i j ⟨_,a,e⟩
    exact ⟨(i,a),rfl,e⟩
  · intro i
    have many : 3 ≤ #{a : Fin 5 | (M (i,a)).1 ≠ i} :=
      Nat.lt_of_not_ge (fun e => fail ⟨i,e⟩)
    rw [← Q.card_neighborFinset_eq_degree]
    refine many.trans (card_le_card_of_injOn (fun a => (M (i,a)).1) ?_ ?_)
    · intro a ha
      exact (Q.mem_neighborFinset ..).mpr ⟨(mem_filter.mp ha).2.symm,a,rfl⟩
    · intro a ha b _ eq
      exact congrArg Prod.snd (one_link apart back wire no (i,a) (i,b) rfl (mem_filter.mp ha).2 eq)

/- If deleting any single block destroys minimum degree three, every
block touches a degree-three block. This only uses the quotient. -/
lemma tight_neighbor {m : ℕ} (Q : SimpleGraph (Fin m)) (low : ∀ i, 3 ≤ Q.degree i)
    (drop : ∀ (n : ℕ), 0 < n → n < m → ∀ f : Fin n → Fin m, Injective f →
      ∃ i, #{j | Q.Adj (f i) (f j)} ≤ 2) (v : Fin m) :
    ∃ w, Q.Adj v w ∧ Q.degree w = 3 := by
  cases m with
  | zero => exact Fin.elim0 v
  | succ n =>
    have hn : 0 < n := by
      have a := low v
      rw [← Q.card_neighborFinset_eq_degree] at a
      have b := card_le_univ (Q.neighborFinset v)
      rw [Fintype.card_fin] at b
      omega
    obtain ⟨i,hi⟩ := drop n hn (by omega) v.succAbove Fin.succAbove_right_injective
    let w := v.succAbove i
    let T := (univ.filter fun j => Q.Adj w (v.succAbove j)).image v.succAbove
    have size : T.card ≤ 2 := card_image_le.trans hi
    have other (j) (hj : j ∈ Q.neighborFinset w) (ne : j ≠ v) : j ∈ T := by
      obtain ⟨z,rfl⟩ := Fin.exists_succAbove_eq ne
      exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,(Q.mem_neighborFinset ..).mp hj⟩,rfl⟩
    have a := low w
    rw [← Q.card_neighborFinset_eq_degree] at a
    refine ⟨w,?_,?_⟩
    · by_contra e
      have h : Q.neighborFinset w ⊆ T := by
        intro j hj
        exact other j hj (fun eq => e (eq ▸ ((Q.mem_neighborFinset ..).mp hj).symm))
      have := card_le_card h
      omega
    · rw [← Q.card_neighborFinset_eq_degree]
      have h : Q.neighborFinset w ⊆ insert v T := by
        intro j hj
        exact mem_insert.mpr (or_iff_not_imp_left.mpr (other j hj))
      have := (card_le_card h).trans (card_insert_le v T)
      omega

/- A smallest packing with at least three linked ports per block
has a quotient in which every vertex has a neighbor of degree three. -/
include no in
lemma tight_packing [Fintype V] [DecidableRel G.Adj]
    (sub : ∀ v, G.degree v ≤ 3) {m : ℕ} (c : Fin m → (cycleGraph 5).Copy G)
    (disj : ∀ i j, i ≠ j → Disjoint (Set.range (c i)) (Set.range (c j)))
    (Q : SimpleGraph (Fin m))
    (edges : ∀ i j, Q.Adj i j → ∃ a b, G.Adj (c i a) (c j b))
    (low : ∀ i, 3 ≤ Q.degree i)
    (tiny : ∀ t : ℕ, 0 < t → t < m → ∀ d : Fin t → (cycleGraph 5).Copy G,
      (∀ i j, i ≠ j → Disjoint (Set.range (d i)) (Set.range (d j))) →
      ∃ i, #{a : Fin 5 | ∃ j, j ≠ i ∧ ∃ b, G.Adj (d i a) (d j b)} ≤ 2) :
    ∀ v, ∃ w, Q.Adj v w ∧ Q.degree w = 3 := by
  apply tight_neighbor Q low
  intro n hn bound f inj
  let d := fun i => c (f i)
  have sep : ∀ i j, i ≠ j → Disjoint (Set.range (d i)) (Set.range (d j)) :=
    fun i j ne => disj _ _ (inj.ne ne)
  obtain ⟨i,hi⟩ := tiny n hn bound d sep
  obtain ⟨R,adj,deg,_⟩ := compress sep no sub
  have ss : (univ.filter fun j => Q.Adj (f i) (f j)) ⊆ R.neighborFinset i := by
    intro j hj
    have h := (mem_filter.mp hj).2
    exact (R.mem_neighborFinset ..).mpr ((adj ..).mpr ⟨fun eq => h.ne (congrArg f eq),edges _ _ h⟩)
  refine ⟨i,(card_le_card ss).trans ?_⟩
  rw [R.card_neighborFinset_eq_degree,deg]
  convert hi using 3
  rfl

/- Minimize the edge set after the vertices. The deletion estimate
is the existing lemma from the ancestor reduction. -/
lemma thin_edges {m : ℕ} [Nonempty (Fin m)] (Q : SimpleGraph (Fin m))
    (low : ∀ i, 3 ≤ Q.degree i) :
    ∃ R : SimpleGraph (Fin m), R ≤ Q ∧ (∀ i, 3 ≤ R.degree i) ∧
      ∀ i j, R.Adj i j → R.degree i = 3 ∨ R.degree j = 3 := by
  let A : Set (SimpleGraph (Fin m)) := {R | R ≤ Q ∧ ∀ i, 3 ≤ R.degree i}
  obtain ⟨R,hm⟩ := A.toFinite.exists_minimal ⟨Q,le_rfl,low⟩
  obtain ⟨sub,deg⟩ := hm.prop
  refine ⟨R,sub,deg,?_⟩
  intro i j e
  by_contra fail
  let H := R.deleteEdges {s(i,j)}
  have le : H ≤ R := R.deleteEdges_le _
  have lower : H ∈ A := by
    refine ⟨le.trans sub,?_⟩
    intro x
    have a := deg i
    have b := deg j
    have h := OMA.R_Erdos64_erdos_64_R1.delete_edge_degree R i j
      (R.le_minDegree_of_forall_le_degree 3 deg) (by omega) (by omega) x
    convert h using 2
  have edge : H.Adj i j := hm.2 lower le e
  exact (deleteEdges_adj.mp edge).2 rfl

/- A cubic graph realized on a packing (possibly using only some
links) cannot occur in a smallest cubic counterexample. -/
include no in
lemma exclude_cubic [Fintype V] [DecidableRel G.Adj] (sub : ∀ v, G.degree v ≤ 3)
    (smaller : ∀ m, m < Fintype.card V → 0 < m → ∀ Q : SimpleGraph (Fin m),
      (∀ i, Q.degree i = 3) → ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ Q)
    (m : ℕ) (hm : 0 < m) (c : Fin m → (cycleGraph 5).Copy G)
    (sep : ∀ i j, i ≠ j → Disjoint (Set.range (c i)) (Set.range (c j)))
    (Q : SimpleGraph (Fin m)) (reg : ∀ i, Q.degree i = 3)
    (edges : ∀ i j, Q.Adj i j → ∃ a b, G.Adj (c i a) (c j b)) : False := by
  have bound := packed_size sep
  rw [Fintype.card_fin] at bound
  obtain ⟨L,rev,links,read⟩ := read_matching sub c sep
  refine no (lift_dyadic sep rev links ?_ (smaller m (by omega) hm Q reg))
  intro i j edge
  obtain ⟨a,b,e⟩ := edges i j edge
  exact ⟨(i,a),rfl,congrArg Prod.fst (read (i,a) (j,b) ⟨edge.ne.symm,e⟩)⟩

/-- Every nonempty packing can be peeled down by deleting a block
with at most two linked ports. Gated packings are excluded separately,
as their intermediate blocks can have just two linked ports. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    Nonempty V → (∀ v, G.degree v = 3) →
    (∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y) →
    (∀ (m : ℕ) (c : Fin m → (cycleGraph 5).Copy G) (M : Fin m × Fin 5 → Fin m × Fin 5),
      (∀ i j, i ≠ j → Disjoint (Set.range (c i)) (Set.range (c j))) →
      Involutive M → (∀ u, (M u).1 ≠ u.1 → G.Adj (c (M u).1 (M u).2) (c u.1 u.2)) →
      ∀ (S : Fin m → Prop) (gate : Fin m → Fin 5), (∃ i, S i) →
      ¬ ∀ i, S i → ∀ t, (cycleGraph 5).Adj (gate i) t →
        let p : Fin m × Fin 5 := (i,t)
        (M p).1 ≠ i ∧ ∃ x y : Fin m × Fin 5,
          x.1 = (M p).1 ∧ x ≠ M p ∧ ¬ (cycleGraph 5).Adj (M p).2 x.2 ∧ (M x).1 ≠ x.1 ∧
          y.1 = (M x).1 ∧ (cycleGraph 5).Adj (M x).2 y.2 ∧ (M y).1 ≠ y.1 ∧
          S (M y).1 ∧ (M y).2 = gate (M y).1) →
    (∀ m : ℕ, 0 < m → ∀ c : Fin m → (cycleGraph 5).Copy G,
      (∀ i j, i ≠ j → Disjoint (Set.range (c i)) (Set.range (c j))) →
      ∃ i, #{a : Fin 5 | ∃ j, j ≠ i ∧ ∃ b, G.Adj (c i a) (c j b)} ≤ 2) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

/-- The remaining cubic case admits no cubic graph on a packing.
It has a smallest packing supporting minimum degree three, and on
these blocks there is a mixed graph R of order at most |V|/5 with
degrees 3 through 5, no dyadic cycle, and the two tightness properties. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    Nonempty V → (∀ v, G.degree v = 3) →
    (∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y) →
    (∀ m : ℕ, 0 < m → ∀ c : Fin m → (cycleGraph 5).Copy G,
      (∀ i j, i ≠ j → Disjoint (Set.range (c i)) (Set.range (c j))) →
      ∀ Q : SimpleGraph (Fin m), (∀ i, Q.degree i = 3) →
        (∀ i j, Q.Adj i j → ∃ a b, G.Adj (c i a) (c j b)) → False) →
    (∃ m : ℕ, 0 < m ∧ m*5 ≤ Fintype.card V ∧
      (∀ t : ℕ, 0 < t → t < m → ∀ d : Fin t → (cycleGraph 5).Copy G,
        (∀ i j, i ≠ j → Disjoint (Set.range (d i)) (Set.range (d j))) →
        ∃ i, #{a : Fin 5 | ∃ j, j ≠ i ∧ ∃ b, G.Adj (d i a) (d j b)} ≤ 2) ∧
      ∃ (c : Fin m → (cycleGraph 5).Copy G) (R : SimpleGraph (Fin m)),
        (∀ i j, i ≠ j → Disjoint (Set.range (c i)) (Set.range (c j))) ∧
        (∀ i j, R.Adj i j → ∃ a b, G.Adj (c i a) (c j b)) ∧
        (∀ i, 3 ≤ R.degree i ∧ R.degree i ≤ 5) ∧ (∃ i, 4 ≤ R.degree i) ∧
        (∀ i j, R.Adj i j → R.degree i = 3 ∨ R.degree j = 3) ∧
        (∀ i, ∃ j, R.Adj i j ∧ R.degree j = 3) ∧
        ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ R) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H2_R3.H1 := by
  intro peel mixed
  have solve (n : ℕ) : ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      Fintype.card V = n → Nonempty V → (∀ v, G.degree v = 3) →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V G _ _ order nonempty reg
      by_contra no
      have sub : ∀ v, G.degree v ≤ 3 := fun v => (reg v).le
      have small (m : ℕ) (lt : m < Fintype.card V) (pos : 0 < m) (Q : SimpleGraph (Fin m))
          (d : ∀ i, Q.degree i = 3) : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ Q :=
        ih m (lt.trans_eq order) _ Q (Fintype.card_fin _) ⟨⟨0,pos⟩⟩ d
      have exc := exclude_cubic no sub small
      let dense (m : ℕ) := 0 < m ∧ ∃ c : Fin m → (cycleGraph 5).Copy G,
        (∀ i j, i ≠ j → Disjoint (Set.range (c i)) (Set.range (c j))) ∧
        ∀ i, 3 ≤ #{a : Fin 5 | ∃ j, j ≠ i ∧ ∃ b, G.Adj (c i a) (c j b)}
      have few (m : ℕ) (pos : 0 < m) (h : ¬ dense m) (c : Fin m → (cycleGraph 5).Copy G)
          (sep : ∀ i j, i ≠ j → Disjoint (Set.range (c i)) (Set.range (c j))) :
          ∃ i, #{a : Fin 5 | ∃ j, j ≠ i ∧ ∃ b, G.Adj (c i a) (c j b)} ≤ 2 := by
        by_contra h'
        apply h
        refine ⟨pos,c,sep,fun i => ?_⟩
        exact Nat.lt_of_not_ge (fun e => h' ⟨i,e⟩)
      by_cases ex : ∃ m, dense m
      · let m := Nat.find ex
        obtain ⟨hm,c,sep,live⟩ := (show dense m from Nat.find_spec ex)
        have tiny := fun t ht (lt : t < m) => few t ht (Nat.find_min ex lt)
        have bound := packed_size sep
        rw [Fintype.card_fin] at bound
        let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
        obtain ⟨Q,edges,count,avoid⟩ := compress sep no sub
        have low (i) : 3 ≤ Q.degree i := by
          rw [count]
          convert live i using 3
        obtain ⟨R,le,lo,thin⟩ := thin_edges Q low
        have adj (i j) (h : R.Adj i j) := ((edges i j).mp (le h)).2
        apply no
        refine mixed V G nonempty reg (no_square no) exc
          ⟨m,hm,bound,tiny,c,R,sep,adj,?_,?_,thin,tight_packing no sub c sep R adj lo tiny,?_⟩
        · intro i
          refine ⟨lo i,(degree_le_of_le (v:=i) le).trans ?_⟩
          rw [count]
          exact (card_le_univ _).trans_eq (Fintype.card_fin _)
        · by_contra fail
          apply exc m hm c sep R _ adj
          intro i
          exact le_antisymm (Nat.le_of_not_gt (fun h => fail ⟨i,h⟩)) (lo i)
        · rintro ⟨k,hk,cycle⟩
          exact avoid ⟨k,hk,IsContained.mono_right cycle le⟩
      · apply no
        refine peel V G nonempty reg (no_square no) ?_ (fun m pos => few m pos (fun e => ex ⟨m,e⟩))
        intro m c M sep rev links S gate start forks
        exact no (gated_packing sep rev links forks start)
  intro V G _ _ nonempty reg _
  obtain ⟨k,hk,cy⟩ := solve _ V G rfl nonempty reg
  have big : 2 < 2^k := lt_of_lt_of_le (by decide : 2 < 2^2)
    (Nat.pow_le_pow_right (by decide) hk)
  obtain ⟨v,p,hp,len⟩ := (cycleGraph_isContained_iff big).mp cy
  exact ⟨k,v,p,hk,hp,len⟩

end OMA.R_Erdos64_erdos_64_R1_H2_R3_H1_R2

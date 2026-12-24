import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2

-- Reduction Erdos64.erdos_64.R2.H1.R1.H1.R1.H1.R2.H2.R1 of step Erdos64.erdos_64.R2.H1.R1.H1.R1.H1.R2.H2
-- Credit: @qtyan0721

/-
# Partial pentagon packings and power-of-two cycles

Consider any nonempty packing of vertex-disjoint pentagons. A port is
a vertex of a packed pentagon. A link is an edge to a different packed
pentagon. Call a port good if it has a link and the two cyclic neighbors
of its destination also have links.

* four_good_ports: in ANY finite subcubic graph, four good ports per
  pentagon suffice. The packing need not cover, and at each pentagon
  even an entirely missing link is allowed. The more general routing
  argument partial_matching works with a chosen matching in any graph.
* four_links: with four merely linked ports per pentagon, avoidance of
  dyadic cycles forces either all of 6,9,12,15 or all of
  11,12,14,15,17,18,20,21,23,24 as cycle lengths.
* Thus the uncovered branch reduces to packings that always admit
  deletion of a pentagon having at most three linked ports (H1), and
  graphs with a four-linked packing but no four-good packing, with
  one of the above spectra (H2). Both residual problems remain open.

Use A for a turn between adjacent ports and B for a diagonal turn.
Follow AAB repeatedly. A return to an old block would give a ring.
The possible vertex counts per turn are {2,5} and {3,4} respectively.
The only obstructions to lifting the ring have three or five blocks.
The extra step for incomplete packings is to prefer a safe arrival
at the first A. If its link is blocked, remember the resulting chord.
At the second A even a single exit now works, by splicing the chords
into a four-ring or a six-ring (splice). B always resets to safety.

Background: W. Jiang, Power-of-two cycles in graphs covered by
pentagons, Zenodo 24088400 (2026), and the full-link AAB argument
of @soyo174 in note #2409042. Track and path techniques adapted from
the same contributor's earlier covering proof in PR 263620.
-/
-- uses note #2409042
-- Source: https://github.com/qtyan0721/open-math-agents/blob/baea419fcbe8d789a6726ba85bfedd533d797ced/proofs/Erdos64.erdos_64.R2.H1.R1.H1.R1.H1.R2.H3.lean

namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2_H2_R1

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
      (cycleGraph 5).Adj (M y).2 (M (u (j-1))).2 ∧
      ((∀ a : ℕ, a ≤ 3 → cycleGraph (6+3*a) ⊑ G) ∨
       (∀ a : ℕ, a ≤ 4 → cycleGraph (11+3*a) ⊑ G ∧ cycleGraph (12+3*a) ⊑ G)) := by
  have pos : 0 < j := Nat.pos_of_ne_zero (fun e => out (land.trans (e ▸ home.symm)))
  by_contra bad
  apply close_ring apart back wire j u (fun i => (u i).1) y pos
    (fun i k hi hk => uniq i k (by omega) (by omega))
    (fun i hi => ⟨rfl,step i (by omega)⟩) home land ne
  intro f hf cnt q hq lift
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
  rcases count_returns j (f j+q) s q pos hs ub (by rw [eq _ le_rfl]) with
    ⟨e,h⟩|⟨x,v,k,hx,hv,hk,len⟩
  · apply bad
    refine ⟨h,?_,?_⟩
    · split at hq
      · assumption
      · omega
    · have ej := eq j le_rfl
      rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
      · have count : f 2+q = 0 := by omega
        rw [count] at lift
        exact Or.inl fun a ha => lift a 0 (by omega) le_rfl
      · have count : f 4+q = 1 := by omega
        rw [count] at lift
        right
        intro a ha
        refine ⟨lift a 0 (by omega) (by decide),?_⟩
        rw [show 12+3*a = 2*(4+1)+1+3*a+1 by omega]
        exact lift a 1 (by omega) le_rfl
  · exact no ⟨k,hk,len ▸ lift x v hx hv⟩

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

/- The key extra freedom for partial packings. If at the first A the
other exit returned four steps, at the second A even one exit suffices.
Number blocks backwards from the current one. Links 1--5 and 0--4
give a four-ring. Links 1--5 and 0--2 give the six-ring 0,1,5,4,3,2.
Its turns are A,B,A,A,A,? so there is room to realize length 16. -/
include apart back wire no uniq step run in
lemma splice (phase : s = 0) (large : 5 ≤ n) (z y : I × Fin 5)
    (hz : z.1 = (u 1).1) (fz : (M z).1 = (u 5).1)
    (za : (cycleGraph 5).Adj (u 1).2 z.2)
    (zb : (cycleGraph 5).Adj (M z).2 (M (u 4)).2)
    (hy : y.1 = (u 0).1) (ya : (cycleGraph 5).Adj (u 0).2 y.2)
    (ret : (M y).1 = (u 2).1 ∨ (M y).1 = (u 4).1) : False := by
  subst s
  let p (i : ℕ) := if i = 0 then u 0 else if i = 1 then z else M (u (6-i))
  let w (i : ℕ) := (u (if i ≤ 1 then i else 7-i)).1
  have un (i j : ℕ) (hi : i ≤ 5) (hj : j ≤ 5) (eq : w i = w j) : i = j := by
    unfold w at eq
    have := uniq _ _ (by split <;> omega) (by split <;> omega) eq
    split at this <;> split at this <;> omega
  have links (i : ℕ) (hi : i < 5) : (p i).1 = w i ∧ (M (p i)).1 = w (i+1) := by
    rcases i with _|_|i
    · exact ⟨rfl,step 0 (by omega)⟩
    · exact ⟨hz,fz⟩
    · simp only [p,w,show ¬ i+1+1 = 0 by omega,show ¬ i+1+1 = 1 by omega,
        show ¬ i+1+1 ≤ 1 by omega,show ¬ i+1+1+1 ≤ 1 by omega,if_false,back _]
      rw [step _ (by omega),show 6-(i+1+1)+1 = 7-(i+1+1) by omega,
        show 6-(i+1+1) = 7-(i+1+1+1) by omega]
      exact ⟨rfl,rfl⟩
  have diff : p 0 ≠ y := fun eq => ya.ne (congrArg Prod.snd eq)
  rcases ret with two|four
  · apply forbidden apart back wire no 5 p w y (by decide) un links hy two diff
    intro f hf cnt q hq
    have da := (run 0 (by omega)).mpr (by decide)
    have db := ((run 3 (by omega)).mpr (by decide)).symm
    have dc := ((run 2 (by omega)).mpr (by decide)).symm
    have neq : z.2 ≠ (M (u 0)).2 := by
      intro e
      have ez : z = M (u 0) := Prod.ext (hz.trans (step 0 (by omega)).symm) e
      rw [ez,back _] at fz
      have := uniq _ _ (by omega) large fz
      omega
    have nd : ¬ (cycleGraph 5).Adj z.2 (M (u 0)).2 :=
      (show ∀ i j k : Fin 5, (cycleGraph 5).Adj i j → (cycleGraph 5).Adj i k →
        j ≠ k → ¬ (cycleGraph 5).Adj j k by decide) _ _ _ za da neq
    have h0 := cnt 0 (by decide)
    have h1 := cnt 1 (by decide)
    have h2 := cnt 2 (by decide)
    have h3 := cnt 3 (by decide)
    have h4 := cnt 4 (by decide)
    change f 1 = f 0 + if (cycleGraph 5).Adj (u 0).2 y.2 then 0 else 1 at h0
    change f 2 = f 1 + if (cycleGraph 5).Adj z.2 (M (u 0)).2 then 0 else 1 at h1
    change f 3 = f 2 + if (cycleGraph 5).Adj (M (u 4)).2 (M z).2 then 0 else 1 at h2
    change f 4 = f 3 + if (cycleGraph 5).Adj (M (u 3)).2 (M (M (u 4))).2 then 0 else 1 at h3
    change f 5 = f 4 + if (cycleGraph 5).Adj (M (u 2)).2 (M (M (u 3))).2 then 0 else 1 at h4
    rw [if_pos ya] at h0
    rw [if_neg nd] at h1
    rw [if_pos zb.symm] at h2
    rw [back _,if_pos db] at h3
    rw [back _,if_pos dc] at h4
    apply short_counts
    split at hq <;> omega
  · exact small_ring apart back wire no 3 p w y (by decide)
      (fun i j a b => un i j (by omega) (by omega)) (fun i h => links i (by omega)) hy four diff

variable {P : I × Fin 5 → Prop}
    (safe : ((∀ a : ℕ, a ≤ 3 → cycleGraph (6+3*a) ⊑ G) ∨
       (∀ a : ℕ, a ≤ 4 → cycleGraph (11+3*a) ⊑ G ∧ cycleGraph (12+3*a) ⊑ G)) →
      ∀ x, P x → ∀ y : I × Fin 5, y.1 = x.1 → (cycleGraph 5).Adj x.2 y.2 → (M y).1 ≠ y.1)
    (four : ∀ x y : I × Fin 5, x.1 = y.1 → x ≠ y →
      ((M x).1 ≠ x.1 ∧ P (M x)) ∨ ((M y).1 ≠ y.1 ∧ P (M y)))

/- The preferred exit delivers a safe entry (both its adjacent exits
are linked). There is a second candidate of the same turn type. -/
include four in
lemma choose_pair (x : I × Fin 5) (s : ℕ) :
    ∃ y z : I × Fin 5, y.1 = x.1 ∧ z.1 = x.1 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ((cycleGraph 5).Adj x.2 y.2 ↔ s ≠ 2) ∧ ((cycleGraph 5).Adj x.2 z.2 ↔ s ≠ 2) ∧
      (M y).1 ≠ y.1 ∧ P (M y) := by
  have opts : ∀ i : Fin 5, ∀ b : Bool, ∃ j k : Fin 5, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      ((cycleGraph 5).Adj i j ↔ b = true) ∧ ((cycleGraph 5).Adj i k ↔ b = true) := by decide
  obtain ⟨j,k,hj,hk,ne,t,r⟩ := opts x.2 (decide (s ≠ 2))
  rw [decide_eq_true_eq] at t r
  have a : x ≠ (x.1,j) := fun e => hj (congrArg Prod.snd e)
  have b : x ≠ (x.1,k) := fun e => hk (congrArg Prod.snd e)
  have d : (x.1,j) ≠ (x.1,k) := fun e => ne (congrArg Prod.snd e)
  rcases four (x.1,j) (x.1,k) rfl d with h|h
  · exact ⟨(x.1,j),(x.1,k),rfl,rfl,a,b,d,t,r,h⟩
  · exact ⟨(x.1,k),(x.1,j),rfl,rfl,b,a,d.symm,r,t,h⟩

/- Propagate just one exceptional chord through the two adjacent turns.
The diagonal turn always reaches a new block and resets the invariant. -/
include apart back wire no uniq step hs run safe four in
lemma escape
    (first : s = 1 → P (u 0))
    (second : s = 0 → P (u 0) ∨ (5 ≤ n ∧ ∃ z : I × Fin 5,
      z.1 = (u 1).1 ∧ (M z).1 = (u 5).1 ∧ (cycleGraph 5).Adj (u 1).2 z.2 ∧
        (cycleGraph 5).Adj (M z).2 (M (u 4)).2)) :
    ∃ y : I × Fin 5, y.1 = (u 0).1 ∧ ((cycleGraph 5).Adj (u 0).2 y.2 ↔ s ≠ 2) ∧
      (∀ i, i ≤ n → (M y).1 ≠ (u i).1) ∧
      (s = 2 → P (M y)) ∧
      (s = 1 → P (M y) ∨ (4 ≤ n ∧ ∃ z : I × Fin 5, z.1 = (u 0).1 ∧
        (M z).1 = (u 4).1 ∧ (cycleGraph 5).Adj (u 0).2 z.2 ∧
        (cycleGraph 5).Adj (M z).2 (M (u 3)).2)) := by
  obtain ⟨y,z,hy,hz,ny,nz,ne,ty,tz,out,pref⟩ := choose_pair four (u 0) s
  by_cases fresh : ∀ i, i ≤ n → (M y).1 ≠ (u i).1
  · exact ⟨y,hy,ty,fresh,fun _ => pref,fun _ => Or.inl pref⟩
  push Not at fresh
  obtain ⟨j,hj,a⟩ := fresh
  obtain ⟨bad,cl,cycles⟩ := obstruction apart back wire no uniq step hs run hy ny out ty j hj a
  have aa : s ≠ 2 := by omega
  have valid : P (u 0) := by
    by_cases one : s = 1
    · exact first one
    have zero : s = 0 := by omega
    rcases second zero with h|⟨size,v,at1,at5,adj,far⟩
    · exact h
    · apply False.elim
      apply splice apart back wire no uniq step run zero size v y at1 at5 adj far hy (ty.mpr aa)
      rcases bad with ⟨rfl,_⟩|⟨rfl,_⟩
      · exact Or.inl a
      · exact Or.inr a
  have out' := safe cycles _ valid z hz (tz.mpr aa)
  refine ⟨z,hz,tz,?_,fun he => (aa he).elim,?_⟩
  · intro k hk b
    have other := (obstruction apart back wire no uniq step hs run hz nz out' tz k hk b).1
    exact two_blocked apart back wire no uniq step hy hz ne hj hk a b (by omega) (by omega)
  · intro one
    have ej : j = 4 := by omega
    subst j
    exact Or.inr ⟨hj,y,hy,a,ty.mpr aa,cl⟩

/- A finite partial matching of pentagons suffices. An unlinked port
may be a fixed point of M. The ambient graph can have extra vertices,
extra edges and even unbounded degree. -/
include apart back wire safe four in
theorem partial_matching [Fintype I] [Nonempty I] :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  by_contra no
  have tracks (n : ℕ) : ∃ (s : ℕ) (u : ℕ → I × Fin 5),
      (∀ i j, i ≤ n → j ≤ n → (u i).1 = (u j).1 → i = j) ∧
      (∀ i, i < n → (M (u i)).1 = (u (i+1)).1) ∧ s < 3 ∧
      (∀ i, i < n →
        ((cycleGraph 5).Adj (u (i+1)).2 (M (u i)).2 ↔ (i+1+s)%3 ≠ 2)) ∧
      (s = 1 → P (u 0)) ∧
      (s = 0 → P (u 0) ∨ (5 ≤ n ∧ ∃ z : I × Fin 5,
        z.1 = (u 1).1 ∧ (M z).1 = (u 5).1 ∧ (cycleGraph 5).Adj (u 1).2 z.2 ∧
          (cycleGraph 5).Adj (M z).2 (M (u 4)).2)) := by
    induction n with
    | zero =>
      obtain ⟨a⟩ := ‹Nonempty I›
      exact ⟨2,fun _ => (a,0),by intros; omega,by intros; omega,by decide,
        by intros; omega,by intros; omega,by intros; omega⟩
    | succ n ih =>
      obtain ⟨s,u,uniq,step,hs,run,h1,h2⟩ := ih
      obtain ⟨y,home,ty,fresh,hb,ha⟩ := escape apart back wire no uniq step hs run safe four h1 h2
      let v : ℕ → I × Fin 5 := fun i => Nat.casesOn i (M y) u
      refine ⟨(s+2)%3,v,?_,?_,by omega,?_,?_,?_⟩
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
          rw [back _,ty]
          omega
        · exact (run i (by omega)).trans (by omega)
      · intro h
        exact hb (by omega)
      · intro h
        rcases ha (by omega) with good|⟨hn,z,e,b,r,d⟩
        · exact Or.inl good
        · exact Or.inr ⟨by omega,z,e,b,r,d⟩
  obtain ⟨s,u,unique,_⟩ := tracks (Fintype.card I)
  have inj : Injective (fun i : Fin (Fintype.card I + 1) => (u i.val).1) :=
    fun i j e => Fin.ext (unique _ _ (by omega) (by omega) e)
  simpa using Fintype.card_le_of_injective _ inj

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

/-- In a nonempty packing, call a port good if it has an edge to
another pentagon and both neighbors of the arrival vertex on that
pentagon have links in the packing. Four good ports per pentagon
force a dyadic cycle. Neither connectivity nor coverage is needed. -/
theorem four_good_ports [Fintype V] [DecidableRel G.Adj] [Fintype I] [Nonempty I]
    (sub : ∀ v, G.degree v ≤ 3)
    (c : I → (cycleGraph 5).Copy G)
    (disj : ∀ i j, i ≠ j → Disjoint (Set.range (c i)) (Set.range (c j)))
    (good :
      let live (i : I) (a : Fin 5) := ∃ j, j ≠ i ∧ ∃ b, G.Adj (c i a) (c j b)
      let ready (i : I) (a : Fin 5) := ∃ j, j ≠ i ∧ ∃ b, G.Adj (c i a) (c j b) ∧
        ∀ t, (cycleGraph 5).Adj b t → live j t
      ∀ i a b, a ≠ b → ready i a ∨ ready i b) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  classical
  obtain ⟨L,rev,edges,eq⟩ := read_matching sub c disj
  let A (x : I × Fin 5) := ∀ t, (cycleGraph 5).Adj x.2 t → (L (x.1,t)).1 ≠ x.1
  have valid (x : I × Fin 5) (h : A x) (y : I × Fin 5) (e : y.1 = x.1)
      (k : (cycleGraph 5).Adj x.2 y.2) : (L y).1 ≠ y.1 := by
    have r := h _ k
    rw [← e] at r
    exact r
  apply partial_matching (P := A) disj rev edges (fun _ => valid)
  have lift (x : I × Fin 5) (h : ∃ j, j ≠ x.1 ∧ ∃ b, G.Adj (c x.1 x.2) (c j b) ∧
      ∀ t, (cycleGraph 5).Adj b t → ∃ k, k ≠ j ∧ ∃ d, G.Adj (c j t) (c k d)) :
      (L x).1 ≠ x.1 ∧ A (L x) := by
    obtain ⟨j,hj,b,adj,cont⟩ := h
    rw [eq x (j,b) ⟨hj,adj⟩]
    refine ⟨hj,?_⟩
    intro t ht
    obtain ⟨k,hk,d,edge⟩ := cont _ ht
    rw [eq (j,t) (k,d) ⟨hk,edge⟩]
    exact hk
  rintro ⟨i,a⟩ ⟨j,b⟩ h ne
  change i = j at h
  subst j
  exact (good i a b (fun e => ne (Prod.ext rfl e))).imp (lift (i,a)) (lift (i,b))

/-- With just four linked vertices per pentagon, a graph avoiding
dyadic cycles has one of two whole spectra. Both include 12 and 15. -/
theorem four_links [Fintype V] [DecidableRel G.Adj] [Fintype I] [Nonempty I]
    (sub : ∀ v, G.degree v ≤ 3)
    (c : I → (cycleGraph 5).Copy G)
    (disj : ∀ i j, i ≠ j → Disjoint (Set.range (c i)) (Set.range (c j)))
    (linked :
      let live (i : I) (a : Fin 5) := ∃ j, j ≠ i ∧ ∃ b, G.Adj (c i a) (c j b)
      ∀ i a b, a ≠ b → live i a ∨ live i b)
    (avoid : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G) :
    ((∀ a : ℕ, a ≤ 3 → cycleGraph (6+3*a) ⊑ G) ∨
       (∀ a : ℕ, a ≤ 4 → cycleGraph (11+3*a) ⊑ G ∧ cycleGraph (12+3*a) ⊑ G)) := by
  classical
  obtain ⟨L,rev,edges,eq⟩ := read_matching sub c disj
  by_contra miss
  apply avoid
  apply partial_matching (P := fun _ => True) disj rev edges (fun h => (miss h).elim)
  have out (x : I × Fin 5) (h : ∃ j, j ≠ x.1 ∧ ∃ b, G.Adj (c x.1 x.2) (c j b)) :
      (L x).1 ≠ x.1 ∧ True := by
    obtain ⟨j,hj,b,adj⟩ := h
    rw [eq x (j,b) ⟨hj,adj⟩]
    exact ⟨hj,trivial⟩
  rintro ⟨i,a⟩ ⟨j,b⟩ h ne
  change i = j at h
  subst j
  exact (linked i a b (fun e => ne (Prod.ext rfl e))).imp (out (i,a)) (out (i,b))

/-- Every nonempty packing can be peeled at a pentagon with at most
three vertices linked to the other members. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    cycleGraph 5 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    (∀ c : (cycleGraph 5).Copy G, ∃ w : Fin 5 ↪ Fin n,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i, ¬ G.Adj (w i) (w (i + 1))) ∧
      (∀ i j : Fin 5, G.Adj (w i) (w (i + 2)) → G.Adj (w j) (w (j + 2)) → i = j) ∧
      (∀ u : Fin n, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        (univ.filter (fun i : Fin 5 => G.Adj u (w i))).card ≤ 2)) →
    Even n →
    16 ≤ n →
    (∃ x, ∀ p : (cycleGraph 5).Copy G, x ∉ Set.range p) →
    (∀ (m : ℕ), 0 < m → ∀ c : Fin m → (cycleGraph 5).Copy G,
      (∀ i j, i ≠ j → Disjoint (Set.range (c i)) (Set.range (c j))) →
      let live (i : Fin m) (a : Fin 5) := ∃ j, j ≠ i ∧ ∃ b, G.Adj (c i a) (c j b)
      ∃ i a b, a ≠ b ∧ ¬ live i a ∧ ¬ live i b) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- A packing with four links per member exists. Every nonempty
packing still has a member with two ports that are not good, and
one of two explicit cycle spectra is present. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    cycleGraph 5 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    (∀ c : (cycleGraph 5).Copy G, ∃ w : Fin 5 ↪ Fin n,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i, ¬ G.Adj (w i) (w (i + 1))) ∧
      (∀ i j : Fin 5, G.Adj (w i) (w (i + 2)) → G.Adj (w j) (w (j + 2)) → i = j) ∧
      (∀ u : Fin n, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        (univ.filter (fun i : Fin 5 => G.Adj u (w i))).card ≤ 2)) →
    Even n →
    16 ≤ n →
    (∃ x, ∀ p : (cycleGraph 5).Copy G, x ∉ Set.range p) →
    (∃ m : ℕ, 0 < m ∧ ∃ c : Fin m → (cycleGraph 5).Copy G,
      (∀ i j, i ≠ j → Disjoint (Set.range (c i)) (Set.range (c j))) ∧
      let live (i : Fin m) (a : Fin 5) := ∃ j, j ≠ i ∧ ∃ b, G.Adj (c i a) (c j b)
      ∀ i a b, a ≠ b → live i a ∨ live i b) →
    (∀ (m : ℕ), 0 < m → ∀ c : Fin m → (cycleGraph 5).Copy G,
      (∀ i j, i ≠ j → Disjoint (Set.range (c i)) (Set.range (c j))) →
      let live (i : Fin m) (a : Fin 5) := ∃ j, j ≠ i ∧ ∃ b, G.Adj (c i a) (c j b)
      let ready (i : Fin m) (a : Fin 5) := ∃ j, j ≠ i ∧ ∃ b, G.Adj (c i a) (c j b) ∧
        ∀ t, (cycleGraph 5).Adj b t → live j t
      ∃ i a b, a ≠ b ∧ ¬ ready i a ∧ ¬ ready i b) →
    ((∀ a : ℕ, a ≤ 3 → cycleGraph (6+3*a) ⊑ G) ∨
      (∀ a : ℕ, a ≤ 4 → cycleGraph (11+3*a) ⊑ G ∧ cycleGraph (12+3*a) ⊑ G)) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2.H2 := by
  classical
  intro sparse dense n G _ conn cubic tri pair five eight radius collar even large outside
  have deg : ∀ v, G.degree v ≤ 3 := fun v => (cubic v).le
  by_cases win : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G
  · obtain ⟨k,hk,cy⟩ := win
    have size : 2 < 2^k := lt_of_lt_of_le (by decide : 2 < 2^2)
      (Nat.pow_le_pow_right (by decide) hk)
    obtain ⟨v,p,hp,len⟩ := (cycleGraph_isContained_iff size).mp cy
    exact ⟨k,v,p,hk,hp,len⟩
  by_cases pack : ∃ m : ℕ, 0 < m ∧ ∃ c : Fin m → (cycleGraph 5).Copy G,
      (∀ i j, i ≠ j → Disjoint (Set.range (c i)) (Set.range (c j))) ∧
      let live (i : Fin m) (a : Fin 5) := ∃ j, j ≠ i ∧ ∃ b, G.Adj (c i a) (c j b)
      ∀ i a b, a ≠ b → live i a ∨ live i b
  · apply dense n G conn cubic tri pair five eight radius collar even large outside pack
    · intro m hm c disj
      let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
      by_contra fail
      apply win
      apply four_good_ports deg c disj
      dsimp only
      intro i a b ne
      by_contra h
      exact fail ⟨i,a,b,ne,not_or.mp h⟩
    · obtain ⟨m,hm,c,disj,live⟩ := pack
      let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
      exact four_links deg c disj live win
  · apply sparse n G conn cubic tri pair five eight radius collar even large outside
    intro m hm c disj
    by_contra fail
    apply pack
    refine ⟨m,hm,c,disj,?_⟩
    dsimp only
    intro i a b ne
    by_contra h
    exact fail ⟨i,a,b,ne,not_or.mp h⟩

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2_H2_R1

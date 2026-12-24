import OMAReductions.R_Erdos64_erdos_64_R1_H1_R7

-- Reduction Erdos64.erdos_64.R1.H1.R7.H3.R1 of step Erdos64.erdos_64.R1.H1.R7.H3
-- Credit: @qtyan0721

/-
# Four links suffice for a packing of pentagons

A port is a vertex of a packed pentagon. A link goes to a different
packed pentagon. In a finite subcubic graph, if a nonempty packing
has at least four linked ports per member, the graph has a cycle of
length 2^k for some k ≥ 2 (four_links). No condition is imposed on the
destination. Neither coverage nor connectivity is required. In fact a
chosen partial matching suffices in any ambient graph (partial_matching).

Thus in the remaining case with pentagons (H2), every nonempty packing
can be peeled by deleting a pentagon with at most three linked ports.
H1 is the pentagon-free case. Both residual problems are left open.

Proof guide. Read a track backwards. A turn between adjacent ports
(A) contributes 2 or 5 vertices and a diagonal (B) contributes 3 or 4.
Prefer A unless the previous two turns are A. If the only linked A
exit returns, mark that link as a chord and take a B exit instead.
The choice of B makes the turns at the ends of the shortcut opposite.

* routes, returns: keep distinct blocks even when taking a chord.
  A chord crossing the closing block gives a second route by following
  the track in reverse from its far end.
* long_ring, scan: aim for the largest power T at most the original
  maximum. If it is below the minimum, shorten the route. An A or a
  BAA can be left intact. A tagged BAB or five-turn segment can be
  replaced by two turns with exactly one B, keeping the maximum at
  least T. The original prefix maximum minus twice the current prefix
  minimum pays for the final incomplete segment (pressure, crossing).
* classify, extend_track: only three- and five-block obstructions
  remain. Two different such obstructions at one block would make
  a two- or four-block ring. Hence the track can always be extended.

Background: W. Jiang, Power-of-two cycles in graphs covered by
pentagons (Zenodo 24088400). The full-link AAB strategy comes from
@soyo174 (note #2409042). See also our covering proof in PR 263620.
Ring lifting, short obstructions and matching extraction are adapted
from PR 267599. The tagged shortcut strategy removes its hypothesis
on the neighbors of the destination.
-/
-- uses note #2409042
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/baea419fcbe8d789a6726ba85bfedd533d797ced/proofs/Erdos64.erdos_64.R2.H1.R1.H1.R1.H1.R2.H3.lean
-- Source: https://github.com/qtyan0721/open-math-agents/blob/65c950966845993f33422c45830959482f272bf0/reductions/Erdos64.erdos_64.R2.H1.R1.H1.R1.H1.R2.H2.R1.lean

namespace OMA.R_Erdos64_erdos_64_R1_H1_R7_H3_R1

open SimpleGraph Finset Function
open scoped Classical

section Arithmetic

/- An ordinary ring with at least two diagonal turns realizes an
entire interval. We keep the exclusion of individual lengths as
a parameter so the arithmetic is independent of the graph. -/
variable {bad : ℕ → ℕ → Prop}
    (avoid : ∀ n b, bad n b → ∀ x y k : ℕ, x+b ≤ n → y ≤ b → 2 ≤ k →
      2*n+b+3*x+y ≠ 2^k)

include avoid in
lemma gap {n b k : ℕ} (h : bad n b) (hb : 2 ≤ b) (bn : b ≤ n)
    (hk : 2 ≤ k) (top : 2^k + b ≤ 5*n) : 2^k < 2*n+b := by
  by_contra! bot
  let x := min (n-b) ((2^k-(2*n+b))/3)
  apply avoid n b h x (2^k-(2*n+b)-3*x) k (by unfold x; omega)
    (by unfold x; omega) hk
  unfold x
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos64.erdos_64.R4.H2.R1.H2.R1.H1.lean#L50-L56 (via LTS Wiki)
lemma residues (k : ℕ) : 2^k % 7 = 1 ∨ 2^k % 7 = 2 ∨ 2^k % 7 = 4 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    omega

/- p turns including b diagonals have been kept in the processed
prefix. m turns including g diagonals remain. The original prefix
maximum is twice the new prefix minimum plus e. Either the prefix
has not been shortened, or the first shortcut saved enough to
give e ≥ 3. Modulo seven removes both boundary cases. -/
lemma pressure (p b m g e k : ℕ)
    (credit : p = 3*b+e ∨ (3 ≤ e ∧ (e=3 → p+1=3*b)))
    (lo : 2^k < 2*(p+m)+(b+g))
    (hi : 2*(2*p+b)+e+5*m < 2^k*2+g)
    (small : 3*g ≤ m+6) : p = 3*b+e ∧ m+5+e ≤ 3*g := by
  have mod7 := residues k
  rcases credit with eq|⟨h,h'⟩
  · refine ⟨eq,?_⟩
    by_contra! h
    have edge : 3*g=m+e+3 ∨ 3*g=m+e+4 := by omega
    rcases edge with edge|edge
    · have t : 2^k = (b+g-1)*7 := by omega
      rw [t,Nat.mul_mod_left] at mod7
      omega
    · have t : 2^k = 5 + 7*(b+g-2) := by omega
      rw [t,Nat.add_mul_mod_self_left] at mod7
      omega
  · have eq := h' (by omega)
    have t : 2^k = 6 + 7*(b+g-3) := by omega
    rw [t,Nat.add_mul_mod_self_left] at mod7
    omega

include avoid in
lemma crossing {p b m g e k l d : ℕ}
    (hk : 4 ≤ k) (hs : 2^k = 16 ∨ 32 ≤ 2^k)
    (credit : p = 3*b+e ∨ (3 ≤ e ∧ (e=3 → p+1=3*b)))
    (lo : 2^k < 2*(p+m)+(b+g))
    (hi : 2*(2*p+b)+e+5*m < 2^k*2+g)
    (size : (m=3 ∧ l=4) ∨ (m=4 ∧ l=3)) (bound : g ≤ 3)
    (hd : d ≤ 2) (route : bad (p+l) (b+d)) : False := by
  obtain ⟨a,s⟩ := pressure p b m g e k credit lo hi (by omega)
  by_cases few : b+d < 2
  · have one : b = 1 := by by_contra h; omega
    have zero : d = 0 := by omega
    rcases size with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact avoid _ _ route 5 0 5 (by omega) (by omega) (by decide) (by norm_num; omega)
    · exact avoid _ _ route 1 0 4 (by omega) (by omega) (by decide) (by norm_num; omega)
  rcases size with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have h := gap avoid route (by omega) (by omega) (k:=k+1) (by omega)
      (by rw [pow_succ]; omega)
    rw [pow_succ] at h
    omega
  · have := gap avoid route (by omega) (by omega) (k:=k) (by omega) (by omega)
    omega

/- Replace either a BAB segment or a five-turn segment containing
two or three B's by a two-turn path with one B. The target power,
previously below the minimum, is still below the new maximum.
Hence it has to be below the new minimum as well. -/
include avoid in
lemma shorten {p b m g e k r h : ℕ}
    (hk : 4 ≤ k) (hs : 2^k = 16 ∨ 32 ≤ 2^k) (bp : b ≤ p)
    (credit : p = 3*b+e ∨ (3 ≤ e ∧ (e=3 → p+1=3*b)))
    (lo : 2^k < 2*(p+(m+r))+(b+(g+h)))
    (hi : 2*(2*p+b)+e+5*(m+r) < 2^k*2+(g+h))
    (good : 1 ≤ m) (gm : g ≤ m)
    (piece : (r=3 ∧ h=2) ∨ (r=5 ∧ 2≤h ∧ h≤3))
    (route : bad (p+2+m) (b+1+g)) :
    ∃ v : ℕ, 3 ≤ v ∧ (v=3 → p+2+1=3*(b+1)) ∧
      2^k < 2*(p+2+m)+(b+1+g) ∧
      2*(2*(p+2)+(b+1))+v+5*m < 2^k*2+g := by
  have live : 2 ≤ b+1+g := by
    by_contra! few
    obtain ⟨_,s⟩ := pressure p b (m+r) (g+h) e k credit lo hi (by omega)
    omega
  have top : 2^k+(b+1+g) ≤ 5*(p+2+m) := by
    by_contra! high
    have t : p+m ≤ 2 := by omega
    rcases hs with hs|hs <;> omega
  refine ⟨e+5*r-h-10, by omega, ?_, gap avoid route live (by omega) (by omega) top, by omega⟩
  intro eq
  omega

/- C i p b means that there is a path to the i-th block with p
completed turns, b of them diagonal. g i counts the remaining
diagonals on the original route, including the closing turn. -/
variable {j : ℕ} {d g : ℕ → ℕ} {C : ℕ → ℕ → ℕ → Prop}
    (bit : ∀ i, d i ≤ 1) (tailB : g j ≤ 1)
    (cnt : ∀ i, i < j → g i = d i + g (i+1))
    (bound : ∀ i, i ≤ j → g i ≤ j+1-i)
    (finish : ∀ i p b, i ≤ j → C i p b → bad (p+(j+1-i)) (b+g i))
    (forward : ∀ i p b, i < j → C i p b → C (i+1) (p+1) (b+d i))
    (rule : ∀ i p b, i < j → C i p b → d i = 1 →
      (d (i+1)=0 ∧ d (i+2)=0) ∨
      ∃ r : ℕ, ((r=2 ∧ d (i+1)=0 ∧ d (i+2)=1) ∨
        (r=4 ∧ d (i+1)+d (i+2)+d (i+3)=1)) ∧
        (i+r < j → C (i+r+1) (p+2) (b+1)) ∧
        (r=4 → j=i+2 → d (i+1)=1 → Nonempty {a : ℕ // a ≤ 2 ∧ bad (p+4) (b+a)}) ∧
        (r=4 → j=i+3 → Nonempty {a : ℕ // a ≤ 2 ∧ bad (p+3) (b+a)}))

include avoid bit tailB cnt bound finish forward rule in
set_option maxHeartbeats 900000 in
lemma scan (k : ℕ) (hk : 4 ≤ k) (hs : 2^k = 16 ∨ 32 ≤ 2^k)
    (fuel i p b e : ℕ) (left : j-i ≤ fuel) (hj : i ≤ j) (bp : b ≤ p)
    (walk : C i p b)
    (credit : p = 3*b+e ∨ (3 ≤ e ∧ (e=3 → p+1=3*b)))
    (lo : 2^k < 2*(p+(j+1-i))+(b+g i))
    (hi : 2*(2*p+b)+e+5*(j+1-i) < 2^k*2+g i) : False := by
  induction fuel generalizing i p b e with
  | zero =>
    have eq : i=j := by omega
    subst i
    omega
  | succ fuel ih =>
    have force : j+1-i+5 ≤ 3*g i := by
      by_contra! low
      have := (pressure p b (j+1-i) (g i) e k credit lo hi (by omega)).2
      omega
    have next : i+1 < j := by
      have := bound i hj
      omega
    have f0 := cnt i (by omega)
    have f1 : g (i+1) = d (i+1) + g (i+2) := cnt (i+1) next
    have f2 : i+2<j → g (i+2) = d (i+2) + g (i+3) := cnt (i+2)
    have f3 : i+3<j → g (i+3) = d (i+3) + g (i+4) := cnt (i+3)
    have f4 : i+4<j → g (i+4) = d (i+4) + g (i+5) := cnt (i+4)
    have t2 := bound (i+2) next
    have b0 := bit i
    have b1 := bit (i+1)
    have b2 := bit (i+2)
    have b3 := bit (i+3)
    have b4 := bit (i+4)
    have one := forward _ _ _ (by omega : i<j) walk
    by_cases a : d i = 0
    · exact ih (i+1) (p+1) (b+d i) (e+1) (by omega) (by omega) (by omega)
        one (by omega) (by omega) (by omega)
    have two := forward _ _ _ next one
    rcases rule _ _ _ (by omega) walk (by omega) with aa|⟨r,shape,jump,back2,back3⟩
    · have lt : i+2 < j := by omega
      specialize f2 lt
      have three := forward _ _ _ lt two
      exact ih (i+3) (p+1+1+1) (b+d i+d (i+1)+d (i+2)) e (by omega)
        (by omega) (by omega) three (by omega) (by omega) (by omega)
    by_cases full : i+r < j
    · have route := finish (i+r+1) _ _ full (jump full)
      have piece : ∃ h, g i = g (i+r+1)+h ∧
          ((r+1=3 ∧ h=2) ∨ (r+1=5 ∧ 2≤h ∧ h≤3)) := by
        rcases shape with ⟨rfl,ht⟩|⟨rfl,ht⟩
        · specialize f2 full
          refine ⟨2, ?_, by omega⟩
          change g i = g (i+3)+2
          omega
        · specialize f2 (by omega)
          specialize f3 (by omega)
          specialize f4 full
          refine ⟨2+d (i+4),?_,by omega⟩
          change g i = g (i+5)+(2+d (i+4))
          omega
      obtain ⟨h,eq,good⟩ := piece
      obtain ⟨v,hv,ev,low,high⟩ := shorten avoid (e:=e) (r:=r+1) (h:=h)
        hk hs bp credit (by omega) (by omega) (by omega) (bound (i+r+1) full) good route
      exact ih (i+r+1) (p+2) (b+1) v (by omega) full (by omega) (jump full) (Or.inr ⟨hv,ev⟩) low high
    · have four : r=4 := by omega
      have h : d (i+1)+d (i+2)+d (i+3)=1 := by omega
      by_cases eq : j=i+2
      · obtain ⟨⟨a,ha,path⟩⟩ := back2 four eq (by omega)
        exact crossing avoid (m:=j+1-i) hk hs credit lo hi (by omega) (by omega) ha path
      specialize f2 (by omega)
      have t3 := bound (i+3) (by omega)
      have eq3 : j=i+3 := by
        by_contra! neq
        specialize f3 (by omega)
        have := bound (i+4) (by omega)
        omega
      obtain ⟨⟨a,ha,path⟩⟩ := back3 four eq3
      exact crossing avoid (m:=j+1-i) hk hs credit lo hi (by omega) (by omega) ha path

include avoid bit tailB cnt bound finish forward rule in
lemma long_ring (start : C 0 0 0) (large : 5 ≤ j)
    (mix : ∀ i, i+3 ≤ j → 1 ≤ d i + d (i+1) + d (i+2)) : False := by
  have whole : bad (j+1) (g 0) := by simpa using finish 0 0 0 (by omega) start
  have ub : g 0 ≤ j+1 := by simpa using bound 0 (by omega)
  have one := mix 0 (by omega)
  have c0 : g 0 = d 0 + g 1 := cnt 0 (by omega)
  have c1 : g 1 = d 1 + g 2 := cnt 1 (by omega)
  have c2 : g 2 = d 2 + g 3 := cnt 2 (by omega)
  change 1 ≤ d 0 + d 1 + d 2 at one
  have two : 2 ≤ g 0 := by
    by_contra! few
    by_cases eq : j=5
    · exact avoid _ _ whole 1 0 4 (by omega) (by omega) (by decide) (by norm_num; omega)
    have three : 1 ≤ d 3 + d 4 + d 5 := mix 3 (by omega)
    have c3 : g 3 = d 3 + g 4 := cnt 3 (by omega)
    have c4 : g 4 = d 4 + g 5 := cnt 4 (by omega)
    have c5 : g 5 = d 5 + g 6 := cnt 5 (by omega)
    omega
  obtain ⟨k,lower,upper⟩ := exists_nat_pow_near (by omega : 1 ≤ 5*(j+1)-g 0)
    (by decide : 1 < (2:ℕ))
  rw [pow_succ] at upper
  have high : 4 ≤ k := by
    by_contra! h
    have : (2:ℕ)^k ≤ 2^3 := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at this
    omega
  have wide : 2^k = 16 ∨ 32 ≤ 2^k := by
    by_cases eq : k=4
    · subst k; decide
    · exact Or.inr (Nat.pow_le_pow_right (n:=2) (i:=5) (by decide) (by omega))
  have low := gap avoid whole two ub (k:=k) (by omega) (by omega)
  exact scan avoid bit tailB cnt bound finish forward rule k high wide j 0 0 0 0
    (by omega) (by omega) le_rfl start (Or.inl rfl) (by omega) (by omega)

/- Count the diagonal turns still to come, including the last turn
q, where the closing edge replaces the next link of the track. -/
lemma countdown (d : ℕ → ℕ) (j q : ℕ) (bit : ∀ i, d i ≤ 1) (hq : q ≤ 1) :
    ∃ g : ℕ → ℕ, g j = q ∧ (∀ i, i < j → g i = d i + g (i+1)) ∧
      ∀ i, i ≤ j → g i ≤ j+1-i := by
  let f (i : ℕ) := Nat.rec (motive := fun _ => ℕ) 0 (fun t b => b+d (j-(t+1))) i
  have succ (i : ℕ) : f (i+1) = f i + d (j-(i+1)) := rfl
  have bound (i : ℕ) : f i ≤ i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [succ]
      have := bit (j-(i+1))
      omega
  refine ⟨fun i => q + f (j-i),by simp [f],?_,?_⟩
  · intro i hi
    dsimp only
    have h := succ (j-(i+1))
    rw [show j-(i+1)+1=j-i by omega,show j-(j-i)=i by omega] at h
    omega
  · intro i hi
    dsimp only
    have := bound (j-i)
    omega

/- The two small odd rings are the only possible obstructions.
A triangle has either no B or three B's, a five-ring has one B. -/
lemma short_odd (j b : ℕ) (hj : 0 < j) (lt : j < 5) (hb : b ≤ j+1)
    (avoid : ∀ x y k : ℕ, x+b ≤ j+1 → y ≤ b → 2 ≤ k → 2*(j+1)+b+3*x+y ≠ 2^k) :
    (j=2 ∧ (b=0 ∨ b=3)) ∨ (j=4 ∧ b=1) := by
  by_contra! h
  have table : ∀ x : Fin 5, ∀ a : Fin 6,
      let n := x.val+1
      let c := a.val
      2 ≤ n → c ≤ n → (n=3 → c≠0 ∧ c≠3) → (n=5 → c≠1) →
      ∃ i : Fin 6, ∃ v : Fin 6, ∃ k : Fin 3,
        i.val+c ≤ n ∧ v.val ≤ c ∧ 2*n+c+3*i.val+v.val = 2^(k.val+2) := by decide +kernel
  obtain ⟨i,v,k,hi,hv,eq⟩ := table ⟨j,lt⟩ ⟨b,by omega⟩
    (by dsimp; omega) hb (by dsimp; omega) (by dsimp; omega)
  exact avoid _ _ _ hi hv (by omega) eq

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

end Arithmetic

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

variable {n : ℕ} {u : ℕ → I × Fin 5}
    (uniq : ∀ i j, i ≤ n → j ≤ n → (u i).1 = (u j).1 → i = j)
    (step : ∀ i, i < n → (M (u i)).1 = (u (i+1)).1)

-- A route records the ports pointing towards block zero. The set S
-- bounds the indices already used, excluding the current block.
include apart back wire no uniq in
lemma routes {y : I × Fin 5} {j : ℕ} (home : y.1 = (u 0).1)
    (land : (M y).1 = (u j).1) (pos : 0 < j) (lim : j ≤ n) :
    ∃ R : (ℕ → Prop) → I × Fin 5 → ℕ → ℕ → Prop,
      R (fun t => t < 0) y 0 0 ∧
      (∀ {S T : ℕ → Prop} {z w : I × Fin 5} {p b i : ℕ},
        R S z p b → (∀ t, S t → T t) → ¬ S i → T i → i ≤ n →
        z.1 = (u i).1 → (M w).1 = (u i).1 → (p=0 → M w ≠ z) →
        R T w (p+1) (b + if (cycleGraph 5).Adj (M w).2 z.2 then 0 else 1)) ∧
      (∀ {S : ℕ → Prop} {z : I × Fin 5} {p b : ℕ}, R S z p b →
        ¬ S j → z.1 = (u j).1 →
        let a := b + if (cycleGraph 5).Adj (M y).2 z.2 then 0 else 1
        ∀ x l k : ℕ, x+a ≤ p+1 → l ≤ a → 2 ≤ k → 2*(p+1)+a+3*x+l ≠ 2^k) := by
  let R (S : ℕ → Prop) (z : I × Fin 5) (p b : ℕ) :=
    ∃ v : ℕ → I × Fin 5, v 0 = y ∧ v p = z ∧
      (∀ i, i < p → ∃ t, t ≤ n ∧ S t ∧ (v i).1 = (u t).1) ∧
      (∀ i l, i < p → l < p → (v i).1 = (v l).1 → i=l) ∧
      (∀ i, i < p → (M (v (i+1))).1 = (v i).1) ∧ (0 < p → M (v 1) ≠ y) ∧
      (∀ f : ℕ → ℕ, f 0 = 0 →
        (∀ i, i < p → f (i+1) = f i +
          if (cycleGraph 5).Adj (M (v (i+1))).2 (v i).2 then 0 else 1) → f p = b)
  refine ⟨R,⟨fun _ => y,rfl,rfl,by intros; omega,by intros; omega,by intros; omega,
    by intros; omega,fun _ h _ => h⟩,?_,?_⟩
  · rintro S T z w p b i ⟨v,h0,hp,mem,unique,chain,first,count⟩ sub fresh use hi hz hw diff
    let a (l : ℕ) := if l=p+1 then w else v l
    have old (l : ℕ) (h : l ≤ p) : a l = v l := if_neg (by omega)
    have new : a (p+1) = w := if_pos rfl
    have endp : a p = z := (old p le_rfl).trans hp
    have miss (l : ℕ) (hl : l < p) : (a l).1 ≠ z.1 := by
      rw [old l hl.le,hz]
      obtain ⟨t,ht,st,e⟩ := mem l hl
      intro eq
      exact fresh ((uniq t i ht hi (e.symm.trans eq)) ▸ st)
    refine ⟨a,(old 0 (by omega)).trans h0,new,?_,?_,?_,?_,?_⟩
    · intro l hl
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with h|rfl
      · obtain ⟨t,ht,st,e⟩ := mem l h
        exact ⟨t,ht,sub t st,by rw [old _ h.le,e]⟩
      · exact ⟨i,hi,use,by rw [endp,hz]⟩
    · intro l r hl hr eq
      by_cases le : l=p
      · subst l
        rw [endp] at eq
        by_contra ne
        exact miss r (by omega) eq.symm
      by_cases re : r=p
      · subst r
        rw [endp] at eq
        exact (miss l (by omega) eq).elim
      rw [old _ (by omega),old _ (by omega)] at eq
      exact unique l r (by omega) (by omega) eq
    · intro l hl
      by_cases e : l=p
      · subst l
        rw [new,endp,hw,hz]
      rw [old _ (by omega),old _ (by omega)]
      exact chain l (by omega)
    · intro _
      by_cases e : p=0
      · subst p
        rw [new,← h0,hp]
        exact diff rfl
      rw [old _ (by omega)]
      exact first (by omega)
    · intro f zero add
      have tot := count f zero (by
        intro t ht
        specialize add t (by omega)
        rwa [old _ ht,old _ ht.le] at add)
      rw [add p (by omega),tot,new,endp]
  · rintro S z p b ⟨v,h0,hp,mem,unique,chain,first,count⟩ fresh hz a x l k hx hl hk eq
    have big : 0 < p := by
      by_contra! h
      have same : y=z := h0.symm.trans (by rwa [show p=0 by omega] at hp)
      have := uniq 0 j (by omega) lim (home.symm.trans ((congrArg Prod.fst same).trans hz))
      omega
    have miss (i : ℕ) (hi : i < p) : (v i).1 ≠ (v p).1 := by
      obtain ⟨t,ht,st,e⟩ := mem i hi
      rw [hp,hz,e]
      intro h
      exact fresh ((uniq _ _ ht lim h) ▸ st)
    apply forbidden apart back wire no p (fun i => M (v (i+1))) (fun i => (v i).1) y big
      _ (fun i hi => ⟨chain i hi,congrArg Prod.fst (back _)⟩)
      (congrArg Prod.fst h0.symm) (by rw [hp,hz,land]) (first big)
    · intro f zero add q hq
      have tot := count f zero (by
        rintro (_|i) hi
        · rw [h0]; exact add 0 hi
        · simpa only [back _] using add (i+1) hi)
      rw [back _,Nat.sub_add_cancel big,hp] at hq
      rw [tot,hq]
      exact ⟨x,l,k,hx,hl,hk,eq⟩
    · intro i l hi hl e
      by_cases a : i=p
      · subst i
        by_contra ne
        exact miss l (by omega) e.symm
      by_cases a' : l=p
      · subst l
        exact (miss i (by omega) e).elim
      exact unique _ _ (by omega) (by omega) e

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

section TestReturns

variable {a : ℕ → I × Fin 5} {d : ℕ → ℕ}
    (bit : ∀ i, d i ≤ 1)
    (turn : ∀ i, i < n → d i = if (cycleGraph 5).Adj (u i).2 (a i).2 then 0 else 1)
    (mix : ∀ i, i+3 ≤ n → 1 ≤ d i + d (i+1) + d (i+2))
    (tags : ∀ i, i < n → d i = 1 →
      (d (i+1)=0 ∧ d (i+2)=0) ∨
      ∃ r : ℕ, ((r=2 ∧ d (i+1)=0 ∧ d (i+2)=1) ∨
        (r=4 ∧ d (i+1)+d (i+2)+d (i+3)=1)) ∧
        i+r ≤ n ∧ ∃ z : I × Fin 5, z.1 = (u i).1 ∧ (M z).1 = (u (i+r)).1 ∧
          (cycleGraph 5).Adj (u i).2 z.2 ∧ (cycleGraph 5).Adj (M z).2 (M (u (i+r-1))).2 ∧
          (if (cycleGraph 5).Adj z.2 (a i).2 then 0 else 1) +
          (if (cycleGraph 5).Adj (u (i+r)).2 (M z).2 then 0 else 1) = (1 : ℕ))

/- Read the track from its newest block towards its oldest. A tag
is an unused link z returning two or four steps. On a full shortcut
the two turns at its ends are opposite. If it crosses the closing
block, traverse the intervening links in reverse instead. -/
include apart back wire no uniq step bit turn mix tags in
set_option maxHeartbeats 750000 in
lemma returns (home : (a 0).1 = (u 0).1) (ne : u 0 ≠ a 0)
    (path : ∀ i, a (i+1) = M (u i))
    (j : ℕ) (pos : 0 < j) (lim : j ≤ n) (land : (M (a 0)).1 = (u j).1) :
    (j=2 ∧ ((d 0=0 ∧ d 1=0 ∧ (cycleGraph 5).Adj (M (a 0)).2 (M (u 1)).2) ∨
      (d 0=1 ∧ d 1=1))) ∨
    (j=4 ∧ d 0=0 ∧ d 1+d 2+d 3=1 ∧ (cycleGraph 5).Adj (M (a 0)).2 (M (u 3)).2) := by
  have place (i : ℕ) (hi : i ≤ n) : (a i).1 = (u i).1 := by
    cases i with
    | zero => exact home
    | succ i => rw [path,step _ hi]
  let bad (l b : ℕ) :=
    ∀ x v k : ℕ, x+b ≤ l → v ≤ b → 2 ≤ k → 2*l+b+3*x+v ≠ 2^k
  let q : ℕ := if (cycleGraph 5).Adj (M (a 0)).2 (a j).2 then 0 else 1
  have hq : q ≤ 1 := by unfold q; split <;> decide
  obtain ⟨g,endq,cnt,bound⟩ := countdown d j q bit hq
  obtain ⟨R,start,grow,close⟩ := routes apart back wire no uniq home land pos lim
  let C (i p b : ℕ) := R (fun t => t < i) (a i) p b
  have forward (i p b : ℕ) (hi : i < j) (h : C i p b) : C (i+1) (p+1) (b+d i) := by
    have small : i < n := by omega
    unfold C
    rw [path,turn i small]
    have diff : M (M (u i)) ≠ a i := by
      rw [back _]
      intro eq
      by_cases e : i=0
      · subst i; exact ne eq
      have := congrArg Prod.fst (congrArg M eq)
      obtain _|i := i
      · omega
      rw [path,back _,step _ small] at this
      have := uniq _ _ small (by omega) this
      omega
    have r := grow (T:=fun t => t < i+1) (w:=M (u i)) (i:=i) h
      (by intro t ht; exact Nat.lt_succ_of_lt ht) (lt_irrefl _) (Nat.lt_succ_self _)
      small.le (place _ small.le) (by rw [back _]) (fun _ => diff)
    rwa [back _] at r
  have finish (i p b : ℕ) (hi : i ≤ j) (h : C i p b) :
      bad (p+(j+1-i)) (b+g i) := by
    induction hi using Nat.decreasingInduction generalizing p b with
    | self =>
      rw [show j+1-j=1 by omega,endq]
      exact close h (lt_irrefl _) (place _ lim)
    | of_succ i hi ih =>
      have r := ih _ _ (forward i p b hi h)
      rwa [show p+1+(j+1-(i+1))=p+(j+1-i) by omega,Nat.add_assoc b,← cnt _ hi] at r
  by_cases lt : j < 5
  · have whole : bad (j+1) (g 0) := by simpa using finish 0 0 0 (by omega) start
    have c0 : g 0 = d 0 + g 1 := cnt 0 pos
    have c1 : 1 < j → g 1 = d 1 + g 2 := cnt 1
    have b0 := bit 0
    have b1 := bit 1
    rcases short_odd _ _ pos lt (by simpa using bound 0 (by omega)) whole with
      ⟨rfl,h⟩|⟨rfl,h⟩
    · left
      specialize c1 (by decide)
      unfold q at endq
      rw [path 1] at endq
      split at endq <;> [exact ⟨rfl,Or.inl ⟨by omega,by omega,by assumption⟩⟩;
        exact ⟨rfl,Or.inr ⟨by omega,by omega⟩⟩]
    · have c2 : g 2 = d 2 + g 3 := cnt 2 (by decide)
      have c3 : g 3 = d 3 + g 4 := cnt 3 (by decide)
      have m : 1 ≤ d 1+d 2+d 3 := mix 1 lim
      specialize c1 (by decide)
      unfold q at endq
      rw [path 3] at endq
      split at endq
      · exact Or.inr ⟨rfl,by omega,by omega,by assumption⟩
      · omega
  exfalso
  refine long_ring (bad:=bad) (C:=C) (fun _ _ h => h) bit (endq.le.trans hq) cnt bound
    finish forward ?_ start (by omega) (fun i hi => mix i (by omega))
  intro i p b hi walk diagonal
  rcases tags i (by omega) diagonal with aa|⟨r,shape,hr,z,hz,fz,az,af,pair⟩
  · exact Or.inl aa
  have diff : M (M z) ≠ a i := by
    rw [back _]
    rintro rfl
    rw [turn i (by omega),if_pos az] at diagonal
    contradiction
  have first := grow (T:=fun t => t < i+1) (w:=M z) (i:=i) walk
    (by intro t ht; exact Nat.lt_succ_of_lt ht) (lt_irrefl _) (Nat.lt_succ_self _)
    (by omega) (place _ (by omega)) (by rw [back _,hz]) (fun _ => diff)
  rw [back _] at first
  let x : ℕ := if (cycleGraph 5).Adj z.2 (a i).2 then 0 else 1
  have bx : x ≤ 1 := by unfold x; split <;> decide
  refine Or.inr ⟨r,shape,?_,?_⟩
  · intro full
    have second := grow (T:=fun t => t < i+r+1) (w:=M (u (i+r))) (i:=i+r) first
      (fun t ht => by change t < i+1 at ht; omega)
      (by omega) (Nat.lt_succ_self _) hr fz
      (by rw [back _]) (by intro; omega)
    rw [back _,Nat.add_assoc b,pair] at second
    unfold C
    rwa [path]
  by_cases four : r=4
  · subst r
    rw [show i+4-1=i+3 by omega] at af
    have second := grow (T:=fun t => t < i+1 ∨ t=i+4) (w:=u (i+3)) (i:=i+4) first
      (fun _ h => Or.inl h) (by omega) (Or.inr rfl)
      hr fz (step _ (by omega)) (by intro; omega)
    rw [if_pos af.symm,add_zero] at second
    constructor
    · intro _ eq db
      have h3 : d (i+3)=0 := by omega
      have ha := turn (i+3) (by omega)
      rw [show i+3=i+2+1 by rfl,path (i+2)] at ha
      have adj : (cycleGraph 5).Adj (u (i+3)).2 (M (u (i+2))).2 := by
        split at ha
        · assumption
        · exact (by change d (i+3) = 1 at ha; omega)
      have third := grow (T:=fun t => t < i+1 ∨ t=i+4 ∨ t=i+3) (w:=u (i+2)) (i:=i+3)
        second (by rintro t (h|h); exact Or.inl h; exact Or.inr (Or.inl h))
        (by omega) (Or.inr (Or.inr rfl))
        (by omega) rfl (step _ (by omega)) (by intro; omega)
      rw [if_pos adj.symm,add_zero] at third
      let w : ℕ := if (cycleGraph 5).Adj (M (a 0)).2 (u (i+2)).2 then 0 else 1
      have bw : w ≤ 1 := by unfold w; split <;> decide
      refine ⟨⟨x+w,by omega,?_⟩⟩
      rw [← add_assoc]
      exact close third (by omega) (by rw [eq])
    · intro _ eq
      let w : ℕ := if (cycleGraph 5).Adj (M (a 0)).2 (u (i+3)).2 then 0 else 1
      have bw : w ≤ 1 := by unfold w; split <;> decide
      refine ⟨⟨x+w,by omega,?_⟩⟩
      rw [← add_assoc]
      exact close second (by omega) (by rw [eq])
  · exact ⟨fun h => (four h).elim,fun h => (four h).elim⟩

end TestReturns

variable {d : ℕ → ℕ}
    (bit : ∀ i, d i ≤ 1)
    (turn : ∀ i, 0 < i → i < n →
      d i = if (cycleGraph 5).Adj (u i).2 (M (u (i-1))).2 then 0 else 1)
    (mix : ∀ i, 0 < i → i+3 ≤ n → 1 ≤ d i + d (i+1) + d (i+2))
    (tags : ∀ i, 0 < i → i < n → d i = 1 →
      (d (i+1)=0 ∧ d (i+2)=0) ∨
      ∃ r : ℕ, ((r=2 ∧ d (i+1)=0 ∧ d (i+2)=1) ∨
        (r=4 ∧ d (i+1)+d (i+2)+d (i+3)=1)) ∧
        i+r ≤ n ∧ ∃ z : I × Fin 5, z.1 = (u i).1 ∧ (M z).1 = (u (i+r)).1 ∧
          (cycleGraph 5).Adj (u i).2 z.2 ∧ (cycleGraph 5).Adj (M z).2 (M (u (i+r-1))).2 ∧
          (if (cycleGraph 5).Adj z.2 (M (u (i-1))).2 then 0 else 1) +
          (if (cycleGraph 5).Adj (u (i+r)).2 (M z).2 then 0 else 1) = (1 : ℕ))

include apart back wire no uniq step bit turn mix tags in
lemma classify {y : I × Fin 5} {t : ℕ} (home : y.1 = (u 0).1) (ne : u 0 ≠ y)
    (out : (M y).1 ≠ y.1)
    (type : t = if (cycleGraph 5).Adj (u 0).2 y.2 then 0 else 1)
    (A : t=0 → 1 ≤ d 1 + d 2)
    (B : t=1 → (d 1=0 ∧ d 2=0) ∨
      ∃ r : ℕ, ((r=2 ∧ d 1=0 ∧ d 2=1) ∨ (r=4 ∧ d 1+d 2+d 3=1)) ∧
        r ≤ n ∧ ∃ z : I × Fin 5, z.1 = (u 0).1 ∧ (M z).1 = (u r).1 ∧
          (cycleGraph 5).Adj (u 0).2 z.2 ∧ (cycleGraph 5).Adj (M z).2 (M (u (r-1))).2 ∧
          (if (cycleGraph 5).Adj z.2 y.2 then 0 else 1) +
          (if (cycleGraph 5).Adj (u r).2 (M z).2 then 0 else 1) = (1 : ℕ))
    (j : ℕ) (hj : j ≤ n) (land : (M y).1 = (u j).1) :
    (j=2 ∧ ((t=0 ∧ d 1=0 ∧ (cycleGraph 5).Adj (M y).2 (M (u 1)).2) ∨
      (t=1 ∧ d 1=1))) ∨
    (j=4 ∧ t=0 ∧ d 1+d 2+d 3=1 ∧ (cycleGraph 5).Adj (M y).2 (M (u 3)).2) := by
  let D : ℕ → ℕ := fun i => Nat.casesOn i t (fun s => d (s+1))
  let a : ℕ → I × Fin 5 := fun i => Nat.casesOn i y (fun s => M (u s))
  have pos : 0 < j := Nat.pos_of_ne_zero (fun e => out (land.trans (e ▸ home.symm)))
  refine returns (d:=D) (a:=a) apart back wire no uniq step ?_ ?_ ?_ ?_
    home ne (fun _ => rfl) j pos hj land
  · rintro (_|i)
    · change t ≤ 1
      split at type <;> omega
    · exact bit (i+1)
  · rintro (_|i) hi
    · exact type
    · exact turn (i+1) (by omega) hi
  · rintro (_|i) hi
    · change 1 ≤ t + d 1 + d 2
      omega
    · exact mix (i+1) (by omega) hi
  · rintro (_|i) hi h
    · rcases B h with aa|⟨r,shape,hr,z,hz,fz,az,af,pair⟩
      · exact Or.inl aa
      · right
        refine ⟨r,shape,?_⟩
        rw [zero_add]
        exact ⟨hr,z,hz,fz,az,af,pair⟩
    · exact tags (i+1) (by omega) hi h

variable (four : ∀ x y : I × Fin 5, x.1 = y.1 → x ≠ y →
      (M x).1 ≠ x.1 ∨ (M y).1 ≠ y.1)

include four in
lemma options (x : I × Fin 5) (t : ℕ) (ht : t ≤ 1) :
    ∃ y z : I × Fin 5, y.1 = x.1 ∧ z.1 = x.1 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      (t = if (cycleGraph 5).Adj x.2 y.2 then 0 else 1) ∧
      (t = if (cycleGraph 5).Adj x.2 z.2 then 0 else 1) ∧ (M y).1 ≠ y.1 := by
  have opts : ∀ i : Fin 5, ∀ v : Fin 2, ∃ j k : Fin 5, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (v.val = if (cycleGraph 5).Adj i j then 0 else 1) ∧
      (v.val = if (cycleGraph 5).Adj i k then 0 else 1) := by decide
  obtain ⟨j,k,hj,hk,ne,u,v⟩ := opts x.2 ⟨t,by omega⟩
  have a : x ≠ (x.1,j) := fun e => hj (congrArg Prod.snd e)
  have b : x ≠ (x.1,k) := fun e => hk (congrArg Prod.snd e)
  have d : (x.1,j) ≠ (x.1,k) := fun e => ne (congrArg Prod.snd e)
  rcases four (x.1,j) (x.1,k) rfl d with h|h
  · exact ⟨(x.1,j),(x.1,k),rfl,rfl,a,b,d,u,v,h⟩
  · exact ⟨(x.1,k),(x.1,j),rfl,rfl,b,a,d.symm,v,u,h⟩

/- If the only live A exit is blocked, both B exits are live.
Choose between them to guarantee exactly one diagonal on the
two-block shortcut, whatever turn is seen at its far end. -/
include four in
lemma opposite {x z : I × Fin 5}
    (dead : (M z).1 = z.1) (hz : z.1 = x.1) (adj : (cycleGraph 5).Adj x.2 z.2)
    (a : Fin 5) (ha : (cycleGraph 5).Adj x.2 a) (b : ℕ) (hb : b ≤ 1) :
    ∃ y : I × Fin 5, y.1 = x.1 ∧ x ≠ y ∧ (M y).1 ≠ y.1 ∧
      ¬ (cycleGraph 5).Adj x.2 y.2 ∧
      (if (cycleGraph 5).Adj a y.2 then 0 else 1)+b = 1 := by
  have local5 : ∀ i j : Fin 5, (cycleGraph 5).Adj i j → ∀ v : Fin 2, ∃ k : Fin 5,
      i ≠ k ∧ ¬ (cycleGraph 5).Adj i k ∧
      (if (cycleGraph 5).Adj j k then 0 else 1)+v.val = 1 := by decide
  obtain ⟨k,hk,diag,eq⟩ := local5 _ _ ha ⟨b,by omega⟩
  have ne : z ≠ (x.1,k) := by
    intro h
    rw [h] at adj
    exact diag adj
  exact ⟨(x.1,k),rfl,fun h => hk (congrArg Prod.snd h),
    (four z (x.1,k) hz ne).resolve_left (fun h => h dead),diag,eq⟩

/- Prefer A unless the preceding two turns were A. A forced
deviation is recorded together with its obstructing chord. -/
include apart back wire no uniq step bit turn mix tags four in
lemma extend_track :
    ∃ (y : I × Fin 5) (t : ℕ), y.1 = (u 0).1 ∧
      (t = if (cycleGraph 5).Adj (u 0).2 y.2 then 0 else 1) ∧
      (t=0 → 1 ≤ d 1 + d 2) ∧
      (t=1 → (d 1=0 ∧ d 2=0) ∨
        ∃ r : ℕ, ((r=2 ∧ d 1=0 ∧ d 2=1) ∨ (r=4 ∧ d 1+d 2+d 3=1)) ∧
          r ≤ n ∧ ∃ z : I × Fin 5, z.1 = (u 0).1 ∧ (M z).1 = (u r).1 ∧
            (cycleGraph 5).Adj (u 0).2 z.2 ∧ (cycleGraph 5).Adj (M z).2 (M (u (r-1))).2 ∧
            (if (cycleGraph 5).Adj z.2 y.2 then 0 else 1) +
            (if (cycleGraph 5).Adj (u r).2 (M z).2 then 0 else 1) = (1 : ℕ)) ∧
      ∀ i, i ≤ n → (M y).1 ≠ (u i).1 := by
  by_cases aa : d 1 = 0 ∧ d 2 = 0
  · obtain ⟨y,_,hy,_,ny,_,_,ty,_,out⟩ := options four (u 0) 1 le_rfl
    refine ⟨y,1,hy,ty,by intro; contradiction,fun _ => Or.inl aa,?_⟩
    intro j hj land
    have := classify apart back wire no uniq step bit turn mix tags hy ny out ty
      (by intro; contradiction) (fun _ => Or.inl aa) j hj land
    omega
  have allow : 1 ≤ d 1 + d 2 := by omega
  obtain ⟨z,w,hz,hw,nz,nw,zw,tz,tw,out⟩ := options four (u 0) 0 (by decide)
  by_cases fresh : ∀ i, i ≤ n → (M z).1 ≠ (u i).1
  · exact ⟨z,0,hz,tz,fun _ => allow,by intro; contradiction,fresh⟩
  push Not at fresh
  obtain ⟨r,hr,fz⟩ := fresh
  have ret := classify apart back wire no uniq step bit turn mix tags hz nz out tz
    (fun _ => allow) (by intro; contradiction) r hr fz
  have small : r=2 ∨ r=4 := by omega
  by_cases live : (M w).1 ≠ w.1
  · refine ⟨w,0,hw,tw,fun _ => allow,by intro; contradiction,?_⟩
    intro j hj land
    have h := classify apart back wire no uniq step bit turn mix tags hw nw live tw
      (fun _ => allow) (by intro; contradiction) j hj land
    exact two_blocked apart back wire no uniq step hz hw zw hr hj fz land small (by omega)
  have az : (cycleGraph 5).Adj (u 0).2 z.2 := by split at tz <;> [assumption; contradiction]
  have aw : (cycleGraph 5).Adj (u 0).2 w.2 := by split at tw <;> [assumption; contradiction]
  have af : (cycleGraph 5).Adj (M z).2 (M (u (r-1))).2 := by
    rcases ret with ⟨rfl,⟨_,_,h⟩|h⟩|⟨rfl,_,_,h⟩
    · exact h
    · omega
    · exact h
  have shape : (r=2 ∧ d 1=0 ∧ d 2=1) ∨ (r=4 ∧ d 1+d 2+d 3=1) := by
    have := bit 2
    omega
  obtain ⟨y,hy,ny,link,diag,eq⟩ := opposite four (not_ne_iff.mp live) hw aw z.2 az
    (if (cycleGraph 5).Adj (u r).2 (M z).2 then 0 else 1) (by split <;> decide)
  have ty : 1 = if (cycleGraph 5).Adj (u 0).2 y.2 then 0 else (1:ℕ) := (if_neg diag).symm
  have zy : z ≠ y := by rintro rfl; exact diag az
  refine ⟨y,1,hy,ty,by intro; contradiction,fun _ => Or.inr ⟨r,shape,hr,z,hz,fz,az,af,eq⟩,?_⟩
  intro j hj land
  have h := classify apart back wire no uniq step bit turn mix tags hy ny link ty
    (by intro; contradiction) (fun _ => Or.inr ⟨r,shape,hr,z,hz,fz,az,af,eq⟩) j hj land
  exact two_blocked apart back wire no uniq step hz hy zy hr hj fz land small (by omega)

/- Any finite nonempty family of disjoint pentagons with a partial
matching linking at least four ports per pentagon has a dyadic cycle.
The matching fixes missing ports. No bound on ambient degrees is needed. -/
include apart back wire four in
theorem partial_matching [Fintype I] [Nonempty I] :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  by_contra no
  have tracks (n : ℕ) : ∃ (u : ℕ → I × Fin 5) (d : ℕ → ℕ),
      (∀ i j, i ≤ n → j ≤ n → (u i).1 = (u j).1 → i = j) ∧
      (∀ i, i < n → (M (u i)).1 = (u (i+1)).1) ∧
      (∀ i, d i ≤ 1) ∧
      (∀ i, 0 < i → i < n →
        d i = if (cycleGraph 5).Adj (u i).2 (M (u (i-1))).2 then 0 else 1) ∧
      (∀ i, 0 < i → i+3 ≤ n → 1 ≤ d i + d (i+1) + d (i+2)) ∧
      (∀ i, 0 < i → i < n → d i = 1 →
        (d (i+1)=0 ∧ d (i+2)=0) ∨
        ∃ r : ℕ, ((r=2 ∧ d (i+1)=0 ∧ d (i+2)=1) ∨
          (r=4 ∧ d (i+1)+d (i+2)+d (i+3)=1)) ∧
          i+r ≤ n ∧ ∃ z : I × Fin 5, z.1 = (u i).1 ∧ (M z).1 = (u (i+r)).1 ∧
            (cycleGraph 5).Adj (u i).2 z.2 ∧ (cycleGraph 5).Adj (M z).2 (M (u (i+r-1))).2 ∧
            (if (cycleGraph 5).Adj z.2 (M (u (i-1))).2 then 0 else 1) +
            (if (cycleGraph 5).Adj (u (i+r)).2 (M z).2 then 0 else 1) = (1 : ℕ)) := by
    induction n with
    | zero =>
      obtain ⟨a⟩ := ‹Nonempty I›
      exact ⟨fun _ => (a,0),fun _ => 0,by intros; omega,by intros; omega,fun _ => Nat.zero_le _,
        by intros; omega,by intros; omega,by intros; omega⟩
    | succ n ih =>
      obtain ⟨u,d,uniq,step,bit,turn,mix,tags⟩ := ih
      obtain ⟨y,t,home,ty,A,B,fresh⟩ :=
        extend_track apart back wire no uniq step bit turn mix tags four
      let v : ℕ → I × Fin 5 := fun i => Nat.casesOn i (M y) u
      let D : ℕ → ℕ := fun i => Nat.casesOn i 0
        (fun s => Nat.casesOn s t (fun l => d (l+1)))
      refine ⟨v,D,?_,?_,?_,?_,?_,?_⟩
      · rintro (_|i) (_|j) hi hj eq
        · rfl
        · exact (fresh j (by omega) eq).elim
        · exact (fresh i (by omega) eq.symm).elim
        · exact congrArg Nat.succ (uniq i j (by omega) (by omega) eq)
      · rintro (_|i) hi
        · exact (congrArg Prod.fst (back y)).trans home
        · exact step i (by omega)
      · rintro (_|_|i)
        · exact Nat.zero_le _
        · change t ≤ 1
          split at ty <;> omega
        · exact bit (i+1)
      · rintro (_|_|i) hi hn
        · omega
        · change t = if (cycleGraph 5).Adj (u 0).2 (M (M y)).2 then 0 else 1
          rwa [back _]
        · exact turn (i+1) (by omega) (by omega)
      · rintro (_|_|i) hi hn
        · omega
        · change 1 ≤ t + d 1 + d 2
          omega
        · exact mix (i+1) (by omega) (by omega)
      · rintro (_|_|i) hi hn diagonal
        · omega
        · rcases B diagonal with aa|⟨r,shape,hr,z,hz,fz,az,af,pair⟩
          · exact Or.inl aa
          right
          refine ⟨r,shape,by omega,z,hz,?_⟩
          rw [Nat.one_add,show r.succ-1=(r-1)+1 by omega]
          change (M z).1 = (u r).1 ∧ _ ∧ _ ∧
            (if (cycleGraph 5).Adj z.2 (M (M y)).2 then 0 else 1) +
            (if (cycleGraph 5).Adj (u r).2 (M z).2 then 0 else 1) = (1 : ℕ)
          rw [back _]
          exact ⟨fz,az,af,pair⟩
        · rcases tags (i+1) (by omega) (by omega) diagonal with aa|⟨r,shape,hr,z,hz,fz,az,af,pair⟩
          · exact Or.inl aa
          right
          refine ⟨r,shape,by omega,z,hz,?_⟩
          rw [Nat.succ_add,show (i+1+r).succ-1=(i+1+r-1)+1 by omega]
          exact ⟨fz,az,af,pair⟩
  obtain ⟨u,d,unique,_⟩ := tracks (Fintype.card I)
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

/-- Four linked vertices per pentagon suffice in any nonempty
finite packing in a subcubic graph. Links can land at any port. -/
theorem four_links [Fintype V] [DecidableRel G.Adj] [Fintype I] [Nonempty I]
    (sub : ∀ v, G.degree v ≤ 3)
    (c : I → (cycleGraph 5).Copy G)
    (disj : ∀ i j, i ≠ j → Disjoint (Set.range (c i)) (Set.range (c j)))
    (linked :
      let live (i : I) (a : Fin 5) := ∃ j, j ≠ i ∧ ∃ b, G.Adj (c i a) (c j b)
      ∀ i a b, a ≠ b → live i a ∨ live i b) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  classical
  obtain ⟨L,rev,edges,eq⟩ := read_matching sub c disj
  apply partial_matching disj rev edges
  have out (x : I × Fin 5) (h : ∃ j, j ≠ x.1 ∧ ∃ b, G.Adj (c x.1 x.2) (c j b)) :
      (L x).1 ≠ x.1 := by
    obtain ⟨j,hj,b,adj⟩ := h
    rw [eq x (j,b) ⟨hj,adj⟩]
    exact hj
  rintro ⟨i,a⟩ ⟨j,b⟩ h ne
  change i = j at h
  subst j
  exact (linked i a b (fun e => ne (Prod.ext rfl e))).imp (out (i,a)) (out (i,b))

/-- The pentagon-free case. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    Nonempty V → (∀ v, G.degree v=3) → ¬cycleGraph 4 ⊑ G → ¬cycleGraph 8 ⊑ G →
    ¬cycleGraph 5 ⊑ G →
    ∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ G

/-- The case with pentagons in which every nonempty packing has
a pentagon with two distinct ports unlinked within the packing. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    Nonempty V → (∀ v, G.degree v=3) → ¬cycleGraph 4 ⊑ G → ¬cycleGraph 8 ⊑ G →
    (∃ x : V, ∀ p q : (cycleGraph 5).Copy G,
      x ∈ Set.range p → x ∈ Set.range q → Set.range p = Set.range q) →
    cycleGraph 5 ⊑ G →
    (∀ (m : ℕ), 0 < m → ∀ c : Fin m → (cycleGraph 5).Copy G,
      (∀ i j, i ≠ j → Disjoint (Set.range (c i)) (Set.range (c j))) →
      let live (i : Fin m) (a : Fin 5) := ∃ j, j ≠ i ∧ ∃ b, G.Adj (c i a) (c j b)
      ∃ i a b, a ≠ b ∧ ¬ live i a ∧ ¬ live i b) →
    ∃ k : ℕ, 2≤k ∧ cycleGraph (2^k) ⊑ G

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R7.H3 := by
  intro free peel V G _ _ nonempty cubic no4 no8 witness
  by_cases five : cycleGraph 5 ⊑ G
  · by_contra no
    apply no
    apply peel V G nonempty cubic no4 no8 witness five
    intro m hm c disj
    let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
    by_contra fail
    apply no
    apply four_links (fun v => (cubic v).le) c disj
    dsimp only
    intro i a b ne
    by_contra h
    exact fail ⟨i,a,b,ne,not_or.mp h⟩
  · exact free V G nonempty cubic no4 no8 five

end OMA.R_Erdos64_erdos_64_R1_H1_R7_H3_R1

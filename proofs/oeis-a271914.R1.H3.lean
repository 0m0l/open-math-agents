import OMAReductions.R_oeis_a271914_R1

/-
Three rows of the isosceles-free grid problem.
Coordinates are integers. N is the last column index, so the width is N + 1.
The counting argument matches interior double columns to distinct empty ones.
The equality case is excluded for even N by the first deviation from a single row.
The lower bound is a construction, checked algebraically for arbitrary width.
-/

/- Geometric rules and the free neighbor of a double column. -/
namespace ThreeRows
open Finset OMA.S_oeis_a271914
open scoped Classical

abbrev Board := ℤ → ℤ → Prop

def Safe (P : Board) : Prop :=
  ∀ {x a y b z c : ℤ}, P x a → P y b → P z c →
    (x-y)^2 + (a-b)^2 = (x-z)^2 + (a-c)^2 →
    (y-x)*(c-a) = (z-x)*(b-a)

def blank (P : Board) (x : ℤ) := ¬ P x 0 ∧ ¬ P x 1 ∧ ¬ P x 2
def dbl (P : Board) (x : ℤ) := P x 1 ∧ (P x 0 ∨ P x 2)
def narrow (P : Board) := ∀ x, P x 0 → ¬ P x 2
def outer (a c : ℤ) := (a = 0 ∧ c = 2) ∨ (a = 2 ∧ c = 0)
def near (x y : ℤ) := x = y + 1 ∨ x = y - 1

variable {P : Board} {x y z a b c : ℤ}

lemma mid (h : Safe P) (p : P x a) (q : P y b) (r : P z b)
    (ab : a ≠ b) (e : y+z = 2*x) (ne : y ≠ z) : False := by
  have hz : z = 2*x-y := by omega
  have H := h p q r (by rw [hz]; ring)
  have H' : (y-z)*(b-a) = 0 := by linarith
  exact (mul_ne_zero (sub_ne_zero.mpr ne) (sub_ne_zero.mpr ab.symm)) H'

lemma vert (h : Safe P) (p : P x 1) (q : P y 0) (r : P y 2) : x = y := by
  have H := h p q r (by ring)
  linarith

lemma corner (h : Safe P) (p : P x a) (q : P x b) (r : P y a)
    (e : (x-y)^2 = (a-b)^2) (ne : a ≠ b) : False := by
  have H := h p q r (by rw [e]; ring)
  have xy : y ≠ x := by
    intro he
    rw [he, sub_self, zero_pow (by decide : 2 ≠ 0)] at e
    exact (pow_ne_zero 2 (sub_ne_zero.mpr ne)) e.symm
  apply (mul_ne_zero (sub_ne_zero.mpr xy) (sub_ne_zero.mpr ne.symm))
  rw [← H]; ring

lemma knight (h : Safe P) (o : outer a c) (p : P x a) (q : P y c) (r : P z 1)
    (e : near y x) (f : z = x+2 ∨ z = x-2) : False := by
  rcases o with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases e with rfl|rfl <;>
    rcases f with rfl|rfl <;>
    have H := h p q r (by ring) <;> linarith

lemma neighbor (h : Safe P) (o : outer a c) (p : P x a) (q : P x 1)
    (e : near y x) : ¬ P y a ∧ ¬ P y 1 := by
  have h1 : (x-y)^2 = 1 := by rcases e with rfl|rfl <;> ring
  constructor
  · intro r
    apply corner h p q r
    · rw [h1]; rcases o with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num
    · unfold outer at o; omega
  · intro r
    apply corner h q p r
    · rw [h1]; rcases o with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num
    · unfold outer at o; omega

lemma other (o : outer a c) (p : ¬ P x a) (q : ¬ P x 1) (r : ¬ blank P x) : P x c := by
  rcases o with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> unfold blank at r <;> tauto

lemma dblOuter (d : dbl P x) : ∃ u v, outer u v ∧ P x u := by
  rcases d.2 with t|t
  · exact ⟨0,2,.inl ⟨rfl,rfl⟩,t⟩
  · exact ⟨2,0,.inr ⟨rfl,rfl⟩,t⟩

lemma freeNeighbor (h : Safe P) (d : dbl P x) :
    ∃ y, near y x ∧ blank P y ∧ ¬ dbl P (2*y-x) := by
  obtain ⟨u,v,o,p⟩ := dblOuter d
  have aux : ∀ y, near y x → ¬ blank P y → P y v := by
    intro y e H
    exact other o (neighbor h o p d.1 e).1 (neighbor h o p d.1 e).2 H
  have both : ¬ (dbl P (x-2) ∧ dbl P (x+2)) := by
    intro k
    exact mid h p k.1.1 k.2.1 (by unfold outer at o; omega) (by omega) (by omega)
  have block : ∀ z, dbl P z → (z = x+2 ∨ z = x-2) → ∀ y, near y x → blank P y := by
    intro z dz hz y ey
    by_contra hy
    exact knight h o p (aux y ey hy) dz.1 ey hz
  by_cases l : dbl P (x-2)
  · exact ⟨x+1, .inl rfl, block _ l (.inr rfl) _ (.inl rfl), by
      rw [show 2*(x+1)-x = x+2 by omega]; exact fun t => both ⟨l,t⟩⟩
  by_cases r : dbl P (x+2)
  · exact ⟨x-1, .inr rfl, block _ r (.inl rfl) _ (.inr rfl), by
      rwa [show 2*(x-1)-x = x-2 by omega]⟩
  by_cases b : blank P (x-1)
  · exact ⟨x-1, .inr rfl,b, by rwa [show 2*(x-1)-x = x-2 by omega]⟩
  refine ⟨x+1, .inl rfl, ?_, by rwa [show 2*(x+1)-x = x+2 by omega]⟩
  by_contra t
  exact mid h d.1 (aux _ (.inr rfl) b) (aux _ (.inl rfl) t)
    (by unfold outer at o; omega) (by omega) (by omega)

end ThreeRows

/- Matching, its cardinality bound and its equality conditions. -/
namespace ThreeRows
open Finset
open scoped Classical

noncomputable def flag (p : Prop) : ℤ := if p then 1 else 0
noncomputable def wt (P : Board) (x : ℤ) := flag (P x 0) + flag (P x 1) + flag (P x 2)
noncomputable def total (P : Board) (N : ℤ) := ∑ i ∈ Icc 0 N, wt P i

def Tight (P : Board) (N : ℤ) :=
  dbl P 0 ∧ dbl P N ∧ ∀ q, 0 ≤ q → q ≤ N → blank P q →
    ∃ d, 0 < d ∧ d < N ∧ dbl P d ∧ near q d ∧ ¬ dbl P (2*q-d) ∧ ¬ blank P (2*d-q)

variable {P : Board} {N x : ℤ}

lemma wt_eq (hn : narrow P) (x : ℤ) :
    wt P x = 1 + flag (dbl P x) - flag (blank P x) := by
  have h := hn x
  by_cases a : P x 0 <;> by_cases b : P x 1 <;> by_cases c : P x 2 <;>
    simp [wt, flag, blank, dbl, a,b,c] at *

lemma uniqueD {i j q : ℤ} (hi : near q i) (hj : near q j)
    (ni : ¬ dbl P (2*q-i)) (dj : dbl P j) : i = j := by
  by_contra he
  apply ni
  rwa [show 2*q-i = j by unfold near at *; omega]

lemma sum_one (hn : 0 ≤ N) : (∑ _i ∈ Icc 0 N, (1 : ℤ)) = N+1 := by
  simp [Int.card_Icc]; omega

lemma sum_flag (s : Finset ℤ) (p : ℤ → Prop) [DecidablePred p] :
    (∑ x ∈ s, flag (p x)) = ((s.filter p).card : ℤ) := by
  unfold flag
  refine Eq.trans ?_ (sum_boole (R := ℤ) p s)
  apply sum_congr rfl
  intro i _
  by_cases h : p i <;> simp [h]

lemma sum_single (x : ℤ) (hx : x ∈ Icc 0 N) (a : ℤ) :
    (∑ i ∈ Icc 0 N, if i = x then a else 0) = a := by
  rw [sum_ite_eq' _ x (fun _ => a), if_pos hx]

lemma count (hs : Safe P) (hn : narrow P) (hN : 4 ≤ N) :
    total P N ≤ N+3 ∧ (total P N = N+3 → Tight P N) := by
  let s := Icc 0 N
  let D := s.filter (fun i => 0 < i ∧ i < N ∧ dbl P i)
  let E := s.filter (blank P)
  have Dmem : ∀ i, i ∈ D ↔ 0 < i ∧ i < N ∧ dbl P i := by
    intro i
    simp only [D,s,mem_filter,mem_Icc]
    exact ⟨And.right, fun t => ⟨⟨t.1.le,t.2.1.le⟩,t⟩⟩
  have find : ∀ i : ℤ, ∃ y : ℤ, i ∈ D →
      near y i ∧ blank P y ∧ ¬ dbl P (2*y-i) := by
    intro i
    by_cases h : i ∈ D
    · obtain ⟨y,t⟩ := freeNeighbor hs ((Dmem i).mp h).2.2
      exact ⟨y,fun _ => t⟩
    · exact ⟨0,fun hi => (h hi).elim⟩
  choose f hf using find
  have sub : D.image f ⊆ E := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨l,r,_⟩ := (Dmem i).mp hi
    obtain ⟨e,b,_⟩ := hf i hi
    exact mem_filter.mpr ⟨mem_Icc.mpr (by unfold near at e; omega),b⟩
  have inj : Set.InjOn f ↑D := by
    intro i hi j hj e
    exact uniqueD (hf i hi).1 (e.symm ▸ (hf j hj).1 : near (f i) j)
      (hf i hi).2.2 ((Dmem j).mp hj).2.2
  have hcard := card_le_card sub
  rw [card_image_of_injOn inj] at hcard
  have t : total P N = N+1 + (D.card : ℤ) + flag (dbl P 0) + flag (dbl P N) - E.card := by
    have splitw : ∀ i ∈ s, wt P i =
        1 + flag (0 < i ∧ i < N ∧ dbl P i) +
        (if i = 0 then flag (dbl P 0) else 0) +
        (if i = N then flag (dbl P N) else 0) - flag (blank P i) := by
      intro i hi
      obtain ⟨a,b⟩ := mem_Icc.mp hi
      rw [wt_eq hn]
      by_cases z : i = 0
      · subst i; simp [flag, show (0:ℤ) ≠ N by omega]
      by_cases l : i = N
      · subst i; simp [flag, show N ≠ 0 by omega]
      simp [flag, z,l,show 0 < i by omega,show i < N by omega]
    unfold total
    rw [sum_congr (s₁ := s) rfl splitw, sum_sub_distrib, sum_add_distrib, sum_add_distrib,
      sum_add_distrib, sum_one (by omega : 0 ≤ N),
      sum_single 0 (mem_Icc.mpr (by omega : (0:ℤ) ≤ 0 ∧ 0 ≤ N)),
      sum_single N (mem_Icc.mpr (by omega : (0:ℤ) ≤ N ∧ N ≤ N)),
      sum_flag s (fun i => 0 < i ∧ i < N ∧ dbl P i), sum_flag s (blank P)]
    try rfl
  unfold flag at t
  constructor
  · split_ifs at t <;> omega
  intro he
  have a : dbl P 0 := by by_contra h; rw [if_neg h] at t; split_ifs at t <;> omega
  have b : dbl P N := by by_contra h; rw [if_neg h] at t; split_ifs at t; omega
  rw [if_pos a,if_pos b] at t
  have eq : D.image f = E := eq_of_subset_of_card_le sub (by rw [card_image_of_injOn inj]; omega)
  have cover : ∀ q, 0 ≤ q → q ≤ N → blank P q → ∃ i ∈ D, f i = q := by
    intro q l r bq
    apply mem_image.mp
    rw [eq]
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨l,r⟩,bq⟩
  refine ⟨a,b,?_⟩
  intro q l r bq
  obtain ⟨i, hi, rfl⟩ := cover q l r bq
  obtain ⟨il,ir,di⟩ := (Dmem i).mp hi
  obtain ⟨ei,_,ni⟩ := hf i hi
  refine ⟨i,il,ir,di,ei,ni,?_⟩
  unfold near at ei
  intro hb
  obtain ⟨j,hj,ej⟩ := cover _ (by omega) (by omega) hb
  have ji := uniqueD (hf j hj).1 (show near (f j) i by unfold near; omega) (hf j hj).2.2 di
  subst j
  omega

end ThreeRows

/- Propagation and the empty-column obstruction, in both directions. -/
namespace ThreeRows
open Finset
open scoped Classical

variable {P : Board} {N x y z t a c q : ℤ}

lemma flipO (o : outer a c) : outer c a := by unfold outer at *; omega

lemma noB (hb : ¬ P x 1) : ¬ dbl P x := fun d => hb d.1

lemma advance (h : Safe P) (ht : Tight P N) (o : outer a c)
    (p : P x a) (b : P x 1) (r : P y c) (e : near y x)
    (ez : z = 2*y-x) (et : t = 2*z-y) (l : 0 ≤ z) (u : z ≤ N) :
    P z c ∧ ¬ P t a ∧ ¬ P t 1 := by
  have nb : ¬ P t 1 := fun m => knight h (flipO o) r p m
    (by unfold near at *; omega) (by unfold near at e; omega)
  have na : ¬ P z a := fun m => mid h r p m (by unfold outer at o; omega)
    (by omega) (by unfold near at e; omega)
  have nb' : ¬ P z 1 := fun m => knight h o p r m e (by unfold near at e; omega)
  have non : ¬ blank P z := by
    intro bz
    obtain ⟨d,_,_,dd,ed,_⟩ := ht.2.2 _ l u bz
    have ny := (neighbor h o p b e).2
    rcases (show d = y ∨ d = t by unfold near at *; omega) with rfl|rfl
    · exact ny dd.1
    · exact nb dd.1
  have pc := other o na nb' non
  exact ⟨pc,fun m => knight h (flipO o) pc m b (by unfold near at *; omega)
    (by unfold near at e; omega), nb⟩

lemma gap (h : Safe P) (ht : Tight P N) (o : outer a c)
    (bq : blank P q) (l : 2 ≤ q) (u : q+2 ≤ N)
    (ex : ∀ j, j = q-2 ∨ j = q+2 → ¬ P j a ∧ ¬ P j 1) : False := by
  obtain ⟨d,dl,dr,dd,ed,nd,nr⟩ := ht.2.2 _ (by omega) (by omega) bq
  unfold near at ed
  let i := 2*d-q
  let k := 2*i-d
  let j := 2*q-d
  let w := 2*j-q
  have ei : i = q-2 ∨ i = q+2 := by unfold i; omega
  have ew : w = q-2 ∨ w = q+2 := by unfold w j; omega
  have ci : P i c := other o (ex i ei).1 (ex i ei).2 nr
  have ad : P d a := by
    have nc : ¬ P d c := fun m =>
      (neighbor h (flipO o) m dd.1 (show near i d by unfold near i; omega)).1 ci
    rcases dd.2 with r|r <;> rcases o with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> tauto
  have il : 0 < i := by
    have ne : i ≠ 0 := by intro e; exact (ex i ei).2 (e.symm ▸ ht.1.1)
    omega
  have iu : i < N := by
    have ne : i ≠ N := by intro e; exact (ex i ei).2 (e.symm ▸ ht.2.1.1)
    omega
  have ck := (advance (z := k) (t := 2*k-i) h ht o ad dd.1 ci
    (by unfold near i; omega) rfl rfl (by unfold k; unfold i at *; omega)
    (by unfold k; unfold i at *; omega)).1
  have ncj : ¬ P j c := fun m => mid h dd.1 ck m (by unfold outer at o; omega)
    (by unfold k i j; omega) (by unfold k i j; omega)
  have nbj : ¬ P j 1 := fun m => knight h o ad ci m (by unfold near i; omega)
    (by unfold j; omega)
  have nj : ¬ blank P j := by
    intro bj
    obtain ⟨v,_,_,dv,ev,_⟩ := ht.2.2 j (by unfold j; omega) (by unfold j; omega) bj
    rcases (show v = q ∨ v = w by unfold near at ev; unfold w; omega) with rfl|rfl
    · exact bq.2.1 dv.1
    · exact (ex _ ew).2 dv.1
  have aj := other (flipO o) ncj nbj nj
  have ncw : ¬ P w c := fun m => knight h o aj m dd.1
    (by unfold near w j; omega) (by unfold j; omega)
  have bw : blank P w := by
    have na := (ex _ ew).1
    have nb := (ex _ ew).2
    rcases o with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> unfold blank <;> tauto
  obtain ⟨v,_,_,dv,ev,_⟩ := ht.2.2 w (by omega) (by omega) bw
  have ne : v ≠ j := by intro e; subst v; exact nbj dv.1
  exact mid h aj dd.1 dv.1 (by unfold outer at o; omega)
    (by unfold near at ev; unfold w at ev; unfold j at *; omega)
    (by unfold near at ev; unfold w at ev; unfold j at *; omega)

end ThreeRows

/- The first deviation gives an impossible even empty column. -/
namespace ThreeRows
open Finset
open scoped Classical

variable {P : Board} {N a c : ℤ}

def lone (P : Board) (a c i : ℤ) := ¬ P i a ∧ ¬ P i 1 ∧ P i c

lemma isBlank {i : ℤ} (o : outer a c) (na : ¬ P i a) (nb : ¬ P i 1) (nc : ¬ P i c) :
    blank P i := by
  rcases o with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> unfold blank <;> tauto

lemma start (h : Safe P) (ht : Tight P N) (o : outer a c)
    (a0 : P 0 a) (hN : 4 ≤ N) :
    lone P a c 1 ∧ lone P a c 2 ∧ lone P a c 3 := by
  have n1 := neighbor h o a0 ht.1.1 (show near 1 0 by left; rfl)
  have c1 : P 1 c := by
    apply other o n1.1 n1.2
    intro b
    obtain ⟨d,dl,_,_,ed,nd,_⟩ := ht.2.2 1 (by omega) (by omega) b
    apply nd
    rw [show 2*1-d = 0 by unfold near at ed; omega]; exact ht.1
  obtain ⟨c2,a3,b3⟩ := advance (z := 2) (t := 3) h ht o a0 ht.1.1 c1
    (by unfold near; omega) (by omega) (by omega) (by omega) (by omega)
  have c3 : P 3 c := by
    apply other o a3 b3
    intro b
    obtain ⟨d,_,_,dd,ed,_⟩ := ht.2.2 3 (by omega) (by omega) b
    rcases (show d = 2 ∨ d = 4 by unfold near at ed; omega) with rfl | rfl
    · exact knight h o a0 c1 dd.1 (.inl rfl) (.inl rfl)
    · exact mid h c2 ht.1.1 dd.1 (by unfold outer at o; omega) (by omega) (by omega)
  refine ⟨⟨n1.1,n1.2,c1⟩,⟨?_,?_,c2⟩,a3,b3,c3⟩
  · exact fun r => mid h c1 a0 r (by unfold outer at o; omega) (by omega) (by omega)
  · exact fun r => knight h o a0 c1 r (.inl rfl) (.inl rfl)

lemma oddEnd (h : Safe P) (ht : Tight P N) (hN : 4 ≤ N) (evenN : N % 2 = 0) :
    False := by
  obtain ⟨u,v,o,a0⟩ := dblOuter ht.1
  obtain ⟨s1,s2,s3⟩ := start h ht o a0 hN
  let S := (Icc (1:ℤ) N).filter (fun i => ¬ lone P u v i)
  have ne : S.Nonempty :=
    ⟨N,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,le_rfl⟩,fun L => L.2.1 ht.2.1.1⟩⟩
  let i := S.min' ne
  have im : i ∈ S := min'_mem S ne
  obtain ⟨iI,dev⟩ := mem_filter.mp im
  obtain ⟨il,iu⟩ := mem_Icc.mp iI
  have prev : ∀ j, 0 < j → j < i → lone P u v j := by
    intro j jl ju
    by_contra H
    have t : j ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,H⟩
    have m : i ≤ j := min'_le S j t
    omega
  have i4 : 4 ≤ i := by
    by_contra hi
    apply dev
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with e|e|e
    · rwa [e]
    · rwa [e]
    · rwa [e]
  have avoid : ∀ j : ℤ, i ≤ j → j < 2*i → j%2 = 0 → ¬ P j u ∧ ¬ P j 1 := by
    intro j jl ju je
    have m := (prev (j/2) (by omega) (by omega)).2.2
    constructor
    · exact fun t => mid h m a0 t (by unfold outer at o; omega) (by omega) (by omega)
    · exact fun t => mid h m ht.1.1 t (by unfold outer at o; omega) (by omega) (by omega)
  have pick : ∃ q, i ≤ q ∧ q ≤ i+1 ∧ q ≤ N ∧ q%2 = 0 ∧ blank P q := by
    by_cases e : i%2 = 0
    · obtain ⟨na,nb⟩ := avoid i le_rfl (by omega) e
      exact ⟨i,le_rfl,by omega,iu,e,isBlank o na nb (fun t => dev ⟨na,nb,t⟩)⟩
    obtain ⟨na,nb⟩ := avoid (i+1) (by omega) (by omega) (by omega)
    have ni : ¬ blank P i := by
      intro b
      obtain ⟨d,_,_,dd,ed,_⟩ := ht.2.2 i (by omega) iu b
      rcases (show d = i-1 ∨ d = i+1 by unfold near at ed; omega) with rfl|rfl
      · exact (prev _ (by omega : 0 < i-1) (by omega)).2.1 dd.1
      · exact nb dd.1
    refine ⟨i+1,by omega,le_rfl,by omega,by omega,isBlank o na nb ?_⟩
    intro cv
    have m := (prev (i-1) (by omega) (by omega)).2.2
    have au : ¬ P i u := fun r => mid h r m cv (by unfold outer at o; omega) (by omega) (by omega)
    have bu : ¬ P i 1 := fun r => mid h r m cv (by unfold outer at o; omega) (by omega) (by omega)
    exact dev ⟨au,bu,other o au bu ni⟩
  obtain ⟨q,ql,qr,qn,qe,b⟩ := pick
  have neN : q ≠ N := fun t => b.2.1 (t.symm ▸ ht.2.1.1)
  apply gap h ht o b (by omega) (by omega)
  intro j hj
  rcases hj with rfl|rfl
  · have L := prev (q-2) (by omega) (by omega)
    exact ⟨L.1,L.2.1⟩
  · exact avoid _ (by omega) (by omega) (by omega)

end ThreeRows

/- Columns containing both outer points, then the full upper bound. -/
namespace ThreeRows
open Finset
open scoped Classical

variable {P : Board} {N x y : ℤ}

lemma triple (h : Safe P) (hN : 4 ≤ N) (l : 0 ≤ x) (r : x ≤ N)
    (a : P x 0) (b : P x 1) (c : P x 2) : total P N ≤ N+2 := by
  let j := if x = 0 then x+1 else x-1
  have e : near j x := by unfold j near; split <;> omega
  have hj : j ∈ Icc 0 N := mem_Icc.mpr (by unfold j; split <;> omega)
  have A := neighbor h (show outer 0 2 by left; simp) a b e
  have C := neighbor h (show outer 2 0 by right; simp) c b e
  have bound : ∀ i ∈ Icc 0 N, wt P i ≤ (1 : ℤ) + (if i = x then 2 else 0) -
      (if i = j then 1 else 0) := by
    intro i _
    have ne : j ≠ x := by unfold near at e; omega
    by_cases ex : i = x
    · subst i; simp [wt,flag,a,b,c,ne.symm]
    by_cases ej : i = j
    · subst i; simp [wt,flag,ex,A.1,A.2,C.1]
    have nb : ¬ P i 1 := fun m => ex (vert h m a c)
    have notboth : P i 0 → ¬ P i 2 := fun u v => ex (vert h b u v).symm
    by_cases p : P i 0
    · simp [wt,flag,ex,ej,nb,p,notboth p]
    · by_cases t : P i 2 <;> simp [wt,flag,ex,ej,nb,p,t]
  have H := sum_le_sum bound
  rw [sum_sub_distrib,sum_add_distrib,sum_one (by omega : 0 ≤ N),
      sum_single x (mem_Icc.mpr ⟨l,r⟩),sum_single j hj] at H
  unfold total; omega

lemma twoAway (h : Safe P) (a : P x 0) (c : P x 2) (e : y = x+2 ∨ y = x-2) :
    ¬ P y 0 ∧ ¬ P y 2 := by
  constructor
  · exact fun t => corner h a c t (by rcases e with rfl|rfl <;> ring) (by decide)
  · exact fun t => corner h c a t (by rcases e with rfl|rfl <;> ring) (by decide)

lemma pairBound (h : Safe P) (nb : ∀ i, ¬ P i 1) (x y : ℤ) (e : y = x+2) :
    wt P x + wt P y ≤ 2 := by
  have L := fun u v => twoAway h (x := x) (y := y) u v (.inl e)
  have R := fun u v => twoAway h (x := y) (y := x) u v (.inr (by omega))
  by_cases a : P x 0 <;> by_cases b : P x 2 <;> by_cases c : P y 0 <;> by_cases d : P y 2 <;>
    simp [wt,flag,nb,a,b,c,d] at L R ⊢

lemma inc (P : Board) (x : ℤ) (hx : 0 ≤ x) :
    total P x = total P (x-1) + wt P x := by
  have e : Icc 0 x = insert x (Icc 0 (x-1)) := by
    ext i; simp only [mem_Icc, mem_insert]; omega
  unfold total
  rw [e, sum_insert (by simp),add_comm]

-- A block of four columns is the union of two squares of side two.
lemma outerBound (h : Safe P) (nb : ∀ i, ¬ P i 1) (N : ℤ) (hN : 0 ≤ N) :
    total P N ≤ N+2+N%2 := by
  have lim : ∀ i, wt P i ≤ 2 := by
    intro i
    by_cases a : P i 0 <;> by_cases c : P i 2 <;> simp [wt,flag,a,c,nb]
  by_cases small : N < 4
  · have z : total P 0 = wt P 0 := by simp [total]
    have e1 := inc P 1 (by decide)
    have e2 := inc P 2 (by decide)
    have e3 := inc P 3 (by decide)
    have a := pairBound (P := P) h nb 0 2 rfl
    have b := pairBound (P := P) h nb 1 3 rfl
    have w := lim 0
    have v := lim 1
    norm_num at e1 e2 e3
    interval_cases N <;> omega
  have recB := outerBound h nb (N-4) (by omega)
  have p := pairBound (P := P) h nb (N-3) (N-1) (by omega)
  have q := pairBound (P := P) h nb (N-2) N (by omega)
  have h1 := inc P N (by omega)
  have h2 := inc P (N-1) (by omega)
  have h3 := inc P (N-2) (by omega)
  have h4 := inc P (N-3) (by omega)
  rw [show N-1-1 = N-2 by omega] at h2
  rw [show N-2-1 = N-3 by omega] at h3
  rw [show N-3-1 = N-4 by omega] at h4
  omega
termination_by N.toNat
decreasing_by omega

lemma upper (h : Safe P) (hN : 4 ≤ N) (support : ∀ i a, P i a → 0 ≤ i ∧ i ≤ N) :
    total P N ≤ N+2+N%2 := by
  by_cases H : narrow P
  · obtain ⟨le,eq⟩ := count (P := P) h H hN
    by_cases e : N%2 = 0
    · have strict : total P N ≠ N+3 := fun t => oddEnd h (eq t) hN e
      omega
    -- N is the last index. An even N corresponds to an odd number of columns.
    omega
  unfold narrow at H
  obtain ⟨x,hx⟩ := not_forall.mp H
  obtain ⟨a,c⟩ : P x 0 ∧ P x 2 := by tauto
  obtain ⟨l,r⟩ := support x 0 a
  by_cases b : P x 1
  · have t := triple (P := P) h hN l r a b c
    omega
  have nb : ∀ i, ¬ P i 1 := by
    intro i m
    have E := vert h m a c
    exact b (E ▸ m)
  exact outerBound (P := P) h nb N (by omega)

end ThreeRows

/- Construction and exact size. -/
namespace ThreeRows
open Finset
open scoped Classical

-- For odd widths the second pair is one column beyond the actual board.
def edge (L x : ℤ) := x = 0 ∨ x = L
def low (a : ℤ) := a = 0 ∨ a = 1
def model (L : ℤ) : Board := fun x a =>
  (edge L x ∧ low a) ∨ (0 < x ∧ x < L ∧ a = 2)

variable {L x y z a b c : ℤ}

lemma vsmall (a : ℤ) (b : ℤ) (ha : 0 ≤ a ∧ a ≤ 2) (hb : low b) :
    (a-b)^2 ≤ 4 ∧ 0 ≤ (a-b)^2 := by
  obtain ⟨l,r⟩ := ha
  interval_cases a <;> rcases hb with rfl|rfl <;> norm_num

lemma ends (hL : 5 ≤ L) (ho : L % 2 = 1) (ha : 0 ≤ a ∧ a ≤ 2)
    (hy : edge L y) (hb : low b) (hz : edge L z) (hc : low c)
    (eq : (x-y)^2+(a-b)^2 = (x-z)^2+(a-c)^2) : y = z ∧ b = c := by
  have bound := vsmall a b ha hb
  have bound' := vsmall a c ha hc
  have dist : (x-y)^2-(x-z)^2 ≤ 4 ∧ -4 ≤ (x-y)^2-(x-z)^2 := by omega
  have gap : (x-0)^2-(x-L)^2 > 4 ∨ (x-0)^2-(x-L)^2 < -4 := by
    by_cases k : 2*x > L
    · left
      have t : 1 ≤ 2*x-L := by omega
      nlinarith [mul_le_mul_of_nonneg_left t (by omega : 0 ≤ L)]
    · right
      have t : 1 ≤ L-2*x := by omega
      nlinarith [mul_le_mul_of_nonneg_left t (by omega : 0 ≤ L)]
  have same : y = z := by
    rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;> omega
  refine ⟨same,?_⟩
  subst z
  have v : (a-b)^2 = (a-c)^2 := by omega
  obtain ⟨l,r⟩ := ha
  interval_cases a <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> first | rfl | (exfalso; norm_num at v)

lemma noSquare {d k u : ℤ} (hd : 0 < d) (hu : u = 1 ∨ u = 4) : d^2+u ≠ k^2 := by
  intro eq
  by_cases s : d = 1
  · subst d
    by_cases b : -2 ≤ k ∧ k ≤ 2
    · obtain ⟨l,r⟩ := b
      interval_cases k <;> rcases hu with rfl|rfl <;> norm_num at eq
    rcases (show k ≤ -3 ∨ 3 ≤ k by omega) with t|t <;> rcases hu with rfl|rfl <;> nlinarith
  have lo : d^2 < k^2 := by omega
  have hi : k^2 < (d+1)^2 := by rcases hu with rfl|rfl <;> nlinarith [show 2 ≤ d by omega]
  by_cases b : -d ≤ k ∧ k ≤ d
  · nlinarith [mul_nonneg (by omega : 0 ≤ d-k) (by omega : 0 ≤ d+k)]
  rcases (show k ≤ -(d+1) ∨ d+1 ≤ k by omega) with t|t <;> nlinarith

lemma endMix (hL : 5 ≤ L) (hx : edge L x) (ha : low a)
    (hy : edge L y) (hb : low b) (l : 0 < z) (r : z < L) :
    (x-y)^2+(a-b)^2 ≠ (x-z)^2+(a-2)^2 := by
  have v1 : 0 ≤ (a-b)^2 ∧ (a-b)^2 ≤ 1 := by
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num
  have v2 : 1 ≤ (a-2)^2 ∧ (a-2)^2 ≤ 4 := by
    rcases ha with rfl|rfl <;> norm_num
  have d : 1 ≤ (x-z)^2 ∧ (x-z)^2 ≤ (L-1)^2 := by
    rcases hx with E|E <;> rw [E]
    · constructor <;> nlinarith [show 1 ≤ z by omega,show z ≤ L-1 by omega]
    · constructor <;> nlinarith [show 1 ≤ L-z by omega,show L-z ≤ L-1 by omega]
  have E : (x-y)^2 = 0 ∨ (x-y)^2 = L^2 := by
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp
  intro eq
  rcases E with t|t <;> nlinarith

lemma innerMix (hx : 0 < x) (rx : x < L) (hy : edge L y) (hb : low b) (z : ℤ) :
    (x-y)^2+(2-b)^2 ≠ (x-z)^2+(2-2)^2 := by
  have v : (2-b)^2 = 1 ∨ (2-b)^2 = 4 := by rcases hb with rfl|rfl <;> norm_num
  rw [sub_self (2:ℤ),zero_pow (by decide : 2 ≠ 0),add_zero]
  rcases hy with E|E <;> rw [E]
  · rw [sub_zero]; exact noSquare hx v
  · rw [show (x-L)^2 = (L-x)^2 by ring]; exact noSquare (by omega) v

lemma modelSafe (hL : 5 ≤ L) (ho : L % 2 = 1) : Safe (model L) := by
  intro x a y b z c p q r eq
  rcases q with ⟨hy,hb⟩ | ⟨yl,yr,rfl⟩ <;> rcases r with ⟨hz,hc⟩ | ⟨zl,zr,rfl⟩
  · have ha : 0 ≤ a ∧ a ≤ 2 := by unfold model edge low at p; omega
    obtain ⟨rfl,rfl⟩ := ends hL ho ha hy hb hz hc eq
    rfl
  · rcases p with ⟨hx,ha⟩ | ⟨l,u,rfl⟩
    · exact (endMix hL hx ha hy hb zl zr eq).elim
    · exact (innerMix l u hy hb z eq).elim
  · rcases p with ⟨hx,ha⟩ | ⟨l,u,rfl⟩
    · exact (endMix hL hx ha hz hc yl yr eq.symm).elim
    · exact (innerMix l u hz hc y eq.symm).elim
  · rcases p with ⟨hx,ha⟩ | ⟨l,u,rfl⟩
    · have k : (y-z)*(y+z-2*x) = 0 := by linarith
      have e : y = z := by
        rcases mul_eq_zero.mp k with t|t <;> unfold edge at hx <;> omega
      rw [e]
    · simp

lemma modelCount (N : ℤ) (hN : 4 ≤ N) :
    total (model (N+1-N%2)) N = N+2+N%2 := by
  let L := N+1-N%2
  have F : ∀ i ∈ Icc (0:ℤ) N, wt (model L) i =
      1 + (if i = 0 then (1:ℤ) else 0) + (if i = N then N%2 else 0) := by
    intro i hi
    obtain ⟨l,r⟩ := mem_Icc.mp hi
    by_cases e : i = 0
    · subst i; simp [wt,flag,model,edge,low,show (0:ℤ) ≠ N by omega]
    by_cases j : i = L
    · have k : i = N := by unfold L at j; omega
      have m : N%2 = 1 := by unfold L at j; omega
      simp [wt,flag,model,edge,low,j,show L = N by omega,show N ≠ 0 by omega,m]
    have b : (if i = N then N%2 else 0) = 0 := by unfold L at j; split <;> omega
    rw [b]
    simp [wt,flag,model,edge,low,e,j,show 0 < i by omega,show i < L by unfold L at *; omega]
  unfold total
  rw [sum_congr rfl F,sum_add_distrib,sum_add_distrib,sum_one (by omega : 0 ≤ N),
    sum_single 0 (mem_Icc.mpr (by omega : (0:ℤ) ≤ 0 ∧ 0 ≤ N)),
    sum_single N (mem_Icc.mpr (by omega : (0:ℤ) ≤ N ∧ N ≤ N))]
  omega

end ThreeRows

/- Transport to the upstream Finset maximum and close H3. -/
namespace ThreeRows
open Finset OMA.S_oeis_a271914
open scoped Classical

variable {n : ℕ}
abbrev Point (n : ℕ) := Fin n × Fin 3

def view (S : Finset (Point n)) : Board := fun x a =>
  ∃ p ∈ S, (p.1.val : ℤ) = x ∧ (p.2.val : ℤ) = a

lemma viewAt (S : Finset (Point n)) (p : Point n) :
    view S p.1.val p.2.val ↔ p ∈ S := by
  constructor
  · rintro ⟨q,m,h1,h2⟩
    have e : q = p := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    rwa [← e]
  · exact fun hp => ⟨p,hp,rfl,rfl⟩

lemma viewSafe {S : Finset (Point n)} (g : Good S) : Safe (view S) := by
  rintro x a y b z c ⟨p,hp,rfl,rfl⟩ ⟨q,hq,rfl,rfl⟩ ⟨r,hr,rfl,rfl⟩ eq
  change collinear p q r
  by_contra H
  apply g p hp q hq r hr
  exact ⟨by rintro rfl; apply H; simp [collinear],
    by rintro rfl; apply H; simp [collinear],
    by rintro rfl; apply H; simp [collinear],H,eq⟩

noncomputable def realize (n : ℕ) (P : Board) : Finset (Point n) :=
  univ.filter (fun p : Point n => P p.1.val p.2.val)

lemma realizeGood (P : Board) (g : Safe P) (n : ℕ) : Good (realize n P) := by
  intro p hp q hq r hr bad
  exact bad.2.2.2.1 (g (mem_filter.mp hp).2 (mem_filter.mp hq).2 (mem_filter.mp hr).2
    bad.2.2.2.2)

lemma realizeCount (n : ℕ) (P : Board) :
    ((realize n P).card : ℤ) = total P (n-1 : ℤ) := by
  have step : ((realize n P).card : ℤ) =
      ∑ p : Point n, flag (P p.1.val p.2.val) := by
    unfold realize flag
    rw [sum_boole]
  rw [step, Fintype.sum_prod_type]
  unfold total
  refine sum_bij (fun i _ => (i.val : ℤ)) ?_ ?_ ?_ ?_
  · intro i _
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro i _ j _ e
    exact Fin.ext (by omega)
  · intro j hj
    obtain ⟨l,r⟩ := mem_Icc.mp hj
    exact ⟨⟨j.toNat,by omega⟩,mem_univ _,Int.toNat_of_nonneg l⟩
  · intro i _
    rw [Fin.sum_univ_three]
    rfl

lemma exactT (hn : 4 < n) :
    (T n 3 : ℤ) = ((n : ℤ)-1) + 2 + ((n : ℤ)-1)%2 := by
  let N := (n : ℤ)-1
  have hN : 4 ≤ N := by unfold N; omega
  let L := N+1-N%2
  have hL : 5 ≤ L := by unfold L; omega
  have hodd : L%2 = 1 := by unfold L; omega
  let S := realize n (model L)
  have low : S.card ≤ T n 3 := by
    unfold T
    exact le_sup (f := Finset.card) (b := S)
      (mem_filter.mpr ⟨mem_univ _,realizeGood _ (modelSafe hL hodd) _⟩)
  have sz : (S.card : ℤ) = N+2+N%2 := (realizeCount n (model L)).trans (modelCount N hN)
  have high : T n 3 ≤ S.card := by
    unfold T
    apply Finset.sup_le
    intro R hr
    have g : Good R := (mem_filter.mp hr).2
    have U : total (view R) N ≤ N+2+N%2 := by
      apply upper (P := view R) (viewSafe g) hN
      rintro x a ⟨p,_,rfl,rfl⟩
      unfold N; omega
    have back : realize n (view R) = R := by
      ext p
      simp [realize,viewAt]
    have rc : (R.card : ℤ) = total (view R) N := by
      have k := realizeCount n (view R)
      rwa [back] at k
    omega
  rw [le_antisymm high low]
  exact sz

end ThreeRows

theorem OMA.solution : OMA.R_oeis_a271914_R1.H3 := by
  intro n hn
  have e := ThreeRows.exactT hn
  constructor
  · rintro ⟨k,hk⟩
    omega
  · rintro ⟨k,hk⟩
    omega

import OMAReductions.R_oeis_a006946_R2_H2_R1
-- Step oeis-a006946.R2.H2.R1.H1
-- Credit: @science-prince
/-!
A shorter proof of the eight finite odd binary shift-graph bounds only.
The current proof on main is by @rich2600. Both use the classical rotation
and complement argument (Lichiardopol, Discrete Math. 306, 1145-1160,
Prop. 4.3(b)); no new numerical bound is claimed. Here the count is over
lists, with two finite ladder certificates rather than a separate proof
transforming an independent set to its complement image. The kernel only
checks the small period and ladder data; the upper bound is symbolic.
-/

namespace Necklace15
namespace Rot
variable {α : Type} (R : α → α) (f : α → Nat)
def rot (x : α) : Nat → α
| 0 => x
| n+1 => R (rot x n)

def wt (x : α) : Nat → Nat
| 0 => 0
| n+1 => wt x n + f (rot R x n)

theorem rotAdd (x : α) (a b : Nat) : rot R x (a+b) = rot R (rot R x a) b := by
  induction b with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, rot, ih]; rfl
theorem wtAdd (x : α) (a b : Nat) : wt R f x (a+b) = wt R f x a + wt R f (rot R x a) b := by
  induction b with
  | zero => simp only [Nat.add_zero, wt]
  | succ n ih => rw [← Nat.add_assoc, wt, ih, rotAdd, Nat.add_assoc]; rfl
theorem repeats {x : α} {p : Nat} (h : rot R x p = x) (m : Nat) :
    wt R f x (m*p) = m * wt R f x p := by
  induction m with
  | zero => simp only [Nat.zero_mul, wt]
  | succ m ih =>
    rw [Nat.succ_mul, Nat.add_comm (m*p), wtAdd, h, ih, Nat.succ_mul, Nat.add_comm]
theorem cap {x : α} (h : ∀ k, f (rot R x k) + f (rot R x (k+1)) ≤ 1) (n : Nat) :
    2 * wt R f x n + f (rot R x n) ≤ n + f x := by
  induction n with
  | zero => simp only [wt, Nat.mul_zero, rot, Nat.zero_add, Std.le_refl]
  | succ n ih => rw [wt]; have := h n; omega
theorem oddCap {x : α} (h : ∀ k, f (rot R x k) + f (rot R x (k+1)) ≤ 1)
    {n : Nat} (hn : n%2=1) (r : rot R x n = x) :
    2 * wt R f x n + 1 ≤ n := by
  have hh := cap R f h n
  rw [r] at hh
  omega

def pop : List α → Nat
| [] => 0
| x::xs => f x + pop xs
-- One filter-count identity handles both periodicity and set membership.
theorem indicator (P : α → Prop) [DecidablePred P] (L : List α) :
    pop (fun x => if P x then 1 else 0) L = (L.filter fun x => decide (P x)).length := by
  induction L with
  | nil => rfl
  | cons x L ih => by_cases e : P x <;> simp [pop,e,ih,Nat.add_comm]

theorem pp {u v : List α} (h : u.Perm v) : pop f u = pop f v := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [pop, ih]
  | swap => simp only [pop];omega
  | trans _ _ ih jk => exact ih.trans jk

theorem mapSum (xs : List α) (g : α → α) : pop (fun x => f (g x)) xs = pop f (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [pop, ih, List.map_cons]

theorem cyclic {xs : List α} (h : (xs.map R).Perm xs) (n : Nat) :
    (xs.map fun x => rot R x n).Perm xs := by
  induction n with
  | zero => simp only [rot, List.map_id_fun', id_eq, List.Perm.refl]
  | succ n ih =>
    have hh := (ih.map R).trans h
    rw [List.map_map] at hh
    exact hh

theorem aggregate {xs : List α} (h : (xs.map R).Perm xs) (n : Nat) :
    pop (fun x => wt R f x n) xs = n * pop f xs := by
  induction n with
  | zero => clear h; simp only [Nat.zero_mul]; induction xs <;> simp_all [pop,wt]
  | succ n ih =>
    have hh : ∀ ys : List α, pop (fun x => wt R f x (n+1)) ys =
        pop (fun x => wt R f x n) ys + pop (fun x => f (rot R x n)) ys := by
      intro ys
      induction ys with
      | nil => rfl
      | cons x ys ht =>
        simp only [pop,ht]
        rw [wt];omega
    rw [hh,ih,mapSum f xs (fun x => rot R x n), pp f (cyclic R h n),Nat.succ_mul]

variable [DecidableEq α]
def mark (n : Nat) (x : α) := if rot R x n = x then 1 else 0

theorem localCap {q a b : Nat} (odd : q%2=1) (ha : a=0 ∨ q=(a+1)*3) (hb : b=0 ∨ q=(b+1)*5)
    {x : α} (r : rot R x q=x) (bd : f x ≤ 1)
    (ad : R x ≠ x → ∀ k, f (rot R x k) + f (rot R x (k+1)) ≤ 1) :
    2*wt R f x q + 1 + a*mark R 3 x + b*mark R 5 x ≤
      q + (q+1+a+b)*mark R 1 x := by
  by_cases c : R x=x
  · have t := repeats R f (x:=x) (p:=1) c q
    simp only [Nat.mul_one] at t
    have h := Nat.mul_le_mul_left q bd
    have m (n : Nat) : rot R x n=x := by
      induction n with
      | zero => rfl
      | succ n ih => rw [rot,ih,c]
    simp only [mark,m,if_true,Nat.mul_one]
    have e : wt R f x 1=f x := by simp only [wt, rot, Nat.zero_add]
    rw [e] at t
    rw [Nat.mul_one] at h
    omega
  have h := ad c
  have base := oddCap R f h odd r
  have pc : rot R x 1 ≠ x := c
  simp only [mark,if_neg pc,Nat.mul_zero,Nat.add_zero]
  -- A d-periodic tour loses at least one slot per traversed odd cycle.
  have short (d c : Nat) (od : d%2=1) (m : c=0 ∨ q=(c+1)*d) (e : rot R x d=x) :
      2*wt R f x q + 1 + c ≤ q := by
    rcases m with m|m
    · omega
    have t := repeats R f e (c+1)
    have v := Nat.mul_le_mul_left (c+1) (oddCap R f h od e)
    rw [Nat.mul_add, Nat.mul_one, ← m, Nat.mul_left_comm, ← t, ← m] at v
    omega
  by_cases y : rot R x 3=x
  · have z : rot R x 5 ≠ x := by
      intro hz
      have e : rot R x 2=x := by rw [show 5=3+2 by decide,rotAdd,y] at hz; exact hz
      apply pc
      rw [show 3=2+1 by decide,rotAdd,e] at y; exact y
    simpa [y,z] using short 3 a (by decide) ha y
  by_cases z : rot R x 5=x
  · simpa [y,z] using short 5 b (by decide) hb z
  simpa [y,z] using base

omit [DecidableEq α] in
theorem cancel {q : Nat} (pos : 0<q) (r : ∀ x, rot R x q=x) {x y : α}
    (eq : R x=R y) : x=y := by
  have l (z : α) : rot R (R z) (q-1) = z := by
    change rot R (rot R z 1) (q-1) = _
    rw [← rotAdd,show 1+(q-1)=q by omega,r]
  exact (l x).symm.trans ((congrArg (fun z => rot R z (q-1)) eq).trans (l y))

omit [DecidableEq α] in
theorem along {q : Nat} (odd : q%2=1) (r : ∀ x, rot R x q=x)
    (ad : ∀ x, R x ≠ x → f x + f (R x) ≤ 1)
    (x : α) : R x ≠ x → ∀ k, f (rot R x k) + f (rot R x (k+1)) ≤ 1 := by
      intro c k
      apply ad
      intro e
      apply c
      induction k with
      | zero => exact e
      | succ k hk => exact hk (cancel R (by omega) r e)

def tight (q a b : Nat) (x : α) : Prop :=
    2*wt R f x q + 1 + a*mark R 3 x + b*mark R 5 x =
      q + (q+1+a+b)*mark R 1 x

theorem totalTight {q a b : Nat} (odd : q%2=1) (ha : a=0 ∨ q=(a+1)*3) (hb : b=0 ∨ q=(b+1)*5)
    (r : ∀ x, rot R x q=x) (bd : ∀ x, f x ≤ 1)
    (ad : ∀ x, R x ≠ x → f x + f (R x) ≤ 1)
    (xs : List α)  :
    2*pop (fun x => wt R f x q) xs + xs.length + a*pop (mark R 3) xs + b*pop (mark R 5) xs ≤
      q*xs.length + (q+1+a+b)*pop (mark R 1) xs ∧
    (q*xs.length + (q+1+a+b)*pop (mark R 1) xs ≤
     2*pop (fun x => wt R f x q) xs + xs.length + a*pop (mark R 3) xs + b*pop (mark R 5) xs →
     ∀ x ∈ xs, tight R f q a b x) := by

  induction xs with
  | nil => simp only [pop, Nat.mul_zero, List.length_nil, Nat.add_zero, Std.le_refl, List.not_mem_nil, false_implies,
    implies_true, and_self]
  | cons x xs ih =>
    have pt := localCap R f odd ha hb (r x) (bd x) (along R f odd r ad x)
    obtain ⟨h,e⟩ := ih
    simp only [pop,List.length_cons,Nat.mul_add,Nat.mul_one]
    constructor
    · omega
    intro ge y hy
    rcases List.mem_cons.mp hy with rfl|z
    · unfold tight; omega
    exact e (by omega) y z
def arithmetic (q a b B : Nat) : Prop :=
  q%2=1 ∧ (a=0 ∨ q=(a+1)*3) ∧ (b=0 ∨ q=(b+1)*5) ∧
  q*2^q + (q+1+a+b)*2 = 2*(q*(B+1)) + 2^q + a*8 + b*32

omit [DecidableEq α] in
theorem arc {x : α} (h : ∀ k, f (rot R x k) + f (rot R x (k+1)) ≤ 1)
    {q p : Nat} (odd : q%2=1) (r : rot R x q=x) (sat : 2*wt R f x q + 1 = q)
    (even : p%2=0) (h2 : 2 ≤ p) (le : p ≤ q) (z : f x=0) (e : f (rot R x p)=0) :
    f (rot R x 1)=1 ∧ f (rot R x (p-1))=1 := by
  have ca (a b : Nat) : 2 * wt R f (rot R x a) b + f (rot R x (a+b)) ≤ b + f (rot R x a) := by
    rw [rotAdd]
    apply cap
    intro k
    rw [←rotAdd, ←rotAdd]
    exact h (a+k)
  have u := ca p (q-p)
  rw [show p+(q-p)=q by omega, r] at u
  have v := wtAdd R f x p (q-p)
  rw [show p+(q-p)=q by omega] at v
  have b := ca 1 (p-1)
  rw [show 1+(p-1)=p by omega] at b
  have w := wtAdd R f x 1 (p-1)
  rw [show 1+(p-1)=p by omega, show wt R f x 1=f x by simp only [wt, rot, Nat.zero_add]] at w
  have a := cap R f h (p-1)
  have l := h (p-1)
  have t := h 0
  rw [show rot R x 0=x by rfl, show 0+1=1 by rfl] at t
  have y : wt R f x p = wt R f x (p-1) + f (rot R x (p-1)) := by
    conv => lhs; rw [← Nat.sub_add_cancel (show 1 ≤ p by omega)]
    rfl
  omega

omit [DecidableEq α] in
theorem chain (m : Nat) (xs : Nat → α) (first : f (xs 0)=1)
    (link : ∀ i, i < m →
      f (rot R (xs i) 1) + f (xs (i+1)) ≤ 1 ∧
      f (rot R (xs i) (2*(m-i)+1)) + f (rot R (xs (i+1)) (2*(m-i))) ≤ 1)
    (zero : ∀ k, rot R (xs 0) k = xs 0)
    (ad : ∀ i, i < m → ∀ k, f (rot R (xs (i+1)) k) + f (rot R (xs (i+1)) (k+1)) ≤ 1)
    (r : ∀ x, rot R x (2*m+1)=x)
    (sat : ∀ i, i < m → 2*wt R f (xs (i+1)) (2*m+1)+1=2*m+1) :
    f (rot R (xs m) 1) = 1 := by
  have aux (i : Nat) (le : i ≤ m) :
      f (rot R (xs i) 1)=1 ∧ f (rot R (xs i) (2*(m-i)+1))=1 := by
    induction i with
    | zero => rw [zero,zero]; exact ⟨first,first⟩
    | succ i ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      obtain ⟨u,v⟩ := link i le
      have g := arc R f (ad i le) (by omega : (2*m+1)%2=1) (r _) (sat i le)
        (by omega : (2*(m-i))%2=0) (by omega) (by omega) (by omega) (by omega)
      rw [show 2*(m-i)-1=2*(m-(i+1))+1 by omega] at g
      exact g
  exact (aux m (by omega)).1

structure Ladder (m a b : Nat) (xs : List α) (w : Nat → α) : Prop where
  mem : ∀ i, i ≤ m → w i ∈ xs
  start : ∀ k, rot R (w 0) k=w 0
  moving : ∀ i, i < m → R (w (i+1)) ≠ w (i+1)
  short3 : ∀ i, i < m → a≠0 → rot R (w (i+1)) 3 ≠ w (i+1)
  short5 : ∀ i, i < m → b≠0 → rot R (w (i+1)) 5 ≠ w (i+1)
  edge : ∀ i, i < m →
      f (rot R (w i) 1) + f (w (i+1)) ≤ 1 ∧
      f (rot R (w i) (2*(m-i)+1)) + f (rot R (w (i+1)) (2*(m-i))) ≤ 1
theorem force {m a b : Nat} {xs : List α} {w : Nat → α}
    (r : ∀ x, rot R x (2*m+1)=x)
    (ad : ∀ x, R x ≠ x → f x + f (R x) ≤ 1)
    (ld : Ladder R f m a b xs w)
    (eq : ∀ x ∈ xs, tight R f (2*m+1) a b x) :
    f (rot R (w m) 1)=1 := by
  have first : f (w 0)=1 := by
    have e := eq _ (ld.mem 0 (by omega))
    unfold tight at e
    simp only [mark,ld.start,if_true,Nat.mul_one] at e
    have rep := repeats R f (ld.start 1) (2*m+1)
    rw [Nat.mul_one,show wt R f (w 0) 1=f (w 0) by simp only [wt, rot, Nat.zero_add]] at rep
    have ex : (2*m+1)*f (w 0) = (2*m+1)*1 := by rw [Nat.mul_one]; omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) ex
  apply chain R f m w first ld.edge ld.start _ r
  · intro i hi
    have e := eq _ (ld.mem (i+1) hi)
    unfold tight at e
    have z : rot R (w (i+1)) 1 ≠ w (i+1) := ld.moving i hi
    have x : a*mark R 3 (w (i+1))=0 := by
      by_cases k : a=0
      · simp only [k, Nat.zero_mul]
      simp only [mark, ld.short3 i hi k, ↓reduceIte, Nat.mul_zero]
    have y : b*mark R 5 (w (i+1))=0 := by
      by_cases k : b=0
      · simp only [k, Nat.zero_mul]
      simp only [mark, ld.short5 i hi k, ↓reduceIte, Nat.mul_zero]
    rw [x,y] at e
    simpa [mark,z] using e
  · exact fun i hi => along R f (by omega) r ad _ (ld.moving i hi)
theorem upper {q a b B : Nat} {m : Nat} (hm : q=2*m+1) (cert : arithmetic q a b B)
    (r : ∀ x, rot R x q=x) (bd : ∀ x, f x ≤ 1)
    (ad : ∀ x, R x ≠ x → f x + f (R x) ≤ 1)
    (xs : List α) (perm : (xs.map R).Perm xs)
    (size : xs.length = 2^q) (one : pop (mark R 1) xs = 2)
    (three : a≠0 → 8 ≤ pop (mark R 3) xs)
    (five : b≠0 → 32 ≤ pop (mark R 5) xs)
    (u v : Nat → α) (lu : Ladder R f m a b xs u) (lv : Ladder R f m a b xs v)
    (cross : f (rot R (u m) 1) + f (rot R (v m) 1) ≤ 1) :
    pop f xs ≤ B := by
  obtain ⟨o,ha,hb,c⟩ := cert

  have h := (totalTight R f o ha hb r bd ad xs).2
  rw [aggregate R f perm,size,one] at h
  have t : a*8 ≤ a*pop (mark R 3) xs := by
    by_cases k : a=0
    · simp only [k, Nat.zero_mul, Std.le_refl]
    exact Nat.mul_le_mul_left a (three k)
  have u : b*32 ≤ b*pop (mark R 5) xs := by
    by_cases k : b=0
    · simp only [k, Nat.zero_mul, Std.le_refl]
    exact Nat.mul_le_mul_left b (five k)
  apply Nat.le_of_not_gt
  intro e
  have g := Nat.mul_le_mul_left q (show B+1 ≤ pop f xs from e)

  have eq := h (by omega)
  subst q
  have k := force R f r ad lu eq
  have l := force R f r ad lv eq
  omega
end Rot

/- Binary lists, rotation and small-period representatives. -/
namespace Bits
open Rot
abbrev Word := List Bool
def words : Nat → List Word
| 0 => [[]]
| n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)
theorem mem (x : Word) (n : Nat) : x ∈ words n ↔ x.length=n := by
  induction n generalizing x with
  | zero => simp [words]
  | succ n ih => cases x with
    | nil => simp [words]
    | cons b x => cases b <;> simp [words,ih]
theorem card (n : Nat) : (words n).length=2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [words, List.length_append, List.length_map, ih, Nat.pow_succ, Nat.mul_two]
theorem uniq (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,List.nodup_append]
    refine ⟨?_,?_,?_⟩
    · exact List.pairwise_map.mpr (List.Pairwise.imp (fun h e => h (List.cons.inj e).2) ih)
    · exact List.pairwise_map.mpr (List.Pairwise.imp (fun h e => h (List.cons.inj e).2) ih)
    · simp

def turn : Word → Word
| [] => []
| b::x => x++[b]
def R (q : Nat) (x : Word) : Word := if x.length=q then turn x else x
theorem turnLen (x : Word) : (turn x).length=x.length := by cases x <;> simp [turn]
theorem run (q : Nat) (x y : Word) (h : (x++y).length=q) :
    rot (R q) (x++y) x.length = y++x := by
  induction x generalizing y with
  | nil => simp only [List.nil_append, List.length_nil, rot, List.append_nil]
  | cons b x ih =>
    rw [List.length_cons,Nat.add_comm,rotAdd]
    have first : rot (R q) ((b::x)++y) 1 = x++(y++[b]) := by
      change R q ((b::x)++y) = _
      rw [R,if_pos h]
      simp only [turn, List.cons_append, List.append_assoc]
    rw [first, ih _ (by simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil, Nat.zero_add] at h ⊢; omega)]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
theorem cycle (q : Nat) (x : Word) : rot (R q) x q=x := by
  by_cases h : x.length=q
  · simpa [h] using run q x [] (by simp only [List.append_nil, h])
  · have aux (i : Nat) : rot (R q) x i=x := by
      induction i with
      | zero => rfl
      | succ i ih => rw [rot,ih,R,if_neg h]
    exact aux q

theorem perm (q : Nat) (pos : 0<q) : ((words q).map (R q)).Perm (words q) := by
  have keep (x : Word) : (R q x).length=x.length := by simp only [R]; split <;> simp only [turnLen]
  have stable (x : Word) (k : Nat) : (rot (R q) x k).length=x.length := by
    induction k with
    | zero => rfl
    | succ k ih => rw [rot,keep,ih]
  have nd : ((words q).map (R q)).Nodup := by
    exact List.pairwise_map.mpr (List.Pairwise.imp (fun ne h =>
      ne (cancel _ pos (cycle q) h)) (uniq q))
  rw [List.perm_ext_iff_of_nodup nd (uniq q)]
  intro x
  rw [List.mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [mem,keep]
    exact (mem _ _).mp hy
  · intro hx
    refine ⟨rot (R q) x (q-1),?_,?_⟩
    · rw [mem,stable]; exact (mem _ _).mp hx
    · change rot (R q) x (q-1+1) = x
      rw [Nat.sub_add_cancel pos,cycle]
theorem fixed (b : Bool) (x : Word) (h : x++[b]=b::x) : x = List.replicate x.length b := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl,eq⟩ := h
    rw [List.length_cons,List.replicate_succ,← ih eq]
def fixedList (q d : Nat) := (words q).filter fun x => decide (rot (R q) x d=x)
theorem popFixed (q d : Nat) : pop (mark (R q) d) (words q) = (fixedList q d).length := by
  exact indicator (fun x => rot (R q) x d=x) _

theorem fixedLe (q : Nat) (pos : 0<q) : pop (mark (R q) 1) (words q) ≤ 2 := by
  rw [popFixed]
  have nd : (fixedList q 1).Nodup := List.Pairwise.filter _ (uniq q)
  let l := [List.replicate q false,List.replicate q true]
  have sub : fixedList q 1 ⊆ l := by
    intro x hx
    obtain ⟨m,h⟩ := List.mem_filter.mp hx
    have e := (mem _ _).mp m
    have eq : R q x=x := of_decide_eq_true h
    rw [R,if_pos e] at eq
    cases x with
    | nil => simp only [List.length_nil] at e;omega
    | cons b xs =>
      have fb := fixed b xs eq
      have k : b::xs=List.replicate q b := by rw [← e,List.length_cons,List.replicate_succ,←fb]
      rw [k]; cases b <;> simp [l]
  exact nd.length_le_of_subset sub
def reps (q d : Nat) : List Word :=
  (words d).map fun x => (List.replicate (q/d) x).flatten
def test (q d : Nat) : Bool := (reps q d).all fun x => x.length==q && rot (R q) x d==x
theorem fixedGe (q d : Nat) (nd : (reps q d).Nodup) (ht : test q d=true) :
    2^d ≤ pop (mark (R q) d) (words q) := by
  rw [popFixed]
  have sub : reps q d ⊆ fixedList q d := by
    intro x hx
    have p := List.all_eq_true.mp ht x hx
    simp only [Bool.and_eq_true,beq_iff_eq] at p
    exact List.mem_filter.mpr ⟨(mem _ _).mpr p.1,decide_eq_true p.2⟩
  simpa only [reps,List.length_map,card] using nd.length_le_of_subset sub

def Adj (x y : Word) : Bool := x != y && x.tail == y.dropLast
def Independent (q : Nat) (f : Word → Nat) : Prop :=
  (∀ x, f x ≤ 1) ∧ ∀ x y : Word, x.length=q → y.length=q → Adj x y=true → f x+f y≤1
theorem alongR {q : Nat} {f : Word → Nat} (h : Independent q f) (x : Word)
    (ne : R q x ≠ x) : f x + f (R q x) ≤ 1 := by
  have len : x.length=q := by
    apply Classical.byContradiction
    intro he
    exact ne (by rw [R,if_neg he])
  apply h.2 _ _ len
  · rw [R,if_pos len,turnLen,len]
  · have rev : x ≠ R q x := Ne.symm ne
    unfold Adj
    apply Bool.and_eq_true_iff.mpr
    refine ⟨by simpa using rev, ?_⟩
    rw [R,if_pos len]
    cases x <;> simp [turn]

def w (m : Nat) (c : Bool) (i : Nat) : Word :=
  List.replicate (2*m+1-2*i) c ++ (List.replicate i [c,!c]).flatten

def testL (m a b : Nat) (c : Bool) : Bool :=
  let v := w m c
  let q := 2*m+1
  let r := rot (R q)
  (v 0).length==q && r (v 0) 1==v 0 &&
  (List.range m).all fun i =>
    let y := v (i+1)
    let z := r (v i) 1
    let x := r (v i) (2*(m-i)+1)
    let u := r y (2*(m-i))
    y.length==q && r y 1 != y &&
    (a==0 || r y 3 != y) && (b==0 || r y 5 != y) &&
    z.length==q && x.length==q && u.length==q &&
    Adj z y && Adj u x

theorem ladder {m a b : Nat} {c : Bool} {f : Word → Nat} (h : Independent (2*m+1) f)
    (hc : testL m a b c=true) :
    Ladder (R (2*m+1)) f m a b (words (2*m+1)) (w m c) := by
  simp only [testL,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range,bne_iff_ne,
    Bool.or_eq_true] at hc
  obtain ⟨⟨len,eq⟩,z⟩ := hc
  constructor
  · intro i hi
    rw [mem]
    cases i with
    | zero => exact len
    | succ i => exact (z i hi).1.1.1.1.1.1.1.1
  · intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [rot,ih]; exact eq
  · intro i hi; exact (z i hi).1.1.1.1.1.1.1.2
  · intro i hi ne; exact ((z i hi).1.1.1.1.1.1.2).resolve_left ne
  · intro i hi ne; exact ((z i hi).1.1.1.1.1.2).resolve_left ne
  · intro i hi
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨ly,_⟩,_⟩,_⟩,lz⟩,lx⟩,lu⟩,zy⟩,ux⟩ := z i hi
    exact ⟨h.2 _ _ lz ly zy,Nat.add_comm _ _ ▸ h.2 _ _ lu lx ux⟩

def checks (m a b : Nat) : Bool :=
  let q := 2*m+1
  let x := rot (R q) (w m false m) 1
  let y := rot (R q) (w m true m) 1
  testL m a b false && testL m a b true && x.length==q && y.length==q && Adj x y &&
    decide (reps q 1).Nodup && test q 1 &&
    (a==0 || (decide (reps q 3).Nodup && test q 3)) &&
    (b==0 || (decide (reps q 5).Nodup && test q 5))
theorem result {m a b B : Nat} (num : arithmetic (2*m+1) a b B)
    (cert : checks m a b = true) {f : Word → Nat} (h : Independent (2*m+1) f) :
    pop f (words (2*m+1)) ≤ B := by
  simp only [checks,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at cert
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨u,v⟩,x⟩,y⟩,z⟩,nd⟩,t⟩,three⟩,five⟩ := cert
  apply upper (R (2*m+1)) f rfl num (cycle _) h.1 (alongR h)
    (words (2*m+1)) (perm _ (by omega)) (card _) _ _ _ _ _
    (ladder h u) (ladder h v) (h.2 _ _ x y z)
  · exact Nat.le_antisymm (fixedLe _ (by omega)) (fixedGe _ 1 nd t)
  · intro ha
    exact fixedGe _ 3 (three.resolve_left ha).1 (three.resolve_left ha).2
  · intro hb
    exact fixedGe _ 5 (five.resolve_left hb).1 (five.resolve_left hb).2
end Bits


/- Transport the list count to indexed Boolean words. -/
namespace Bridge15
open Bits Rot

abbrev Vertex (n : Nat) := Fin n → Bool
def overlap {n : Nat} (x y : Vertex n) : Prop :=
  ∀ (i : Nat) (h : i+1<n), x ⟨i+1,h⟩ = y ⟨i,by omega⟩

theorem same {x y : Word} (e : x=y) (i : Nat) (h : i<x.length) (k : i<y.length) :
    x[i]=y[i] := by subst y; rfl

theorem inj {n : Nat} {x y : Vertex n} (e : List.ofFn x = List.ofFn y) : x=y := by
  funext i
  have t := same e i.val (by rw [List.length_ofFn]; exact i.isLt) (by rw [List.length_ofFn]; exact i.isLt)
  rw [List.getElem_ofFn,List.getElem_ofFn] at t
  exact t

theorem fromOv {n : Nat} (x y : Vertex n) :
    (List.ofFn x).tail=(List.ofFn y).dropLast → overlap x y := by
    intro e i hi
    have t := same e i (by simp only [List.length_tail, List.length_ofFn];omega) (by simp only [List.length_dropLast, List.length_ofFn];omega)
    rw [List.getElem_tail,List.getElem_dropLast,List.getElem_ofFn,List.getElem_ofFn] at t
    exact t

def Good {n : Nat} (l : List (Vertex n)) : Prop :=
  ∀ x ∈ l, ∀ y ∈ l, x ≠ y → ¬overlap x y

def ind (w : List Word) (x : Word) := if x ∈ w then 1 else (0:Nat)

theorem count (w z : List Word) :
    pop (ind w) z = (z.filter (fun x => decide (x ∈ w))).length :=
  indicator (fun x => x ∈ w) z

theorem bound {n B : Nat} (cap : ∀ {f : Word → Nat}, Independent n f → pop f (words n) ≤ B)
    (l : List (Vertex n)) (nd : l.Nodup) (g : Good l) : l.length ≤ B := by
  let w := l.map List.ofFn
  have nw : w.Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun ne e => ne (inj e)) nd)
  have he : Independent n (ind w) := by
    constructor
    · intro x; unfold ind; split <;> decide
    · intro x y _ _ h
      simp only [Adj,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
      by_cases ex : x ∈ w
      · by_cases ey : y ∈ w
        · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ex
          obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ey
          exact False.elim (g a ha b hb (fun e => h.1 (by rw [e])) (fromOv a b h.2))
        · simp only [ind, ex, ↓reduceIte, ey, Nat.add_zero, Std.le_refl]
      · simp only [ind, ex, ↓reduceIte, Nat.zero_add]; split <;> decide
  have h := cap he
  rw [count] at h
  have sub : w ⊆ (words n).filter (fun x => decide (x ∈ w)) := by
    intro x hx
    apply List.mem_filter.mpr
    refine ⟨(Bits.mem _ _).mpr ?_,decide_eq_true hx⟩
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    exact List.length_ofFn
  simpa only [w,List.length_map] using Nat.le_trans (nw.length_le_of_subset sub) h

def Cap (n B : Nat) : Prop := ∀ l : List (Vertex n), l.Nodup → Good l → l.length ≤ B

-- The same symbolic estimate is applied to all eight certificate pairs.
theorem byCert (m a b B : Nat) (n : arithmetic (2*m+1) a b B)
    (t : checks m a b = true) : Cap (2*m+1) B := bound (result n t)
theorem all : Cap 3 3 ∧ Cap 5 13 ∧ Cap 7 55 ∧ Cap 9 227 ∧
    Cap 11 931 ∧ Cap 13 3781 ∧ Cap 15 15289 ∧ Cap 17 61681 := by
  refine ⟨byCert 1 0 0 3 ?_ ?_, byCert 2 0 0 13 ?_ ?_,
    byCert 3 0 0 55 ?_ ?_, byCert 4 2 0 227 ?_ ?_,
    byCert 5 0 0 931 ?_ ?_, byCert 6 0 0 3781 ?_ ?_,
    byCert 7 4 2 15289 ?_ ?_, byCert 8 0 0 61681 ?_ ?_⟩
  all_goals first | (unfold arithmetic; decide +kernel) | decide +kernel
end Bridge15

end Necklace15

namespace Necklace15.Bridge15
open OMA.S_oeis_a006946

theorem toOfficial {n B : Nat} (cap : Cap n B) : indepNum n ≤ B := by
  unfold indepNum
  apply csSup_le'
  intro k hk
  obtain ⟨S, hS, rfl⟩ := hk
  rw [← Finset.length_toList]
  apply cap S.toList S.nodup_toList
  intro x hx y hy ne step
  exact hS x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy) ⟨ne, Or.inl step⟩

end Necklace15.Bridge15

open Necklace15.Bridge15 in
theorem OMA.solution : OMA.R_oeis_a006946_R2_H2_R1.H1 := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := Necklace15.Bridge15.all
  exact ⟨toOfficial a, toOfficial b, toOfficial c, toOfficial d,
    toOfficial e, toOfficial f, toOfficial g, toOfficial h⟩

import OMAReductions.R_arxiv_2407_20217_R1

-- Credit: @longvvy

open OMA.S_arxiv_2407_20217

namespace SmallBudget

/- A contraction certificate gives the image and height of each Petersen vertex.
A descending zero edge leads each nonroot vertex toward its root. For every
zero edge a bit mask gives a cut crossed by that edge alone among the zero
edges, proving the forest condition even with the specified edge skipped.
Positive tags enumerate the surviving edges starting at one. -/

section

abbrev PV := PetersenVertex
abbrev PE := PetersenEdge
abbrev E := ℕ × ℕ
def vi (v : PV) : ℕ := (if v.1 then 5 else 0) + (show Fin 5 from v.2).val
def ei (e : PE) : ℕ := e.1.val * 5 + (show Fin 5 from e.2).val
abbrev src (e : PE) := (petersenEdge e).1
abbrev dst (e : PE) := (petersenEdge e).2

def key (a b : ℕ) : E := (min a b, max a b)
def ends {n : ℕ} (x : Fin n × Fin n) := key x.1.val x.2.val
theorem key_eq {n : ℕ} {x : Fin n × Fin n} {a b : Fin n}
    (h : ends x = key a.val b.val) : Endpoints x a b := by
  rcases x with ⟨x,y⟩
  simp only [ends, key, Prod.mk.injEq] at h
  simp only [Endpoints, Prod.mk.injEq, Fin.ext_iff]
  omega

structure Cert (n : ℕ) where
  label : List (Fin n)
  root : List ℕ
  height : List ℕ
  tag : List ℕ
  cut : List ℕ

namespace Cert
variable {n : ℕ} [NeZero n] (c : Cert n)
def v (x : PV) := c.label[vi x]?.getD 0
def rt (i : Fin n) := c.root[i.val]?.getD 0
def d (x : PV) := c.height[vi x]?.getD 0
def t (e : PE) := c.tag[ei e]?.getD 0
def side (e : PE) (x : PV) := (c.cut[ei e]?.getD 0).testBit (vi x)
def len (e : PE) := if c.t e = 0 then 0 else 1
def valid {m : ℕ} (G : MultiGraph n m) : Prop :=
  (∀ x y : PV, vi x = vi y → x = y) ∧
  (∀ i : Fin n, ∃ x, c.v x = i) ∧
  (∀ x : PV, vi x ≠ c.rt (c.v x) →
    ∃ e : PE, c.t e = 0 ∧ ((src e = x ∧ c.d (dst e) < c.d x) ∨
       (dst e = x ∧ c.d (src e) < c.d x))) ∧
  (∀ e : PE, c.t e = 0 → c.v (src e) = c.v (dst e) ∧
    c.side e (src e) ≠ c.side e (dst e) ∧
    ∀ f : PE, c.t f = 0 → f ≠ e → c.side e (src f) = c.side e (dst f)) ∧
  (∀ i : Fin m, ∃ e : PE, c.t e = i.val+1) ∧
  (∀ e : PE, c.t e ≠ 0 → ∃ i : Fin m, c.t e = i.val+1 ∧
    ends (G i) = key (c.v (src e)).val (c.v (dst e)).val ∧
    ∀ f : PE, c.t f = c.t e → f = e)

local instance : Fintype (ZMod 5) := inferInstanceAs (Fintype (Fin 5))
local instance : DecidableEq (ZMod 5) := inferInstanceAs (DecidableEq (Fin 5))

set_option synthInstance.maxSize 5000 in
instance {m : ℕ} (G : MultiGraph n m) : Decidable (c.valid G) := by
  unfold valid
  infer_instance

theorem sound {m : ℕ} {G : MultiGraph n m} (h : c.valid G) :
    BalancedWeakSubdivision G := by
  obtain ⟨inj, sur, step, forest, cover, pos⟩ := h
  have small (e : PE) : c.len e ≤ 1 := by unfold len; split <;> omega
  have z (e : PE) : c.len e = 0 ↔ c.t e = 0 := by simp [len]
  have nz (i : NewEdge c.len) : c.t i.1 ≠ 0 := by
    intro h
    exact Nat.not_lt_zero _ ((z i.1).mpr h ▸ i.2.isLt : i.2.val < 0)
  choose f hf using fun i : NewEdge c.len => pos i.1 (nz i)
  have bij : Function.Bijective f := by
    constructor
    · intro i j he
      have he' : i.1 = j.1 := (hf j).2.2 _ (by rw [(hf i).1, (hf j).1, he])
      rcases i with ⟨a,u⟩
      rcases j with ⟨b,v⟩
      change a = b at he'
      subst b
      have huv : u = v := Fin.ext (by have := small a; omega)
      rw [huv]
    · intro i
      obtain ⟨e,he⟩ := cover i
      let j : NewEdge c.len := ⟨e,⟨0,by simp [len, he]⟩⟩
      exact ⟨j, Fin.ext (Nat.succ.inj ((hf j).1.symm.trans he))⟩
  let w : RawVertex c.len → Fin n := Sum.elim c.v fun i => c.v (src i.1)
  have orig : ∀ x : RawVertex c.len, ∃ a, x = .inl a := by
    rintro (a | ⟨e,i⟩)
    · exact ⟨a,rfl⟩
    · have := small e
      have := i.isLt
      omega
  have agree {skip : Option PE} {x y : PV} {α : Type} (g : PV → α)
      (hg : ∀ e : PE, c.t e = 0 → some e ≠ skip → g (src e) = g (dst e))
      (p : ConnectedByZeroEdges c.len skip x y) : g x = g y := by
    induction p with
    | refl => rfl
    | tail _ h ih =>
      obtain ⟨e, he, hs, hh⟩ := h
      have h' : g (petersenEdge e).1 = g (petersenEdge e).2 := hg e ((z e).mp he) hs
      apply ih.trans
      rcases hh with h|h
      · rw [h] at h'; exact h'
      · rw [h] at h'; exact h'.symm
  have descend (x : PV) : ∃ r, vi r = c.rt (c.v x) ∧
      ConnectedByZeroEdges c.len none x r ∧ ConnectedByZeroEdges c.len none r x := by
    suffices aux : ∀ k, ∀ y, c.d y < k → ∃ r, vi r = c.rt (c.v y) ∧
        ConnectedByZeroEdges c.len none y r ∧ ConnectedByZeroEdges c.len none r y from
      aux _ x (Nat.lt_succ_self _)
    intro k
    induction k with
    | zero => intro y hy; omega
    | succ k ih =>
      intro y hy
      by_cases h : vi y = c.rt (c.v y)
      · exact ⟨y,h,.refl,.refl⟩
      obtain ⟨e, he, hh⟩ := step y h
      have eq := (forest e he).1
      have xy : ∃ a, c.d a < k ∧ c.v a = c.v y ∧ Endpoints (petersenEdge e) y a ∧
          Endpoints (petersenEdge e) a y := by
        rcases hh with ⟨rfl,hh⟩ | ⟨rfl,hh⟩
        · exact ⟨dst e,by omega,eq.symm,.inl rfl,.inr rfl⟩
        · exact ⟨src e,by omega,eq,.inr rfl,.inl rfl⟩
      obtain ⟨a,ha,ea,h1,h2⟩ := xy
      obtain ⟨r,hr,p,q⟩ := ih a ha
      exact ⟨r,by rw [hr,ea],Relation.ReflTransGen.head ⟨e,(z e).mpr he,by simp,h1⟩ p,
        Relation.ReflTransGen.tail q ⟨e,(z e).mpr he,by simp,h2⟩⟩
  refine ⟨c.len,w,Equiv.ofBijective f bij,fun e _ => by have := small e; omega,?_,?_,?_,?_⟩
  · intro e he p
    have h := forest e ((z e).mp he)
    exact h.2.1 (agree (c.side e) (fun j hj hj' => h.2.2 j hj (by simpa using hj')) p)
  · intro i
    obtain ⟨x,hx⟩ := sur i
    exact ⟨.inl x,hx⟩
  · intro x y
    obtain ⟨a,rfl⟩ := orig x
    obtain ⟨b,rfl⟩ := orig y
    constructor
    · intro h
      change c.v a = c.v b at h
      obtain ⟨r,hr,p,_⟩ := descend a
      obtain ⟨s,hs,_,q⟩ := descend b
      have e : r = s := inj _ _ (by rw [hr,hs,h])
      subst s
      exact .inr ⟨a,b,rfl,rfl,Relation.ReflTransGen.trans p q⟩
    · rintro (he | ⟨u,v,hu,hv,p⟩)
      · rw [he]
      · cases hu
        cases hv
        exact agree c.v (fun e he _ => (forest e he).1) p
  · intro i
    have hi : i.2.val = 0 := by have := small i.1; omega
    have hi' : c.len i.1 - 1 = 0 := by have := small i.1; omega
    simp only [hi, chainVertex, ↓reduceIte, zero_add, Nat.reduceEqDiff, hi', Nat.sub_self,
      lt_self_iff_false, ↓reduceDIte]
    exact key_eq (hf i).2.1
end Cert

end

/- The ten contenders. At six vertices two distinct profiles are needed. -/

section

def J1 : MultiGraph 1 6 := fun i =>
  ([(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] : List (Fin 1 × Fin 1))[i.val]?.getD (0,0)

set_option maxHeartbeats 2000000 in
theorem balanced1 : BalancedWeakSubdivision J1 := by
  apply Cert.sound (c := ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0], [0, 1, 2, 3, 4, 1, 3, 2, 2, 3], [0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 3, 4, 5, 6], [993, 995, 999, 1007, 0, 383, 64, 511, 320, 0, 31, 0, 0, 0, 0]⟩)
  decide +kernel

def J2 : MultiGraph 2 7 := fun i =>
  ([(0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1)] : List (Fin 2 × Fin 2))[i.val]?.getD (0,0)

set_option maxHeartbeats 2000000 in
theorem balanced2 : BalancedWeakSubdivision J2 := by
  apply Cert.sound (c := ⟨[0, 1, 1, 1, 1, 0, 1, 0, 0, 0], [0, 1], [0, 0, 1, 2, 3, 1, 1, 2, 2, 3], [1, 0, 0, 0, 2, 0, 3, 0, 0, 4, 0, 0, 5, 6, 7], [0, 66, 70, 78, 0, 289, 0, 417, 256, 0, 1, 30, 0, 0, 0]⟩)
  decide +kernel

def J3 : MultiGraph 3 8 := fun i =>
  ([(0, 1), (0, 1), (0, 1), (0, 2), (0, 2), (0, 2), (1, 2), (1, 2)] : List (Fin 3 × Fin 3))[i.val]?.getD (0,0)

set_option maxHeartbeats 2000000 in
theorem balanced3 : BalancedWeakSubdivision J3 := by
  apply Cert.sound (c := ⟨[0, 0, 1, 1, 1, 0, 2, 0, 2, 2], [0, 2, 6], [0, 1, 0, 1, 2, 1, 0, 2, 1, 1], [0, 1, 0, 0, 2, 0, 0, 4, 5, 0, 0, 6, 3, 7, 8], [161, 0, 4, 12, 0, 35, 576, 0, 0, 512, 3, 0, 0, 0, 0]⟩)
  decide +kernel

def J4 : MultiGraph 4 9 := fun i =>
  ([(0, 1), (0, 1), (0, 2), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 3)] : List (Fin 4 × Fin 4))[i.val]?.getD (0,0)

set_option maxHeartbeats 2000000 in
theorem balanced4 : BalancedWeakSubdivision J4 := by
  apply Cert.sound (c := ⟨[0, 0, 0, 1, 1, 2, 3, 2, 3, 2], [0, 3, 5, 6], [0, 1, 2, 0, 1, 0, 0, 1, 1, 2], [0, 0, 1, 0, 2, 0, 0, 0, 8, 9, 3, 5, 4, 7, 6], [1, 3, 0, 8, 0, 32, 64, 160, 0, 0, 0, 0, 0, 0, 0]⟩)
  decide +kernel

def J5 : MultiGraph 5 10 := fun i =>
  ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)] : List (Fin 5 × Fin 5))[i.val]?.getD (0,0)

set_option maxHeartbeats 2000000 in
theorem balanced5 : BalancedWeakSubdivision J5 := by
  apply Cert.sound (c := ⟨[0, 1, 1, 2, 2, 0, 3, 4, 3, 4], [0, 1, 3, 6, 7], [0, 0, 1, 0, 1, 1, 0, 0, 1, 1], [1, 0, 5, 0, 2, 4, 0, 0, 3, 10, 0, 6, 7, 8, 9], [0, 2, 0, 8, 0, 0, 64, 128, 0, 0, 1, 0, 0, 0, 0]⟩)
  decide +kernel

def J6 : MultiGraph 6 11 := fun i =>
  ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 5), (3, 4), (3, 5), (4, 5)] : List (Fin 6 × Fin 6))[i.val]?.getD (0,0)

set_option maxHeartbeats 2000000 in
theorem balanced6 : BalancedWeakSubdivision J6 := by
  apply Cert.sound (c := ⟨[0, 0, 1, 1, 2, 3, 4, 3, 4, 5], [0, 2, 4, 5, 6, 9], [0, 1, 0, 1, 0, 0, 0, 1, 1, 0], [0, 1, 0, 5, 2, 0, 0, 10, 9, 11, 3, 4, 6, 7, 8], [1, 0, 4, 0, 0, 32, 64, 0, 0, 0, 0, 0, 0, 0, 0]⟩)
  decide +kernel

def J6b : MultiGraph 6 11 := fun i =>
  ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)] : List (Fin 6 × Fin 6))[i.val]?.getD (0,0)

set_option maxHeartbeats 2000000 in
theorem balanced6b : BalancedWeakSubdivision J6b := by
  apply Cert.sound (c := ⟨[0, 0, 1, 2, 2, 3, 4, 3, 4, 5], [0, 2, 3, 5, 6, 9], [0, 1, 0, 0, 1, 0, 0, 1, 1, 0], [0, 1, 5, 0, 2, 0, 0, 10, 9, 11, 3, 4, 6, 7, 8], [1, 0, 0, 8, 0, 32, 64, 0, 0, 0, 0, 0, 0, 0, 0]⟩)
  decide +kernel

def J7 : MultiGraph 7 12 := fun i =>
  ([(0, 1), (0, 3), (0, 4), (0, 5), (1, 2), (1, 6), (2, 3), (2, 4), (2, 5), (3, 6), (4, 6), (5, 6)] : List (Fin 7 × Fin 7))[i.val]?.getD (0,0)

set_option maxHeartbeats 2000000 in
theorem balanced7 : BalancedWeakSubdivision J7 := by
  apply Cert.sound (c := ⟨[0, 1, 2, 2, 3, 0, 6, 4, 5, 6], [0, 1, 2, 4, 7, 8, 6], [0, 0, 0, 1, 0, 1, 0, 0, 0, 1], [1, 5, 0, 7, 2, 3, 12, 11, 4, 0, 0, 6, 8, 9, 10], [0, 0, 4, 0, 0, 0, 0, 0, 0, 512, 1, 0, 0, 0, 0]⟩)
  decide +kernel

def J8 : MultiGraph 8 13 := fun i =>
  ([(0, 1), (0, 3), (0, 4), (1, 2), (1, 5), (2, 3), (2, 4), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)] : List (Fin 8 × Fin 8))[i.val]?.getD (0,0)

set_option maxHeartbeats 2000000 in
theorem balanced8 : BalancedWeakSubdivision J8 := by
  apply Cert.sound (c := ⟨[0, 1, 2, 3, 3, 4, 5, 4, 6, 7], [0, 1, 2, 3, 5, 6, 8, 9], [0, 0, 0, 0, 1, 0, 0, 1, 0, 0], [1, 4, 6, 0, 2, 0, 12, 11, 10, 13, 3, 5, 7, 8, 9], [0, 0, 0, 8, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩)
  decide +kernel

def J9 : MultiGraph 9 14 := fun i =>
  ([(0, 1), (0, 3), (0, 4), (0, 5), (1, 2), (1, 6), (2, 3), (2, 7), (3, 8), (4, 6), (4, 7), (5, 7), (5, 8), (6, 8)] : List (Fin 9 × Fin 9))[i.val]?.getD (0,0)

set_option maxHeartbeats 2000000 in
theorem balanced9 : BalancedWeakSubdivision J9 := by
  apply Cert.sound (c := ⟨[0, 0, 1, 2, 3, 4, 5, 6, 7, 8], [0, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 5, 7, 2, 10, 12, 14, 11, 13, 3, 4, 6, 8, 9], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩)
  decide +kernel

end

/- Represent a graph by a list of undirected edges. The predicate mono is the
cut criterion for connectivity. Evaluate the deletion polynomial at 2^16,
using deletion and contraction to compute its value by kernel reduction. -/

section

variable {n m : ℕ}
open Classical in
noncomputable def cnt (G : MultiGraph n m) (k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin m)).powerset.filter fun S => S.card = k ∧ ConnectedWith G S).card

abbrev B : ℕ := 65536
def dig (a r : ℕ) := a / B^r % B

def mono (v : List ℕ) (es : List E) : Prop :=
  ∀ f : ℕ → Prop, (∀ e ∈ es, f e.1 ↔ f e.2) → ∀ x ∈ v, ∀ y ∈ v, f x ↔ f y

open Classical in
noncomputable def volume (P : List E → Prop) : List E → ℕ
 | [] => if P [] then 1 else 0
 | a :: es => B * volume P es + volume (fun l => P (a :: l)) es

noncomputable def mass (v : List ℕ) (es : List E) := volume (mono v) es

theorem vol_congr {P Q : List E → Prop} {es : List E}
    (h : ∀ t, t ⊆ es → (P t ↔ Q t)) : volume P es = volume Q es := by
  induction es generalizing P Q with
  | nil =>
           classical
           simp only [volume]
           exact if_congr (h [] (by simp)) rfl rfl
  | cons a es ih =>
    rw [volume.eq_2, volume.eq_2]
    congr 1
    · rw [ih (P := P) (Q := Q) (fun t ht => h t (fun _ h => .tail _ (ht h)))]
    · exact ih fun t ht => h _ (List.cons_subset_cons _ ht)

theorem vol_perm {es fs : List E} (h : es.Perm fs) (P : List E → Prop)
    (hp : ∀ a b, a.Perm b → (P a ↔ P b)) : volume P es = volume P fs := by
  induction h generalizing P with
  | nil => rfl
  | cons a h ih =>
    rw [volume.eq_2, volume.eq_2, ih P hp, ih (fun t => P (a :: t)) (fun _ _ h => hp _ _ (h.cons _))]
  | swap a b es =>
    simp only [volume]
    rw [vol_congr (es := es) (P := fun t => P (b :: a :: t)) (Q := fun t => P (a :: b :: t))
      (fun t _ => hp _ _ (.swap _ _ _)), Nat.mul_add, Nat.mul_add]
    omega
  | trans _ _ ih ih' => exact (ih _ hp).trans (ih' _ hp)

theorem mass_perm {es fs : List E} (h : es.Perm fs) (v : List ℕ) :
    mass v es = mass v fs := by
  apply vol_perm h
  intro a b hab
  simp only [mono, hab.mem_iff]

theorem vol_map (P : List E → Prop) (g : E → E) (es : List E) :
    volume P (es.map g) = volume (fun l => P (l.map g)) es := by
  induction es generalizing P with
  | nil => rfl
  | cons a es ih => simp only [List.map_cons, volume, ih]

def sub (a b x : ℕ) := if x = a then b else x
def merge (a b : ℕ) := Prod.map (sub a b) (sub a b)

theorem cut_contract (a b : ℕ) (v : List ℕ) (es : List E) :
    mono v ((a,b)::es) ↔ mono (v.map (sub a b)) (es.map (merge a b)) := by
  constructor
  · intro h f hf x hx y hy
    obtain ⟨x,hx₀,rfl⟩ := List.mem_map.mp hx
    obtain ⟨y,hy₀,rfl⟩ := List.mem_map.mp hy
    apply h (f ∘ sub a b) _ x hx₀ y hy₀
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · simp [sub]
    · exact hf _ (List.mem_map_of_mem he)
  · intro h f hf x hx y hy
    have eq : f a ↔ f b := hf _ (.head _)
    have s (z) : f (sub a b z) ↔ f z := by
      unfold sub
      split
      · subst z; exact eq.symm
      · rfl
    rw [← s x, ← s y]
    apply h f _ _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hy)
    intro e he
    obtain ⟨e,he₀,rfl⟩ := List.mem_map.mp he
    exact (s e.1).trans ((hf _ (.tail _ he₀)).trans (s e.2).symm)

theorem mass_cons (v : List ℕ) (a b : ℕ) (es : List E) :
    mass v ((a,b)::es) =
      B * mass v es + mass (v.map (sub a b)) (es.map (merge a b)) := by
  unfold mass
  rw [volume, vol_map]
  congr 1
  exact vol_congr fun t _ => cut_contract _ _ _ _

def calcMass : ℕ → ℕ → List E → ℕ
 | 0,n,_ => if n ≤ 1 then 1 else 0
 | _+1,n,[] => if n ≤ 1 then 1 else 0
 | k+1,n,(a,b)::es => if a = b then (B+1)*calcMass k n es else
   B * calcMass k n es + calcMass k (n-1) (es.map (merge a b))

def Good (v : List ℕ) (es : List E) := ∀ e ∈ es, e.1 ∈ v ∧ e.2 ∈ v

theorem mass_nil (v : List ℕ) : mass v [] = if v.toFinset.card ≤ 1 then 1 else 0 := by
  classical
  have h : mono v [] ↔ v.toFinset.card ≤ 1 := by
    rw [Finset.card_le_one]
    constructor
    · intro h x hx y hy
      exact (h (x = ·) (by simp) _ (List.mem_toFinset.mp hx) _ (List.mem_toFinset.mp hy)).mp rfl
    · intro h f _ x hx y hy
      rw [h x (List.mem_toFinset.mpr hx) y (List.mem_toFinset.mpr hy)]
  simp [mass,volume,h]

theorem merge_card {a b : ℕ} {v : List ℕ} (ha : a ∈ v) (hb : b ∈ v) (h : a ≠ b) :
    (v.map (sub a b)).toFinset.card = v.toFinset.card - 1 := by
  have eq : (v.map (sub a b)).toFinset = v.toFinset.erase a := by
    ext x
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_erase]
    constructor
    · rintro ⟨y,hy,rfl⟩
      unfold sub
      split
      · exact ⟨h.symm,hb⟩
      · exact ⟨by assumption,hy⟩
    · rintro ⟨hx,hx'⟩
      exact ⟨x,hx',by simp [sub,hx]⟩
  rw [eq,Finset.card_erase_of_mem (List.mem_toFinset.mpr ha)]

theorem mass_calc {v : List ℕ} {es : List E} (h : Good v es) :
    mass v es = calcMass es.length v.toFinset.card es := by
  generalize hk : es.length = k
  induction k generalizing v es with
  | zero => simp only [List.length_eq_zero_iff] at hk; subst es; rw [mass_nil,calcMass]
  | succ k ih =>
    rcases es with _ | ⟨⟨a,b⟩,es⟩
    · simp at hk
    simp only [List.length_cons,Nat.succ.injEq] at hk
    have h' : Good v es := fun e he => h e (.tail _ he)
    obtain ⟨ha,hb⟩ := h _ (.head _)
    rw [calcMass, mass_cons,ih h' hk]
    split
    next he =>
      subst b
      have u : sub a a = id := by funext i; simp [sub,eq_comm]
      have w : merge a a = id := by funext ⟨x,y⟩; simp [merge,u]
      rw [w,u,List.map_id,List.map_id,ih h' hk, Nat.add_mul,one_mul]
    next he =>
      have ok : Good (v.map (sub a b)) (es.map (merge a b)) := by
        intro e he
        obtain ⟨e,he₀,rfl⟩ := List.mem_map.mp he
        exact ⟨List.mem_map_of_mem (h' _ he₀).1, List.mem_map_of_mem (h' _ he₀).2⟩
      rw [ih ok (by simpa using hk),merge_card ha hb he]

end

/- Connect the list computation to the original labeled powerset. Every
coefficient is at most 2^14, so the base-2^16 digits are exact. -/

section

variable {n m : ℕ}

open Classical in
theorem weighted {α : Type} [DecidableEq α] (L : List α) (hl : L.Nodup)
    (g : α → E) (P : List E → Prop) (Q : Finset α → Prop)
    (h : ∀ t : List α, P (t.map g) ↔ Q t.toFinset) :
    volume P (L.map g) =
      ∑ S ∈ L.toFinset.powerset, if Q S then B^(L.length - S.card) else 0 := by
  induction L generalizing P Q with
  | nil =>
    have h0 : P [] ↔ Q ∅ := by simpa using h []
    simp only [List.map_nil,volume.eq_1,List.toFinset_nil,Finset.powerset_empty,
      Finset.sum_singleton,Finset.card_empty,List.length_nil,Nat.sub_zero,pow_zero]
    exact if_congr h0 rfl rfl
  | cons a t ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hl
    rw [List.map_cons,volume.eq_2,ih ht P Q h,
      ih ht (fun l => P (g a :: l)) (fun S => Q (insert a S)) (fun l => by
        simpa only [List.map_cons,List.toFinset_cons] using h (a::l)),
      List.toFinset_cons,Finset.sum_powerset_insert (by simpa using ha),Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro S hs
      have le := Finset.card_le_card (Finset.mem_powerset.mp hs)
      rw [List.toFinset_card_of_nodup ht] at le
      rw [List.length_cons,show t.length+1-S.card = t.length-S.card+1 by omega,pow_succ']
      split <;> simp
    · apply Finset.sum_congr rfl
      intro S hs
      have hn : a ∉ S := fun h => ha (List.mem_toFinset.mp ((Finset.mem_powerset.mp hs) h))
      simp only [Finset.card_insert_of_notMem hn,List.length_cons,Nat.add_sub_add_right]

theorem key_iff (x y : ℕ) (f : ℕ → Prop) :
    (f (key x y).1 ↔ f (key x y).2) ↔ (f x ↔ f y) := by
  rcases le_total x y with h|h
  · simp [key,min_eq_left h,max_eq_right h]
  · simp [key,min_eq_right h,max_eq_left h,iff_comm]

def lab (G : MultiGraph n m) (p : Equiv.Perm (Fin n)) (i : Fin m) : E :=
  key (p (G i).1).val (p (G i).2).val

theorem connected_mono (G : MultiGraph n m) (p : Equiv.Perm (Fin n))
    (t : List (Fin m)) :
    mono (List.range n) (t.map (lab G p)) ↔ ConnectedWith G t.toFinset := by
  have label (i) (f : ℕ → Prop) :
      (f (lab G p i).1 ↔ f (lab G p i).2) ↔ (f (p (G i).1).val ↔ f (p (G i).2).val) :=
    key_iff _ _ _
  constructor
  · intro h a b
    let R (x y : Fin n) := ∃ i ∈ t.toFinset, Endpoints (G i) x y
    let F (i : ℕ) := ∃ x, (p x).val = i ∧ Relation.ReflTransGen R a x
    have e (x) : F (p x).val ↔ Relation.ReflTransGen R a x := by
      constructor
      · rintro ⟨y,hy,r⟩
        rwa [p.injective (Fin.ext hy)] at r
      · exact fun r => ⟨x,rfl,r⟩
    have hf : ∀ i ∈ t.map (lab G p), F i.1 ↔ F i.2 := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      rw [label,e,e]
      exact ⟨fun r => r.tail ⟨j,List.mem_toFinset.mpr hj,.inl rfl⟩,
        fun r => r.tail ⟨j,List.mem_toFinset.mpr hj,.inr rfl⟩⟩
    exact (e b).mp ((h F hf _ (List.mem_range.mpr (p a).isLt) _
      (List.mem_range.mpr (p b).isLt)).mp ((e a).mpr .refl))
  · intro h f hf x hx y hy
    have aux (a b) : f (p a).val ↔ f (p b).val := by
      induction h a b with
      | refl => rfl
      | tail _ step ih =>
        obtain ⟨i,hi,he⟩ := step
        have e := (label i f).mp (hf _ (List.mem_map_of_mem (List.mem_toFinset.mp hi)))
        apply ih.trans
        rcases he with he|he
        · rw [he] at e; exact e
        · rw [he] at e; exact e.symm
    simpa using aux (p.symm ⟨x,List.mem_range.mp hx⟩) (p.symm ⟨y,List.mem_range.mp hy⟩)

theorem digits_sum {α : Type} (S : Finset α) (f : α → ℕ) (h : S.card < B) (r : ℕ) :
    dig (∑ i ∈ S, B ^ f i) r = (S.filter (fun i => f i = r)).card := by
  have pos : 0 < B := by decide
  have bound : ∑ i ∈ S, B ^ f i % B^r < B^r := by
    cases r with
    | zero => simp [Nat.mod_one]
    | succ r =>
      calc
        _ ≤ ∑ _i ∈ S, B^r := by
          apply Finset.sum_le_sum
          intro i _
          by_cases e : f i ≤ r
          · exact (Nat.mod_le _ _).trans (Nat.pow_le_pow_right pos e)
          · rw [Nat.mod_eq_zero_of_dvd (pow_dvd_pow B (show r+1 ≤ f i by omega))]
            exact Nat.zero_le _
        _ < _ := by
          rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,pow_succ']
          exact Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos pos)
  have hs : ∑ i ∈ S, B ^ f i =
      (∑ i ∈ S, B ^ f i % B^r) + B^r * ∑ i ∈ S, B ^ f i / B^r := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (Nat.mod_add_div _ _).symm
  unfold dig
  rw [hs,Nat.add_mul_div_left _ _ (Nat.pow_pos pos),Nat.div_eq_of_lt bound,zero_add]
  have d (i) : B ^ f i / B ^ r % B = if f i = r then 1 else 0 := by
    rcases lt_trichotomy (f i) r with e|e|e
    · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < B) e),Nat.zero_mod,if_neg e.ne]
    · rw [e,Nat.div_self (Nat.pow_pos pos),if_pos rfl]; rfl
    · have ex : f i = r + (f i-r-1+1) := by omega
      rw [if_neg e.ne',ex,pow_add,Nat.mul_div_cancel_left _ (Nat.pow_pos pos),pow_succ,
        Nat.mul_mod_left]
  have modsum : ∀ s : Finset α, (∑ i ∈ s, B ^ f i / B ^ r) % B =
      (∑ i ∈ s, if f i = r then 1 else 0) % B := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha,Finset.sum_insert ha,Nat.add_mod,d,ih,
        Nat.add_mod_mod]
  rw [modsum,← Finset.card_filter, Nat.mod_eq_of_lt ((Finset.card_filter_le _ _).trans_lt h)]

def edges (G : MultiGraph n m) (p : Equiv.Perm (Fin n)) :=
  (List.finRange m).map (lab G p)

theorem edges_good (G : MultiGraph n m) (p : Equiv.Perm (Fin n)) :
    Good (List.range n) (edges G p) := by
  intro e he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  simp only [List.mem_range,lab,key]
  exact ⟨lt_of_le_of_lt (min_le_left _ _) (p (G i).1).isLt,
    max_lt (p (G i).1).isLt (p (G i).2).isLt⟩

theorem decode (G : MultiGraph n m) (p : Equiv.Perm (Fin n)) (hm : m ≤ 14) (k : ℕ) (hk : k ≤ m) :
    cnt G k = dig (mass (List.range n) (edges G p)) (m-k) := by
  classical
  have hu : (List.finRange m).toFinset = Finset.univ := by ext; simp
  have hw := weighted _ (List.nodup_finRange m) (lab G p) (mono (List.range n)) (ConnectedWith G)
    (connected_mono G p)
  rw [hu,List.length_finRange,← Finset.sum_filter] at hw
  unfold mass edges
  rw [hw,digits_sum]
  · unfold cnt
    congr 1
    ext s
    have hs := Finset.card_le_univ s
    simp only [Fintype.card_fin] at hs
    simp only [Finset.mem_filter]
    have : m-s.card = m-k ↔ s.card = k := by omega
    rw [this]
    tauto
  · apply lt_of_le_of_lt (Finset.card_filter_le _ _)
    rw [Finset.card_powerset,Finset.card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hm) (by decide)

theorem cnt_code (G : MultiGraph n m) (p : Equiv.Perm (Fin n)) (hm : m ≤ 14)
    (es : List E) (he : (edges G p).Perm es) {a : ℕ} (h : calcMass m n es = a) :
    ∀ k ≤ m, cnt G k = dig a (m-k) := by
  intro k hk
  rw [decode G p hm k hk,mass_perm he,mass_calc]
  · have hl : es.length = m := he.length_eq.symm.trans (by simp [edges])
    rw [hl,List.toFinset_card_of_nodup List.nodup_range,List.length_range,h]
  · exact fun e he' => edges_good G p e (he.mem_iff.mpr he')

theorem connected_of_code {G : MultiGraph n m} {a : ℕ}
    (h : ∀ k ≤ m, cnt G k = dig a (m-k)) (h0 : dig a 0 = 1) :
    ConnectedWith G Finset.univ := by
  classical
  have h' := h m le_rfl
  rw [Nat.sub_self,h0] at h'
  have hp : 0 < cnt G m := by omega
  unfold cnt at hp
  obtain ⟨s,hs⟩ := Finset.card_pos.mp hp
  obtain ⟨_,hcard,hc⟩ := Finset.mem_filter.mp hs
  have : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hcard)
  rwa [this] at hc

def fast : ℕ → ℕ → List E → ℕ
 | 0,n,_ => if n ≤ 1 then 1 else 0
 | _+1,n,[] => if n ≤ 1 then 1 else 0
 | k+1,n,(a,b)::es => if n > k+2 then 0 else
    if a = b then (B+1)*fast k n es else
      B * fast k n es + fast k (n-1) (es.map (merge a b))

theorem tooFew (k n : ℕ) (es : List E) (h : k+1 < n) : calcMass k n es = 0 := by
  induction k generalizing n es with
  | zero => simp [calcMass,show ¬n ≤ 1 by omega]
  | succ k ih =>
    rcases es with _|⟨⟨a,b⟩,es⟩
    · simp [calcMass,show ¬n ≤ 1 by omega]
    · rw [calcMass, ih _ _ (by omega),ih (n-1) _ (by omega)]
      simp

theorem fast_eq (k n : ℕ) (es : List E) : calcMass k n es = fast k n es := by
  induction k generalizing n es with
  | zero => rfl
  | succ k ih =>
    rcases es with _|⟨⟨a,b⟩,es⟩
    · rfl
    · rw [fast]
      split
      · exact tooFew _ _ _ (by omega)
      · rw [calcMass, ih, ih]

theorem byEval {G : MultiGraph n m} {a : ℕ} (hm : m ≤ 14)
    (es : List E) (he : edges G (Equiv.refl _) = es) (h : fast m n es = a) :
    ∀ k ≤ m, cnt G k = dig a (m-k) :=
  cnt_code G _ hm es (List.Perm.of_eq he) ((fast_eq _ _ _).trans h)

end

section

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem code1 : ∀ k ≤ 6, cnt J1 k = dig 79235416345888816038194577409 (6-k) := by
  apply byEval (by decide) [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
  · decide +kernel
  · decide +kernel

theorem connected1 : ConnectedWith J1 Finset.univ :=
  connected_of_code code1 (by decide)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem code2 : ∀ k ≤ 7, cnt J2 k = dig 554622525687708164661690433537 (7-k) := by
  apply byEval (by decide) [(0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1)]
  · decide +kernel
  · decide +kernel

theorem connected2 : ConnectedWith J2 Finset.univ :=
  connected_of_code code2 (by decide)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem code3 : ∀ k ≤ 8, cnt J3 k = dig 1663856696085098127318481108993 (8-k) := by
  apply byEval (by decide) [(0, 1), (0, 1), (0, 1), (0, 2), (0, 2), (0, 2), (1, 2), (1, 2)]
  · decide +kernel
  · decide +kernel

theorem connected3 : ConnectedWith J3 Finset.univ :=
  connected_of_code code3 (by decide)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem code4 : ∀ k ≤ 9, cnt J4 k = dig 4040772899132517579560130772993 (9-k) := by
  apply byEval (by decide) [(0, 1), (0, 1), (0, 2), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 3)]
  · decide +kernel
  · decide +kernel

theorem connected4 : ConnectedWith J4 Finset.univ :=
  connected_of_code code4 (by decide)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem code5 : ∀ k ≤ 10, cnt J5 k = dig 9903788699596612959170716106753 (10-k) := by
  apply byEval (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
  · decide +kernel
  · decide +kernel

theorem connected5 : ConnectedWith J5 Finset.univ :=
  connected_of_code code5 (by decide)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem code6 : ∀ k ≤ 11, cnt J6 k = dig 17826781456111183941517359906817 (11-k) := by
  apply byEval (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 5), (3, 4), (3, 5), (4, 5)]
  · decide +kernel
  · decide +kernel

theorem connected6 : ConnectedWith J6 Finset.univ :=
  connected_of_code code6 (by decide)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem code6b : ∀ k ≤ 11, cnt J6b k = dig 17747555711467005577255874920449 (11-k) := by
  apply byEval (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]
  · decide +kernel
  · decide +kernel

theorem connected6b : ConnectedWith J6b Finset.univ :=
  connected_of_code code6b (by decide)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem code7 : ∀ k ≤ 12, cnt J7 k = dig 34227306077175574089955900391425 (12-k) := by
  apply byEval (by decide) [(0, 1), (0, 3), (0, 4), (0, 5), (1, 2), (1, 6), (2, 3), (2, 4), (2, 5), (3, 6), (4, 6), (5, 6)]
  · decide +kernel
  · decide +kernel

theorem connected7 : ConnectedWith J7 Finset.univ :=
  connected_of_code code7 (by decide)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem code8 : ∀ k ≤ 13, cnt J8 k = dig 57045423083900886708901542428673 (13-k) := by
  apply byEval (by decide) [(0, 1), (0, 3), (0, 4), (1, 2), (1, 5), (2, 3), (2, 4), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)]
  · decide +kernel
  · decide +kernel

theorem connected8 : ConnectedWith J8 Finset.univ :=
  connected_of_code code8 (by decide)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem code9 : ∀ k ≤ 14, cnt J9 k = dig 95075545558343070455266282438657 (14-k) := by
  apply byEval (by decide) [(0, 1), (0, 3), (0, 4), (0, 5), (1, 2), (1, 6), (2, 3), (2, 7), (3, 8), (4, 6), (4, 7), (5, 7), (5, 8), (6, 8)]
  · decide +kernel
  · decide +kernel

theorem connected9 : ConnectedWith J9 Finset.univ :=
  connected_of_code code9 (by decide)

end

/- Transfer subdivisions along arbitrary vertex and edge relabelings. A loop
can be replaced by a copy of an edge from a minimal connected set. -/

section

variable {n m : ℕ}

def Goal (G : MultiGraph n m) :=
  BalancedWeakSubdivision G ∨ ∃ J : MultiGraph n m, ConnectedWith J Finset.univ ∧
    (∀ k ≤ m, cnt G k ≤ cnt J k) ∧ ∃ k ≤ m, cnt G k < cnt J k

theorem key_swap (a b : ℕ) : key b a = key a b := by simp [key,min_comm,max_comm]

theorem lab_eq {G : MultiGraph n m} {p : Equiv.Perm (Fin n)} {i : Fin m}
    {a b : Fin n} (h : Endpoints (G i) a b) :
    lab G p i = key (p a).val (p b).val := by
  unfold lab
  rcases h with h|h
  · rw [h]
  · rw [h]; exact key_swap _ _

theorem matchEdges {F H : Fin m → E}
    (h : ((List.finRange m).map F).Perm ((List.finRange m).map H)) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i, H (σ i) = F i := by
  have aux (f : Fin m → E) (a : E) :
      ((List.finRange m).map f).count a = Fintype.card {i // f i = a} := by
    rw [Fintype.card_subtype, List.count_eq_countP,List.countP_map,List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _),List.toFinset_filter]
    congr 1
    ext; simp
  have eq (a : E) : Fintype.card {i // F i = a} = Fintype.card {i // H i = a} :=
    (aux F a).symm.trans ((h.count_eq a).trans (aux H a))
  let e (a : E) := Fintype.equivOfCardEq (eq a)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

theorem transport {G J : MultiGraph n m} (b : BalancedWeakSubdivision J)
    {p q : Equiv.Perm (Fin n)} (h : (edges J p).Perm (edges G q)) :
    BalancedWeakSubdivision G := by
  obtain ⟨σ,hσ⟩ := matchEdges h
  obtain ⟨l,v,e,h1,h2,h3,h4,h5⟩ := b
  let w := p.trans q.symm
  refine ⟨l,w ∘ v,e.trans σ,h1,h2,w.surjective.comp h3,?_,?_⟩
  · intro x y
    simp only [Function.comp_apply,w.injective.eq_iff,h4]
  · intro i
    have aux {a b : Fin n} (hi : Endpoints (J (e i)) a b) :
        Endpoints (G (σ (e i))) (w a) (w b) := by
      have he := (hσ (e i)).trans (lab_eq hi (p := p))
      change key _ _ = _ at he
      have hh : Endpoints (q (G (σ (e i))).1,q (G (σ (e i))).2) (p a) (p b) :=
        key_eq he
      simpa only [Endpoints, Prod.mk.injEq,w,Equiv.trans_apply,← Equiv.eq_symm_apply,
        Prod.ext_iff] using hh
    exact aux (h5 i)

theorem loops {G : MultiGraph n m} (hc : ConnectedWith G Finset.univ)
    (hn : 2 ≤ n) {i : Fin m} (hi : (G i).1 = (G i).2) : Goal G := by
  classical
  let L := (Finset.univ : Finset (Fin m)).powerset.filter (ConnectedWith G)
  obtain ⟨T,hT,hmin⟩ := L.exists_min_image Finset.card
    ⟨Finset.univ,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rfl),hc⟩⟩
  have ht := (Finset.mem_filter.mp hT).2
  have ht' : T.Nonempty := by
    by_contra hem
    have h := ht ⟨0,by omega⟩ ⟨1,by omega⟩
    rcases h.cases_tail with h|⟨_,_,j,hj,_⟩
    · exact absurd (congrArg Fin.val h) (by change (1:ℕ) ≠ 0; decide)
    · exact hem ⟨j,hj⟩
  obtain ⟨j,hj⟩ := ht'
  let J := Function.update G i (G j)
  have mono' (S) (hS : ConnectedWith G S) : ConnectedWith J S := by
    intro a b
    induction hS a b with
    | refl => exact .refl
    | tail _ step ih =>
      obtain ⟨k,hk,e⟩ := step
      by_cases h : k = i
      · subst k
        rcases e with e|e <;> rw [e] at hi <;> simp only at hi <;> subst_vars <;> exact ih
      · exact ih.tail ⟨k,hk,by simpa [J,h] using e⟩
  have hni : i ∉ T := by
    intro hit
    have hm : ConnectedWith G (T.erase i) := by
      intro a b
      induction ht a b with
      | refl => exact .refl
      | tail _ step ih =>
        obtain ⟨k,hk,e⟩ := step
        by_cases h : k = i
        · subst k
          rcases e with e|e <;> rw [e] at hi <;> simp only at hi <;> subst_vars <;> exact ih
        · exact ih.tail ⟨k,Finset.mem_erase.mpr ⟨h,hk⟩,e⟩
    exact (Finset.card_erase_lt_of_mem hit).not_ge
      (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),hm⟩))
  let U := insert i (T.erase j)
  have hu : U.card = T.card := by
    rw [show U = insert i (T.erase j) from rfl,Finset.card_insert_of_notMem
      (fun h => hni (Finset.mem_of_mem_erase h)),Finset.card_erase_add_one hj]
  have ju : ConnectedWith J U := by
    intro a b
    induction ht a b with
    | refl => exact .refl
    | tail _ step ih =>
      obtain ⟨k,hk,e⟩ := step
      by_cases h : k = j
      · subst k
        exact ih.tail ⟨i,Finset.mem_insert_self _ _,by simpa [J] using e⟩
      · have hki : k ≠ i := by rintro rfl; contradiction
        exact ih.tail ⟨k,Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h,hk⟩),by simpa [J,hki] using e⟩
  have sub (k : ℕ) :
      ((Finset.univ : Finset (Fin m)).powerset.filter fun s => s.card = k ∧ ConnectedWith G s) ⊆
      ((Finset.univ : Finset (Fin m)).powerset.filter fun s => s.card = k ∧ ConnectedWith J s) :=
    fun s hs => by
      obtain ⟨hs,he,h⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨hs,he,mono' _ h⟩
  refine .inr ⟨J,mono' _ hc,fun k _ => Finset.card_le_card (sub k),
    T.card,by simpa using Finset.card_le_univ T,Finset.card_lt_card ⟨sub _,?_⟩⟩
  intro incl
  have gu := (Finset.mem_filter.mp (incl (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ U),hu,ju⟩))).2.2
  have ge : ConnectedWith G (T.erase j) := by
    intro a b
    induction gu a b with
    | refl => exact .refl
    | tail _ step ih =>
      obtain ⟨k,hk,e⟩ := step
      rcases Finset.mem_insert.mp hk with h|h
      · subst k
        rcases e with e|e <;> rw [e] at hi <;> simp only at hi <;> subst_vars <;> exact ih
      · exact ih.tail ⟨k,h,e⟩
  exact (Finset.card_erase_lt_of_mem hj).not_ge
    (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),ge⟩))

end

/- For up to four vertices enumerate multiplicities for each possible
nonloop pair. A tied profile must be in the checked orbit of a contender. -/

section

variable {n m : ℕ}

def Better (m a b : ℕ) : Bool :=
  (List.range (m+1)).all (fun r => dig a r ≤ dig b r) && a != b &&
  (List.range (m+1)).any (fun r => dig a r < dig b r)

theorem win {G J : MultiGraph n m} {a b : ℕ} (hj : ConnectedWith J Finset.univ)
    (eg : ∀ k ≤ m, cnt G k = dig a (m-k)) (ej : ∀ k ≤ m, cnt J k = dig b (m-k))
    (h : Better m a b = true) : Goal G := by
  simp only [Better,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨⟨le,_⟩,r,hr,lt⟩ := h
  refine .inr ⟨J,hj,?_,m-r,by omega,?_⟩
  · intro k hk
    rw [eg _ hk,ej _ hk]
    exact le _ (by omega)
  · rw [eg _ (by omega),ej _ (by omega),Nat.sub_sub_self (by omega : r ≤ m)]
    exact lt

def Table (n m b : ℕ) (good : List (List E)) (es : List E) : Bool :=
  good.contains es || Better m (fast m n es) b

theorem table_ok {G J : MultiGraph n m} {p : Equiv.Perm (Fin n)} {es : List E}
    {b : ℕ} {good : List (List E)} (hm : m ≤ 14)
    (hj : ConnectedWith J Finset.univ) (ej : ∀ k ≤ m, cnt J k = dig b (m-k))
    (bal : ∀ T ∈ good, ∃ K : MultiGraph n m, BalancedWeakSubdivision K ∧
      ∃ q, (edges K q).Perm T)
    (he : (edges G p).Perm es) (h : Table n m b good es) : Goal G := by
  rw [Table,Bool.or_eq_true] at h
  rcases h with h|h
  · obtain ⟨K,hk,q,hT⟩ := bal es (by simpa using h)
    exact .inl (transport hk (hT.trans he.symm))
  · exact win hj (cnt_code G p hm es he (fast_eq _ _ _)) ej h

def enumerate (test : List E → Bool) : List E → ℕ → List E → Bool
 | [], m, xs => m != 0 || test xs
 | e::l, m, xs => (List.range (m+1)).all fun x =>
      enumerate test l (m-x) (List.replicate x e ++ xs)

theorem enum_complete (test : List E → Bool) (L : List E) (es xs : List E) (h : es ⊆ L)
    (ht : enumerate test L es.length xs) :
    ∃ T, (es ++ xs).Perm T ∧ test T := by
  induction L generalizing es xs with
  | nil =>
    have he : es = [] := List.eq_nil_of_subset_nil h
    subst es
    simp [enumerate] at ht
    exact ⟨xs,by simp,ht⟩
  | cons e L ih =>
    let f := es.filter (· == e)
    let t := es.filter (fun a => !(a == e))
    have hf : f = List.replicate f.length e := by
      apply List.eq_replicate_iff.mpr
      exact ⟨rfl,fun a ha => by simpa using (List.mem_filter.mp ha).2⟩
    have hp : (f ++ t).Perm es := List.filter_append_perm (· == e) es
    have hl := hp.length_eq
    rw [List.length_append] at hl
    have hs : t ⊆ L := by
      intro a ha
      obtain ⟨he,hn⟩ := List.mem_filter.mp ha
      exact (List.mem_cons.mp (h he)).resolve_left (by simpa using hn)
    rw [enumerate,List.all_eq_true] at ht
    have hh := ht f.length (List.mem_range.mpr (by omega))
    rw [show es.length - f.length = t.length by omega,← hf] at hh
    obtain ⟨T,hT,ht'⟩ := ih t _ hs hh
    refine ⟨T,?_,ht'⟩
    rw [← List.append_assoc] at hT
    exact ((hp.symm.trans List.perm_append_comm).append_right _).trans hT

def Proper (G : MultiGraph n m) := ∀ i, (G i).1 ≠ (G i).2

theorem noLoops {G : MultiGraph n m} (hc : ConnectedWith G Finset.univ)
    (hn : 2 ≤ n) (cont : Proper G → Goal G) : Goal G := by
  classical
  by_cases h : Proper G
  · exact cont h
  unfold Proper at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact loops hc hn (not_not.mp hi)

theorem supported {G : MultiGraph n m} (h : Proper G)
    (p : Equiv.Perm (Fin n)) {L : List E}
    (hl : ∀ a b : Fin n, a ≠ b → key a.val b.val ∈ L) : edges G p ⊆ L := by
  intro e he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  exact hl _ _ (p.injective.ne (h i))

theorem allCases {G J : MultiGraph n m} {b : ℕ} (hm : m ≤ 14)
    (hj : ConnectedWith J Finset.univ) (ej : ∀ k ≤ m, cnt J k = dig b (m-k))
    (L : List E) (good : List (List E))
    (bal : ∀ T ∈ good, ∃ K : MultiGraph n m, BalancedWeakSubdivision K ∧
      ∃ q, (edges K q).Perm T)
    (hl : ∀ a b : Fin n, a ≠ b → key a.val b.val ∈ L)
    (ht : enumerate (Table n m b good) L m []) (h : Proper G) : Goal G := by
  obtain ⟨T,hT,ht'⟩ := enum_complete (Table n m b good) L _ []
    (supported h (Equiv.refl _) hl) (by simpa only [edges,List.length_map,List.length_finRange] using ht)
  rw [List.append_nil] at hT
  exact table_ok hm hj ej bal hT ht'

theorem one (G : MultiGraph 1 6) : Goal G := by
  have he : G = J1 := Subsingleton.elim _ _
  exact .inl (he.symm ▸ balanced1)

def permOf {n : ℕ} [NeZero n] (a b : List (Fin n))
    (ha : ∀ i : Fin n, b[(a[i.val]?.getD 0).val]?.getD 0 = i)
    (hb : ∀ i : Fin n, a[(b[i.val]?.getD 0).val]?.getD 0 = i) : Equiv.Perm (Fin n) :=
  ⟨fun i => a[i.val]?.getD 0,fun i => b[i.val]?.getD 0,ha,hb⟩

end

section

def orbit2 : List (List E) := [
  [(0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1)]]

theorem orbitOK2 : ∀ T ∈ orbit2, ∃ K : MultiGraph 2 7, BalancedWeakSubdivision K ∧
    ∃ q, (edges K q).Perm T := by
  intro T hT
  simp only [orbit2,List.mem_cons,List.not_mem_nil,or_false] at hT
  rcases hT with rfl
  · refine ⟨J2,balanced2,permOf [0, 1] [0, 1] (by decide) (by decide),?_⟩
    decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem check2 : enumerate (Table 2 7 554622525687708164661690433537 orbit2) [(0, 1)] 7 [] := by
  decide +kernel

theorem budget2 (G : MultiGraph 2 7) (h : ConnectedWith G Finset.univ) : Goal G := by
  apply noLoops h (by decide)
  exact allCases (by decide) connected2 code2 [(0, 1)] orbit2
    orbitOK2 (by decide) check2

end

section

def orbit3 : List (List E) := [
  [(1, 2), (1, 2), (0, 2), (0, 2), (0, 2), (0, 1), (0, 1), (0, 1)],
  [(1, 2), (1, 2), (1, 2), (0, 2), (0, 2), (0, 1), (0, 1), (0, 1)],
  [(1, 2), (1, 2), (1, 2), (0, 2), (0, 2), (0, 2), (0, 1), (0, 1)]]

theorem orbitOK3 : ∀ T ∈ orbit3, ∃ K : MultiGraph 3 8, BalancedWeakSubdivision K ∧
    ∃ q, (edges K q).Perm T := by
  intro T hT
  simp only [orbit3,List.mem_cons,List.not_mem_nil,or_false] at hT
  rcases hT with rfl | rfl | rfl
  · refine ⟨J3,balanced3,permOf [0, 1, 2] [0, 1, 2] (by decide) (by decide),?_⟩
    decide +kernel
  · refine ⟨J3,balanced3,permOf [1, 0, 2] [1, 0, 2] (by decide) (by decide),?_⟩
    decide +kernel
  · refine ⟨J3,balanced3,permOf [2, 0, 1] [1, 2, 0] (by decide) (by decide),?_⟩
    decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem check3 : enumerate (Table 3 8 1663856696085098127318481108993 orbit3) [(0, 1), (0, 2), (1, 2)] 8 [] := by
  decide +kernel

theorem budget3 (G : MultiGraph 3 8) (h : ConnectedWith G Finset.univ) : Goal G := by
  apply noLoops h (by decide)
  exact allCases (by decide) connected3 code3 [(0, 1), (0, 2), (1, 2)] orbit3
    orbitOK3 (by decide) check3

end

section

def orbit4 : List (List E) := [
  [(2, 3), (2, 3), (1, 3), (1, 2), (0, 3), (0, 2), (0, 2), (0, 1), (0, 1)],
  [(2, 3), (2, 3), (1, 3), (1, 2), (0, 3), (0, 3), (0, 2), (0, 1), (0, 1)],
  [(2, 3), (1, 3), (1, 3), (1, 2), (0, 3), (0, 2), (0, 2), (0, 1), (0, 1)],
  [(2, 3), (1, 3), (1, 3), (1, 2), (0, 3), (0, 3), (0, 2), (0, 2), (0, 1)],
  [(2, 3), (1, 3), (1, 2), (1, 2), (0, 3), (0, 3), (0, 2), (0, 1), (0, 1)],
  [(2, 3), (1, 3), (1, 2), (1, 2), (0, 3), (0, 3), (0, 2), (0, 2), (0, 1)],
  [(2, 3), (2, 3), (1, 3), (1, 2), (1, 2), (0, 3), (0, 2), (0, 1), (0, 1)],
  [(2, 3), (2, 3), (1, 3), (1, 3), (1, 2), (0, 3), (0, 2), (0, 1), (0, 1)],
  [(2, 3), (1, 3), (1, 3), (1, 2), (1, 2), (0, 3), (0, 3), (0, 2), (0, 1)],
  [(2, 3), (1, 3), (1, 3), (1, 2), (1, 2), (0, 3), (0, 2), (0, 2), (0, 1)],
  [(2, 3), (2, 3), (1, 3), (1, 3), (1, 2), (0, 3), (0, 2), (0, 2), (0, 1)],
  [(2, 3), (2, 3), (1, 3), (1, 2), (1, 2), (0, 3), (0, 3), (0, 2), (0, 1)]]

theorem orbitOK4 : ∀ T ∈ orbit4, ∃ K : MultiGraph 4 9, BalancedWeakSubdivision K ∧
    ∃ q, (edges K q).Perm T := by
  intro T hT
  simp only [orbit4,List.mem_cons,List.not_mem_nil,or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨J4,balanced4,permOf [0, 1, 2, 3] [0, 1, 2, 3] (by decide) (by decide),?_⟩
    decide +kernel
  · refine ⟨J4,balanced4,permOf [0, 1, 3, 2] [0, 1, 3, 2] (by decide) (by decide),?_⟩
    decide +kernel
  · refine ⟨J4,balanced4,permOf [0, 2, 1, 3] [0, 2, 1, 3] (by decide) (by decide),?_⟩
    decide +kernel
  · refine ⟨J4,balanced4,permOf [0, 2, 3, 1] [0, 3, 1, 2] (by decide) (by decide),?_⟩
    decide +kernel
  · refine ⟨J4,balanced4,permOf [0, 3, 1, 2] [0, 2, 3, 1] (by decide) (by decide),?_⟩
    decide +kernel
  · refine ⟨J4,balanced4,permOf [0, 3, 2, 1] [0, 3, 2, 1] (by decide) (by decide),?_⟩
    decide +kernel
  · refine ⟨J4,balanced4,permOf [1, 0, 2, 3] [1, 0, 2, 3] (by decide) (by decide),?_⟩
    decide +kernel
  · refine ⟨J4,balanced4,permOf [1, 0, 3, 2] [1, 0, 3, 2] (by decide) (by decide),?_⟩
    decide +kernel
  · refine ⟨J4,balanced4,permOf [1, 2, 3, 0] [3, 0, 1, 2] (by decide) (by decide),?_⟩
    decide +kernel
  · refine ⟨J4,balanced4,permOf [1, 3, 2, 0] [3, 0, 2, 1] (by decide) (by decide),?_⟩
    decide +kernel
  · refine ⟨J4,balanced4,permOf [2, 0, 3, 1] [1, 3, 0, 2] (by decide) (by decide),?_⟩
    decide +kernel
  · refine ⟨J4,balanced4,permOf [2, 1, 3, 0] [3, 1, 0, 2] (by decide) (by decide),?_⟩
    decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem check4 : enumerate (Table 4 9 4040772899132517579560130772993 orbit4) [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] 9 [] := by
  decide +kernel

theorem budget4 (G : MultiGraph 4 9) (h : ConnectedWith G Finset.univ) : Goal G := by
  apply noLoops h (by decide)
  exact allCases (by decide) connected4 code4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] orbit4
    orbitOK4 (by decide) check4

end

/- Coordinatewise upper bounds indexed by vertex and edge counts. For n=6,
m=11 the envelope combines maxima from two graphs. Strict improvements
from the structural reductions use the attainable 224-tree profile instead.
All arithmetic on digits, including the absence of carries, is checked below. -/

section

def lim (n m : ℕ) : ℕ := (([
    [0, 0, 0, 1, 262145, 34360066049, 4503664052273153, 442731146533455462401, 43522528560254160365682689, 4040772899132517579560130772993],
    [0, 0, 0, 0, 1, 327681, 51540000769, 6755485340860417, 830118120135978385409, 90671484082770472572878849, 9903788699596612959170716106753],
    [0, 0, 0, 0, 0, 1, 393217, 73014902785, 10133210831257601, 1494208225173276524545, 163208250754327275748589569, 17826783873981269914849418870785],
    [0, 0, 0, 0, 0, 0, 1, 458753, 98784772097, 14918315500175361, 2158298330210574663681, 279266900336866219585634305, 34227306077175574089955900391425],
    [0, 0, 0, 0, 0, 0, 0, 1, 524289, 128849608705, 21392274324324353, 3135985054830067122177, 473906466066933762222718977, 57045423083900886708901542428673],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 589825, 163209412609, 29836562280415233, 4537949144948987920385, 679426382620277041141710849, 95075545558343070455266282438657]] : List (List ℕ))[n-4]?.getD [])[m]?.getD 0

def target (n : ℕ) := if n = 6 then 17747555711467005577255874920449 else lim n (n+5)

def Cap (n m a : ℕ) := ∀ r < 15, dig a r ≤ dig (lim n m) r

def Strict (n m a : ℕ) :=
  Cap n m a ∧ (m = n+5 → (∀ r < 15, dig a r ≤ dig (target n) r) ∧
    dig a 6 < dig (target n) 6)

def shift (a r : ℕ) := if r = 0 then 0 else dig a (r-1)

theorem dig_shift (a r : ℕ) : dig (B*a) r = shift a r := by
  cases r with
  | zero => simp [dig,shift,Nat.mul_mod_right]
  | succ r => simp [dig,shift,pow_succ',Nat.mul_div_mul_left _ _ (by decide : 0 < B)]

theorem dig_add {a b k : ℕ} (h : ∀ r ≤ k, dig a r + dig b r < B) :
    dig (a+b) k = dig a k + dig b k := by
  have eq (i) (hi : i ≤ k) :
      (a+b) / B^i = a / B^i + b / B^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have e := h i (by omega)
      unfold dig at e
      simp only [pow_succ,← Nat.div_div_eq_div_mul,ih (by omega)]
      generalize a / B^i = x, b / B^i = y at *
      have hxy : x+y = x%B+y%B + B*(x/B+y/B) := by
        have h1 := Nat.mod_add_div x B
        have h2 := Nat.mod_add_div y B
        rw [Nat.mul_add]
        omega
      rw [hxy,Nat.add_mul_div_left _ _ (by decide : 0 < B), Nat.div_eq_of_lt e,zero_add]
  unfold dig
  rw [eq k le_rfl,Nat.add_mod]
  exact Nat.mod_eq_of_lt (h k le_rfl)

def Test (n m : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ r : Fin 15, f r ≤ dig (lim n m) r ∧
    (m = n+5 → f r ≤ dig (target n) r ∧ (r.val = 6 → f r < dig (target n) r))

def inputs (n m : ℕ) : Prop :=
  Test n m (fun r => dig (lim n (m-1)) r + shift (lim n (m-1)) r) ∧
  (5 ≤ n →
  Test n m (fun r => dig (lim (n-1) (m-2)) r + shift (lim (n-1) (m-2)) r +
    shift (lim n (m-1)) r) ∧
  Test n m (fun r => dig (lim (n-1) (m-1)) r + shift (lim (n-1) (m-2)) r))

instance (n m) : Decidable (inputs n m) := by unfold inputs Test; infer_instance

set_option maxHeartbeats 10000000 in
theorem inputs_ok : ∀ n : Fin 10, 4 ≤ n.val → ∀ m : Fin 15,
    n.val ≤ m.val+1 → m.val ≤ n.val+5 → inputs n.val m.val := by decide +kernel

theorem getInputs {n m} (hn : 4 ≤ n) (hn' : n ≤ 9) (hm : n ≤ m+1) (hm' : m ≤ n+5) :
    inputs n m := inputs_ok ⟨n,by omega⟩ hn ⟨m,by omega⟩ hm hm'

theorem shift_cap {n m a} (h : Cap n m a) (r : ℕ) (hr : r < 15) :
    dig (B*a) r ≤ shift (lim n m) r := by
  rw [dig_shift]
  unfold shift
  split
  · exact le_rfl
  · exact h _ (by omega)

theorem bySum {n m a b} {f : ℕ → ℕ} (h : Test n m f)
    (h' : ∀ r < 15, dig a r + dig b r ≤ f r) : Strict n m (a+b) := by
  have upper (r) (hr : r < 15) : dig (a+b) r ≤ f r := by
    rw [dig_add]
    · exact h' r hr
    · intro i hi
      have hi' : i < 15 := by omega
      exact lt_of_le_of_lt ((h' i hi').trans (h ⟨i,hi'⟩).1) (Nat.mod_lt _ (by decide))
  exact ⟨fun r hr => (upper r hr).trans (h ⟨r,hr⟩).1,
    fun eq => ⟨fun r hr => (upper r hr).trans ((h ⟨r,hr⟩).2 eq).1,
      lt_of_le_of_lt (upper 6 (by decide)) (((h ⟨6,by decide⟩).2 eq).2 rfl)⟩⟩

theorem byLoop {n m a} (h : inputs n m) (ha : Cap n (m-1) a) : Strict n m (B*a+a) := by
  apply bySum h.1
  intro r hr
  rw [Nat.add_comm]
  exact Nat.add_le_add (ha _ hr) (shift_cap ha _ hr)

theorem byLow {n m a b} (hn : 5 ≤ n) (h : inputs n m)
    (ha : Cap n.pred (m-1) a) (hb : Cap n.pred (m-2) b) : Strict n m (B*b+a) := by
  apply bySum (h.2 hn).2
  intro r hr
  rw [Nat.add_comm]
  exact Nat.add_le_add (ha _ hr) (shift_cap hb _ hr)

theorem byParallel {n m a b} (hn : 5 ≤ n) (h : inputs n m)
    (ha : Cap (n-1) (m-2) a) (hb : Cap n (m-1) b) : Strict n m (B*b+(B*a+a)) := by
  have t := (h.2 hn).1
  have c (i) (hi : i < 15) : dig (B*a) i + dig a i ≤
      dig (lim (n-1) (m-2)) i + shift (lim (n-1) (m-2)) i :=
    Nat.add_comm _ _ ▸ Nat.add_le_add (ha _ hi) (shift_cap ha _ hi)
  apply bySum t
  intro r hr
  rw [Nat.add_comm,dig_add (a := B*a)]
  · exact Nat.add_le_add (c r hr) (shift_cap hb _ hr)
  · intro i hi
    have hi' : i < 15 := by omega
    exact lt_of_le_of_lt ((c i hi').trans ((Nat.le_add_right _ _).trans
      (t ⟨i,hi'⟩).1)) (Nat.mod_lt _ (by decide))

end

/- The upper bounds allow arbitrary vertex labels. After relabeling, separate
loops and parallel pairs. Contracting one member of a parallel pair turns
the other into a loop, giving a recurrence with three smaller terms. -/

section

variable {n m : ℕ} {v : List ℕ} {es : List E}

def ren (f : ℕ → ℕ) (e : E) := key (f e.1) (f e.2)

theorem mass_rename {w : List ℕ} {f : ℕ → ℕ}
    (h : Good v es) (hf : ∀ i ∈ v, f i ∈ w) (hs : ∀ j ∈ w, ∃ i ∈ v, f i = j)
    (hi : ∀ i ∈ v, ∀ j ∈ v, f i = f j → i = j) :
    mass v es = mass w (es.map (ren f)) := by
  unfold mass
  rw [vol_map]
  apply vol_congr
  intro t ht
  constructor
  · intro p g hg x hx y hy
    obtain ⟨a,ha,rfl⟩ := hs x hx
    obtain ⟨b,hb,rfl⟩ := hs y hy
    apply p (g ∘ f) _ a ha b hb
    intro e he
    exact (key_iff (f e.1) (f e.2) g).mp (hg _ (List.mem_map_of_mem he))
  · intro p g hg x hx y hy
    let F (a : ℕ) := ∃ i ∈ v, f i = a ∧ g i
    have e (i) (hi' : i ∈ v) : F (f i) ↔ g i := by
      constructor
      · rintro ⟨j,hj,hf',hj'⟩
        rwa [hi _ hj _ hi' hf'] at hj'
      · exact fun h => ⟨_,hi',rfl,h⟩
    rw [← e _ hx, ← e _ hy]
    apply p F _ _ (hf _ hx) _ (hf _ hy)
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact (key_iff _ _ _).mpr ((e _ (h b (ht hb)).1).trans ((hg _ hb).trans (e _ (h b (ht hb)).2).symm))

def Valid (n : ℕ) (es : List E) := ∀ e ∈ es, e.1 ≤ e.2 ∧ e.2 < n
def Ordered (n : ℕ) (es : List E) := ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n

theorem normalize (hv : v.toFinset.card = n) (h : Good v es) :
    ∃ T : List E, T.length = es.length ∧ Valid n T ∧ mass v es = mass (List.range n) T := by
  let p := Fintype.equivFinOfCardEq (α := ↥v.toFinset) (show Fintype.card ↥v.toFinset = n by rw [Fintype.card_coe,hv])
  let f (x : ℕ) := if hx : x ∈ v.toFinset then (p ⟨x,hx⟩).val else 0
  have hf (x) (hx : x ∈ v) : f x ∈ List.range n := by
    simp only [List.mem_range,f,dif_pos (List.mem_toFinset.mpr hx)]; exact Fin.isLt _
  refine ⟨es.map (ren f),List.length_map _, ?_,mass_rename h hf ?_ ?_⟩
  · intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    have h1 := List.mem_range.mp (hf _ (h _ ha).1)
    have h2 := List.mem_range.mp (hf _ (h _ ha).2)
    simp only [ren,key]
    omega
  · intro i hi
    obtain ⟨⟨x,hx⟩,he⟩ := p.surjective ⟨i,List.mem_range.mp hi⟩
    exact ⟨x,List.mem_toFinset.mp hx,by simp only [f,dif_pos hx,he]⟩
  · intro i hi j hj e
    simp only [f,dif_pos (List.mem_toFinset.mpr hi),dif_pos (List.mem_toFinset.mpr hj)] at e
    exact congrArg Subtype.val (p.injective (Fin.ext e))

theorem validEdges (G : MultiGraph n m) (p : Equiv.Perm (Fin n)) : Valid n (edges G p) := by
  intro e he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  simp only [lab,key]
  omega

def Upper (n m : ℕ) : Prop :=
  ∀ v : List ℕ, v.toFinset.card = n → ∀ es, es.length = m → Good v es → Cap n m (mass v es)

theorem cap_normalize (h : ∀ es, es.length = m → Valid n es →
    Cap n m (mass (List.range n) es)) : Upper n m := by
  intro v hv es he hg
  obtain ⟨T,hl,ht,hs⟩ := normalize hv hg
  rw [hs]
  exact h T (hl.trans he) ht

theorem mass_loop (v : List ℕ) (x : ℕ) (es : List E) :
    mass v ((x,x)::es) = B * mass v es + mass v es := by
  have hs : sub x x = id := by funext i; simp [sub,eq_comm]
  have hm : merge x x = id := by funext ⟨a,b⟩; simp [merge,hs]
  rw [mass_cons,hs,hm,List.map_id,List.map_id]

theorem reduced {n m} (hn : 4 ≤ n) (hn' : n ≤ 9) (hm : n ≤ m+1) (hm' : m ≤ n+5)
    (d : Upper n (m-1)) (c : 5 ≤ n → Upper (n-1) (m-2))
    (hl : es.length = m) (h : Valid n es) :
    Strict n m (mass (List.range n) es) ∨ Ordered n es ∧ (5 ≤ n → es.Nodup) := by
  have b := getInputs hn hn' hm hm'
  have card : (List.range n).toFinset.card = n := by
    rw [List.toFinset_card_of_nodup List.nodup_range,List.length_range]
  have g (l : List E) (sub : l ⊆ es) : Good (List.range n) l := by
    intro e he
    obtain ⟨h1,h2⟩ := h e (sub he)
    simp only [List.mem_range]
    omega
  by_cases ho : Ordered n es
  · by_cases hd : 5 ≤ n → es.Nodup
    · exact .inr ⟨ho,hd⟩
    left
    have hn5 := (Classical.not_imp.mp hd).1
    have dup := (Classical.not_imp.mp hd).2
    obtain ⟨⟨a,b'⟩,hh⟩ : ∃ e, 1 < es.count e := by
      by_contra! hn
      exact dup (List.nodup_iff_count_le_one.mpr hn)
    have he := List.count_pos_iff.mp (show 0 < es.count (a,b') by omega)
    have hp := List.perm_cons_erase he
    let l := es.erase (a,b')
    have he' : (a,b') ∈ l := by
      rw [← List.count_pos_iff]
      simp only [l,List.count_erase_self]
      omega
    let t := l.erase (a,b')
    have hp' : es.Perm ((a,b')::(a,b')::t) := hp.trans ((List.perm_cons_erase he').cons _)
    have le := hp'.length_eq
    simp only [List.length_cons] at le
    have gl := g ((a,b')::t) (fun _ he => hp'.mem_iff.mpr (.tail _ he))
    have ht : Good ((List.range n).map (sub a b')) (t.map (merge a b')) := by
      intro e he
      obtain ⟨e,he₀,rfl⟩ := List.mem_map.mp he
      exact ⟨List.mem_map_of_mem (gl e (.tail _ he₀)).1,List.mem_map_of_mem (gl e (.tail _ he₀)).2⟩
    have hnq : a ≠ b' := (ho _ he).1.ne
    have hc := merge_card (gl _ (.head _)).1 (gl _ (.head _)).2 hnq
    rw [card] at hc
    have eq : merge a b' (a,b') = (b',b') := by simp [merge,sub]
    rw [mass_perm hp',mass_cons,List.map_cons,eq,mass_loop]
    exact byParallel hn5 b (c hn5 _ hc _ (by rw [List.length_map]; omega) ht)
      (d _ card _ (by rw [List.length_cons]; omega) gl)
  · left
    unfold Ordered at ho
    push Not at ho
    obtain ⟨⟨a,b'⟩,he,hnlt⟩ := ho
    obtain ⟨hx,hy⟩ := h _ he
    simp only at hx hy hnlt
    have : a = b' := by omega
    subst b'
    have hp := List.perm_cons_erase he
    have ll := hp.length_eq
    rw [List.length_cons] at ll
    rw [mass_perm hp,mass_loop]
    exact byLoop b (d _ card _ (by omega) (g _ List.erase_subset))

end

/- Induction on the number of edges. For fixed n the simple cases suffice
once the bounds for the smaller graphs are available. -/

section

variable {n m : ℕ} {es : List E}

theorem Ordered.good (h : Ordered n es) : Good (List.range n) es := by
  intro e he
  obtain ⟨h1,h2⟩ := h _ he
  simp only [List.mem_range]
  omega

theorem ordered_score (h : Ordered n es) (hl : es.length = m) :
    mass (List.range n) es = fast m n es := by
  rw [mass_calc h.good,hl,List.toFinset_card_of_nodup List.nodup_range,List.length_range,fast_eq]

def checkCap (n m : ℕ) (es : List E) :=
  (List.range 15).all (fun r => dig (fast m n es) r ≤ dig (lim n m) r)

theorem useCap {t : List E} (h : Ordered n es) (hl : es.length = m)
    (hp : es.Perm t) (ht : checkCap n m t) : Cap n m (mass (List.range n) es) := by
  have h' : Ordered n t := fun e he => h e (hp.mem_iff.mpr he)
  rw [mass_perm hp,ordered_score h' (hp.length_eq.symm.trans hl)]
  simpa only [Cap,checkCap,List.all_eq_true,List.mem_range,decide_eq_true_eq] using ht

def chooseSets (test : List E → Bool) : List E → ℕ → List E → Bool
  | [],m,xs => m != 0 || test xs
  | e::l,m,xs => (decide (m > l.length) || chooseSets test l m xs) &&
    (m == 0 || chooseSets test l (m-1) (e::xs))

theorem choose_ok (test : List E → Bool) (L : List E) (xs : List E)
    (h : es ⊆ L) (hn : es.Nodup) (ht : chooseSets test L es.length xs) :
    ∃ T, (es ++ xs).Perm T ∧ test T := by
  induction L generalizing xs es with
  | nil =>
    have he : es = [] := List.eq_nil_of_subset_nil h
    subst es
    simp [chooseSets] at ht
    exact ⟨xs,by simp,ht⟩
  | cons e L ih =>
    rw [chooseSets,Bool.and_eq_true] at ht
    by_cases he : e ∈ es
    · have hn' := hn.erase e
      have h' : es.erase e ⊆ L := by
        intro i hi
        obtain ⟨hi',hi''⟩ := (hn.mem_erase_iff).mp hi
        exact (List.mem_cons.mp (h hi'')).resolve_left hi'
      have he' := List.perm_cons_erase he
      have hl := he'.length_eq
      rw [List.length_cons] at hl
      have ht' := (Bool.or_eq_true _ _).mp ht.2
      obtain ⟨T,hT,hc⟩ := ih (e::xs) h' hn' (by
        rw [show (es.erase e).length = es.length-1 by omega]
        exact ht'.resolve_left (by rw [hl]; simp))
      exact ⟨T, ((he'.append_right _).trans List.perm_middle.symm).trans hT,hc⟩
    · have h' : es ⊆ L := fun i hi => (List.mem_cons.mp (h hi)).resolve_left
        (by rintro rfl; contradiction)
      have le := List.Nodup.length_le_of_subset hn h'
      exact ih xs h' hn ((Bool.or_eq_true _ _ |>.mp ht.1).resolve_left (by simp; omega))

def Base (n m : ℕ) := ∀ es : List E, es.length = m → Ordered n es → (5 ≤ n → es.Nodup) →
  Cap n m (mass (List.range n) es)

theorem base_multi (L : List E) (sup : ∀ a b : Fin n, a < b → (a.val,b.val) ∈ L)
    (ht : enumerate (checkCap n m) L m []) : Base n m := by
  intro es hl h _
  have hs : es ⊆ L := by
    intro e he
    obtain ⟨a,b⟩ := h e he
    exact sup ⟨_,a.trans b⟩ ⟨_,b⟩ a
  obtain ⟨T,hT,ht'⟩ := enum_complete (checkCap n m) L es [] hs (by rwa [hl])
  rw [List.append_nil] at hT
  exact useCap h hl hT ht'

theorem base_simple (hn : 5 ≤ n) (L : List E)
    (sup : ∀ a b : Fin n, a < b → (a.val,b.val) ∈ L)
    (ht : chooseSets (checkCap n m) L m []) : Base n m := by
  intro es hl h hd
  have hs : es ⊆ L := by
    intro e he
    obtain ⟨a,b⟩ := h e he
    exact sup ⟨_,a.trans b⟩ ⟨_,b⟩ a
  obtain ⟨T,hT,ht'⟩ := choose_ok (checkCap n m) L [] hs (hd hn) (by rwa [hl])
  rw [List.append_nil] at hT
  exact useCap h hl hT ht'

theorem few (hm : m+1 < n) : Upper n m := by
  intro v hv es hl hg
  rw [mass_calc hg,hv,hl,tooFew _ _ _ hm]
  intro r _
  simp [dig]

theorem upperStep (hn : 4 ≤ n) (hn' : n ≤ 9) (hm : m ≤ n+5)
    (d : Upper n (m-1)) (c : 5 ≤ n → Upper (n-1) (m-2))
    (base : Base n m) : Upper n m := by
  by_cases hx : m+1 < n
  · exact few hx
  apply cap_normalize
  intro es hl he
  rcases reduced hn hn' (by omega) hm d c hl he with h|⟨ho,hd⟩
  · exact h.1
  · exact base es hl ho hd

theorem strictGoal {G J : MultiGraph n (n+5)} (hn : n ≤ 9) (hn₀ : 1 ≤ n)
    (hj : ConnectedWith J Finset.univ) (ej : ∀ k ≤ n+5, cnt J k = dig (target n) (n+5-k))
    {p : Equiv.Perm (Fin n)} (h : Strict n (n+5) (mass (List.range n) (edges G p))) : Goal G := by
  have h' := h.2 rfl
  have code := decode G p (by omega)
  refine .inr ⟨J,hj,?_,n+5-6,by omega,?_⟩
  · intro k hk
    rw [code k hk,ej k hk]
    exact h'.1 _ (by omega)
  · have hl : n+5-6 ≤ n+5 := by omega
    rw [code _ hl,ej _ hl,Nat.sub_sub_self (by omega : 6 ≤ n+5)]
    exact h'.2

end

section

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem base4_3 : Base 4 3 := by
  apply base_multi [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] (by decide)
  decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem base4_4 : Base 4 4 := by
  apply base_multi [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] (by decide)
  decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem base4_5 : Base 4 5 := by
  apply base_multi [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] (by decide)
  decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem base4_6 : Base 4 6 := by
  apply base_multi [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] (by decide)
  decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem base4_7 : Base 4 7 := by
  apply base_multi [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] (by decide)
  decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem base4_8 : Base 4 8 := by
  apply base_multi [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] (by decide)
  decide +kernel

end

section

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem base5_4 : Base 5 4 := by
  apply base_simple (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)] (by decide)
  decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem base5_5 : Base 5 5 := by
  apply base_simple (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)] (by decide)
  decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem base5_6 : Base 5 6 := by
  apply base_simple (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)] (by decide)
  decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem base5_7 : Base 5 7 := by
  apply base_simple (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)] (by decide)
  decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem base5_8 : Base 5 8 := by
  apply base_simple (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)] (by decide)
  decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem base5_9 : Base 5 9 := by
  apply base_simple (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)] (by decide)
  decide +kernel

end

section

theorem upper4_2 : Upper 4 2 :=
  few (by decide)

theorem upper4_3 : Upper 4 3 :=
  upperStep (by decide) (by decide) (by decide) upper4_2 (by omega) base4_3

theorem upper4_4 : Upper 4 4 :=
  upperStep (by decide) (by decide) (by decide) upper4_3 (by omega) base4_4

theorem upper4_5 : Upper 4 5 :=
  upperStep (by decide) (by decide) (by decide) upper4_4 (by omega) base4_5

theorem upper4_6 : Upper 4 6 :=
  upperStep (by decide) (by decide) (by decide) upper4_5 (by omega) base4_6

theorem upper4_7 : Upper 4 7 :=
  upperStep (by decide) (by decide) (by decide) upper4_6 (by omega) base4_7

theorem upper4_8 : Upper 4 8 :=
  upperStep (by decide) (by decide) (by decide) upper4_7 (by omega) base4_8

theorem upper5_3 : Upper 5 3 :=
  few (by decide)

theorem upper5_4 : Upper 5 4 :=
  upperStep (by decide) (by decide) (by decide) upper5_3 (fun _ => upper4_2) base5_4

theorem upper5_5 : Upper 5 5 :=
  upperStep (by decide) (by decide) (by decide) upper5_4 (fun _ => upper4_3) base5_5

theorem upper5_6 : Upper 5 6 :=
  upperStep (by decide) (by decide) (by decide) upper5_5 (fun _ => upper4_4) base5_6

theorem upper5_7 : Upper 5 7 :=
  upperStep (by decide) (by decide) (by decide) upper5_6 (fun _ => upper4_5) base5_7

theorem upper5_8 : Upper 5 8 :=
  upperStep (by decide) (by decide) (by decide) upper5_7 (fun _ => upper4_6) base5_8

theorem upper5_9 : Upper 5 9 :=
  upperStep (by decide) (by decide) (by decide) upper5_8 (fun _ => upper4_7) base5_9

end

section

theorem simpleCases {n : ℕ} {G J : MultiGraph n (n+5)} (hn : 5 ≤ n) (hu : n ≤ 9)
    (hj : ConnectedWith J Finset.univ)
    (ej : ∀ k ≤ n+5, cnt J k = dig (target n) (n+5-k))
    (d : Upper n (n+4)) (c : Upper (n-1) (n+3))
    (h : ∀ es, (edges G (Equiv.refl _)).Perm es → Ordered n es → es.Nodup → Goal G) :
    Goal G := by
  have hl : (edges G (Equiv.refl _)).length = n+5 := by simp [edges]
  rcases reduced (by omega : 4 ≤ n) hu (by omega) le_rfl d (fun _ => c) hl
      (validEdges G (Equiv.refl _)) with hs|⟨ho,hd⟩
  · exact strictGoal hu (by omega) hj ej hs
  · exact h _ (.refl _) ho (hd hn)

theorem permSub {α : Type} [DecidableEq α] {es t : List α} (hd : es.Nodup) (hs : es ⊆ t)
    (hl : es.length = t.length) : es.Perm t := by
  have he : es.toFinset = t.toFinset := Finset.eq_of_subset_of_card_le
    (fun _ h => List.mem_toFinset.mpr (hs (List.mem_toFinset.mp h)))
    (by rw [List.toFinset_card_of_nodup hd,hl]; exact List.toFinset_card_le _)
  have ht : t.Nodup := (Multiset.toFinset_card_eq_card_iff_nodup (m := (t : Multiset α))).mp
    (show t.toFinset.card = t.length by rw [← he,List.toFinset_card_of_nodup hd,hl])
  exact (List.perm_ext_iff_of_nodup hd ht).mpr fun x => by
    rw [← List.mem_toFinset,he,List.mem_toFinset]

theorem budget5 (G : MultiGraph 5 10) : Goal G := by
  apply simpleCases (by decide) (by decide) connected5 code5 upper5_9 upper4_8
  intro es hp ho hd
  have sup : ∀ a b : Fin 5, a < b → (a.val,b.val) ∈ edges J5 (Equiv.refl _) := by decide +kernel
  have hs : es ⊆ edges J5 (Equiv.refl _) := by
    intro e he
    obtain ⟨a,b⟩ := ho e he
    exact sup ⟨_,a.trans b⟩ ⟨_,b⟩ a
  have le := hp.length_eq
  simp [edges] at le
  have perm : es.Perm (edges J5 (Equiv.refl _)) :=
    permSub hd hs (by simp [edges,← le])
  exact .inl (transport balanced5 (hp.trans perm).symm)

theorem firstFive (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 5) (G : MultiGraph n (n+5))
    (hc : ConnectedWith G Finset.univ) : Goal G := by
  interval_cases n
  · exact one G
  · exact budget2 G hc
  · exact budget3 G hc
  · exact budget4 G hc
  · exact budget5 G

end

/- At a vertex of degree two, contract one edge, or delete it and contract
the other. Deleting both isolates the vertex and gives zero. The same
bound covers degrees zero and one. -/

section

variable {n m : ℕ} {es : List E}

def touches (x : ℕ) (e : E) := x == e.1 || x == e.2

theorem isolated (hn : 2 ≤ n) {x : ℕ} (hx : x < n)
    (h : ∀ e ∈ es, touches x e = false) : mass (List.range n) es = 0 := by
  classical
  have eq := vol_congr (es := es) (P := mono (List.range n)) (Q := fun _ => False)
  have aux (t : List E) (ht : t ⊆ es) : mono (List.range n) t ↔ False := by
    refine iff_false_intro fun hc => ?_
    let y := if x = 0 then 1 else 0
    have hy : y < n := by unfold y; split <;> omega
    have he : ∀ e ∈ t, x = e.1 ↔ x = e.2 := by
      intro e he
      have hh := h _ (ht he)
      simp [touches] at hh
      simp [hh.1,hh.2]
    have hxy := (hc (x = ·) he _ (List.mem_range.mpr hx) _ (List.mem_range.mpr hy)).mp rfl
    unfold y at hxy
    split at hxy <;> omega
  have zero (l : List E) : volume (fun _ => False) l = 0 := by
    induction l with
    | nil => simp [volume]
    | cons a l ih => rw [volume.eq_2]; change B*volume (fun _ => False) l + volume (fun _ => False) l = 0; simp [ih]
  exact (eq aux).trans (zero _)

theorem contracted {a b : ℕ} {t : List E} (ho : Ordered n ((a,b)::t))
    (ht : t.length = m) (hu : Upper (n-1) m) :
    Cap (n-1) m (mass ((List.range n).map (sub a b)) (t.map (merge a b))) := by
  have h := ho.good
  obtain ⟨ha,hb⟩ := h _ (.head _)
  apply hu
  · rw [merge_card ha hb (ho _ (.head _)).1.ne,List.toFinset_card_of_nodup List.nodup_range,
      List.length_range]
  · rw [List.length_map,ht]
  · intro e he
    obtain ⟨e,h',rfl⟩ := List.mem_map.mp he
    exact ⟨List.mem_map_of_mem (h e (.tail _ h')).1,List.mem_map_of_mem (h e (.tail _ h')).2⟩

theorem lowVertex (hn : 5 ≤ n) (hu : n ≤ 9) (hm : n ≤ m+1) (hm' : m ≤ n+5)
    (first : Upper (n-1) (m-1)) (second : Upper (n-1) (m-2))
    (ho : Ordered n es) (hl : es.length = m)
    (x : ℕ) (hx : x < n) (hd : (es.filter (touches x)).length < 3) :
    Strict n m (mass (List.range n) es) := by
  let l := es.filter (touches x)
  let t := es.filter (fun e => !(touches x e))
  have ht : mass (List.range n) t = 0 := isolated (by omega) hx (by
    intro e he
    simpa using (List.mem_filter.mp he).2)
  have hp : (l ++ t).Perm es := List.filter_append_perm (touches x) es
  have h' : Ordered n (l ++ t) := fun e he => ho e (hp.mem_iff.mp he)
  have le := hp.length_eq.trans hl
  rw [mass_perm hp.symm]
  have cmp {a b} := byLow (a := a) (b := b) hn (getInputs (by omega) hu hm hm')
  have zero (a b : ℕ) : Cap a b 0 := fun _ _ => by simp [dig]
  change l.length < 3 at hd
  clear_value l
  rcases l with _ | ⟨⟨a,b⟩,l⟩
  · simp only [List.nil_append,ht]
    simpa using cmp (zero _ _) (zero _ _)
  · simp only [List.cons_append] at le h' ⊢
    rw [mass_cons]
    apply cmp (contracted h' (by simp only [List.length_cons] at le; omega) first)
    rcases l with _|⟨⟨c,d⟩,l⟩
    · rw [List.nil_append,ht]; exact zero _ _
    · have el : l = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hd; omega)
      subst l
      simp only [List.cons_append,List.nil_append,List.length_cons] at le h' ⊢
      have hr : Ordered n ((c,d)::t) := fun e he => h' _ (.tail _ he)
      rw [mass_cons,ht,mul_zero,zero_add]
      exact contracted hr (by omega) second

end

/- Generate simple graphs with minimum degree three. Start in decreasing
degree order. At each row sort vertices with the same degree and identical
earlier columns by their adjacency to the next vertex. The state records
this ordering key and the remaining degree. The proof below constructs a
compatible ordering of the vertices of every input graph. -/

section

abbrev State := ℕ × ℕ
abbrev Row := List Bool × List State

def updated (s : State) (b : Bool) : State := (2*s.1 + b.toNat, s.2 - b.toNat)
def prepend (s : State) (b : Bool) (t : Row) : Row := (b::t.1,updated s b :: t.2)

def options : List State → ℕ → ℕ → List Row
  | [], d, _ => if d = 0 then [([],[])] else []
  | s::l, d, stop =>
    (options l d s.1).map (prepend s false) ++
    (if s.1 = stop ∨ s.2 = 0 ∨ d = 0 then [] else
      (options l (d-1) 0).map (prepend s true))

def line (i : ℕ) : ℕ → List Bool → List E
  | _, [] => []
  | j, b::bs => if b then (i,j)::line i (j+1) bs else line i (j+1) bs

def grow : ℕ → ℕ → List State → List (List E)
  | 0,_,_ => [[]]
  | _+1,_,[] => []
  | k+1,i,s::l =>
    if s.2 > k then [] else
    (options l s.2 0).flatMap fun r =>
      (grow k (i+1) r.2).map (fun es => line i (i+1) r.1 ++ es)

def degrees : ℕ → ℕ → ℕ → List (List ℕ)
  | 0,m,_ => if m = 0 then [[]] else []
  | k+1,m,u =>
    if m < 3*(k+1) then [] else
    (List.range (u-2)).flatMap fun i =>
       if i+3 ≤ m then (degrees k (m-(i+3)) (i+3)).map (List.cons (i+3)) else []

def generated (n m : ℕ) :=
  (degrees n (2*m) n).flatMap fun ds => grow n 0 (ds.map (fun d => (d,d)))

abbrev Adj := ℕ → ℕ → Bool
def deg (A : Adj) (v : List ℕ) (x : ℕ) := (v.filter (A x)).length
def render (A : Adj) : ℕ → List ℕ → List E
  | _, [] => []
  | i, x::l => line i (i+1) (l.map (A x)) ++ render A (i+1) l

theorem degrees_mem {l : List ℕ} (h : l.Pairwise (· ≥ ·))
    (lo : ∀ i ∈ l, 3 ≤ i) {u} (hi : ∀ i ∈ l, i ≤ u) :
    l ∈ degrees l.length l.sum u := by
  have lb : ∀ t : List ℕ, (∀ i ∈ t, 3 ≤ i) → 3*t.length ≤ t.sum := by
    intro t
    induction t with
    | nil => simp
    | cons a t ih =>
      intro ht
      have := ih (fun i hi => ht i (.tail _ hi))
      have := ht a (.head _)
      simp only [List.length_cons,List.sum_cons]
      omega
  induction l generalizing u with
  | nil => simp [degrees]
  | cons a l ih =>
    have he := lb (a::l) lo
    have ha := lo _ (.head _)
    have hu := hi _ (.head _)
    obtain ⟨hs,ht⟩ := List.pairwise_cons.mp h
    rw [List.length_cons,degrees,if_neg (by simpa only [List.length_cons] using not_lt.mpr he)]
    apply List.mem_flatMap.mpr
    refine ⟨a-3,List.mem_range.mpr (by omega),?_⟩
    rw [Nat.sub_add_cancel ha,List.sum_cons,if_pos (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    exact List.mem_map.mpr ⟨l,ih ht (fun i hi => lo _ (.tail _ hi)) hs,rfl⟩

def refineKey (c : ℕ → ℕ) (b : ℕ → Bool) (i : ℕ) := 2*c i + (b i).toNat

theorem options_mem (c d : ℕ → ℕ) (b : ℕ → Bool) (l : List ℕ) (stop : ℕ)
    (hc : ∀ i ∈ l, 0 < c i) (hd : ∀ i ∈ l, (b i).toNat ≤ d i)
    (hs : l.Pairwise (fun i j => refineKey c b i ≥ refineKey c b j))
    (hb : ∀ i ∈ l, c i = stop → b i = false) :
    (l.map b,l.map (fun i => updated (c i,d i) (b i))) ∈
      options (l.map (fun i => (c i,d i))) (l.filter b).length stop := by
  induction l generalizing stop with
  | nil => simp [options]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.pairwise_cons.mp hs
    have hh := ih (hc := fun i h => hc _ (.tail _ h)) (hd := fun i h => hd _ (.tail _ h)) (hs := hl)
    simp only [List.map_cons, options,List.mem_append]
    cases hba : b a with
    | false =>
      left
      have ht (i) (hi : i ∈ l) (he : c i = c a) : b i = false := by
        have := ha i hi
        cases e : b i <;> simp [refineKey,hba,e,he] at *
      simp only [List.filter_cons,hba,Bool.false_eq_true,↓reduceIte]
      exact List.mem_map.mpr ⟨_,hh (c a) ht,rfl⟩
    | true =>
      right
      have h1 : c a ≠ stop := fun eq => by have := hb _ (.head _) eq; simp [hba] at this
      have h2 : d a ≠ 0 := by have := hd a (.head _); simp [hba] at this; omega
      simp only [List.filter_cons,hba,↓reduceIte,List.length_cons,h1,h2,Nat.succ_ne_zero,
        or_self,Nat.add_sub_cancel]
      exact List.mem_map.mpr ⟨_,hh 0 (fun i hi he => False.elim ((hc _ (.tail _ hi)).ne' he)),rfl⟩

theorem sorted (l : List ℕ) (c : ℕ → ℕ) :
    ∃ u : List ℕ, u.Perm l ∧ u.Pairwise (fun a b => c a ≥ c b) := by
  let r (i j : ℕ) := decide (c i ≥ c j)
  have h := List.pairwise_mergeSort (le := r)
    (by simp only [r,decide_eq_true_eq]; intros; omega)
    (by simp only [r,Bool.or_eq_true,decide_eq_true_eq]; intros; omega) l
  exact ⟨_,List.mergeSort_perm l r,by simpa only [r,decide_eq_true_eq] using h⟩

theorem sort_refine {v : List ℕ} {c : ℕ → ℕ} (hs : v.Pairwise (fun x y => c x ≥ c y))
    (b : ℕ → Bool) :
    ∃ u : List ℕ, u.Perm v ∧ u.map c = v.map c ∧ u.Pairwise
      (fun x y => refineKey c b x ≥ refineKey c b y) := by
  obtain ⟨u,hu,hh⟩ := sorted v (refineKey c b)
  refine ⟨u,hu,List.Perm.eq_of_pairwise (le := (· ≥ ·)) (by intros; omega)
    (List.pairwise_map.mpr ?_) (List.pairwise_map.mpr hs) (hu.map _),hh⟩
  apply hh.imp
  intro i j he
  unfold refineKey at he
  cases hi : b i <;> cases hj : b j <;> simp [hi,hj] at he <;> omega

theorem deg_perm (A : Adj) {u v : List ℕ} (p : u.Perm v) :
    deg A u = deg A v := funext fun x => (p.filter (A x)).length_eq

theorem refine_div (c : ℕ → ℕ) (b : ℕ → Bool) (i : ℕ) :
    refineKey c b i / 2 = c i ∧ refineKey c b i % 2 = (b i).toNat := by
  cases e : b i <;> simp [refineKey,e]; omega

theorem grow_complete (A : Adj) (sym : ∀ a b, A a b = A b a) (irr : ∀ a, A a a = false)
    (k i : ℕ) (v : List ℕ) (hv : v.length = k) (c w : ℕ → ℕ)
    (hc : ∀ j ∈ v, 0 < c j)
    (hs : v.Pairwise (fun a b => c a ≥ c b))
    (hd : ∀ j ∈ v, w (c j) = deg A v j) :
    ∃ u : List ℕ, u.Perm v ∧ u.map c = v.map c ∧
      render A i u ∈ grow k i ((v.map c).map fun x => (x,w x)) := by
  induction k generalizing v i c w with
  | zero =>
    have : v = [] := List.length_eq_zero_iff.mp hv
    subst v
    exact ⟨[],.refl _,rfl,by simp [grow,render]⟩
  | succ k ih =>
    rcases v with _|⟨a,l⟩
    · simp at hv
    rw [List.length_cons,Nat.succ.injEq] at hv
    let b := A a
    let C := refineKey c b
    let W (x : ℕ) := w (x/2) - x%2
    obtain ⟨u,hu,eq,sort⟩ := sort_refine (List.pairwise_cons.mp hs).2 b
    have hu' (j) (hj : j ∈ u) : j ∈ a::l := .tail _ (hu.mem_iff.mp hj)
    have key (j) (hj : j ∈ u) : w (c j) = deg A u j + (b j).toNat := by
      rw [hd _ (hu' j hj),deg_perm A hu]
      unfold deg b
      rw [List.filter_cons,sym j a]
      cases A a j <;> simp
    have hcp (j) (hj : j ∈ u) : 0 < c j := hc _ (hu' _ hj)
    have hC (j) (hj : j ∈ u) : 0 < C j := by
      have := hcp j hj
      unfold C refineKey
      omega
    have hW (j) (hj : j ∈ u) : W (C j) = deg A u j := by
      unfold W C
      rw [(refine_div _ _ _).1,(refine_div _ _ _).2,key _ hj,Nat.add_sub_cancel]
    obtain ⟨t,pt,et,ht⟩ := ih (i+1) u (hu.length_eq.trans hv) C W hC sort hW
    have proj {α : Type} (f : ℕ → α) : t.map (f ∘ C) = u.map (f ∘ C) := by
      rw [← List.map_map,← List.map_map,et]
    have ep : (fun x => C x / 2) = c := funext fun x => (refine_div c b x).1
    have ec := proj (· / 2)
    simp only [Function.comp_def,ep] at ec
    have eb : t.map b = u.map b := by
      have ep' : (fun x => C x % 2 == 1) = b := by
        funext x
        rw [show C x % 2 = (b x).toNat from (refine_div c b x).2]
        cases b x <;> rfl
      simpa only [Function.comp_def,ep'] using proj (fun x => x%2 == 1)
    refine ⟨a::t,(pt.trans hu).cons _,by simp only [List.map_cons,ec,eq],?_⟩
    have da : w (c a) = (u.filter b).length := by
      rw [hd _ (.head _)]
      change deg A (a::l) a = deg A u a
      rw [deg_perm A hu]
      simp [deg,irr]
    have opt := options_mem c (fun j => w (c j)) b u 0 hcp
      (fun j hj => by rw [key j hj]; omega) sort
      (fun j hj he => False.elim ((hcp _ hj).ne' he))
    have heq : u.map (fun j => updated (c j,w (c j)) (b j)) =
        (u.map C).map (fun x => (x,W x)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro j hj
      simp only [Function.comp_apply,updated,hW j hj,key j hj,Nat.add_sub_cancel]
      rfl
    simp only [List.map_cons,grow,render]
    rw [if_neg (by rw [da]; exact not_lt.mpr ((List.length_filter_le _ _).trans
      (hu.length_eq.trans hv).le))]
    rw [← eq,List.map_map,da]
    apply List.mem_flatMap.mpr
    refine ⟨_,opt,List.mem_map.mpr ⟨render A (i+1) t,?_,?_⟩⟩
    · change render A (i+1) t ∈ grow k (i+1) (u.map (fun j => updated (c j,w (c j)) (b j)))
      rwa [heq]
    · simp only [show A a = b from rfl,eb]

theorem gen_complete (A : Adj) (sym : ∀ a b, A a b = A b a) (irr : ∀ a, A a a = false)
    (n m : ℕ) (lo : ∀ i < n, 3 ≤ deg A (List.range n) i)
    (sum : ((List.range n).map (deg A (List.range n))).sum = 2*m) :
    ∃ u : List ℕ, u.Perm (List.range n) ∧ render A 0 u ∈ generated n m := by
  let d := deg A (List.range n)
  obtain ⟨v,hv,hs⟩ := sorted (List.range n) d
  have vl := hv.length_eq.trans List.length_range
  have hl (i) (hi : i ∈ v) : 3 ≤ d i := lo _ (List.mem_range.mp (hv.mem_iff.mp hi))
  obtain ⟨u,hu,_,h⟩ := grow_complete A sym irr n 0 v vl d id
    (fun i hi => by have := hl i hi; omega) hs (fun i _ => by rw [deg_perm A hv]; rfl)
  refine ⟨u,hu.trans hv,List.mem_flatMap.mpr ⟨v.map d,?_,h⟩⟩
  have hh := degrees_mem (l := v.map d) (u := n) (List.pairwise_map.mpr hs)
    (by rintro _ h; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h; exact hl _ hi)
    (by rintro _ h; obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
        exact (List.length_filter_le _ _).trans List.length_range.le)
  rwa [List.length_map,vl,(hv.map d).sum_eq,show ((List.range n).map d).sum = 2*m from sum] at hh

end

section

variable {n m : ℕ} {es : List E}
def graph (es : List E) (x y : ℕ) := es.contains (key x y)

theorem graph_sym (es : List E) (x y) : graph es x y = graph es y x := by
  unfold graph; rw [key_swap]

theorem graph_irr (h : Ordered n es) (a) : graph es a a = false := by
  simp only [graph, show key a a = (a,a) by simp [key],← Bool.not_eq_true,List.contains_iff_mem]
  exact fun ha => (lt_irrefl a) (h _ ha).1

theorem neighbor_degree (h : Ordered n es) (hd : es.Nodup) (x : ℕ) :
    deg (graph es) (List.range n) x = (es.filter (touches x)).length := by
  let L := ((List.range n).filter (graph es x)).map (key x)
  have nd : L.Nodup := by
    apply List.Nodup.map_on _ (List.nodup_range.filter _)
    intro a _ b _ he
    simp [key] at he
    omega
  have eq : L.Perm (es.filter (touches x)) := by
    refine (List.perm_ext_iff_of_nodup nd (hd.filter _)).mpr ?_
    rintro ⟨a,b⟩
    simp only [L,List.mem_map,List.mem_filter,List.mem_range,graph,List.contains_iff_mem,touches,
      Bool.or_eq_true,beq_iff_eq]
    constructor
    · rintro ⟨y,⟨_,hy⟩,he⟩
      rw [he] at hy
      simp [key] at he
      exact ⟨hy,by omega⟩
    · rintro ⟨hy,he⟩
      obtain ⟨hab,hb⟩ := h _ hy
      have he' : key a b = (a,b) := by simp [key,min_eq_left hab.le,max_eq_right hab.le]
      rcases he with rfl|rfl
      · exact ⟨b,⟨hb,he'.symm ▸ hy⟩,he'⟩
      · exact ⟨a,⟨hab.trans hb,by rw [key_swap, he']; exact hy⟩,by rw [key_swap,he']⟩
  simpa only [deg,L,List.length_map] using eq.length_eq

theorem handshake (h : Ordered n es) :
    ((List.range n).map (fun x => (es.filter (touches x)).length)).sum = 2*es.length := by
  induction es with
  | nil => simp
  | cons e l ih =>
    obtain ⟨ha,hb⟩ := h e (.head _)
    have aux (z : ℕ) (hz : z < n) :
        ((List.range n).map (fun x => if x = z then 1 else 0 : ℕ → ℕ)).sum = 1 := by
      rw [← List.sum_toFinset _ List.nodup_range]
      simp [hz]
    have eq (x) : ((e::l).filter (touches x)).length =
        (if x = e.1 then 1 else 0) + (if x = e.2 then 1 else 0) + (l.filter (touches x)).length := by
      simp only [List.filter_cons,touches,Bool.or_eq_true,beq_iff_eq]
      split_ifs <;> (try rw [List.length_cons]) <;> omega
    simp only [eq,List.sum_map_add,aux _ (ha.trans hb),aux _ hb,
      ih (fun j hj => h _ (.tail _ hj)),List.length_cons]
    omega

theorem gen_exists (h : Ordered n es) (hd : es.Nodup) (hl : es.length = m)
    (lo : ∀ i < n, 3 ≤ (es.filter (touches i)).length) :
    ∃ u : List ℕ, u.Perm (List.range n) ∧ render (graph es) 0 u ∈ generated n m := by
  apply gen_complete _ (graph_sym _) (graph_irr h)
  · simpa only [neighbor_degree h hd] using lo
  · rw [show deg (graph es) (List.range n) = _ from funext (neighbor_degree h hd),handshake h,hl]

end

section

variable {n m : ℕ} {l : List ℕ} {es : List E} {f : ℕ → ℕ} {i : ℕ}

def Indexed (f : ℕ → ℕ) (i : ℕ) (l : List ℕ) :=
  ∀ j, ∀ hj : j < l.length, f l[j] = i+j

theorem index_min (h : Indexed f i l) {x} (hx : x ∈ l) : i ≤ f x := by
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
  rw [h _ hj]
  omega

theorem index_tail {x} (h : Indexed f i (x::l)) : Indexed f (i+1) l := by
  intro j hj
  have := h (j+1) (by simpa using hj)
  rw [List.getElem_cons_succ] at this
  rw [this]; omega

theorem line_data (b : ℕ → Bool) (x : ℕ) (h : Indexed f i l) :
    (line x i (l.map b)).Nodup ∧ ∀ e, e ∈ line x i (l.map b) ↔
      ∃ y ∈ l, b y = true ∧ e = (x,f y) := by
  induction l generalizing i with
  | nil => simp [line]
  | cons a l ih =>
    obtain ⟨hn,he⟩ := ih (index_tail h)
    have ha : f a = i := h 0 (by simp)
    rw [List.map_cons,line]
    have ne : (x,i) ∉ line x (i+1) (l.map b) := by
      rw [he]
      rintro ⟨y,hy,_,eq⟩
      have := index_min (index_tail h) hy
      simp at eq
      omega
    cases hb : b a
    · simp [hn,he,hb]
    · simp [ne,hn,he,hb,ha]

theorem render_data {A : Adj} (sym : ∀ x y, A x y = A y x) (irr : ∀ x, A x x = false)
    (h : Indexed f i l) :
    (render A i l).Nodup ∧ ∀ e, e ∈ render A i l ↔
      ∃ x ∈ l, ∃ y ∈ l, A x y = true ∧ e = key (f x) (f y) := by
  induction l generalizing i with
  | nil => simp [render]
  | cons a l ih =>
    have ht := index_tail h
    have ha : f a = i := h 0 (by simp)
    obtain ⟨hn,he⟩ := ih ht
    obtain ⟨hn',he'⟩ := line_data (A a) i ht
    rw [render]
    have eq (y) (hy : y ∈ l) : key (f a) (f y) = (i,f y) := by
      have hle : i ≤ f y := Nat.le_of_succ_le (index_min ht hy)
      simp [key,ha,min_eq_left hle,max_eq_right hle]
    constructor
    · rw [List.nodup_append]
      refine ⟨hn',hn,?_⟩
      intro e h1 e' h2 heq
      subst e'
      obtain ⟨x,hx,_,rfl⟩ := (he' _).mp h1
      obtain ⟨y,hy,z,hz,_,h3⟩ := (he _).mp h2
      have := index_min ht hy
      have := index_min ht hz
      simp [key] at h3
      omega
    · intro e
      rw [List.mem_append,he,he']
      constructor
      · rintro (⟨y,hy,hh,rfl⟩|⟨x,hx,y,hy,hh,rfl⟩)
        · exact ⟨a,.head _,y,.tail _ hy,hh,(eq y hy).symm⟩
        · exact ⟨x,.tail _ hx,y,.tail _ hy,hh,rfl⟩
      · rintro ⟨x,hx,y,hy,hh,rfl⟩
        rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
        · simp [irr] at hh
        · exact .inl ⟨_,hy',hh,eq _ hy'⟩
        · exact .inl ⟨_,hx',(sym _ _).trans hh,(key_swap _ _).trans (eq _ hx')⟩
        · exact .inr ⟨_,hx',_,hy',hh,rfl⟩

def act (p : Equiv.Perm (Fin n)) (x : ℕ) := if h : x < n then (p ⟨x,h⟩).val else x

theorem act_inj (p : Equiv.Perm (Fin n)) : Function.Injective (act p) := by
  intro x y h
  unfold act at h
  split at h <;> split at h
  · exact congrArg Fin.val (p.injective (Fin.ext h))
  all_goals omega

theorem index_perm (h : l.Perm (List.range n)) :
    ∃ p : Equiv.Perm (Fin n), Indexed (act p) 0 l := by
  have hl := h.length_eq.trans List.length_range
  let g (i : Fin n) : Fin n :=
    ⟨l[i.val]'(by omega),List.mem_range.mp (h.mem_iff.mp (List.getElem_mem _))⟩
  have hg : Function.Injective g := by
    intro i j he
    have h' : l.get ⟨i.val,by omega⟩ = l.get ⟨j.val,by omega⟩ := congrArg Fin.val he
    exact Fin.ext (congrArg (@Fin.val l.length) ((List.nodup_iff_injective_get.mp
      (h.nodup_iff.mpr List.nodup_range)) h'))
  let q := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,rfl⟩)
  refine ⟨q.symm,?_⟩
  intro j hj
  let z : Fin n := ⟨j,by omega⟩
  have aux : l[j] = (q z).val := rfl
  rw [aux]
  simp [act,z]

theorem ren_perm (ho : Ordered n es) (hd : es.Nodup) (h : l.Perm (List.range n))
    (idx : Indexed f 0 l) (inj : Function.Injective f) :
    (es.map (ren f)).Perm (render (graph es) 0 l) := by
  obtain ⟨hn,he⟩ := render_data (graph_sym es) (graph_irr ho) idx
  have hN : (es.map (ren f)).Nodup := by
    apply List.Nodup.map_on _ hd
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    have hab' : a < b := (ho _ hab).1
    have hcd' : c < d := (ho _ hcd).1
    simp only [ren,key,Prod.mk.injEq] at he
    have hor : (f a = f c ∧ f b = f d) ∨ (f a = f d ∧ f b = f c) := by omega
    rcases hor with ⟨h1,h2⟩|⟨h1,h2⟩ <;> replace h1 := inj h1 <;> replace h2 := inj h2
    · rw [h1,h2]
    · omega
  apply (List.perm_ext_iff_of_nodup hN hn).mpr
  intro e
  rw [he,List.mem_map]
  constructor
  · rintro ⟨⟨x,y⟩,he',rfl⟩
    have hs : x < y := (ho _ he').1
    obtain ⟨hx,hy⟩ := ho.good _ he'
    refine ⟨x,h.mem_iff.mpr hx,y,h.mem_iff.mpr hy,?_,rfl⟩
    simpa [graph,key,min_eq_left hs.le,max_eq_right hs.le] using he'
  · rintro ⟨x,_,y,_,ha,rfl⟩
    refine ⟨key x y,List.contains_iff_mem.mp ha,?_⟩
    rcases le_total x y with h|h
    · simp [ren,key,min_eq_left h,max_eq_right h]
    · simp only [ren,show key x y = (y,x) by simp [key,min_eq_right h,max_eq_left h]]
      exact key_swap _ _

theorem relabel (G : MultiGraph n m) (p : Equiv.Perm (Fin n)) :
    (edges G (Equiv.refl _)).map (ren (act p)) = edges G p := by
  unfold edges
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  rcases le_total (G i).1.val (G i).2.val with h|h
  · simp [Function.comp,lab,ren,key,min_eq_left h,max_eq_right h,act]
  · simp [Function.comp,lab,ren,key,min_eq_right h,max_eq_left h,act,min_comm,max_comm]

end

/- Group generated adjacency lists up to isomorphism. Each certificate row
gives the index of a representative and a permutation of its vertex labels.
Both the permutation and the resulting edge multiset are checked. -/

section

variable {n m : ℕ} {es : List E}

def Maps (n : ℕ) (f : ℕ → ℕ) := ((List.range n).map f).Perm (List.range n)
theorem Maps.onRange {f} (h : Maps n f) (x : ℕ) (hx : x ∈ List.range n) :
    f x ∈ List.range n := h.mem_iff.mp (List.mem_map_of_mem hx)

theorem Maps.inj {f} (h : Maps n f) {x y : ℕ} (hx : x ∈ List.range n)
    (hy : y ∈ List.range n) (he : f x = f y) : x = y := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hy
  have hd := h.nodup_iff.mpr List.nodup_range
  have eq : ((List.range n).map f).get ⟨i,by simpa using hi⟩ =
      ((List.range n).map f).get ⟨j,by simpa using hj⟩ := by simpa using he
  have hij := congrArg (@Fin.val ((List.range n).map f).length) (List.nodup_iff_injective_get.mp hd eq)
  change i = j at hij
  subst j; rfl

theorem Maps.comp {f g} (hf : Maps n f) (hg : Maps n g) : Maps n (g ∘ f) := by
  unfold Maps
  rw [← List.map_map]
  exact (hf.map g).trans hg

theorem Maps.score {f} (hf : Maps n f) (ho : Ordered n es) :
    mass (List.range n) es = mass (List.range n) (es.map (ren f)) := by
  apply mass_rename ho.good hf.onRange
  · exact fun j hj => List.mem_map.mp (hf.mem_iff.mpr hj)
  · exact fun _ hx _ hy => hf.inj hx hy

theorem Maps.perm {f} (hf : Maps n f) (G : MultiGraph n m) :
    ∃ p, edges G p = (edges G (Equiv.refl _)).map (ren f) := by
  let a (x : Fin n) : Fin n :=
    ⟨f x.val,List.mem_range.mp (hf.onRange _ (List.mem_range.mpr x.isLt))⟩
  have hi : Function.Injective a := fun i j h =>
    Fin.ext (hf.inj (List.mem_range.mpr i.isLt) (List.mem_range.mpr j.isLt) (congrArg Fin.val h))
  let p := Equiv.ofBijective a ((Fintype.bijective_iff_injective_and_card a).mpr ⟨hi,rfl⟩)
  refine ⟨p,?_⟩
  rw [← relabel G p]
  apply List.map_congr_left
  intro e he
  obtain ⟨hx,hy⟩ := edges_good G (Equiv.refl _) _ he
  simp only [ren,act,dif_pos (List.mem_range.mp hx),dif_pos (List.mem_range.mp hy)]
  rfl

theorem act_maps (p : Equiv.Perm (Fin n)) : Maps n (act p) := by
  refine permSub (List.nodup_range.map (act_inj p)) ?_ (by simp)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  rw [List.mem_range,act,dif_pos (List.mem_range.mp hy)]
  exact Fin.isLt _

theorem ren_comp (f g : ℕ → ℕ) : ren g ∘ ren f = ren (g ∘ f) := by
  funext e
  rcases le_total (f e.1) (f e.2) with h|h
  · simp [ren,key,min_eq_left h,max_eq_right h]
  · simp [ren,key,min_eq_right h,max_eq_left h,min_comm,max_comm]

def renBy (p : List ℕ) (j : ℕ) : ℕ := p[j]?.getD 0

def checkCover (n : ℕ) (ref : List (List E)) :
    List (List E) → List (ℕ × List ℕ) → Bool
  | [],_ => true
  | _::_,[] => false
  | t::ts,(i,p)::ps =>
    decide (i < ref.length) &&
    decide (((List.range n).map (renBy p)).Perm (List.range n)) &&
    decide ((t.map (ren (renBy p))).Perm (ref[i]?.getD [])) && checkCover n ref ts ps

theorem cover_sound {ref ts : List (List E)} {ps : List (ℕ × List ℕ)}
    (h : checkCover n ref ts ps) {t : List E} (ht : t ∈ ts) :
    ∃ f, Maps n f ∧ ∃ s ∈ ref, (t.map (ren f)).Perm s := by
  induction ts generalizing ps with
  | nil => simp at ht
  | cons u ts ih =>
    rcases ps with _|⟨⟨i,p⟩,ps⟩
    · simp [checkCover] at h
    simp only [checkCover,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨_,h.1.1.2,_,by simp [h.1.1.1],h.1.2⟩
    · exact ih h.2 ht

def Covered (n m : ℕ) (ref : List (List E)) :=
  ∃ ps, checkCover n ref (generated n m) ps = true

theorem represented {ref} (cov : Covered n m ref) (h : Ordered n es) (hd : es.Nodup)
    (hl : es.length = m) (lo : ∀ i < n, 3 ≤ (es.filter (touches i)).length) :
    ∃ f, Maps n f ∧ ∃ s ∈ ref, (es.map (ren f)).Perm s := by
  obtain ⟨u,hu,he⟩ := gen_exists h hd hl lo
  obtain ⟨p,hp⟩ := index_perm hu
  obtain ⟨ps,hps⟩ := cov
  obtain ⟨g,hg,s,hs,ht⟩ := cover_sound hps he
  refine ⟨_,(act_maps p).comp hg,s,hs,?_⟩
  rw [← ren_comp,← List.map_map]
  exact ((ren_perm h hd hu hp (act_inj _)).map _).trans ht

theorem certifiedCap {ref} (cov : Covered n m ref) (caps : ref.all (checkCap n m))
    (h : Ordered n es) (hd : es.Nodup) (hl : es.length = m)
    (lo : ∀ i < n, 3 ≤ (es.filter (touches i)).length) :
    Cap n m (mass (List.range n) es) := by
  obtain ⟨f,hf,s,hs,ht⟩ := represented cov h hd hl lo
  have hg : Good (List.range n) s := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (ht.mem_iff.mpr he)
    have h1 := List.mem_range.mp (hf.onRange _ (h.good _ ha).1)
    have h2 := List.mem_range.mp (hf.onRange _ (h.good _ ha).2)
    simp only [ren,key,List.mem_range]
    omega
  have hl' := ht.length_eq
  rw [List.length_map,hl] at hl'
  rw [hf.score h,mass_perm ht,mass_calc hg,← hl',
    List.toFinset_card_of_nodup List.nodup_range,List.length_range,fast_eq]
  simpa only [checkCap,Cap,List.all_eq_true,List.mem_range,decide_eq_true_eq] using
    (List.all_eq_true.mp caps s hs)

theorem finalCases {ref good} {G J : MultiGraph n (n+5)} (hn : 5 ≤ n) (hu : n ≤ 9)
    (hj : ConnectedWith J Finset.univ)
    (ej : ∀ k ≤ n+5, cnt J k = dig (target n) (n+5-k))
    (d : Upper n (n+4)) (c : Upper (n-1) (n+3)) (c' : Upper (n-1) (n+4))
    (cov : Covered n (n+5) ref)
    (bal : ∀ T ∈ good, ∃ K : MultiGraph n (n+5), BalancedWeakSubdivision K ∧
      ∃ q, (edges K q).Perm T)
    (chk : ref.all (Table n (n+5) (target n) good)) : Goal G := by
  apply simpleCases hn hu hj ej d c
  intro es hp ho hd
  have hl : es.length = n+5 := hp.length_eq.symm.trans (by simp [edges])
  by_cases h : ∀ i < n, 3 ≤ (es.filter (touches i)).length
  · obtain ⟨f,hf,s,hs,ht⟩ := represented cov ho hd hl h
    obtain ⟨p,he⟩ := hf.perm G
    exact table_ok (by omega) hj ej bal (p := p)
      (by rw [he]; exact (hp.map _).trans ht) (List.all_eq_true.mp chk _ hs)
  · push Not at h
    obtain ⟨x,hx,h⟩ := h
    apply strictGoal hu (by omega) hj ej (p := Equiv.refl _)
    rw [mass_perm hp]
    exact lowVertex hn hu (by omega) le_rfl c' c ho hl x hx h

theorem upperCases {ref} (hn : 5 ≤ n) (hu : n ≤ 9) (hm : m ≤ n+5)
    (d : Upper n (m-1)) (c : Upper (n-1) (m-2)) (c' : Upper (n-1) (m-1))
    (cov : Covered n m ref) (caps : ref.all (checkCap n m)) : Upper n m := by
  by_cases h : m+1 < n
  · exact few h
  apply upperStep (by omega) hu hm d (fun _ => c)
  intro es hl ho hd
  by_cases lo : ∀ i < n, 3 ≤ (es.filter (touches i)).length
  · exact certifiedCap cov caps ho (hd hn) hl lo
  · push Not at lo
    obtain ⟨x,hx,hlo⟩ := lo
    exact (lowVertex hn hu (by omega) hm c' c ho hl x hx hlo).1

end

section

def ref6_5 : List (List E) := []

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cov6_5 : Covered 6 5 ref6_5 := by
  refine ⟨[],?_⟩
  decide +kernel

def ref6_6 : List (List E) := []

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cov6_6 : Covered 6 6 ref6_6 := by
  refine ⟨[],?_⟩
  decide +kernel

def ref6_7 : List (List E) := []

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cov6_7 : Covered 6 7 ref6_7 := by
  refine ⟨[],?_⟩
  decide +kernel

def ref6_8 : List (List E) := []

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cov6_8 : Covered 6 8 ref6_8 := by
  refine ⟨[],?_⟩
  decide +kernel

def ref6_9 : List (List E) := [
  [(0,1),(0,2),(0,3),(1,4),(1,5),(2,4),(2,5),(3,4),(3,5)],
  [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,4),(3,5),(4,5)]]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cov6_9 : Covered 6 9 ref6_9 := by
  refine ⟨[
    (0,[0,1,2,3,4,5]),
    (1,[0,1,2,3,4,5]),
    (1,[0,2,3,1,4,5])],?_⟩
  decide +kernel

def ref6_10 : List (List E) := [
  [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(4,5)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(2,5),(3,4),(4,5)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,5),(3,5),(4,5)],
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(2,4),(3,5),(4,5)]]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cov6_10 : Covered 6 10 ref6_10 := by
  refine ⟨[
    (0,[0,1,2,3,4,5]),
    (1,[0,1,2,3,4,5]),
    (1,[0,1,3,2,4,5]),
    (2,[0,1,2,3,4,5]),
    (3,[0,1,2,3,4,5])],?_⟩
  decide +kernel

def ref6_11 : List (List E) := [
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,5),(3,4),(3,5),(4,5)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(2,4),(2,5),(3,4),(3,5),(4,5)],
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5)],
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(2,3),(2,5),(4,5)],
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(4,5)]]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cov6_11 : Covered 6 11 ref6_11 := by
  refine ⟨[
    (1,[2,0,4,3,1,5]),
    (1,[0,2,4,3,1,5]),
    (1,[0,4,2,3,1,5]),
    (0,[0,3,4,1,2,5]),
    (0,[0,3,1,4,2,5]),
    (0,[0,1,3,4,2,5]),
    (2,[0,1,2,3,4,5]),
    (3,[0,1,2,3,4,5]),
    (4,[0,1,2,3,4,5])],?_⟩
  decide +kernel

def top6 : List (List E) := [
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,5),(3,4),(3,5),(4,5)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(2,4),(2,5),(3,4),(3,5),(4,5)]]

theorem topOK6 : ∀ T ∈ top6, ∃ K : MultiGraph 6 11, BalancedWeakSubdivision K ∧
    ∃ q, (edges K q).Perm T := by
  intro T ht
  simp only [top6,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨J6,balanced6,Equiv.refl _,by decide +kernel⟩
  · exact ⟨J6b,balanced6b,Equiv.refl _,by decide +kernel⟩

end

section

def ref7_6 : List (List E) := []

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cov7_6 : Covered 7 6 ref7_6 := by
  refine ⟨[],?_⟩
  decide +kernel

def ref7_7 : List (List E) := []

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cov7_7 : Covered 7 7 ref7_7 := by
  refine ⟨[],?_⟩
  decide +kernel

def ref7_8 : List (List E) := []

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cov7_8 : Covered 7 8 ref7_8 := by
  refine ⟨[],?_⟩
  decide +kernel

def ref7_9 : List (List E) := []

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cov7_9 : Covered 7 9 ref7_9 := by
  refine ⟨[],?_⟩
  decide +kernel

def ref7_10 : List (List E) := []

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cov7_10 : Covered 7 10 ref7_10 := by
  refine ⟨[],?_⟩
  decide +kernel

def ref7_11 : List (List E) := [
  [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,5),(2,6),(3,4),(3,5),(4,6)],
  [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,3),(2,5),(3,4),(4,6),(5,6)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(2,6),(3,4),(3,6),(4,5),(5,6)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(2,5),(3,4),(3,6),(4,6),(5,6)]]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cov7_11 : Covered 7 11 ref7_11 := by
  refine ⟨[
    (0,[0,1,2,3,4,5,6]),
    (0,[0,1,3,4,2,5,6]),
    (1,[0,1,2,3,4,5,6]),
    (1,[0,1,3,2,4,5,6]),
    (0,[0,3,4,1,2,5,6]),
    (2,[0,1,2,3,4,5,6]),
    (2,[0,1,2,4,3,5,6]),
    (3,[0,1,2,3,4,5,6]),
    (1,[0,2,3,4,1,5,6]),
    (1,[0,3,2,4,1,5,6])],?_⟩
  decide +kernel

def ref7_12 : List (List E) := [
  [(0,1),(0,3),(0,4),(0,5),(1,2),(1,6),(2,3),(2,4),(2,5),(3,6),(4,6),(5,6)],
  [(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,6),(5,6)],
  [(0,1),(0,3),(0,4),(0,5),(1,2),(1,3),(1,6),(2,4),(2,5),(2,6),(3,6),(4,5)],
  [(0,1),(0,3),(0,4),(0,5),(1,2),(1,3),(1,6),(2,4),(2,5),(2,6),(3,4),(5,6)],
  [(0,1),(0,3),(0,4),(0,5),(1,2),(1,3),(1,6),(2,3),(2,4),(2,6),(4,5),(5,6)],
  [(0,1),(0,3),(0,4),(0,5),(1,2),(1,3),(1,6),(2,3),(2,4),(2,5),(4,6),(5,6)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(2,5),(2,6),(3,4),(3,5),(4,6)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(2,3),(2,5),(3,6),(4,5),(4,6)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(2,3),(2,5),(3,4),(4,6),(5,6)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(2,3),(2,6),(4,5),(4,6),(5,6)],
  [(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,5)],
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,6),(2,6),(3,4),(4,5),(5,6)],
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,6),(2,4),(3,5),(4,6),(5,6)],
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,6),(2,3),(4,5),(4,6),(5,6)],
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(2,6),(3,6),(4,5),(5,6)],
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(2,4),(3,5),(4,6),(5,6)],
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(2,3),(4,5),(4,6),(5,6)]]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cov7_12 : Covered 7 12 ref7_12 := by
  refine ⟨[
    (0,[0,2,6,1,3,4,5]),
    (1,[0,1,2,3,4,5,6]),
    (1,[1,2,0,3,4,5,6]),
    (2,[0,1,2,3,4,5,6]),
    (3,[0,1,2,3,4,5,6]),
    (4,[0,1,2,3,4,5,6]),
    (5,[0,1,2,3,4,5,6]),
    (4,[2,1,0,3,6,4,5]),
    (3,[1,0,2,3,6,4,5]),
    (2,[1,0,2,3,6,4,5]),
    (5,[1,0,2,3,6,4,5]),
    (4,[1,0,2,3,6,4,5]),
    (4,[1,2,0,3,6,4,5]),
    (6,[0,1,2,3,4,5,6]),
    (7,[0,1,2,3,4,5,6]),
    (8,[0,1,2,3,4,5,6]),
    (6,[1,0,2,5,6,3,4]),
    (7,[0,2,1,3,4,5,6]),
    (8,[0,2,1,3,4,5,6]),
    (7,[2,0,1,3,5,4,6]),
    (8,[2,0,1,3,5,4,6]),
    (9,[0,1,2,3,4,5,6]),
    (10,[0,1,2,3,4,5,6]),
    (6,[1,2,0,5,6,3,4]),
    (11,[0,1,2,3,4,5,6]),
    (11,[0,1,2,4,5,3,6]),
    (11,[0,1,4,5,2,3,6]),
    (12,[0,1,2,3,4,5,6]),
    (12,[0,1,3,2,4,5,6]),
    (13,[0,1,2,3,4,5,6]),
    (14,[0,1,2,3,4,5,6]),
    (15,[0,1,2,3,4,5,6]),
    (15,[0,1,2,4,3,5,6]),
    (15,[0,1,4,2,3,5,6]),
    (16,[0,1,2,3,4,5,6]),
    (17,[0,1,2,3,4,5,6])],?_⟩
  decide +kernel

def top7 : List (List E) := [
  [(0,1),(0,3),(0,4),(0,5),(1,2),(1,6),(2,3),(2,4),(2,5),(3,6),(4,6),(5,6)]]

theorem topOK7 : ∀ T ∈ top7, ∃ K : MultiGraph 7 12, BalancedWeakSubdivision K ∧
    ∃ q, (edges K q).Perm T := by
  intro T ht
  simp only [top7,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl
  · exact ⟨J7,balanced7,Equiv.refl _,by decide +kernel⟩

end

section

def ref8_7 : List (List E) := []

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cov8_7 : Covered 8 7 ref8_7 := by
  refine ⟨[],?_⟩
  decide +kernel

def ref8_8 : List (List E) := []

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cov8_8 : Covered 8 8 ref8_8 := by
  refine ⟨[],?_⟩
  decide +kernel

def ref8_9 : List (List E) := []

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cov8_9 : Covered 8 9 ref8_9 := by
  refine ⟨[],?_⟩
  decide +kernel

def ref8_10 : List (List E) := []

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cov8_10 : Covered 8 10 ref8_10 := by
  refine ⟨[],?_⟩
  decide +kernel

def ref8_11 : List (List E) := []

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cov8_11 : Covered 8 11 ref8_11 := by
  refine ⟨[],?_⟩
  decide +kernel

def ref8_12 : List (List E) := [
  [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,6),(3,7),(4,5),(4,6),(5,7)],
  [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,4),(3,6),(4,7),(5,6),(5,7)],
  [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,4),(3,6),(4,5),(5,7),(6,7)],
  [(0,1),(0,2),(0,3),(1,4),(1,5),(2,4),(2,6),(3,5),(3,6),(4,7),(5,7),(6,7)],
  [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,6),(4,5),(4,7),(5,7),(6,7)],
  [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cov8_12 : Covered 8 12 ref8_12 := by
  refine ⟨[
    (0,[0,1,2,3,4,5,6,7]),
    (1,[0,1,2,3,4,5,6,7]),
    (2,[0,1,2,3,4,5,6,7]),
    (0,[0,2,1,3,6,7,4,5]),
    (1,[0,1,3,2,4,5,6,7]),
    (2,[0,1,3,2,4,5,6,7]),
    (1,[0,3,1,2,4,6,5,7]),
    (2,[0,3,1,2,4,6,5,7]),
    (3,[0,1,2,3,4,5,6,7]),
    (0,[2,0,6,7,3,1,4,5]),
    (0,[0,2,3,1,6,7,4,5]),
    (0,[1,0,4,5,2,3,6,7]),
    (2,[5,7,1,4,6,2,0,3]),
    (2,[5,7,1,4,2,6,0,3]),
    (4,[0,1,2,3,4,5,6,7]),
    (2,[1,0,5,4,3,2,7,6]),
    (2,[1,0,4,5,3,2,7,6]),
    (0,[1,4,5,0,6,7,2,3]),
    (2,[5,1,4,7,0,3,2,6]),
    (2,[1,5,4,0,7,3,2,6]),
    (2,[1,4,5,0,3,7,2,6]),
    (4,[0,2,3,1,6,4,5,7]),
    (4,[2,0,3,6,1,7,4,5]),
    (4,[2,3,0,6,1,7,4,5]),
    (5,[0,1,2,3,4,5,6,7])],?_⟩
  decide +kernel

def ref8_13 : List (List E) := [
  [(0,1),(0,3),(0,4),(1,2),(1,5),(2,3),(2,4),(3,6),(3,7),(4,6),(4,7),(5,6),(5,7)],
  [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,6),(1,7),(2,6),(3,7),(4,5),(4,7),(5,6)],
  [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,6),(1,7),(2,6),(3,6),(4,5),(4,7),(5,7)],
  [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,6),(1,7),(2,6),(3,4),(4,7),(5,6),(5,7)],
  [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,6),(1,7),(2,6),(3,4),(4,5),(5,7),(6,7)],
  [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,6),(1,7),(2,3),(4,6),(4,7),(5,6),(5,7)],
  [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,6),(1,7),(2,3),(4,5),(4,6),(5,7),(6,7)],
  [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,6),(2,7),(3,7),(4,6),(5,6),(5,7)],
  [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,6),(2,7),(3,6),(4,5),(5,7),(6,7)],
  [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,6),(2,7),(3,4),(5,6),(5,7),(6,7)],
  [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,5),(2,6),(3,5),(3,7),(4,6),(4,7)],
  [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,5),(2,6),(3,4),(3,7),(4,7),(5,6)],
  [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,5),(2,6),(3,4),(3,7),(4,5),(6,7)],
  [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,3),(2,5),(3,4),(4,6),(5,7),(6,7)],
  [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,3),(2,4),(3,4),(5,6),(5,7),(6,7)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(2,7),(3,5),(3,7),(4,6),(4,7),(5,6)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(2,7),(3,5),(3,7),(4,5),(4,6),(6,7)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(2,7),(3,4),(3,7),(4,5),(5,6),(6,7)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(2,5),(3,6),(3,7),(4,6),(4,7),(5,7)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(2,5),(3,6),(3,7),(4,5),(4,7),(6,7)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(2,5),(3,4),(3,7),(4,7),(5,6),(6,7)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(2,5),(3,4),(3,7),(4,6),(5,7),(6,7)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(2,6),(3,7),(4,6),(4,7),(5,6),(5,7)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(2,6),(3,7),(4,5),(4,7),(5,6),(6,7)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(2,6),(3,6),(4,5),(4,7),(5,7),(6,7)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(2,6),(3,5),(4,6),(4,7),(5,7),(6,7)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(2,3),(4,6),(4,7),(5,6),(5,7),(6,7)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,5),(3,6),(4,7),(5,6),(5,7),(6,7)],
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,6),(1,7),(2,6),(2,7),(3,4),(3,6),(4,5),(5,7)],
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,6),(1,7),(2,6),(2,7),(3,4),(3,5),(4,5),(6,7)],
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,6),(1,7),(2,3),(2,6),(3,7),(4,5),(4,7),(5,6)],
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,6),(1,7),(2,3),(2,6),(3,6),(4,5),(4,7),(5,7)],
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,6),(1,7),(2,3),(2,6),(3,4),(4,5),(5,7),(6,7)],
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,6),(2,7),(3,4),(3,7),(4,5),(5,6),(6,7)],
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,6),(2,6),(3,4),(3,7),(4,5),(5,7),(6,7)]]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cov8_13 : Covered 8 13 ref8_13 := by
  refine ⟨[
    (1,[0,1,2,3,4,5,6,7]),
    (1,[0,1,2,3,5,4,6,7]),
    (2,[0,1,2,3,4,5,6,7]),
    (3,[0,1,2,3,4,5,6,7]),
    (4,[0,1,2,3,4,5,6,7]),
    (3,[0,1,3,2,4,5,6,7]),
    (4,[0,1,3,2,4,5,6,7]),
    (1,[1,0,2,3,6,7,5,4]),
    (2,[1,0,2,3,6,7,4,5]),
    (5,[0,1,2,3,4,5,6,7]),
    (6,[0,1,2,3,4,5,6,7]),
    (7,[0,1,2,3,4,5,6,7]),
    (7,[1,0,2,3,4,6,5,7]),
    (7,[0,1,2,4,3,5,6,7]),
    (8,[0,1,2,3,4,5,6,7]),
    (7,[1,0,2,4,3,6,5,7]),
    (8,[0,1,2,4,3,5,6,7]),
    (9,[0,1,2,3,4,5,6,7]),
    (7,[0,1,4,2,3,5,6,7]),
    (8,[0,1,3,2,4,5,6,7]),
    (8,[0,1,3,4,2,5,6,7]),
    (7,[1,0,4,2,3,6,5,7]),
    (8,[0,1,4,2,3,5,6,7]),
    (8,[0,1,4,3,2,5,6,7]),
    (9,[0,1,3,4,2,5,6,7]),
    (0,[3,4,0,6,7,2,1,5]),
    (0,[3,4,0,6,2,7,1,5]),
    (0,[3,4,0,2,6,7,1,5]),
    (10,[0,1,2,3,4,5,6,7]),
    (11,[0,1,2,3,4,5,6,7]),
    (12,[0,1,2,3,4,5,6,7]),
    (12,[0,1,2,4,3,5,6,7]),
    (12,[0,1,3,4,2,7,5,6]),
    (12,[0,1,4,3,2,5,7,6]),
    (11,[0,1,3,4,2,7,5,6]),
    (13,[0,1,2,3,4,5,6,7]),
    (13,[0,1,3,2,4,5,6,7]),
    (14,[0,1,2,3,4,5,6,7]),
    (15,[0,1,2,3,4,5,6,7]),
    (16,[0,1,2,3,4,5,6,7]),
    (16,[0,1,2,4,3,5,6,7]),
    (17,[0,1,2,3,4,5,6,7]),
    (17,[0,1,2,4,3,5,6,7]),
    (15,[1,0,2,5,6,3,4,7]),
    (18,[0,1,2,3,4,5,6,7]),
    (19,[0,1,2,3,4,5,6,7]),
    (19,[0,1,2,4,3,5,6,7]),
    (20,[0,1,2,3,4,5,6,7]),
    (21,[0,1,2,3,4,5,6,7]),
    (21,[0,1,2,4,3,5,6,7]),
    (21,[1,0,2,5,6,4,3,7]),
    (18,[1,0,2,5,6,3,4,7]),
    (19,[1,0,2,5,6,4,3,7]),
    (20,[1,0,2,5,6,3,4,7]),
    (22,[0,1,2,3,4,5,6,7]),
    (23,[0,1,2,3,4,5,6,7]),
    (23,[0,1,3,2,4,5,7,6]),
    (24,[0,1,2,3,4,5,6,7]),
    (25,[0,1,2,3,4,5,6,7]),
    (25,[1,0,2,3,5,4,6,7]),
    (25,[0,1,3,2,4,5,6,7]),
    (25,[1,0,3,2,5,4,6,7]),
    (26,[0,1,2,3,4,5,6,7]),
    (27,[0,1,2,3,4,5,6,7]),
    (28,[0,1,2,3,4,5,6,7]),
    (28,[0,1,2,4,3,5,6,7]),
    (29,[0,1,2,3,4,5,6,7]),
    (30,[0,1,2,3,4,5,6,7]),
    (30,[0,1,2,3,5,4,6,7]),
    (31,[0,1,2,3,4,5,6,7]),
    (28,[0,1,3,4,5,2,6,7]),
    (32,[0,1,2,3,4,5,6,7]),
    (28,[0,1,4,3,5,2,6,7]),
    (32,[0,1,3,2,4,5,6,7]),
    (32,[0,1,3,4,2,5,6,7]),
    (29,[0,1,3,4,5,2,6,7]),
    (30,[0,2,3,1,4,5,6,7]),
    (30,[0,2,3,1,5,4,6,7]),
    (30,[0,2,3,4,5,1,6,7]),
    (33,[0,1,2,3,4,5,6,7]),
    (30,[0,2,3,5,4,1,6,7]),
    (33,[0,1,2,5,4,3,6,7]),
    (33,[0,1,2,4,3,5,6,7]),
    (33,[0,1,2,4,5,3,6,7]),
    (31,[0,2,3,1,4,5,6,7]),
    (31,[0,2,3,4,5,1,6,7]),
    (34,[0,1,2,3,4,5,6,7]),
    (34,[0,1,2,4,3,5,6,7]),
    (28,[0,3,4,5,1,2,6,7]),
    (33,[0,3,4,5,1,2,7,6]),
    (33,[0,5,4,3,1,2,6,7]),
    (34,[0,3,4,5,1,2,7,6]),
    (32,[0,2,3,4,5,1,6,7]),
    (28,[0,4,3,5,1,2,6,7]),
    (33,[0,4,3,5,1,2,7,6]),
    (33,[0,4,5,3,1,2,6,7]),
    (34,[0,4,3,5,1,2,7,6]),
    (32,[0,3,2,4,5,1,6,7]),
    (32,[0,3,4,2,5,1,6,7]),
    (29,[0,3,4,5,1,2,6,7])],?_⟩
  decide +kernel

def top8 : List (List E) := [
  [(0,1),(0,3),(0,4),(1,2),(1,5),(2,3),(2,4),(3,6),(3,7),(4,6),(4,7),(5,6),(5,7)]]

theorem topOK8 : ∀ T ∈ top8, ∃ K : MultiGraph 8 13, BalancedWeakSubdivision K ∧
    ∃ q, (edges K q).Perm T := by
  intro T ht
  simp only [top8,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl
  · exact ⟨J8,balanced8,Equiv.refl _,by decide +kernel⟩

end

section

def ref9_8 : List (List E) := []

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cov9_8 : Covered 9 8 ref9_8 := by
  refine ⟨[],?_⟩
  decide +kernel

def ref9_9 : List (List E) := []

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cov9_9 : Covered 9 9 ref9_9 := by
  refine ⟨[],?_⟩
  decide +kernel

def ref9_10 : List (List E) := []

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cov9_10 : Covered 9 10 ref9_10 := by
  refine ⟨[],?_⟩
  decide +kernel

def ref9_11 : List (List E) := []

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cov9_11 : Covered 9 11 ref9_11 := by
  refine ⟨[],?_⟩
  decide +kernel

def ref9_12 : List (List E) := []

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cov9_12 : Covered 9 12 ref9_12 := by
  refine ⟨[],?_⟩
  decide +kernel

def ref9_13 : List (List E) := []

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cov9_13 : Covered 9 13 ref9_13 := by
  refine ⟨[],?_⟩
  decide +kernel

def ref9_14 : List (List E) := [
  [(0,1),(0,3),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,8),(4,6),(4,7),(5,7),(5,8),(6,8)],
  [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,7),(3,8),(4,5),(4,7),(5,6),(6,8)],
  [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,7),(3,8),(4,5),(4,6),(5,7),(6,8)],
  [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,7),(3,8),(4,5),(4,6),(5,6),(7,8)],
  [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,5),(3,7),(4,6),(4,8),(5,7),(6,8)],
  [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,5),(3,7),(4,6),(4,7),(5,8),(6,8)],
  [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,4),(3,7),(4,8),(5,6),(5,8),(6,7)],
  [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,4),(3,7),(4,7),(5,6),(5,8),(6,8)],
  [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,4),(3,7),(4,5),(5,8),(6,7),(6,8)],
  [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,4),(3,7),(4,5),(5,6),(6,8),(7,8)],
  [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,5),(2,7),(3,4),(3,8),(4,8),(5,7),(6,7),(6,8)],
  [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,5),(2,7),(3,4),(3,8),(4,7),(5,8),(6,7),(6,8)],
  [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,5),(2,7),(3,4),(3,8),(4,7),(5,6),(6,8),(7,8)],
  [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,5),(2,7),(3,4),(3,8),(4,5),(6,7),(6,8),(7,8)],
  [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,5),(2,7),(3,4),(3,7),(4,6),(5,8),(6,8),(7,8)],
  [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,5),(2,6),(3,4),(3,7),(4,8),(5,8),(6,7),(7,8)],
  [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,5),(2,6),(3,4),(3,7),(4,7),(5,8),(6,8),(7,8)],
  [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,3),(2,7),(3,4),(4,8),(5,7),(5,8),(6,7),(6,8)],
  [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,3),(2,7),(3,4),(4,8),(5,6),(5,8),(6,7),(7,8)],
  [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,3),(2,7),(3,4),(4,7),(5,6),(5,8),(6,8),(7,8)],
  [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,3),(2,7),(3,4),(4,5),(5,8),(6,7),(6,8),(7,8)],
  [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,3),(2,4),(3,4),(5,7),(5,8),(6,7),(6,8),(7,8)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(2,6),(3,4),(3,7),(4,8),(5,7),(5,8),(6,7),(6,8)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(2,6),(3,4),(3,7),(4,8),(5,6),(5,8),(6,7),(7,8)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(2,6),(3,4),(3,7),(4,7),(5,6),(5,8),(6,8),(7,8)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(2,6),(3,4),(3,7),(4,6),(5,7),(5,8),(6,8),(7,8)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(2,3),(3,4),(4,6),(5,7),(5,8),(6,7),(6,8),(7,8)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(2,4),(3,4),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8)]]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cov9_14 : Covered 9 14 ref9_14 := by
  refine ⟨[
    (1,[0,1,2,3,4,5,6,7,8]),
    (2,[0,1,2,3,4,5,6,7,8]),
    (3,[0,1,2,3,4,5,6,7,8]),
    (1,[0,1,2,4,3,5,6,7,8]),
    (0,[0,1,5,3,4,2,6,8,7]),
    (4,[0,1,2,3,4,5,6,7,8]),
    (4,[0,3,4,1,2,5,7,6,8]),
    (5,[0,1,2,3,4,5,6,7,8]),
    (5,[0,2,1,3,4,7,8,5,6]),
    (1,[0,2,1,4,3,7,8,5,6]),
    (2,[0,1,2,4,3,5,6,7,8]),
    (3,[0,1,2,4,3,5,6,7,8]),
    (1,[0,2,1,3,4,7,8,5,6]),
    (6,[0,1,2,3,4,5,6,7,8]),
    (6,[0,1,2,3,4,6,5,7,8]),
    (7,[0,1,2,3,4,5,6,7,8]),
    (8,[0,1,2,3,4,5,6,7,8]),
    (9,[0,1,2,3,4,5,6,7,8]),
    (8,[0,1,2,4,3,5,6,7,8]),
    (9,[0,1,2,4,3,5,6,7,8]),
    (6,[0,2,1,3,4,7,8,6,5]),
    (7,[0,2,1,3,4,7,8,5,6]),
    (1,[0,1,4,2,3,5,6,7,8]),
    (0,[0,1,3,5,4,2,6,8,7]),
    (4,[0,1,3,2,4,5,6,7,8]),
    (4,[0,3,1,4,2,5,7,6,8]),
    (5,[0,1,3,2,4,5,6,7,8]),
    (5,[0,2,3,1,4,7,8,5,6]),
    (1,[0,2,4,1,3,7,8,5,6]),
    (0,[0,1,3,4,5,2,6,8,7]),
    (4,[0,1,3,4,2,5,6,7,8]),
    (4,[0,3,1,2,4,5,7,6,8]),
    (1,[0,4,1,2,3,5,7,6,8]),
    (5,[0,3,1,2,4,5,7,6,8]),
    (5,[0,3,2,1,4,7,5,8,6]),
    (1,[0,4,2,1,3,7,5,8,6]),
    (5,[0,1,3,4,2,5,6,7,8]),
    (5,[0,3,1,4,2,5,7,6,8]),
    (5,[0,3,4,1,2,7,5,6,8]),
    (5,[0,2,3,4,1,7,8,5,6]),
    (5,[0,3,2,4,1,7,5,8,6]),
    (5,[0,3,4,2,1,7,5,6,8]),
    (1,[0,4,2,3,1,7,5,8,6]),
    (1,[0,2,4,3,1,7,8,5,6]),
    (10,[0,1,2,3,4,5,6,7,8]),
    (10,[0,2,1,3,4,5,7,6,8]),
    (11,[0,1,2,3,4,5,6,7,8]),
    (12,[0,1,2,3,4,5,6,7,8]),
    (11,[0,2,1,3,4,5,7,6,8]),
    (12,[0,2,1,3,4,5,7,6,8]),
    (13,[0,1,2,3,4,5,6,7,8]),
    (11,[0,1,2,4,3,5,6,7,8]),
    (12,[0,1,2,4,3,5,6,7,8]),
    (14,[0,1,2,3,4,5,6,7,8]),
    (11,[0,2,1,4,3,5,7,6,8]),
    (12,[0,2,1,4,3,5,7,6,8]),
    (14,[0,1,2,4,3,5,6,7,8]),
    (13,[0,1,2,4,3,5,6,7,8]),
    (2,[0,1,4,2,3,5,6,7,8]),
    (3,[0,1,4,2,3,5,6,7,8]),
    (1,[0,2,3,1,4,7,8,5,6]),
    (1,[0,2,3,4,1,7,8,5,6]),
    (15,[0,1,2,3,4,5,6,7,8]),
    (15,[0,1,2,3,4,6,5,7,8]),
    (16,[0,1,2,3,4,5,6,7,8]),
    (6,[0,1,3,4,2,5,6,7,8]),
    (6,[0,1,3,4,2,6,5,7,8]),
    (11,[0,1,3,4,2,5,6,8,7]),
    (12,[0,1,3,4,2,5,6,8,7]),
    (11,[0,1,4,3,2,5,6,7,8]),
    (12,[0,1,4,3,2,5,6,7,8]),
    (15,[0,1,3,4,2,5,6,7,8]),
    (15,[0,1,3,4,2,6,5,7,8]),
    (7,[0,1,3,4,2,5,6,7,8]),
    (10,[0,1,3,4,2,5,6,8,7]),
    (10,[0,2,3,4,1,5,7,8,6]),
    (16,[0,1,3,4,2,5,6,7,8]),
    (8,[0,1,3,4,2,5,6,7,8]),
    (9,[0,1,3,4,2,5,6,7,8]),
    (11,[0,2,3,4,1,7,5,8,6]),
    (12,[0,2,3,4,1,7,5,8,6]),
    (14,[0,1,3,4,2,6,5,7,8]),
    (13,[0,1,3,4,2,5,6,8,7]),
    (17,[0,1,2,3,4,5,6,7,8]),
    (18,[0,1,2,3,4,5,6,7,8]),
    (18,[0,1,2,3,4,6,5,7,8]),
    (19,[0,1,2,3,4,5,6,7,8]),
    (20,[0,1,2,3,4,5,6,7,8]),
    (8,[0,1,4,3,2,5,6,7,8]),
    (9,[0,1,4,3,2,5,6,7,8]),
    (11,[0,2,4,3,1,7,5,8,6]),
    (12,[0,2,4,3,1,7,5,8,6]),
    (14,[0,1,4,3,2,6,5,7,8]),
    (13,[0,1,4,3,2,5,6,8,7]),
    (6,[0,2,3,4,1,7,8,6,5]),
    (7,[0,2,3,4,1,7,8,5,6]),
    (20,[0,1,4,3,2,5,6,7,8]),
    (17,[0,1,3,2,4,5,6,7,8]),
    (18,[0,1,3,2,4,5,6,7,8]),
    (18,[0,1,3,2,4,6,5,7,8]),
    (19,[0,1,3,2,4,5,6,7,8]),
    (20,[0,1,3,2,4,5,6,7,8]),
    (20,[0,1,3,4,2,5,6,7,8]),
    (21,[0,1,2,3,4,5,6,7,8]),
    (15,[0,3,4,1,2,7,8,6,5]),
    (11,[0,3,4,1,2,8,7,5,6]),
    (12,[0,3,4,1,2,8,7,5,6]),
    (11,[0,4,3,1,2,7,8,5,6]),
    (12,[0,4,3,1,2,7,8,5,6]),
    (6,[0,3,4,1,2,7,8,6,5]),
    (11,[0,3,4,2,1,8,7,5,6]),
    (12,[0,3,4,2,1,8,7,5,6]),
    (13,[0,3,4,1,2,8,5,6,7]),
    (9,[0,3,4,1,2,7,5,6,8]),
    (8,[0,3,4,1,2,7,5,6,8]),
    (14,[0,3,4,1,2,7,6,5,8]),
    (11,[0,4,3,2,1,7,8,5,6]),
    (12,[0,4,3,2,1,7,8,5,6]),
    (8,[0,4,3,1,2,5,7,6,8]),
    (9,[0,4,3,1,2,5,7,6,8]),
    (14,[0,4,3,1,2,6,7,5,8]),
    (13,[0,4,3,1,2,5,8,6,7]),
    (6,[0,3,4,2,1,7,8,6,5]),
    (22,[0,1,2,3,4,5,6,7,8]),
    (23,[0,1,2,3,4,5,6,7,8]),
    (23,[0,1,2,4,3,5,6,8,7]),
    (24,[0,1,2,3,4,5,6,7,8]),
    (25,[0,1,2,3,4,5,6,7,8]),
    (25,[0,2,1,3,4,6,5,7,8]),
    (25,[0,1,2,4,3,5,6,7,8]),
    (25,[0,2,1,4,3,6,5,7,8]),
    (10,[0,3,4,2,1,8,5,7,6]),
    (10,[0,3,4,1,2,8,5,6,7]),
    (16,[0,3,4,1,2,7,5,6,8]),
    (7,[0,3,4,1,2,7,5,6,8]),
    (7,[0,3,4,2,1,7,8,5,6]),
    (24,[0,3,4,1,2,7,5,6,8]),
    (17,[0,2,3,4,1,7,8,5,6]),
    (18,[0,2,3,4,1,7,8,6,5]),
    (20,[0,2,3,4,1,7,5,6,8]),
    (20,[0,4,3,2,1,5,7,6,8]),
    (19,[0,2,3,4,1,7,5,6,8]),
    (26,[0,1,2,3,4,5,6,7,8]),
    (17,[0,3,2,4,1,7,8,5,6]),
    (18,[0,3,2,4,1,7,8,6,5]),
    (20,[0,3,2,4,1,7,5,6,8]),
    (20,[0,3,4,2,1,5,7,6,8]),
    (19,[0,3,2,4,1,7,5,6,8]),
    (26,[0,2,1,3,4,5,6,8,7]),
    (26,[0,2,3,1,4,5,6,8,7]),
    (27,[0,1,2,3,4,5,6,7,8]),
    (21,[0,2,3,4,1,5,6,8,7])],?_⟩
  decide +kernel

def top9 : List (List E) := [
  [(0,1),(0,3),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,8),(4,6),(4,7),(5,7),(5,8),(6,8)]]

theorem topOK9 : ∀ T ∈ top9, ∃ K : MultiGraph 9 14, BalancedWeakSubdivision K ∧
    ∃ q, (edges K q).Perm T := by
  intro T ht
  simp only [top9,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl
  · exact ⟨J9,balanced9,Equiv.refl _,by decide +kernel⟩

end

/- Evaluate the representatives and compare all digits. In the equality
cases the lists of edges themselves certify a Petersen contraction. -/

section

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cap6_5 : ref6_5.all (checkCap 6 5) := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cap6_6 : ref6_6.all (checkCap 6 6) := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cap6_7 : ref6_7.all (checkCap 6 7) := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cap6_8 : ref6_8.all (checkCap 6 8) := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cap6_9 : ref6_9.all (checkCap 6 9) := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cap6_10 : ref6_10.all (checkCap 6 10) := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem both6 : ref6_11.all (fun t =>
    checkCap 6 11 t && (Table 6 11 (target 6) top6) t) := by decide +kernel

theorem cap6_11 : ref6_11.all (checkCap 6 11) :=
  List.all_eq_true.mpr fun e he => (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp both6 e he)).1

theorem checked6 : ref6_11.all (Table 6 11 (target 6) top6) :=
  List.all_eq_true.mpr fun e he => (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp both6 e he)).2

end

section

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cap7_6 : ref7_6.all (checkCap 7 6) := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cap7_7 : ref7_7.all (checkCap 7 7) := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cap7_8 : ref7_8.all (checkCap 7 8) := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cap7_9 : ref7_9.all (checkCap 7 9) := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cap7_10 : ref7_10.all (checkCap 7 10) := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cap7_11 : ref7_11.all (checkCap 7 11) := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem both7 : ref7_12.all (fun t =>
    checkCap 7 12 t && (Table 7 12 (target 7) top7) t) := by decide +kernel

theorem cap7_12 : ref7_12.all (checkCap 7 12) :=
  List.all_eq_true.mpr fun e he => (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp both7 e he)).1

theorem checked7 : ref7_12.all (Table 7 12 (target 7) top7) :=
  List.all_eq_true.mpr fun e he => (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp both7 e he)).2

end

section

theorem allCons {a : List E} {t : List (List E)} {p : List E → Bool}
    (h : p a = true) (ht : t.all p = true) : (a::t).all p = true := by
  rw [List.all_cons,h,ht]; rfl

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cap8_7 : ref8_7.all (checkCap 8 7) := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cap8_8 : ref8_8.all (checkCap 8 8) := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cap8_9 : ref8_9.all (checkCap 8 9) := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cap8_10 : ref8_10.all (checkCap 8 10) := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cap8_11 : ref8_11.all (checkCap 8 11) := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cap8_12 : ref8_12.all (checkCap 8 12) := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem both8 : ref8_13.all (fun t =>
    checkCap 8 13 t && (Table 8 13 (target 8) top8) t) := by
  unfold ref8_13
  iterate 35
    refine allCons ?_ ?_
    · decide +kernel
  rfl

theorem cap8_13 : ref8_13.all (checkCap 8 13) :=
  List.all_eq_true.mpr fun e he => (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp both8 e he)).1

theorem checked8 : ref8_13.all (Table 8 13 (target 8) top8) :=
  List.all_eq_true.mpr fun e he => (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp both8 e he)).2

end

section

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cap9_8 : ref9_8.all (checkCap 9 8) := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cap9_9 : ref9_9.all (checkCap 9 9) := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cap9_10 : ref9_10.all (checkCap 9 10) := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cap9_11 : ref9_11.all (checkCap 9 11) := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cap9_12 : ref9_12.all (checkCap 9 12) := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem cap9_13 : ref9_13.all (checkCap 9 13) := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem checked9 : ref9_14.all (Table 9 14 (target 9) top9) := by
  unfold ref9_14
  iterate 28
    refine allCons ?_ ?_
    · decide +kernel
  rfl

end

section

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 10000 in
theorem base5_10 : Base 5 10 := by
  apply base_simple (by decide) [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)] (by decide)
  decide +kernel

theorem upper5_10 : Upper 5 10 :=
  upperStep (by decide) (by decide) (by decide) upper5_9 (fun _ => upper4_8) base5_10

theorem upper6_4 : Upper 6 4 := few (by decide)

theorem upper6_5 : Upper 6 5 :=
  upperCases (by decide) (by decide) (by decide) upper6_4 upper5_3 upper5_4 cov6_5 cap6_5

theorem upper6_6 : Upper 6 6 :=
  upperCases (by decide) (by decide) (by decide) upper6_5 upper5_4 upper5_5 cov6_6 cap6_6

theorem upper6_7 : Upper 6 7 :=
  upperCases (by decide) (by decide) (by decide) upper6_6 upper5_5 upper5_6 cov6_7 cap6_7

theorem upper6_8 : Upper 6 8 :=
  upperCases (by decide) (by decide) (by decide) upper6_7 upper5_6 upper5_7 cov6_8 cap6_8

theorem upper6_9 : Upper 6 9 :=
  upperCases (by decide) (by decide) (by decide) upper6_8 upper5_7 upper5_8 cov6_9 cap6_9

theorem upper6_10 : Upper 6 10 :=
  upperCases (by decide) (by decide) (by decide) upper6_9 upper5_8 upper5_9 cov6_10 cap6_10

theorem upper6_11 : Upper 6 11 :=
  upperCases (by decide) (by decide) (by decide) upper6_10 upper5_9 upper5_10 cov6_11 cap6_11

theorem budget6 (G : MultiGraph 6 11) : Goal G :=
  finalCases (by decide) (by decide) connected6b code6b upper6_10 upper5_9
    upper5_10 cov6_11 topOK6 checked6

theorem upper7_5 : Upper 7 5 := few (by decide)

theorem upper7_6 : Upper 7 6 :=
  upperCases (by decide) (by decide) (by decide) upper7_5 upper6_4 upper6_5 cov7_6 cap7_6

theorem upper7_7 : Upper 7 7 :=
  upperCases (by decide) (by decide) (by decide) upper7_6 upper6_5 upper6_6 cov7_7 cap7_7

theorem upper7_8 : Upper 7 8 :=
  upperCases (by decide) (by decide) (by decide) upper7_7 upper6_6 upper6_7 cov7_8 cap7_8

theorem upper7_9 : Upper 7 9 :=
  upperCases (by decide) (by decide) (by decide) upper7_8 upper6_7 upper6_8 cov7_9 cap7_9

theorem upper7_10 : Upper 7 10 :=
  upperCases (by decide) (by decide) (by decide) upper7_9 upper6_8 upper6_9 cov7_10 cap7_10

theorem upper7_11 : Upper 7 11 :=
  upperCases (by decide) (by decide) (by decide) upper7_10 upper6_9 upper6_10 cov7_11 cap7_11

theorem upper7_12 : Upper 7 12 :=
  upperCases (by decide) (by decide) (by decide) upper7_11 upper6_10 upper6_11 cov7_12 cap7_12

theorem budget7 (G : MultiGraph 7 12) : Goal G :=
  finalCases (by decide) (by decide) connected7 code7 upper7_11 upper6_10
    upper6_11 cov7_12 topOK7 checked7

theorem upper8_6 : Upper 8 6 := few (by decide)

theorem upper8_7 : Upper 8 7 :=
  upperCases (by decide) (by decide) (by decide) upper8_6 upper7_5 upper7_6 cov8_7 cap8_7

theorem upper8_8 : Upper 8 8 :=
  upperCases (by decide) (by decide) (by decide) upper8_7 upper7_6 upper7_7 cov8_8 cap8_8

theorem upper8_9 : Upper 8 9 :=
  upperCases (by decide) (by decide) (by decide) upper8_8 upper7_7 upper7_8 cov8_9 cap8_9

theorem upper8_10 : Upper 8 10 :=
  upperCases (by decide) (by decide) (by decide) upper8_9 upper7_8 upper7_9 cov8_10 cap8_10

theorem upper8_11 : Upper 8 11 :=
  upperCases (by decide) (by decide) (by decide) upper8_10 upper7_9 upper7_10 cov8_11 cap8_11

theorem upper8_12 : Upper 8 12 :=
  upperCases (by decide) (by decide) (by decide) upper8_11 upper7_10 upper7_11 cov8_12 cap8_12

theorem upper8_13 : Upper 8 13 :=
  upperCases (by decide) (by decide) (by decide) upper8_12 upper7_11 upper7_12 cov8_13 cap8_13

theorem budget8 (G : MultiGraph 8 13) : Goal G :=
  finalCases (by decide) (by decide) connected8 code8 upper8_12 upper7_11
    upper7_12 cov8_13 topOK8 checked8

theorem upper9_7 : Upper 9 7 := few (by decide)

theorem upper9_8 : Upper 9 8 :=
  upperCases (by decide) (by decide) (by decide) upper9_7 upper8_6 upper8_7 cov9_8 cap9_8

theorem upper9_9 : Upper 9 9 :=
  upperCases (by decide) (by decide) (by decide) upper9_8 upper8_7 upper8_8 cov9_9 cap9_9

theorem upper9_10 : Upper 9 10 :=
  upperCases (by decide) (by decide) (by decide) upper9_9 upper8_8 upper8_9 cov9_10 cap9_10

theorem upper9_11 : Upper 9 11 :=
  upperCases (by decide) (by decide) (by decide) upper9_10 upper8_9 upper8_10 cov9_11 cap9_11

theorem upper9_12 : Upper 9 12 :=
  upperCases (by decide) (by decide) (by decide) upper9_11 upper8_10 upper8_11 cov9_12 cap9_12

theorem upper9_13 : Upper 9 13 :=
  upperCases (by decide) (by decide) (by decide) upper9_12 upper8_11 upper8_12 cov9_13 cap9_13

theorem budget9 (G : MultiGraph 9 14) : Goal G :=
  finalCases (by decide) (by decide) connected9 code9 upper9_13 upper8_12
    upper8_13 cov9_14 topOK9 checked9

theorem budgets (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 9) (G : MultiGraph n (n+5))
    (hc : ConnectedWith G Finset.univ) : Goal G := by
  by_cases small : n ≤ 5
  · exact firstFive n hn small G hc
  have h : 6 ≤ n := by omega
  interval_cases n
  · exact budget6 G
  · exact budget7 G
  · exact budget8 G
  · exact budget9 G

end

end SmallBudget

theorem OMA.solution : OMA.R_arxiv_2407_20217_R1.H4 := by
  intro n hn hu G hc
  exact SmallBudget.budgets n hn hu G hc

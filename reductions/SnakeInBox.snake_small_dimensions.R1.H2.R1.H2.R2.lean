import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1
import Mathlib

/- Branch by the minimum number of flips of any coordinate. The parent supplies
   two distinct flips for every coordinate. Normalize the chosen minimum to
   coordinate zero, then translate the initial word to zero. One flip per
   edge leaves just two excess flips when the minimum is seven.

   This splits the possible minima into 2, 3, 4 and 5, 6, 7. Both groups
   use a common coordinate system. In the second group the two excess
   flips determine the full profile if the minimum is seven.

   The path trace and cube adjacency arguments adapt @edjez's merged parent. -/
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2
open SimpleGraph Finset SnakeInBox symmDiff

def H1 : Prop :=
  ¬ ∃ p : Fin 52 → Fin 7 → Bool, (Function.Injective p ∧
      ∀ i j, (∃ a, p i a ≠ p j a ∧ ∀ b, b ≠ a → p i b = p j b) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
    (∀ a, p 0 a = false) ∧
    (let c := fun a : Fin 7 => (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
      (fun t => t.1 a != t.2 a)
     (∀ a, c 0 ≤ c a) ∧ (2 ≤ c 0 ∧ c 0 ≤ 4))

def H2 : Prop :=
  ¬ ∃ p : Fin 52 → Fin 7 → Bool, (Function.Injective p ∧
      ∀ i j, (∃ a, p i a ≠ p j a ∧ ∀ b, b ≠ a → p i b = p j b) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
    (∀ a, p 0 a = false) ∧
    (let c := fun a : Fin 7 => (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
      (fun t => t.1 a != t.2 a)
     (∀ a, c 0 ≤ c a) ∧ (5 ≤ c 0 ∧ c 0 ≤ 7 ∧
       (c 0 = 7 → ∃ a b : Fin 7, ∀ i,
         c i = 7 + (if i = a then 1 else 0) + (if i = b then 1 else 0))))

theorem path_trace {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) (hi : p.toSubgraph.IsInduced) : (∀ i ≤ p.length, ∀ j ≤ p.length, p.getVert i = p.getVert j → i = j) ∧
      (∀ i ≤ p.length, ∀ j ≤ p.length, G.Adj (p.getVert i) (p.getVert j) ↔ i+1=j ∨ j+1=i) := by
  have inj (i : ℕ) (hi : i ≤ p.length) (j : ℕ) (hj : j ≤ p.length) (eqn : p.getVert i=p.getVert j) :
      i=j := hp.getVert_injOn hi hj eqn
  refine ⟨inj,?_⟩
  intro i hI j hJ
  constructor
  · intro edge
    have r := hi (p.mem_verts_toSubgraph.mpr (p.getVert_mem_support i))
      (p.mem_verts_toSubgraph.mpr (p.getVert_mem_support j)) edge
    obtain ⟨k,eqn,bound⟩ := p.toSubgraph_adj_iff.mp r
    rcases Sym2.eq_iff.mp eqn with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact .inl (by have := inj k (by omega) i hI h₁; have := inj (k+1) (by omega) j hJ h₂; omega)
    · exact .inr (by have := inj k (by omega) j hJ h₁; have := inj (k+1) (by omega) i hI h₂; omega)
  · rintro (rfl|rfl)
    · exact p.adj_getVert_succ (by omega)
    · exact (p.adj_getVert_succ (by omega)).symm

private theorem cube_adj {d : ℕ} (x y : Finset (Fin d)) :
    (Hypercube d).Adj x y ↔ (x ∆ y).card = 1 := by
  rw [Hypercube, fromRel_adj, symmDiff_comm y x, or_self]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro rfl
  simp at h

private theorem two_hits {α : Type} (pred : α → Bool)
    {n : Nat} (f : Fin n → α) (i j : Fin n) (hne : i ≠ j)
    (hi : pred (f i)) (hj : pred (f j)) :
    2 ≤ (List.ofFn f).countP pred := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.countP_cons]
    let g := fun k : Fin n => f k.succ
    have positive (k : Fin n) (h : pred (f k.succ)) :
        0 < (List.ofFn g).countP pred :=
      List.countP_pos_iff.mpr ⟨g k,List.mem_ofFn.mpr ⟨k,rfl⟩,h⟩
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact False.elim (hne rfl)
    · rename_i k
      have hk := positive k hj
      dsimp [g] at hk
      rw [if_pos hi]
      omega
    · rename_i k
      have hk := positive k hi
      dsimp [g] at hk
      rw [if_pos hj]
      omega
    · rename_i k l
      have ht := ih g k l (fun e => hne (congrArg Fin.succ e)) hi hj
      dsimp [g] at ht
      omega

private theorem cube_bits (x y : Finset (Fin 7)) :
    (∃ i, decide (i ∈ x) ≠ decide (i ∈ y) ∧ ∀ j, j ≠ i → decide (j ∈ x) = decide (j ∈ y)) ↔
        (Hypercube 7).Adj x y := by
  rw [cube_adj, Finset.card_eq_one]
  apply exists_congr
  intro i
  rw [Finset.ext_iff]
  simp only [decide_eq_decide, Finset.mem_symmDiff,Finset.mem_singleton]
  constructor
  · rintro ⟨hd,hs⟩ j
    by_cases e : j = i
    · subst j; simp only [ne_eq, decide_eq_decide] at hd; tauto
    · specialize hs j e; tauto
  · intro h
    constructor
    · specialize h i; simp only [ne_eq, decide_eq_decide]; tauto
    · intro j e
      specialize h j; tauto

theorem incidence (l : List ((Fin 7 → Bool) × (Fin 7 → Bool)))
    (h : ∀ t ∈ l, ∃ a, t.1 a ≠ t.2 a ∧ ∀ b, b ≠ a → t.1 b = t.2 b) :
    l.countP (fun t => t.1 0 != t.2 0) +
    l.countP (fun t => t.1 1 != t.2 1) +
    l.countP (fun t => t.1 2 != t.2 2) +
    l.countP (fun t => t.1 3 != t.2 3) +
    l.countP (fun t => t.1 4 != t.2 4) +
    l.countP (fun t => t.1 5 != t.2 5) +
    l.countP (fun t => t.1 6 != t.2 6) = l.length := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨a, ne, eq⟩ := h t (by simp)
    specialize ih (fun u hu => h u (by simp [hu]))
    simp only [List.countP_cons, List.length_cons]
    have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp [ne, eq 1 (by decide), eq 2 (by decide), eq 3 (by decide), eq 4 (by decide), eq 5 (by decide), eq 6 (by decide)]
      omega
    · simp [ne, eq 0 (by decide), eq 2 (by decide), eq 3 (by decide), eq 4 (by decide), eq 5 (by decide), eq 6 (by decide)]
      omega
    · simp [ne, eq 0 (by decide), eq 1 (by decide), eq 3 (by decide), eq 4 (by decide), eq 5 (by decide), eq 6 (by decide)]
      omega
    · simp [ne, eq 0 (by decide), eq 1 (by decide), eq 2 (by decide), eq 4 (by decide), eq 5 (by decide), eq 6 (by decide)]
      omega
    · simp [ne, eq 0 (by decide), eq 1 (by decide), eq 2 (by decide), eq 3 (by decide), eq 5 (by decide), eq 6 (by decide)]
      omega
    · simp [ne, eq 0 (by decide), eq 1 (by decide), eq 2 (by decide), eq 3 (by decide), eq 4 (by decide), eq 6 (by decide)]
      omega
    · simp [ne, eq 0 (by decide), eq 1 (by decide), eq 2 (by decide), eq 3 (by decide), eq 4 (by decide), eq 5 (by decide)]
      omega

theorem removeOne (e : Fin 7 → Nat) (n : Nat)
    (h : e 0 + e 1 + e 2 + e 3 + e 4 + e 5 + e 6 = n+1) :
    ∃ (a : Fin 7) (r : Fin 7 → Nat),
      (∀ i, e i = r i + (if i = a then 1 else 0)) ∧
      r 0 + r 1 + r 2 + r 3 + r 4 + r 5 + r 6 = n := by
  have ex : ∃ a, 1 ≤ e a := by
    apply Classical.byContradiction
    intro hn
    have u (i) : e i = 0 := Nat.eq_zero_of_not_pos fun p => hn ⟨i,p⟩
    simp [u] at h
  obtain ⟨a,ha⟩ := ex
  let r := fun i => e i - (if i = a then 1 else 0)
  refine ⟨a,r,?_,?_⟩
  · intro i
    dsimp [r]
    split
    · subst i; omega
    · omega
  have ea : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by omega
  rcases ea with e0|e1|e2|e3|e4|e5|e6 <;> subst a <;> simp [r] <;> omega

theorem profile (c : Fin 7 → Nat) (min7 : ∀ i, 7 ≤ c i)
    (total : c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 = 51) :
    ∃ a b : Fin 7, ∀ i, c i = 7 + (if i = a then 1 else 0) + (if i = b then 1 else 0) := by
  have h0 := min7 0
  have h1 := min7 1
  have h2 := min7 2
  have h3 := min7 3
  have h4 := min7 4
  have h5 := min7 5
  have h6 := min7 6
  obtain ⟨a,r,hr,t⟩ := removeOne (fun i => c i - 7) 1 (by dsimp; omega)
  obtain ⟨b,s,hs,u⟩ := removeOne r 0 t
  refine ⟨a,b,fun i => ?_⟩
  have z : s i = 0 := by
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases cases with e|e|e|e|e|e|e <;> subst i <;> omega
  specialize min7 i
  specialize hr i
  specialize hs i
  omega

private theorem smallest (c : Fin 7 → Nat) : ∃ a, ∀ b, c a ≤ c b := by
  have aux (n : Nat) : ∃ a, ∀ b, b.val ≤ n → c a ≤ c b := by
    induction n with
    | zero =>
      refine ⟨0, fun b h => ?_⟩
      have e : b = 0 := Fin.ext (by omega)
      subst b; exact Nat.le_refl _
    | succ n ih =>
      obtain ⟨a,ha⟩ := ih
      by_cases hn : n+1 < 7
      · let i : Fin 7 := ⟨n+1,hn⟩
        have hi : i.val = n+1 := rfl
        rcases Nat.le_total (c a) (c i) with h|h
        · refine ⟨a,fun b hb => ?_⟩
          by_cases e : b = i
          · exact e.symm ▸ h
          exact ha b (by omega)
        · refine ⟨i,fun b hb => ?_⟩
          by_cases e : b = i
          · subst b; exact Nat.le_refl _
          exact Nat.le_trans h (ha b (by omega))
      exact ⟨a,fun b _ => ha b (by omega)⟩
  obtain ⟨a,h⟩ := aux 6
  exact ⟨a,fun b => h b (by omega)⟩

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1.H2 := by
  intro low high x y walk hp hi len cross
  let p := fun (i : Fin 52) (d : Fin 7) => decide (d ∈ walk.getVert i.val)
  have order : Function.Injective p ∧
      ∀ i j, (∃ a, p i a ≠ p j a ∧ ∀ b, b ≠ a → p i b = p j b) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val := by
    obtain ⟨inj,edge⟩ := path_trace walk hp hi
    constructor
    · intro i j e
      apply Fin.ext
      apply inj _ (by omega) _ (by omega)
      ext d
      simpa [p] using congrFun e d
    intro i j
    exact (cube_bits _ _).trans (edge i.val (by omega) j.val (by omega))
  obtain ⟨inj,adj⟩ := order
  let c (x : Fin 7) := (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
    (fun t => t.1 x != t.2 x)
  obtain ⟨a,ha⟩ := smallest c
  let s := fun b : Fin 7 => if b = 0 then a else if b = a then 0 else b
  have inv (b) : s (s b) = b := by
    by_cases e : b = 0
    · subst b; by_cases h : a = 0 <;> simp [s,h]
    by_cases h : b = a
    · subst b; simp [s,e]
    simp [s,e,h]
  let q := fun (i : Fin 52) (b : Fin 7) => p i (s b) != p 0 (s b)
  have eq (i j b) : q i b = q j b ↔ p i (s b) = p j (s b) := by
    dsimp [q]
    cases p i (s b) <;> cases p j (s b) <;> cases p 0 (s b) <;> decide
  have good : Function.Injective q ∧
      ∀ i j, (∃ a, q i a ≠ q j a ∧ ∀ b, b ≠ a → q i b = q j b) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val := by
    constructor
    · intro i j h
      apply inj
      funext b
      simpa only [inv] using (eq i j (s b)).mp (congrFun h _)
    intro i j
    rw [← adj]
    constructor
    · rintro ⟨x,h,g⟩
      refine ⟨s x,mt (eq i j x).mpr h,fun y hy => ?_⟩
      have z : s y ≠ x := fun e => hy (by rw [← e,inv])
      simpa only [inv] using (eq i j (s y)).mp (g _ z)
    · rintro ⟨x,h,g⟩
      refine ⟨s x,fun e => h ?_,fun y hy => (eq i j y).mpr (g _ ?_)⟩
      · simpa only [inv] using (eq i j (s x)).mp e
      exact fun e => hy (by rw [← e,inv])
  have start (b) : q 0 b = false := by simp [q]
  let l := List.ofFn fun i : Fin 51 => (q i.castSucc, q i.succ)
  let d := fun b : Fin 7 => l.countP (fun t => t.1 b != t.2 b)
  have transport (b) : d b = c (s b) := by
    let f := fun t : (Fin 7 → Bool) × (Fin 7 → Bool) =>
      ((fun x => t.1 (s x) != p 0 (s x)), (fun x => t.2 (s x) != p 0 (s x)))
    let r := List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)
    have hl : l = r.map f := by rw [show r = _ from rfl, List.map_ofFn]; rfl
    change l.countP _ = r.countP _
    rw [hl,List.countP_map]
    apply congrArg (fun g => r.countP g)
    funext t
    dsimp [Function.comp,f]
    cases t.1 (s b) <;> cases t.2 (s b) <;> cases p 0 (s b) <;> decide
  have least (b) : d 0 ≤ d b := by
    rw [transport,transport,show s 0 = a by simp [s]]
    exact ha _
  have total := incidence l (by
    intro t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact (good.2 i.castSucc i.succ).mpr (.inl rfl))
  rw [show l.length = 51 from List.length_ofFn] at total
  change d 0 + d 1 + d 2 + d 3 + d 4 + d 5 + d 6 = 51 at total
  have lower : 2 ≤ d 0 := by
    rw [transport]
    unfold c
    obtain ⟨j,k,ne,⟨hj,ej⟩,⟨hk,ek⟩⟩ := cross (s 0)
    apply two_hits _ _ ⟨j,by omega⟩ ⟨k,by omega⟩
    · exact fun e => ne (congrArg Fin.val e)
    · exact bne_iff_ne.mpr ej
    · exact bne_iff_ne.mpr ek
  have l1 := least 1
  have l2 := least 2
  have l3 := least 3
  have l4 := least 4
  have l5 := least 5
  have l6 := least 6
  have upper : d 0 ≤ 7 := by omega
  by_cases h : d 0 ≤ 4
  · exact low ⟨q,good,start,least,lower,h⟩
  · have lower5 : 5 ≤ d 0 := by omega
    refine high ⟨q,good,start,least,lower5,upper,?_⟩
    intro h7
    change d 0 = 7 at h7
    exact profile d (fun i => h7 ▸ least i) total

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2

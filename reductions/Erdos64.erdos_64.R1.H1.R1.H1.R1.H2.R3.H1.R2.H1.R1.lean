import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField

/-!
Reduce the bounded cage step to two finite incidence searches. Removing the line vertices
leaves a six-regular point graph without squares. At order 31 its adjacency matrix modulo
five would square to the all-ones matrix, contradicting the Frobenius trace identity.
The two searches thus only involve 32 through 35 points. The first three columns are
fixed up to relabelling. At 35 points the three candidate graphs are the adjacency
tables in A. E. Brouwer's cage catalogue, cage-k3.g10-00.dr through cage-k3.g10-02.dr.
The order and classification theorems are due to O'Keefe and Wong (1980), and Wong (1983).
-/

open Finset Matrix SimpleGraph

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H1_R1

/-- Exclude square-free point geometries on 32, 33 and 34 points. -/
def H1 : Prop :=
  ∀ n : ℕ, (hn : 32 ≤ n) → n ≤ 34 → ∀ R : Fin n → Fin n → Bool,
      (∀ x, (univ.filter (fun z => R x z = true)).card = 3) →
      (∀ z, (univ.filter (fun x => R x z = true)).card = 3) →
      (∀ x y a b, x ≠ y → R x a = true → R y a = true → R x b = true → R y b = true → a = b) →
      (let linked := fun x y => x ≠ y ∧ ∃ z, R x z = true ∧ R y z = true
       ∀ x y a b, x ≠ y → linked x a → linked y a → linked x b → linked y b → a = b) →
      (∀ (x : Fin n) (j : Fin 3), R x ⟨j.val, by omega⟩ = true ↔
        x.val = 0 ∨ x.val = 2*j.val+1 ∨ x.val = 2*j.val+2) → False

/-- Classify the order-35 matrices up to the three cage models, given by their
three perfect matchings: the identity, b and c. The two sides can be interchanged. -/
def H2 : Prop :=
  let b : Fin 3 → Vector (Fin 35) 35 := ![#v[3,0,13,17,22,23,5,15,1,10,29,33,2,28,32,16,14,8,31,4,30,26,24,34,12,20,25,11,27,6,7,9,18,19,21],
    #v[6,10,1,0,22,26,27,23,7,20,16,12,32,28,2,3,25,24,17,4,14,29,34,13,5,21,19,15,8,30,18,9,33,31,11],
    #v[6,8,1,17,0,23,29,15,34,10,16,2,24,22,13,11,3,28,26,4,25,30,21,33,9,5,32,31,27,7,18,19,12,20,14]]
  let c : Fin 3 → Vector (Fin 35) 35 := ![#v[5,10,0,16,3,25,27,1,26,24,19,2,30,34,13,11,29,12,17,28,4,22,32,15,23,14,33,9,8,21,6,20,7,18,31],
    #v[1,7,12,17,0,6,30,29,19,10,34,15,24,2,25,23,3,8,31,33,4,22,28,5,20,26,11,9,27,32,14,21,16,13,18],
    #v[1,10,13,0,21,6,27,8,28,31,20,25,2,33,19,3,14,24,17,7,4,9,32,15,23,34,5,11,22,12,29,26,16,18,30]]
  ∀ R : Fin 35 → Fin 35 → Bool,
      (∀ x, (univ.filter (fun z => R x z = true)).card = 3) →
      (∀ z, (univ.filter (fun x => R x z = true)).card = 3) →
      (∀ x y a b, x ≠ y → R x a = true → R y a = true → R x b = true → R y b = true → a = b) →
      (let linked := fun x y => x ≠ y ∧ ∃ z, R x z = true ∧ R y z = true
       ∀ x y a b, x ≠ y → linked x a → linked y a → linked x b → linked y b → a = b) →
      (∀ (x : Fin 35) (j : Fin 3), R x ⟨j.val, by omega⟩ = true ↔
        x.val = 0 ∨ x.val = 2*j.val+1 ∨ x.val = 2*j.val+2) →
      ∃ t : Fin 3, ∃ flip : Bool, ∃ p l : Equiv.Perm (Fin 35), ∀ x y,
        y = x ∨ y = (b t).get x ∨ y = (c t).get x →
          (if flip then R (p y) (l x) else R (p x) (l y)) = true

theorem no_moore_matrix {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : Fintype.card V = 31) (A : Matrix V V (ZMod 5))
    (zeroDiag : ∀ x, A x x = 0) (rowSum : ∀ x, ∑ y, A x y = 1)
    (square : A ^ 2 = Matrix.of (fun _ _ : V => (1 : ZMod 5))) : False := by
  let J : Matrix V V (ZMod 5) := Matrix.of (fun _ _ => 1)
  have mulJ : A * J = J := by
    ext x y
    simpa [J, Matrix.mul_apply] using rowSum x
  have step (n : ℕ) (h : A ^ n = J) : A ^ (n + 1) = J := by
    rw [pow_succ', h, mulJ]
  have fifth : A ^ 5 = J := step 4 (step 3 (step 2 square))
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have tr := ZMod.trace_pow_card A
  rw [fifth] at tr
  have bad : (31 : ZMod 5) = 0 := by
    simpa [Matrix.trace, Matrix.diag, J, zeroDiag, hcard] using tr
  exact (by decide : (31 : ZMod 5) ≠ 0) bad

theorem square_free_order {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (deg : ∀ v, G.degree v = 6)
    (unique : ∀ {x y a b}, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b) :
    32 ≤ Fintype.card V := by
  classical
  by_contra! small
  have cover (x : V) :
      (G.neighborFinset x).biUnion (fun a => (G.neighborFinset a).erase x) = univ.erase x ∧
        Fintype.card V = 31 := by
    let U := (G.neighborFinset x).biUnion (fun a => (G.neighborFinset a).erase x)
    change U = univ.erase x ∧ Fintype.card V = 31
    have disj : (↑(G.neighborFinset x) : Set V).PairwiseDisjoint
        (fun a => (G.neighborFinset a).erase x) := by
      intro a ha b hb ne
      apply Finset.disjoint_left.mpr
      intro y hy hz
      rcases mem_erase.mp hy with ⟨diff,ya⟩
      have yb := (mem_erase.mp hz).2
      exact ne (unique diff.symm ((G.mem_neighborFinset _ _).mp ha)
        ((G.mem_neighborFinset _ _).mp ya).symm ((G.mem_neighborFinset _ _).mp hb)
        ((G.mem_neighborFinset _ _).mp yb).symm)
    have size : U.card = 30 := by
      dsimp [U]
      rw [card_biUnion disj]
      calc
        _ = ∑ _a ∈ G.neighborFinset x, 5 := by
          apply sum_congr rfl
          intro a ha
          rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp ha).symm),
            card_neighborFinset_eq_degree, deg]
        _ = _ := by simp [deg]
    have sub : U ⊆ univ.erase x := by
      intro y hy
      obtain ⟨a, _, hm⟩ := mem_biUnion.mp hy
      exact mem_erase.mpr ⟨(mem_erase.mp hm).1, mem_univ _⟩
    have upper := Finset.card_le_card sub
    have total : (univ.erase x).card = Fintype.card V - 1 := by simp
    exact ⟨eq_of_subset_of_card_le sub (show (univ.erase x).card ≤ U.card by omega), by omega⟩
  let A := G.adjMatrix (ZMod 5)
  apply no_moore_matrix (cover (Classical.choice inferInstance)).2 A
  · intro x
    simp [A]
  · intro x
    have row := G.adjMatrix_dotProduct (α := ZMod 5) x (fun _ => 1)
    simpa [dotProduct, A, deg, show (6 : ZMod 5) = 1 from by decide] using row
  · ext x y
    by_cases eq : x = y
    · subst y
      simp [A, pow_two, G.adjMatrix_mul_self_apply_self, deg, show (6 : ZMod 5) = 1 from by decide]
    · have hy : y ∈ (G.neighborFinset x).biUnion (fun a => (G.neighborFinset a).erase x) := by
        rw [(cover x).1]
        simp [Ne.symm eq]
      obtain ⟨a, hxa, hya⟩ := mem_biUnion.mp hy
      have hx := (G.mem_neighborFinset _ _).mp hxa
      have hay := (G.mem_neighborFinset _ _).mp (mem_erase.mp hya).2
      have only : (G.neighborFinset x).filter (fun b => G.Adj b y) = {a} := by
        ext b
        simp only [mem_filter, G.mem_neighborFinset, mem_singleton]
        exact ⟨fun h => unique eq h.1 h.2.symm hx hay.symm, fun h => h ▸ ⟨hx, hay⟩⟩
      simp only [A, pow_two, adjMatrix_mul_apply, adjMatrix_apply, Matrix.of_apply]
      rw [← Finset.sum_filter]
      simp [only]



theorem alternating_copy {V : Type*} (G : SimpleGraph V) {n : ℕ} [NeZero n]
    (hn : 2 ≤ n) (p q : Fin n → V) (hp : Function.Injective p) (hq : Function.Injective q)
    (apart : ∀ i j, p i ≠ q j)
    (left : ∀ i, G.Adj (p i) (q i)) (right : ∀ i, G.Adj (q i) (p (i + 1))) :
    cycleGraph (2 * n) ⊑ G := by
  let half (i : Fin (2*n)) : Fin n := ⟨i.val / 2, by omega⟩
  let f (i : Fin (2*n)) := if i.val % 2 = 0 then p (half i) else q (half i)
  have inj : Function.Injective f := by
    intro i j he
    dsimp only [f] at he
    split_ifs at he with h₁ h₂ h₃
    · have h := congrArg Fin.val (hp he)
      dsimp [half] at h
      exact Fin.ext (by omega)
    · exact (apart _ _ he).elim
    · exact (apart _ _ he.symm).elim
    · have h := congrArg Fin.val (hq he)
      dsimp [half] at h
      exact Fin.ext (by omega)
  have addOne {m : ℕ} [NeZero m] (hm : 1 < m) (i : Fin m) :
      (i+1 : Fin m).val = (i.val+1)%m := by
    rw [Fin.val_add]
    have o : (1 : Fin m).val = 1 := Nat.mod_eq_of_lt hm
    rw [o]
  have link (i : Fin (2*n)) : G.Adj (f i) (f (i+1)) := by
    by_cases last : i.val + 1 = 2*n
    · have wrap : (i+1 : Fin (2*n)).val = 0 := by
        rw [addOne (by omega), last, Nat.mod_self]
      have ix : half i + 1 = half (i+1) := by
        apply Fin.ext
        rw [addOne hn]
        simp only [half, wrap]
        rw [show i.val / 2 + 1 = n by omega, Nat.mod_self]
      simpa [f, wrap, show i.val % 2 ≠ 0 by omega, ix] using right (half i)
    · have nxt : (i+1 : Fin (2*n)).val = i.val+1 := by
        rw [addOne (by omega), Nat.mod_eq_of_lt (by omega)]
      by_cases even : i.val % 2 = 0
      · have ix : half (i+1) = half i := Fin.ext (by dsimp [half]; omega)
        simpa [f, even, nxt, show (i.val+1)%2 ≠ 0 by omega, ix] using left (half i)
      · have ix : half i + 1 = half (i+1) := by
          apply Fin.ext
          rw [addOne hn]
          simp only [half, nxt]
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        simpa [f, even, nxt, show (i.val+1)%2 = 0 by omega, ix] using right (half i)
  have turn (i j : Fin (2*n)) (h : (cycleGraph (2*n)).Adj i j) :
      i = j+1 ∨ j = i+1 := by
    have toOne (t : Fin (2*n)) (h : t.val = 1) : t = 1 :=
      Fin.ext (h.trans (Nat.mod_eq_of_lt (by omega : 1 < 2*n)).symm)
    rcases cycleGraph_adj'.mp h with h | h
    · exact Or.inl ((sub_eq_iff_eq_add.mp (toOne _ h)).trans (add_comm _ _))
    · exact Or.inr ((sub_eq_iff_eq_add.mp (toOne _ h)).trans (add_comm _ _))
  refine ⟨⟨⟨f, ?_⟩, inj⟩⟩
  intro i j h
  rcases turn i j h with e | e
  · rw [e]
    exact (link j).symm
  · rw [e]
    exact link i

theorem quadrangle_lifts {V : Type*} (G : SimpleGraph V) (p q : Fin 4 → V)
    (points : Function.Injective p) (apart : ∀ i j, p i ≠ q j)
    (left : ∀ i, G.Adj (p i) (q i)) (right : ∀ i, G.Adj (q i) (p (i+1)))
    (cap : ∀ l, (∀ i, G.Adj (p i) l) → False)
    (no4 : ¬ cycleGraph 4 ⊑ G) (no6 : ¬ cycleGraph 6 ⊑ G) (no8 : ¬ cycleGraph 8 ⊑ G) :
    False := by
  have shift (i : Fin 4) :
      i + 0 = i ∧ (i+1)+1 = i+2 ∧ (i+2)+1 = i+3 ∧ (i+3)+1 = i ∧
        (i+1)+2 = i+3 := by revert i; decide
  have opp (i : Fin 4) : q i ≠ q (i+2) := by
    intro equal
    apply cap (q i)
    intro j
    have choices : ∀ i j : Fin 4, j=i ∨ j=i+1 ∨ j=i+2 ∨ j=i+3 := by decide
    rcases choices i j with e | e | e | e <;> rw [e]
    · exact left i
    · exact (right i).symm
    · rw [equal]; exact left _
    · rw [equal, ← (shift i).2.2.1]; exact (right _).symm
  have succNe (i : Fin 4) : q i ≠ q (i+1) := by
    intro same
    let a := p i
    let b := p (i+2)
    let c := p (i+3)
    let u := q i
    let v := q (i+2)
    let w := q (i+3)
    have au : G.Adj a u := left i
    have bu : G.Adj b u := by
      change G.Adj (p (i+2)) (q i)
      rw [same, ← (shift i).2.1]
      exact (right _).symm
    have bv : G.Adj b v := left _
    have cv : G.Adj c v := by
      change G.Adj (p (i+3)) _
      rw [← (shift i).2.2.1]
      exact (right _).symm
    have cw : G.Adj c w := left _
    have aw : G.Adj a w := by
      have h := (right (i+3)).symm
      simpa only [(shift i).2.2.2.1] using h
    have ab : a ≠ b := fun e => (by decide : ∀ i : Fin 4, i ≠ i+2) i (points e)
    have ac : a ≠ c := fun e => (by decide : ∀ i : Fin 4, i ≠ i+3) i (points e)
    have bc : b ≠ c := fun e => (by decide : ∀ i : Fin 4, i+2 ≠ i+3) i (points e)
    have uv : u ≠ v := opp i
    have uw : u ≠ w := by
      have h := opp (i+1)
      simpa only [← same, (shift i).2.2.2.2] using h
    by_cases vw : v = w
    · apply no4
      apply alternating_copy G (n := 2) (by decide) ![a,b] ![u,v]
      · intro j k; fin_cases j <;> fin_cases k <;> simp_all <;> grind
      · intro j k; fin_cases j <;> fin_cases k <;> simp_all <;> grind
      · intro j k; fin_cases j <;> fin_cases k <;> first | exact apart _ _
      · intro j; fin_cases j <;> first | exact au | exact bv
      · intro j; fin_cases j
        · exact bu.symm
        · exact vw ▸ aw.symm
    · apply no6
      apply alternating_copy G (n := 3) (by decide) ![a,b,c] ![u,v,w]
      · intro j k; fin_cases j <;> fin_cases k <;> simp_all <;> grind
      · intro j k; fin_cases j <;> fin_cases k <;> simp_all <;> grind
      · intro j k; fin_cases j <;> fin_cases k <;> first | exact apart _ _
      · intro j; fin_cases j <;> first | exact au | exact bv | exact cw
      · intro j; fin_cases j <;> first | exact bu.symm | exact cv.symm | exact aw.symm
  apply no8
  apply alternating_copy G (n := 4) (by decide) p q points _ apart left right
  intro i j h
  have test : ∀ i j : Fin 4, i=j ∨ j=i+1 ∨ j=i+2 ∨ i=j+1 := by decide
  rcases test i j with e | e | e | e
  · exact e
  · exact (succNe i (e ▸ h)).elim
  · exact (opp i (e ▸ h)).elim
  · exact (succNe j (e ▸ h.symm)).elim

theorem point_graph_constraints {V P L : Type*} [Fintype V] [Fintype P] [Fintype L] [Nonempty P]
    (G : SimpleGraph V) (degreeThree : ∀ z, (G.neighborSet z).ncard = 3) (p : P ↪ V) (l : L ↪ V) (apart : ∀ x z, p x ≠ l z)
    (R : P → L → Bool) (edge : ∀ x z, R x z = true → G.Adj (p x) (l z))
    (rows : ∀ x, (univ.filter (fun z => R x z = true)).card = 3)
    (cols : ∀ z, (univ.filter (fun x => R x z = true)).card = 3)
    (no4 : ¬ cycleGraph 4 ⊑ G) (no6 : ¬ cycleGraph 6 ⊑ G) (no8 : ¬ cycleGraph 8 ⊑ G) :
    let linked := fun x y => x ≠ y ∧ ∃ z, R x z = true ∧ R y z = true
    (∀ x y a b, x ≠ y → R x a = true → R y a = true → R x b = true → R y b = true → a = b) ∧
    (∀ x y a b, x ≠ y → linked x a → linked y a → linked x b → linked y b → a = b) ∧
    32 ≤ Fintype.card P := by
  classical
  let H : SimpleGraph P := {
    Adj := fun x y => x ≠ y ∧ ∃ z, R x z = true ∧ R y z = true
    symm := ⟨fun _ _ ⟨h,z,hx,hy⟩ => ⟨h.symm,z,hy,hx⟩⟩
    loopless := ⟨fun x h => h.1 rfl⟩ }
  have pair (x y : P) (a b : L) (ne : x ≠ y)
      (xa : R x a = true) (ya : R y a = true) (xb : R x b = true) (yb : R y b = true) : a = b := by
    by_contra ab
    apply no4
    apply alternating_copy G (n := 2) (by decide) (p ∘ ![x,y]) (l ∘ ![a,b])
    · apply p.injective.comp
      intro i j eq; fin_cases i <;> fin_cases j <;> first | rfl | (simp at eq; grind)
    · apply l.injective.comp
      intro i j eq; fin_cases i <;> fin_cases j <;> first | rfl | (simp at eq; grind)
    · exact fun i j => apart _ _
    · intro i; fin_cases i <;> first | exact edge _ _ xa | exact edge _ _ yb
    · intro i; fin_cases i <;> first | exact (edge _ _ ya).symm | exact (edge _ _ xb).symm
  have square {x y a b : P} (ne : x ≠ y) (xa : H.Adj x a) (ya : H.Adj y a)
      (xb : H.Adj x b) (yb : H.Adj y b) : a = b := by
    by_contra ab
    obtain ⟨xna,i,xi,ai⟩ := xa
    obtain ⟨yna,j,yj,aj⟩ := ya
    obtain ⟨xnb,k,xk,bk⟩ := xb
    obtain ⟨ynb,m,ym,bm⟩ := yb
    let pp : Fin 4 → P := ![x,a,y,b]
    let ll : Fin 4 → L := ![i,j,m,k]
    have pinj : Function.Injective pp := by
      intro v w eq; fin_cases v <;> fin_cases w <;> first | rfl | (simp [pp] at eq; grind)
    apply quadrangle_lifts G (p ∘ pp) (l ∘ ll) (p.injective.comp pinj)
      (fun _ _ => apart _ _) _ _ _ no4 no6 no8
    · intro v; fin_cases v <;> first | exact edge _ _ xi | exact edge _ _ aj | exact edge _ _ ym | exact edge _ _ bk
    · intro v; fin_cases v <;> first | exact (edge _ _ ai).symm | exact (edge _ _ yj).symm | exact (edge _ _ bm).symm | exact (edge _ _ xk).symm
    · intro z hz
      let f (i : Fin 4) : G.neighborSet z := ⟨p (pp i), (hz i).symm⟩
      have inj : Function.Injective f := fun i j eq =>
        pinj (p.injective (congrArg Subtype.val eq))
      have bad := Nat.card_le_card_of_injective f inj
      change Nat.card (Fin 4) ≤ (G.neighborSet z).ncard at bad
      rw [Nat.card_fin, degreeThree] at bad
      omega
  have deg (x : P) : H.degree x = 6 := by
    let ls := univ.filter (fun z => R x z = true)
    let pts := fun z => (univ.filter (fun a => R a z = true)).erase x
    have covers : H.neighborFinset x = ls.biUnion pts := by
      ext y
      simp only [mem_neighborFinset, mem_biUnion, ls, pts, mem_filter, mem_univ, true_and, mem_erase]
      change (x ≠ y ∧ ∃ z, R x z = true ∧ R y z = true) ↔ _
      grind
    have disj : (ls : Set L).PairwiseDisjoint pts := by
      intro a ha b hb ab
      apply Finset.disjoint_left.mpr
      intro y ya yb
      have ya' := mem_erase.mp ya
      have yb' := mem_erase.mp yb
      exact ab (pair x y a b (Ne.symm ya'.1) (mem_filter.mp ha).2
        (mem_filter.mp ya'.2).2 (mem_filter.mp hb).2 (mem_filter.mp yb'.2).2)
    rw [← card_neighborFinset_eq_degree, covers, card_biUnion disj]
    calc
      _ = ∑ _z ∈ ls, 2 := by
        apply sum_congr rfl
        intro z hz
        dsimp only [pts]
        rw [card_erase_of_mem (show x ∈ univ.filter (fun a => R a z = true) from
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩), cols z]
      _ = 6 := by simp [ls, rows]
  exact ⟨pair, fun _ _ _ _ => square, square_free_order H deg square⟩

theorem incidence_numbering {V : Type} [Fintype V] (G : SimpleGraph V)
    (s : V → Bool) (proper : ∀ {x y}, G.Adj x y → s x ≠ s y)
    (three : ∀ z, (G.neighborSet z).ncard = 3) :
    ∃ n, Fintype.card V = 2 * n ∧ ∃ e : (Fin n ⊕ Fin n) ≃ V, ∃ R : Fin n → Fin n → Bool,
      (∀ x z, R x z = true ↔ G.Adj (e (.inl x)) (e (.inr z))) ∧
      (∀ x, (univ.filter (fun z => R x z = true)).card = 3) ∧
      (∀ z, (univ.filter (fun x => R x z = true)).card = 3) := by
  classical
  let P := {v : V // s v = false}
  let L := {v : V // ¬ s v = false}
  let partition : (P ⊕ L) ≃ V := Equiv.sumCompl (fun v => s v = false)
  have count {W : Type} [Fintype W] (f : W ↪ V) (v : V)
      (covers : ∀ y, G.Adj v y → y ∈ Set.range f) :
      (univ.filter (fun t => G.Adj v (f t))).card = 3 := by
    have e : (univ.filter (fun t => G.Adj v (f t))).map f = G.neighborFinset v := by
      ext y
      simp only [mem_map, mem_filter, mem_univ, true_and, mem_neighborFinset]
      constructor
      · rintro ⟨t, h, rfl⟩
        exact h
      · intro h
        obtain ⟨t, ht⟩ := covers y h
        exact ⟨t, ht.symm ▸ h, ht⟩
    rw [← card_map (f := f), e, card_neighborFinset_eq_degree,
      ← G.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard, three]
  have fromP (x : P) (y : V) (h : G.Adj x.val y) : ¬ s y = false := by
    have ne := proper h
    rw [x.property] at ne
    exact Ne.symm ne
  have fromL (z : L) (y : V) (h : G.Adj z.val y) : s y = false := by
    have ne := proper h
    have hz := z.property
    cases eq : s y <;> cases e : s z.val <;> simp_all
  have row (x : P) : (univ.filter (fun z : L => G.Adj x.val z.val)).card = 3 :=
    count (.subtype _) _ fun y h => ⟨⟨y,fromP x y h⟩,rfl⟩
  have col (z : L) : (univ.filter (fun x : P => G.Adj x.val z.val)).card = 3 := by
    have h := count (Function.Embedding.subtype (fun y => s y = false)) z.val
      (fun y h => ⟨⟨y,fromL z y h⟩,rfl⟩)
    simpa only [Function.Embedding.subtype_apply, G.adj_comm z.val] using h
  have balance := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (univ : Finset P)) (t := (univ : Finset L)) (fun (x : P) (z : L) => G.Adj x.val z.val)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow, row, col,
    Finset.sum_const, Finset.card_univ, smul_eq_mul] at balance
  have eq : Fintype.card L = Fintype.card P := by omega
  let n := Fintype.card P
  let a : Fin n ≃ P := (Fintype.equivFin P).symm
  let b : Fin n ≃ L := (Fintype.equivFinOfCardEq eq).symm
  let e := (a.sumCongr b).trans partition
  let R (x z : Fin n) := decide (G.Adj (a x).val (b z).val)
  have order := Fintype.card_congr partition
  rw [Fintype.card_sum, eq] at order
  refine ⟨n, by dsimp [n]; omega, e, R, ?_, ?_, ?_⟩
  · intro x z
    exact decide_eq_true_iff
  · intro x
    simp only [R, decide_eq_true_eq]
    exact count (b.toEmbedding.trans (.subtype _)) _ fun y h => by
      let z : L := ⟨y, fromP (a x) y h⟩
      exact ⟨b.symm z, congrArg Subtype.val (b.apply_symm_apply z)⟩
  · intro z
    simp only [R, decide_eq_true_eq]
    have h := count (a.toEmbedding.trans (.subtype (fun v => s v = false))) (b z).val
      (fun y h => by
        let x : P := ⟨y, fromL (b z) y h⟩
        exact ⟨a.symm x, congrArg Subtype.val (a.apply_symm_apply x)⟩)
    convert h using 1
    congr 1
    ext i
    exact (by simp only [mem_filter, mem_univ, true_and]; exact G.adj_comm _ _)

theorem normalize_three_columns {n : ℕ} (hn : 7 ≤ n) (R : Fin n → Fin n → Bool)
    (rows : ∀ x, (univ.filter (fun z => R x z = true)).card = 3)
    (cols : ∀ z, (univ.filter (fun x => R x z = true)).card = 3)
    (pair : ∀ x y a b, x ≠ y → R x a = true → R y a = true → R x b = true → R y b = true → a = b) :
    ∃ σ τ : Equiv.Perm (Fin n), ∀ (x : Fin n) (j : Fin 3),
      R (σ x) (τ ⟨j.val, by omega⟩) = true ↔
        x.val = 0 ∨ x.val = 2*j.val+1 ∨ x.val = 2*j.val+2 := by
  classical
  let r : Fin n := ⟨0, by omega⟩
  let lines := univ.filter (fun j => R r j = true)
  let line : Fin 3 ≃ ↑lines :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact rows r)).symm
  have rootOn (j : Fin 3) : R r (line j).val = true := (mem_filter.mp (line j).property).2
  let others (j : Fin 3) := (univ.filter (fun x => R x (line j).val = true)).erase r
  have two (j : Fin 3) : (others j).card = 2 := by
    dsimp [others]
    rw [card_erase_of_mem (show r ∈ univ.filter (fun x => R x (line j).val = true) from mem_filter.mpr ⟨mem_univ _,rootOn j⟩), cols]
  let w (j : Fin 3) : Fin 2 ≃ ↑(others j) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact two j)).symm
  have off (j : Fin 3) (k : Fin 2) : (w j k).val ≠ r := (mem_erase.mp (w j k).property).1
  have onLine (j : Fin 3) (k : Fin 2) : R (w j k).val (line j).val = true :=
    (mem_filter.mp (mem_erase.mp (w j k).property).2).2
  let point : Option (Fin 3 × Fin 2) → Fin n
    | none => r
    | some (j,k) => (w j k).val
  have pinj : Function.Injective point := by
    rintro (_ | ⟨j,k⟩) (_ | ⟨j',k'⟩) eq
    · rfl
    · exact (off _ _ eq.symm).elim
    · exact (off _ _ eq).elim
    · change (w j k).val = (w j' k').val at eq
      have same := pair r (w j k).val (line j).val (line j').val (Ne.symm (off j k))
        (rootOn j) (onLine j k) (rootOn j') (eq ▸ onLine j' k')
      obtain rfl : j = j' := line.injective (Subtype.ext same)
      obtain rfl : k = k' := (w j).injective (Subtype.ext eq)
      rfl
  let label : Option (Fin 3 × Fin 2) → Fin n
    | none => ⟨0, by omega⟩
    | some (j,k) => ⟨2*j.val+1+k.val, by omega⟩
  have linj : Function.Injective label := by
    rintro (_ | ⟨j,k⟩) (_ | ⟨j',k'⟩) eq
    · rfl
    · have h := congrArg Fin.val eq
      dsimp [label] at h
      omega
    · have h := congrArg Fin.val eq
      dsimp [label] at h
      omega
    · have h := congrArg Fin.val eq
      dsimp [label] at h
      obtain rfl : j = j' := Fin.ext (by omega)
      obtain rfl : k = k' := Fin.ext (by omega)
      rfl
  obtain ⟨σ, hs⟩ := Equiv.Perm.exists_extending_pair label point linj pinj
  let first (j : Fin 3) : Fin n := ⟨j.val, by omega⟩
  obtain ⟨τ, ht⟩ := Equiv.Perm.exists_extending_pair first (fun j => (line j).val)
    (fun _ _ h => Fin.ext (congrArg (fun t : Fin n => t.val) h)) (Subtype.val_injective.comp line.injective)
  refine ⟨σ,τ,?_⟩
  intro x j
  rw [show τ ⟨j.val, by omega⟩ = (line j).val from ht j]
  constructor
  · intro inc
    by_cases xr : σ x = r
    · exact Or.inl (congrArg Fin.val (σ.injective (xr.trans (hs none).symm)))
    · have mem : σ x ∈ others j := mem_erase.mpr ⟨xr, mem_filter.mpr ⟨mem_univ _,inc⟩⟩
      let v : others j := ⟨σ x,mem⟩
      let k := (w j).symm v
      have e : (w j k).val = σ x := congrArg Subtype.val ((w j).apply_symm_apply v)
      have xe := congrArg Fin.val (σ.injective ((hs (some (j,k))).trans e))
      change 2*j.val+1+k.val = x.val at xe
      have hk := k.isLt
      omega
  · rintro (h | h | h)
    · have e : x = label none := Fin.ext h
      rw [e, hs none]
      exact rootOn j
    · have e : x = label (some (j,0)) := Fin.ext (by simpa [label] using h)
      rw [e, hs (some (j,0))]
      exact onLine j 0
    · have e : x = label (some (j,1)) := Fin.ext (by simpa [label, Nat.add_assoc] using h)
      rw [e, hs (some (j,1))]
      exact onLine j 1

/-- Transfer a cycle-pattern certificate from a three-matching model. -/
theorem read_cage_model {V : Type} (G : SimpleGraph V) (e : (Fin 35 ⊕ Fin 35) ≃ V)
    (R : Fin 35 → Fin 35 → Bool) (edge : ∀ i j, R i j = true → G.Adj (e (.inl i)) (e (.inr j)))
    (pattern : List (Fin 70 × Fin 70)) (b c : Fin 3 → Vector (Fin 35) 35)
    (model : ∃ t : Fin 3, ∃ flip : Bool, ∃ p l : Equiv.Perm (Fin 35), ∀ x y,
      y = x ∨ y = (b t).get x ∨ y = (c t).get x →
        (if flip then R (p y) (l x) else R (p x) (l y)) = true)
    (labels : Fin 3 → Vector (Fin 70) 70)
    (inj : ∀ t, Function.Injective (labels t).get)
    (verified : ∀ t, pattern.all (fun ab =>
      match finSumFinEquiv.symm ((labels t).get ab.1), finSumFinEquiv.symm ((labels t).get ab.2) with
      | (Sum.inl x : Fin 35 ⊕ Fin 35), Sum.inr y
      | Sum.inr y, Sum.inl x => decide (y = x ∨ y = (b t).get x ∨ y = (c t).get x)
      | _, _ => false) = true) :
    ∃ f : Fin 70 ↪ V, ∀ ab ∈ pattern, G.Adj (f ab.1) (f ab.2) := by
  obtain ⟨t,flip,p,l,hit⟩ := model
  let loc : Fin 70 ↪ (Fin 35 ⊕ Fin 35) := (⟨(labels t).get,inj t⟩ : Fin 70 ↪ Fin 70).trans
    (@finSumFinEquiv 35 35).symm.toEmbedding
  let direction : Equiv.Perm (Fin 35 ⊕ Fin 35) :=
    if flip then Equiv.sumComm _ _ else Equiv.refl _
  let place := (direction.trans (p.sumCongr l)).trans e
  have cross (x y : Fin 35) (h : y = x ∨ y = (b t).get x ∨ y = (c t).get x) :
      G.Adj (place (.inl x)) (place (.inr y)) := by
    have yes := hit x y h
    cases flip
    · exact edge _ _ yes
    · exact (edge _ _ yes).symm
  refine ⟨loc.trans place.toEmbedding, ?_⟩
  intro ab hab
  change G.Adj (place (loc ab.1)) (place (loc ab.2))
  have ok := List.all_eq_true.mp (verified t) ab hab
  change (match loc ab.1, loc ab.2 with
    | Sum.inl x, Sum.inr y | Sum.inr y, Sum.inl x => decide (y = x ∨ y = (b t).get x ∨ y = (c t).get x)
    | _, _ => false) = true at ok
  cases ha : loc ab.1 <;> cases hb : loc ab.2 <;> simp only [ha,hb] at ok
  · contradiction
  · exact cross _ _ (of_decide_eq_true ok)
  · exact (cross _ _ (of_decide_eq_true ok)).symm
  · contradiction

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2.H1 := by
  classical
  intro small large V _ _ G s proper cubic no4 no6 no8 order
  obtain ⟨n,hn,e,R,edge,rows,cols⟩ := incidence_numbering G s proper cubic
  have positive : 0 < Fintype.card V := Fintype.card_pos
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let points (E : (Fin n ⊕ Fin n) ≃ V) :=
    (Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin n).trans E.toEmbedding
  let lines (E : (Fin n ⊕ Fin n) ≃ V) :=
    (Function.Embedding.inr : Fin n ↪ Fin n ⊕ Fin n).trans E.toEmbedding
  have apart (E : (Fin n ⊕ Fin n) ≃ V) (x j : Fin n) : points E x ≠ lines E j :=
    by
      intro h
      have bad : (Sum.inl x : Fin n ⊕ Fin n) = Sum.inr j := E.injective h
      cases bad
  obtain ⟨pair,_,lower⟩ := point_graph_constraints G cubic (points e) (lines e)
    (apart e) R (fun x j h => (edge x j).mp h) rows cols no4 no6 no8
  have n32 : 32 ≤ n := by simpa using lower
  obtain ⟨σ,τ,frame⟩ := normalize_three_columns (by omega : 7 ≤ n) R rows cols pair
  let B (x j : Fin n) := R (σ x) (τ j)
  let E := (σ.sumCongr τ).trans e
  have mapped (x j : Fin n) (h : B x j = true) : G.Adj (E (.inl x)) (E (.inr j)) :=
    (edge _ _).mp h
  have count (ρ : Equiv.Perm (Fin n)) (b : Fin n → Bool) :
      (univ.filter (fun x => b (ρ x) = true)).card = (univ.filter (fun x => b x = true)).card := by
    have eq : (univ.filter (fun x => b (ρ x) = true)).map ρ.toEmbedding =
        univ.filter (fun x => b x = true) := by
      ext y
      simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x,h,rfl⟩
        exact h
      · intro h
        exact ⟨ρ.symm y,by simpa using h,ρ.apply_symm_apply y⟩
    simpa using congrArg Finset.card eq
  have rowB (x : Fin n) : (univ.filter (fun j => B x j = true)).card = 3 :=
    (count τ (R (σ x))).trans (rows _)
  have colB (j : Fin n) : (univ.filter (fun x => B x j = true)).card = 3 :=
    (count σ (fun v => R v (τ j))).trans (cols _)
  obtain ⟨linearB,squareB,_⟩ := point_graph_constraints G cubic (points E) (lines E)
    (apart E) B mapped rowB colB no4 no6 no8
  by_cases low : n ≤ 34
  · exact (small n n32 low B rowB colB linearB squareB frame).elim
  have eq : n = 35 := by omega
  subst n
  let labels : Fin 3 → Vector (Fin 70) 70 := ![#v[0,35,38,40,1,2,3,4,5,6,36,45,37,48,51,52,39,57,58,60,62,41,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,50,42,43,61,44,59,64,54,46,68,47,65,69,63,49,67,31,56,55,32,33,34,66,53],
    #v[0,36,35,41,1,2,3,4,5,6,42,45,47,37,38,52,39,57,40,61,62,65,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,58,64,43,54,44,55,51,69,50,46,59,67,48,63,60,49,31,32,33,56,68,34,53,66],
    #v[0,36,35,41,1,2,3,4,5,6,43,45,37,48,38,52,39,56,58,40,62,64,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,50,42,63,69,66,44,51,55,46,60,59,47,68,57,49,54,31,32,33,34,61,65,53,67]]
  exact read_cage_model G E B mapped _ _ _ (large B rowB colB linearB squareB frame)
    labels (by decide) (by decide)
end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H1_R1

import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
Deleting the largest label leaves a table on fifteen labels. A positive turn on
a terminal pair of that table is forced by a negative five-chain and excluded
by a positive four-chain. The four-sign packet rule and the two mixed chain
obstructions propagate positive terminal turns along directed edges.

The first obligation, independent of the central quartet, forces a negative
five-chain. The second asks for a directed path from such a terminal pair to
the end of a positive four-chain in the smaller table.
-/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1

/-- An unanchored 15-label bound in the absence of a joined pair of four-chains. -/
def H1 : Prop :=
  let I := Fin 15
  let E := I × I
  ∀ h : I → I → I → Bool,
  let C (s : Bool) (n : ℕ) (a : I) (p : E) := ∃ f : ℕ → I,
    f 0 = a ∧ f (n-2) = p.1 ∧ f (n-1) = p.2 ∧
    (∀ i, i+1 < n → f i < f (i+1)) ∧ ∀ i, i+2 < n → h (f i) (f (i+1)) (f (i+2)) = s
  let K := ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)
  let M (n m : ℕ) := ∀ a p q, C true n a p → C false m a q → p.2 ≠ q.2
  K → (¬ ∃ a p, C true 5 a p) → M 4 4 → ∃ a p, C false 5 a p

/-- A terminal-turn obstruction on a 15-label prefix with the prescribed central packet. -/
def H2 : Prop :=
  let I := Fin 15
  let E := I × I
  ∀ h : I → I → I → Bool,
  let C (s : Bool) (n : ℕ) (a : I) (p : E) := ∃ f : ℕ → I,
    f 0 = a ∧ f (n-2) = p.1 ∧ f (n-1) = p.2 ∧
    (∀ i, i+1 < n → f i < f (i+1)) ∧ ∀ i, i+2 < n → h (f i) (f (i+1)) (f (i+2)) = s
  let K := ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)
  let M (n m : ℕ) := ∀ a p q, C true n a p → C false m a q → p.2 ≠ q.2
  let L (p q : E) :=
    (∃ a b c, a < b ∧ b < c ∧
      if h a b c then (p=(b,c) ∧ q=(a,c)) ∨ (p=(a,c) ∧ q=(a,b))
      else (p=(a,b) ∧ q=(a,c)) ∨ (p=(a,c) ∧ q=(b,c))) ∨
    (∃ a, C true 3 a p ∧ C false 3 a q) ∨ (∃ a, C true 2 a p ∧ C false 4 a q)
  K → h 6 7 8=true → h 6 7 9=true → h 6 8 9=false → h 7 8 9=false →
  (¬ ∃ a p, C true 5 a p) → (¬ ∃ a p, C false 6 a p) → M 4 4 → M 3 5 →
  (∃ a p, C false 5 a p) →
  ∃ a b p q, C false 5 a p ∧ Relation.ReflTransGen L p q ∧ C true 4 b q

private theorem packet_forces {x y z w : Bool}
    (hp : (x = y ∧ y = z) ∨ (x = y ∧ z = w) ∨ (y = z ∧ z = w)) :
    if x then (w = true → z = true) ∧ (z = true → y = true)
    else (y = true → z = true) ∧ (z = true → w = true) := by
  cases x <;> cases y <;> cases z <;> cases w <;> simp_all

theorem main : H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro forceCap terminalObstruction h p3 p4 n4 n5 pc3 pc4 nc3 nc4 nc5 packet
    sign678 sign679 sign789 sign689 pos3 pos4 neg4 neg5 inc44 inc35
    _pc3 _nc3 _pc4 _nc4 _noPC _nc5 _noNC noPos noNeg
  let I := Fin 15
  let E := I × I
  let g (a b c : I) := h a.castSucc b.castSucc c.castSucc
  let C (s : Bool) (n : ℕ) (a : I) (p : E) := ∃ f : ℕ → I,
    f 0 = a ∧ f (n-2) = p.1 ∧ f (n-1) = p.2 ∧
    (∀ i, i+1 < n → f i < f (i+1)) ∧ ∀ i, i+2 < n → g (f i) (f (i+1)) (f (i+2)) = s
  let M (n m : ℕ) := ∀ a p q, C true n a p → C false m a q → p.2 ≠ q.2
  let L (p q : E) :=
    (∃ a b c, a < b ∧ b < c ∧
      if g a b c then (p=(b,c) ∧ q=(a,c)) ∨ (p=(a,c) ∧ q=(a,b))
      else (p=(a,b) ∧ q=(a,c)) ∨ (p=(a,c) ∧ q=(b,c))) ∨
    (∃ a, C true 3 a p ∧ C false 3 a q) ∨ (∃ a, C true 2 a p ∧ C false 4 a q)

  let last : Fin 16 := 15
  let e (p : E) := h p.1.castSucc p.2.castSucc last
  have before (x : I) : x.castSucc < last := x.isLt
  have packet' (a b c d : I) (ab : a < b) (bc : b < c) (cd : c < d) :=
    packet a.castSucc b.castSucc c.castSucc d.castSucc ab bc cd
  have two {s a p} (c : C s 2 a p) : a = p.1 ∧ a.castSucc < p.2.castSucc := by
    obtain ⟨f,ha,hp,hq,ord,_⟩ := c
    exact ⟨ha.symm.trans hp, show a < p.2 from ha ▸ hq ▸ ord 0 (by decide)⟩
  have three {s a p} (c : C s 3 a p) :
      a.castSucc < p.1.castSucc ∧ p.1.castSucc < p.2.castSucc ∧ h a.castSucc p.1.castSucc p.2.castSucc = s := by
    obtain ⟨f,ha,hp,hq,ord,turn⟩ := c
    change f 1 = p.1 at hp
    change f 2 = p.2 at hq
    rw [← ha, ← hp, ← hq]
    exact ⟨ord 0 (by decide), ord 1 (by decide), turn 0 (by decide)⟩
  have four {s a p} (c : C s 4 a p) :
      ∃ x : Fin 16, a.castSucc < x ∧ x < p.1.castSucc ∧ p.1.castSucc < p.2.castSucc ∧ h a.castSucc x p.1.castSucc = s ∧ h x p.1.castSucc p.2.castSucc = s := by
    obtain ⟨f,ha,hp,hq,ord,turn⟩ := c
    change f 2 = p.1 at hp
    change f 3 = p.2 at hq
    rw [← ha, ← hp, ← hq]
    exact ⟨(f 1).castSucc, ord 0 (by decide), ord 1 (by decide), ord 2 (by decide), turn 0 (by decide), turn 1 (by decide)⟩
  have five {s a p} (c : C s 5 a p) :
      ∃ x y : Fin 16, a.castSucc < x ∧ x < y ∧ y < p.1.castSucc ∧ p.1.castSucc < p.2.castSucc ∧ h a.castSucc x y = s ∧ h x y p.1.castSucc = s ∧ h y p.1.castSucc p.2.castSucc = s := by
    obtain ⟨f,ha,hp,hq,ord,turn⟩ := c
    change f 3 = p.1 at hp
    change f 4 = p.2 at hq
    rw [← ha, ← hp, ← hq]
    exact ⟨(f 1).castSucc, (f 2).castSucc, ord 0 (by decide), ord 1 (by decide), ord 2 (by decide), ord 3 (by decide), turn 0 (by decide), turn 1 (by decide), turn 2 (by decide)⟩
  have six {s a p} (c : C s 6 a p) :
      ∃ x y z : Fin 16, a.castSucc < x ∧ x < y ∧ y < z ∧ z < p.1.castSucc ∧ p.1.castSucc < p.2.castSucc ∧ h a.castSucc x y = s ∧ h x y z = s ∧ h y z p.1.castSucc = s ∧ h z p.1.castSucc p.2.castSucc = s := by
    obtain ⟨f,ha,hp,hq,ord,turn⟩ := c
    change f 4 = p.1 at hp
    change f 5 = p.2 at hq
    rw [← ha, ← hp, ← hq]
    exact ⟨(f 1).castSucc, (f 2).castSucc, (f 3).castSucc, ord 0 (by decide), ord 1 (by decide), ord 2 (by decide), ord 3 (by decide), ord 4 (by decide), turn 0 (by decide), turn 1 (by decide), turn 2 (by decide), turn 3 (by decide)⟩

  have shortPos : ¬ ∃ a p, C true 5 a p := by
    rintro ⟨a,p,c⟩
    obtain ⟨x,y,ax,xy,yb,bc,i,j,k⟩ := five c
    exact noPos _ _ _ _ _ ax xy yb bc ⟨i,j,k⟩
  have shortNeg : ¬ ∃ a p, C false 6 a p := by
    rintro ⟨a,p,c⟩
    obtain ⟨x,y,z,ax,xy,yz,zb,bc,i,j,k,l⟩ := six c
    exact noNeg _ _ _ _ _ _ ax xy yz zb bc ⟨i,j,k,l⟩
  have avoid44 : M 4 4 := by
    intro a p q pos neg same
    obtain ⟨x,ax,xb,bc,i,j⟩ := four pos
    obtain ⟨y,ay,yd,de,k,l⟩ := four neg
    have cap := neg4 _ _ _ _ ay yd de k l
    rw [← same] at cap
    exact inc44 _ _ ⟨pos4 _ _ _ _ ax xb bc i j,cap⟩
  have avoid35 : M 3 5 := by
    intro a p q pos neg same
    obtain ⟨ab,bc,i⟩ := three pos
    obtain ⟨x,y,ax,xy,yd,de,j,k,l⟩ := five neg
    have cap := neg5 _ _ _ _ _ ax xy yd de j k l
    rw [← same] at cap
    exact inc35 _ _ ⟨pos3 _ _ _ ab bc i,cap⟩
  have seed {a p} (c : C false 5 a p) : e p = true := by
    obtain ⟨x,y,ax,xy,yb,bc,i,j,k⟩ := five c
    cases he : e p
    · exact (noNeg _ _ _ _ _ _ ax xy yb bc (before p.2) ⟨i,j,k,he⟩).elim
    · rfl
  have terminal {a p} (c : C true 4 a p) : e p ≠ true := by
    obtain ⟨x,ax,xb,bc,i,j⟩ := four c
    intro he
    exact noPos _ _ _ _ _ ax xb bc (before p.2) ⟨i,j,he⟩
  have propagate {p q} (edge : L p q) (pos : e p = true) : e q = true := by
    rcases edge with ⟨a,b,c,ab,bc,rule⟩ | ⟨a,up,down⟩ | ⟨a,up,down⟩
    · have law := packet_forces (packet a.castSucc b.castSucc c.castSucc last ab bc (before c))
      change (if g a b c then (e (b,c) = true → e (a,c) = true) ∧
        (e (a,c) = true → e (a,b) = true) else
        (e (a,b) = true → e (a,c) = true) ∧ (e (a,c) = true → e (b,c) = true)) at law
      cases s : g a b c <;> simp only [s, Bool.false_eq_true, if_false, if_true] at law rule
      all_goals rcases rule with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      all_goals first | exact law.1 pos | exact law.2 pos
    · obtain ⟨ai,ij,t⟩ := three up
      obtain ⟨ak,kl,u⟩ := three down
      cases eq : e q
      · exact (inc44 _ last ⟨pos4 _ _ _ _ ai ij (before p.2) t pos,
          neg4 _ _ _ _ ak kl (before q.2) u eq⟩).elim
      · rfl
    · obtain ⟨first,ij⟩ := two up
      obtain ⟨x,ax,xk,kl,t,u⟩ := four down
      have firstTurn : h a.castSucc p.2.castSucc last = true := first ▸ pos
      cases eq : e q
      · exact (inc35 _ last ⟨pos3 _ _ _ ij (before p.2) firstTurn,
          neg5 _ _ _ _ _ ax xk kl (before q.2) t u eq⟩).elim
      · rfl
  obtain ⟨a,b,p,q,src,path,dst⟩ :=
    terminalObstruction g packet' sign678 sign679 sign689 sign789 shortPos shortNeg
      avoid44 avoid35 (forceCap g packet' shortPos avoid44)
  have closed {u v : E} (walk : Relation.ReflTransGen L u v) (start : e u = true) :
      e v = true := by
    induction walk with
    | refl => exact start
    | tail _ edge ih => exact propagate edge ih
  exact terminal dst (closed path (seed src))

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1


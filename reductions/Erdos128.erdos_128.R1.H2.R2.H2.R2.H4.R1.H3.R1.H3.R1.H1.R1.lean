import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1

/-!
A nonadjacent-pair bound limits the edges from each remainder side into
the opposite side and a root neighborhood together. If their half-size
union has few enough edges, it supplies the required cut.
-/

open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (u v : V) (A B : Set V),
    let N := G.neighborSet
    let E := fun S => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    G.CliqueFree 3 → G.Adj u v →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < Fintype.card V) →
    G.IsIndepSet A → G.IsIndepSet B → Disjoint A B → A ∪ B = R →
    E (N v ∪ A)+E R ≤ A.ncard*((Fintype.card V-1)/2-(N u).ncard)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (c : G.Coloring (Fin 4)),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let B := c.colorClass
    G.CliqueFree 3 → 12≤n → n^2<8*e → 25*e<4*n^2 →
    n*e≤2*(∑ x,d x^2) → 11240*(∑ x,d x^2)+931*n^3<14163*n*e →
    (∀ I,G.IsIndepSet I→5*I.ncard<2*n) → ¬ G.Colorable 3 →
    (¬ ∃ f : V → Fin 5, ∀ x y,G.Adj x y→f x+1=f y∨f y+1=f x) →
    (∀ x y,¬ G.Adj x y→2*(N x∪N y).ncard<n) →
    10*n*e<6*(∑ x,d x^2)+n^3 →
    3*n*(∑ x,d x^2)+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
    (∀ x,4*E (Set.univ\N x)<(n-1-d x)*(n-2*d x)) →
    (∀ x,23*n<200*d x) → (∃ x,1000*d x<313*n) →
    (∀ x y,G.Adj x y→n≤2*(d x+d y)∧500*(d x+d y)<361*n) →
    G.Adj u v → (∀ x y,G.Adj x y→d x+d y≤d u+d v) → 1000*E R<43*n^2 →
    (∃ a b c,¬ G.Adj a b∧¬ G.Adj a c∧¬ G.Adj b c∧n≤2*(N a∪N b∪N c).ncard) →
    (16≤n→∃ a b c d,a≠c∧b≠d∧G.Adj a b∧G.Adj b c∧G.Adj c d∧G.Adj d a) →
    (∀ x∈R,d x+(N x∩R).ncard<R.ncard) →
    (∀ x y,¬ G.Adj x y→let U := N x∪N y; 2*(n-U.ncard)^2<25*E (Set.univ\U)) →
    B 0=N u → B 1=N v → B 2∪B 3=R →
    (n≤2*((B 0).ncard+(B 2).ncard)+1 ∨ n≤2*((B 1).ncard+(B 3).ncard)+1) →
    (∀ (i j : Fin 4), i<2 → 2≤j →
      E (B i∪B j)+E R≤(B j).ncard*((n-1)/2-(B (1-i)).ncard)) →
    (∀ (i j : Fin 4), i<2 → 2≤j →
      n≤2*((B i).ncard+(B j).ncard)+1 →
      n^2+50*E R<50*((B j).ncard*((n-1)/2-(B (1-i)).ncard))) →
    (∀ S : Set V,n≤2*S.ncard+1→n^2<50*E S) →
    (∀ w : Fin 4 → ℚ,(∀ j,0≤w j∧w j≤1)→
      ((n/2 : ℕ) : ℚ)≤∑ x,w (c x) →
      (n : ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w (c x)*w (c y) else 0) →
    False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1.H1 := by
  intro bound finish V _ _ G _ u v
  dsimp only
  intro hTF hn hlo hhi hD hmoment hAlpha hnot3 hnot5 hpair hquad hcub hcomp
    hmin hlow hheavy huv hmax hcap htri hcycle hrem hgap r
  let n := Fintype.card V
  let N := G.neighborSet
  let E := fun S => (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v)
  let p : V → Fin 4 := fun x =>
    if hu : G.Adj u x then 0 else if hv : G.Adj v x then 1
    else if r ⟨x, by simp [SimpleGraph.mem_neighborSet, hu, hv]⟩ = 0 then 2 else 3
  change (∀ w : Fin 4 → ℚ, (∀ j, 0 ≤ w j ∧ w j ≤ 1) →
    ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
    (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (p x) * w (p y) else 0) → _
  intro hcut
  classical
  have hd : Disjoint (N u) (N v) := Set.disjoint_left.mpr fun z hu hv =>
    hTF {u, v, z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨huv, hu, hv⟩)
  have hp0 (x : V) : p x = 0 ↔ G.Adj u x := by
    by_cases hu : G.Adj u x
    · simp [p, hu]
    · by_cases hv : G.Adj v x
      · simp [p, hu, hv]
      · simp only [p, hu, hv, dite_false]
        split <;> decide
  have hp1 (x : V) : p x = 1 ↔ G.Adj v x := by
    by_cases hv : G.Adj v x
    · have hu : ¬ G.Adj u x := fun hu => Set.disjoint_left.mp hd hu hv
      simp [p, hu, hv]
    · by_cases hu : G.Adj u x
      · simp [p, hu, hv]
      · simp only [p, hu, hv, dite_false]
        split <;> decide
  have hpR (x : V) (hx : x ∈ R) :
      p x = (if r ⟨x,hx⟩ = 0 then 2 else 3) := by
    have hu : ¬ G.Adj u x := fun h => hx.2 (Or.inl h)
    have hv : ¬ G.Adj v x := fun h => hx.2 (Or.inr h)
    simp [p, hu, hv]
  have hvalid {x y : V} (hxy : G.Adj x y) (h : p x = p y) : False := by
    by_cases h0 : p x = 0
    · exact (G.isIndepSet_neighborSet_of_triangleFree hTF u)
        ((hp0 x).mp h0) ((hp0 y).mp (h.symm.trans h0)) (G.ne_of_adj hxy) hxy
    by_cases h1 : p x = 1
    · exact (G.isIndepSet_neighborSet_of_triangleFree hTF v)
        ((hp1 x).mp h1) ((hp1 y).mp (h.symm.trans h1)) (G.ne_of_adj hxy) hxy
    have hmem (z : V) (h0 : p z ≠ 0) (h1 : p z ≠ 1) : z ∈ R :=
      ⟨Set.mem_univ _, fun hm => hm.elim (fun hz => h0 ((hp0 z).mpr hz))
        (fun hz => h1 ((hp1 z).mpr hz))⟩
    have hx := hmem x h0 h1
    have hy := hmem y (fun hy => h0 (h.trans hy)) (fun hy => h1 (h.trans hy))
    rw [hpR x hx, hpR y hy] at h
    apply r.valid (show (G.induce R).Adj ⟨x,hx⟩ ⟨y,hy⟩ from hxy)
    generalize r ⟨x,hx⟩ = i at h ⊢
    generalize r ⟨y,hy⟩ = j at h ⊢
    fin_cases i <;> fin_cases j <;> simp_all
  let c : G.Coloring (Fin 4) := SimpleGraph.Coloring.mk p hvalid
  let B := c.colorClass
  have hB0 : B 0 = N u := Set.ext hp0
  have hB1 : B 1 = N v := Set.ext hp1
  have hdisj {i j : Fin 4} (hij : i ≠ j) : Disjoint (B i) (B j) :=
    Set.disjoint_left.mpr fun _ hx hy => hij (hx.symm.trans hy)
  have hB23 : B 2 ∪ B 3 = R := by
    ext x
    change p x = 2 ∨ p x = 3 ↔ x ∈ R
    constructor
    · rintro (hx | hx) <;>
        exact ⟨Set.mem_univ _, fun hm => hm.elim
          (fun hz => by simpa [hx] using (hp0 x).mpr hz)
          (fun hz => by simpa [hx] using (hp1 x).mpr hz)⟩
    · intro hx
      rw [hpR x hx]
      split <;> simp
  have hB32 : B 3 ∪ B 2 = R := (Set.union_comm _ _).trans hB23
  have hRvu : R = Set.univ \ (N v ∪ N u) := by rw [Set.union_comm (N v)]
  have hb23 := bound V G u v (B 2) (B 3) hTF huv hpair
    (c.isIndepSet_colorClass 2) (c.isIndepSet_colorClass 3) (hdisj (by decide)) hB23
  have hb32 := bound V G u v (B 3) (B 2) hTF huv hpair
    (c.isIndepSet_colorClass 3) (c.isIndepSet_colorClass 2) (hdisj (by decide)) hB32
  have hb23' := bound V G v u (B 2) (B 3) hTF huv.symm hpair
    (c.isIndepSet_colorClass 2) (c.isIndepSet_colorClass 3) (hdisj (by decide)) (hB23.trans hRvu)
  have hb32' := bound V G v u (B 3) (B 2) hTF huv.symm hpair
    (c.isIndepSet_colorClass 3) (c.isIndepSet_colorClass 2) (hdisj (by decide)) (hB32.trans hRvu)
  dsimp only at hb23 hb32 hb23' hb32'
  rw [← hRvu] at hb23' hb32'
  have hbound (i j : Fin 4) (hi : i < 2) (hj : 2 ≤ j) :
      E (B i ∪ B j) + E R ≤ (B j).ncard * ((n-1)/2 - (B (1-i)).ncard) := by
    have hi' : i = 0 ∨ i = 1 := by
      change i.val < 2 at hi
      by_cases h : i.val = 0
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (show i.val = 1 by omega))
    have hj' : j = 2 ∨ j = 3 := by
      change 2 ≤ j.val at hj
      have hlt := j.isLt
      by_cases h : j.val = 2
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (show j.val = 3 by omega))
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
    · simpa only [show (1 - 0 : Fin 4) = 1 by decide, hB0, hB1] using hb23'
    · simpa only [show (1 - 0 : Fin 4) = 1 by decide, hB0, hB1] using hb32'
    · simpa only [show (1 - 1 : Fin 4) = 0 by decide, hB0, hB1] using hb23
    · simpa only [show (1 - 1 : Fin 4) = 0 by decide, hB0, hB1] using hb32
  have hmass : (B 0).ncard + (B 1).ncard + ((B 2).ncard + (B 3).ncard) = n := by
    rw [← Set.ncard_union_eq (hdisj (by decide : (0 : Fin 4) ≠ 1)),
      ← Set.ncard_union_eq (hdisj (by decide : (2 : Fin 4) ≠ 3)), hB0, hB1, hB23]
    have h := Set.ncard_sdiff_add_ncard_of_subset
      (Set.subset_univ (N u ∪ N v))
    rw [Set.ncard_univ, Nat.card_eq_fintype_card] at h
    exact (Nat.add_comm _ _).trans h
  have hhalf : n ≤ 2*((B 0).ncard+(B 2).ncard)+1 ∨
      n ≤ 2*((B 1).ncard+(B 3).ncard)+1 := by omega
  by_contra hno
  have hfloor (S : Set V) (hsize : n ≤ 2*S.ncard+1) : n^2 < 50*E S :=
    lt_of_not_ge fun hE => hno ⟨S, hsize, hE⟩
  have hstrict (i j : Fin 4) (hi : i < 2) (hj : 2 ≤ j)
      (hs : n ≤ 2*((B i).ncard+(B j).ncard)+1) :
      n^2 + 50*E R < 50*((B j).ncard*((n-1)/2-(B (1-i)).ncard)) := by
    have hij : i ≠ j := fun h => (not_lt_of_ge hj) (h ▸ hi)
    rw [← Set.ncard_union_eq (hdisj hij)] at hs
    have h := hfloor (B i ∪ B j) hs
    have hb := hbound i j hi hj
    omega
  exact finish V G u v c hTF hn hlo hhi hD hmoment hAlpha hnot3 hnot5 hpair hquad hcub
    hcomp hmin hlow hheavy huv hmax hcap htri hcycle hrem hgap hB0 hB1 hB23 hhalf hbound hstrict hfloor hcut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1

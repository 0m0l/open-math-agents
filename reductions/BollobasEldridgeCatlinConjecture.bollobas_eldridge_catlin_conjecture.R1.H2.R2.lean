import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_R1

/-!
Keep the actual endpoint-neighbor degrees in the mixed-link count of the parent
reduction (by @Pixelstorm44). If an endpoint `p` has red degree at most two, and
at most two blue neighbors of `p` have red degree at least three, its mixed-link
total is at most `4 Δ_B + 2(Δ_R - 2)`. This is strictly below the required order
`Δ_R Δ_B + Δ_R + Δ_B` for `Δ_R, Δ_B ≥ 3`. The degree-one case is also excluded
by the parent endpoint bound, regardless of the other red degrees.

Consequently, a normalized nonpacking has either minimum positive red degree
two with `Δ_R ≤ Δ_B`, or minimum positive red degree at least three. In both
cases each low-red-degree conflict endpoint has at least three blue neighbors
of red degree at least three. In particular, a red graph with at most two
vertices of degree at least three cannot give a normalized counterexample.
-/

open SimpleGraph BollobasEldridgeCatlinConjecture
open OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_R1

namespace OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_R1_H2_R2

variable {V : Type} [Fintype V] [DecidableEq V]
variable (R B : SimpleGraph V) [DecidableRel R.Adj] [DecidableRel B.Adj]

private theorem actual_link_count {x y : V} (hr : R.Adj x y) (hb : B.Adj x y)
    (honly : ∀ a b, R.Adj a b → B.Adj a b → (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hnp : ¬ Packs R B) :
    Fintype.card V ≤ (∑ z ∈ R.neighborFinset x, B.degree z) + ∑ z ∈ B.neighborFinset x, R.degree z := by
  classical
  let rb (w : V) := ∑ z ∈ R.neighborFinset x, if B.Adj z w then 1 else 0
  let br (w : V) := ∑ z ∈ B.neighborFinset x, if R.Adj z w then 1 else 0
  have root : 2 ≤ rb x + br x := Nat.add_le_add (walk_pos R B hr hb.symm) (walk_pos B R hb hr.symm)
  have other {w : V} (hwx : w ≠ x) (hwy : w ≠ y) : 1 ≤ rb w + br w := by
    by_contra! hzero
    apply hnp (swap_packs R B honly hwy hwx ?_ ?_)
    · intro z hx hz
      have h : 1 ≤ rb w := walk_pos R B hx hz
      omega
    · intro z hx hz
      have h : 1 ≤ br w := walk_pos B R hx hz
      omega
  have cover (w : V) : 1 + (if w = x then 1 else 0) ≤ rb w + br w + (if w = y then 1 else 0) := by
    by_cases hwx : w = x
    · subst w
      rw [if_pos (rfl : x = x), if_neg hr.ne, Nat.add_zero]
      exact root
    by_cases hwy : w = y
    · rw [if_neg hwx, if_pos hwy]
      omega
    · simpa only [if_neg hwx, if_neg hwy, Nat.add_zero] using other hwx hwy
  have total := Finset.sum_le_sum (s := Finset.univ) (fun w _ => cover w)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.cast_id, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true] at total
  have hRB : (∑ w, rb w) = ∑ z ∈ R.neighborFinset x, B.degree z := by
    dsimp only [rb]
    rw [Finset.sum_comm]
    simp only [OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_R1.sum_adj]
  have hBR : (∑ w, br w) = ∑ z ∈ B.neighborFinset x, R.degree z := by
    dsimp only [br]
    rw [Finset.sum_comm]
    simp only [OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_R1.sum_adj]
  rw [hRB, hBR] at total
  omega

private theorem many_high_blue_neighbors {x y : V} (hr : R.Adj x y) (hb : B.Adj x y)
    (honly : ∀ a b, R.Adj a b → B.Adj a b → (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hnp : ¬ Packs R B) (hR : 3 ≤ R.maxDegree) (hB : 3 ≤ B.maxDegree)
    (hBound : (R.maxDegree + 1) * (B.maxDegree + 1) ≤ Fintype.card V + 1)
    (hLow : R.degree x ≤ 2) :
    3 ≤ ((B.neighborFinset x).filter (fun z => 3 ≤ R.degree z)).card := by
  classical
  by_contra! hCount
  let N := B.neighborFinset x
  have hrSum : (∑ z ∈ R.neighborFinset x, B.degree z) ≤ 2 * B.maxDegree := by
    calc
      _ ≤ ∑ _z ∈ R.neighborFinset x, B.maxDegree := Finset.sum_le_sum (fun z _ => B.degree_le_maxDegree z)
      _ = R.degree x * B.maxDegree := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hLow
  have hbLocal (z : V) : R.degree z ≤ 2 + (if 3 ≤ R.degree z then R.maxDegree - 2 else 0) := by
    split_ifs with h
    · have hmax := R.degree_le_maxDegree z
      omega
    · omega
  have hbSum : (∑ z ∈ N, R.degree z) ≤ 2 * B.maxDegree + 2 * (R.maxDegree - 2) := by
    calc
      _ ≤ ∑ z ∈ N, (2 + if 3 ≤ R.degree z then R.maxDegree - 2 else 0) :=
        Finset.sum_le_sum (fun z _ => hbLocal z)
      _ = N.card * 2 + (N.filter (fun z => 3 ≤ R.degree z)).card * (R.maxDegree - 2) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
      _ ≤ _ := by
        rw [Nat.mul_comm N.card 2]
        apply Nat.add_le_add
        · apply Nat.mul_le_mul_left
          change B.degree x ≤ B.maxDegree
          exact B.degree_le_maxDegree x
        · apply Nat.mul_le_mul_right
          change ((B.neighborFinset x).filter (fun z => 3 ≤ R.degree z)).card ≤ 2
          omega
  change (∑ z ∈ B.neighborFinset x, R.degree z) ≤ _ at hbSum
  have hexact := actual_link_count R B hr hb honly hnp
  have hProduct : (R.maxDegree - 3) * 3 + 3 * B.maxDegree ≤ R.maxDegree * B.maxDegree := by
    calc
      _ ≤ (R.maxDegree - 3) * B.maxDegree + 3 * B.maxDegree :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ hB) _
      _ = ((R.maxDegree - 3) + 3) * B.maxDegree := (Nat.add_mul _ _ _).symm
      _ = _ := by rw [Nat.sub_add_cancel hR]
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hBound
  omega

private theorem high_vertices_of_high_min {x : V} (hmin : ∀ a b, R.Adj a b → R.degree x ≤ R.degree a)
    (hdeg : 3 ≤ R.degree x) :
    4 ≤ (Finset.univ.filter (fun z => 3 ≤ R.degree z)).card := by
  classical
  have hsub : insert x (R.neighborFinset x) ⊆ Finset.univ.filter (fun z => 3 ≤ R.degree z) := by
    intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hdeg
    · exact hdeg.trans (hmin _ _ ((R.mem_neighborFinset x z).mp hz).symm)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (R.notMem_neighborFinset_self x), R.card_neighborFinset_eq_degree] at hc
  omega

/-- Minimum positive red degree two after the strengthened endpoint count. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (R B : SimpleGraph V)
    [DecidableRel R.Adj] [DecidableRel B.Adj] (x y : V),
    3 ≤ R.maxDegree → 3 ≤ B.maxDegree → ¬R.IsAcyclic → ¬B.IsAcyclic →
    (R.maxDegree + 1) * (B.maxDegree + 1) ≤ Fintype.card V + 1 →
    R.Adj x y → B.Adj x y →
    (∀ a b, R.Adj a b → R.degree x ≤ R.degree a) →
    (∀ a b, R.Adj a b → B.Adj a b → (a = x ∧ b = y) ∨ (a = y ∧ b = x)) →
    (∀ p q, (p = x ∧ q = y) ∨ (p = y ∧ q = x) →
      let links := fun w =>
        (∑ z ∈ R.neighborFinset p, if B.Adj z w then 1 else 0) +
        (∑ z ∈ B.neighborFinset p, if R.Adj z w then 1 else 0)
      let clean := Finset.univ.filter fun w =>
        ¬R.Adj p w ∧ ¬B.Adj p w ∧ ¬R.Adj q w ∧ ¬B.Adj q w ∧ links w = 1
      Fintype.card V ≤ R.degree p * B.maxDegree + B.degree p * R.maxDegree ∧
      2 + 2 * (Fintype.card V + 1 - (R.maxDegree + 1) * (B.maxDegree + 1)) ≤ clean.card) →
    R.degree x = 2 → R.maxDegree ≤ B.maxDegree →
    (∀ p, p = x ∨ p = y → R.degree p ≤ 2 →
      3 ≤ ((B.neighborFinset p).filter (fun z => 3 ≤ R.degree z)).card) → Packs R B

/-- Higher minimum positive red degree after the strengthened endpoint count. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (R B : SimpleGraph V)
    [DecidableRel R.Adj] [DecidableRel B.Adj] (x y : V),
    3 ≤ R.maxDegree → 3 ≤ B.maxDegree → ¬R.IsAcyclic → ¬B.IsAcyclic →
    (R.maxDegree + 1) * (B.maxDegree + 1) ≤ Fintype.card V + 1 →
    R.Adj x y → B.Adj x y →
    (∀ a b, R.Adj a b → R.degree x ≤ R.degree a) →
    (∀ a b, R.Adj a b → B.Adj a b → (a = x ∧ b = y) ∨ (a = y ∧ b = x)) →
    (∀ p q, (p = x ∧ q = y) ∨ (p = y ∧ q = x) →
      let links := fun w =>
        (∑ z ∈ R.neighborFinset p, if B.Adj z w then 1 else 0) +
        (∑ z ∈ B.neighborFinset p, if R.Adj z w then 1 else 0)
      let clean := Finset.univ.filter fun w =>
        ¬R.Adj p w ∧ ¬B.Adj p w ∧ ¬R.Adj q w ∧ ¬B.Adj q w ∧ links w = 1
      Fintype.card V ≤ R.degree p * B.maxDegree + B.degree p * R.maxDegree ∧
      2 + 2 * (Fintype.card V + 1 - (R.maxDegree + 1) * (B.maxDegree + 1)) ≤ clean.card) →
    3 ≤ R.degree x → 4 ≤ (Finset.univ.filter (fun z => 3 ≤ R.degree z)).card → Packs R B

theorem main : H1 → H2 → OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_R1.H2 := by
  intro low high V _ _ R B _ _ x y hR hB hrCycle hbCycle hBound hr hb hmin honly hlink
  by_contra hnp
  by_cases hx : 3 ≤ R.degree x
  · exact hnp (high R B x y hR hB hrCycle hbCycle hBound hr hb hmin honly hlink hx
      (high_vertices_of_high_min R hmin hx))
  have hx2 : R.degree x ≤ 2 := by omega
  have hcover := (hlink x y (Or.inl ⟨rfl, rfl⟩)).1
  have hblue := Nat.mul_le_mul_right R.maxDegree (B.degree_le_maxDegree x)
  rw [Nat.mul_comm B.maxDegree R.maxDegree] at hblue
  have hred := Nat.mul_le_mul_right B.maxDegree hx2
  have hOrder := hBound
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hOrder
  have hd : R.maxDegree ≤ B.maxDegree := by omega
  have heq : R.degree x = 2 := by
    by_contra hne
    have hsmall : R.degree x ≤ 1 := by omega
    have hmul := Nat.mul_le_mul_right B.maxDegree hsmall
    rw [Nat.one_mul] at hmul
    omega
  have hBranches (p : V) (hp : p = x ∨ p = y) (hlow : R.degree p ≤ 2) :
      3 ≤ ((B.neighborFinset p).filter (fun z => 3 ≤ R.degree z)).card := by
    rcases hp with rfl | rfl
    · exact many_high_blue_neighbors R B hr hb honly hnp hR hB hBound hlow
    · exact many_high_blue_neighbors R B hr.symm hb.symm
        (fun a b ha hb' => (honly a b ha hb').symm) hnp hR hB hBound hlow
  exact hnp (low R B x y hR hB hrCycle hbCycle hBound hr hb hmin honly hlink heq hd hBranches)

end OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_R1_H2_R2

import OMAReductions.R_arxiv_2302_11668_R1_H1_R1

-- ===== Layer0.lean =====
/-!
Project FDN, H1, package G1-A, Layer 0 (interface v1): f-dominating r-colourings as finite
weighted families of vertex sets.

Conventions.
* Everything lives in one ambient vertex type `V` with a fixed graph `G`; a colouring lives on a
  vertex set `C : Finset V` (think: the induced subgraph `G[C]`). Its weight `w : Finset V → ℝ`
  is supported on subsets of `C`. A vertex `v ∈ C` is dominated by `S ⊆ C` iff `v ∈ S` or some
  `u ∈ S` is adjacent to `v`; since `S ⊆ C` only neighbours inside `C` count, exactly as in `G[C]`.
* `IsFDomColOn G C f r w`: `w ≥ 0`, supported on subsets of `C`, total weight `1`, every `v ∈ C`
  has load (probability of `v ∈ D`) exactly `r`, and is dominated with probability `≥ f v`.
  The paper's f-dominating r-colouring of G[C].
* Weights are real; computed certificates enter through a rational checker (layer 1, later).
-/

namespace OMA.FDN1
open OMA.S_arxiv_2302_11668
open Classical

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Pushforward of weights along a map of vertex sets. -/
noncomputable def push {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (φ : Finset α → Finset β) (w : Finset α → ℝ) (T : Finset β) : ℝ :=
  ∑ S : Finset α, if φ S = T then w S else 0

lemma sum_push {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (φ : Finset α → Finset β) (w : Finset α → ℝ) (P : Finset β → Prop) [DecidablePred P] :
    ∑ T : Finset β, (if P T then push φ w T else 0) = ∑ S : Finset α, (if P (φ S) then w S else 0) := by
  unfold push
  calc ∑ T : Finset β, (if P T then ∑ S : Finset α, (if φ S = T then w S else 0) else 0)
      = ∑ T : Finset β, ∑ S : Finset α, (if φ S = T then (if P T then w S else 0) else 0) := by
        apply Finset.sum_congr rfl; intro T _
        by_cases hP : P T
        · simp only [hP, if_true]
        · simp only [hP, if_false]; symm; apply Finset.sum_eq_zero; intro S _; split_ifs <;> rfl
    _ = ∑ S : Finset α, ∑ T : Finset β, (if φ S = T then (if P T then w S else 0) else 0) :=
        Finset.sum_comm
    _ = ∑ S : Finset α, (if P (φ S) then w S else 0) := by
        apply Finset.sum_congr rfl; intro S _
        rw [Finset.sum_ite_eq]; simp

lemma push_nonneg {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (φ : Finset α → Finset β) (w : Finset α → ℝ) (hw : ∀ S, 0 ≤ w S) (T : Finset β) :
    0 ≤ push φ w T :=
  Finset.sum_nonneg fun S _ => by split_ifs <;> simp [hw S]

lemma push_ne_zero {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (φ : Finset α → Finset β) (w : Finset α → ℝ) (T : Finset β) (h : push φ w T ≠ 0) :
    ∃ S, φ S = T ∧ w S ≠ 0 := by
  obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases e : φ S = T
  · rw [if_pos e] at hS; exact ⟨S, e, hS⟩
  · rw [if_neg e] at hS; exact absurd rfl hS

lemma sum_ite_mono {α : Type} [Fintype α] (w : α → ℝ) (hw : ∀ S, 0 ≤ w S) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ S, w S ≠ 0 → P S → Q S) :
    ∑ S, (if P S then w S else 0) ≤ ∑ S, (if Q S then w S else 0) := by
  apply Finset.sum_le_sum; intro S _
  by_cases h0 : w S = 0
  · simp [h0]
  by_cases hp : P S
  · simp [hp, hPQ S h0 hp]
  · rw [if_neg hp]; split_ifs <;> simp [hw S]

/-- `S` dominates `v`: `v ∈ S` or a neighbour of `v` is in `S`. -/
def Dominates (G : SimpleGraph V) (S : Finset V) (v : V) : Prop := v ∈ S ∨ ∃ u ∈ S, G.Adj u v

/-- Load of `v`: total weight of the sets containing `v`. -/
noncomputable def load (w : Finset V → ℝ) (v : V) : ℝ := ∑ S : Finset V, if v ∈ S then w S else 0

/-- Domination probability of `v`. -/
noncomputable def domProb (G : SimpleGraph V) (w : Finset V → ℝ) (v : V) : ℝ :=
  ∑ S : Finset V, if Dominates G S v then w S else 0

/-- An f-dominating r-colouring of `G[C]`, as a weighted family. -/
def IsFDomColOn (G : SimpleGraph V) (C : Finset V) (f : V → ℝ) (r : ℝ) (w : Finset V → ℝ) :
    Prop :=
  (∀ S, 0 ≤ w S) ∧ (∀ S, w S ≠ 0 → S ⊆ C) ∧ ∑ S : Finset V, w S = 1 ∧
    (∀ v ∈ C, load w v = r) ∧ (∀ v ∈ C, f v ≤ domProb G w v)

/-- Existence form. -/
def HasFDomColOn (G : SimpleGraph V) (C : Finset V) (f : V → ℝ) (r : ℝ) : Prop :=
  ∃ w, IsFDomColOn G C f r w

end OMA.FDN1

-- ===== FiniteSamples.lean =====
namespace OMA.FDN1.FiniteSamples
noncomputable section
open Classical
open scoped BigOperators

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

def event (P : α → Prop) : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / Fintype.card α

lemma event_nonneg (P : α → Prop) : 0 ≤ event P := by unfold event; positivity

lemma event_mono {P Q : α → Prop} (h : ∀ x, P x → Q x) : event P ≤ event Q := by
  unfold event
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h x (Finset.mem_filter.mp hx).2⟩)

@[simp] lemma event_true [Nonempty α] : event (fun _ : α => True) = 1 := by
  simp [event, Fintype.card_ne_zero]

@[simp] lemma event_false : event (fun _ : α => False) = 0 := by simp [event]

lemma event_congr {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) : event P = event Q :=
  le_antisymm (event_mono fun x => (h x).mp) (event_mono fun x => (h x).mpr)

lemma event_disj (P Q : α → Prop) :
    event (fun x => P x ∨ Q x) ≤ event P + event Q := by
  unfold event
  rw [← add_div, ← Nat.cast_add]
  gcongr
  have h : @Finset.filter _ (fun x => P x ∨ Q x) (Classical.decPred _) Finset.univ =
      Finset.univ.filter P ∪ Finset.univ.filter Q := by
    ext x
    simp
  rw [h]
  exact Finset.card_union_le _ _

lemma event_not [Nonempty α] (P : α → Prop) :
    event (fun x => ¬P x) = 1 - event P := by
  let p : Finset α := Finset.univ.filter P
  let q := @Finset.filter α (fun x => ¬P x) (Classical.decPred _) Finset.univ
  have hu : p ∪ q = Finset.univ := by
    ext x
    by_cases hx : P x <;> simp [p, q, hx]
  have hd : Disjoint p q := by
    rw [Finset.disjoint_left]
    intro a ha hb
    have h₁ : P a := by simpa [p] using ha
    have h₂ : ¬P a := by simpa [q] using hb
    exact h₂ h₁
  have h : p.card + q.card = Fintype.card α := calc
    _ = (p ∪ q).card := (Finset.card_union_of_disjoint hd).symm
    _ = _ := by rw [hu]; rfl
  have hR := congrArg (fun n : ℕ => (n : ℝ)) h
  push_cast at hR
  have hpos : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold event
  apply (eq_sub_iff_add_eq.mpr ?_)
  rw [← add_div]
  change ((q.card : ℝ) + p.card) / Fintype.card α = 1
  rw [add_comm, hR]
  exact div_self hpos.ne'

lemma event_prod (P : α → Prop) (Q : β → Prop) :
    event (fun x : α × β => P x.1 ∧ Q x.2) = event P * event Q := by
  unfold event
  have h : @Finset.filter (α × β) (fun x => P x.1 ∧ Q x.2) (Classical.decPred _) Finset.univ =
      (Finset.univ.filter P) ×ˢ (Finset.univ.filter Q) := by
    ext x
    simp
  rw [h, Finset.card_product, Fintype.card_prod]
  push_cast
  exact mul_div_mul_comm _ _ _ _

lemma event_prod_left [Nonempty β] (P : α → Prop) :
    event (fun x : α × β => P x.1) = event P := by
  simpa using event_prod P (fun _ : β => True)

lemma event_prod_right [Nonempty α] (Q : β → Prop) :
    event (fun x : α × β => Q x.2) = event Q := by
  simpa using event_prod (fun _ : α => True) Q

lemma event_pi {A : ι → Type} [∀ i, Fintype (A i)] [DecidableEq ι]
    (P : ∀ i, A i → Prop) :
    event (fun x : ∀ i, A i => ∀ i, P i (x i)) = ∏ i, event (P i) := by
  have h : @Finset.filter _ (fun x : ∀ i, A i => ∀ i, P i (x i))
      (Classical.decPred _) Finset.univ = Fintype.piFinset (fun i => Finset.univ.filter (P i)) := by
    ext f
    simp
  unfold event
  rw [h, Fintype.card_piFinset, Fintype.card_pi]
  push_cast
  rw [Finset.prod_div_distrib]

lemma event_coord {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [DecidableEq ι]
    (i : ι) (P : A i → Prop) :
    event (fun x : ∀ j, A j => P (x i)) = event P := by
  let Q : ∀ j, A j → Prop := fun j a => ∃ h : j = i, P (h ▸ a)
  let R : ∀ j, A j → Prop := fun j a => j ≠ i ∨ Q j a
  have he (x : ∀ j, A j) : P (x i) ↔ ∀ j, R j (x j) := by
    constructor
    · intro hx j
      by_cases h : j = i
      · subst j
        exact Or.inr ⟨rfl, hx⟩
      · exact Or.inl h
    · intro hx
      simpa [R, Q] using hx i
  rw [event_congr he, event_pi]
  rw [Finset.prod_eq_single i]
  · apply event_congr
    intro x
    simp [R, Q]
  · intro j _ h
    exact (event_congr (fun _ => by simp [R, h])).trans event_true
  · simp

lemma event_on {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [DecidableEq ι]
    (K : Finset ι) (P : ∀ i, A i → Prop) :
    event (fun x : ∀ i, A i => ∀ i ∈ K, P i (x i)) = ∏ i ∈ K, event (P i) := by
  rw [event_pi (fun i a => i ∈ K → P i a)]
  have h : K = Finset.univ.filter (fun i => i ∈ K) := by ext i; simp
  conv_rhs => rw [h, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ K
  · simp [hi]
  · simp [hi]

lemma event_on_insert {A : Type} [Fintype A] [Nonempty A] [DecidableEq ι]
    (K : Finset ι) (i : ι) (hi : i ∉ K) (P : A → Prop) (Q : ι → A → Prop) :
    event (fun x : ι → A => P (x i) ∧ ∀ j ∈ K, Q j (x j)) =
      event P * ∏ j ∈ K, event (Q j) := by
  let R (j : ι) (a : A) : Prop := if j = i then P a else Q j a
  have h (x : ι → A) : (P (x i) ∧ ∀ j ∈ K, Q j (x j)) ↔
      ∀ j ∈ insert i K, R j (x j) := by
    constructor
    · rintro ⟨hp,hq⟩ j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa [R] using hp
      · have hji : j ≠ i := fun he => hi (he ▸ hj)
        simpa [R, hji] using hq j hj
    · intro hx
      refine ⟨by simpa [R] using hx i (Finset.mem_insert_self _ _), ?_⟩
      intro j hj
      have hji : j ≠ i := fun he => hi (he ▸ hj)
      simpa [R, hji] using hx j (Finset.mem_insert_of_mem hj)
  rw [event_congr h, event_on, Finset.prod_insert hi]
  have hm : event (R i) = event P := event_congr (fun a => by simp [R])
  rw [hm]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  apply event_congr
  intro a
  have hji : j ≠ i := fun he => hi (he ▸ hj)
  simp [R, hji]

lemma event_pair {A : Type} [Fintype A] [Nonempty A] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) (P Q : A → Prop) :
    event (fun x : ι → A => P (x i) ∧ Q (x j)) = event P * event Q := by
  simpa using event_on_insert {j} i (by simpa using hij) P (fun _ => Q)

lemma event_single (x : α) : event (fun a => a = x) = 1 / (Fintype.card α : ℝ) := by
  have h : Finset.univ.filter (fun a : α => a = x) = {x} := by ext a; simp
  simp [event, h]

/-- Push forward uniform weights on a finite sample space. -/
def sampleWeights {V : Type} [DecidableEq V] (choose : α → Finset V) (S : Finset V) : ℝ :=
  event (fun a => choose a = S)

lemma event_sampleWeights {V : Type} [Fintype V] [DecidableEq V]
    (choose : α → Finset V) (P : Finset V → Prop) [DecidablePred P] :
    (∑ S, if P S then sampleWeights choose S else 0) = event (fun a => P (choose a)) := by
  have hcard (Q : α → Prop) :
      ((Finset.univ.filter Q).card : ℝ) = ∑ a, if Q a then (1 : ℝ) else 0 := by
    simp [← Finset.sum_filter]
  unfold sampleWeights event
  simp_rw [hcard]
  calc
    (∑ S : Finset V, if P S then (∑ a,
          @ite ℝ (choose a = S) (Classical.propDecidable _) 1 0) / Fintype.card α else 0)
        = (∑ S : Finset V, ∑ a, if choose a = S then (if P S then 1 else 0) else 0) / Fintype.card α := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro S _
          by_cases h : P S
          · simp only [if_pos h]
            congr 1
            apply Finset.sum_congr rfl
            intro a _
            by_cases he : choose a = S <;> simp [he]
          · simp [h]
    _ = _ := by
          congr 1
          rw [Finset.sum_comm]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
          apply Finset.sum_congr rfl
          intro a _
          by_cases h : P (choose a) <;> simp [h]

end
end OMA.FDN1.FiniteSamples

-- ===== HammockStructure.lean =====
namespace OMA.FDN1.Hammock
noncomputable section
open Classical

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

structure Shape : Prop where
  minDegree : ∀ a, 2 ≤ G.degree a
  branchNeighbors : ∀ a b, G.Adj a b → 3 ≤ G.degree a → G.degree b = 2
  noSquare : ∀ a b x y, a ≠ b → G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → x = y
  hammock : ∀ x y, G.Adj x y → G.degree x = 2 → G.degree y = 2 →
    ∃ a b z, a ≠ b ∧ 3 ≤ G.degree a ∧ 3 ≤ G.degree b ∧
      G.Adj a x ∧ G.Adj y b ∧ G.Adj a z ∧ G.Adj z b ∧ G.degree z = 2

def Branch (b : V) : Prop := 3 ≤ G.degree b

def Long (x : V) : Prop :=
  G.degree x = 2 ∧ ∃ y, G.Adj x y ∧ G.degree y = 2

def Short (x : V) : Prop := G.degree x = 2 ∧ ¬Long G x

def Marked (b : V) : Prop := ∃ x, G.Adj b x ∧ Long G x

lemma neighbor_mem {a b : V} : b ∈ G.neighborFinset a ↔ G.Adj a b := G.mem_neighborFinset _ _

lemma exists_other {x a : V} (hx : G.degree x = 2) (hxa : G.Adj x a) :
    ∃ b, b ≠ a ∧ G.Adj x b := by
  have hcard : (G.neighborFinset x).card = 2 := (G.card_neighborFinset_eq_degree x).trans hx
  obtain ⟨b, c, hbc, h⟩ := Finset.card_eq_two.mp hcard
  have ha := (neighbor_mem G).mpr hxa
  rw [h] at ha
  rcases Finset.mem_insert.mp ha with ha | ha
  · refine ⟨c, ?_, (neighbor_mem G).mp (by simp [h])⟩
    simpa [ha] using hbc.symm
  · have hac := Finset.mem_singleton.mp ha
    refine ⟨b, ?_, (neighbor_mem G).mp (by simp [h])⟩
    simpa [hac] using hbc

def other (x a : V) : V :=
  if h : ∃ b, b ≠ a ∧ G.Adj x b then h.choose else a

lemma other_spec {x a : V} (hx : G.degree x = 2) (hxa : G.Adj x a) :
    other G x a ≠ a ∧ G.Adj x (other G x a) := by
  have h := exists_other G hx hxa
  simpa [other, h] using h.choose_spec

lemma two_neighbors {x a b : V} (hx : G.degree x = 2) (ha : G.Adj x a)
    (hb : G.Adj x b) (hab : a ≠ b) : G.neighborFinset x = {a, b} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact (neighbor_mem G).mpr ha
    · exact (neighbor_mem G).mpr hb
  · simpa [hab, G.card_neighborFinset_eq_degree, hx]

lemma other_eq {x a b : V} (hx : G.degree x = 2) (ha : G.Adj x a)
    (hb : G.Adj x b) (hab : a ≠ b) : other G x a = b := by
  obtain ⟨hne, hadj⟩ := other_spec G hx ha
  rw [← neighbor_mem G, two_neighbors G hx ha hb hab, Finset.mem_insert,
    Finset.mem_singleton] at hadj
  exact hadj.resolve_left hne

lemma short_neighbors (hG : Shape G) {x a : V} (hx : Short G x) (ha : G.Adj x a) :
    Branch G a := by
  have hmin := hG.minDegree a
  have hne : G.degree a ≠ 2 := fun h => hx.2 ⟨hx.1, a, ha, h⟩
  unfold Branch
  omega

lemma short_pair (hG : Shape G) {x a : V} (hx : Short G x) (ha : G.Adj x a) :
    ∃ b, a ≠ b ∧ Branch G a ∧ Branch G b ∧ G.neighborFinset x = {a, b} := by
  obtain ⟨hne, hadj⟩ := other_spec G hx.1 ha
  exact ⟨_, hne.symm, short_neighbors G hG hx ha, short_neighbors G hG hx hadj,
    two_neighbors G hx.1 ha hadj hne.symm⟩

lemma unmarked_short (hG : Shape G) {b x : V} (hb : Branch G b) (hu : ¬Marked G b)
    (hx : G.Adj b x) : Short G x :=
  ⟨hG.branchNeighbors b x hx hb, fun hl => hu ⟨x, hx, hl⟩⟩

lemma other_is_branch (hG : Shape G) {x a : V} (hx : Short G x) (ha : G.Adj x a) :
    Branch G (other G x a) :=
  short_neighbors G hG hx (other_spec G hx.1 ha).2

lemma other_inj_on (hG : Shape G) {b : V} (hb : Branch G b) (hu : ¬Marked G b) :
    Set.InjOn (fun x => other G x b) ↑(G.neighborFinset b) := by
  intro x hx y hy he
  have hx' := (neighbor_mem G).mp hx
  have hy' := (neighbor_mem G).mp hy
  have hox := other_spec G (unmarked_short G hG hb hu hx').1 hx'.symm
  have hoy := other_spec G (unmarked_short G hG hb hu hy').1 hy'.symm
  change other G x b = other G y b at he
  have hoy' : G.Adj (other G x b) y := by rw [he]; exact hoy.2.symm
  exact hG.noSquare b (other G x b) x y hox.1.symm hx' hox.2.symm hy' hoy' 

lemma long_edge (hG : Shape G) {x y : V} (hx : G.degree x = 2) (hy : G.degree y = 2)
    (hxy : G.Adj x y) :
    let a := other G x y
    let b := other G y x
    a ≠ b ∧ Branch G a ∧ Branch G b ∧ G.Adj a x ∧ G.Adj y b ∧
      G.neighborFinset x = {a,y} ∧ G.neighborFinset y = {x,b} ∧
      ∃ z, Short G z ∧ G.neighborFinset z = {a,b} := by
  obtain ⟨a, b, z, hab, ha, hb, hax, hyb, haz, hzb, hz⟩ := hG.hammock x y hxy hx hy
  have hay : a ≠ y := by intro he; subst a; omega
  have hbx : b ≠ x := by intro he; subst b; omega
  dsimp
  rw [other_eq G hx hxy hax.symm hay.symm, other_eq G hy hxy.symm hyb hbx.symm]
  have hnx := two_neighbors G hx hax.symm hxy hay
  have hny := two_neighbors G hy hxy.symm hyb hbx.symm
  have hnz := two_neighbors G hz haz.symm hzb hab
  refine ⟨hab, ha, hb, hax, hyb, hnx, hny, z, ⟨hz, ?_⟩, hnz⟩
  rintro ⟨_, w, hzw, hw⟩
  rw [← neighbor_mem G, hnz, Finset.mem_insert, Finset.mem_singleton] at hzw
  rcases hzw with rfl | rfl <;> omega

lemma long_unique_low (hG : Shape G) {x y z : V} (hx : G.degree x = 2)
    (hy : G.degree y = 2) (hxy : G.Adj x y) (hz : G.degree z = 2) (hxz : G.Adj x z) :
    z = y := by
  obtain ⟨_, ha, _, _, _, hpair, _, _⟩ := long_edge G hG hx hy hxy
  have hmem := (neighbor_mem G).mpr hxz
  rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | h
  · unfold Branch at ha
    omega
  · exact h

end
end OMA.FDN1.Hammock

-- ===== HammockChoice.lean =====
namespace OMA.FDN1.Hammock
noncomputable section
open Classical

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev Neighbors (v : V) := {u // u ∈ G.neighborFinset v}
abbrev Digits (V : Type) := V → Fin 10
abbrev Repairs := ∀ v, Neighbors G v
abbrev Draw := Digits V × (Repairs G × Bool)

def cutoff (mode : Bool) (b : V) : ℕ :=
  if Marked G b then if mode then 5 else 0 else 4

def active (mode : Bool) (d : Digits V) (b : V) : Prop :=
  Branch G b ∧ (d b).val < cutoff G mode b

def shortPick (mode : Bool) (d : Digits V) (x : V) : Prop :=
  Short G x ∧ ∀ y, G.Adj x y → ¬active G mode d y

def needsRepair (mode : Bool) (d : Digits V) (b : V) : Prop :=
  Branch G b ∧ ¬Marked G b ∧ ¬active G mode d b ∧
    ∀ x, G.Adj b x → active G mode d (other G x b)

def repairPick (mode : Bool) (d : Digits V) (p : Repairs G) (x : V) : Prop :=
  ∃ b, needsRepair G mode d b ∧ (p b).val = x

def tie (c : Bool) (x y : V) : Prop :=
  if c then (Fintype.equivFin V x).val < (Fintype.equivFin V y).val
  else (Fintype.equivFin V y).val < (Fintype.equivFin V x).val

def longPick (mode : Bool) (d : Digits V) (c : Bool) (x : V) : Prop :=
  ∃ y, G.degree x = 2 ∧ G.degree y = 2 ∧ G.Adj x y ∧
    ¬active G mode d (other G x y) ∧ (active G mode d (other G y x) ∨ tie c x y)

def chooseSet (mode : Bool) (z : Draw G) : Finset V :=
  Finset.univ.filter fun x =>
    active G mode z.1 x ∨ shortPick G mode z.1 x ∨
      repairPick G mode z.1 z.2.1 x ∨ longPick G mode z.1 z.2.2 x

@[simp] lemma mem_chooseSet (mode : Bool) (z : Draw G) (x : V) :
    x ∈ chooseSet G mode z ↔ active G mode z.1 x ∨ shortPick G mode z.1 x ∨
      repairPick G mode z.1 z.2.1 x ∨ longPick G mode z.1 z.2.2 x := by
  simp [chooseSet]

lemma selected_short (mode : Bool) (d : Digits V) {x a b : V}
    (hx : Short G x) (hp : G.neighborFinset x = {a,b})
    (ha : ¬active G mode d a) (hb : ¬active G mode d b) :
    shortPick G mode d x := by
  refine ⟨hx, fun y hy => ?_⟩
  have hm := (neighbor_mem G).mpr hy
  rw [hp, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl
  · exact ha
  · exact hb

lemma one_tie (c : Bool) {x y : V} (hne : x ≠ y) : tie c x y ∨ tie c y x := by
  have hh : (Fintype.equivFin V x).val ≠ (Fintype.equivFin V y).val := by
    intro he
    exact hne ((Fintype.equivFin V).injective (Fin.ext he))
  cases c <;> simp only [tie, Bool.false_eq_true, if_false, if_pos rfl, ite_true] <;> omega

lemma chooseSet_dominates (hG : Shape G) (mode : Bool) (z : Draw G) (x : V) :
    Dominates G (chooseSet G mode z) x := by
  obtain ⟨d, p, c⟩ := z
  have ha {u : V} (hu : active G mode d u) : u ∈ chooseSet G mode (d,p,c) :=
    (mem_chooseSet _ _ _ _).mpr (Or.inl hu)
  have hb {u : V} (hu : shortPick G mode d u) : u ∈ chooseSet G mode (d,p,c) :=
    (mem_chooseSet _ _ _ _).mpr (Or.inr (Or.inl hu))
  have hc {u : V} (hu : repairPick G mode d p u) : u ∈ chooseSet G mode (d,p,c) :=
    (mem_chooseSet _ _ _ _).mpr (Or.inr (Or.inr (Or.inl hu)))
  have hd {u : V} (hu : longPick G mode d c u) : u ∈ chooseSet G mode (d,p,c) :=
    (mem_chooseSet _ _ _ _).mpr (Or.inr (Or.inr (Or.inr hu)))
  by_cases hbranch : Branch G x
  · by_cases hactive : active G mode d x
    · exact Or.inl (ha hactive)
    by_cases hmark : Marked G x
    · obtain ⟨u, hxu, hu, v, huv, hv⟩ := hmark
      have hxv : x ≠ v := by
        unfold Branch at hbranch
        intro he; subst v; omega
      have hop : other G u v = x := other_eq G hu huv hxu.symm hxv.symm
      obtain ⟨_, _, _, _, _, _, _, y, hy, hyp⟩ := long_edge G hG hu hv huv
      rw [hop] at hyp
      by_cases hv' : active G mode d (other G v u)
      · exact Or.inr ⟨u, hd ⟨v, hu, hv, huv, hop ▸ hactive, Or.inl hv'⟩, hxu.symm⟩
      · have hyx : G.Adj y x := (neighbor_mem G).mp (by simp [hyp])
        exact Or.inr ⟨y, hb (selected_short G mode d hy hyp hactive hv'), hyx⟩
    · by_cases hrepair : ∀ u, G.Adj x u → active G mode d (other G u x)
      · have hn := (neighbor_mem G).mp (p x).property
        exact Or.inr ⟨(p x).val, hc ⟨x, ⟨hbranch,hmark,hactive,hrepair⟩,rfl⟩, hn.symm⟩
      · push Not at hrepair
        obtain ⟨u, hxu, hu⟩ := hrepair
        have hs := unmarked_short G hG hbranch hmark hxu
        obtain ⟨hn, ha'⟩ := other_spec G hs.1 hxu.symm
        have hp' := two_neighbors G hs.1 hxu.symm ha' hn.symm
        exact Or.inr ⟨u, hb (selected_short G mode d hs hp' hactive hu), hxu.symm⟩
  · have hdegree : G.degree x = 2 := by
      unfold Branch at hbranch
      have := hG.minDegree x
      omega
    by_cases hlong : Long G x
    · obtain ⟨_, y, hxy, hy⟩ := hlong
      have ha' := (other_spec G hdegree hxy).2
      by_cases hx' : active G mode d (other G x y)
      · exact Or.inr ⟨_, ha hx', ha'.symm⟩
      by_cases hy' : active G mode d (other G y x)
      · exact Or.inl (hd ⟨y,hdegree,hy,hxy,hx',Or.inl hy'⟩)
      rcases one_tie c hxy.ne with ht | ht
      · exact Or.inl (hd ⟨y,hdegree,hy,hxy,hx',Or.inr ht⟩)
      · exact Or.inr ⟨y, hd ⟨x,hy,hdegree,hxy.symm,hy',Or.inr ht⟩, hxy.symm⟩
    · by_cases hnone : ∀ y, G.Adj x y → ¬active G mode d y
      · exact Or.inl (hb ⟨⟨hdegree,hlong⟩,hnone⟩)
      · push Not at hnone
        obtain ⟨y, hy, ha'⟩ := hnone
        exact Or.inr ⟨y, ha ha', hy.symm⟩

end
end OMA.FDN1.Hammock

-- ===== HammockWeights.lean =====
namespace OMA.FDN1.Hammock
noncomputable section
open Classical FiniteSamples

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def modeMass (P : Bool → Draw G → Prop) : ℝ :=
  (1/5) * event (P false) + (4/5) * event (P true)

lemma modeMass_mono {P Q : Bool → Draw G → Prop} (h : ∀ m z, P m z → Q m z) :
    modeMass G P ≤ modeMass G Q := by
  unfold modeMass
  linarith [event_mono (h false), event_mono (h true)]

lemma modeMass_disj (P Q : Bool → Draw G → Prop) :
    modeMass G (fun m z => P m z ∨ Q m z) ≤ modeMass G P + modeMass G Q := by
  unfold modeMass
  linarith [event_disj (P false) (Q false), event_disj (P true) (Q true)]

lemma nonempty_neighbors (hG : Shape G) (b : V) : Nonempty (Neighbors G b) := by
  have hcard : 0 < (G.neighborFinset b).card := by
    rw [G.card_neighborFinset_eq_degree]
    have := hG.minDegree b
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard
  exact ⟨⟨x,hx⟩⟩

lemma digit_lt (n : ℕ) (hn : n ≤ 10) :
    event (fun z : Fin 10 => z.val < n) = (n : ℝ) / 10 := by
  have h : (@Finset.filter (Fin 10) (fun z => z.val < n) (Classical.decPred _)
      Finset.univ).card = n := by
    rw [Finset.filter_congr_decidable (Finset.univ : Finset (Fin 10)) _
      (Classical.decPred _), Fin.card_filter_val_lt, min_eq_right hn]
  unfold event
  rw [h]
  simp

def digitProb (m : Bool) (b : V) : ℝ :=
  if Marked G b then if m then 1/2 else 0 else 2/5

lemma event_digit (m : Bool) (b : V) :
    event (fun z : Fin 10 => z.val < cutoff G m b) = digitProb G m b := by
  rw [digit_lt _ (by unfold cutoff; split_ifs <;> omega)]
  unfold digitProb cutoff
  split_ifs <;> norm_num

lemma event_digit_not (m : Bool) (b : V) :
    event (fun z : Fin 10 => ¬ z.val < cutoff G m b) = 1 - digitProb G m b := by
  rw [event_not, event_digit]

lemma event_active (m : Bool) {b : V} (hb : Branch G b) :
    event (fun d : Digits V => active G m d b) = digitProb G m b := by
  have h (d : Digits V) : active G m d b ↔ (d b).val < cutoff G m b := by
    simp [active, hb]
  rw [event_congr h, event_coord (A := fun _ => Fin 10) b (fun k => k.val < cutoff G m b),
    event_digit]

lemma event_both_absent (m : Bool) {a b : V} (ha : Branch G a) (hb : Branch G b)
    (hab : a ≠ b) :
    event (fun d : Digits V => ¬active G m d a ∧ ¬active G m d b) =
      (1 - digitProb G m a) * (1 - digitProb G m b) := by
  have h (d : Digits V) :
      (¬active G m d a ∧ ¬active G m d b) ↔
        (¬(d a).val < cutoff G m a ∧ ¬(d b).val < cutoff G m b) := by
    simp [active, ha, hb]
  rw [event_congr h, event_pair hab (fun k : Fin 10 => ¬k.val < cutoff G m a)
    (fun k => ¬k.val < cutoff G m b), event_digit_not, event_digit_not]

lemma event_other_active (m : Bool) {a b : V} (ha : Branch G a) (hb : Branch G b)
    (hab : a ≠ b) :
    event (fun d : Digits V => ¬active G m d a ∧ active G m d b) =
      (1 - digitProb G m a) * digitProb G m b := by
  have h (d : Digits V) :
      (¬active G m d a ∧ active G m d b) ↔
        (¬(d a).val < cutoff G m a ∧ (d b).val < cutoff G m b) := by
    simp [active, ha, hb]
  rw [event_congr h, event_pair hab (fun k : Fin 10 => ¬k.val < cutoff G m a)
    (fun k => k.val < cutoff G m b), event_digit_not, event_digit]

lemma event_tie {x y : V} (hxy : x ≠ y) :
    event (fun c : Bool => tie c x y) = 1 / 2 := by
  have hne : (Fintype.equivFin V x).val ≠ (Fintype.equivFin V y).val :=
    fun h => hxy ((Fintype.equivFin V).injective (Fin.ext h))
  rcases lt_or_gt_of_ne hne with h | h
  · rw [event_congr (Q := fun c : Bool => c = true) (fun c => by
      cases c <;> simp [tie, h, not_lt_of_ge h.le])]
    norm_num [event_single]
  · rw [event_congr (Q := fun c : Bool => c = false) (fun c => by
      cases c <;> simp [tie, h, not_lt_of_ge h.le])]
    norm_num [event_single]

lemma repair_rate (hG : Shape G) {b x : V} (hb : Branch G b) (hm : ¬Marked G b)
    (hbx : G.Adj b x) :
    modeMass G (fun m z => needsRepair G m z.1 b ∧ (z.2.1 b).val = x) ≤ 1/50 := by
  letI : ∀ v, Nonempty (Neighbors G v) := nonempty_neighbors G hG
  let K := (G.neighborFinset b).image (fun x => other G x b)
  have hK : K.card = G.degree b := by
    rw [Finset.card_image_of_injOn (other_inj_on G hG hb hm), G.card_neighborFinset_eq_degree]
  have hnot : b ∉ K := by
    intro h
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
    have hby := (neighbor_mem G).mp hy
    exact (other_spec G (unmarked_short G hG hb hm hby).1 hby.symm).1 he
  have hbranch (v : V) (hv : v ∈ K) : Branch G v := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    have hby := (neighbor_mem G).mp hy
    exact other_is_branch G hG (unmarked_short G hG hb hm hby) hby.symm
  have he (m : Bool) :
      event (fun d => needsRepair G m d b) = (3/5) * ∏ j ∈ K, digitProb G m j := by
    have h (d : Digits V) :
        needsRepair G m d b ↔
          (¬(d b).val < cutoff G m b) ∧ ∀ j ∈ K, (d j).val < cutoff G m j := by
      constructor
      · intro hh
        refine ⟨fun h => hh.2.2.1 ⟨hb,h⟩, ?_⟩
        intro j hj
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
        exact (hh.2.2.2 y ((neighbor_mem G).mp hy)).2
      · rintro ⟨h0,h1⟩
        refine ⟨hb,hm,fun h2 => h0 h2.2,?_⟩
        intro y hy
        have hj : other G y b ∈ K := Finset.mem_image_of_mem _ ((neighbor_mem G).mpr hy)
        exact ⟨hbranch _ hj,h1 _ hj⟩
    rw [event_congr h, event_on_insert K b hnot (fun k : Fin 10 => ¬k.val < cutoff G m b)
      (fun j k => k.val < cutoff G m j), event_digit_not]
    simp_rw [event_digit]
    norm_num [digitProb, hm]
  have hchoice : event (fun p : Repairs G => (p b).val = x) = 1 / (G.degree b : ℝ) := by
    rw [event_coord (A := Neighbors G) b (fun y => y.val = x)]
    let xn : Neighbors G b := ⟨x,(neighbor_mem G).mpr hbx⟩
    rw [event_congr (Q := fun y : Neighbors G b => y = xn) (fun y => ⟨Subtype.ext, congrArg Subtype.val⟩)]
    simp [event_single, G.card_neighborFinset_eq_degree]
  have hmass (m : Bool) :
      event (fun z : Draw G => needsRepair G m z.1 b ∧ (z.2.1 b).val = x) =
        ((3/5) * ∏ j ∈ K, digitProb G m j) * (1 / (G.degree b : ℝ)) := by
    rw [event_prod (fun d => needsRepair G m d b) (fun z : Repairs G × Bool => (z.1 b).val = x),
      event_prod_left (β := Bool) (fun p : Repairs G => (p b).val = x), he, hchoice]
  unfold modeMass
  rw [hmass, hmass]
  have hdeg : (3 : ℝ) ≤ G.degree b := by exact_mod_cast hb
  have hpos : (0 : ℝ) < G.degree b := by linarith
  have hrecip : 1 / (G.degree b : ℝ) ≤ 1/3 := by
    apply (div_le_iff₀ hpos).mpr
    linarith
  by_cases hall : ∀ j ∈ K, ¬Marked G j
  · have hprod (m : Bool) : ∏ j ∈ K, digitProb G m j = (2/5 : ℝ) ^ G.degree b := by
      calc
        _ = ∏ _j ∈ K, (2/5 : ℝ) := Finset.prod_congr rfl (fun j hj => by simp [digitProb, hall j hj])
        _ = _ := by rw [Finset.prod_const, hK]
    rw [hprod, hprod]
    have hpow : (2/5 : ℝ) ^ G.degree b ≤ (2/5 : ℝ) ^ 3 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hb
    have hh := mul_le_mul hpow hrecip (by positivity : 0 ≤ 1 / (G.degree b : ℝ))
      (by positivity : 0 ≤ (2/5 : ℝ)^3)
    nlinarith
  · push Not at hall
    obtain ⟨j,hj,hmj⟩ := hall
    rw [Finset.prod_eq_zero hj (by simp [digitProb, hmj])]
    simp only [mul_zero, zero_mul, zero_add]
    have hprod : ∏ i ∈ K, digitProb G true i ≤ (1/2 : ℝ) ^ G.degree b := by
      rw [← hK, ← Finset.prod_const]
      apply Finset.prod_le_prod
      · intro i _
        unfold digitProb
        split_ifs <;> norm_num
      · intro i _
        unfold digitProb
        split_ifs <;> norm_num
    have hpow : (1/2 : ℝ) ^ G.degree b ≤ (1/2 : ℝ) ^ 3 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hb
    have hh := mul_le_mul (hprod.trans hpow) hrecip (by positivity : 0 ≤ 1 / (G.degree b : ℝ))
      (by positivity : 0 ≤ (1/2 : ℝ)^3)
    nlinarith

end
end OMA.FDN1.Hammock

-- ===== ExactMarginals.lean =====
namespace OMA.FDN1
open Classical
variable {V : Type} [Fintype V] [DecidableEq V]

/-- A colouring with upper bounds on its loads. -/
def IsWeakFDomColOn (G : SimpleGraph V) (C : Finset V) (f : V → ℝ) (r : ℝ)
    (w : Finset V → ℝ) : Prop :=
  (∀ S, 0 ≤ w S) ∧ (∀ S, w S ≠ 0 → S ⊆ C) ∧ (∑ S, w S) = 1 ∧
    (∀ v ∈ C, load w v ≤ r) ∧ (∀ v ∈ C, f v ≤ domProb G w v)

private noncomputable def blend (a : ℝ) (w z : Finset V → ℝ) (S : Finset V) : ℝ :=
  (1 - a) * w S + a * z S

private lemma blend_event (a : ℝ) (w z : Finset V → ℝ) (P : Finset V → Prop)
    [DecidablePred P] :
    (∑ S, if P S then blend a w z S else 0) =
      (1 - a) * (∑ S, if P S then w S else 0) + a * (∑ S, if P S then z S else 0) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : P S <;> simp [blend, h]

private lemma increase_one {G : SimpleGraph V} {C : Finset V} {f : V → ℝ} {r : ℝ}
    (hr : r ≤ 1) {w : Finset V → ℝ} (hw : IsWeakFDomColOn G C f r w)
    {v : V} (hv : v ∈ C) :
    ∃ z, IsWeakFDomColOn G C f r z ∧ load z v = r ∧
      ∀ u, u ≠ v → load z u = load w u := by
  classical
  obtain ⟨hw₀, hs, hsum, hl, hd⟩ := hw
  by_cases he : load w v = r
  · exact ⟨w, ⟨hw₀, hs, hsum, hl, hd⟩, he, fun _ _ => rfl⟩
  have hlt : load w v < r := lt_of_le_of_ne (hl v hv) he
  have hdpos : 0 < 1 - load w v := by linarith
  let a := (r - load w v) / (1 - load w v)
  have ha₀ : 0 ≤ a := div_nonneg (by linarith) hdpos.le
  have ha₁ : a ≤ 1 := (div_le_iff₀ hdpos).mpr (by linarith)
  have ha : a * (1 - load w v) = r - load w v := div_mul_cancel₀ _ hdpos.ne'
  let y := push (insert v) w
  have hytotal : ∑ S, y S = 1 := by
    simpa [y] using (sum_push (insert v) w (fun _ => True)).trans (by simpa using hsum)
  have hyload (u : V) : load y u = if u = v then 1 else load w u := by
    unfold load
    rw [show (∑ S, if u ∈ S then y S else 0) = ∑ S, if u ∈ insert v S then w S else 0 from
      sum_push (insert v) w (fun S => u ∈ S)]
    by_cases huv : u = v <;> simp [Finset.mem_insert, huv, hsum]
  have hydom (u : V) : domProb G w u ≤ domProb G y u := by
    unfold domProb
    rw [show (∑ S, if Dominates G S u then y S else 0) =
      ∑ S, if Dominates G (insert v S) u then w S else 0 from
      sum_push (insert v) w (fun S => Dominates G S u)]
    apply sum_ite_mono w hw₀
    intro S _ h
    rcases h with h | ⟨x, hx, hadj⟩
    · exact Or.inl (Finset.mem_insert_of_mem h)
    · exact Or.inr ⟨x, Finset.mem_insert_of_mem hx, hadj⟩
  let z := blend a w y
  have hzload (u : V) : load z u = (1 - a) * load w u + a * load y u :=
    blend_event a w y (fun S => u ∈ S)
  have hzv : load z v = r := by
    rw [hzload, hyload, if_pos rfl]
    nlinarith [ha]
  have hzu (u : V) (h : u ≠ v) : load z u = load w u := by
    rw [hzload, hyload, if_neg h]
    ring
  refine ⟨z, ⟨?_, ?_, ?_, ?_, ?_⟩, hzv, hzu⟩
  · intro S
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ha₁) (hw₀ S))
      (mul_nonneg ha₀ (push_nonneg _ _ hw₀ S))
  · intro S hS u hu
    by_cases hy : y S = 0
    · exact hs S (by intro h; exact hS (by simp [z, blend, h, hy])) hu
    · obtain ⟨T, rfl, hT⟩ := push_ne_zero (insert v) w S hy
      rcases Finset.mem_insert.mp hu with rfl | h
      · exact hv
      · exact hs T hT h
  · have h := blend_event a w y (fun _ => True)
    simp only [if_true] at h
    rw [show (∑ S, z S) = _ from h, hsum, hytotal]
    ring
  · intro u hu
    by_cases h : u = v
    · simpa [h, hzv]
    · exact (hzu u h).trans_le (hl u hu)
  · intro u hu
    have humm : domProb G z u = (1 - a) * domProb G w u + a * domProb G y u :=
      blend_event a w y (fun S => Dominates G S u)
    rw [humm]
    refine (hd u hu).trans ?_
    nlinarith [mul_nonneg ha₀ (sub_nonneg.mpr (hydom u))]

/-- Increase loads to r, one vertex at a time, without losing any demanded domination. -/
theorem exact_marginals {G : SimpleGraph V} {C : Finset V} {f : V → ℝ} {r : ℝ}
    (hr : r ≤ 1) {w : Finset V → ℝ} (hw : IsWeakFDomColOn G C f r w) :
    HasFDomColOn G C f r := by
  classical
  have step (A : Finset V) (hA : A ⊆ C) :
      ∃ z, IsWeakFDomColOn G C f r z ∧ ∀ u ∈ A, load z u = r := by
    induction A using Finset.induction_on with
    | empty => exact ⟨w, hw, by simp⟩
    | @insert v A hv ih =>
      obtain ⟨z, hz, hzA⟩ := ih (fun _ h => hA (Finset.mem_insert_of_mem h))
      obtain ⟨z', hz', hzv, hzu⟩ := increase_one hr hz (hA (Finset.mem_insert_self _ _))
      refine ⟨z', hz', fun u hu => ?_⟩
      by_cases he : u = v
      · simpa [he] using hzv
      · exact (hzu u he).trans (hzA u ((Finset.mem_insert.mp hu).resolve_left he))
  obtain ⟨z, ⟨hz, hs, ht, _, hd⟩, hl⟩ := step C (Finset.Subset.refl _)
  exact ⟨z, hz, hs, ht, hl, hd⟩

end OMA.FDN1

-- ===== BaseCaseSpec.lean =====
namespace OMA.FDN1

open Classical in
/-- Inline base-case target. The four premises express minimum degree two,
independent branching vertices, no 4-cycle, and a hammock around each edge
between two degree-two vertices. -/
def HammockBase : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ a, 2 ≤ G.degree a) →
    (∀ a b, G.Adj a b → 3 ≤ G.degree a → G.degree b = 2) →
    (∀ a b x y, a ≠ b → G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → x = y) →
    (∀ x y, G.Adj x y → G.degree x = 2 → G.degree y = 2 →
      ∃ a b z, a ≠ b ∧ 3 ≤ G.degree a ∧ 3 ≤ G.degree b ∧
        G.Adj a x ∧ G.Adj y b ∧ G.Adj a z ∧ G.Adj z b ∧ G.degree z = 2) →
    ∃ w : Finset V → ℝ, (∀ S, 0 ≤ w S) ∧ (∑ S, w S) = 1 ∧
      (∀ v, (∑ S, if v ∈ S then w S else 0) = 2 / 5) ∧
      ∀ v, 1 ≤ ∑ S, if v ∈ S ∨ (∃ u ∈ S, G.Adj u v) then w S else 0

end OMA.FDN1

-- ===== HammockBase.lean =====
namespace OMA.FDN1.Hammock
noncomputable section
open Classical FiniteSamples

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma modeMass_congr {P Q : Bool → Draw G → Prop} (h : ∀ m z, P m z ↔ Q m z) :
    modeMass G P = modeMass G Q := by
  unfold modeMass
  rw [event_congr (h false), event_congr (h true)]

lemma modeMass_digits (hG : Shape G) (P : Bool → Digits V → Prop) :
    modeMass G (fun m z => P m z.1) = 1/5 * event (P false) + 4/5 * event (P true) := by
  letI : ∀ v, Nonempty (Neighbors G v) := nonempty_neighbors G hG
  unfold modeMass
  rw [event_prod_left (β := Repairs G × Bool) (P false),
    event_prod_left (β := Repairs G × Bool) (P true)]

lemma draw_tie_event (hG : Shape G) (P : Digits V → Prop) {x y : V} (hxy : x ≠ y) :
    event (fun z : Draw G => P z.1 ∧ tie z.2.2 x y) = event P * (1/2) := by
  letI : ∀ v, Nonempty (Neighbors G v) := nonempty_neighbors G hG
  rw [event_prod P (fun z : Repairs G × Bool => tie z.2 x y),
    event_prod_right (α := Repairs G) (fun c => tie c x y), event_tie hxy]

lemma branch_rate (hG : Shape G) {x : V} (hx : Branch G x) :
    modeMass G (fun m z => x ∈ chooseSet G m z) = 2/5 := by
  letI : ∀ v, Nonempty (Neighbors G v) := nonempty_neighbors G hG
  have h (m : Bool) (z : Draw G) : x ∈ chooseSet G m z ↔ active G m z.1 x := by
    rw [mem_chooseSet]
    constructor
    · rintro (ha | hs | hr | hl)
      · exact ha
      · exact False.elim (by have := hs.1.1; unfold Branch at hx; omega)
      · obtain ⟨b, ⟨hb,hb',_,_⟩, he⟩ := hr
        have hbx : G.Adj b x := (neighbor_mem G).mp (he ▸ (z.2.1 b).property)
        have := (unmarked_short G hG hb hb' hbx).1
        unfold Branch at hx
        omega
      · obtain ⟨_,hdeg,_,_,_,_⟩ := hl
        unfold Branch at hx
        omega
    · exact Or.inl
  rw [modeMass_congr G h, modeMass_digits G hG (fun m d => active G m d x),
    event_active G false hx, event_active G true hx]
  by_cases hm : Marked G x <;> norm_num [digitProb, hm]

lemma long_rate (hG : Shape G) {x y : V} (hx : G.degree x = 2) (hy : G.degree y = 2)
    (hxy : G.Adj x y) : modeMass G (fun m z => x ∈ chooseSet G m z) ≤ 2/5 := by
  letI : ∀ v, Nonempty (Neighbors G v) := nonempty_neighbors G hG
  let a := other G x y
  let b := other G y x
  have hlong : Long G x := ⟨hx,y,hxy,hy⟩
  obtain ⟨hab, ha, hb, hax, hyb, _, _, _⟩ := long_edge G hG hx hy hxy
  have hma : Marked G a := ⟨x,hax,hlong⟩
  have hmb : Marked G b := ⟨y,hyb.symm,⟨hy,x,hxy.symm,hx⟩⟩
  change Marked G (other G x y) at hma
  change Marked G (other G y x) at hmb
  let P (m : Bool) (z : Draw G) : Prop := ¬active G m z.1 a ∧ active G m z.1 b
  let Q (m : Bool) (z : Draw G) : Prop :=
    (¬active G m z.1 a ∧ ¬active G m z.1 b) ∧ tie z.2.2 x y
  have hsub (m : Bool) (z : Draw G) (hz : x ∈ chooseSet G m z) : P m z ∨ Q m z := by
    rcases (mem_chooseSet G m z x).mp hz with hs | hs | hr | hl
    · have ha' := hs.1
      unfold Branch at ha'
      omega
    · exact False.elim (hs.1.2 hlong)
    · obtain ⟨v,⟨hv,hm,_,_⟩,he⟩ := hr
      have hvx : G.Adj v x := (neighbor_mem G).mp (he ▸ (z.2.1 v).property)
      exact False.elim ((unmarked_short G hG hv hm hvx).2 hlong)
    · obtain ⟨u, _, hu, hxu, hnot, hact⟩ := hl
      have he := long_unique_low G hG hx hy hxy hu hxu
      subst u
      by_cases hb' : active G m z.1 b
      · exact Or.inl ⟨hnot,hb'⟩
      · exact Or.inr ⟨⟨hnot,hb'⟩,hact.resolve_left hb'⟩
  have hp : modeMass G P = 1/5 := by
    unfold P
    rw [modeMass_digits G hG (fun m d => ¬active G m d a ∧ active G m d b),
      event_other_active G false ha hb hab, event_other_active G true ha hb hab]
    norm_num [digitProb, hma, hmb]
  have hq : modeMass G Q = 1/5 := by
    unfold modeMass Q
    rw [draw_tie_event G hG (fun d => ¬active G false d a ∧ ¬active G false d b) hxy.ne,
      draw_tie_event G hG (fun d => ¬active G true d a ∧ ¬active G true d b) hxy.ne,
      event_both_absent G false ha hb hab, event_both_absent G true ha hb hab]
    norm_num [digitProb, hma, hmb]
  have hle := (modeMass_mono G hsub).trans (modeMass_disj G P Q)
  linarith

lemma short_rate (hG : Shape G) {x : V} (hx : Short G x) :
    modeMass G (fun m z => x ∈ chooseSet G m z) ≤ 2/5 := by
  letI : ∀ v, Nonempty (Neighbors G v) := nonempty_neighbors G hG
  have hn : 0 < (G.neighborFinset x).card := by
    rw [G.card_neighborFinset_eq_degree, hx.1]
    norm_num
  obtain ⟨a, ham⟩ := Finset.card_pos.mp hn
  have hxa := (neighbor_mem G).mp ham
  obtain ⟨b, hab, ha, hb, hp⟩ := short_pair G hG hx hxa
  have hxb : G.Adj x b := (neighbor_mem G).mp (by simp [hp])
  let P (m : Bool) (z : Draw G) : Prop := ¬active G m z.1 a ∧ ¬active G m z.1 b
  let Q (m : Bool) (z : Draw G) : Prop := needsRepair G m z.1 a ∧ (z.2.1 a).val = x
  let R (m : Bool) (z : Draw G) : Prop := needsRepair G m z.1 b ∧ (z.2.1 b).val = x
  have hsub (m : Bool) (z : Draw G) (hz : x ∈ chooseSet G m z) : P m z ∨ Q m z ∨ R m z := by
    rcases (mem_chooseSet G m z x).mp hz with hs | hs | hr | hl
    · have ha' := hs.1
      have h₂ := hx.1
      unfold Branch at ha'
      omega
    · exact Or.inl ⟨hs.2 a hxa,hs.2 b hxb⟩
    · obtain ⟨v,hv,he⟩ := hr
      have hvx : G.Adj v x := (neighbor_mem G).mp (he ▸ (z.2.1 v).property)
      have hv' := (neighbor_mem G).mpr hvx.symm
      rw [hp, Finset.mem_insert, Finset.mem_singleton] at hv'
      rcases hv' with rfl | rfl
      · exact Or.inr (Or.inl ⟨hv,he⟩)
      · exact Or.inr (Or.inr ⟨hv,he⟩)
    · obtain ⟨v,h₁,h₂,hxv,_,_⟩ := hl
      exact False.elim (hx.2 ⟨h₁,v,hxv,h₂⟩)
  have hbase : modeMass G P =
      (1/5) * ((1 - digitProb G false a) * (1 - digitProb G false b)) +
      (4/5) * ((1 - digitProb G true a) * (1 - digitProb G true b)) := by
    unfold P
    rw [modeMass_digits G hG (fun m d => ¬active G m d a ∧ ¬active G m d b),
      event_both_absent G false ha hb hab, event_both_absent G true ha hb hab]
  have hQ0 (h : Marked G a) : modeMass G Q = 0 := by
    have hq (m : Bool) (z : Draw G) : Q m z ↔ False := by
      exact iff_false_intro (fun hh => hh.1.2.1 h)
    rw [modeMass_congr G hq]
    simp [modeMass]
  have hR0 (h : Marked G b) : modeMass G R = 0 := by
    have hr (m : Bool) (z : Draw G) : R m z ↔ False := by
      exact iff_false_intro (fun hh => hh.1.2.1 h)
    rw [modeMass_congr G hr]
    simp [modeMass]
  have hupper := (modeMass_mono G hsub).trans (modeMass_disj G P (fun m z => Q m z ∨ R m z))
  have hor := modeMass_disj G Q R
  by_cases hma : Marked G a <;> by_cases hmb : Marked G b
  · norm_num [digitProb, hma, hmb] at hbase
    linarith [hQ0 hma,hR0 hmb]
  · norm_num [digitProb, hma, hmb] at hbase
    linarith [hQ0 hma, repair_rate G hG hb hmb hxb.symm]
  · norm_num [digitProb, hma, hmb] at hbase
    linarith [repair_rate G hG ha hma hxa.symm, hR0 hmb]
  · norm_num [digitProb, hma, hmb] at hbase
    linarith [repair_rate G hG ha hma hxa.symm, repair_rate G hG hb hmb hxb.symm]

lemma choose_rate (hG : Shape G) (x : V) :
    modeMass G (fun m z => x ∈ chooseSet G m z) ≤ 2/5 := by
  by_cases h : Branch G x
  · exact (branch_rate G hG h).le
  have hdeg : G.degree x = 2 := by
    unfold Branch at h
    have := hG.minDegree x
    omega
  by_cases hl : Long G x
  · obtain ⟨_,y,hxy,hy⟩ := hl
    exact long_rate G hG hdeg hy hxy
  · exact short_rate G hG ⟨hdeg,hl⟩

lemma colour (hG : Shape G) :
    HasFDomColOn G Finset.univ (fun _ => 1) (2/5) := by
  letI : ∀ v, Nonempty (Neighbors G v) := nonempty_neighbors G hG
  let w (S : Finset V) := (1/5) * sampleWeights (chooseSet G false) S +
    (4/5) * sampleWeights (chooseSet G true) S
  have hw (P : Finset V → Prop) [DecidablePred P] :
      (∑ S, if P S then w S else 0) = modeMass G (fun m z => P (chooseSet G m z)) := by
    unfold modeMass
    rw [← event_sampleWeights (chooseSet G false) P, ← event_sampleWeights (chooseSet G true) P,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _
    by_cases h : P S <;> simp [w,h]
  apply exact_marginals (by norm_num : (2/5 : ℝ) ≤ 1) (w := w)
  refine ⟨fun S => ?_, fun S _ => Finset.subset_univ S, ?_, ?_, ?_⟩
  · unfold w sampleWeights
    exact add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1/5) (event_nonneg _))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4/5) (event_nonneg _))
  · simpa [modeMass] using
      (hw (fun _ => True)).trans (show modeMass G (fun _ _ => True) = 1 by norm_num [modeMass])
  · intro v _
    unfold load
    exact (hw (fun S => v ∈ S)).trans_le (choose_rate G hG v)
  · intro v _
    unfold domProb
    rw [hw (fun S => Dominates G S v), modeMass_congr G
      (Q := fun _ _ => True) (fun m z => iff_true_intro (chooseSet_dominates G hG m z v))]
    norm_num [modeMass]

end
end OMA.FDN1.Hammock

namespace OMA.FDN1
open Classical

theorem hammockBase_proved : HammockBase := by
  intro V _ _ G _ hdeg hbranch hsquare hham
  obtain ⟨w,hw,_,ht,hl,hd⟩ := Hammock.colour G ⟨hdeg,hbranch,hsquare,hham⟩
  refine ⟨w,hw,ht,fun v => hl v (Finset.mem_univ _),fun v => ?_⟩
  refine (hd v (Finset.mem_univ _)).trans_eq ?_
  unfold domProb
  apply Finset.sum_congr rfl
  intro S _
  by_cases hh : Dominates G S v <;> simp [Dominates] at hh <;> simp [Dominates, hh]

end OMA.FDN1

-- ===== L6Main.lean =====
theorem OMA.solution : OMA.R_arxiv_2302_11668_R1_H1_R1.H2 := OMA.FDN1.hammockBase_proved

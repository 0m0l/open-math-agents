import OMAReductions.R_arxiv_1812_06288_R2

-- Reduction arxiv-1812.06288.R2.H3.R1 of step arxiv-1812.06288.R2.H3
-- Credit: @TheBeems

/-!
Each good point can be avoided separately by a generating pair for each line.
H1 asks for two disjoint pairs of the same color. Equal lines make each of the
four triples collinear. A unique maximum among the three opposite distance
sums then forces a weighted four-cycle. H2 and H3 ask for a universal line
in the tied and cycle cases respectively. All three inputs remain open.
-/

namespace OMA.R_arxiv_1812_06288_R2_H3_R1

open Set OMA.S_arxiv_1812_06288

lemma avoid_point {V : Type} [MetricSpace V] (p : V)
    (h : BijOn (fun L : Set V => (Subtype.val : {x : V // x ≠ p} → V) ⁻¹' L)
      (lines V) (lines {x : V // x ≠ p})) (L : Set V) (hL : L ∈ lines V) :
    ∃ x y : V, x ≠ y ∧ x ≠ p ∧ y ≠ p ∧ L = line x y := by
  have htrace := h.mapsTo hL
  change ∃ x y : {v : V // v ≠ p}, x ≠ y ∧
    (Subtype.val : {v : V // v ≠ p} → V) ⁻¹' L = line x y at htrace
  obtain ⟨x, y, hxy, heq⟩ := htrace
  have hxy' : x.val ≠ y.val := fun hv => hxy (Subtype.ext hv)
  have hgen : line x.val y.val ∈ lines V := ⟨x.val, y.val, hxy', rfl⟩
  change (Subtype.val : {v : V // v ≠ p} → V) ⁻¹' L =
    (Subtype.val : {v : V // v ≠ p} → V) ⁻¹' (line x.val y.val) at heq
  exact ⟨x.val, y.val, hxy', x.property, y.property, h.injOn hL hgen heq⟩

lemma turn_line {V : Type} [MetricSpace V] {a b c : V} (h : c ∈ line a b) :
    b ∈ line a c ∧ a ∈ line b c := by
  rcases h with h | h | h
  · constructor
    · exact Or.inl (by simpa only [dist_comm, add_comm] using h)
    · exact Or.inr (Or.inl (by simpa only [dist_comm, add_comm] using h))
  · constructor
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inr (by simpa only [dist_comm, add_comm] using h))
  · constructor
    · exact Or.inr (Or.inl h)
    · exact Or.inl h

lemma longest_between {V : Type} [MetricSpace V] (a b c d : V) (hc : c ∈ line a b)
    (h₁ : dist a c + dist b d < dist a b + dist c d)
    (h₂ : dist a d + dist b c < dist a b + dist c d) :
    dist a c + dist b c = dist a b := by
  rcases hc with h | h | h
  · exfalso
    linarith only [h, h₂, dist_triangle c a d, dist_comm c b]
  · rw [dist_comm b c]
    exact h
  · exfalso
    linarith only [h, h₁, dist_triangle c b d, dist_comm c b]

lemma weighted_cycle {V : Type} [MetricSpace V] (a b c d : V)
    (hc : c ∈ line a b) (hd : d ∈ line a b)
    (ha : a ∈ line c d) (hb : b ∈ line c d)
    (h₁ : dist a c + dist b d < dist a b + dist c d)
    (h₂ : dist a d + dist b c < dist a b + dist c d) :
    dist a b = dist c d ∧ dist a c = dist b d ∧ dist a d = dist b c ∧
      dist a b = dist a c + dist a d := by
  have h₃ := longest_between a b c d hc h₁ h₂
  have h₄ := longest_between a b d c hd
    (by simpa only [dist_comm d c] using h₂)
    (by simpa only [dist_comm d c] using h₁)
  have h₅ := longest_between c d a b ha
    (by simpa only [dist_comm, add_comm] using h₁)
    (by simpa only [dist_comm, add_comm] using h₂)
  have h₆ := longest_between c d b a hb
    (by simpa only [dist_comm, add_comm] using h₂)
    (by simpa only [dist_comm, add_comm] using h₁)
  rw [dist_comm c a, dist_comm d a] at h₅
  rw [dist_comm c b, dist_comm d b] at h₆
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [h₃, h₄, h₅, h₆]

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (C : Set (Set V)) (f : V → V → Set V) (G : Set V),
    C.ncard + 1 = Fintype.card V → 5 ≤ G.ncard →
    (∀ x y, f x y = f y x) → (∀ x y, x ≠ y → f x y ∈ C) →
    (∀ p ∈ G, ∀ L ∈ C, ∃ x y, x ≠ y ∧ x ≠ p ∧ y ≠ p ∧ L = f x y) →
    ∃ a b c d : V, a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ f a b = f c d

def H2 : Prop :=
  ∀ (V : Type) [MetricSpace V] [Fintype V],
    (lines V).ncard + 1 = Fintype.card V →
    5 ≤ {p : V | ({p} : Set V)ᶜ ∉ lines V}.ncard →
    (∀ p : V, ({p} : Set V)ᶜ ∉ lines V →
      ∀ L ∈ lines V, ∃ x y : V, x ≠ y ∧ x ≠ p ∧ y ≠ p ∧ L = line x y) →
    ∀ a b c d : V, a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    line a b = line c d →
    (let x := dist a b + dist c d
     let y := dist a c + dist b d
     let z := dist a d + dist b c
     x ≤ max y z ∧ y ≤ max x z ∧ z ≤ max x y) →
    ∃ x y : V, x ≠ y ∧ line x y = univ

def H3 : Prop :=
  ∀ (V : Type) [MetricSpace V] [Fintype V],
    (lines V).ncard + 1 = Fintype.card V →
    5 ≤ {p : V | ({p} : Set V)ᶜ ∉ lines V}.ncard →
    (∀ p : V, ({p} : Set V)ᶜ ∉ lines V →
      ∀ L ∈ lines V, ∃ x y : V, x ≠ y ∧ x ≠ p ∧ y ≠ p ∧ L = line x y) →
    ∀ a b c d : V, a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    line a b = line c d →
    (dist a b = dist c d ∧ dist a c = dist b d ∧ dist a d = dist b c ∧
      (dist a b = dist a c + dist a d ∨ dist a c = dist a b + dist a d ∨
        dist a d = dist a b + dist a c)) →
    ∃ x y : V, x ≠ y ∧ line x y = univ

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1812_06288_R2.H3 := by
  intro h₁ h₂ h₃ V instM instF hcount hgood hbij
  have flip : ∀ {x y z : V}, z ∈ line x y → z ∈ line y x := by
    intro x y z h
    exact (turn_line (turn_line (turn_line h).1).2).2
  have symmLine : ∀ x y : V, line x y = line y x := by
    intro x y
    exact Set.ext (fun z => ⟨fun h => flip h, fun h => flip h⟩)
  have hav : ∀ p : V, ({p} : Set V)ᶜ ∉ lines V →
      ∀ L ∈ lines V, ∃ x y : V, x ≠ y ∧ x ≠ p ∧ y ≠ p ∧ L = line x y :=
    fun p hp L hL => avoid_point p (hbij p hp) L hL
  obtain ⟨a,b,c,d,hab,hcd,hac,had,hbc,hbd,heq⟩ :=
    h₁ V (lines V) (fun x y => line x y) {p : V | ({p} : Set V)ᶜ ∉ lines V}
      hcount hgood symmLine (fun x y h => ⟨x,y,h,rfl⟩) hav
  have hc : c ∈ line a b := by
    rw [heq]
    exact Or.inl (by simp)
  have hd : d ∈ line a b := by
    rw [heq]
    exact Or.inr (Or.inr (by simp))
  have ha : a ∈ line c d := by
    rw [← heq]
    exact Or.inl (by simp)
  have hb : b ∈ line c d := by
    rw [← heq]
    exact Or.inr (Or.inr (by simp))
  have cyc := h₃ V hcount hgood hav a b c d hab hcd hac had hbc hbd heq
  by_cases hx : max (dist a c + dist b d) (dist a d + dist b c) < dist a b + dist c d
  · obtain ⟨h, k⟩ := max_lt_iff.mp hx
    obtain ⟨h1,h2,h3,h4⟩ := weighted_cycle a b c d hc hd ha hb h k
    exact cyc ⟨h1,h2,h3,Or.inl h4⟩
  by_cases hy : max (dist a b + dist c d) (dist a d + dist b c) < dist a c + dist b d
  · obtain ⟨h,k⟩ := max_lt_iff.mp hy
    obtain ⟨h1,h2,h3,h4⟩ := weighted_cycle a c b d
      (turn_line hc).1 (flip (turn_line ha).1) (turn_line hd).2 (flip (turn_line hb).2)
      h (by simpa only [dist_comm c b] using k)
    rw [dist_comm c b] at h3
    exact cyc ⟨h2,h1,h3,Or.inr (Or.inl h4)⟩
  by_cases hz : max (dist a b + dist c d) (dist a c + dist b d) < dist a d + dist b c
  · obtain ⟨h,k⟩ := max_lt_iff.mp hz
    obtain ⟨h1,h2,h3,h4⟩ := weighted_cycle a d b c
      (turn_line hd).1 (flip (turn_line ha).2) (turn_line hc).2 (flip (turn_line hb).1)
      (by simpa only [dist_comm d c] using h) (by simpa only [dist_comm d b] using k)
    rw [dist_comm d c] at h2
    rw [dist_comm d b] at h3
    exact cyc ⟨h2,h3,h1,Or.inr (Or.inr h4)⟩
  exact h₂ V hcount hgood hav a b c d hab hcd hac had hbc hbd heq
    ⟨le_of_not_gt hx,le_of_not_gt hy,le_of_not_gt hz⟩

end OMA.R_arxiv_1812_06288_R2_H3_R1

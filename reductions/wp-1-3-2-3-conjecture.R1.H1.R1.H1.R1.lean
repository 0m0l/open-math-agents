import OMAReductions.R_wp_1_3_2_3_conjecture_R1_H1_R1

namespace OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1

def H1 : Prop := ∀ (P : Type) [PartialOrder P] [Fintype P],
    (¬ ∀ x y : P, x ≤ y ∨ y ≤ x) →
    (¬ ∃ L : Set P, L.Nonempty ∧ (∃ y, y ∉ L) ∧
      ∀ x ∈ L, ∀ y ∉ L, x < y) →
    (∀ (e : P ≃o P) (x : P), e x = x) →
    (∃ s : Finset P, (s : Set P).Pairwise (fun a b => ¬ a ≤ b) ∧ s.card = 3 ∧
      ∀ t : Finset P, (t : Set P).Pairwise (fun a b => ¬ a ≤ b) → t.card ≤ 3) →
    (∀ x : P, ({y : P | ¬ x ≤ y ∧ ¬ y ≤ x} : Set P).ncard ≤ 6) →
    (let veryGood (r : P → P → Prop) := ∃ x y : P, x ≠ y ∧ (∀ k, r k x ↔ r k y) ∧
      ∀ p ∈ [(x,y),(y,x)], ∀ a b, r p.1 a → ¬ r p.2 a → r p.1 b → ¬ r p.2 b →
        r a b ∨ a = b ∨ r b a
     ¬ veryGood (· < ·) ∧ ¬ veryGood (· > ·)) →
    (let count (extra : List (P × P)) :=
      Nat.card {σ : P ≃ Fin (Fintype.card P) //
        (∀ a b : P, a < b → σ a < σ b) ∧ ∀ c ∈ extra, σ c.1 < σ c.2}
     ¬ (∃ x y u v : P, x ≠ y ∧ u ≠ v ∧
      ∀ p ∈ [(x, y), (y, x)], ∀ q ∈ [(u, v), (v, u)],
        count [p] + count [p, q] ≤ count [])) →
    ({x : P | ∀ z : P, ¬ z < x} : Set P).ncard = 3 →
    let ext : Finset (P ≃ Fin (Fintype.card P)) := by
      classical
      exact Finset.univ.filter (fun rank => StrictMono rank)
    ∃ x y : P, x ≠ y ∧
      let p := ((ext.filter (fun r => r x < r y)).card : ℚ) / ext.card
      1 / 3 ≤ p ∧ p ≤ 2 / 3

def H2 : Prop := ∀ (P : Type) [PartialOrder P] [Fintype P],
    (¬ ∀ x y : P, x ≤ y ∨ y ≤ x) →
    (¬ ∃ L : Set P, L.Nonempty ∧ (∃ y, y ∉ L) ∧
      ∀ x ∈ L, ∀ y ∉ L, x < y) →
    (∀ (e : P ≃o P) (x : P), e x = x) →
    (∃ s : Finset P, (s : Set P).Pairwise (fun a b => ¬ a ≤ b) ∧ s.card = 3 ∧
      ∀ t : Finset P, (t : Set P).Pairwise (fun a b => ¬ a ≤ b) → t.card ≤ 3) →
    (∀ x : P, ({y : P | ¬ x ≤ y ∧ ¬ y ≤ x} : Set P).ncard ≤ 6) →
    (let veryGood (r : P → P → Prop) := ∃ x y : P, x ≠ y ∧ (∀ k, r k x ↔ r k y) ∧
      ∀ p ∈ [(x,y),(y,x)], ∀ a b, r p.1 a → ¬ r p.2 a → r p.1 b → ¬ r p.2 b →
        r a b ∨ a = b ∨ r b a
     ¬ veryGood (· < ·) ∧ ¬ veryGood (· > ·)) →
    (let count (extra : List (P × P)) :=
      Nat.card {σ : P ≃ Fin (Fintype.card P) //
        (∀ a b : P, a < b → σ a < σ b) ∧ ∀ c ∈ extra, σ c.1 < σ c.2}
     ¬ (∃ x y u v : P, x ≠ y ∧ u ≠ v ∧
      ∀ p ∈ [(x, y), (y, x)], ∀ q ∈ [(u, v), (v, u)],
        count [p] + count [p, q] ≤ count [])) →
    (let M0 : Set P := {x : P | ∀ z : P, ¬ z < x}
     let M1 : Set P := {y : P | y ∉ M0 ∧ ∀ z : P, z ∉ M0 → ¬ z < y}
     M0.ncard = 2 ∧ M1.ncard ≤ 2) →
    let ext : Finset (P ≃ Fin (Fintype.card P)) := by
      classical
      exact Finset.univ.filter (fun rank => StrictMono rank)
    ∃ x y : P, x ≠ y ∧
      let p := ((ext.filter (fun r => r x < r y)).card : ℚ) / ext.card
      1 / 3 ≤ p ∧ p ≤ 2 / 3

def H3 : Prop := ∀ (P : Type) [PartialOrder P] [Fintype P],
    (¬ ∀ x y : P, x ≤ y ∨ y ≤ x) →
    (¬ ∃ L : Set P, L.Nonempty ∧ (∃ y, y ∉ L) ∧
      ∀ x ∈ L, ∀ y ∉ L, x < y) →
    (∀ (e : P ≃o P) (x : P), e x = x) →
    (∃ s : Finset P, (s : Set P).Pairwise (fun a b => ¬ a ≤ b) ∧ s.card = 3 ∧
      ∀ t : Finset P, (t : Set P).Pairwise (fun a b => ¬ a ≤ b) → t.card ≤ 3) →
    (∀ x : P, ({y : P | ¬ x ≤ y ∧ ¬ y ≤ x} : Set P).ncard ≤ 6) →
    (let veryGood (r : P → P → Prop) := ∃ x y : P, x ≠ y ∧ (∀ k, r k x ↔ r k y) ∧
      ∀ p ∈ [(x,y),(y,x)], ∀ a b, r p.1 a → ¬ r p.2 a → r p.1 b → ¬ r p.2 b →
        r a b ∨ a = b ∨ r b a
     ¬ veryGood (· < ·) ∧ ¬ veryGood (· > ·)) →
    (let count (extra : List (P × P)) :=
      Nat.card {σ : P ≃ Fin (Fintype.card P) //
        (∀ a b : P, a < b → σ a < σ b) ∧ ∀ c ∈ extra, σ c.1 < σ c.2}
     ¬ (∃ x y u v : P, x ≠ y ∧ u ≠ v ∧
      ∀ p ∈ [(x, y), (y, x)], ∀ q ∈ [(u, v), (v, u)],
        count [p] + count [p, q] ≤ count [])) →
    (let M0 : Set P := {x : P | ∀ z : P, ¬ z < x}
     let M1 : Set P := {y : P | y ∉ M0 ∧ ∀ z : P, z ∉ M0 → ¬ z < y}
     M0.ncard = 2 ∧ M1.ncard = 3 ∧ ¬ (∃ y ∈ M1, ∀ x ∈ M0, x < y)) →
    let ext : Finset (P ≃ Fin (Fintype.card P)) := by
      classical
      exact Finset.univ.filter (fun rank => StrictMono rank)
    ∃ x y : P, x ≠ y ∧
      let p := ((ext.filter (fun r => r x < r y)).card : ℚ) / ext.card
      1 / 3 ≤ p ∧ p ≤ 2 / 3

def H4 : Prop := ∀ (P : Type) [PartialOrder P] [Fintype P],
    (¬ ∀ x y : P, x ≤ y ∨ y ≤ x) →
    (¬ ∃ L : Set P, L.Nonempty ∧ (∃ y, y ∉ L) ∧
      ∀ x ∈ L, ∀ y ∉ L, x < y) →
    (∀ (e : P ≃o P) (x : P), e x = x) →
    (∃ s : Finset P, (s : Set P).Pairwise (fun a b => ¬ a ≤ b) ∧ s.card = 3 ∧
      ∀ t : Finset P, (t : Set P).Pairwise (fun a b => ¬ a ≤ b) → t.card ≤ 3) →
    (∀ x : P, ({y : P | ¬ x ≤ y ∧ ¬ y ≤ x} : Set P).ncard ≤ 6) →
    (let veryGood (r : P → P → Prop) := ∃ x y : P, x ≠ y ∧ (∀ k, r k x ↔ r k y) ∧
      ∀ p ∈ [(x,y),(y,x)], ∀ a b, r p.1 a → ¬ r p.2 a → r p.1 b → ¬ r p.2 b →
        r a b ∨ a = b ∨ r b a
     ¬ veryGood (· < ·) ∧ ¬ veryGood (· > ·)) →
    (let count (extra : List (P × P)) :=
      Nat.card {σ : P ≃ Fin (Fintype.card P) //
        (∀ a b : P, a < b → σ a < σ b) ∧ ∀ c ∈ extra, σ c.1 < σ c.2}
     ¬ (∃ x y u v : P, x ≠ y ∧ u ≠ v ∧
      ∀ p ∈ [(x, y), (y, x)], ∀ q ∈ [(u, v), (v, u)],
        count [p] + count [p, q] ≤ count [])) →
    (let M0 : Set P := {x : P | ∀ z : P, ¬ z < x}
     let M1 : Set P := {y : P | y ∉ M0 ∧ ∀ z : P, z ∉ M0 → ¬ z < y}
     M0.ncard = 2 ∧ M1.ncard = 3 ∧ (∃ y ∈ M1, ∀ x ∈ M0, x < y)) →
    let ext : Finset (P ≃ Fin (Fintype.card P)) := by
      classical
      exact Finset.univ.filter (fun rank => StrictMono rank)
    ∃ x y : P, x ≠ y ∧
      let p := ((ext.filter (fun r => r x < r y)).card : ℚ) / ext.card
      1 / 3 ≤ p ∧ p ≤ 2 / 3

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1.H1 := by
  classical
  intro h1 h2 h3 h4 P _ _ nonchain indecomp rigid width3 thin noVG noGold
  obtain ⟨s3, _, hs3card, hmax3⟩ := width3
  let M0 : Set P := {x : P | ∀ z : P, ¬ z < x}
  let M1 : Set P := {y : P | y ∉ M0 ∧ ∀ z : P, z ∉ M0 → ¬ z < y}
  let s0 : Finset P := Finset.univ.filter (fun x : P => x ∈ M0)
  let s1 : Finset P := Finset.univ.filter (fun y : P => y ∈ M1)
  have hs0_set : (s0 : Set P) = M0 := by ext x; simp [s0]
  have hs1_set : (s1 : Set P) = M1 := by ext y; simp [s1]
  have hs0_ncard : M0.ncard = s0.card := by rw [← hs0_set, Set.ncard_coe_finset]
  have hs1_ncard : M1.ncard = s1.card := by rw [← hs1_set, Set.ncard_coe_finset]
  have min_below (y : P) : ∃ x ∈ M0, x ≤ y := by
    obtain ⟨x, hx, hmin⟩ := (wellFounded_lt (α := P)).has_min {z : P | z ≤ y} ⟨y, le_rfl⟩
    exact ⟨x, fun z hzx => hmin z (hzx.le.trans hx) hzx, hx⟩
  have s0_anti : (s0 : Set P).Pairwise (fun a b => ¬ a ≤ b) := by
    intro a ha b hb hab hle
    rw [hs0_set] at ha hb
    exact hb a (lt_of_le_of_ne hle hab)
  have hs0_le : s0.card ≤ 3 := hmax3 s0 s0_anti
  obtain ⟨u0, v0, huv0, hvu0⟩ : ∃ u v : P, ¬ u ≤ v ∧ ¬ v ≤ u := by
    by_contra! h
    exact nonchain (fun a b => or_iff_not_imp_left.mpr (h a b))
  have hs0_ge2 : 2 ≤ s0.card := by
    obtain ⟨x0, hx0, _⟩ := min_below u0
    have hpos : 0 < s0.card := Finset.card_pos.mpr ⟨x0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩⟩
    by_contra! hlt2
    have h1card : s0.card = 1 := by omega
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h1card
    have ha_mem : a ∈ M0 := by
      have : a ∈ s0 := by simp [ha_eq]
      exact (Finset.mem_filter.mp this).2
    have hall_ge (y : P) : a ≤ y := by
      obtain ⟨x, hxM0, hxy⟩ := min_below y
      have hxs0 : x ∈ s0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxM0⟩
      rw [ha_eq, Finset.mem_singleton] at hxs0
      exact hxs0 ▸ hxy
    have hu_ne : u0 ≠ a := fun h => huv0 (h ▸ hall_ge v0)
    apply indecomp
    refine ⟨{a}, ⟨a, rfl⟩, ⟨u0, hu_ne⟩, ?_⟩
    intro x hx y hy
    rw [Set.mem_singleton_iff] at hx hy
    subst hx
    exact lt_of_le_of_ne (hall_ge y) (Ne.symm hy)
  have hM0_cases : M0.ncard = 2 ∨ M0.ncard = 3 := by omega
  rcases hM0_cases with hM0_2 | hM0_3
  · have s1_anti : (s1 : Set P).Pairwise (fun a b => ¬ a ≤ b) := by
      intro a ha b hb hab hle
      rw [hs1_set] at ha hb
      exact hb.2 a ha.1 (lt_of_le_of_ne hle hab)
    have hs1_le : s1.card ≤ 3 := hmax3 s1 s1_anti
    have hcardP : 3 ≤ Fintype.card P := by
      have := Finset.card_le_univ s3
      omega
    have hex_not_M0 : ∃ w : P, w ∉ M0 := by
      by_contra! hall
      have hsub : (Finset.univ : Finset P) ⊆ s0 := fun w _ =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall w⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_univ] at this
      omega
    obtain ⟨w0, hw0⟩ := hex_not_M0
    obtain ⟨y0, ⟨hy0_not, _⟩, hy0_min⟩ := (wellFounded_lt (α := P)).has_min
      {z : P | z ∉ M0 ∧ z ≤ w0} ⟨w0, hw0, le_rfl⟩
    have hy0_M1 : y0 ∈ M1 := ⟨hy0_not, fun z hz_not hzy => hy0_min z ⟨hz_not, hzy.le.trans ‹_›⟩ hzy⟩
    have hs1_pos : 1 ≤ s1.card :=
      Finset.card_pos.mpr ⟨y0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0_M1⟩⟩
    have hM1_cases : M1.ncard ≤ 2 ∨ M1.ncard = 3 := by omega
    rcases hM1_cases with hM1_le2 | hM1_3
    · exact h2 P nonchain indecomp rigid ⟨s3, ‹_›, hs3card, hmax3⟩ thin noVG noGold ⟨hM0_2, hM1_le2⟩
    · by_cases hcov : ∃ y ∈ M1, ∀ x ∈ M0, x < y
      · exact h4 P nonchain indecomp rigid ⟨s3, ‹_›, hs3card, hmax3⟩ thin noVG noGold ⟨hM0_2, hM1_3, hcov⟩
      · exact h3 P nonchain indecomp rigid ⟨s3, ‹_›, hs3card, hmax3⟩ thin noVG noGold ⟨hM0_2, hM1_3, hcov⟩
  · exact h1 P nonchain indecomp rigid ⟨s3, ‹_›, hs3card, hmax3⟩ thin noVG noGold hM0_3


theorem _z0 (m k : Nat) : Nat.land (Nat.shiftRight m k) 1 = if m.testBit k then 1 else 0 := by
 apply Nat.eq_of_testBit_eq
 intro i
 change ((m >>> k) &&& 1).testBit i=_
 rw [Nat.testBit_land,Nat.testBit_shiftRight]
 cases i with
 | zero =>
   cases h:m.testBit k <;> simp [h]
 | succ i =>
   have hone : Nat.testBit 1 (i + 1) = false := by
    rw [show (1:Nat)=2 ^ 0 from rfl,Nat.testBit_two_pow]
    simp
   cases h:m.testBit k <;> simp [h,hone]
theorem _z1 {γ : Type} (l : List γ) (f g : γ → ℕ) : (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
 induction l with
 | nil =>
   simp
 | cons a l ih =>
   intro h
   simp only [List.map_cons,List.sum_cons]
   apply Nat.add_le_add
   ·exact h a (by simp)
   ·apply ih
    intro x hx
    exact h x (by simp [hx])
theorem _z2 {γ : Type} (l : List γ) (f g : γ → ℕ) : (∀ x ∈ l, f x = g x) → (l.map f).sum = (l.map g).sum := by
 induction l with
 | nil =>
   simp
 | cons a l ih =>
   intro h
   simp only [List.map_cons,List.sum_cons]
   rw [h a (by simp)]
   congr 1
   apply ih
   intro x hx
   exact h x (by simp [hx])
theorem _z3 {γ : Type} (l : List γ) (f : γ → ℕ) (k : ℕ) : (l.map (fun x => k * f x + f x)).sum = k * (l.map f).sum + (l.map f).sum := by
  induction l with
  | nil =>
      simp
  | cons a l ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [ih]
      ring
theorem _z4 {α γ : Type} (s : Finset α) (a : α → ℕ) (l : List γ) (f : γ → α → ℕ) : (∑ m ∈ s, a m * (l.map (fun x => f x m)).sum) = (l.map (fun x => ∑ m ∈ s, a m * f x m)).sum := by
  induction l with
  | nil =>
      simp
  | cons x l ih =>
      simp only [List.map_cons,List.sum_cons,Nat.mul_add,Finset.sum_add_distrib]
      rw [ih]
theorem _z5 (m k : Nat) : Nat.beq (Nat.land (Nat.shiftRight m k) 1) 1 = true ↔ m.testBit k = true := by
 rw [_z0]
 cases h:m.testBit k <;> decide
theorem _z6 (m k : Nat) : Nat.beq (Nat.land (Nat.shiftRight m k) 1) 0 = true ↔ m.testBit k = false := by
 rw [_z0]
 cases h:m.testBit k <;> decide
theorem _z7 (m k : Nat) : Nat.land m (Nat.shiftLeft 1 k) = 0 ↔ m.testBit k = false := by
 have hsh : Nat.shiftLeft 1 k = 2 ^ k := by
  simp [Nat.shiftLeft_eq]
 rw [hsh]
 constructor
 ·intro h
  have htb:=congrArg (fun x => x.testBit k) h
  change (m &&& 2 ^ k).testBit k=(0:Nat).testBit k at htb
  rw [Nat.testBit_and,Nat.testBit_two_pow] at htb
  simpa using htb
 ·intro hk
  apply Nat.eq_of_testBit_eq
  intro i
  change (m &&& 2 ^ k).testBit i=(0:Nat).testBit i
  rw [Nat.testBit_and,Nat.testBit_two_pow]
  by_cases hki:k=i
  ·subst i
   simp [hk]
  ·simp [hki]
theorem _z8 (D z : Nat) (hz : D.testBit z = true) : Nat.xor D (Nat.shiftLeft 1 z) < D := by
 have hsh : Nat.shiftLeft 1 z = 2 ^ z := by
  simp [Nat.shiftLeft_eq]
 rw [hsh]
 apply Nat.lt_of_testBit z
 ·change (D ^^^ 2 ^ z).testBit z=false
  rw [Nat.testBit_xor,Nat.testBit_two_pow]
  simp [hz]
 ·exact hz
 ·intro j hj
  change (D ^^^ 2 ^ z).testBit j=D.testBit j
  rw [Nat.testBit_xor,Nat.testBit_two_pow]
  have hne:z ≠ j:=Nat.ne_of_lt hj
  simp [hne]
theorem _z9 (m k : Nat) : Nat.beq (Nat.land (Nat.shiftRight m k) 1) 1 = m.testBit k := by
 rw [_z0]
 cases h:m.testBit k <;> rfl
theorem _z10 (ps : List (Nat × Nat)) : ps.Pairwise (fun p q => p.1 < q.1) → (ps.Pairwise (fun p q => q.2.testBit p.1 = true ∨ p.2.testBit q.1 = true) ↔ ∀ p ∈ ps, ∀ q ∈ ps, p.1 ≠ q.1 → q.2.testBit p.1 = true ∨ p.2.testBit q.1 = true) := by
  induction ps with
  | nil =>
      simp
  | cons a xs ih =>
      intro hs
      have hs' := List.pairwise_cons.mp hs
      rw [List.pairwise_cons]
      constructor
      · rintro ⟨ha,hxs⟩ p hp q hq hne
        simp only [List.mem_cons] at hp hq
        rcases hp with rfl | hp
        · rcases hq with rfl | hq
          · exact (hne rfl).elim
          · exact ha q hq
        · rcases hq with rfl | hq
          · exact (ha p hp).symm
          · exact (ih hs'.2).mp hxs p hp q hq hne
      · intro h
        constructor
        · intro q hq
          apply h a (by simp) q (by simp [hq])
          exact Nat.ne_of_lt (hs'.1 q hq)
        · apply (ih hs'.2).mpr
          intro p hp q hq hne
          exact h p (by simp [hp]) q (by simp [hq]) hne
theorem _z11 (p : Prop) [Decidable p] (xs ys : List Nat) : (if p then xs else ys).length = if p then xs.length else ys.length := by
 split <;> rfl
theorem _z12 (a b : Nat) : Nat.land a b = b ↔ ∀ u, b.testBit u = true → a.testBit u = true := by
 constructor
 ·intro h u hu
  have h' := congrArg (fun n:Nat => n.testBit u) h
  simpa [Nat.testBit_and,hu] using h'
 ·intro h
  apply Nat.eq_of_testBit_eq
  intro u
  cases ha:a.testBit u <;> cases hb:b.testBit u <;>
   simp_all [Nat.testBit_and]
theorem _z13 (m i : Nat) : (Nat.shiftRight m 1).testBit i = m.testBit (i + 1) := by
 change (m >>> 1).testBit i=m.testBit (i+1)
 rw [Nat.testBit_shiftRight,Nat.add_comm]
theorem _z14 (i j : Nat) : (Nat.shiftLeft 1 i).testBit j = decide (j = i) := by
 have hpow : Nat.shiftLeft 1 i = 2 ^ i := by
  simp [Nat.shiftLeft_eq]
 rw [hpow,Nat.testBit_two_pow]
 by_cases h:i=j
 ·subst h
  simp
 ·have h' : j ≠ i:=Ne.symm h
  simp [h,h']
theorem _z15 (x y : Nat) : Nat.beq x y = true ↔ x = y := by
 simp
theorem _z16 (x y : Nat) (h : x ≠ y) : Nat.beq x y = false := by
 cases he:Nat.beq x y with
 | false => rfl
 | true => exact False.elim (h ((_z15 x y).mp he))
theorem _z17 (a b : Nat) : Nat.beq a b = true ↔ a = b := by
 simp
theorem _z18 (a : Nat) : Nat.beq a 0 = false ↔ a ≠ 0 := by
 have h:Nat.beq a 0=true ↔ a=0:=_z17 a 0
 cases hb:Nat.beq a 0 <;> simp_all
theorem _z19
    (Q:Type) [PartialOrder Q] [Fintype Q] [DecidableEq Q]
    [DecidableRel (α := Q) (· ≤ ·)] [DecidableRel (α := Q) (· < ·)]
    (_g1:∀ t:Finset Q,
      (t:Set Q).Pairwise (fun a b => ¬ a ≤ b) → t.card≤3)
    (D:Finset Q) (hD_ne:D.Nonempty)
    (hD_down:∀ x ∈ D, ∀ y:Q,y ≤ x → y ∈ D) :
    let M : Finset Q := D.filter (fun a => ∀ b ∈ D, ¬ a < b)
    (M:Set Q).Pairwise (fun a b => ¬ a ≤ b) ∧
      (1 ≤ M.card∧M.card≤3) ∧
      D = M.biUnion (fun a => Finset.univ.filter (fun x => x ≤ a)) := by
  classical
  let M : Finset Q := D.filter (fun a => ∀ b ∈ D, ¬ a < b)
  change (M:Set Q).Pairwise (fun a b => ¬ a ≤ b) ∧
    (1 ≤ M.card∧M.card≤3) ∧
    D=M.biUnion (fun a => Finset.univ.filter (fun x => x ≤ a))
  have hgen : ∀ x : Q, x ∈ D → ∃ a ∈ M, x ≤ a := by
    intro x
    induction x using (wellFounded_gt (α := Q)).induction with
    | h x ih =>
      intro hx
      by_cases h:∃ b ∈ D,x < b
      · obtain ⟨b,hb,hxb⟩:=h
        obtain ⟨a,ha,hba⟩:=ih b hxb hb
        exact ⟨a,ha,le_trans (le_of_lt hxb) hba⟩
      · refine ⟨x,Finset.mem_filter.mpr ⟨hx, ?_⟩,le_rfl⟩
        intro b hb hxb
        exact h ⟨b,hb,hxb⟩
  have _fh : (M : Set Q).Pairwise (fun a b => ¬ a ≤ b) := by
    intro a ha b hb hab hle
    have hamax:=(Finset.mem_filter.mp ha).2
    have hbD:=(Finset.mem_filter.mp hb).1
    exact hamax b hbD (lt_of_le_of_ne hle hab)
  have hMne : M.Nonempty := by
    obtain ⟨x,hx⟩:=hD_ne
    obtain ⟨a,ha,_⟩:=hgen x hx
    exact ⟨a,ha⟩
  refine ⟨_fh,⟨Finset.card_pos.mpr hMne,_g1 M _fh⟩, ?_⟩
  ext x
  simp only [Finset.mem_biUnion,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro hx
    obtain ⟨a,ha,hxa⟩:=hgen x hx
    exact ⟨a,ha,hxa⟩
  · rintro ⟨a,ha,hxa⟩
    exact hD_down a (Finset.mem_filter.mp ha).1 x hxa
theorem _z20 (P:Type) [PartialOrder P] [Fintype P]
    (rigid:∀ (e:P ≃o P) (x:P),e x=x)
    (_f4:∃ s:Finset P,(s:Set P).Pairwise (fun a b => ¬ a ≤ b)∧s.card=3 ∧
      ∀ t:Finset P,(t:Set P).Pairwise (fun a b => ¬ a ≤ b) → t.card≤3)
    (_eZ:¬ (∃ x y:P,x ≠ y∧(∀ k:P,k < x ↔ k < y) ∧
      ∀ p ∈ [(x,y),(y,x)], ∀ a b:P,p.1 < a → ¬ p.2 < a → p.1 < b → ¬ p.2 < b →
        a < b∨a=b∨b < a))
    (hM0:({x:P | ∀ z:P, ¬ z < x}:Set P).ncard=2) :
    let M0 : Set P := {x : P | ∀ z : P, ¬ z < x}
    let M1 : Set P := {y : P | y ∉ M0 ∧ ∀ z : P, z ∉ M0 → ¬ z < y}
    ∃ w : P, w ∉ M0 ∧ w ∉ M1 := by
  classical
  intro M0 M1
  by_contra h
  have cover : ∀ w : P, w ∈ M0 ∨ w ∈ M1 := by
    intro w
    by_contra hw
    exact h ⟨w,fun h0 => hw (Or.inl h0),fun h1 => hw (Or.inr h1)⟩
  have hM1_below : ∀ y ∈ M1, ∀ k : P, k < y → k ∈ M0 := by
    intro y hy k hky
    by_contra hk
    exact hy.2 k hk hky
  have hM1_max : ∀ y ∈ M1, ∀ w : P, ¬ y < w := by
    intro y hy w hyw
    rcases cover w with hw | hw
    · exact hw y hyw
    · exact hw.2 y hy.1 hyw
  have _f5 : ∀ y ∈ M1, ∃ k ∈ M0, k < y := by
    intro y hy
    have hn:¬ ∀ z:P, ¬ z < y:=hy.1
    push_neg at hn
    rcases hn with ⟨k,hk⟩
    exact ⟨k,hM1_below y hy k hk,hk⟩
  have hM1_inj:∀ x ∈ M1, ∀ y ∈ M1,
      (∀ k : P, k < x ↔ k < y) → x = y := by
    intro x hx y hy hpred
    by_contra hne
    apply _eZ
    refine ⟨x,y,hne,hpred, ?_⟩
    intro p hp a b ha _ _ _
    have hp' : p = (x, y) ∨ p = (y, x) := by
      simpa using hp
    rcases hp' with rfl | rfl
    · exact (hM1_max x hx a ha).elim
    · exact (hM1_max y hy a ha).elim
  have hM0' : M0.ncard=2:=hM0
  obtain ⟨a0,a1,hne01,hM0_eq⟩:=Set.ncard_eq_two.mp hM0'
  have ha0 : a0 ∈ M0 := by
    rw [hM0_eq]
    simp
  have ha1 : a1 ∈ M0 := by
    rw [hM0_eq]
    simp
  have ha01 : ¬ a0 ≤ a1 := by
    intro hle
    exact ha1 a0 (lt_of_le_of_ne hle hne01)
  have ha10 : ¬ a1 ≤ a0 := by
    intro hle
    exact ha0 a1 (lt_of_le_of_ne hle hne01.symm)
  have hM1_some:∀ (b0 b1:P),M0={b0,b1} →
      ∀ y ∈ M1, b0 < y ∨ b1 < y := by
    intro b0 b1 hb y hy
    obtain ⟨k,hk,hky⟩:=_f5 y hy
    rw [hb] at hk
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hk
    rcases hk with rfl | rfl
    · exact Or.inl hky
    · exact Or.inr hky
  have hM1_ext:∀ (b0 b1:P),M0={b0,b1} →
      ∀ x ∈ M1, ∀ y ∈ M1,
        (b0 < x ↔ b0 < y) → (b1 < x ↔ b1 < y) → x = y := by
    intro b0 b1 hb x hx y hy h0 h1
    apply hM1_inj x hx y hy
    intro k
    constructor
    · intro hk
      have hm:=hM1_below x hx k hk
      rw [hb] at hm
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm
      rcases hm with rfl | rfl
      · exact h0.mp hk
      · exact h1.mp hk
    · intro hk
      have hm:=hM1_below y hy k hk
      rw [hb] at hm
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm
      rcases hm with rfl | rfl
      · exact h0.mpr hk
      · exact h1.mpr hk
  have no_three_antichain_of_missing :
      ∀ (b0 b1:P),M0={b0,b1} →
        (¬ ∃ y ∈ M1, ¬ b0 < y ∧ b1 < y) → False := by
    intro b0 b1 hb hmiss
    let C0 : Set P := {w | w = b0 ∨ (w ∈ M1 ∧ b0 < w ∧ ¬ b1 < w)}
    let C1 : Set P := {w | w = b1 ∨ (w ∈ M1 ∧ b0 < w ∧ b1 < w)}
    have chain0 : ∀ x ∈ C0, ∀ y ∈ C0, x ≤ y ∨ y ≤ x := by
      intro x hx y hy
      change x=b0∨(x ∈ M1∧b0 < x ∧ ¬ b1 < x) at hx
      change y=b0∨(y ∈ M1∧b0 < y ∧ ¬ b1 < y) at hy
      rcases hx with rfl | ⟨hx,hx0,hx1⟩
      · rcases hy with rfl | ⟨hy,hy0,hy1⟩
        · exact Or.inl (le_refl _)
        · exact Or.inl (le_of_lt hy0)
      · rcases hy with rfl | ⟨hy,hy0,hy1⟩
        · exact Or.inr (le_of_lt hx0)
        · have heq:x=y :=
            hM1_ext b0 b1 hb x hx y hy
              (by simp [hx0, hy0]) (by simp [hx1, hy1])
          subst y
          exact Or.inl (le_refl _)
    have chain1 : ∀ x ∈ C1, ∀ y ∈ C1, x ≤ y ∨ y ≤ x := by
      intro x hx y hy
      change x=b1∨(x ∈ M1∧b0 < x∧b1 < x) at hx
      change y=b1∨(y ∈ M1∧b0 < y∧b1 < y) at hy
      rcases hx with rfl | ⟨hx,hx0,hx1⟩
      · rcases hy with rfl | ⟨hy,hy0,hy1⟩
        · exact Or.inl (le_refl _)
        · exact Or.inl (le_of_lt hy1)
      · rcases hy with rfl | ⟨hy,hy0,hy1⟩
        · exact Or.inr (le_of_lt hx1)
        · have heq:x=y :=
            hM1_ext b0 b1 hb x hx y hy
              (by simp [hx0, hy0]) (by simp [hx1, hy1])
          subst y
          exact Or.inl (le_refl _)
    have chain_cover : ∀ w : P, w ∈ C0 ∨ w ∈ C1 := by
      intro w
      rcases cover w with hw | hw
      · rw [hb] at hw
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
        rcases hw with hw0 | hw1
        · exact Or.inl (show w ∈ C0 from Or.inl hw0)
        · exact Or.inr (show w ∈ C1 from Or.inl hw1)
      · have hany:b0 < w∨b1 < w:=hM1_some b0 b1 hb w hw
        have hw0 : b0 < w := by
          by_contra hn
          exact hmiss ⟨w,hw,hn,hany.resolve_left hn⟩
        by_cases hw1:b1 < w
        · exact Or.inr (show w ∈ C1 from Or.inr ⟨hw,hw0,hw1⟩)
        · exact Or.inl (show w ∈ C0 from Or.inr ⟨hw,hw0,hw1⟩)
    obtain ⟨s,hs_anti,hs_card,hs_max⟩:=_f4
    let f : ↥s → Bool := fun x => decide ((x : P) ∈ C0)
    have hf : Function.Injective f := by
      intro x y heq
      by_contra hxy
      have _f8 : (x : P) ≠ (y : P) := by
        intro hv
        exact hxy (Subtype.ext hv)
      have hnotxy:¬ (x:P)≤(y:P) :=
        hs_anti x.property y.property _f8
      have hnotyx:¬ (y:P)≤(x:P) :=
        hs_anti y.property x.property _f8.symm
      by_cases hx:(x:P) ∈ C0
      · have hy : (y : P) ∈ C0 := by
          by_contra hy
          simp [f,hx,hy] at heq
        rcases chain0 x hx y hy with hxy' | hyx'
        · exact hnotxy hxy'
        · exact hnotyx hyx'
      · have hy : (y : P) ∉ C0 := by
          intro hy
          simp [f,hx,hy] at heq
        have hx1:(x:P) ∈ C1:=(chain_cover x).resolve_left hx
        have hy1:(y:P) ∈ C1:=(chain_cover y).resolve_left hy
        rcases chain1 x hx1 y hy1 with hxy' | hyx'
        · exact hnotxy hxy'
        · exact hnotyx hyx'
    have _ez:Fintype.card ↥s ≤ Fintype.card Bool :=
      Fintype.card_le_of_injective f hf
    simp [hs_card] at _ez
  by_cases hboth :
      (∃ y0 ∈ M1,a0 < y0 ∧ ¬ a1 < y0) ∧
      (∃ y1 ∈ M1, ¬ a0 < y1∧a1 < y1)
  · obtain ⟨⟨y0,hy0,hy00,hy01⟩,⟨y1,hy1,hy10,hy11⟩⟩:=hboth
    have hy0a0 : y0 ≠ a0 := by
      intro heq
      exact hy0.1 (heq ▸ ha0)
    have hy0a1 : y0 ≠ a1 := by
      intro heq
      exact hy0.1 (heq ▸ ha1)
    have hy1a0 : y1 ≠ a0 := by
      intro heq
      exact hy1.1 (heq ▸ ha0)
    have hy1a1 : y1 ≠ a1 := by
      intro heq
      exact hy1.1 (heq ▸ ha1)
    have hy01ne : y0 ≠ y1 := by
      intro heq
      exact hy10 (heq ▸ hy00)
    let eFun : P ≃ P := (Equiv.swap a0 a1).trans (Equiv.swap y0 y1)
    have e0 : eFun a0 = a1 := by
      simp [eFun,Equiv.trans_apply,Equiv.swap_apply_def,
        hne01,hne01.symm,hy0a1,hy0a1.symm,hy1a1,hy1a1.symm]
    have e1 : eFun a1 = a0 := by
      simp [eFun,Equiv.trans_apply,Equiv.swap_apply_def,
        hne01,hne01.symm,hy0a0,hy0a0.symm,hy1a0,hy1a0.symm]
    have ey0 : eFun y0 = y1 := by
      simp [eFun,Equiv.trans_apply,Equiv.swap_apply_def,
        hy0a0,hy0a0.symm,hy0a1,hy0a1.symm,hy01ne,hy01ne.symm]
    have ey1 : eFun y1 = y0 := by
      simp [eFun,Equiv.trans_apply,Equiv.swap_apply_def,
        hy1a0,hy1a0.symm,hy1a1,hy1a1.symm,hy01ne,hy01ne.symm]
    have eother:∀ u:P,u ≠ a0 → u ≠ a1 → u ≠ y0 → u ≠ y1 →
        eFun u = u := by
      intro u hu0 hu1 huv0 huv1
      simp [eFun,Equiv.trans_apply,Equiv.swap_apply_def,
        hu0,hu0.symm,hu1,hu1.symm,huv0,huv0.symm,huv1,huv1.symm]
    have h_inv : ∀ u : P, eFun (eFun u) = u := by
      intro u
      by_cases hu0:u=a0
      · subst u
        simp only [e0,e1]
      · by_cases hu1:u=a1
        · subst u
          simp only [e1,e0]
        · by_cases huv0:u=y0
          · subst u
            simp only [ey0,ey1]
          · by_cases huv1:u=y1
            · subst u
              simp only [ey1,ey0]
            · simp only [eother u hu0 hu1 huv0 huv1]
    have hboth_below:∀ v ∈ M1,v ≠ y0 → v ≠ y1 →
        a0 < v ∧ a1 < v := by
      intro v hv hv0 hv1
      have hany:=hM1_some a0 a1 hM0_eq v hv
      have hv_a0 : a0 < v := by
        by_contra hn
        have hp:a1 < v:=hany.resolve_left hn
        have heq:v=y1 :=
          hM1_ext a0 a1 hM0_eq v hv y1 hy1
            (by simp [hn, hy10]) (by simp [hp, hy11])
        exact hv1 heq
      have hv_a1 : a1 < v := by
        by_contra hn
        have heq:v=y0 :=
          hM1_ext a0 a1 hM0_eq v hv y0 hy0
            (by simp [hv_a0, hy00]) (by simp [hn, hy01])
        exact hv0 heq
      exact ⟨hv_a0,hv_a1⟩
    have h_mono : ∀ u v : P, u ≤ v → eFun u ≤ eFun v := by
      intro u v huv
      by_cases heq:u=v
      · subst v
        exact le_refl _
      · have huvlt:u < v:=lt_of_le_of_ne huv heq
        have hu : u ∈ M0 := by
          rcases cover u with hu | hu
          · exact hu
          · exact (hM1_max u hu v huvlt).elim
        have hv : v ∈ M1 := by
          rcases cover v with hv | hv
          · exact (hv u huvlt).elim
          · exact hv
        have hu' : u = a0 ∨ u = a1 := by
          rw [hM0_eq] at hu
          simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hu
        rcases hu' with hu0 | hu1
        · subst u
          by_cases hv0:v=y0
          · subst v
            simpa only [e0,ey0] using le_of_lt hy11
          · by_cases hv1:v=y1
            · subst v
              exact (hy10 huvlt).elim
            · have hvb:=hboth_below v hv hv0 hv1
              have hva0 : v ≠ a0 := by
                intro he
                exact hv.1 (he ▸ ha0)
              have hva1 : v ≠ a1 := by
                intro he
                exact hv.1 (he ▸ ha1)
              rw [e0,eother v hva0 hva1 hv0 hv1]
              exact le_of_lt hvb.2
        · subst u
          by_cases hv0:v=y0
          · subst v
            exact (hy01 huvlt).elim
          · by_cases hv1:v=y1
            · subst v
              simpa only [e1,ey1] using le_of_lt hy00
            · have hvb:=hboth_below v hv hv0 hv1
              have hva0 : v ≠ a0 := by
                intro he
                exact hv.1 (he ▸ ha0)
              have hva1 : v ≠ a1 := by
                intro he
                exact hv.1 (he ▸ ha1)
              rw [e1,eother v hva0 hva1 hv0 hv1]
              exact le_of_lt hvb.1
    let e : P ≃o P :=
      { eFun with
        map_rel_iff' := by
          intro u v
          constructor
          · intro huv
            have hh:=h_mono (eFun u) (eFun v) huv
            simpa only [h_inv] using hh
          · exact h_mono u v }
    have hr:=rigid e a0
    change eFun a0=a0 at hr
    rw [e0] at hr
    exact hne01 hr.symm
  · have hmissing :
        (¬ ∃ y ∈ M1,a0 < y ∧ ¬ a1 < y) ∨
        (¬ ∃ y ∈ M1, ¬ a0 < y ∧ a1 < y) := by
      by_cases _e4:∃ y ∈ M1,a0 < y ∧ ¬ a1 < y
      · exact Or.inr (fun hsecond => hboth ⟨_e4,hsecond⟩)
      · exact Or.inl _e4
    rcases hmissing with _e4 | hsecond
    · have hM0_swap : M0 = {a1, a0} := by
        rw [hM0_eq]
        ext x
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
        exact or_comm
      apply no_three_antichain_of_missing a1 a0 hM0_swap
      intro hex
      apply _e4
      obtain ⟨y,hy,hn,hp⟩:=hex
      exact ⟨y,hy,hp,hn⟩
    · exact no_three_antichain_of_missing a0 a1 hM0_eq hsecond
theorem _z21 {α : Type*} (p q : α → Prop) : Nat.card {x // p x ∧ q x} = Nat.card {x : {x // p x} // q x.1} := by
  let e : {x // p x ∧ q x} ≃ {x : {x // p x} // q x.1} :=
    { toFun:=fun x => ⟨⟨x.1,x.2.1⟩,x.2.2⟩
      invFun:=fun x => ⟨x.1.1,x.1.2,x.2⟩
      left_inv := by
        intro x
        apply Subtype.ext
        rfl
      right_inv := by
        intro x
        apply Subtype.ext
        apply Subtype.ext
        rfl }
  exact Nat.card_congr e
theorem _z22 {P:Type} [Fintype P] (S H:Set P) :
  S.ncard =
   ({a:P | a ∈ H∧a ∈ S}:Set P).ncard +
   ({a : P | a ∉ H ∧ a ∈ S} : Set P).ncard := by
 classical
 let A : Set P := {a | a ∈ H ∧ a ∈ S}
 let B : Set P := {a | a ∉ H ∧ a ∈ S}
 have hd : Disjoint A.toFinset B.toFinset := by
  rw [Finset.disjoint_left]
  intro a ha hb
  have ha' : a ∈ A:=Set.mem_toFinset.mp ha
  have hb' : a ∈ B:=Set.mem_toFinset.mp hb
  exact hb'.1 ha'.1
 have hu : A.toFinset ∪ B.toFinset = S.toFinset := by
  ext a
  simp only [Finset.mem_union,Set.mem_toFinset,A,B,Set.mem_setOf_eq]
  by_cases h:a ∈ H <;> simp [h]
 have hc:=Finset.card_union_of_disjoint hd
 rw [hu] at hc
 simpa only [← Set.ncard_coe_finset,Set.coe_toFinset,A,B] using hc
theorem _z23 {P : Type} [Fintype P] (A B S : Set P) (hA : A ⊆ S) (hB : B ⊆ S) (hd : ∀ x, x ∈ A → x ∈ B → False) : A.ncard + B.ncard ≤ S.ncard := by
 classical
 have hdis : Disjoint A.toFinset B.toFinset := by
  rw [Finset.disjoint_left]
  intro x hx hy
  exact hd x (by simpa using hx) (by simpa using hy)
 have _dU : A.toFinset ∪ B.toFinset ⊆ S.toFinset := by
  intro x hx
  simp only [Finset.mem_union,Set.mem_toFinset] at hx ⊢
  rcases hx with hx | hx
  ·exact hA hx
  ·exact hB hx
 have hc:=Finset.card_le_card _dU
 rw [Finset.card_union_of_disjoint hdis] at hc
 simpa only [← Set.ncard_coe_finset,Set.coe_toFinset] using hc
theorem _z24 {P : Type} [Fintype P] (S : Set P) {x : P} (hx : x ∈ S) : 0 < S.ncard := by
 classical
 have h : 0 < S.toFinset.card := Finset.card_pos.mpr ⟨x, by simpa using hx⟩
 simpa only [← Set.ncard_coe_finset,Set.coe_toFinset] using h
theorem _z25 (P:Type) [PartialOrder P] [Fintype P]
  (_d8:∀ w:P,({z:P | ¬ w ≤ z ∧ ¬ z ≤ w}:Set P).ncard≤6)
  (H:Set P) (v:P) :
  let E := ({z : P | z ∉ H ∧ ¬ v ≤ z ∧ ¬ z ≤ v} : Set P)
  let I := ({z : P | z ∈ H ∧ ¬ v ≤ z ∧ ¬ z ≤ v} : Set P)
  E.ncard + I.ncard ≤ 6 := by
 dsimp
 have h:=_z23
  ({z:P | z ∉ H ∧ ¬ v ≤ z ∧ ¬ z ≤ v}:Set P)
  ({z:P | z ∈ H ∧ ¬ v ≤ z ∧ ¬ z ≤ v}:Set P)
  ({z:P | ¬ v ≤ z ∧ ¬ z ≤ v}:Set P)
  (by intro z hz; exact ⟨hz.2.1, hz.2.2⟩)
  (by intro z hz; exact ⟨hz.2.1, hz.2.2⟩)
  (by intro z hz hz'; exact hz.1 hz'.1)
 exact le_trans h (_d8 v)
theorem _z26 (P:Type) [PartialOrder P] [Fintype P]
  (_d8:∀ w:P,({z:P | ¬ w ≤ z ∧ ¬ z ≤ w}:Set P).ncard≤6)
  (H:Set P) (hdown:∀ w ∈ H, ∀ z:P,z ≤ w → z ∈ H)
  (u v:P) (hv:v ∈ H) :
  let D := ({a : P | a < v ∧ ¬ a < u} : Set P)
  let U := ({a : P | u < a ∧ ¬ v < a} : Set P)
  let DH := ({a : P | a ∈ H ∧ a < v ∧ ¬ a < u} : Set P)
  let UH := ({a : P | a ∈ H ∧ u < a ∧ ¬ v < a} : Set P)
  let I := ({z : P | z ∈ H ∧ ¬ v ≤ z ∧ ¬ z ≤ v} : Set P)
  D.ncard+U.ncard ≤ DH.ncard+UH.ncard+(6 - I.ncard) ∧
   (∀ a : P, u < a → ¬ v < a → a ∉ H → I.ncard + 1 ≤ 6) := by
 classical
 dsimp
 let D : Set P := {a | a < v ∧ ¬ a < u}
 let U : Set P := {a | u < a ∧ ¬ v < a}
 let DH : Set P := {a | a ∈ H ∧ a < v ∧ ¬ a < u}
 let UH : Set P := {a | a ∈ H ∧ u < a ∧ ¬ v < a}
 let E : Set P := {a | a ∉ H ∧ u < a ∧ ¬ v < a}
 let I : Set P := {z | z ∈ H ∧ ¬ v ≤ z ∧ ¬ z ≤ v}
 let J : Set P := {z | z ∉ H ∧ ¬ v ≤ z ∧ ¬ z ≤ v}
 have hD : D = DH := by
  ext a
  simp only [D,DH,Set.mem_setOf_eq]
  constructor
  ·intro ha
   exact ⟨hdown v hv a ha.1.le,ha⟩
  ·exact fun ha => ha.2
 have hpart : U.ncard = UH.ncard + E.ncard := by
  simpa only [U,UH,E,Set.mem_setOf_eq] using _z22 U H
 have hEJ : E ⊆ J := by
  intro a ha
  have haH:a ∉ H:=ha.1
  have hne : v ≠ a := by
   intro h
   apply haH
   simpa [h] using hv
  have hva : ¬ v ≤ a := by
   intro h
   exact ha.2.2 (lt_of_le_of_ne h hne)
  have hav : ¬ a ≤ v := by
   intro h
   exact haH (hdown v hv a h)
  exact ⟨haH,hva,hav⟩
 have hEI : E.ncard + I.ncard ≤ 6 := by
  have h:=_z23 E I
   ({z:P | ¬ v ≤ z ∧ ¬ z ≤ v}:Set P)
   (by intro a ha; exact ⟨(hEJ ha).2.1, (hEJ ha).2.2⟩)
   (by intro a ha; exact ⟨ha.2.1, ha.2.2⟩)
   (by intro a ha hb; exact ha.1 hb.1)
  exact le_trans h (_d8 v)
 constructor
 ·change D.ncard+U.ncard ≤ DH.ncard+UH.ncard+(6 - I.ncard)
  rw [hD,hpart]
  omega
 ·intro a hua hnva haH
  have hp:0 < E.ncard :=
   _z24 E ⟨haH,hua,hnva⟩
  change I.ncard+1≤6
  omega
theorem _z27 (P : Type) [PartialOrder P] [Fintype P] (_eZ : ¬ (∃ x y : P, x ≠ y ∧ (∀ k : P, k < x ↔ k < y) ∧ ∀ p ∈ [(x, y), (y, x)], ∀ a b : P, p.1 < a → ¬ p.2 < a → p.1 < b → ¬ p.2 < b → a < b ∨ a = b ∨ b < a)) (H B : Set P) (hBH : B ⊆ H) (_dT : ∀ w ∈ H, ∀ z : P, z ≤ w → z ∈ H) (_e5 : ∀ b ∈ B, ∀ z : P, z ∉ H → b < z) {x y : P} (hxB : x ∈ B) (hyB : y ∈ B) (hxy : x ≠ y) (h_in : ∀ k ∈ H, k < x ↔ k < y) (h_ch1 : ∀ a ∈ H, ∀ b ∈ H, x < a → ¬ y < a → x < b → ¬ y < b → a ≤ b ∨ b ≤ a) (h_ch2 : ∀ a ∈ H, ∀ b ∈ H, y < a → ¬ x < a → y < b → ¬ x < b → a ≤ b ∨ b ≤ a) : False := by
 classical
 apply _eZ
 refine ⟨x,y,hxy, ?_, ?_⟩
 ·intro k
  by_cases hk:k ∈ H
  ·exact h_in k hk
  ·constructor
   ·intro h
    exact False.elim (hk (_dT x (hBH hxB) k h.le))
   ·intro h
    exact False.elim (hk (_dT y (hBH hyB) k h.le))
 ·intro p hp a b ha hna hb hnb
  simp at hp
  rcases hp with rfl | rfl
  ·have haH : a ∈ H := by
    by_contra h
    exact hna (_e5 y hyB a h)
   have hbH : b ∈ H := by
    by_contra h
    exact hnb (_e5 y hyB b h)
   rcases h_ch1 a haH b hbH ha hna hb hnb with h | h
   ·rcases lt_or_eq_of_le h with h | h
    ·exact Or.inl h
    ·exact Or.inr (Or.inl h)
   ·rcases lt_or_eq_of_le h with h | h
    ·exact Or.inr (Or.inr h)
    ·exact Or.inr (Or.inl h.symm)
  ·have haH : a ∈ H := by
    by_contra h
    exact hna (_e5 x hxB a h)
   have hbH : b ∈ H := by
    by_contra h
    exact hnb (_e5 x hxB b h)
   rcases h_ch2 a haH b hbH ha hna hb hnb with h | h
   ·rcases lt_or_eq_of_le h with h | h
    ·exact Or.inl h
    ·exact Or.inr (Or.inl h)
   ·rcases lt_or_eq_of_le h with h | h
    ·exact Or.inr (Or.inr h)
    ·exact Or.inr (Or.inl h.symm)
theorem _z28 (P:Type) [PartialOrder P] [Fintype P]
  (_d8:∀ u:P,({z:P | ¬ u ≤ z ∧ ¬ z ≤ u}:Set P).ncard≤6)
  (_gt:¬ (∃ x y:P,x ≠ y∧(∀ k:P,x < k ↔ y < k) ∧
   ∀ p ∈ [(x,y),(y,x)], ∀ a b:P,a < p.1 → ¬ a < p.2 → b < p.1 → ¬ b < p.2 →
    b < a∨a=b∨a < b))
  (H:Set P) (_dT:∀ w ∈ H, ∀ z:P,z ≤ w → z ∈ H)
  {x y:P} (hxH:x ∈ H) (hyH:y ∈ H) (hxy:x ≠ y)
  (hinc_x:({z:P | z ∈ H ∧ ¬ x ≤ z ∧ ¬ z ≤ x}:Set P).ncard=6)
  (hinc_y:({z:P | z ∈ H ∧ ¬ y ≤ z ∧ ¬ z ≤ y}:Set P).ncard=6)
  (h_out:∀ k ∈ H,x < k ↔ y < k)
  (h_ch1:∀ a ∈ H, ∀ b ∈ H,a < x → ¬ a < y → b < x → ¬ b < y → a ≤ b∨b ≤ a)
  (h_ch2:∀ a ∈ H, ∀ b ∈ H,a < y → ¬ a < x → b < y → ¬ b < x → a ≤ b∨b ≤ a) :
  False := by
 classical
 have houtside:∀ (v:P),v ∈ H →
   ({z:P | z ∈ H ∧ ¬ v ≤ z ∧ ¬ z ≤ v}:Set P).ncard=6 →
   ∀ k : P, k ∉ H → v < k := by
  intro v hv hi k hk
  have hkv:¬ k ≤ v:=fun h => hk (_dT v hv k h)
  have hvk : v ≤ k := by
   by_contra h
   let E : Set P := {z | z ∉ H ∧ ¬ v ≤ z ∧ ¬ z ≤ v}
   have hp:0 < E.ncard:=_z24 E ⟨hk,h,hkv⟩
   have hb:=_z25 P _d8 H v
   dsimp only at hb
   change E.ncard +
    ({z:P | z ∈ H ∧ ¬ v ≤ z ∧ ¬ z ≤ v}:Set P).ncard≤6 at hb
   omega
  exact lt_of_le_of_ne hvk (by
   intro h
   apply hk
   simpa [h] using hv)
 apply _gt
 refine ⟨x,y,hxy, ?_, ?_⟩
 ·intro k
  by_cases hk:k ∈ H
  ·exact h_out k hk
  ·constructor
   ·intro _
    exact houtside y hyH hinc_y k hk
   ·intro _
    exact houtside x hxH hinc_x k hk
 ·intro p hp a b ha hna hb hnb
  simp at hp
  rcases hp with rfl | rfl
  ·have haH:=_dT x hxH a ha.le
   have hbH:=_dT x hxH b hb.le
   rcases h_ch1 a haH b hbH ha hna hb hnb with h | h
   ·rcases lt_or_eq_of_le h with h | h
    ·exact Or.inr (Or.inr h)
    ·exact Or.inr (Or.inl h)
   ·rcases lt_or_eq_of_le h with h | h
    ·exact Or.inl h
    ·exact Or.inr (Or.inl h.symm)
  ·have haH:=_dT y hyH a ha.le
   have hbH:=_dT y hyH b hb.le
   rcases h_ch2 a haH b hbH ha hna hb hnb with h | h
   ·rcases lt_or_eq_of_le h with h | h
    ·exact Or.inr (Or.inr h)
    ·exact Or.inr (Or.inl h)
   ·rcases lt_or_eq_of_le h with h | h
    ·exact Or.inl h
    ·exact Or.inr (Or.inl h.symm)
theorem _z29 (P : Type) [PartialOrder P] (_e6 : ¬ ∃ L : Set P, L.Nonempty ∧ (∃ y, y ∉ L) ∧ ∀ x ∈ L, ∀ y ∉ L, x < y) (H B L : Set P) (hLB : L ⊆ B) (hBH : B ⊆ H) (_e5 : ∀ b ∈ B, ∀ z : P, z ∉ H → b < z) (hL_ne : L.Nonempty) (hH_diff : ∃ w ∈ H, w ∉ L) (h_cut : ∀ x ∈ L, ∀ w ∈ H, w ∉ L → x < w) : False := by
 classical
 apply _e6
 refine ⟨L,hL_ne, ?_, ?_⟩
 ·rcases hH_diff with ⟨w,_,hw⟩
  exact ⟨w,hw⟩
 ·intro x hx y hy
  by_cases hyH:y ∈ H
  ·exact h_cut x hx y hyH hy
  ·exact _e5 x (hLB hx) y hyH
theorem _z30 (P:Type) [PartialOrder P] [Fintype P]
  (_d8:∀ w:P,({z:P | ¬ w ≤ z ∧ ¬ z ≤ w}:Set P).ncard≤6)
  (Q:Set P) (hQ_down:∀ w ∈ Q, ∀ z:P,z ≤ w → z ∈ Q)
  {u v:P} (hvQ:v ∈ Q) (hv_min:∀ z:P, ¬ z < v)
  (hdef:2≤({a:P | a < v ∧ ¬ a < u}:Set P).ncard +
        ({a:P | u < a ∧ ¬ v < a}:Set P).ncard) :
  2≤({a:P | a ∈ Q∧u < a ∧ ¬ v < a}:Set P).ncard +
    (6 - ({z : P | z ∈ Q ∧ ¬ v ≤ z ∧ ¬ z ≤ v} : Set P).ncard) := by
 have h:=(_z26 P _d8 Q hQ_down u v hvQ).1
 have hz : ({a : P | a ∈ Q ∧ a < v ∧ ¬ a < u} : Set P) = ∅ := by
  ext a
  simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
  intro ha
  exact hv_min a ha.2.1
 rw [hz,Set.ncard_empty] at h
 omega
theorem _z31 (P:Type) [PartialOrder P] [Fintype P]
    (_d8:∀ w:P,({z:P | ¬ w ≤ z ∧ ¬ z ≤ w}:Set P).ncard≤6)
    (H B:Set P) (hBH:B ⊆ H)
    (_dT:∀ w ∈ H, ∀ z:P,z ≤ w → z ∈ H)
    (_e5:∀ b ∈ B, ∀ z:P,z ∉ H → b < z)
    {u v:P} (huH:u ∈ H) (hvH:v ∈ H)
    (hdef1:¬ ((∀ a:P,a < v → a < u) ∧
      (∀ a b:P,u < a → ¬ v < a → u < b → ¬ v < b → a ≤ b∨b ≤ a)))
    (hdef3:2≤({a:P | a < v ∧ ¬ a < u}:Set P).ncard +
                 ({a:P | u < a ∧ ¬ v < a}:Set P).ncard) :
    let dmH := ({a : P | a ∈ H ∧ a < v ∧ ¬ a < u} : Set P)
    let dpH := ({a : P | a ∈ H ∧ u < a ∧ ¬ v < a} : Set P)
    let incvH := ({z : P | z ∈ H ∧ ¬ v ≤ z ∧ ¬ z ≤ v} : Set P).ncard
    (v ∈ B → 2 ≤ dmH.ncard+dpH.ncard ∧
      ¬ (dmH = ∅ ∧ ∀ a ∈ dpH, ∀ b ∈ dpH,a ≤ b∨b ≤ a)) ∧
    (v ∉ B → 2 ≤ dmH.ncard+dpH.ncard+(6 - incvH) ∧
      ¬ (6 - incvH = 0 ∧ dmH = ∅ ∧ ∀ a ∈ dpH, ∀ b ∈ dpH, a ≤ b ∨ b ≤ a)) := by
  classical
  dsimp
  let D : Set P := {a | a < v ∧ ¬ a < u}
  let U : Set P := {a | u < a ∧ ¬ v < a}
  let DH : Set P := {a | a ∈ H ∧ a < v ∧ ¬ a < u}
  let UH : Set P := {a | a ∈ H ∧ u < a ∧ ¬ v < a}
  let I : Set P := {z | z ∈ H ∧ ¬ v ≤ z ∧ ¬ z ≤ v}
  have hs:=_z26 P _d8 H _dT u v hvH
  dsimp at hs
  change D.ncard+U.ncard ≤ DH.ncard+UH.ncard+(6 - I.ncard) ∧
    (∀ a:P,u < a → ¬ v < a → a ∉ H → I.ncard+1≤6) at hs
  have hdef3' : 2 ≤ D.ncard+U.ncard:=hdef3
  have hD : D = DH := by
    ext a
    simp only [D,DH,Set.mem_setOf_eq]
    constructor
    · intro ha
      exact ⟨_dT v hvH a ha.1.le,ha⟩
    · exact fun ha => ha.2
  have hrecover:∀ (hU:∀ a:P,u < a → ¬ v < a → a ∈ H),
      DH = ∅ → (∀ a ∈ UH, ∀ b ∈ UH, a ≤ b ∨ b ≤ a) → False := by
    intro hU _el _e7
    apply hdef1
    constructor
    · intro a hav
      by_contra hn
      have ha:a ∈ DH:=⟨_dT v hvH a hav.le,hav,hn⟩
      rw [_el] at ha
      exact ha
    · intro a b hua hnva hub hnvb
      exact _e7 a ⟨hU a hua hnva,hua,hnva⟩
        b ⟨hU b hub hnvb,hub,hnvb⟩
  constructor
  · intro hvB
    have hU : ∀ a : P, u < a → ¬ v < a → a ∈ H := by
      intro a hua hnva
      by_contra ha
      exact hnva (_e5 v hvB a ha)
    have hUeq : U = UH := by
      ext a
      simp only [U,UH,Set.mem_setOf_eq]
      constructor
      · intro ha
        exact ⟨hU a ha.1 ha.2,ha⟩
      · exact fun ha => ha.2
    constructor
    · change 2 ≤ DH.ncard+UH.ncard
      rw [hD,hUeq] at hdef3'
      exact hdef3'
    · change ¬ (DH = ∅ ∧ ∀ a ∈ UH, ∀ b ∈ UH,a ≤ b∨b ≤ a)
      intro h
      exact hrecover hU h.1 h.2
  · intro hvB
    constructor
    · change 2 ≤ DH.ncard+UH.ncard+(6 - I.ncard)
      omega
    · change ¬ (6 - I.ncard=0∧DH = ∅ ∧
        ∀ a ∈ UH, ∀ b ∈ UH,a ≤ b∨b ≤ a)
      intro h
      have hU : ∀ a : P, u < a → ¬ v < a → a ∈ H := by
        intro a hua hnva
        by_contra ha
        have hb:=hs.2 a hua hnva ha
        omega
      exact hrecover hU h.2.1 h.2.2
theorem _z32 (n : ℕ) (p : ℕ → Prop) [DecidablePred p] : (∑ i ∈ (Finset.range n).filter p, 2 ^ i) < 2 ^ n := by
 classical
 have h : ∀ n : ℕ, (∑ i ∈ Finset.range n, if p i then (2 : ℕ) ^ i else 0) < 2 ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,pow_succ]
    by_cases hp:p n <;> simp only [hp,if_true,if_false] <;> omega
 simpa only [Finset.sum_filter] using h n
theorem _z33 (a b : Nat) : a < b ↔ ∃ k, a.testBit k = false ∧ b.testBit k = true ∧ ∀ j, k < j → a.testBit j = b.testBit j := by
  have forward:∀ a b:Nat,a < b →
      ∃ k,a.testBit k=false∧b.testBit k=true ∧
        ∀ j, k < j → a.testBit j = b.testBit j := by
    have aux:∀ n a b:Nat,a+b=n → a < b →
        ∃ k,a.testBit k=false∧b.testBit k=true ∧
          ∀ j, k < j → a.testBit j = b.testBit j := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
          intro a b hab hlt
          have halfbit (x i:Nat) :
              (x / 2).testBit i = x.testBit (i + 1) := by
            have h:(Nat.shiftRight x 1).testBit i=x.testBit (1+i) :=
              Nat.testBit_shiftRight x
            simpa [Nat.shiftRight_eq_div_pow,Nat.add_comm] using h
          by_cases hh:a / 2=b / 2
          · refine ⟨0, ?_, ?_, ?_⟩
            · simp [Nat.testBit_zero]
              omega
            · simp [Nat.testBit_zero]
              omega
            · intro j hj
              obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := by
                exact ⟨j - 1, by omega⟩
              rw [← halfbit a i, ← halfbit b i,hh]
          · have hhalf : a / 2 < b / 2 := by omega
            have hsmall : a / 2 + b / 2 < n := by omega
            obtain ⟨k,hk1,hk2,hkmax⟩ :=
              ih (a / 2+b / 2) hsmall (a / 2) (b / 2) rfl hhalf
            refine ⟨k+1, ?_, ?_, ?_⟩
            · simpa [halfbit] using hk1
            · simpa [halfbit] using hk2
            · intro j hj
              obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := by
                exact ⟨j - 1, by omega⟩
              rw [← halfbit a i, ← halfbit b i]
              exact hkmax i (by omega)
    intro a b hab
    exact aux (a+b) a b rfl hab
  constructor
  · exact forward a b
  · rintro ⟨k,hk1,hk2,hkmax⟩
    by_contra hn
    have hle : b ≤ a := by omega
    rcases hle.eq_or_lt with heq | hlt
    · subst b
      simp_all
    · obtain ⟨l,hl1,hl2,hlmax⟩:=forward b a hlt
      rcases lt_trichotomy k l with hkl | heq | hlk
      · have:=hkmax l hkl
        simp_all
      · subst l
        simp_all
      · have:=hlmax k hlk
        simp_all
theorem _z34 (n a:ℕ) (ha:a < 2 ^ n) :
  a + 2 ^ n = a ||| 2 ^ n := by
 induction n generalizing a with
 | zero =>
   have : a = 0 := by simp only [pow_zero] at ha; omega
   subst a
   rfl
 | succ n ih =>
   have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by
    simp [pow_succ,Nat.mul_comm]
   have ht : a / 2 < 2 ^ n := by
    rw [hp] at ha
    omega
   have hd : (a + 2 ^ (n + 1)) / 2 = a / 2 + 2 ^ n := by
    rw [hp]
    omega
   have hm : (a + 2 ^ (n + 1)) % 2 = a % 2 := by
    rw [hp]
    omega
   have hpowdiv : 2 ^ (n + 1) / 2 = 2 ^ n := by
    rw [hp]
    omega
   apply Nat.eq_of_testBit_eq
   intro k
   cases k with
   | zero =>
     simp [Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_zero,hm]
   | succ k =>
     rw [Nat.testBit_or,Nat.testBit_succ,hd,ih (a / 2) ht,
      Nat.testBit_or]
     simp [Nat.testBit_two_pow,Nat.testBit_succ,hpowdiv]
theorem _z35 (n : ℕ) (p : ℕ → Prop) [DecidablePred p] (k : ℕ) : (∑ i ∈ (Finset.range n).filter p, 2 ^ i).testBit k = decide (k < n ∧ p k) := by
 induction n with
 | zero =>
   simp
 | succ n ih =>
   have hs :
     (∑ i ∈ (Finset.range (n+1)).filter p,2 ^ i) =
      (∑ i ∈ (Finset.range n).filter p,2 ^ i) +
       if p n then 2 ^ n else 0 := by
    simp only [Finset.sum_filter,Finset.sum_range_succ]
   rw [hs]
   by_cases hp:p n
   ·rw [if_pos hp,_z34 _ _ (_z32 n p),
     Nat.testBit_or,ih]
    by_cases hk:k=n
    ·subst k
     simp [Nat.testBit_two_pow,hp]
    ·have h : (k < n + 1 ∧ p k) ↔ (k < n ∧ p k) := by
      constructor
      ·rintro ⟨hkn,hpk⟩
       exact ⟨by omega, hpk⟩
      ·rintro ⟨hkn,hpk⟩
       exact ⟨by omega, hpk⟩
     simp only [Nat.testBit_two_pow,hk,Ne.symm hk,decide_false,
      Bool.or_false,h]
   ·rw [if_neg hp,Nat.add_zero,ih]
    have h : (k < n + 1 ∧ p k) ↔ (k < n ∧ p k) := by
     constructor
     ·rintro ⟨hkn,hpk⟩
      have hne : k ≠ n := by
       intro he
       subst k
       exact hp hpk
      exact ⟨by omega, hpk⟩
     ·rintro ⟨hkn,hpk⟩
      exact ⟨by omega, hpk⟩
    simp only [h]
theorem _z36 {α : Type} (R : α → α → Prop) (l : List α) (hp : l.Pairwise R) (i j : Nat) (hi : i < l.length) (hj : j < l.length) (hij : i < j) : R l[i] l[j] := by
 induction l generalizing i j with
 | nil => simp at hi
 | cons a as ih =>
  have hp' := List.pairwise_cons.mp hp
  cases i with
  | zero =>
   cases j with
   | zero => omega
   | succ j =>
    have hj' : j < as.length := by simpa using hj
    have hm:as[j] ∈ as:=List.getElem_mem hj'
    simpa using hp'.1 _ hm
  | succ i =>
   cases j with
   | zero => omega
   | succ j =>
    have hi' : i < as.length := by simpa using hi
    have hj' : j < as.length := by simpa using hj
    have h := ih hp'.2 i j hi' hj' (by omega)
    simpa using h
theorem _z37 {α : Type} (R : α → α → Prop) (_a pre mid post : List α) (hv : _a = pre ++ mid ++ post) (hp : mid.Pairwise R) (i j : Nat) (hi : i < _a.length) (hj : j < _a.length) (hpre : pre.length ≤ i) (hend : j < pre.length + mid.length) (hij : i < j) : R _a[i] _a[j] := by
 have hi' : i - pre.length < mid.length := by omega
 have hj' : j - pre.length < mid.length := by omega
 have hij' : i - pre.length < j - pre.length := by omega
 have h:=_z36 R mid hp
  (i - pre.length) (j - pre.length) hi' hj' hij'
 have hvi : _a[i] = mid[i - pre.length] := by
  simp [hv, List.getElem_append, show ¬ i < pre.length by omega, hi']
 have hvj : _a[j] = mid[j - pre.length] := by
  simp [hv, List.getElem_append, show ¬ j < pre.length by omega, hj']
 simpa only [hvi,hvj] using h
theorem _z38 {α : Type} (l : List α) (_ba : l.length ≤ 1) {a b : α} (ha : a ∈ l) (hb : b ∈ l) : a = b := by
 cases l with
 | nil => simp at ha
 | cons x xs =>
  cases xs with
  | nil =>
   simp only [List.mem_singleton] at ha hb
   exact ha.trans hb.symm
  | cons y ys =>
   simp only [List.length_cons] at _ba
   omega
theorem _z39 {α : Type} (l : List α) (hn : l.Nodup) (i j : Nat) (hi : i < l.length) (hj : j < l.length) (h : l[i] = l[j]) : i = j := by
 induction l generalizing i j with
 | nil =>
   simp at hi
 | cons a l ih =>
   have hn' := List.nodup_cons.mp hn
   cases i with
   | zero =>
     cases j with
     | zero => rfl
     | succ j =>
       have hj' : j < l.length := by simpa using hj
       have he : a = l[j] := by simpa using h
       have hm:l[j] ∈ l:=List.getElem_mem hj'
       exact False.elim (hn'.1 (by simpa [← he] using hm))
   | succ i =>
     cases j with
     | zero =>
       have hi' : i < l.length := by simpa using hi
       have he : l[i] = a := by simpa using h
       have hm:l[i] ∈ l:=List.getElem_mem hi'
       exact False.elim (hn'.1 (by simpa [he] using hm))
     | succ j =>
       have hi' : i < l.length := by simpa using hi
       have hj' : j < l.length := by simpa using hj
       have he : l[i] = l[j] := by simpa using h
       exact congrArg Nat.succ (ih hn'.2 i j hi' hj' he)
theorem _z40 (c b a:Nat) (hcb:c < b) :
    let rp := Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 b)
    let pa := Nat.shiftLeft 1 a
    ((Nat.land rp pa=pa∧rp≤2 * pa) ↔ b=a) ∧
    (∀ im : Nat, Nat.land im rp = rp ↔ im.testBit c = true ∧ im.testBit b = true) := by
  have hs (k : Nat) : Nat.shiftLeft 1 k = 2 ^ k := by
    change (1 <<< k)=2 ^ k
    simp only [Nat.shiftLeft_eq,one_mul]
  simp only [hs]
  let x := (2 ^ c) ||| (2 ^ b)
  change (((x &&& 2 ^ a=2 ^ a∧x≤2 * 2 ^ a) ↔ b=a) ∧
    (∀ im:Nat,im &&& x=x ↔ im.testBit c=true∧im.testBit b=true))
  have hbits (i:Nat) :
      x.testBit i = (decide (c = i) || decide (b = i)) := by
    simp [x,Nat.testBit_or,Nat.testBit_two_pow]
  have hupper : x < 2 ^ (b + 1) := by
    have heq : x = x % 2 ^ (b + 1) := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi:i < b+1
      · simp [Nat.testBit_mod_two_pow,hi]
      · have hc : c ≠ i := by omega
        have hb : b ≠ i := by omega
        simp [Nat.testBit_mod_two_pow,hi,hbits,hc,hb]
    rw [heq]
    exact Nat.mod_lt _ (pow_pos (by omega) _)
  have hne : x ≠ 2 ^ b := by
    intro he
    have ht:=congrArg (fun n:Nat => n.testBit c) he
    have hbc : b ≠ c := by omega
    simp [hbits,Nat.testBit_two_pow,hbc] at ht
  have hlower : 2 ^ b < x := by
    by_contra hn
    have hlt : x < 2 ^ b := by omega
    have hm:x % 2 ^ b=x:=Nat.mod_eq_of_lt hlt
    have ht:=congrArg (fun n:Nat => n.testBit b) hm
    have hf : x.testBit b = false := by
      simpa [Nat.testBit_mod_two_pow] using ht.symm
    simp [hbits] at hf
  constructor
  · constructor
    · rintro ⟨hland,hle⟩
      have ht:=congrArg (fun n:Nat => n.testBit a) hland
      have ha : x.testBit a = true := by
        simpa [Nat.testBit_and,Nat.testBit_two_pow] using ht
      have hor : c = a ∨ b = a := by
        simpa [hbits] using ha
      rcases hor with hc | hb
      · have hab : a + 1 ≤ b := by omega
        have hp:2 ^ (a+1)≤2 ^ b :=
          Nat.pow_le_pow_right (by omega) hab
        have hp' : 2 * 2 ^ a ≤ 2 ^ b := by
          simpa [pow_succ,Nat.mul_comm] using hp
        omega
      · exact hb
    · intro h
      subst a
      constructor
      · apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and,hbits,Nat.testBit_two_pow]
        by_cases hb:b=i
        · subst i
          simp
        · simp [hb]
      · have hu : x < 2 * 2 ^ b := by
          simpa [pow_succ,Nat.mul_comm] using hupper
        omega
  · intro im
    constructor
    · intro h
      constructor
      · have ht:=congrArg (fun n:Nat => n.testBit c) h
        simpa [Nat.testBit_and,hbits] using ht
      · have ht:=congrArg (fun n:Nat => n.testBit b) h
        simpa [Nat.testBit_and,hbits] using ht
    · rintro ⟨hc,hb⟩
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and,hbits]
      by_cases hci:c=i
      · subst i
        simp [hc]
      · by_cases hbi:b=i
        · subst i
          simp [hb]
        · simp [hci,hbi]
theorem _z41 (c1 b1 c2 b2 : Nat) (h1 : c1 < b1) (h2 : c2 < b2) (heq : Nat.lor (Nat.shiftLeft 1 c1) (Nat.shiftLeft 1 b1) = Nat.lor (Nat.shiftLeft 1 c2) (Nat.shiftLeft 1 b2)) : c1 = c2 ∧ b1 = b2 := by
 have bit (c b k:Nat) :
   (Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 b)).testBit k=true ↔
    c = k ∨ b = k := by
  change ((1 <<< c) ||| (1 <<< b)).testBit k=true ↔ _
  simp only [Nat.testBit_or,Nat.shiftLeft_eq,one_mul,
   Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
 have hb1 : c2 = b1 ∨ b2 = b1 := (bit c2 b2 b1).mp (by
  rw [← heq]
  exact (bit c1 b1 b1).mpr (Or.inr rfl))
 have hb2 : c1 = b2 ∨ b1 = b2 := (bit c1 b1 b2).mp (by
  rw [heq]
  exact (bit c2 b2 b2).mpr (Or.inr rfl))
 have hb : b1 = b2 := by omega
 have hc : c2 = c1 ∨ b2 = c1 := (bit c2 b2 c1).mp (by
  rw [← heq]
  exact (bit c1 b1 c1).mpr (Or.inl rfl))
 constructor <;> omega
theorem _z42 (k i : ℕ) : ((Nat.shiftLeft 1 k) - 1).testBit i = decide (i < k) := by
 have hs (k : ℕ) : (∑ j ∈ Finset.range k, 2 ^ j) = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,pow_succ]
    have hp : 0 < 2 ^ k := pow_pos (by omega) _
    omega
 have h:=_z35 k (fun _ => True) i
 simp only [Finset.filter_true,true_and] at h
 rw [hs] at h
 simpa [Nat.shiftLeft_eq] using h
theorem _z43 (l1 l2 : List Nat) (h1 : l1.Pairwise (· < ·)) (h2 : l2.Pairwise (· < ·)) (hm : ∀ x, x ∈ l1 ↔ x ∈ l2) : l1 = l2 := by
 induction l1 generalizing l2 with
 | nil =>
   cases l2 with
   | nil => rfl
   | cons b bs =>
     have := (hm b).mpr (by simp)
     simp at this
 | cons a as ih =>
   cases l2 with
   | nil =>
     have := (hm a).mp (by simp)
     simp at this
   | cons b bs =>
     have ha:=(List.pairwise_cons.mp h1).1
     have hb:=(List.pairwise_cons.mp h2).1
     have hab : a ≤ b := by
      have h : b ∈ a :: as := (hm b).mpr (by simp)
      rcases List.mem_cons.mp h with h | h
      ·omega
      ·exact Nat.le_of_lt (ha b h)
     have hba : b ≤ a := by
      have h : a ∈ b :: bs := (hm a).mp (by simp)
      rcases List.mem_cons.mp h with h | h
      ·omega
      ·exact Nat.le_of_lt (hb a h)
     have e:a=b:=Nat.le_antisymm hab hba
     subst b
     congr 1
     apply ih bs (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2
     intro x
     by_cases hx:x=a
     ·subst x
      have hna : a ∉ as := by
       intro h
       exact Nat.lt_irrefl a (ha a h)
      have hnb : a ∉ bs := by
       intro h
       exact Nat.lt_irrefl a (hb a h)
      simp [hna,hnb]
     ·simpa [hx] using hm x
theorem _z44 {α : Type} (l : List α) (hn : l.Nodup) (i j : Nat) (hi : i < l.length) (hj : j < l.length) (he : l[i] = l[j]) : i = j := by
 induction l generalizing i j with
 | nil => simp at hi
 | cons a l ih =>
   have hn' := List.nodup_cons.mp hn
   cases i with
   | zero =>
     cases j with
     | zero => rfl
     | succ j =>
       have hj' : j < l.length := by simpa using hj
       have hm:l[j] ∈ l:=List.getElem_mem hj'
       have he' : a = l[j] := by simpa using he
       have:a ∈ l:=he' ▸ hm
       exact False.elim (hn'.1 this)
   | succ i =>
     cases j with
     | zero =>
       have hi' : i < l.length := by simpa using hi
       have hm:l[i] ∈ l:=List.getElem_mem hi'
       have he' : l[i] = a := by simpa using he
       have:a ∈ l:=he' ▸ hm
       exact False.elim (hn'.1 this)
     | succ j =>
       have hi' : i < l.length := by simpa using hi
       have hj' : j < l.length := by simpa using hj
       have he' : l[i] = l[j] := by simpa using he
       exact congrArg Nat.succ (ih hn'.2 i j hi' hj' he')
theorem _z45 (P : Type) [PartialOrder P] (_gv : ∀ s : Finset P, (s : Set P).Pairwise (fun x y => ¬ x ≤ y) → s.card ≤ 3) (a b c d : P) (hab : ¬ a ≤ b ∧ ¬ b ≤ a) (hac : ¬ a ≤ c ∧ ¬ c ≤ a) (had : ¬ a ≤ d ∧ ¬ d ≤ a) (hbc : ¬ b ≤ c ∧ ¬ c ≤ b) (hbd : ¬ b ≤ d ∧ ¬ d ≤ b) (hcd : ¬ c ≤ d ∧ ¬ d ≤ c) : False := by
  classical
  have hab' : a ≠ b:=fun h => hab.1 (le_of_eq h)
  have hac' : a ≠ c:=fun h => hac.1 (le_of_eq h)
  have had' : a ≠ d:=fun h => had.1 (le_of_eq h)
  have hbc' : b ≠ c:=fun h => hbc.1 (le_of_eq h)
  have hbd' : b ≠ d:=fun h => hbd.1 (le_of_eq h)
  have hcd' : c ≠ d:=fun h => hcd.1 (le_of_eq h)
  let s : Finset P := {a, b, c, d}
  have ha : a ∉ ({b, c, d} : Finset P) := by simp [hab', hac', had']
  have hb : b ∉ ({c, d} : Finset P) := by simp [hbc', hbd']
  have hc : c ∉ ({d} : Finset P) := by simp [hcd']
  have _ez : s.card = 4 := by
    dsimp [s]
    rw [Finset.card_insert_of_notMem ha,Finset.card_insert_of_notMem hb,
      Finset.card_insert_of_notMem hc,Finset.card_singleton]
  have hpw : (s : Set P).Pairwise (fun x y => ¬ x ≤ y) := by
    intro x hx y hy hxy
    change x ∈ ({a,b,c,d}:Finset P) at hx
    change y ∈ ({a,b,c,d}:Finset P) at hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl
    all_goals first
      | exact (hxy rfl).elim
      | exact hab.1 | exact hab.2
      | exact hac.1 | exact hac.2
      | exact had.1 | exact had.2
      | exact hbc.1 | exact hbc.2
      | exact hbd.1 | exact hbd.2
      | exact hcd.1 | exact hcd.2
  have h:=_gv s hpw
  omega
theorem _z46 {α : Type} (ls : List α) (f : α → ℕ) (B : ℕ) (hB : ∀ y ∈ ls, f y ≤ B) : (ls.map f).sum ≤ ls.length * B := by
 induction ls with
 | nil =>
   simp
 | cons y ys ih =>
   have hy : f y ≤ B := hB y (by simp)
   have hys : ∀ z ∈ ys, f z ≤ B := by
    intro z hz
    exact hB z (List.mem_cons_of_mem y hz)
   calc
    ((y :: ys).map f).sum = f y + (ys.map f).sum := by
     simp only [List.map_cons,List.sum_cons]
    _ ≤ B+ys.length * B:=Nat.add_le_add hy (ih hys)
    _ = (y :: ys).length * B := by
     simp only [List.length_cons,Nat.succ_mul,Nat.add_comm]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem r1_b0
 (_P0:((((((Nat → Nat) × (List Nat → Nat → Nat)) × ((List Nat → List Nat → Bool) × (List Nat → List (List Nat) → Bool))) × (((Nat → List Nat → List Nat) × (List Nat → List Nat)) × ((Nat → Nat → List Nat → List (Nat × Nat)) × ((List (Nat × Nat) → Bool) × (List Nat → Nat → Bool))))) × ((((Nat → Nat → List Nat) × (List Nat → Nat → Nat → List Nat)) × ((Nat → Nat → Nat → Nat → Nat → List Nat → List Nat) × (Nat → Nat → List Nat → Nat → List (List Nat)))) × (((Nat → Nat → Nat → List Nat → List Nat) × (Nat → Nat → List Nat → Nat → Nat)) × ((Nat → List Nat → List Nat) × ((Nat → Nat → Nat → Bool) × (Nat → Nat → Nat → List Nat → Bool)))))) × (((((Nat → Nat → List Nat → Bool) × (Nat → List Nat → List Nat → List Nat → List Nat → Bool)) × ((Nat → List Nat → Option (List Nat)) × (Nat → Nat → List Nat → List Nat))) × (((Nat → Nat → Nat → Nat → List Nat → List Nat → (List Nat × List Nat)) × (Nat → Nat → Nat → Nat → List Nat → List Nat → List Nat → List Nat → List Nat → (List Nat × List Nat × List Nat × List Nat))) × ((Nat → Nat → Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → (List Nat × List Nat × List Nat × List Nat × List Nat × List Nat)) × ((Nat → List Nat → Bool) × (List Nat → List (List Nat)))))) × ((((Nat → List Nat → List (List Nat)) × (List Nat → List (List Nat))) × ((List Nat → List Nat → List Nat → List (List Nat)) × (Nat → List Nat → Nat → Nat))) × (((Nat → Nat → Nat → Nat → Nat) × (List Nat → List Nat → List Nat → List Nat → List Nat → (Nat → Nat → Prop) → Prop)) × ((List Nat → List Nat → List Nat → List Nat) × ((Nat → Nat → List Nat → Bool) × (Nat → Nat → List (List Nat) → Bool))))))))
 (_H0:_P0 =
  ((((((fun m => (Nat.land m 1)+(Nat.land (Nat.shiftRight m 1) 1)+(Nat.land (Nat.shiftRight m 2) 1)+(Nat.land (Nat.shiftRight m 3) 1)+(Nat.land (Nat.shiftRight m 4) 1)+(Nat.land (Nat.shiftRight m 5) 1)+(Nat.land (Nat.shiftRight m 6) 1)+(Nat.land (Nat.shiftRight m 7) 1)+(Nat.land (Nat.shiftRight m 8) 1)+(Nat.land (Nat.shiftRight m 9) 1)+(Nat.land (Nat.shiftRight m 10) 1)+(Nat.land (Nat.shiftRight m 11) 1)+(Nat.land (Nat.shiftRight m 12) 1)+(Nat.land (Nat.shiftRight m 13) 1)+(Nat.land (Nat.shiftRight m 14) 1)+(Nat.land (Nat.shiftRight m 15) 1)),
  (fun l i => List.rec (motive:=fun _ => Nat → Nat) (fun _ => 0) (fun x _ ih j => Nat.rec (motive:=fun _ => Nat) x (fun k _ => ih k) j) l i)),
  ((
   fun a b =>
     List.rec (motive:=fun _ => List Nat → Bool)
       (fun b => match b with | [] => true | _ :: _ => false)
       (fun x _ ih b => match b with | [] => false | y :: ys => Nat.beq x y && ih ys) a b),
  (fun x ys => List.rec (motive:=fun _ => Bool) false (fun y _ ih => if _P0.1.1.1.2.1 x y then true else ih) ys))),
  (((fun x ys => List.rec (motive:=fun _ => List Nat) [x] (fun y ys ih => if Nat.beq x y then y :: ys else if Nat.ble x y then x :: y :: ys else y :: ih) ys),
  (fun xs => List.rec (motive:=fun _ => List Nat) [] (fun x _ ih => _P0.1.1.2.1.1 x ih) xs)),
  ((fun mask i bs => List.rec (motive:=fun _ => Nat → List (Nat × Nat)) (fun _ => []) (fun b _ ih j => if Nat.beq (Nat.land (Nat.shiftRight mask j) 1) 1 then (j,b) :: ih (j+1) else ih (j+1)) bs i),
  ((
   fun ps =>
     List.rec (motive:=fun _ => Bool) true
       (fun (a,ba) rest ih =>
         (rest.all fun (b,bb) =>
           Nat.beq (Nat.land (Nat.shiftRight bb a) 1) 1 ||
           Nat.beq (Nat.land (Nat.shiftRight ba b) 1) 1) && ih) ps),
  (fun below mask => _P0.1.1.2.2.2.1 (_P0.1.1.2.2.1 mask 0 below)))))),
  ((((fun k s => Nat.rec (motive:=fun _ => Nat → List Nat) (fun _ => []) (fun _ ih s => s :: ih (s+1)) k s),
  (fun l i mask => List.rec (motive:=fun _ => Nat → List Nat) (fun _ => []) (fun x xs ih j => Nat.rec (motive:=fun _ => List Nat) (Nat.lor x mask :: xs) (fun k _ => x :: ih k) j) l i)),
  ((
   fun rB s0 s1 s2 _j below =>
     let _g2 := (Nat.shiftLeft 1 _j) - 1
     let req0 := (_P0.1.2.1.1.1 _j 0).map fun v =>
       Nat.xor (Nat.land (_P0.1.1.1.1.2 below v) _g2) (Nat.shiftLeft 1 v)
     let req1 := if Nat.ble 2 _j then _P0.1.2.1.1.2 req0 1 1 else req0
     let req2 := if Nat.beq s0 3 && Nat.ble 3 _j then _P0.1.2.1.1.2 req1 2 2 else req1
     let req3 := if Nat.ble 1 rB then
       let lim1 := if Nat.ble _j (s0 + s1) then _j else s0 + s1
       (_P0.1.2.1.1.1 (lim1 - (s0+1)) (s0+1)).foldl (fun acc v =>
         let mv := Nat.xor (_P0.1.1.1.1.2 below v) (Nat.shiftLeft 1 v)
         let mv1 := Nat.xor (_P0.1.1.1.1.2 below (v - 1)) (Nat.shiftLeft 1 (v - 1))
         if Nat.beq mv mv1 then _P0.1.2.1.1.2 acc v (Nat.shiftLeft 1 (v - 1)) else acc) req2
     else req2
     if Nat.ble 2 rB then
       let lim2 := if Nat.ble _j (s0 + s1 + s2) then _j else s0 + s1 + s2
       (_P0.1.2.1.1.1 (lim2 - (s0+s1+1)) (s0+s1+1)).foldl (fun acc v =>
         let mv := Nat.xor (_P0.1.1.1.1.2 below v) (Nat.shiftLeft 1 v)
         let mv1 := Nat.xor (_P0.1.1.1.1.2 below (v - 1)) (Nat.shiftLeft 1 (v - 1))
         if Nat.beq mv mv1 then _P0.1.2.1.1.2 acc v (Nat.shiftLeft 1 (v - 1)) else acc) req3
     else req3),
  (
   fun fuel b req _bB =>
     Nat.rec (motive:=fun _ => Nat → List (List Nat)) (fun _ => [[]])
       (fun _ ih _bB =>
         (_P0.1.2.1.1.1 b 0).flatMap fun v =>
           let rv := _P0.1.1.1.1.2 req v
           if Nat.beq (Nat.land (Nat.shiftRight _bB v) 1) 0 && Nat.beq (Nat.land _bB rv) rv then
             (ih (Nat.lor _bB (Nat.shiftLeft 1 v))).map (fun p => v :: p)
           else []) fuel _bB))),
  (((
   fun _N _a7 v bs =>
     List.rec (motive:=fun _ => Nat → List Nat) (fun _ => [])
       (fun bv _ ih w =>
         if Nat.ble (w+1) _N || !Nat.beq (Nat.land bv _a7) _a7 then w :: ih (w+1) else ih (w+1)) bs v),
  (fun bv idx ls acc => List.rec (motive:=fun _ => Nat → Nat → Nat) (fun _ a => a) (fun _gZ _ ih i a => ih (i+1) (if Nat.beq (Nat.land (Nat.shiftRight bv _gZ) 1) 1 then Nat.lor a (Nat.shiftLeft 1 i) else a)) ls idx acc)),
  ((
   fun _N below =>
     let _a7 := (Nat.shiftLeft 1 _N) - 1
     let keep := _P0.1.2.2.1.1 _N _a7 0 below
     keep.map fun _g3 => _P0.1.2.2.1.2 (_P0.1.1.1.1.2 below _g3) 0 keep 0),
  ((
   fun leafKind inc0 inc1 =>
     if Nat.beq leafKind 3 then Nat.ble inc0 3 && Nat.ble inc1 3
     else if Nat.beq leafKind 4 then Nat.ble inc0 4 && Nat.ble inc1 4 && (Nat.ble 4 inc0 || Nat.ble 4 inc1)
     else if Nat.beq leafKind 5 then Nat.ble 5 inc0 || Nat.ble 5 inc1
     else true),
  (
   fun (rB depth leafKind:Nat) (_bh:List Nat) =>
     if Nat.beq rB 0 || !Nat.beq depth 0 || Nat.beq leafKind 0 then true
     else
       let sz := _bh.length
       if Nat.beq leafKind 1 then Nat.ble sz 2
       else if Nat.beq leafKind 2 then Nat.beq sz 3 && _bh.all (fun m => !Nat.beq (Nat.land m 3) 3)
       else Nat.beq sz 3 && _bh.any (fun m => Nat.beq (Nat.land m 3) 3))))))),
  (((((fun u v xs => List.rec (motive:=fun _ => Bool) false (fun x xs ih => if Nat.beq x u then xs.any (Nat.beq v) else if Nat.beq x v then false else ih) xs),
  (
   fun full below _av _dP ps =>
     List.rec (motive:=fun _ => Bool) true
       (fun u rest ih =>
         (rest.all fun v =>
           if Nat.beq (Nat.land (Nat.shiftRight (_P0.1.1.1.1.2 below v) u) 1) 1 then true
           else
             let dm := Nat.land (_P0.1.1.1.1.2 _av v) (Nat.xor full (_P0.1.1.1.1.2 _av u))
             let dp := Nat.land (_P0.1.1.1.1.2 _dP u) (Nat.xor full (_P0.1.1.1.1.2 _dP v))
             Nat.ble 2 (_P0.1.1.1.1.1 dm+_P0.1.1.1.1.1 dp) &&
             !(Nat.beq dm 0 && _P0.1.1.2.2.2.2 below dp) &&
             !(Nat.beq dp 0 && _P0.1.1.2.2.2.2 below dm)) && ih) ps)),
  ((
   fun im cs =>
     List.rec (motive:=fun _ => Nat → Option (List Nat)) (fun _ => some [])
       (fun c _ ih im =>
         let c' := c + Nat.land im 1
         if Nat.ble 7 c' then none
         else match ih (Nat.shiftRight im 1) with | none => none | some rs => some (c' :: rs)) cs im),
  (fun m bit os => List.rec (motive:=fun _ => Nat → List Nat) (fun _ => []) (fun o _ ih m => (if Nat.beq (Nat.land m 1) 1 then Nat.lor o bit else o) :: ih (Nat.shiftRight m 1)) os m))),
  (((
   fun pa bit mv im rps pds =>
     List.rec (motive:=fun _ => List Nat → List Nat × List Nat) (fun _ => ([],[]))
       (fun rp _ ih pds =>
         match pds with
         | [] => ([],[])
         | pd :: pds =>
           let (_gn, _fP) := ih pds
           if Nat.beq (Nat.land rp pa) pa && Nat.ble rp (2 * pa) && Nat.beq (Nat.land im rp) rp then
             (Nat.lor rp bit :: _gn,Nat.lor pd mv :: _fP)
           else (_gn,_fP)) rps pds),
  (
   fun bit mv im a bs rps pds trs tds =>
       List.rec (motive:=fun _ => Nat → List Nat → List Nat → List Nat → List Nat → List Nat × List Nat × List Nat × List Nat)
         (fun _ rps pds trs tds => (rps,pds,trs,tds))
         (fun ba _ ih a rps pds trs tds =>
           if Nat.beq (Nat.land (Nat.shiftRight im a) 1) 0 then ih (a+1) rps pds trs tds
           else
             let pa := Nat.shiftLeft 1 a
             let (_g4, _gS) := _P0.2.1.2.1.1 pa bit mv im rps pds
             ih (a+1) (Nat.lor pa bit :: rps) (Nat.lor ba mv :: pds) (_g4 ++ trs) (_gS ++ tds)) bs a rps pds trs tds)),
  ((
   fun n full r ms nb no rps pds trs tds =>
       List.rec (motive:=fun _ => Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat × List Nat × List Nat × List Nat × List Nat × List Nat)
         (fun _ nb no rps pds trs tds => (nb,no,rps,pds,trs,tds))
         (fun m _ ih r nb no rps pds trs tds =>
           let vid := n + r
           let bit := Nat.shiftLeft 1 vid
           let mv := Nat.lor m bit
           let im := Nat.lor (Nat.xor full m) (Nat.shiftLeft ((Nat.shiftLeft 1 r) - 1) n)
           let (rps', pds', trs', tds') := _P0.2.1.2.1.2 bit mv im 0 nb rps pds trs tds
           let no' := _P0.2.1.1.2.2 m bit (no.take n) ++ (no.drop n) ++ [0]
           let nb' := nb ++ [mv]
           ih (r+1) nb' no' rps' pds' trs' tds') ms r nb no rps pds trs tds),
  ((fun rem rps => List.rec (motive:=fun _ => Bool) false (fun rp _ ih => if Nat.beq (Nat.land rem rp) rp then true else ih) rps),
  (fun xs => List.rec (motive:=fun _ => List (List Nat)) [] (fun a as_ ih => (a :: as_).map (fun b => [a,b]) ++ ih) xs))))),
  ((((fun a xs => List.rec (motive:=fun _ => List (List Nat)) [] (fun b bs ih => (b :: bs).map (fun c => [a,b,c]) ++ ih) xs),
  (fun xs => List.rec (motive:=fun _ => List (List Nat)) [] (fun a as_ ih => _P0.2.2.1.1.1 a (a :: as_) ++ ih) xs)),
  ((fun _fN _ff _e0 => _fN.map (fun a => [a]) ++ _P0.2.1.2.2.2.2 _ff ++ _P0.2.2.1.1.2 _e0),
  (fun i cs acc => List.rec (motive:=fun _ => Nat → Nat → Nat) (fun _ a => a) (fun c _ ih i a => ih (i+1) (if Nat.beq c 6 then Nat.lor a (Nat.shiftLeft 1 i) else a)) cs i acc))),
  (((fun rB s0 s1 s2 => if Nat.beq rB 0 then s0 else if Nat.beq rB 1 then s0+s1 else s0+s1+s2),
  (
   fun (nb rps pds trs tds:List Nat) (_aE:Nat → Nat → Prop) =>
       let n := nb.length
       rps.length=pds.length ∧
       (∀ idx < rps.length, ∃ b a,b < a∧a < n∧_aE b a ∧
         _P0.1.1.1.1.2 rps idx=Nat.lor (Nat.shiftLeft 1 b) (Nat.shiftLeft 1 a) ∧
         _P0.1.1.1.1.2 pds idx=Nat.lor (_P0.1.1.1.1.2 nb b) (_P0.1.1.1.1.2 nb a)) ∧
       (∀ b a,b < a → a < n → _aE b a →
         ∃ idx < rps.length,
           _P0.1.1.1.1.2 rps idx=Nat.lor (Nat.shiftLeft 1 b) (Nat.shiftLeft 1 a) ∧
           _P0.1.1.1.1.2 pds idx=Nat.lor (_P0.1.1.1.1.2 nb b) (_P0.1.1.1.1.2 nb a)) ∧
       (∀ t ∈ trs, ∃ c b a,c < b∧b < a∧a < n∧_aE c b∧_aE c a∧_aE b a ∧
         t=Nat.lor (Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 b)) (Nat.shiftLeft 1 a)) ∧
       (∀ td ∈ tds, ∃ c b a,c < b∧b < a∧a < n∧_aE c b∧_aE c a∧_aE b a ∧
         td=Nat.lor (Nat.lor (_P0.1.1.1.1.2 nb c) (_P0.1.1.1.1.2 nb b)) (_P0.1.1.1.1.2 nb a)) ∧
       (∀ c b a,c < b → b < a → a < n → _aE c b → _aE c a → _aE b a →
         Nat.lor (Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 b)) (Nat.shiftLeft 1 a) ∈ trs ∧
         Nat.lor (Nat.lor (_P0.1.1.1.1.2 nb c) (_P0.1.1.1.1.2 nb b)) (_P0.1.1.1.1.2 nb a) ∈ tds))),
  ((
   fun below pds tds =>
     match _P0.1.1.2.1.2 (0 :: (below ++ pds ++ tds)) with | _ :: ds => ds | [] => []),
  ((
   fun lk r b =>
     let n := b.length
     let l1 := (List.range n).filter (fun i =>
       Nat.ble 2 i && Nat.ble (Nat.xor (_P0.1.1.1.1.2 b i) (Nat.shiftLeft 1 i)+1) 4)
     let _e8 := if Nat.beq r 1 then 2 else 2 + l1.length
     let lrIn := if Nat.beq r 1 then l1 else
       (List.range n).filter (fun i =>
         Nat.ble _e8 i && Nat.ble (Nat.xor (_P0.1.1.1.1.2 b i) (Nat.shiftLeft 1 i)+1) (Nat.shiftLeft 1 _e8))
     let cIn := lrIn.length
     let _dI := n - _e8
     let incB (i : Nat) : Nat :=
       ((List.range n).filter (fun j =>
         !Nat.beq j i &&
         Nat.beq (Nat.land (Nat.shiftRight (_P0.1.1.1.1.2 b i) j) 1) 0 &&
         Nat.beq (Nat.land (Nat.shiftRight (_P0.1.1.1.1.2 b j) i) 1) 0)).length
     let _g5 := if Nat.beq lk 1 && Nat.beq r 1 then 2 else 3
     (List.range (_g5+1 - cIn)).all fun k =>
       if (Nat.ble 1 k && Nat.ble 7 (_dI+k - 1)) ||
          (Nat.beq lk 2 && Nat.beq r 1 && Nat.ble 1 k) ||
          lrIn.any (fun y => Nat.ble 7 (incB y+k)) then true
       else
         let _gw := if Nat.ble 1 k then k * (7 - _dI - k) else 0
         let _gM := (lrIn.map (fun y => 6 - incB y - k)).sum
         Nat.ble (n+k+_gw+_gM) 16),
  (fun lk r _f9 => _f9.all (_P0.2.2.2.2.2.1 lk r)))))))))
 (_P1:((((((Q:Type) → [PartialOrder Q] → [Fintype Q] → Finset Q → ℕ) × (((Q:Type) → [PartialOrder Q] → [Fintype Q] → Q → Q → Finset Q → ℕ) × ((P:Type) → [PartialOrder P] → [Fintype P] → List (P × P) → ℕ))) × (((P:Type) → [PartialOrder P] → [Fintype P] → [DecidableEq P] → Finset P → Finset P → Finset (Finset P)) × (((P:Type) → [PartialOrder P] → ℕ → Set P) × ((P:Type) → [PartialOrder P] → ℕ → Set P)))) × ((((P:Type) → [PartialOrder P] → ℕ → Set P) × (((P:Type) → [PartialOrder P] → ℕ → Set P) × ({P:Type} → [PartialOrder P] → List P → P → ℕ))) × ((({P:Type} → [PartialOrder P] → List P → List ℕ) × ({P:Type} → [PartialOrder P] → List P → List ℕ)) × (({P:Type} → [PartialOrder P] → List P → List ℕ) × ({α : Type} → (α → α → Prop) → α → List α → List α))))) × (((({α : Type} → (α → α → Prop) → List α → List α) × (({P:Type} → [Fintype P] → (P → P → Prop) → Set P → List P) × ({P:Type} → [PartialOrder P] → List P → (P → P → Prop) → P → P → Prop))) × (((P:Type) → [PartialOrder P] → [Fintype P] → (P → P → Prop) → ℕ → ℕ → (List P × List P)) × (((P:Type) → [PartialOrder P] → [Fintype P] → (P → P → Prop) → ℕ → ℕ → List P) × ((P:Type) → [PartialOrder P] → [Fintype P] → (P → P → Prop) → ℕ → ℕ → List P)))) × ((((P:Type) → [PartialOrder P] → [Fintype P] → (P → P → Prop) → ℕ → List P) × ((ℕ → (P:Type) → [PartialOrder P] → [Fintype P] → Prop) × ({P:Type} → List P → (P → P → Prop) → ℕ → List ℕ))) × ((({P:Type} → List P → ℕ → Finset P) × ({P:Type} → [PartialOrder P] → [Fintype P] → List P → ℕ → ℕ)) × (({P:Type} → [PartialOrder P] → [Fintype P] → List P → ℕ → ℕ → ℕ → ℕ) × ({α : Type} → List α → (α → Bool) → List Nat)))))))
 (_H1:@Eq (((((((Q:Type) → [PartialOrder Q] → [Fintype Q] → Finset Q → ℕ) × (((Q:Type) → [PartialOrder Q] → [Fintype Q] → Q → Q → Finset Q → ℕ) × ((P:Type) → [PartialOrder P] → [Fintype P] → List (P × P) → ℕ))) × (((P:Type) → [PartialOrder P] → [Fintype P] → [DecidableEq P] → Finset P → Finset P → Finset (Finset P)) × (((P:Type) → [PartialOrder P] → ℕ → Set P) × ((P:Type) → [PartialOrder P] → ℕ → Set P)))) × ((((P:Type) → [PartialOrder P] → ℕ → Set P) × (((P:Type) → [PartialOrder P] → ℕ → Set P) × ({P:Type} → [PartialOrder P] → List P → P → ℕ))) × ((({P:Type} → [PartialOrder P] → List P → List ℕ) × ({P:Type} → [PartialOrder P] → List P → List ℕ)) × (({P:Type} → [PartialOrder P] → List P → List ℕ) × ({α : Type} → (α → α → Prop) → α → List α → List α))))) × (((({α : Type} → (α → α → Prop) → List α → List α) × (({P:Type} → [Fintype P] → (P → P → Prop) → Set P → List P) × ({P:Type} → [PartialOrder P] → List P → (P → P → Prop) → P → P → Prop))) × (((P:Type) → [PartialOrder P] → [Fintype P] → (P → P → Prop) → ℕ → ℕ → (List P × List P)) × (((P:Type) → [PartialOrder P] → [Fintype P] → (P → P → Prop) → ℕ → ℕ → List P) × ((P:Type) → [PartialOrder P] → [Fintype P] → (P → P → Prop) → ℕ → ℕ → List P)))) × ((((P:Type) → [PartialOrder P] → [Fintype P] → (P → P → Prop) → ℕ → List P) × ((ℕ → (P:Type) → [PartialOrder P] → [Fintype P] → Prop) × ({P:Type} → List P → (P → P → Prop) → ℕ → List ℕ))) × ((({P:Type} → List P → ℕ → Finset P) × ({P:Type} → [PartialOrder P] → [Fintype P] → List P → ℕ → ℕ)) × (({P:Type} → [PartialOrder P] → [Fintype P] → List P → ℕ → ℕ → ℕ → ℕ) × ({α : Type} → List α → (α → Bool) → List Nat))))))) _P1
  (((((fun Q _ _ D => Nat.card {σ : ↥D ≃ Fin D.card // StrictMono σ}),
  ((
   fun Q _ _ u v D => by
       classical
       exact if hu:u ∈ D then
         (if hv:v ∈ D then Nat.card {σ : ↥D ≃ Fin D.card // StrictMono σ ∧ σ ⟨u,hu⟩ < σ ⟨v,hv⟩} else _P1.1.1.1.1 Q D)
       else 0),
  (fun P _ _ _ck => Nat.card {σ : P ≃ Fin (Fintype.card P) // (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _ck, σ c.1 < σ c.2}))),
  ((
   fun P _ _ _ H B => by classical exact H.powerset.filter (fun M => B ⊆ M ∧ ∀ x ∈ M, ∀ z ∈ H, z ≤ x → z ∈ M)),
  ((
   fun P _ t => Nat.rec (motive:=fun _ => Set P) Set.univ (fun _ s => s \ {x ∈ s | ∀ z ∈ s, ¬ z < x}) t),
  (
   fun P _ t => {x ∈ _P1.1.1.2.2.1 P t | ∀ z ∈ _P1.1.1.2.2.1 P t, ¬ z < x})))),
  (((
   fun P _ r => {x:P | ∃ q ≤ r,x ∈ _P1.1.1.2.2.2 P q}),
  ((
   fun P _ r => {w:P | w ∈ _P1.1.2.1.1 P r ∨ ¬ (∀ x ∈ _P1.1.2.1.1 P r,x < w)}),
  (
   fun {P} _ _a w => by
       classical
       exact ∑ i ∈ (Finset.range _a.length).filter (fun i => ∃ hi:i < _a.length,_a[i] < w),2 ^ i))),
  (((
   fun {P} _ _a => by
       classical
       exact (List.range _a.length).map fun j =>
         ∑ i ∈ (Finset.range _a.length).filter (fun i => ∃ (hi:i < _a.length) (hj:j < _a.length),_a[i] ≤ _a[j]),2 ^ i),
  (
   fun {P} _ _a => by
       classical
       exact (List.range _a.length).map fun i =>
         ∑ j ∈ (Finset.range _a.length).filter (fun j => ∃ (hi:i < _a.length) (hj:j < _a.length),_a[i] < _a[j]),2 ^ j)),
  ((
   fun {P} _ _a => by
       classical
       exact (List.range _a.length).map fun i =>
         ((Finset.range _a.length).filter (fun j => ∃ (hi:i < _a.length) (hj:j < _a.length), ¬ _a[i] ≤ _a[j] ∧ ¬ _a[j] ≤ _a[i])).card),
  (
   fun {α} r x ys => List.rec (motive := fun _ => List α) [x] (fun y ys ih => by classical exact if r x y then x :: y :: ys else y :: ih) ys))))),
  ((((fun {α} r xs => List.rec (motive:=fun _ => List α) [] (fun x _ ih => _P1.1.2.2.2.2 r x ih) xs),
  ((
   fun {P} _ r S => by classical exact _P1.2.1.1.1 r S.toFinset.toList),
  (fun {P} _ _a _f a b => _P1.1.2.1.2.2 _a a < _P1.1.2.1.2.2 _a b∨(_P1.1.2.1.2.2 _a a=_P1.1.2.1.2.2 _a b∧_f a b)))),
  ((
   fun P _ _ _f r t =>
       Nat.rec (motive:=fun _ => List P × List P)
         (let l0 := _P1.2.1.1.2.1 _f (_P1.1.1.2.2.2 P 0); (l0, l0))
         (fun u _gx =>
           let prev := _gx.2
           let lt1 := _P1.2.1.1.2.1 (_P1.2.1.1.2.2 prev _f) (_P1.1.1.2.2.2 P (u + 1) ∩ _P1.1.2.1.2.1 P r)
           (lt1,prev ++ lt1)) t),
  ((fun P _ _ _f r t => (_P1.2.1.2.1 P _f r t).1),
  (fun P _ _ _f r t => (_P1.2.1.2.1 P _f r t).2)))),
  (((fun P _ _ _f r => _P1.2.1.2.2.2 P _f r (Fintype.card P)),
  ((
   fun lk P _ _ =>
       let M0 : Set P := {x : P | ∀ z : P, ¬ z < x}
       let M1 : Set P := {y : P | y ∉ M0 ∧ ∀ z : P, z ∉ M0 → ¬ z < y}
       if lk=0 then M0.ncard=3
       else if lk=1 then M0.ncard=2∧M1.ncard≤2
       else if lk=2 then M0.ncard=2∧M1.ncard=3 ∧ ¬ (∃ y ∈ M1, ∀ x ∈ M0,x < y)
       else if lk=3 then M0.ncard=2∧M1.ncard=3∧(∃ y ∈ M1, ∀ x ∈ M0,x < y) ∧
         (∀ x ∈ M0,({z:P | ¬ x ≤ z ∧ ¬ z ≤ x}:Set P).ncard≤3)
       else if lk=4 then M0.ncard=2∧M1.ncard=3∧(∃ y ∈ M1, ∀ x ∈ M0,x < y) ∧
         (∀ x ∈ M0,({z:P | ¬ x ≤ z ∧ ¬ z ≤ x}:Set P).ncard≤4) ∧
         (∃ x ∈ M0,4≤({z:P | ¬ x ≤ z ∧ ¬ z ≤ x}:Set P).ncard)
       else M0.ncard=2∧M1.ncard=3∧(∃ y ∈ M1, ∀ x ∈ M0,x < y) ∧
         (∃ x ∈ M0,5≤({z:P | ¬ x ≤ z ∧ ¬ z ≤ x}:Set P).ncard)),
  (fun {P} _a _f _j => _P1.2.1.1.1 (fun i j => ∃ (hi:i < _a.length) (hj:j < _a.length),_f _a[i] _a[j]) (List.range _j)))),
  (((
   fun {P} _a M => by
       classical
       exact ((Finset.range _a.length).filter (fun i => M.testBit i=true)).biUnion
         (fun i => if hi:i < _a.length then {_a[i]} else ∅)),
  (fun {P} _ _ _a M => _P1.1.1.1.1 P (_P1.2.2.2.1.1 _a M))),
  ((fun {P} _ _ _a u v M => if hu:u < _a.length then if hv:v < _a.length then _P1.1.1.1.2.1 P _a[u] _a[v] (_P1.2.2.2.1.1 _a M) else 0 else 0),
  (fun {α} l p => (List.range l.length).filter (fun i => if hi:i < l.length then p l[i] else false)))))))) :
 (((((((∀ (a:Nat) (l:List Nat),a ∈ _P0.1.1.2.1.2 l ↔ a ∈ l) ∧
  ((∀ (l:List Nat),(_P0.1.1.2.1.2 l).Pairwise (· < ·)) ∧
  (∀ (below pds tds:List Nat),(_P0.2.2.2.2.1 below pds tds).Pairwise (· < ·)∧(∀ D ∈ _P0.2.2.2.2.1 below pds tds,0 < D)∧(∀ M:Nat,M ∈ (0 :: _P0.2.2.2.2.1 below pds tds) ↔ M=0∨M ∈ below ++ pds ++ tds)))) ∧
  ((∀ {α β : Type} (_cs:Finset α) (α_w W : α → ℕ) (_cV : β → α → ℕ) (E:ℕ) (C1 : β → ℕ) (hE_pos:0 < E) (hE_eq:E = ∑ M ∈ _cs, α_w M * W M) (p : β) (hC:C1 p = ∑ M ∈ _cs, α_w M * _cV p M) (hW:∀ M ∈ _cs,W M≤3 * _cV p M),E≤3 * C1 p) ∧
  ((∀ {α β : Type} (_cs:Finset α) (α_w W : α → ℕ) (_cV : β → α → ℕ) (E:ℕ) (C1 : β → ℕ) (hE_pos:0 < E) (hE_eq:E = ∑ M ∈ _cs, α_w M * W M) (p : β) (hC:C1 p = ∑ M ∈ _cs, α_w M * _cV p M) (hW:∀ M ∈ _cs,3 * _cV p M≤2 * W M),3 * C1 p≤2 * E) ∧
  (∀ {α β : Type} (_cs:Finset α) (α_w W : α → ℕ) (_cV : β → α → ℕ) (E:ℕ) (C1 : β → ℕ) (hE_pos:0 < E) (hE_eq:E = ∑ M ∈ _cs, α_w M * W M) (_eb:List (β × ℕ)) (_fg:0 < (_eb.map Prod.snd).sum) (hC:∀ pw ∈ _eb,C1 pw.1 = ∑ M ∈ _cs, α_w M * _cV pw.1 M) (hbad:∀ pw ∈ _eb,2 * E < 3 * C1 pw.1) (hcols:∀ M ∈ _cs,(_eb.map (fun pw => 3 * pw.2 * _cV pw.1 M)).sum≤2 * (_eb.map Prod.snd).sum * W M),False)))) ∧
  (((∀ (l:List Nat) (i:Nat) (hi:i < l.length),_P0.1.1.1.1.2 l i=l[i]) ∧
  ((∀ (l1 l2:List Nat) (i:Nat) (hi:l1.length ≤ i),_P0.1.1.1.1.2 (l1 ++ l2) i=_P0.1.1.1.1.2 l2 (i - l1.length)) ∧
  (∀ {α : Type} (f : α → Nat) (l:List α) (i:Nat) (hi:i < l.length),_P0.1.1.1.1.2 (l.map f) i=f l[i]))) ∧
  ((∀ (x:List Nat) (ls:List (List Nat)),_P0.1.1.1.2.2 x ls=true ↔ x ∈ ls) ∧
  ((∀ (k s:Nat),(_P0.1.2.1.1.1 k s).length=k) ∧
  (∀ (k s x:Nat),x ∈ _P0.1.2.1.1.1 k s ↔ s ≤ x∧x < s+k))))) ∧
  ((((∀ (k s i:Nat) (hi:i < (_P0.1.2.1.1.1 k s).length),(_P0.1.2.1.1.1 k s)[i]=s+i) ∧
  ((∀ (below:List Nat) (mask:Nat),_P0.1.1.2.2.2.2 below mask=true ↔ ∀ i < below.length, ∀ j < below.length,mask.testBit i=true → mask.testBit j=true → i ≠ j → ((_P0.1.1.1.1.2 below j).testBit i=true∨(_P0.1.1.1.1.2 below i).testBit j=true)) ∧
  (∀ (u v:Nat) (l:List Nat) (_ah:l.Nodup) (h:_P0.2.1.1.1.1 u v l=true),u ∈ l∧v ∈ l∧u ≠ v))) ∧
  ((∀ (u v:Nat) (pref suf:List Nat) (_ah:(pref ++ v :: suf).Nodup),_P0.2.1.1.1.1 u v (pref ++ v :: suf)=true ↔ u ∈ pref) ∧
  ((∀ (rB s0 s1 s2 _j:Nat) (below:List Nat),(_P0.1.2.1.2.1 rB s0 s1 s2 _j below).length=_j) ∧
  (∀ (rem:Nat) (rps:List Nat),_P0.2.1.2.2.2.1 rem rps=true ↔ ∃ rp ∈ rps,Nat.land rem rp=rp)))) ∧
  (((∀ (_fN _ff _e0:List Nat) (a:Nat) (ha:a ∈ _fN),[a] ∈ _P0.2.2.1.2.1 _fN _ff _e0) ∧
  ((∀ (_fN _ff _e0:List Nat) (a b:Nat) (hpw:_ff.Pairwise (· < ·)) (ha:a ∈ _ff) (hb:b ∈ _ff) (hab:a ≤ b),[a,b] ∈ _P0.2.2.1.2.1 _fN _ff _e0) ∧
  (∀ (_fN _ff _e0:List Nat) (a b c:Nat) (hpw:_e0.Pairwise (· < ·)) (ha:a ∈ _e0) (hb:b ∈ _e0) (hc:c ∈ _e0) (hab:a ≤ b) (hbc:b ≤ c),[a,b,c] ∈ _P0.2.2.1.2.1 _fN _ff _e0))) ∧
  (((∀ (_j:Nat) (req:List Nat) (perm:List Nat),perm ∈ _P0.1.2.1.2.2 _j _j req 0 ↔ perm.length=_j∧perm.Nodup∧(∀ v ∈ perm,v < _j)∧(∀ u, ∀ v < _j,(_P0.1.1.1.1.2 req v).testBit u=true → _P0.2.1.1.1.1 u v perm=true)) ∧
  (∀ (rB s0 s1 s2 _j:Nat) (below:List Nat) (v:Nat) (hv:v < _j),_P0.1.1.1.1.2 (_P0.1.2.1.2.1 rB s0 s1 s2 _j below) v < Nat.shiftLeft 1 _j)) ∧
  ((∀ (cs:List Nat) (j:Nat),(_P0.2.2.1.2.2 0 cs 0).testBit j=decide (j < cs.length∧_P0.1.1.1.1.2 cs j=6)) ∧
  (∀ (full:Nat) (below _av _dP perm:List Nat) (_ah:perm.Nodup),
   _P0.2.1.1.1.2 full below _av _dP perm=true ↔
     ∀ u v,_P0.2.1.1.1.1 u v perm=true →
       (_P0.1.1.1.1.2 below v).testBit u=false →
       let dm := Nat.land (_P0.1.1.1.1.2 _av v) (Nat.xor full (_P0.1.1.1.1.2 _av u))
       let dp := Nat.land (_P0.1.1.1.1.2 _dP u) (Nat.xor full (_P0.1.1.1.1.2 _dP v))
       2 ≤ _P0.1.1.1.1.1 dm+_P0.1.1.1.1.1 dp ∧
       ¬ (dm=0∧_P0.1.1.2.2.2.2 below dp=true) ∧
       ¬ (dp=0∧_P0.1.1.2.2.2.2 below dm=true))))))) ∧
  (((((∀ (P:Type) [PartialOrder P] [Fintype P]
     (_du :
       let count (_ck : List (P × P)) :=
         Nat.card {σ : P ≃ Fin (Fintype.card P) //
           (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _ck, σ c.1 < σ c.2}
       ¬ (∃ x y u v:P,x ≠ y∧u ≠ v ∧
         ∀ p ∈ [(x,y),(y,x)], ∀ q ∈ [(u,v),(v,u)],
           count [p]+count [p,q] ≤ count []))
     (_hl :
       let ext : Finset (P ≃ Fin (Fintype.card P)) := by
         classical
         exact Finset.univ.filter (fun rank => StrictMono rank)
       ¬ (∃ x y:P,x ≠ y ∧
         1 / 3≤((ext.filter (fun r => r x < r y)).card:ℚ) / ext.card ∧
         ((ext.filter (fun r => r x < r y)).card:ℚ) / ext.card≤2 / 3)),
   let count (_ck : List (P × P)) :=
     Nat.card {σ : P ≃ Fin (Fintype.card P) //
       (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _ck, σ c.1 < σ c.2}
   let _f (x y : P) : Prop := 2 * count [] < 3 * count [(x, y)]
   0 < count [] ∧
   (∀ x:P, ¬ _f x x) ∧
   (∀ x y:P,x ≠ y → _f x y∨_f y x) ∧
   (∀ x y z:P,_f x y → _f y z → _f x z) ∧
   (∀ x y:P,x < y → _f x y)) ∧
  ((∀ (P:Type) [PartialOrder P] [Fintype P]
     (_du :
       let count (_ck : List (P × P)) :=
         Nat.card {σ : P ≃ Fin (Fintype.card P) //
           (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _ck, σ c.1 < σ c.2}
       ¬ (∃ x y u v:P,x ≠ y∧u ≠ v ∧
         ∀ p ∈ [(x,y),(y,x)], ∀ q ∈ [(u,v),(v,u)],
           count [p]+count [p,q] ≤ count []))
     (u v:P)
     (hprec :
       let count (_ck : List (P × P)) :=
         Nat.card {σ : P ≃ Fin (Fintype.card P) //
           (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _ck, σ c.1 < σ c.2}
       0 < count []∧2 * count [] < 3 * count [(u,v)])
     (hnuv:¬ u ≤ v) (hnvu:¬ v ≤ u),
   ¬ ((∀ a:P,a < v → a < u) ∧
      (∀ a b:P,u < a → ¬ v < a → u < b → ¬ v < b → a ≤ b∨b ≤ a)) ∧
   ¬ ((∀ a:P,u < a → v < a) ∧
      (∀ a b:P,a < v → ¬ a < u → b < v → ¬ b < u → a ≤ b∨b ≤ a)) ∧
   2≤({a:P | a < v ∧ ¬ a < u}:Set P).ncard +
       ({a:P | u < a ∧ ¬ v < a}:Set P).ncard) ∧
  (∀ (P:Type) [PartialOrder P] [Fintype P] [DecidableEq P] (H B M:Finset P),M ∈ _P1.1.1.2.1 P H B ↔ M ⊆ H∧B ⊆ M ∧ ∀ x ∈ M, ∀ z ∈ H,z ≤ x → z ∈ M))) ∧
  ((∀ (P:Type) [PartialOrder P] [Fintype P],_P1.1.1.1.2.2 P []=Nat.card {σ : P ≃ Fin (Fintype.card P) // StrictMono σ}) ∧
  ((∀ (P:Type) [PartialOrder P] [Fintype P] (u v:P),_P1.1.1.1.2.2 P [(u,v)]=Nat.card {σ : P ≃ Fin (Fintype.card P) // StrictMono σ ∧ σ u < σ v}) ∧
  (∀ (P:Type) [PartialOrder P],
   _P1.1.1.2.2.2 P 0={x:P | ∀ z:P, ¬ z < x})))) ∧
  (((∀ (P:Type) [PartialOrder P],
   _P1.1.1.2.2.2 P 1 =
     {y:P | y ∉ _P1.1.1.2.2.2 P 0 ∧
       ∀ z:P,z ∉ _P1.1.1.2.2.2 P 0 → ¬ z < y}) ∧
  ((∀ (P:Type) [PartialOrder P] {t₁ t₂ : ℕ} (hne:t₁ ≠ t₂),Disjoint (_P1.1.1.2.2.2 P t₁) (_P1.1.1.2.2.2 P t₂)) ∧
  (∀ (P:Type) [PartialOrder P] (t:ℕ),(_P1.1.1.2.2.2 P t).Pairwise (fun a b => ¬ a ≤ b)))) ∧
  ((∀ (P:Type) [PartialOrder P] [Fintype P] (_gv:∀ s:Finset P,(s:Set P).Pairwise (fun a b => ¬ a ≤ b) → s.card≤3) (t:ℕ),(_P1.1.1.2.2.2 P t).ncard≤3) ∧
  ((∀ (P:Type) [PartialOrder P] [Fintype P] (t:ℕ), ∀ y ∈ _P1.1.1.2.2.2 P (t+1), ∃ x ∈ _P1.1.1.2.2.2 P t,x < y) ∧
  (∀ (P:Type) [PartialOrder P] [Fintype P] (x:P), ∃ t < Fintype.card P,x ∈ _P1.1.1.2.2.2 P t))))) ∧
  ((((∀ (P:Type) [PartialOrder P] [Fintype P] {t₁ t₂ : ℕ} {x y:P} (hx:x ∈ _P1.1.1.2.2.2 P t₁) (hy:y ∈ _P1.1.1.2.2.2 P t₂) (hxy:x < y),t₁ < t₂) ∧
  ((∀ (P:Type) [PartialOrder P] [Fintype P] (r:ℕ), ∀ x ∈ _P1.1.2.1.1 P r, ∀ z:P,z ≤ x → z ∈ _P1.1.2.1.1 P r) ∧
  (∀ (P:Type) [PartialOrder P] [Fintype P] (r:ℕ), ∀ x ∈ _P1.1.2.1.2.1 P r, ∀ z:P,z ≤ x → z ∈ _P1.1.2.1.2.1 P r))) ∧
  ((∀ (P:Type) [PartialOrder P] (r:ℕ),_P1.1.2.1.1 P r ⊆ _P1.1.2.1.2.1 P r) ∧
  ((∀ (P:Type) [PartialOrder P] (r:ℕ), ∀ x ∈ _P1.1.2.1.1 P r, ∀ z:P,z ∉ _P1.1.2.1.2.1 P r → x < z) ∧
  (∀ (P:Type) [PartialOrder P] [Fintype P] (_e6:¬ ∃ L:Set P,L.Nonempty∧(∃ y,y ∉ L) ∧ ∀ x ∈ L, ∀ y ∉ L,x < y) (rigid:∀ (e:P ≃o P) (x:P),e x=x) (_f4:∃ s:Finset P,(s:Set P).Pairwise (fun a b => ¬ a ≤ b)∧s.card=3 ∧ ∀ t:Finset P,(t:Set P).Pairwise (fun a b => ¬ a ≤ b) → t.card≤3),(_P1.1.1.2.2.2 P 1 ∩ _P1.1.2.1.2.1 P 0).Nonempty)))) ∧
  (((∀ (P:Type) [PartialOrder P] [Fintype P] (rigid:∀ (e:P ≃o P) (x:P),e x=x) (_f4:∃ s:Finset P,(s:Set P).Pairwise (fun a b => ¬ a ≤ b)∧s.card=3 ∧ ∀ t:Finset P,(t:Set P).Pairwise (fun a b => ¬ a ≤ b) → t.card≤3) (_eZ:¬ (∃ x y:P,x ≠ y∧(∀ k:P,k < x ↔ k < y) ∧ ∀ p ∈ [(x,y),(y,x)], ∀ a b:P,p.1 < a → ¬ p.2 < a → p.1 < b → ¬ p.2 < b → a < b∨a=b∨b < a)) (hM0:(_P1.1.1.2.2.2 P 0).ncard=2),(_P1.1.1.2.2.2 P 1).Nonempty∧(_P1.1.1.2.2.2 P 2).Nonempty) ∧
  ((∀ (P:Type) [PartialOrder P] [Fintype P] (r t:ℕ) (_el:_P1.1.1.2.2.2 P t ∩ _P1.1.2.1.2.1 P r = ∅), ∀ s ≥ t,_P1.1.1.2.2.2 P s ∩ _P1.1.2.1.2.1 P r = ∅) ∧
  (∀ {P:Type} [PartialOrder P] (_a:List P) (w:P),_P1.1.2.1.2.2 _a w < 2 ^ _a.length))) ∧
  (((∀ {P:Type} [Fintype P] (r:P → P → Prop) (S:Set P) (x:P),x ∈ _P1.2.1.1.2.1 r S ↔ x ∈ S) ∧
  (∀ {P:Type} [Fintype P] (r:P → P → Prop) (S:Set P),(_P1.2.1.1.2.1 r S).Nodup)) ∧
  ((∀ {P:Type} [PartialOrder P] (_a:List P),(_P1.1.2.2.1.1 _a).length=_a.length) ∧
  (∀ {P:Type} [PartialOrder P] (_a:List P),(_P1.1.2.2.1.2 _a).length=_a.length))))))) ∧
  ((((((∀ {P:Type} [PartialOrder P] (_a:List P),(_P1.1.2.2.2.1 _a).length=_a.length) ∧
  ((∀ (P:Type) [PartialOrder P] [Fintype P]
     (hM0:(_P1.1.1.2.2.2 P 0).ncard=3)
     (_d8:∀ x:P,({y:P | ¬ x ≤ y ∧ ¬ y ≤ x}:Set P).ncard≤6),
   (_P1.1.2.1.2.1 P 0).ncard≤15) ∧
  (∀ (P:Type) [PartialOrder P] [Fintype P]
     (hM0:(_P1.1.1.2.2.2 P 0).ncard=2)
     (_d8:∀ x:P,({y:P | ¬ x ≤ y ∧ ¬ y ≤ x}:Set P).ncard≤6),
   (_P1.1.2.1.2.1 P 0).ncard≤12))) ∧
  ((∀ {P:Type} [PartialOrder P] (_a:List P)
     (w:P) (i:ℕ),
   (_P1.1.2.1.2.2 _a w).testBit i =
     (by classical exact decide (∃ hi : i < _a.length, _a[i] < w))) ∧
  ((∀ {P:Type} [PartialOrder P] (_a:List P)
     {j:ℕ} (hj:j < _a.length) (i:ℕ),
   (_P0.1.1.1.1.2 (_P1.1.2.2.1.1 _a) j).testBit i =
     (by classical exact decide (∃ hi : i < _a.length, _a[i] ≤ _a[j]))) ∧
  (∀ {P:Type} [PartialOrder P] (_a:List P)
     {i:ℕ} (hi:i < _a.length) (j:ℕ),
   (_P0.1.1.1.1.2 (_P1.1.2.2.1.2 _a) i).testBit j =
     (by classical exact decide (∃ hj : j < _a.length, _a[i] < _a[j])))))) ∧
  (((∀ {P:Type} [Fintype P] (r:P → P → Prop) (S:Set P),(_P1.2.1.1.2.1 r S).length=S.ncard) ∧
  ((∀ {P:Type} [Fintype P] (r:P → P → Prop) (S:Set P) (_e1:∀ a ∈ S, ∀ b ∈ S,a ≠ b → r a b∨r b a) (_ct:∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,r a b → r b c → r a c),(_P1.2.1.1.2.1 r S).Pairwise r) ∧
  (∀ (P:Type) [PartialOrder P] [Fintype P] (_f:P → P → Prop) (r t:ℕ) (x:P),x ∈ _P1.2.1.2.2.2 P _f r t ↔ x ∈ _P1.1.2.1.1 P t ∩ _P1.1.2.1.2.1 P r))) ∧
  ((∀ (P:Type) [PartialOrder P] [Fintype P] (_f:P → P → Prop) (r t:ℕ),(_P1.2.1.2.2.2 P _f r t).Nodup) ∧
  ((∀ (P:Type) [PartialOrder P] [Fintype P] (_f:P → P → Prop) (r:ℕ) (x:P),x ∈ _P1.2.2.1.1 P _f r ↔ x ∈ _P1.1.2.1.2.1 P r) ∧
  (∀ (P:Type) [PartialOrder P] [Fintype P] (_f:P → P → Prop) (r:ℕ),(_P1.2.2.1.1 P _f r).Nodup))))) ∧
  ((((∀ {P:Type} [PartialOrder P] [Fintype P]
     (_a:List P) (_ah:_a.Nodup) {i:ℕ} (hi:i < _a.length),
   _P0.1.1.1.1.2 (_P1.1.2.2.2.1 _a) i =
     ({z:P | z ∈ _a ∧ ¬ _a[i] ≤ z ∧ ¬ z ≤ _a[i]}:Set P).ncard) ∧
  ((∀ {P:Type} [PartialOrder P] (v1 v2:List P) (hno_le:∀ a ∈ v1, ∀ b ∈ v2, ¬ b ≤ a),(_P1.1.2.2.1.1 (v1 ++ v2)).take v1.length=_P1.1.2.2.1.1 v1) ∧
  (∀ {P:Type} [PartialOrder P] (_a:List P) (_ba:_a.length=2) (_fh:∀ i (hi:i < 2) j (hj:j < 2),i ≠ j → ¬ _a[i]'(_ba ▸ hi) ≤ _a[j]'(_ba ▸ hj)),_P1.1.2.2.1.1 _a=[1,2]∧_P1.1.2.2.1.2 _a=[0,0]∧_P1.1.2.2.2.1 _a=[1,1]∧_P0.2.2.2.1.2 [1,2] [3] [3] [] [] (fun i j => ∃ (hi:i < _a.length) (hj:j < _a.length), ¬ _a[i] ≤ _a[j] ∧ ¬ _a[j] ≤ _a[i])))) ∧
  ((∀ {P:Type} [PartialOrder P] (_a:List P) (_ba:_a.length=3) (_fh:∀ i (hi:i < 3) j (hj:j < 3),i ≠ j → ¬ _a[i]'(_ba ▸ hi) ≤ _a[j]'(_ba ▸ hj)),_P1.1.2.2.1.1 _a=[1,2,4]∧_P1.1.2.2.1.2 _a=[0,0,0]∧_P1.1.2.2.2.1 _a=[2,2,2]∧_P0.2.2.2.1.2 [1,2,4] [3,5,6] [3,5,6] [7] [7] (fun i j => ∃ (hi:i < _a.length) (hj:j < _a.length), ¬ _a[i] ≤ _a[j] ∧ ¬ _a[j] ≤ _a[i])) ∧
  ((∀ {P:Type} [PartialOrder P]
     (_a:List P) (S:Set P) [DecidablePred (· ∈ S)]
     (hdown:∀ w ∈ S, ∀ z:P,z ≤ w → z ∈ S),
   let keep := (List.range _a.length).filter
     (fun i => if hi:i < _a.length then decide (_a[i] ∈ S) else false)
   keep.Pairwise (· < ·) ∧
   (∀ w ∈ S, ∀ b,(_P1.1.2.1.2.2 _a w).testBit b=true → b ∈ keep) ∧
   (∀ w ∈ S,_P0.1.2.2.1.2 (_P1.1.2.1.2.2 _a w) 0 keep 0 =
     _P1.1.2.1.2.2 (_a.filter (fun x => decide (x ∈ S))) w)) ∧
  (∀ (P:Type) [PartialOrder P] [Fintype P] (hremap:∀ (_a:List P) (S:Set P) [DecidablePred (· ∈ S)],(∀ w ∈ S, ∀ z:P,z ≤ w → z ∈ S) → ∃ keep:List ℕ,keep.Pairwise (· < ·)∧(∀ w ∈ S, ∀ b,(_P1.1.2.1.2.2 _a w).testBit b=true → b ∈ keep)∧(∀ w ∈ S,_P0.1.2.2.1.2 (_P1.1.2.1.2.2 _a w) 0 keep 0=_P1.1.2.1.2.2 (_a.filter (fun x => decide (x ∈ S))) w)) (_f:P → P → Prop) (_gh:∀ x:P, ¬ _f x x) (_e1:∀ x y:P,x ≠ y → _f x y∨_f y x) (_ct:∀ x y z:P,_f x y → _f y z → _f x z) (r t:ℕ) [DecidablePred (· ∈ _P1.1.2.1.2.1 P (r - 1))] (hr:1 ≤ r),(_P1.2.1.2.2.2 P _f r t).filter (fun x => decide (x ∈ _P1.1.2.1.2.1 P (r - 1)))=_P1.2.1.2.2.2 P _f (r - 1) t)))) ∧
  (((∀ (P:Type) [PartialOrder P] [Fintype P] (_f:P → P → Prop) (r s t:ℕ) (hst:s ≤ t), ∃ suf:List P,_P1.2.1.2.2.2 P _f r t=_P1.2.1.2.2.2 P _f r s ++ suf ∧ ∀ a ∈ _P1.2.1.2.2.2 P _f r s, ∀ b ∈ suf, ¬ b ≤ a) ∧
  ((∀ (P:Type) [PartialOrder P] [Fintype P] (_f:P → P → Prop) (r t:ℕ) (ht:Fintype.card P ≤ t),_P1.2.1.2.2.2 P _f r t=_P1.2.2.1.1 P _f r) ∧
  (∀ (P:Type) [PartialOrder P] [Fintype P] (_f:P → P → Prop) (r s:ℕ) (hs:s ≤ r),(_P1.2.1.2.2.2 P _f r s).length=(_P1.1.2.1.1 P s).ncard))) ∧
  (((∀ (P:Type) [PartialOrder P] [Fintype P]
     (lk r:ℕ) (_f:P → P → Prop)
     (hlk:_P1.2.2.1.2.1 lk P)
     (_g6:∃ suf,_P1.2.2.1.1 P _f r=_P1.2.1.1.2.1 _f (_P1.1.1.2.2.2 P 0) ++ suf)
     (hm0:(Nat.beq lk 3 || Nat.beq lk 4 || Nat.beq lk 5)=true),
   let _a := _P1.2.2.1.1 P _f r
   let incL := _P1.1.2.2.2.1 _a
   _P0.1.2.2.2.2.1 lk (_P0.1.1.1.1.2 incL 0) (_P0.1.1.1.1.2 incL 1)=true) ∧
  (∀ (P:Type) [PartialOrder P] [Fintype P]
     (_eZ:¬ (∃ x y:P,x ≠ y∧(∀ k:P,k < x ↔ k < y) ∧
       ∀ p ∈ [(x,y),(y,x)], ∀ a b:P,p.1 < a → ¬ p.2 < a → p.1 < b → ¬ p.2 < b →
         a < b∨a=b∨b < a))
     (_f:P → P → Prop) (r _j:ℕ)
     (_bY:_j≤(_P1.2.2.1.1 P _f r).length)
     (hbMem:∀ i (hi:i < _j),(_P1.2.2.1.1 P _f r)[i]'(Nat.lt_of_lt_of_le hi _bY) ∈ _P1.1.2.1.1 P r),
   let _a := _P1.2.2.1.1 P _f r
   let below := _P1.1.2.2.1.1 _a
   let outL := _P1.1.2.2.1.2 _a
   let n := below.length
   let full := (Nat.shiftLeft 1 n) - 1
   let _av := (_P0.1.2.1.1.1 n 0).map fun i => Nat.xor (_P0.1.1.1.1.2 below i) (Nat.shiftLeft 1 i)
   ((_P0.1.2.1.1.1 _j 0).any fun x =>
     (_P0.1.2.1.1.1 (_j - (x+1)) (x+1)).any fun y =>
       Nat.beq (_P0.1.1.1.1.2 _av x) (_P0.1.1.1.1.2 _av y) &&
       _P0.1.1.2.2.2.2 below (Nat.land (_P0.1.1.1.1.2 outL x) (Nat.xor full (_P0.1.1.1.1.2 outL y))) &&
       _P0.1.1.2.2.2.2 below (Nat.land (_P0.1.1.1.1.2 outL y) (Nat.xor full (_P0.1.1.1.1.2 outL x))))=false)) ∧
  ((∀ (P:Type) [PartialOrder P] [Fintype P]
     (_d8:∀ u:P,({z:P | ¬ u ≤ z ∧ ¬ z ≤ u}:Set P).ncard≤6)
     (_gt:¬ (∃ x y:P,x ≠ y∧(∀ k:P,x < k ↔ y < k) ∧
       ∀ p ∈ [(x,y),(y,x)], ∀ a b:P,a < p.1 → ¬ a < p.2 → b < p.1 → ¬ b < p.2 →
         b < a∨a=b∨a < b))
     (_f:P → P → Prop) (r:ℕ),
   let _a := _P1.2.2.1.1 P _f r
   let below := _P1.1.2.2.1.1 _a
   let outL := _P1.1.2.2.1.2 _a
   let incL := _P1.1.2.2.2.1 _a
   let n := below.length
   let full := (Nat.shiftLeft 1 n) - 1
   let _av := (_P0.1.2.1.1.1 n 0).map fun i => Nat.xor (_P0.1.1.1.1.2 below i) (Nat.shiftLeft 1 i)
   ((_P0.1.2.1.1.1 n 0).any fun x =>
     Nat.beq (_P0.1.1.1.1.2 incL x) 6 &&
     (_P0.1.2.1.1.1 (n - (x+1)) (x+1)).any fun y =>
       Nat.beq (_P0.1.1.1.1.2 incL y) 6 &&
       Nat.beq (_P0.1.1.1.1.2 outL x) (_P0.1.1.1.1.2 outL y) &&
       _P0.1.1.2.2.2.2 below (Nat.land (_P0.1.1.1.1.2 _av x) (Nat.xor full (_P0.1.1.1.1.2 _av y))) &&
       _P0.1.1.2.2.2.2 below (Nat.land (_P0.1.1.1.1.2 _av y) (Nat.xor full (_P0.1.1.1.1.2 _av x))))=false) ∧
  (∀ (P:Type) [PartialOrder P] [Fintype P]
     (_e6:¬ ∃ L:Set P,L.Nonempty∧(∃ y,y ∉ L) ∧
       ∀ x ∈ L, ∀ y ∉ L,x < y)
     (_f:P → P → Prop) (r _j:ℕ)
     (_em:(_P1.2.2.1.1 P _f r).length≤16)
     (_bY:_j≤(_P1.2.2.1.1 P _f r).length)
     (hbMem:∀ i (hi:i < _j),
       (_P1.2.2.1.1 P _f r)[i]'(Nat.lt_of_lt_of_le hi _bY) ∈ _P1.1.2.1.1 P r),
   let _a := _P1.2.2.1.1 P _f r
   let below := _P1.1.2.2.1.1 _a
   let n := below.length
   let _eR := (Nat.shiftLeft 1 _j) - 1
   let _av := (_P0.1.2.1.1.1 n 0).map fun i =>
     Nat.xor (_P0.1.1.1.1.2 below i) (Nat.shiftLeft 1 i)
   ((_P0.1.2.1.1.1 _eR 1).any fun sm =>
     Nat.ble (_P0.1.1.1.1.1 sm+1) n &&
     (_P0.1.2.1.1.1 n 0).all fun w =>
       if Nat.beq (Nat.land (Nat.shiftRight sm w) 1) 1 then true
       else Nat.beq (Nat.land (_P0.1.1.1.1.2 _av w) sm) sm)=false)))))) ∧
  (((((∀ (P:Type) [PartialOrder P] [Fintype P]
     (_du :
       let cnt (_ck : List (P × P)) :=
         Nat.card {σ : P ≃ Fin (Fintype.card P) //
           (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _ck, σ c.1 < σ c.2}
       ¬ (∃ x y u v:P,x ≠ y∧u ≠ v ∧
         ∀ p ∈ [(x,y),(y,x)], ∀ q ∈ [(u,v),(v,u)],
           cnt [p]+cnt [p,q] ≤ cnt []))
     (_f:P → P → Prop) (r _j:ℕ)
     (_bY:_j≤(_P1.2.2.1.1 P _f r).length)
     (hbMem:∀ i (hi:i < _j),(_P1.2.2.1.1 P _f r)[i]'(Nat.lt_of_lt_of_le hi _bY) ∈ _P1.1.2.1.1 P r)
     (rps pds trs tds:List ℕ)
     (_gy:_P0.2.2.2.1.2 (_P1.1.2.2.1.1 (_P1.2.2.1.1 P _f r)) rps pds trs tds
       (fun i j => ∃ (hi:i < (_P1.2.2.1.1 P _f r).length) (hj:j < (_P1.2.2.1.1 P _f r).length),
         ¬ (_P1.2.2.1.1 P _f r)[i]≤(_P1.2.2.1.1 P _f r)[j] ∧
         ¬ (_P1.2.2.1.1 P _f r)[j]≤(_P1.2.2.1.1 P _f r)[i])),
   let _a := _P1.2.2.1.1 P _f r
   let below := _P1.1.2.2.1.1 _a
   let outL := _P1.1.2.2.1.2 _a
   let n := below.length
   let _eR := (Nat.shiftLeft 1 _j) - 1
   let _ev := _P0.1.2.1.1.1 n 0
   let _g7 := _P0.1.2.1.1.1 _j 0
   let _av := _ev.map fun i => Nat.xor (_P0.1.1.1.1.2 below i) (Nat.shiftLeft 1 i)
   (trs.any fun t =>
     if !Nat.beq (Nat.land t _eR) t then false
     else
       let tEls := _g7.filter fun i => Nat.beq (Nat.land (Nat.shiftRight t i) 1) 1
       let hasLt := _ev.any fun k =>
         Nat.beq (Nat.land (Nat.shiftRight t k) 1) 0 &&
         (tEls.any fun c =>
           Nat.beq (Nat.land (Nat.shiftRight (_P0.1.1.1.1.2 _av c) k) 1) 1 ||
           Nat.beq (Nat.land (Nat.shiftRight (_P0.1.1.1.1.2 outL c) k) 1) 1) &&
         (tEls.any fun a =>
           Nat.beq (Nat.land (Nat.shiftRight (_P0.1.1.1.1.2 _av a) k) 1) 0 &&
           Nat.beq (Nat.land (Nat.shiftRight (_P0.1.1.1.1.2 outL a) k) 1) 0 &&
           (tEls.any fun b => !Nat.beq b a && Nat.beq (Nat.land (Nat.shiftRight (_P0.1.1.1.1.2 _av b) k) 1) 0))
       let hasGt := _ev.any fun k =>
         Nat.beq (Nat.land (Nat.shiftRight t k) 1) 0 &&
         (tEls.any fun c =>
           Nat.beq (Nat.land (Nat.shiftRight (_P0.1.1.1.1.2 _av c) k) 1) 1 ||
           Nat.beq (Nat.land (Nat.shiftRight (_P0.1.1.1.1.2 outL c) k) 1) 1) &&
         (tEls.any fun a =>
           Nat.beq (Nat.land (Nat.shiftRight (_P0.1.1.1.1.2 _av a) k) 1) 0 &&
           Nat.beq (Nat.land (Nat.shiftRight (_P0.1.1.1.1.2 outL a) k) 1) 0 &&
           (tEls.any fun b => !Nat.beq b a && Nat.beq (Nat.land (Nat.shiftRight (_P0.1.1.1.1.2 outL b) k) 1) 0))
       !(hasLt && hasGt))=false) ∧
  ((∀ {P:Type} (_a:List P) (_f:P → P → Prop) (_j:ℕ)
     (_ah:_a.Nodup) (_bY:_j ≤ _a.length)
     (_gh:∀ x:P, ¬ _f x x)
     (_e1:∀ x y:P,x ≠ y → _f x y∨_f y x)
     (_ct:∀ x y z:P,_f x y → _f y z → _f x z),
   let perm := _P1.2.2.1.2.2 _a _f _j
   perm.length=_j ∧
   perm.Nodup ∧
   (∀ v ∈ perm,v < _j) ∧
   (∀ u (hu:u < _j) v (hv:v < _j),
     _P0.2.1.1.1.1 u v perm=true ↔
       _f (_a[u]'(Nat.lt_of_lt_of_le hu _bY))
            (_a[v]'(Nat.lt_of_lt_of_le hv _bY)))) ∧
  (∀ (P:Type) [PartialOrder P] [Fintype P]
     (_f:P → P → Prop)
     (_gh:∀ x:P, ¬ _f x x)
     (_e1:∀ x y:P,x ≠ y → _f x y∨_f y x)
     (_ct:∀ x y z:P,_f x y → _f y z → _f x z)
     (_go:∀ x y:P,x < y → _f x y)
     (r:ℕ) (hr:r≤2)
     (_a:List P)
     (hverts:_a=_P1.2.2.1.1 P _f r)
     (_g8:∃ suf,_a=_P1.2.1.2.2.2 P _f r 2 ++ suf)
     (_cl:_P0.2.2.2.1.1 r (_P1.1.1.2.2.2 P 0).ncard (_P1.1.1.2.2.2 P 1 ∩ _P1.1.2.1.2.1 P r).ncard (_P1.1.1.2.2.2 P 2 ∩ _P1.1.2.1.2.1 P r).ncard ≤ _a.length),
   let s0 := (_P1.1.1.2.2.2 P 0).ncard
   let s1 := (_P1.1.1.2.2.2 P 1 ∩ _P1.1.2.1.2.1 P r).ncard
   let s2 := (_P1.1.1.2.2.2 P 2 ∩ _P1.1.2.1.2.1 P r).ncard
   let _j := _P0.2.2.2.1.1 r s0 s1 s2
   ∀ perm:List ℕ,
     perm.length=_j →
     perm.Nodup →
     (∀ v ∈ perm,v < _j) →
     (∀ u (hu:u < _j) v (hv:v < _j),
       _P0.2.1.1.1.1 u v perm=true ↔
         _f (_a[u]'(Nat.lt_of_lt_of_le hu _cl)) (_a[v]'(Nat.lt_of_lt_of_le hv _cl))) →
     perm ∈ _P0.1.2.1.2.2 _j _j (_P0.1.2.1.2.1 r s0 s1 s2 _j (_P1.1.2.2.1.1 _a)) 0))) ∧
  ((∀ {P:Type} [PartialOrder P] [Fintype P] (_a:List P) (_ah:_a.Nodup) (rps pds trs tds:List ℕ) (_gy:_P0.2.2.2.1.2 (_P1.1.2.2.1.1 _a) rps pds trs tds (fun i j => ∃ (hi:i < _a.length) (hj:j < _a.length), ¬ _a[i] ≤ _a[j] ∧ ¬ _a[j] ≤ _a[i])) (u v:ℕ) (hu:u < _a.length) (hv:v < _a.length) (huv:u ≠ v),_P1.2.2.2.2.1 _a u v 0=0 ∧ ∀ D ∈ _P0.2.2.2.2.1 (_P1.1.2.2.1.1 _a) pds tds,_P1.2.2.2.2.1 _a u v D = ∑ z ∈ (Finset.range _a.length).filter (fun z => D.testBit z=true∧Nat.land D (_P0.1.1.1.1.2 (_P1.1.2.2.1.2 _a) z)=0),(_P1.2.2.2.2.1 _a u v (Nat.xor D (Nat.shiftLeft 1 z))+if z=u∧D.testBit v=false then _P1.2.2.2.1.2 _a (Nat.xor D (Nat.shiftLeft 1 z)) else 0)) ∧
  ((∀ {P:Type} [PartialOrder P] [Fintype P]
     (_a:List P) (_ah:_a.Nodup) (_em:_a.length≤16)
     (m:ℕ) (q:P → Prop)
     (_bw:∀ k,m.testBit k=true ↔ ∃ hk:k < _a.length,q _a[k]),
   _P0.1.1.1.1.1 m=({a:P | a ∈ _a∧q a}:Set P).ncard ∧
   (m=0 ↔ ({a:P | a ∈ _a∧q a}:Set P) = ∅) ∧
   (_P0.1.1.2.2.2.2 (_P1.1.2.2.1.1 _a) m=true ↔
     ∀ a ∈ ({x:P | x ∈ _a∧q x}:Set P),
       ∀ b ∈ ({x:P | x ∈ _a∧q x}:Set P),a ≤ b∨b ≤ a)) ∧
  (∀ (n full:Nat) (_bh below outL rps pds trs tds:List Nat)
     (_fO:outL.length=n) (i j:Nat) (hi:i < n+_bh.length),
   let no' := (_P0.2.1.2.2.1 n full 0 _bh below outL rps pds trs tds).2.1
   (_P0.1.1.1.1.2 no' i).testBit j =
     if i < n then
       ((_P0.1.1.1.1.2 outL i).testBit j ||
         decide (n ≤ j∧j < n+_bh.length∧(_P0.1.1.1.1.2 _bh (j - n)).testBit i=true))
     else false)))) ∧
  (((∀ {P:Type} [PartialOrder P]
     (hno_bit:∀ (n full:Nat) (_bh below outL rps pds trs tds:List Nat),
       outL.length=n → ∀ i j,i < n+_bh.length →
       (_P0.1.1.1.1.2 (_P0.2.1.2.2.1 n full 0 _bh below outL rps pds trs tds).2.1 i).testBit j =
         if i < n then
           ((_P0.1.1.1.1.2 outL i).testBit j ||
             decide (n ≤ j∧j < n+_bh.length∧(_P0.1.1.1.1.2 _bh (j - n)).testBit i=true))
         else false)
     (prev nxt:List P)
     (_dv:∀ u ∈ prev, ∀ w ∈ nxt, ¬ w ≤ u)
     (_dw:∀ i (hi:i < nxt.length) j (hj:j < nxt.length),i ≠ j → ¬ nxt[i] ≤ nxt[j])
     (rps pds trs tds:List ℕ),
   let n := prev.length
   let full := (Nat.shiftLeft 1 n) - 1
   let _bh := nxt.map (_P1.1.2.1.2.2 prev)
   let res := _P0.2.1.2.2.1 n full 0 _bh (_P1.1.2.2.1.1 prev) (_P1.1.2.2.1.2 prev) rps pds trs tds
   res.1=_P1.1.2.2.1.1 (prev ++ nxt) ∧
   res.2.1=_P1.1.2.2.1.2 (prev ++ nxt)) ∧
  ((∀ {P:Type} [PartialOrder P] [Fintype P]
     (prev nxt:List P)
     (_ah:(prev ++ nxt).Nodup)
     (_dv:∀ u ∈ prev, ∀ w ∈ nxt, ¬ w ≤ u)
     (_d8:∀ x:P,({y:P | ¬ x ≤ y ∧ ¬ y ≤ x}:Set P).ncard≤6),
   let n := prev.length
   let full := (Nat.shiftLeft 1 n) - 1
   let _bh := nxt.map (_P1.1.2.1.2.2 prev)
   _bh.foldl (fun acc m =>
     match acc with
     | none => none
     | some il => _P0.2.1.1.2.1 (Nat.xor full m) il) (some (_P1.1.2.2.2.1 prev)) =
     some ((_P1.1.2.2.2.1 (prev ++ nxt)).take n)) ∧
  (∀ (P:Type) [PartialOrder P] [Fintype P]
     (_dJ:∀ (_a:List P),_a.Nodup → _a.length≤16 →
       ∀ (m:ℕ) (q:P → Prop),
       (∀ k,m.testBit k=true ↔ ∃ hk:k < _a.length,q _a[k]) →
       _P0.1.1.1.1.1 m=({a:P | a ∈ _a∧q a}:Set P).ncard ∧
       (m=0 ↔ ({a:P | a ∈ _a∧q a}:Set P) = ∅) ∧
       (_P0.1.1.2.2.2.2 (_P1.1.2.2.1.1 _a) m=true ↔
         ∀ a ∈ ({x:P | x ∈ _a∧q x}:Set P),
           ∀ b ∈ ({x:P | x ∈ _a∧q x}:Set P),a ≤ b∨b ≤ a))
     (_du :
       let cnt (_ck : List (P × P)) :=
         Nat.card {σ : P ≃ Fin (Fintype.card P) //
           (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _ck, σ c.1 < σ c.2}
       ¬ (∃ x y u v:P,x ≠ y∧u ≠ v ∧
         ∀ p ∈ [(x,y),(y,x)], ∀ q ∈ [(u,v),(v,u)],
           cnt [p]+cnt [p,q] ≤ cnt []))
     (_f:P → P → Prop)
     (_fg:0 < _P1.1.1.1.2.2 P [])
     (_fw:∀ x y:P,_f x y ↔ 2 * _P1.1.1.1.2.2 P [] < 3 * _P1.1.1.1.2.2 P [(x,y)])
     (_go:∀ x y:P,x < y → _f x y)
     (_gh:∀ x:P, ¬ _f x x)
     (_ct:∀ x y z:P,_f x y → _f y z → _f x z)
     (r _j:ℕ)
     (_em:(_P1.2.2.1.1 P _f r).length≤16)
     (_bY:_j≤(_P1.2.2.1.1 P _f r).length)
     (hbMem:∀ i (hi:i < _j),
       (_P1.2.2.1.1 P _f r)[i]'(Nat.lt_of_lt_of_le hi _bY) ∈ _P1.1.2.1.1 P r)
     (perm:List ℕ)
     (_fQ:perm.Nodup)
     (hperm_mem:∀ v ∈ perm,v < _j)
     (hperm_ord:∀ u (hu:u < _j) v (hv:v < _j),
       _P0.2.1.1.1.1 u v perm=true ↔
         _f ((_P1.2.2.1.1 P _f r)[u]'(Nat.lt_of_lt_of_le hu _bY))
              ((_P1.2.2.1.1 P _f r)[v]'(Nat.lt_of_lt_of_le hv _bY))),
   let _a := _P1.2.2.1.1 P _f r
   let below := _P1.1.2.2.1.1 _a
   let outL := _P1.1.2.2.1.2 _a
   let n := below.length
   let full := (Nat.shiftLeft 1 n) - 1
   let _av := (_P0.1.2.1.1.1 n 0).map fun i => Nat.xor (_P0.1.1.1.1.2 below i) (Nat.shiftLeft 1 i)
   _P0.2.1.1.1.2 full below _av outL perm=true))) ∧
  ((∀ (P:Type) [PartialOrder P] [Fintype P]
     (_dJ:∀ (_a:List P),_a.Nodup → _a.length≤16 →
       ∀ (m:ℕ) (q:P → Prop),
       (∀ k,m.testBit k=true ↔ ∃ hk:k < _a.length,q _a[k]) →
       _P0.1.1.1.1.1 m=({a:P | a ∈ _a∧q a}:Set P).ncard ∧
       (m=0 ↔ ({a:P | a ∈ _a∧q a}:Set P) = ∅) ∧
       (_P0.1.1.2.2.2.2 (_P1.1.2.2.1.1 _a) m=true ↔
         ∀ a ∈ ({x:P | x ∈ _a∧q x}:Set P),
           ∀ b ∈ ({x:P | x ∈ _a∧q x}:Set P),a ≤ b∨b ≤ a))
     (_d8:∀ w:P,({z:P | ¬ w ≤ z ∧ ¬ z ≤ w}:Set P).ncard≤6)
     (_du :
       let cnt (_ck : List (P × P)) :=
         Nat.card {σ : P ≃ Fin (Fintype.card P) //
           (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _ck, σ c.1 < σ c.2}
       ¬ (∃ x y u v:P,x ≠ y∧u ≠ v ∧
         ∀ p ∈ [(x,y),(y,x)], ∀ q ∈ [(u,v),(v,u)],
           cnt [p]+cnt [p,q] ≤ cnt []))
     (_fg:0 < _P1.1.1.1.2.2 P [])
     (_f:P → P → Prop) (r _j u v:ℕ)
     (_em:(_P1.2.2.1.1 P _f r).length≤16)
     (_bY:_j≤(_P1.2.2.1.1 P _f r).length)
     (_hm:∀ i (hi:i < (_P1.2.2.1.1 P _f r).length),
       (_P1.2.2.1.1 P _f r)[i] ∈ _P1.1.2.1.1 P r ↔ i < _j)
     (hu:u < (_P1.2.2.1.1 P _f r).length)
     (hv:v < (_P1.2.2.1.1 P _f r).length)
     (hnuv:(_P0.1.1.1.1.2 (_P1.1.2.2.1.1 (_P1.2.2.1.1 P _f r)) v).testBit u=false)
     (hnvu:(_P0.1.1.1.1.2 (_P1.1.2.2.1.1 (_P1.2.2.1.1 P _f r)) u).testBit v=false)
     (hheavy:2 * _P1.1.1.1.2.2 P [] < 3 * _P1.1.1.1.2.2 P [((_P1.2.2.1.1 P _f r)[u],(_P1.2.2.1.1 P _f r)[v])]),
   let _a := _P1.2.2.1.1 P _f r
   let below := _P1.1.2.2.1.1 _a
   let outL := _P1.1.2.2.1.2 _a
   let incL := _P1.1.2.2.2.1 _a
   let full := (Nat.shiftLeft 1 below.length) - 1
   let _g9 := Nat.xor (_P0.1.1.1.1.2 below u) (Nat.shiftLeft 1 u)
   let _ha := Nat.xor (_P0.1.1.1.1.2 below v) (Nat.shiftLeft 1 v)
   let dm := Nat.land _ha (Nat.xor full _g9)
   let dp := Nat.land (_P0.1.1.1.1.2 outL u) (Nat.xor full (_P0.1.1.1.1.2 outL v))
   let slack := if v < _j then 0 else 6 - _P0.1.1.1.1.2 incL v
   2 ≤ _P0.1.1.1.1.1 dm+_P0.1.1.1.1.1 dp+slack ∧
   ¬ (slack=0∧dm=0∧_P0.1.1.2.2.2.2 below dp=true)) ∧
  ((∀ (_fx:∀ c b a:Nat,c < b →
       (((Nat.land (Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 b)) (Nat.shiftLeft 1 a)=Nat.shiftLeft 1 a ∧
          Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 b)≤2 * Nat.shiftLeft 1 a) ↔ b=a) ∧
        (∀ im:Nat,Nat.land im (Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 b)) =
          Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 b) ↔ im.testBit c=true∧im.testBit b=true)))
     (a vid mv im:Nat) (nb' rps pds:List Nat)
     (ha:a < vid)
     (_ba:rps.length=pds.length)
     (_fB:∀ idx < rps.length, ∃ c b,c < b∧(b < vid∨(b=vid∧c < a)) ∧
       _P0.1.1.1.1.2 rps idx=Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 b) ∧
       _P0.1.1.1.1.2 pds idx=Nat.lor (_P0.1.1.1.1.2 nb' c) (_P0.1.1.1.1.2 nb' b)),
   let pa := Nat.shiftLeft 1 a
   let bit := Nat.shiftLeft 1 vid
   let res := _P0.2.1.2.1.1 pa bit mv im rps pds
   (∀ t ∈ res.1, ∃ idx < rps.length, ∃ c < a,
     im.testBit c=true∧im.testBit a=true ∧
     _P0.1.1.1.1.2 rps idx=Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 a) ∧
     t=Nat.lor (Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 a)) bit) ∧
   (∀ td ∈ res.2, ∃ idx < rps.length, ∃ c < a,
     im.testBit c=true∧im.testBit a=true ∧
     _P0.1.1.1.1.2 rps idx=Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 a) ∧
     td=Nat.lor (Nat.lor (_P0.1.1.1.1.2 nb' c) (_P0.1.1.1.1.2 nb' a)) mv) ∧
   (∀ idx < rps.length, ∀ c < a,
     _P0.1.1.1.1.2 rps idx=Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 a) →
     im.testBit c=true → im.testBit a=true →
     Nat.lor (Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 a)) bit ∈ res.1 ∧
     Nat.lor (Nat.lor (_P0.1.1.1.1.2 nb' c) (_P0.1.1.1.1.2 nb' a)) mv ∈ res.2)) ∧
  (∀ {P:Type} [PartialOrder P] [Fintype P]
     (prev nxt:List P)
     (_ah:(prev ++ nxt).Nodup)
     (hprev_le16:prev.length≤16)
     (_dv:∀ u ∈ prev, ∀ w ∈ nxt, ¬ w ≤ u)
     (_dw:∀ i (hi:i < nxt.length) j (hj:j < nxt.length),
       i ≠ j → ¬ nxt[i] ≤ nxt[j]),
   let n := prev.length
   let full := (Nat.shiftLeft 1 n) - 1
   let _bh := nxt.map (_P1.1.2.1.2.2 prev)
   (_P1.1.2.2.2.1 (prev ++ nxt)).take n ++
     _bh.map (fun m => _P0.1.1.1.1.1 (Nat.xor full m)+(nxt.length - 1)) =
     _P1.1.2.2.2.1 (prev ++ nxt)))))) ∧
  ((((∀ (hpair_inj:∀ c1 b1 c2 b2:Nat,c1 < b1 → c2 < b2 →
       Nat.lor (Nat.shiftLeft 1 c1) (Nat.shiftLeft 1 b1) =
         Nat.lor (Nat.shiftLeft 1 c2) (Nat.shiftLeft 1 b2) → c1=c2∧b1=b2)
     (hscan:∀ (a vid mv im:Nat) (nb' rps pds:List Nat),
       a < vid → rps.length=pds.length →
       (∀ idx < rps.length, ∃ c b,c < b∧(b < vid∨(b=vid∧c < a)) ∧
         _P0.1.1.1.1.2 rps idx=Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 b) ∧
         _P0.1.1.1.1.2 pds idx=Nat.lor (_P0.1.1.1.1.2 nb' c) (_P0.1.1.1.1.2 nb' b)) →
       let pa := Nat.shiftLeft 1 a; let bit := Nat.shiftLeft 1 vid
       let res := _P0.2.1.2.1.1 pa bit mv im rps pds
       (∀ t ∈ res.1, ∃ idx < rps.length, ∃ c < a,
         im.testBit c=true∧im.testBit a=true ∧
         _P0.1.1.1.1.2 rps idx=Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 a) ∧
         t=Nat.lor (Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 a)) bit) ∧
       (∀ td ∈ res.2, ∃ idx < rps.length, ∃ c < a,
         im.testBit c=true∧im.testBit a=true ∧
         _P0.1.1.1.1.2 rps idx=Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 a) ∧
         td=Nat.lor (Nat.lor (_P0.1.1.1.1.2 nb' c) (_P0.1.1.1.1.2 nb' a)) mv) ∧
       (∀ idx < rps.length, ∀ c < a,
         _P0.1.1.1.1.2 rps idx=Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 a) →
         im.testBit c=true → im.testBit a=true →
         Nat.lor (Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 a)) bit ∈ res.1 ∧
         Nat.lor (Nat.lor (_P0.1.1.1.1.2 nb' c) (_P0.1.1.1.1.2 nb' a)) mv ∈ res.2))
     (nb rps pds trs tds:List Nat) (mv im:Nat)
     (_aE:Nat → Nat → Prop)
     (_gy:_P0.2.2.2.1.2 nb rps pds trs tds _aE)
     (him:∀ a < nb.length,im.testBit a=true ↔ _aE a nb.length),
   let vid := nb.length
   let bit := Nat.shiftLeft 1 vid
   let res := _P0.2.1.2.1.2 bit mv im 0 nb rps pds trs tds
   _P0.2.2.2.1.2 (nb ++ [mv]) res.1 res.2.1 res.2.2.1 res.2.2.2 _aE) ∧
  ((∀ {P:Type} [PartialOrder P] (prev done:List P) (w:P) (_ep:∀ u ∈ prev, ¬ w ≤ u) (hd:∀ u ∈ done, ¬ u ≤ w ∧ ¬ w ≤ u),_P1.1.2.2.1.1 (prev ++ done) ++ [Nat.lor (_P1.1.2.1.2.2 prev w) (Nat.shiftLeft 1 (prev.length+done.length))]=_P1.1.2.2.1.1 (prev ++ (done ++ [w]))) ∧
  (∀ {P:Type} [PartialOrder P]
     (prev done:List P) (w:P)
     (_ep:∀ u ∈ prev, ¬ w ≤ u)
     (hd:∀ u ∈ done, ¬ u ≤ w ∧ ¬ w ≤ u)
     (a:ℕ) (ha:a < prev.length+done.length),
   let n := prev.length
   let r := done.length
   let full := (Nat.shiftLeft 1 n) - 1
   let m := _P1.1.2.1.2.2 prev w
   let im := Nat.lor (Nat.xor full m) (Nat.shiftLeft ((Nat.shiftLeft 1 r) - 1) n)
   im.testBit a=true ↔
     ¬ (prev ++ (done ++ [w]))[a]'(by simp; omega) ≤ w ∧
     ¬ w ≤ (prev ++ (done ++ [w]))[a]'(by simp; omega)))) ∧
  ((∀ {P:Type} [PartialOrder P]
     (hsnoc:∀ (prev done:List P) (w:P),
       (∀ u ∈ prev, ¬ w ≤ u) → (∀ u ∈ done, ¬ u ≤ w ∧ ¬ w ≤ u) →
       _P1.1.2.2.1.1 (prev ++ done) ++
         [Nat.lor (_P1.1.2.1.2.2 prev w) (Nat.shiftLeft 1 (prev.length+done.length))] =
         _P1.1.2.2.1.1 (prev ++ (done ++ [w])))
     (him_bit:∀ (prev done:List P) (w:P),
       (∀ u ∈ prev, ¬ w ≤ u) → (∀ u ∈ done, ¬ u ≤ w ∧ ¬ w ≤ u) →
       ∀ (a:ℕ) (ha:a < prev.length+done.length),
         (Nat.lor (Nat.xor ((Nat.shiftLeft 1 prev.length) - 1) (_P1.1.2.1.2.2 prev w))
           (Nat.shiftLeft ((Nat.shiftLeft 1 done.length) - 1) prev.length)).testBit a=true ↔
           ¬ (prev ++ (done ++ [w]))[a]'(by simp; omega) ≤ w ∧
           ¬ w ≤ (prev ++ (done ++ [w]))[a]'(by simp; omega))
     (_eT:∀ (nb rps pds trs tds:List Nat) (mv im:Nat) (_aE:Nat → Nat → Prop),
       _P0.2.2.2.1.2 nb rps pds trs tds _aE →
       (∀ a < nb.length,im.testBit a=true ↔ _aE a nb.length) →
       let res := _P0.2.1.2.1.2 (Nat.shiftLeft 1 nb.length) mv im 0 nb rps pds trs tds
       _P0.2.2.2.1.2 (nb ++ [mv]) res.1 res.2.1 res.2.2.1 res.2.2.2 _aE)
     (prev nxt:List P)
     (_dv:∀ u ∈ prev, ∀ w ∈ nxt, ¬ w ≤ u)
     (_dw:∀ i (hi:i < nxt.length) j (hj:j < nxt.length),i ≠ j → ¬ nxt[i] ≤ nxt[j])
     (rps pds trs tds:List ℕ)
     (_gy:_P0.2.2.2.1.2 (_P1.1.2.2.1.1 prev) rps pds trs tds
       (fun i j => ∃ (hi:i < prev.length) (hj:j < prev.length),
         ¬ prev[i] ≤ prev[j] ∧ ¬ prev[j] ≤ prev[i])),
   let n := prev.length
   let full := (Nat.shiftLeft 1 n) - 1
   let _bh := nxt.map (_P1.1.2.1.2.2 prev)
   let res := _P0.2.1.2.2.1 n full 0 _bh (_P1.1.2.2.1.1 prev) (_P1.1.2.2.1.2 prev) rps pds trs tds
   _P0.2.2.2.1.2 (_P1.1.2.2.1.1 (prev ++ nxt)) res.2.2.1 res.2.2.2.1 res.2.2.2.2.1 res.2.2.2.2.2
     (fun i j => ∃ (hi:i < (prev ++ nxt).length) (hj:j < (prev ++ nxt).length),
       ¬ (prev ++ nxt)[i]≤(prev ++ nxt)[j] ∧ ¬ (prev ++ nxt)[j]≤(prev ++ nxt)[i])) ∧
  ((∀ (P:Type) [PartialOrder P] [Fintype P]
     (_f:P → P → Prop) (r t:ℕ) [DecidablePred (· ∈ _P1.1.2.1.2.1 P (r - 1))]
     (hr:1 ≤ r)
     (_e9:∃ suf,_P1.2.1.2.2.2 P _f r t=_P1.2.1.2.2.2 P _f r (r - 1) ++ suf)
     (hb_len:(_P1.2.1.2.2.2 P _f r (r - 1)).length=(_P1.1.2.1.1 P (r - 1)).ncard),
   let b := (_P1.1.2.1.1 P (r - 1)).ncard
   _P0.1.2.2.1.1 b ((Nat.shiftLeft 1 b) - 1) 0 (_P1.1.2.2.1.1 (_P1.2.1.2.2.2 P _f r t)) =
     _P1.2.2.2.2.2 (_P1.2.1.2.2.2 P _f r t) (fun x => decide (x ∈ _P1.1.2.1.2.1 P (r - 1)))) ∧
  (∀ (P:Type) [PartialOrder P] [Fintype P] (_f:P → P → Prop) (r t:ℕ) [DecidablePred (· ∈ _P1.1.2.1.2.1 P (r - 1))] (_f1:_P0.1.2.2.1.1 (_P1.1.2.1.1 P (r - 1)).ncard ((Nat.shiftLeft 1 (_P1.1.2.1.1 P (r - 1)).ncard) - 1) 0 (_P1.1.2.2.1.1 (_P1.2.1.2.2.2 P _f r t))=_P1.2.2.2.2.2 (_P1.2.1.2.2.2 P _f r t) (fun x => decide (x ∈ _P1.1.2.1.2.1 P (r - 1)))) (_ga:(_P1.2.1.2.2.2 P _f r t).filter (fun x => decide (x ∈ _P1.1.2.1.2.1 P (r - 1)))=_P1.2.1.2.2.2 P _f (r - 1) t),_P0.1.2.2.2.1 (_P1.1.2.1.1 P (r - 1)).ncard (_P1.1.2.2.1.1 (_P1.2.1.2.2.2 P _f r t))=_P1.1.2.2.1.1 (_P1.2.1.2.2.2 P _f (r - 1) t))))) ∧
  (((∀ {P:Type} [PartialOrder P] [Fintype P] (_a:List P) (_ah:_a.Nodup) (pds tds:List ℕ) (hd_erase:∀ D ∈ _P0.2.2.2.2.1 (_P1.1.2.2.1.1 _a) pds tds,(∃ z0 < _a.length,D.testBit z0=true)∧(∀ z < _a.length,D.testBit z=true → Nat.land D (_P0.1.1.1.1.2 (_P1.1.2.2.1.2 _a) z)=0 → Nat.xor D (Nat.shiftLeft 1 z)=0∨Nat.xor D (Nat.shiftLeft 1 z) ∈ _P0.2.2.2.2.1 (_P1.1.2.2.1.1 _a) pds tds)),_P1.2.2.2.1.2 _a 0=1∧(∀ D ∈ _P0.2.2.2.2.1 (_P1.1.2.2.1.1 _a) pds tds, ∀ z < _a.length,D.testBit z=true → Nat.land D (_P0.1.1.1.1.2 (_P1.1.2.2.1.2 _a) z)=0 → Nat.xor D (Nat.shiftLeft 1 z)=0∨Nat.xor D (Nat.shiftLeft 1 z) ∈ _P0.2.2.2.2.1 (_P1.1.2.2.1.1 _a) pds tds)∧(∀ D ∈ _P0.2.2.2.2.1 (_P1.1.2.2.1.1 _a) pds tds,_P1.2.2.2.1.2 _a D = ∑ z ∈ (Finset.range _a.length).filter (fun z => D.testBit z=true∧Nat.land D (_P0.1.1.1.1.2 (_P1.1.2.2.1.2 _a) z)=0),_P1.2.2.2.1.2 _a (Nat.xor D (Nat.shiftLeft 1 z)))) ∧
  ((∀ (P:Type) [PartialOrder P] [Fintype P] (_f:P → P → Prop) (r:ℕ),(_P1.2.2.1.1 P _f r).length=(_P1.1.2.1.2.1 P r).ncard) ∧
  (∀ (P:Type) [PartialOrder P] [Fintype P]
     (_f:P → P → Prop) (r:ℕ) (hr:r≤2) (hs0:2≤(_P1.1.1.2.2.2 P 0).ncard),
   let _a := _P1.2.2.1.1 P _f r
   let s0 := (_P1.1.1.2.2.2 P 0).ncard
   let s1 := (_P1.1.1.2.2.2 P 1 ∩ _P1.1.2.1.2.1 P r).ncard
   let s2 := (_P1.1.1.2.2.2 P 2 ∩ _P1.1.2.1.2.1 P r).ncard
   let _j := _P0.2.2.2.1.1 r s0 s1 s2
   _j=(_P1.1.2.1.1 P r).ncard ∧
   _j ≤ _a.length ∧
   (∀ i (hi:i < _a.length),_a[i] ∈ _P1.1.2.1.1 P r ↔ i < _j)))) ∧
  (((∀ (P:Type) [PartialOrder P] [Fintype P]
     (_f:P → P → Prop) (lk r t:ℕ) (hlk:_P1.2.2.1.2.1 lk P),
   let prev := _P1.2.1.2.2.2 P _f r t
   let nxt := _P1.2.1.2.2.1 P _f r (t + 1)
   _P0.1.2.2.2.2.2 r t lk (nxt.map (_P1.1.2.1.2.2 prev))=true) ∧
  (∀ (P:Type) [PartialOrder P] [Fintype P]
     (_d8:∀ x:P,({y:P | ¬ x ≤ y ∧ ¬ y ≤ x}:Set P).ncard≤6)
     (_du :
       let cnt (_ck : List (P × P)) :=
         Nat.card {σ : P ≃ Fin (Fintype.card P) //
           (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _ck, σ c.1 < σ c.2}
       ¬ (∃ x y u v:P,x ≠ y∧u ≠ v ∧
         ∀ p ∈ [(x,y),(y,x)], ∀ q ∈ [(u,v),(v,u)],
           cnt [p]+cnt [p,q] ≤ cnt []))
     (_f:P → P → Prop)
     (_fg:0 < _P1.1.1.1.2.2 P [])
     (_fw:∀ x y:P,_f x y ↔ 2 * _P1.1.1.1.2.2 P [] < 3 * _P1.1.1.1.2.2 P [(x,y)])
     (_e1:∀ x y:P,x ≠ y → _f x y∨_f y x)
     (_ct:∀ x y z:P,_f x y → _f y z → _f x z)
     (lk r t:ℕ) (hlk:_P1.2.2.1.2.1 lk P)
     (_em:(_P1.2.1.2.2.2 P _f r (t+1)).length≤16),
   let verts' := _P1.2.1.2.2.2 P _f r (t + 1)
   let no := _P1.1.2.2.1.2 verts'
   let ni := _P1.1.2.2.2.1 verts'
   let s0 := (_P1.1.1.2.2.2 P 0).ncard
   let o0 := _P0.1.1.1.1.2 no 0
   let o1 := _P0.1.1.1.1.2 no 1
   (if Nat.beq s0 2 then
      Nat.ble (_P0.1.1.1.1.1 (Nat.xor o0 (Nat.land o0 o1))+(6 - _P0.1.1.1.1.2 ni 1)) 1
    else
      let o2 := _P0.1.1.1.1.2 no 2
      Nat.ble (_P0.1.1.1.1.1 (Nat.xor o0 (Nat.land o0 o1))+(6 - _P0.1.1.1.1.2 ni 1)) 1 ||
      Nat.ble (_P0.1.1.1.1.1 (Nat.xor o0 (Nat.land o0 o2))+(6 - _P0.1.1.1.1.2 ni 2)) 1 ||
      Nat.ble (_P0.1.1.1.1.1 (Nat.xor o1 (Nat.land o1 o2))+(6 - _P0.1.1.1.1.2 ni 2)) 1)=false)) ∧
  ((∀ (P:Type) [PartialOrder P] [Fintype P]
     (_f:P → P → Prop)
     (lk r:ℕ) (hlk1:1 ≤ lk) (hlk5:lk≤5) (hr:r=1∨r=2)
     (hn_eq:(_P1.2.2.1.1 P _f (r - 1)).length=(_P1.1.2.1.2.1 P (r - 1)).ncard)
     (_f9:List (List ℕ))
     (hsurv:_P1.1.2.2.1.1 (_P1.2.2.1.1 P _f (r - 1)) ∈ _f9)
     (hok:_P0.2.2.2.2.2.2 lk r _f9=true)
     (hspecs :
       let _a := _P1.2.2.1.1 P _f (r - 1); let b := _P1.1.2.2.1.1 _a; let n := b.length
       let l1 := (List.range n).filter (fun i => Nat.ble 2 i && Nat.ble (Nat.xor (_P0.1.1.1.1.2 b i) (Nat.shiftLeft 1 i) + 1) 4)
       let _e8 := if Nat.beq r 1 then 2 else 2 + l1.length
       let lrIn := if Nat.beq r 1 then l1 else
         (List.range n).filter (fun i => Nat.ble _e8 i && Nat.ble (Nat.xor (_P0.1.1.1.1.2 b i) (Nat.shiftLeft 1 i)+1) (Nat.shiftLeft 1 _e8))
       let incB (i : Nat) : Nat := ((List.range n).filter (fun j => !Nat.beq j i &&
         Nat.beq (Nat.land (Nat.shiftRight (_P0.1.1.1.1.2 b i) j) 1) 0 && Nat.beq (Nat.land (Nat.shiftRight (_P0.1.1.1.1.2 b j) i) 1) 0)).length
       _e8=(_P1.1.2.1.1 P (r - 1)).ncard∧lrIn.Nodup ∧
       (∀ i,i ∈ lrIn ↔ ∃ hi:i < _a.length,_a[i] ∈ _P1.1.1.2.2.2 P r) ∧
       lrIn.length=(_P1.1.1.2.2.2 P r ∩ _P1.1.2.1.2.1 P (r - 1)).ncard ∧
       (∀ i (hi:i < _a.length),incB i=({z:P | z ∈ _P1.1.2.1.2.1 P (r - 1) ∧ ¬ _a[i] ≤ z ∧ ¬ z ≤ _a[i]}:Set P).ncard))
     (_cl :
       let _ec := _P1.1.2.1.2.1 P (r - 1); let _gz := _P1.1.2.1.1 P (r - 1)
       let Lin := _P1.1.1.2.2.2 P r ∩ _ec; let Lout := _P1.1.1.2.2.2 P r \ _ec
       let cIn := Lin.ncard; let k := Lout.ncard; let _dI := _ec.ncard - _gz.ncard
       let _e2 (y : P) : ℕ := ({z : P | z ∈ _ec ∧ ¬ y ≤ z ∧ ¬ z ≤ y} : Set P).ncard
       cIn+k≤(if lk=1∧r=1 then 2 else 3) ∧
       ¬ (lk=2∧r=1∧1 ≤ k) ∧
       (1 ≤ k → _dI+k - 1≤6) ∧
       (∀ y ∈ Lin,_e2 y+k≤6) ∧
       (∀ lr_list:List P,lr_list.Nodup → (∀ y,y ∈ lr_list ↔ y ∈ Lin) →
         (_P1.1.2.1.2.1 P r).ncard ≤ _ec.ncard+k +
           (if 1 ≤ k then k * (7 - _dI - k) else 0) +
           (lr_list.map (fun y => 6 - _e2 y - k)).sum)),
   (_P1.1.2.1.2.1 P r).ncard≤16) ∧
  (∀ (P:Type) [PartialOrder P] [Fintype P]
     (_gv:∀ t:Finset P,(t:Set P).Pairwise (fun a b => ¬ a ≤ b) → t.card≤3)
     (_d8:∀ x:P,({y:P | ¬ x ≤ y ∧ ¬ y ≤ x}:Set P).ncard≤6)
     (lk r:ℕ) (hlk1:1 ≤ lk) (hlk5:lk≤5) (hr:r=1∨r=2)
     (hlk:_P1.2.2.1.2.1 lk P),
   let _ec := _P1.1.2.1.2.1 P (r - 1)
   let _gz := _P1.1.2.1.1 P (r - 1)
   let Lin := _P1.1.1.2.2.2 P r ∩ _ec
   let Lout := _P1.1.1.2.2.2 P r \ _ec
   let cIn := Lin.ncard
   let k := Lout.ncard
   let _dI := _ec.ncard - _gz.ncard
   let _e2 (y : P) : ℕ :=
     ({z:P | z ∈ _ec ∧ ¬ y ≤ z ∧ ¬ z ≤ y}:Set P).ncard
   cIn+k≤(if lk=1∧r=1 then 2 else 3) ∧
   ¬ (lk=2∧r=1∧1 ≤ k) ∧
   (1 ≤ k → _dI+k - 1≤6) ∧
   (∀ y ∈ Lin, _e2 y + k ≤ 6))))))))) := by
 let _bZ : Nat → Nat := fun m =>
  (Nat.land m 1)+(Nat.land (Nat.shiftRight m 1) 1)+(Nat.land (Nat.shiftRight m 2) 1)+(Nat.land (Nat.shiftRight m 3) 1) +
  (Nat.land (Nat.shiftRight m 4) 1)+(Nat.land (Nat.shiftRight m 5) 1)+(Nat.land (Nat.shiftRight m 6) 1)+(Nat.land (Nat.shiftRight m 7) 1) +
  (Nat.land (Nat.shiftRight m 8) 1)+(Nat.land (Nat.shiftRight m 9) 1)+(Nat.land (Nat.shiftRight m 10) 1)+(Nat.land (Nat.shiftRight m 11) 1) +
  (Nat.land (Nat.shiftRight m 12) 1)+(Nat.land (Nat.shiftRight m 13) 1)+(Nat.land (Nat.shiftRight m 14) 1)+(Nat.land (Nat.shiftRight m 15) 1)
 let _b : List Nat → Nat → Nat := fun l i =>
  List.rec (motive:=fun _ => Nat → Nat) (fun _ => 0) (fun x _ ih j => Nat.rec (motive:=fun _ => Nat) x (fun k _ => ih k) j) l i
 let _fm : List Nat → List Nat → Bool := fun a b =>
   List.rec (motive:=fun _ => List Nat → Bool)
     (fun b => match b with | [] => true | _ :: _ => false)
     (fun x _ ih b => match b with | [] => false | y :: ys => Nat.beq x y && ih ys) a b
 let _eq : List Nat → List (List Nat) → Bool := fun x ys =>
  List.rec (motive:=fun _ => Bool) false (fun y _ ih => if _fm x y then true else ih) ys
 let _c6 : Nat → List Nat → List Nat := fun x ys =>
   List.rec (motive:=fun _ => List Nat) [x]
     (fun y ys ih => if Nat.beq x y then y :: ys else if Nat.ble x y then x :: y :: ys else y :: ih) ys
 let _cD : List Nat → List Nat := fun xs =>
  List.rec (motive:=fun _ => List Nat) [] (fun x _ ih => _c6 x ih) xs
 let _bC : Nat → Nat → List Nat → List (Nat × Nat) := fun mask i bs =>
   List.rec (motive:=fun _ => Nat → List (Nat × Nat)) (fun _ => [])
     (fun b _ ih j => if Nat.beq (Nat.land (Nat.shiftRight mask j) 1) 1 then (j,b) :: ih (j+1) else ih (j+1)) bs i
 let _cy : List (Nat × Nat) → Bool := fun ps =>
   List.rec (motive:=fun _ => Bool) true
     (fun (a,ba) rest ih =>
       (rest.all fun (b,bb) =>
         Nat.beq (Nat.land (Nat.shiftRight bb a) 1) 1 ||
         Nat.beq (Nat.land (Nat.shiftRight ba b) 1) 1) && ih) ps
 let _be : List Nat → Nat → Bool := fun below mask =>
  _cy (_bC mask 0 below)
 let _s : Nat → Nat → List Nat := fun k s =>
  Nat.rec (motive:=fun _ => Nat → List Nat) (fun _ => []) (fun _ ih s => s :: ih (s+1)) k s
 let _cq : List Nat → Nat → Nat → List Nat := fun l i mask =>
   List.rec (motive:=fun _ => Nat → List Nat) (fun _ => [])
     (fun x xs ih j => Nat.rec (motive:=fun _ => List Nat) (Nat.lor x mask :: xs) (fun k _ => x :: ih k) j) l i
 let _eJ : Nat → Nat → Nat → Nat → Nat → List Nat → List Nat := fun rB s0 s1 s2 _j below =>
  let _g2 := (Nat.shiftLeft 1 _j) - 1
  let req0 := (_s _j 0).map fun v =>
   Nat.xor (Nat.land (_b below v) _g2) (Nat.shiftLeft 1 v)
  let req1 := if Nat.ble 2 _j then _cq req0 1 1 else req0
  let req2 := if Nat.beq s0 3 && Nat.ble 3 _j then _cq req1 2 2 else req1
  let req3 := if Nat.ble 1 rB then
   let lim1 := if Nat.ble _j (s0 + s1) then _j else s0 + s1
   (_s (lim1 - (s0+1)) (s0+1)).foldl (fun acc v =>
    let mv := Nat.xor (_b below v) (Nat.shiftLeft 1 v)
    let mv1 := Nat.xor (_b below (v - 1)) (Nat.shiftLeft 1 (v - 1))
    if Nat.beq mv mv1 then _cq acc v (Nat.shiftLeft 1 (v - 1)) else acc) req2
  else req2
  if Nat.ble 2 rB then
   let lim2 := if Nat.ble _j (s0 + s1 + s2) then _j else s0 + s1 + s2
   (_s (lim2 - (s0+s1+1)) (s0+s1+1)).foldl (fun acc v =>
    let mv := Nat.xor (_b below v) (Nat.shiftLeft 1 v)
    let mv1 := Nat.xor (_b below (v - 1)) (Nat.shiftLeft 1 (v - 1))
    if Nat.beq mv mv1 then _cq acc v (Nat.shiftLeft 1 (v - 1)) else acc) req3
  else req3
 let _dl : Nat → Nat → List Nat → Nat → List (List Nat) := fun fuel b req _bB =>
   Nat.rec (motive:=fun _ => Nat → List (List Nat)) (fun _ => [[]])
     (fun _ ih _bB =>
       (_s b 0).flatMap fun v =>
         let rv := _b req v
         if Nat.beq (Nat.land (Nat.shiftRight _bB v) 1) 0 && Nat.beq (Nat.land _bB rv) rv then
           (ih (Nat.lor _bB (Nat.shiftLeft 1 v))).map (fun p => v :: p)
         else []) fuel _bB
 let _bv : Nat → Nat → Nat → List Nat → List Nat := fun _N _a7 v bs =>
   List.rec (motive:=fun _ => Nat → List Nat) (fun _ => [])
     (fun bv _ ih w =>
       if Nat.ble (w+1) _N || !Nat.beq (Nat.land bv _a7) _a7 then w :: ih (w+1) else ih (w+1)) bs v
 let _cn : Nat → Nat → List Nat → Nat → Nat := fun bv idx ls acc =>
   List.rec (motive:=fun _ => Nat → Nat → Nat) (fun _ a => a)
     (fun _gZ _ ih i a =>
       ih (i+1) (if Nat.beq (Nat.land (Nat.shiftRight bv _gZ) 1) 1 then Nat.lor a (Nat.shiftLeft 1 i) else a)) ls idx acc
 let _dC : Nat → List Nat → List Nat := fun _N below =>
  let _a7 := (Nat.shiftLeft 1 _N) - 1
  let keep := _bv _N _a7 0 below
  keep.map fun _g3 => _cn (_b below _g3) 0 keep 0
 let _fY : Nat → Nat → Nat → Bool := fun leafKind inc0 inc1 =>
  if Nat.beq leafKind 3 then Nat.ble inc0 3 && Nat.ble inc1 3
  else if Nat.beq leafKind 4 then Nat.ble inc0 4 && Nat.ble inc1 4 && (Nat.ble 4 inc0 || Nat.ble 4 inc1)
  else if Nat.beq leafKind 5 then Nat.ble 5 inc0 || Nat.ble 5 inc1
  else true
 let _d3 : Nat → Nat → Nat → List Nat → Bool := fun (rB depth leafKind : Nat) (_bh : List Nat) =>
  if Nat.beq rB 0 || !Nat.beq depth 0 || Nat.beq leafKind 0 then true
  else
   let sz := _bh.length
   if Nat.beq leafKind 1 then Nat.ble sz 2
   else if Nat.beq leafKind 2 then Nat.beq sz 3 && _bh.all (fun m => !Nat.beq (Nat.land m 3) 3)
   else Nat.beq sz 3 && _bh.any (fun m => Nat.beq (Nat.land m 3) 3)
 let _ax : Nat → Nat → List Nat → Bool := fun u v xs =>
   List.rec (motive:=fun _ => Bool) false
     (fun x xs ih => if Nat.beq x u then xs.any (Nat.beq v) else if Nat.beq x v then false else ih) xs
 let _cE : Nat → List Nat → List Nat → List Nat → List Nat → Bool := fun full below _av _dP ps =>
   List.rec (motive:=fun _ => Bool) true
     (fun u rest ih =>
       (rest.all fun v =>
         if Nat.beq (Nat.land (Nat.shiftRight (_b below v) u) 1) 1 then true
         else
           let dm := Nat.land (_b _av v) (Nat.xor full (_b _av u))
           let dp := Nat.land (_b _dP u) (Nat.xor full (_b _dP v))
           Nat.ble 2 (_bZ dm+_bZ dp) &&
           !(Nat.beq dm 0 && _be below dp) &&
           !(Nat.beq dp 0 && _be below dm)) && ih) ps
 let _dK : Nat → List Nat → Option (List Nat) := fun im cs =>
   List.rec (motive:=fun _ => Nat → Option (List Nat)) (fun _ => some [])
     (fun c _ ih im =>
       let c' := c + Nat.land im 1
       if Nat.ble 7 c' then none
       else match ih (Nat.shiftRight im 1) with | none => none | some rs => some (c' :: rs)) cs im
 let _b0 : Nat → Nat → List Nat → List Nat := fun m bit os =>
   List.rec (motive:=fun _ => Nat → List Nat) (fun _ => [])
     (fun o _ ih m => (if Nat.beq (Nat.land m 1) 1 then Nat.lor o bit else o) :: ih (Nat.shiftRight m 1)) os m
 let _bn : Nat → Nat → Nat → Nat → List Nat → List Nat → (List Nat × List Nat) := fun pa bit mv im rps pds =>
   List.rec (motive:=fun _ => List Nat → List Nat × List Nat) (fun _ => ([],[]))
     (fun rp _ ih pds =>
       match pds with
       | [] => ([],[])
       | pd :: pds =>
         let (_gn, _fP) := ih pds
         if Nat.beq (Nat.land rp pa) pa && Nat.ble rp (2 * pa) && Nat.beq (Nat.land im rp) rp then
           (Nat.lor rp bit :: _gn,Nat.lor pd mv :: _fP)
         else (_gn,_fP)) rps pds
 let _z : Nat → Nat → Nat → Nat → List Nat → List Nat → List Nat → List Nat → List Nat → (List Nat × List Nat × List Nat × List Nat) :=
   fun bit mv im a bs rps pds trs tds =>
     List.rec (motive:=fun _ => Nat → List Nat → List Nat → List Nat → List Nat → List Nat × List Nat × List Nat × List Nat)
       (fun _ rps pds trs tds => (rps,pds,trs,tds))
       (fun ba _ ih a rps pds trs tds =>
         if Nat.beq (Nat.land (Nat.shiftRight im a) 1) 0 then ih (a+1) rps pds trs tds
         else
           let pa := Nat.shiftLeft 1 a
           let (_g4, _gS) := _bn pa bit mv im rps pds
           ih (a+1) (Nat.lor pa bit :: rps) (Nat.lor ba mv :: pds) (_g4 ++ trs) (_gS ++ tds)) bs a rps pds trs tds
 let _br : Nat → Nat → Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → (List Nat × List Nat × List Nat × List Nat × List Nat × List Nat) :=
   fun n full r ms nb no rps pds trs tds =>
     List.rec (motive:=fun _ => Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat × List Nat × List Nat × List Nat × List Nat × List Nat)
       (fun _ nb no rps pds trs tds => (nb,no,rps,pds,trs,tds))
       (fun m _ ih r nb no rps pds trs tds =>
         let vid := n + r
         let bit := Nat.shiftLeft 1 vid
         let mv := Nat.lor m bit
         let im := Nat.lor (Nat.xor full m) (Nat.shiftLeft ((Nat.shiftLeft 1 r) - 1) n)
         let (rps', pds', trs', tds') := _z bit mv im 0 nb rps pds trs tds
         let no' := _b0 m bit (no.take n) ++ (no.drop n) ++ [0]
         let nb' := nb ++ [mv]
         ih (r+1) nb' no' rps' pds' trs' tds') ms r nb no rps pds trs tds
 let _eK : Nat → List Nat → Bool := fun rem rps =>
  List.rec (motive:=fun _ => Bool) false (fun rp _ ih => if Nat.beq (Nat.land rem rp) rp then true else ih) rps
 let _er : List Nat → List (List Nat) := fun xs =>
  List.rec (motive:=fun _ => List (List Nat)) [] (fun a as_ ih => (a :: as_).map (fun b => [a,b]) ++ ih) xs
 let _de : Nat → List Nat → List (List Nat) := fun a xs =>
  List.rec (motive:=fun _ => List (List Nat)) [] (fun b bs ih => (b :: bs).map (fun c => [a,b,c]) ++ ih) xs
 let _dL : List Nat → List (List Nat) := fun xs =>
  List.rec (motive:=fun _ => List (List Nat)) [] (fun a as_ ih => _de a (a :: as_) ++ ih) xs
 let _dD : List Nat → List Nat → List Nat → List (List Nat) := fun _fN _ff _e0 =>
  _fN.map (fun a => [a]) ++ _er _ff ++ _dL _e0
 let _d4 : Nat → List Nat → Nat → Nat := fun i cs acc =>
   List.rec (motive:=fun _ => Nat → Nat → Nat) (fun _ a => a)
     (fun c _ ih i a => ih (i+1) (if Nat.beq c 6 then Nat.lor a (Nat.shiftLeft 1 i) else a)) cs i acc
 let _eD : Nat → Nat → Nat → Nat → Nat := fun rB s0 s1 s2 =>
  if Nat.beq rB 0 then s0 else if Nat.beq rB 1 then s0+s1 else s0+s1+s2
 let _w : List Nat → List Nat → List Nat → List Nat → List Nat → (Nat → Nat → Prop) → Prop :=
  fun (nb rps pds trs tds:List Nat) (_aE:Nat → Nat → Prop) =>
   let n := nb.length
   rps.length=pds.length ∧
   (∀ idx < rps.length, ∃ b a,b < a∧a < n∧_aE b a ∧
    _b rps idx=Nat.lor (Nat.shiftLeft 1 b) (Nat.shiftLeft 1 a) ∧
    _b pds idx=Nat.lor (_b nb b) (_b nb a)) ∧
   (∀ b a,b < a → a < n → _aE b a →
    ∃ idx < rps.length,
     _b rps idx=Nat.lor (Nat.shiftLeft 1 b) (Nat.shiftLeft 1 a) ∧
     _b pds idx=Nat.lor (_b nb b) (_b nb a)) ∧
   (∀ t ∈ trs, ∃ c b a,c < b∧b < a∧a < n∧_aE c b∧_aE c a∧_aE b a ∧
    t=Nat.lor (Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 b)) (Nat.shiftLeft 1 a)) ∧
   (∀ td ∈ tds, ∃ c b a,c < b∧b < a∧a < n∧_aE c b∧_aE c a∧_aE b a ∧
    td=Nat.lor (Nat.lor (_b nb c) (_b nb b)) (_b nb a)) ∧
   (∀ c b a,c < b → b < a → a < n → _aE c b → _aE c a → _aE b a →
    Nat.lor (Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 b)) (Nat.shiftLeft 1 a) ∈ trs ∧
    Nat.lor (Nat.lor (_b nb c) (_b nb b)) (_b nb a) ∈ tds)
 let _dc : List Nat → List Nat → List Nat → List Nat := fun below pds tds =>
  match _cD (0 :: (below ++ pds ++ tds)) with | _ :: ds => ds | [] => []
 let _dx : Nat → Nat → List Nat → Bool := fun lk r b =>
   let n := b.length
   let l1 := (List.range n).filter (fun i =>
     Nat.ble 2 i && Nat.ble (Nat.xor (_b b i) (Nat.shiftLeft 1 i)+1) 4)
   let _e8 := if Nat.beq r 1 then 2 else 2 + l1.length
   let lrIn := if Nat.beq r 1 then l1 else
     (List.range n).filter (fun i =>
       Nat.ble _e8 i && Nat.ble (Nat.xor (_b b i) (Nat.shiftLeft 1 i)+1) (Nat.shiftLeft 1 _e8))
   let cIn := lrIn.length
   let _dI := n - _e8
   let incB (i : Nat) : Nat :=
     ((List.range n).filter (fun j =>
       !Nat.beq j i &&
       Nat.beq (Nat.land (Nat.shiftRight (_b b i) j) 1) 0 &&
       Nat.beq (Nat.land (Nat.shiftRight (_b b j) i) 1) 0)).length
   let _g5 := if Nat.beq lk 1 && Nat.beq r 1 then 2 else 3
   (List.range (_g5+1 - cIn)).all fun k =>
     if (Nat.ble 1 k && Nat.ble 7 (_dI+k - 1)) ||
        (Nat.beq lk 2 && Nat.beq r 1 && Nat.ble 1 k) ||
        lrIn.any (fun y => Nat.ble 7 (incB y+k)) then true
     else
       let _gw := if Nat.ble 1 k then k * (7 - _dI - k) else 0
       let _gM := (lrIn.map (fun y => 6 - incB y - k)).sum
       Nat.ble (n+k+_gw+_gM) 16
 let _dV : Nat → Nat → List (List Nat) → Bool := fun lk r _f9 =>
  _f9.all (_dx lk r)
 let _V0 := (((((_bZ, _b), (_fm, _eq)), ((_c6, _cD), (_bC, (_cy, _be)))), (((_s, _cq), (_eJ, _dl)), ((_bv, _cn), (_dC, (_fY, _d3))))), ((((_ax, _cE), (_dK, _b0)), ((_bn, _z), (_br, (_eK, _er)))), (((_de, _dL), (_dD, _d4)), ((_eD, _w), (_dc, (_dx, _dV))))))
 have _gA:=congrArg (fun z => z.1.1.1.1.1) _H0
 have _eL:=congrArg (fun z => z.1.1.1.1.2) _H0
 have _gi:=congrArg (fun z => z.1.1.1.2.1) _H0
 have _fR : _P0.1.1.1.2.2 = _eq := (congrArg (fun z => z.1.1.1.2.2) _H0).trans (by rw [_gi]; try rfl)
 have _eS:=congrArg (fun z => z.1.1.2.1.1) _H0
 have _fC : _P0.1.1.2.1.2 = _cD := (congrArg (fun z => z.1.1.2.1.2) _H0).trans (by rw [_eS]; try rfl)
 have _d9:=congrArg (fun z => z.1.1.2.2.1) _H0
 have _en:=congrArg (fun z => z.1.1.2.2.2.1) _H0
 have _f6 : _P0.1.1.2.2.2.2 = _be := (congrArg (fun z => z.1.1.2.2.2.2) _H0).trans (by rw [_d9, _en]; try rfl)
 have _e3:=congrArg (fun z => z.1.2.1.1.1) _H0
 have _f7:=congrArg (fun z => z.1.2.1.1.2) _H0
 have _gp : _P0.1.2.1.2.1 = _eJ := (congrArg (fun z => z.1.2.1.2.1) _H0).trans (by rw [_eL, _e3, _f7]; try rfl)
 have _gb : _P0.1.2.1.2.2 = _dl := (congrArg (fun z => z.1.2.1.2.2) _H0).trans (by rw [_eL, _e3]; try rfl)
 have _fa:=congrArg (fun z => z.1.2.2.1.1) _H0
 have _fD:=congrArg (fun z => z.1.2.2.1.2) _H0
 have _fS : _P0.1.2.2.2.1 = _dC := (congrArg (fun z => z.1.2.2.2.1) _H0).trans (by rw [_eL, _fa, _fD]; try rfl)
 have _gB:=congrArg (fun z => z.1.2.2.2.2.1) _H0
 have _gc:=congrArg (fun z => z.1.2.2.2.2.2) _H0
 have _fb:=congrArg (fun z => z.2.1.1.1.1) _H0
 have _eU : _P0.2.1.1.1.2 = _cE := (congrArg (fun z => z.2.1.1.1.2) _H0).trans (by rw [_gA, _eL, _f6]; try rfl)
 have _f2:=congrArg (fun z => z.2.1.1.2.1) _H0
 have _fn:=congrArg (fun z => z.2.1.1.2.2) _H0
 have _ew:=congrArg (fun z => z.2.1.2.1.1) _H0
 have _dy : _P0.2.1.2.1.2 = _z := (congrArg (fun z => z.2.1.2.1.2) _H0).trans (by rw [_ew]; try rfl)
 have _fy : _P0.2.1.2.2.1 = _br := (congrArg (fun z => z.2.1.2.2.1) _H0).trans (by rw [_fn, _dy]; try rfl)
 have _fT:=congrArg (fun z => z.2.1.2.2.2.1) _H0
 have _fE:=congrArg (fun z => z.2.1.2.2.2.2) _H0
 have _fo:=congrArg (fun z => z.2.2.1.1.1) _H0
 have _fp : _P0.2.2.1.1.2 = _dL := (congrArg (fun z => z.2.2.1.1.2) _H0).trans (by rw [_fo]; try rfl)
 have _fU : _P0.2.2.1.2.1 = _dD := (congrArg (fun z => z.2.2.1.2.1) _H0).trans (by rw [_fE, _fp]; try rfl)
 have _fL:=congrArg (fun z => z.2.2.1.2.2) _H0
 have _gd:=congrArg (fun z => z.2.2.2.1.1) _H0
 have _eM : _P0.2.2.2.1.2 = _w := (congrArg (fun z => z.2.2.2.1.2) _H0).trans (by rw [_eL]; try rfl)
 have _ge : _P0.2.2.2.2.1 = _dc := (congrArg (fun z => z.2.2.2.2.1) _H0).trans (by rw [_fC]; try rfl)
 have _ea : _P0.2.2.2.2.2.1 = _dx := (congrArg (fun z => z.2.2.2.2.2.1) _H0).trans (by rw [_eL]; try rfl)
 have _es : _P0.2.2.2.2.2.2 = _dV := (congrArg (fun z => z.2.2.2.2.2.2) _H0).trans (by rw [_ea]; try rfl)
 have _E0:_P0=_V0:=(Prod.ext (Prod.ext (Prod.ext (Prod.ext (Prod.ext _gA _eL) (Prod.ext _gi _fR)) (Prod.ext (Prod.ext _eS _fC) (Prod.ext _d9 (Prod.ext _en _f6)))) (Prod.ext (Prod.ext (Prod.ext _e3 _f7) (Prod.ext _gp _gb)) (Prod.ext (Prod.ext _fa _fD) (Prod.ext _fS (Prod.ext _gB _gc))))) (Prod.ext (Prod.ext (Prod.ext (Prod.ext _fb _eU) (Prod.ext _f2 _fn)) (Prod.ext (Prod.ext _ew _dy) (Prod.ext _fy (Prod.ext _fT _fE)))) (Prod.ext (Prod.ext (Prod.ext _fo _fp) (Prod.ext _fU _fL)) (Prod.ext (Prod.ext _gd _eM) (Prod.ext _ge (Prod.ext _ea _es))))))
 clear _H0 _gA _eL _gi _fR _eS _fC _d9 _en _f6 _e3 _f7 _gp _gb _fa _fD _fS _gB _gc _fb _eU _f2 _fn _ew _dy _fy _fT _fE _fo _fp _fU _fL _gd _eM _ge _ea _es
 subst _E0
 let W : (Q : Type) → [PartialOrder Q] → [Fintype Q] → Finset Q → ℕ :=
  fun Q _ _ D => Nat.card {σ : ↥D ≃ Fin D.card // StrictMono σ}
 let F : (Q : Type) → [PartialOrder Q] → [Fintype Q] → Q → Q → Finset Q → ℕ :=
   fun Q _ _ u v D => by
     classical
     exact if hu:u ∈ D then
       (if hv:v ∈ D then Nat.card {σ : ↥D ≃ Fin D.card // StrictMono σ ∧ σ ⟨u,hu⟩ < σ ⟨v,hv⟩} else W Q D)
     else 0
 let count : (P : Type) → [PartialOrder P] → [Fintype P] → List (P × P) → ℕ :=
  fun P _ _ _ck => Nat.card {σ : P ≃ Fin (Fintype.card P) // (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _ck, σ c.1 < σ c.2}
 let _cs : (P : Type) → [PartialOrder P] → [Fintype P] → [DecidableEq P] → Finset P → Finset P → Finset (Finset P) :=
  fun P _ _ _ H B => by classical exact H.powerset.filter (fun M => B ⊆ M ∧ ∀ x ∈ M, ∀ z ∈ H, z ≤ x → z ∈ M)
 let _bk : (P : Type) → [PartialOrder P] → ℕ → Set P :=
  fun P _ t => Nat.rec (motive:=fun _ => Set P) Set.univ (fun _ s => s \ {x ∈ s | ∀ z ∈ s, ¬ z < x}) t
 let _c : (P : Type) → [PartialOrder P] → ℕ → Set P :=
  fun P _ t => {x ∈ _bk P t | ∀ z ∈ _bk P t, ¬ z < x}
 let _bo : (P : Type) → [PartialOrder P] → ℕ → Set P :=
  fun P _ r => {x:P | ∃ q ≤ r,x ∈ _c P q}
 let _Y : (P : Type) → [PartialOrder P] → ℕ → Set P :=
  fun P _ r => {w:P | w ∈ _bo P r ∨ ¬ (∀ x ∈ _bo P r,x < w)}
 let _m : {P : Type} → [PartialOrder P] → List P → P → ℕ :=
   fun {P} _ _a w => by
     classical
     exact ∑ i ∈ (Finset.range _a.length).filter (fun i => ∃ hi:i < _a.length,_a[i] < w),2 ^ i
 let _d : {P : Type} → [PartialOrder P] → List P → List ℕ :=
   fun {P} _ _a => by
     classical
     exact (List.range _a.length).map fun j =>
       ∑ i ∈ (Finset.range _a.length).filter (fun i => ∃ (hi:i < _a.length) (hj:j < _a.length),_a[i] ≤ _a[j]),2 ^ i
 let _n : {P : Type} → [PartialOrder P] → List P → List ℕ :=
   fun {P} _ _a => by
     classical
     exact (List.range _a.length).map fun i =>
       ∑ j ∈ (Finset.range _a.length).filter (fun j => ∃ (hi:i < _a.length) (hj:j < _a.length),_a[i] < _a[j]),2 ^ j
 let _aa : {P : Type} → [PartialOrder P] → List P → List ℕ :=
   fun {P} _ _a => by
     classical
     exact (List.range _a.length).map fun i =>
       ((Finset.range _a.length).filter (fun j => ∃ (hi:i < _a.length) (hj:j < _a.length), ¬ _a[i] ≤ _a[j] ∧ ¬ _a[j] ≤ _a[i])).card
 let _dz : {α : Type} → (α → α → Prop) → α → List α → List α :=
  fun {α} r x ys => List.rec (motive := fun _ => List α) [x] (fun y ys ih => by classical exact if r x y then x :: y :: ys else y :: ih) ys
 let _bl : {α : Type} → (α → α → Prop) → List α → List α :=
  fun {α} r xs => List.rec (motive:=fun _ => List α) [] (fun x _ ih => _dz r x ih) xs
 let _aj : {P : Type} → [Fintype P] → (P → P → Prop) → Set P → List P :=
  fun {P} _ r S => by classical exact _bl r S.toFinset.toList
 let _E : {P : Type} → [PartialOrder P] → List P → (P → P → Prop) → P → P → Prop :=
  fun {P} _ _a _f a b => _m _a a < _m _a b∨(_m _a a=_m _a b∧_f a b)
 let _b1 : (P : Type) → [PartialOrder P] → [Fintype P] → (P → P → Prop) → ℕ → ℕ → (List P × List P) :=
   fun P _ _ _f r t =>
     Nat.rec (motive:=fun _ => List P × List P)
       (let l0 := _aj _f (_c P 0); (l0, l0))
       (fun u _gx =>
         let prev := _gx.2
         let lt1 := _aj (_E prev _f) (_c P (u + 1) ∩ _Y P r)
         (lt1,prev ++ lt1)) t
 let _fF : (P : Type) → [PartialOrder P] → [Fintype P] → (P → P → Prop) → ℕ → ℕ → List P :=
  fun P _ _ _f r t => (_b1 P _f r t).1
 let _k : (P : Type) → [PartialOrder P] → [Fintype P] → (P → P → Prop) → ℕ → ℕ → List P :=
  fun P _ _ _f r t => (_b1 P _f r t).2
 let _h : (P : Type) → [PartialOrder P] → [Fintype P] → (P → P → Prop) → ℕ → List P :=
  fun P _ _ _f r => _k P _f r (Fintype.card P)
 let _d5 : ℕ → (P : Type) → [PartialOrder P] → [Fintype P] → Prop :=
  fun lk P _ _ =>
   let M0 : Set P := {x : P | ∀ z : P, ¬ z < x}
   let M1 : Set P := {y : P | y ∉ M0 ∧ ∀ z : P, z ∉ M0 → ¬ z < y}
   if lk=0 then M0.ncard=3
   else if lk=1 then M0.ncard=2∧M1.ncard≤2
   else if lk=2 then M0.ncard=2∧M1.ncard=3 ∧ ¬ (∃ y ∈ M1, ∀ x ∈ M0,x < y)
   else if lk=3 then M0.ncard=2∧M1.ncard=3∧(∃ y ∈ M1, ∀ x ∈ M0,x < y) ∧
    (∀ x ∈ M0,({z:P | ¬ x ≤ z ∧ ¬ z ≤ x}:Set P).ncard≤3)
   else if lk=4 then M0.ncard=2∧M1.ncard=3∧(∃ y ∈ M1, ∀ x ∈ M0,x < y) ∧
    (∀ x ∈ M0,({z:P | ¬ x ≤ z ∧ ¬ z ≤ x}:Set P).ncard≤4) ∧
    (∃ x ∈ M0,4≤({z:P | ¬ x ≤ z ∧ ¬ z ≤ x}:Set P).ncard)
   else M0.ncard=2∧M1.ncard=3∧(∃ y ∈ M1, ∀ x ∈ M0,x < y) ∧
    (∃ x ∈ M0,5≤({z:P | ¬ x ≤ z ∧ ¬ z ≤ x}:Set P).ncard)
 let _gj : {P : Type} → List P → (P → P → Prop) → ℕ → List ℕ :=
  fun {P} _a _f _j =>
   _bl (fun i j => ∃ (hi:i < _a.length) (hj:j < _a.length),_f _a[i] _a[j]) (List.range _j)
 let _aF : {P : Type} → List P → ℕ → Finset P :=
   fun {P} _a M => by
     classical
     exact ((Finset.range _a.length).filter (fun i => M.testBit i=true)).biUnion
       (fun i => if hi:i < _a.length then {_a[i]} else ∅)
 let _fV : {P : Type} → [PartialOrder P] → [Fintype P] → List P → ℕ → ℕ :=
  fun {P} _ _ _a M => W P (_aF _a M)
 let _gk : {P : Type} → [PartialOrder P] → [Fintype P] → List P → ℕ → ℕ → ℕ → ℕ :=
  fun {P} _ _ _a u v M =>
   if hu:u < _a.length then if hv:v < _a.length then F P _a[u] _a[v] (_aF _a M) else 0 else 0
 let _C : {α : Type} → List α → (α → Bool) → List Nat :=
  fun {α} l p => (List.range l.length).filter (fun i => if hi:i < l.length then p l[i] else false)
 let _V1 : ((((((Q : Type) → [PartialOrder Q] → [Fintype Q] → Finset Q → ℕ) × (((Q : Type) → [PartialOrder Q] → [Fintype Q] → Q → Q → Finset Q → ℕ) × ((P : Type) → [PartialOrder P] → [Fintype P] → List (P × P) → ℕ))) × (((P : Type) → [PartialOrder P] → [Fintype P] → [DecidableEq P] → Finset P → Finset P → Finset (Finset P)) × (((P : Type) → [PartialOrder P] → ℕ → Set P) × ((P : Type) → [PartialOrder P] → ℕ → Set P)))) × ((((P : Type) → [PartialOrder P] → ℕ → Set P) × (((P : Type) → [PartialOrder P] → ℕ → Set P) × ({P : Type} → [PartialOrder P] → List P → P → ℕ))) × ((({P : Type} → [PartialOrder P] → List P → List ℕ) × ({P : Type} → [PartialOrder P] → List P → List ℕ)) × (({P : Type} → [PartialOrder P] → List P → List ℕ) × ({α : Type} → (α → α → Prop) → α → List α → List α))))) × (((({α : Type} → (α → α → Prop) → List α → List α) × (({P : Type} → [Fintype P] → (P → P → Prop) → Set P → List P) × ({P : Type} → [PartialOrder P] → List P → (P → P → Prop) → P → P → Prop))) × (((P : Type) → [PartialOrder P] → [Fintype P] → (P → P → Prop) → ℕ → ℕ → (List P × List P)) × (((P : Type) → [PartialOrder P] → [Fintype P] → (P → P → Prop) → ℕ → ℕ → List P) × ((P : Type) → [PartialOrder P] → [Fintype P] → (P → P → Prop) → ℕ → ℕ → List P)))) × ((((P : Type) → [PartialOrder P] → [Fintype P] → (P → P → Prop) → ℕ → List P) × ((ℕ → (P : Type) → [PartialOrder P] → [Fintype P] → Prop) × ({P : Type} → List P → (P → P → Prop) → ℕ → List ℕ))) × ((({P : Type} → List P → ℕ → Finset P) × ({P : Type} → [PartialOrder P] → [Fintype P] → List P → ℕ → ℕ)) × (({P : Type} → [PartialOrder P] → [Fintype P] → List P → ℕ → ℕ → ℕ → ℕ) × ({α : Type} → List α → (α → Bool) → List Nat)))))) := ((((W, (F, count)), (_cs, (_bk, _c))), ((_bo, (_Y, (@_m))), (((@_d), (@_n)), ((@_aa), (@_dz))))), ((((@_bl), ((@_aj), (@_E))), (_b1, (_fF, _k))), ((_h, (_d5, (@_gj))), (((@_aF), (@_fV)), ((@_gk), (@_C))))))
 have _c_W:=congrArg (fun z => z.1.1.1.1) _H1
 have _c_F : @Eq ((Q : Type) → [PartialOrder Q] → [Fintype Q] → Q → Q → Finset Q → ℕ) _P1.1.1.1.2.1 F := (congrArg (fun z => z.1.1.1.2.1) _H1).trans (by rw [_c_W]; try rfl)
 have _gT:=congrArg (fun z => z.1.1.1.2.2) _H1
 have _gU:=congrArg (fun z => z.1.1.2.1) _H1
 have _gl:=congrArg (fun z => z.1.1.2.2.1) _H1
 have _fi : @Eq ((P : Type) → [PartialOrder P] → ℕ → Set P) _P1.1.1.2.2.2 _c := (congrArg (fun z => z.1.1.2.2.2) _H1).trans (by rw [_gl]; try rfl)
 have _gN : @Eq ((P : Type) → [PartialOrder P] → ℕ → Set P) _P1.1.2.1.1 _bo := (congrArg (fun z => z.1.2.1.1) _H1).trans (by rw [_fi]; try rfl)
 have _gO : @Eq ((P : Type) → [PartialOrder P] → ℕ → Set P) _P1.1.2.1.2.1 _Y := (congrArg (fun z => z.1.2.1.2.1) _H1).trans (by rw [_gN]; try rfl)
 have _fG:@Eq ({P:Type} → [PartialOrder P] → List P → P → ℕ) (@_P1.1.2.1.2.2) (@_m):=@congrArg _ ({P:Type} → [PartialOrder P] → List P → P → ℕ) _ _ (fun z => z.1.2.1.2.2) _H1
 have _fM:@Eq ({P:Type} → [PartialOrder P] → List P → List ℕ) (@_P1.1.2.2.1.1) (@_d):=@congrArg _ ({P:Type} → [PartialOrder P] → List P → List ℕ) _ _ (fun z => z.1.2.2.1.1) _H1
 have _fW:@Eq ({P:Type} → [PartialOrder P] → List P → List ℕ) (@_P1.1.2.2.1.2) (@_n):=@congrArg _ ({P:Type} → [PartialOrder P] → List P → List ℕ) _ _ (fun z => z.1.2.2.1.2) _H1
 have _fX:@Eq ({P:Type} → [PartialOrder P] → List P → List ℕ) (@_P1.1.2.2.2.1) (@_aa):=@congrArg _ ({P:Type} → [PartialOrder P] → List P → List ℕ) _ _ (fun z => z.1.2.2.2.1) _H1
 have _fH:@Eq ({α : Type} → (α → α → Prop) → α → List α → List α) (@_P1.1.2.2.2.2) (@_dz):=@congrArg _ ({α : Type} → (α → α → Prop) → α → List α → List α) _ _ (fun z => z.1.2.2.2.2) _H1
 have _eG : @Eq ({α : Type} → (α → α → Prop) → List α → List α) (@_P1.2.1.1.1) (@_bl) := (@congrArg _ ({α : Type} → (α → α → Prop) → List α → List α) _ _ (fun z => z.2.1.1.1) _H1).trans (by rw [_fH]; try rfl)
 have _fI : @Eq ({P : Type} → [Fintype P] → (P → P → Prop) → Set P → List P) (@_P1.2.1.1.2.1) (@_aj) := (@congrArg _ ({P : Type} → [Fintype P] → (P → P → Prop) → Set P → List P) _ _ (fun z => z.2.1.1.2.1) _H1).trans (by rw [_eG]; try rfl)
 have _fc : @Eq ({P : Type} → [PartialOrder P] → List P → (P → P → Prop) → P → P → Prop) (@_P1.2.1.1.2.2) (@_E) := (@congrArg _ ({P : Type} → [PartialOrder P] → List P → (P → P → Prop) → P → P → Prop) _ _ (fun z => z.2.1.1.2.2) _H1).trans (by rw [_fG]; try rfl)
 have _dh : @Eq ((P : Type) → [PartialOrder P] → [Fintype P] → (P → P → Prop) → ℕ → ℕ → (List P × List P)) _P1.2.1.2.1 _b1 := (congrArg (fun z => z.2.1.2.1) _H1).trans (by rw [_fi, _gO, _fI, _fc]; try rfl)
 have _f3 : @Eq ((P : Type) → [PartialOrder P] → [Fintype P] → (P → P → Prop) → ℕ → ℕ → List P) _P1.2.1.2.2.1 _fF := (congrArg (fun z => z.2.1.2.2.1) _H1).trans (by rw [_dh]; try rfl)
 have _fq : @Eq ((P : Type) → [PartialOrder P] → [Fintype P] → (P → P → Prop) → ℕ → ℕ → List P) _P1.2.1.2.2.2 _k := (congrArg (fun z => z.2.1.2.2.2) _H1).trans (by rw [_dh]; try rfl)
 have _fj : @Eq ((P : Type) → [PartialOrder P] → [Fintype P] → (P → P → Prop) → ℕ → List P) _P1.2.2.1.1 _h := (congrArg (fun z => z.2.2.1.1) _H1).trans (by rw [_fq]; try rfl)
 have _gC:=congrArg (fun z => z.2.2.1.2.1) _H1
 have _gf : @Eq ({P : Type} → List P → (P → P → Prop) → ℕ → List ℕ) (@_P1.2.2.1.2.2) (@_gj) := (@congrArg _ ({P : Type} → List P → (P → P → Prop) → ℕ → List ℕ) _ _ (fun z => z.2.2.1.2.2) _H1).trans (by rw [_eG]; try rfl)
 have _eH:@Eq ({P:Type} → List P → ℕ → Finset P) (@_P1.2.2.2.1.1) (@_aF):=@congrArg _ ({P:Type} → List P → ℕ → Finset P) _ _ (fun z => z.2.2.2.1.1) _H1
 have _gJ : @Eq ({P : Type} → [PartialOrder P] → [Fintype P] → List P → ℕ → ℕ) (@_P1.2.2.2.1.2) (@_fV) := (@congrArg _ ({P : Type} → [PartialOrder P] → [Fintype P] → List P → ℕ → ℕ) _ _ (fun z => z.2.2.2.1.2) _H1).trans (by rw [_c_W, _eH]; try rfl)
 have _gK : @Eq ({P : Type} → [PartialOrder P] → [Fintype P] → List P → ℕ → ℕ → ℕ → ℕ) (@_P1.2.2.2.2.1) (@_gk) := (@congrArg _ ({P : Type} → [PartialOrder P] → [Fintype P] → List P → ℕ → ℕ → ℕ → ℕ) _ _ (fun z => z.2.2.2.2.1) _H1).trans (by rw [_c_F, _eH]; try rfl)
 have _eA:@Eq ({α : Type} → List α → (α → Bool) → List Nat) (@_P1.2.2.2.2.2) (@_C):=@congrArg _ ({α : Type} → List α → (α → Bool) → List Nat) _ _ (fun z => z.2.2.2.2.2) _H1
 have _E1:_P1=_V1:=(Prod.ext (Prod.ext (Prod.ext (Prod.ext _c_W (Prod.ext _c_F _gT)) (Prod.ext _gU (Prod.ext _gl _fi))) (Prod.ext (Prod.ext _gN (Prod.ext _gO _fG)) (Prod.ext (Prod.ext _fM _fW) (Prod.ext _fX _fH)))) (Prod.ext (Prod.ext (Prod.ext _eG (Prod.ext _fI _fc)) (Prod.ext _dh (Prod.ext _f3 _fq))) (Prod.ext (Prod.ext _fj (Prod.ext _gC _gf)) (Prod.ext (Prod.ext _eH _gJ) (Prod.ext _gK _eA)))))
 clear _H1 _c_W _c_F _gT _gU _gl _fi _gN _gO _fG _fM _fW _fX _fH _eG _fI _fc _dh _f3 _fq _fj _gC _gf _eH _gJ _gK _eA
 subst _E1
 have _p (i:Nat):_b [] i=0:=rfl
 have _q (x:Nat) (xs:List Nat):_b (x :: xs) 0=x:=rfl
 have _r (x:Nat) (xs:List Nat) (i:Nat):_b (x :: xs) (i+1)=_b xs i:=rfl
 have _bG:_fm [] []=true:=rfl
 have _bH (y:Nat) (ys:List Nat):_fm [] (y :: ys)=false:=rfl
 have _bI (x:Nat) (xs:List Nat):_fm (x :: xs) []=false:=rfl
 have _bJ (x y:Nat) (xs ys:List Nat):_fm (x :: xs) (y :: ys)=(Nat.beq x y && _fm xs ys):=rfl
 have _ch (x:List Nat):_eq x []=false:=rfl
 have _ci (x y:List Nat) (ys:List (List Nat)):_eq x (y :: ys)=(if _fm x y then true else _eq x ys):=rfl
 have _cd (x:Nat):_c6 x []=[x]:=rfl
 have _ce (x y:Nat) (ys:List Nat):_c6 x (y :: ys)=(if Nat.beq x y then y :: ys else if Nat.ble x y then x :: y :: ys else y :: _c6 x ys):=rfl
 have _dn:_cD []=[]:=rfl
 have _do (x:Nat) (xs:List Nat):_cD (x :: xs)=_c6 x (_cD xs):=rfl
 have _cA (mask i:Nat):_bC mask i []=[]:=rfl
 have _cB (mask i b:Nat) (bs:List Nat):_bC mask i (b :: bs)=(if Nat.beq (Nat.land (Nat.shiftRight mask i) 1) 1 then (i,b) :: _bC mask (i+1) bs else _bC mask (i+1) bs):=rfl
 have _df:_cy []=true:=rfl
 have _dg (a ba:Nat) (rest:List (Nat × Nat)):_cy ((a,ba) :: rest)=((rest.all fun (b,bb) => Nat.beq (Nat.land (Nat.shiftRight bb a) 1) 1 || Nat.beq (Nat.land (Nat.shiftRight ba b) 1) 1) && _cy rest):=rfl
 have _b2 (below:List Nat) (mask:Nat):_be below mask=_cy (_bC mask 0 below):=rfl
 have _cF (s:Nat):_s 0 s=[]:=rfl
 have _cG (k s:Nat):_s (k+1) s=s :: _s k (s+1):=rfl
 have _b3 (i mask:Nat):_cq [] i mask=[]:=rfl
 have _b4 (x:Nat) (xs:List Nat) (mask:Nat):_cq (x :: xs) 0 mask=Nat.lor x mask :: xs:=rfl
 have _b5 (x:Nat) (xs:List Nat) (i mask:Nat):_cq (x :: xs) (i+1) mask=x :: _cq xs i mask:=rfl
 have _c7 (b:Nat) (req:List Nat) (_bB:Nat):_dl 0 b req _bB=[[]]:=rfl
 have _c8 (fuel b : Nat) (req : List Nat) (_bB : Nat) : _dl (fuel + 1) b req _bB = ((_s b 0).flatMap fun v => let rv := _b req v; if Nat.beq (Nat.land (Nat.shiftRight _bB v) 1) 0 && Nat.beq (Nat.land _bB rv) rv then (_dl fuel b req (Nat.lor _bB (Nat.shiftLeft 1 v))).map (fun p => v :: p) else []) := rfl
 have _cP (_N _a7 v:Nat):_bv _N _a7 v []=[]:=rfl
 have _cQ (_N _a7 v bv:Nat) (bs:List Nat):_bv _N _a7 v (bv :: bs)=(if Nat.ble (v+1) _N || !Nat.beq (Nat.land bv _a7) _a7 then v :: _bv _N _a7 (v+1) bs else _bv _N _a7 (v+1) bs):=rfl
 have _di (bv idx acc:Nat):_cn bv idx [] acc=acc:=rfl
 have _dj (bv idx _gZ:Nat) (rest:List Nat) (acc:Nat):_cn bv idx (_gZ :: rest) acc=_cn bv (idx+1) rest (if Nat.beq (Nat.land (Nat.shiftRight bv _gZ) 1) 1 then Nat.lor acc (Nat.shiftLeft 1 idx) else acc):=rfl
 have _aU (_N : Nat) (below : List Nat) : _dC _N below = (let _a7 := (Nat.shiftLeft 1 _N) - 1; let keep := _bv _N _a7 0 below; keep.map fun _g3 => _cn (_b below _g3) 0 keep 0) := rfl
 have _b6 (u v:Nat):_ax u v []=false:=rfl
 have _b7 (u v x:Nat) (xs:List Nat):_ax u v (x :: xs)=(if Nat.beq x u then xs.any (Nat.beq v) else if Nat.beq x v then false else _ax u v xs):=rfl
 have _cX (full:Nat) (below _av _dP:List Nat):_cE full below _av _dP []=true:=rfl
 have _cY (full : Nat) (below _av _dP : List Nat) (u : Nat) (rest : List Nat) : _cE full below _av _dP (u :: rest) = ((rest.all fun v => if Nat.beq (Nat.land (Nat.shiftRight (_b below v) u) 1) 1 then true else let dm := Nat.land (_b _av v) (Nat.xor full (_b _av u)); let dp := Nat.land (_b _dP u) (Nat.xor full (_b _dP v)); Nat.ble 2 (_bZ dm + _bZ dp) && !(Nat.beq dm 0 && _be below dp) && !(Nat.beq dp 0 && _be below dm)) && _cE full below _av _dP rest) := rfl
 have _cH (im:Nat):_dK im []=some []:=rfl
 have _cI (im c : Nat) (cs : List Nat) : _dK im (c :: cs) = (let c' := c + Nat.land im 1; if Nat.ble 7 c' then none else match _dK (Nat.shiftRight im 1) cs with | none => none | some rs => some (c' :: rs)) := rfl
 have _cJ (m bit:Nat):_b0 m bit []=[]:=rfl
 have _cK (m bit o:Nat) (os:List Nat):_b0 m bit (o :: os)=((if Nat.beq (Nat.land m 1) 1 then Nat.lor o bit else o) :: _b0 (Nat.shiftRight m 1) bit os):=rfl
 have _cZ (pa bit mv im:Nat) (pds:List Nat):_bn pa bit mv im [] pds=([],[]):=rfl
 have _c0 (pa bit mv im rp:Nat) (rps:List Nat):_bn pa bit mv im (rp :: rps) []=([],[]):=rfl
 have _c1 (pa bit mv im rp pd : Nat) (rps pds : List Nat) : _bn pa bit mv im (rp :: rps) (pd :: pds) = (let (_gn, _fP) := _bn pa bit mv im rps pds; if Nat.beq (Nat.land rp pa) pa && Nat.ble rp (2 * pa) && Nat.beq (Nat.land im rp) rp then (Nat.lor rp bit :: _gn, Nat.lor pd mv :: _fP) else (_gn, _fP)) := rfl
 have _cu (bit mv im a:Nat) (rps pds trs tds:List Nat):_z bit mv im a [] rps pds trs tds=(rps,pds,trs,tds):=rfl
 have _cv (bit mv im a ba : Nat) (bs rps pds trs tds : List Nat) : _z bit mv im a (ba :: bs) rps pds trs tds = (if Nat.beq (Nat.land (Nat.shiftRight im a) 1) 0 then _z bit mv im (a + 1) bs rps pds trs tds else let pa := Nat.shiftLeft 1 a; let (_g4, _gS) := _bn pa bit mv im rps pds; _z bit mv im (a + 1) bs (Nat.lor pa bit :: rps) (Nat.lor ba mv :: pds) (_g4 ++ trs) (_gS ++ tds)) := rfl
 have _cf (n full r:Nat) (nb no rps pds trs tds:List Nat):_br n full r [] nb no rps pds trs tds=(nb,no,rps,pds,trs,tds):=rfl
 have _cg (n full r m : Nat) (ms nb no rps pds trs tds : List Nat) : _br n full r (m :: ms) nb no rps pds trs tds = (let vid := n + r; let bit := Nat.shiftLeft 1 vid; let mv := Nat.lor m bit; let im := Nat.lor (Nat.xor full m) (Nat.shiftLeft ((Nat.shiftLeft 1 r) - 1) n); let (rps', pds', trs', tds') := _z bit mv im 0 nb rps pds trs tds; let no' := _b0 m bit (no.take n) ++ (no.drop n) ++ [0]; let nb' := nb ++ [mv]; _br n full (r + 1) ms nb' no' rps' pds' trs' tds') := rfl
 have _c2 (rem:Nat):_eK rem []=false:=rfl
 have _c3 (rem rp:Nat) (rps:List Nat):_eK rem (rp :: rps)=(if Nat.beq (Nat.land rem rp) rp then true else _eK rem rps):=rfl
 have _dp:_er []=[]:=rfl
 have _dq (a:Nat) (as_:List Nat):_er (a :: as_)=(a :: as_).map (fun b => [a,b]) ++ _er as_:=rfl
 have _cR (a:Nat):_de a []=[]:=rfl
 have _cS (a b:Nat) (bs:List Nat):_de a (b :: bs)=(b :: bs).map (fun c => [a,b,c]) ++ _de a bs:=rfl
 have _cT:_dL []=[]:=rfl
 have _cU (a:Nat) (as_:List Nat):_dL (a :: as_)=_de a (a :: as_) ++ _dL as_:=rfl
 have _c4 (i acc:Nat):_d4 i [] acc=acc:=rfl
 have _c5 (i c:Nat) (cs:List Nat) (acc:Nat):_d4 i (c :: cs) acc=_d4 (i+1) cs (if Nat.beq c 6 then Nat.lor acc (Nat.shiftLeft 1 i) else acc):=rfl
 have _eV (Q:Type) [PartialOrder Q] [Fintype Q] (D:Finset Q):W Q D=Nat.card {σ : ↥D ≃ Fin D.card // StrictMono σ}:=rfl
 have _c9 (P:Type) [PartialOrder P]:_bk P 0=Set.univ:=rfl
 have _da (P:Type) [PartialOrder P] (t:ℕ):_bk P (t+1)=_bk P t \ {x ∈ _bk P t | ∀ z ∈ _bk P t, ¬ z < x}:=rfl
 have _bx (P:Type) [PartialOrder P] (t:ℕ):_c P t={x ∈ _bk P t | ∀ z ∈ _bk P t, ¬ z < x}:=rfl
 have _bs {P : Type} [PartialOrder P] (_a : List P) (w : P) : _m _a w = (by classical exact ∑ i ∈ (Finset.range _a.length).filter (fun i => ∃ hi : i < _a.length, _a[i] < w), 2 ^ i) := rfl
 have _af {P : Type} [PartialOrder P] (_a : List P) : _d _a = (by classical exact (List.range _a.length).map fun j => ∑ i ∈ (Finset.range _a.length).filter (fun i => ∃ (hi : i < _a.length) (hj : j < _a.length), _a[i] ≤ _a[j]), 2 ^ i) := rfl
 have _ay {P : Type} [PartialOrder P] (_a : List P) : _n _a = (by classical exact (List.range _a.length).map fun i => ∑ j ∈ (Finset.range _a.length).filter (fun j => ∃ (hi : i < _a.length) (hj : j < _a.length), _a[i] < _a[j]), 2 ^ j) := rfl
 have _az {P : Type} [PartialOrder P] (_a : List P) : _aa _a = (by classical exact (List.range _a.length).map fun i => ((Finset.range _a.length).filter (fun j => ∃ (hi : i < _a.length) (hj : j < _a.length), ¬ _a[i] ≤ _a[j] ∧ ¬ _a[j] ≤ _a[i])).card) := rfl
 have _b8 {α : Type} (r : α → α → Prop) (x : α):_dz r x []=[x]:=rfl
 have _b9 {α : Type} (r : α → α → Prop) (x y : α) (ys : List α) : _dz r x (y :: ys) = (by classical exact if r x y then x :: y :: ys else y :: _dz r x ys) := rfl
 have _co {α : Type} (r : α → α → Prop):_bl r []=[]:=rfl
 have _cp {α : Type} (r : α → α → Prop) (x : α) (xs:List α):_bl r (x :: xs)=_dz r x (_bl r xs):=rfl
 have _bj {P : Type} [Fintype P] (r : P → P → Prop) (S : Set P) : _aj r S = (by classical exact _bl r S.toFinset.toList) := rfl
 have _cL (P:Type) [PartialOrder P] [Fintype P] (_f:P → P → Prop) (r:ℕ):_b1 P _f r 0=(_aj _f (_c P 0),_aj _f (_c P 0)):=rfl
 have _cM (P : Type) [PartialOrder P] [Fintype P] (_f : P → P → Prop) (r t : ℕ) : _b1 P _f r (t + 1) = (let prev := (_b1 P _f r t).2; let lt1 := _aj (_E prev _f) (_c P (t + 1) ∩ _Y P r); (lt1, prev ++ lt1)) := rfl
 have _aZ (P:Type) [PartialOrder P] [Fintype P] (_f:P → P → Prop) (r t:ℕ):_k P _f r t=(_b1 P _f r t).2:=rfl
 have _at (P:Type) [PartialOrder P] [Fintype P] (_f:P → P → Prop) (r:ℕ):_h P _f r=_k P _f r (Fintype.card P):=rfl
 have _a8 {P : Type} (_a : List P) (M : ℕ) : _aF _a M = (by classical exact ((Finset.range _a.length).filter (fun i => M.testBit i = true)).biUnion (fun i => if hi : i < _a.length then {_a[i]} else ∅)) := rfl
 have _cj {P:Type} [PartialOrder P] [Fintype P] (_a:List P) (u v M:ℕ):_gk _a u v M=(if hu:u < _a.length then if hv:v < _a.length then F P _a[u] _a[v] (_aF _a M) else 0 else 0):=rfl
 have _eE (x a : Nat) (l : List Nat) : a ∈ _c6 x l ↔ a = x ∨ a ∈ l := by
  induction l with
  | nil =>
    simp [_cd,_ce]
  | cons y ys ih =>
    by_cases heq:x=y
    ·subst x
     simp [_cd,_ce]
    ·by_cases hle:x ≤ y
     ·simp [_cd,_ce,heq,hle,or_comm,or_left_comm,or_assoc]
     ·simp [_cd,_ce,heq,hle,ih,or_comm,or_left_comm,or_assoc]
 have _a4 (a : Nat) (l : List Nat) : a ∈ _cD l ↔ a ∈ l := by
  induction l with
  | nil =>
    simp [_dn,_do]
  | cons x xs ih =>
    simp [_dn,_do,_eE,ih]
 have _ed (x : Nat) (l : List Nat) (h : l.Pairwise (· < ·)) : (_c6 x l).Pairwise (· < ·) := by
   induction l with
   | nil =>
       simp [_cd,_ce]
   | cons y ys ih =>
       have hy:∀ a ∈ ys,y < a:=(List.pairwise_cons.mp h).1
       have ht:ys.Pairwise (· < ·):=(List.pairwise_cons.mp h).2
       by_cases heq:x=y
       · subst x
         simpa [_cd,_ce] using h
       · by_cases hle:x ≤ y
         · have hlt : x < y := by omega
           have hnew : (x :: y :: ys).Pairwise (· < ·) := by
             apply List.pairwise_cons.mpr
             constructor
             · intro a ha
               simp only [List.mem_cons] at ha
               rcases ha with rfl | ha
               · exact hlt
               · exact Nat.lt_trans hlt (hy a ha)
             · exact h
           simpa [_cd,_ce,heq,hle] using hnew
         · have hyx : y < x := by omega
           have hnew : (y :: _c6 x ys).Pairwise (· < ·) := by
             apply List.pairwise_cons.mpr
             constructor
             · intro a ha
               rcases (_eE x a ys).mp ha with rfl | ha
               · exact hyx
               · exact hy a ha
             · exact ih ht
           simpa [_cd,_ce,heq,hle] using hnew
 try clear _eE
 have _J (l : List Nat) : (_cD l).Pairwise (· < ·) := by
  induction l with
  | nil =>
    simp [_dn,_do]
  | cons x xs ih =>
    exact _ed x (_cD xs) ih
 try clear _ed
 have _eW (l : List Nat) : ∃ ds : List Nat, _cD (0 :: l) = 0 :: ds ∧ ds.Pairwise (· < ·) ∧ (∀ x, x ∈ ds ↔ 0 < x ∧ x ∈ l) := by
  have hmem0 : 0 ∈ _cD (0 :: l) := by
   simp only [_a4]
   simp
  have hpw:(_cD (0 :: l)).Pairwise (· < ·):=_J (0 :: l)
  cases hs:_cD (0 :: l) with
  | nil =>
    rw [hs] at hmem0
    cases hmem0
  | cons a ds =>
    rw [hs] at hmem0 hpw
    have _hb:=List.pairwise_cons.mp hpw
    have ha0 : a = 0 := by
     simp only [List.mem_cons] at hmem0
     rcases hmem0 with h0 | h0
     ·exact h0.symm
     ·exfalso
      have:=_hb.1 0 h0
      omega
    subst a
    refine ⟨ds,rfl,_hb.2, ?_⟩
    intro x
    constructor
    ·intro hx
     have _fg:0 < x:=_hb.1 x hx
     have _eX : x ∈ _cD (0 :: l) := by
      rw [hs]
      exact List.mem_cons_of_mem 0 hx
     simp only [_a4,List.mem_cons] at _eX
     rcases _eX with rfl | hxl
     ·omega
     ·exact ⟨_fg,hxl⟩
    ·rintro ⟨_fg,hxl⟩
     have _eX : x ∈ _cD (0 :: l) := by
      simp only [_a4]
      exact List.mem_cons_of_mem 0 hxl
     rw [hs,List.mem_cons] at _eX
     rcases _eX with rfl | hxds
     ·omega
     ·exact hxds
 have _a5 (below pds tds : List Nat) : (_dc below pds tds).Pairwise (· < ·) ∧ (∀ D ∈ _dc below pds tds, 0 < D) ∧ (∀ M : Nat, M ∈ (0 :: _dc below pds tds) ↔ M = 0 ∨ M ∈ below ++ pds ++ tds) := by
  obtain ⟨ds,hs,hpw,_cm⟩:=_eW (below ++ pds ++ tds)
  have hnd : _dc below pds tds = ds := by
   unfold _dc
   rw [hs]
  rw [hnd]
  refine ⟨hpw, ?_, ?_⟩
  ·intro D hD
   exact ((_cm D).mp hD).1
  ·intro M
   simp only [List.mem_cons,_cm]
   constructor
   ·rintro (rfl | ⟨_,hM⟩)
    ·exact Or.inl rfl
    ·exact Or.inr hM
   ·rintro (rfl | hM)
    ·exact Or.inl rfl
    ·by_cases h0:M=0
     ·exact Or.inl h0
     ·exact Or.inr ⟨by omega, hM⟩
 try clear _eW
 have _a0 (m : Nat) (hm : m < 65536) : _bZ m = ((Finset.range 16).filter (fun i => m.testBit i = true)).card := by
   have h (n:Nat) :
       ((Finset.range n).filter (fun i => m.testBit i=true)).card =
         ∑ i ∈ Finset.range n, if m.testBit i then 1 else 0 := by
     calc
       _ = ∑ i ∈ (Finset.range n).filter (fun i => m.testBit i=true),
           (1 : Nat) := by simp
       _ = _ := by
         rw [Finset.sum_filter]
   have hm0 : Nat.land m 1 = if m.testBit 0 then 1 else 0 := by
     simpa using (_z0 m 0)
   rw [h]
   simp only [_bZ,_z0,hm0,Finset.sum_range_succ,
     Finset.sum_range_zero,zero_add,Nat.add_assoc]
 have _bL {α β : Type} (_cs : Finset α) (α_w W : α → ℕ) (_cV : β → α → ℕ) (E : ℕ) (C1 : β → ℕ) (hE_pos : 0 < E) (hE_eq : E = ∑ M ∈ _cs, α_w M * W M) (p : β) (hC : C1 p = ∑ M ∈ _cs, α_w M * _cV p M) (hW : ∀ M ∈ _cs, W M ≤ 3 * _cV p M) : E ≤ 3 * C1 p := by
  rw [hE_eq,hC]
  calc
   (∑ M ∈ _cs, α_w M * W M) ≤
     ∑ M ∈ _cs, α_w M * (3 * _cV p M) := by
    apply Finset.sum_le_sum
    intro M hM
    exact Nat.mul_le_mul_left (α_w M) (hW M hM)
   _ = 3 * ∑ M ∈ _cs, α_w M * _cV p M := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro M hM
    ring
 have _bM {α β : Type} (_cs : Finset α) (α_w W : α → ℕ) (_cV : β → α → ℕ) (E : ℕ) (C1 : β → ℕ) (hE_pos : 0 < E) (hE_eq : E = ∑ M ∈ _cs, α_w M * W M) (p : β) (hC : C1 p = ∑ M ∈ _cs, α_w M * _cV p M) (hW : ∀ M ∈ _cs, 3 * _cV p M ≤ 2 * W M) : 3 * C1 p ≤ 2 * E := by
  rw [hE_eq,hC]
  calc
   3 * (∑ M ∈ _cs, α_w M * _cV p M) =
     ∑ M ∈ _cs, α_w M * (3 * _cV p M) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro M hM
    ring
   _ ≤ ∑ M ∈ _cs, α_w M * (2 * W M) := by
    apply Finset.sum_le_sum
    intro M hM
    exact Nat.mul_le_mul_left (α_w M) (hW M hM)
   _ = 2 * ∑ M ∈ _cs, α_w M * W M := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro M hM
    ring
 have _ap {α β : Type} (_cs : Finset α) (α_w W : α → ℕ) (_cV : β → α → ℕ) (E : ℕ) (C1 : β → ℕ) (hE_pos : 0 < E) (hE_eq : E = ∑ M ∈ _cs, α_w M * W M) (_eb : List (β × ℕ)) (_fg : 0 < (_eb.map Prod.snd).sum) (hC : ∀ pw ∈ _eb, C1 pw.1 = ∑ M ∈ _cs, α_w M * _cV pw.1 M) (hbad : ∀ pw ∈ _eb, 2 * E < 3 * C1 pw.1) (hcols : ∀ M ∈ _cs, (_eb.map (fun pw => 3 * pw.2 * _cV pw.1 M)).sum ≤ 2 * (_eb.map Prod.snd).sum * W M) : False := by
   try clear _cj _eV _b6 _b7 _cf _cg _cu _cv _af _aZ _df _dg _dp _dq _cT _cU _cR _cS _cL _cM _cA _cB _cX _cY _aU _c4 _c5 _at _p _q _r _c2 _c3 _az _cF _cG _b2 _b8 _b9 _cd _ce _cP _cQ _bx _bG _bH _bI _bJ _bs _a8 _ch _ci _ay _di _dj _c9 _da _co _cp _cZ _c0 _c1 _b3 _b4 _b5 _bj _dn _do _c7 _c8 _cH _cI _cJ _cK _bL _bM _a4 _a5 _J _a0
   have hrow:∀ pw ∈ _eb,
       (∑ M ∈ _cs, α_w M * (3 * pw.2 * _cV pw.1 M)) =
         3 * pw.2 * C1 pw.1 := by
     intro pw hpw
     rw [hC pw hpw,Finset.mul_sum]
     apply Finset.sum_congr rfl
     intro M hM
     ring
   have hexchange :
       (∑ M ∈ _cs,
         α_w M * (_eb.map (fun pw => 3 * pw.2 * _cV pw.1 M)).sum) =
       (_eb.map (fun pw => 3 * pw.2 * C1 pw.1)).sum := by
     rw [_z4]
     exact _z2 _ _ _ hrow
   have _cl :
       (∑ M ∈ _cs,
         α_w M * (_eb.map (fun pw => 3 * pw.2 * _cV pw.1 M)).sum) ≤
       2 * E * (_eb.map Prod.snd).sum := by
     calc
       (∑ M ∈ _cs,
           α_w M * (_eb.map (fun pw => 3 * pw.2 * _cV pw.1 M)).sum) ≤
           ∑ M ∈ _cs,
             α_w M * (2 * (_eb.map Prod.snd).sum * W M) := by
         apply Finset.sum_le_sum
         intro M hM
         exact Nat.mul_le_mul_left (α_w M) (hcols M hM)
       _ = 2 * E * (_eb.map Prod.snd).sum := by
         rw [hE_eq]
         simp -zetaDelta only [Finset.mul_sum,Finset.sum_mul]
         apply Finset.sum_congr rfl
         intro M hM
         ring
   have hweighted :
       (_eb.map (fun pw => 2 * E * pw.2+pw.2)).sum ≤
         (_eb.map (fun pw => 3 * pw.2 * C1 pw.1)).sum := by
     apply _z1
     intro pw hpw
     have hgap : 2 * E + 1 ≤ 3 * C1 pw.1 := by
       have:=hbad pw hpw
       omega
     have hmul:=Nat.mul_le_mul_left pw.2 hgap
     nlinarith
   rw [_z3] at hweighted
   rw [hexchange] at _cl
   omega
 have _v (l : List Nat) (i : Nat) (hi : i < l.length) : _b l i = l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
   cases i with
   | zero => simp [_p,_q,_r]
   | succ i =>
    have hi' : i < l.length := by
     simp only [List.length_cons] at hi
     omega
    simpa [_p,_q,_r] using ih i hi'
 have _aG (l1 l2 : List Nat) (i : Nat) (hi : i < l1.length) : _b (l1 ++ l2) i = _b l1 i := by
  induction l1 generalizing i with
  | nil => simp at hi
  | cons a l ih =>
   cases i with
   | zero => simp [_p,_q,_r]
   | succ i =>
    have hi' : i < l.length := by
     simp only [List.length_cons] at hi
     omega
    simpa [_p,_q,_r] using ih i hi'
 have _ab (l1 l2 : List Nat) (i : Nat) (hi : l1.length ≤ i) : _b (l1 ++ l2) i = _b l2 (i - l1.length) := by
  induction l1 generalizing i with
  | nil => simp
  | cons a l ih =>
   cases i with
   | zero => simp at hi
   | succ i =>
    have hi' : l.length ≤ i := by
     simp only [List.length_cons] at hi
     omega
    simpa [_p,_q,_r] using ih i hi'
 have _bi {α : Type} (f : α → Nat) (l : List α) (i : Nat) (hi : i < l.length) : _b (l.map f) i = f l[i] := by
  rw [_v (l.map f) i (by simpa using hi)]
  simp
 have _eo (a b : List Nat) : _fm a b = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [_bG,_bH,_bI,_bJ]
  | cons a as ih =>
   cases b with
   | nil => simp [_bG,_bH,_bI,_bJ]
   | cons b bs => simp [_bG,_bH,_bI,_bJ,ih]
 have _L (x : List Nat) (ls : List (List Nat)) : _eq x ls = true ↔ x ∈ ls := by
  induction ls with
  | nil => simp [_ch,_ci]
  | cons y ys ih =>
   simp only [_ch,_ci]
   cases hxy:_fm x y
   ·have hne : x ≠ y := by
     intro h
     have ht:=(_eo x y).mpr h
     rw [hxy] at ht
     cases ht
    simp only [Bool.false_eq_true, ↓reduceIte,ih,List.mem_cons,hne,false_or]
   ·have heq:x=y:=(_eo x y).mp hxy
    simp only [↓reduceIte,List.mem_cons,heq,true_or]
 try clear _eo
 have _O (k s : Nat) : (_s k s).length = k := by
  induction k generalizing s with
  | zero => simp [_cF,_cG]
  | succ k ih => simp [_cF,_cG,ih]
 have _P (k s x : Nat) : x ∈ _s k s ↔ s ≤ x ∧ x < s + k := by
  induction k generalizing s with
  | zero => simp [_cF,_cG]
  | succ k ih =>
   simp only [_cF,_cG,List.mem_cons,ih]
   omega
 have _T (k s i : Nat) (hi : i < (_s k s).length) : (_s k s)[i] = s + i := by
  have aux : ∀ k s i, i < k → _b (_s k s) i = s + i := by
   intro k
   induction k with
   | zero =>
    intro s i h
    omega
   | succ k ih =>
    intro s i h
    cases i with
    | zero => simp [_cF,_cG,_p,_q,_r]
    | succ i =>
     have h' : i < k := by omega
     simpa [_cF,_cG,_p,_q,_r,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ih (s+1) i h'
  have hi' : i < k := by simpa [_O] using hi
  rw [← _v (_s k s) i hi]
  exact aux k s i hi'
 have _dW (l : List Nat) (i mask : Nat) : (_cq l i mask).length = l.length := by
  induction l generalizing i with
  | nil => simp [_b3,_b4,_b5]
  | cons a l ih =>
   cases i with
   | zero => simp [_b3,_b4,_b5]
   | succ i => simp [_b3,_b4,_b5,ih]
 have _fr (l : List Nat) (i j mask : Nat) (hi : i < l.length) : _b (_cq l i mask) j = if j = i then Nat.lor (_b l i) mask else _b l j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a l ih =>
   cases i with
   | zero =>
    cases j <;> simp [_b3,_b4,_b5,_p,_q,_r]
   | succ i =>
    have hi' : i < l.length := by
     simp only [List.length_cons] at hi
     omega
    cases j with
    | zero => simp [_b3,_b4,_b5,_p,_q,_r]
    | succ j => simpa [_b3,_b4,_b5,_p,_q,_r] using ih i j hi'
 have _bK (mask _bQ i b : Nat) (bs : List Nat) : (i, b) ∈ _bC mask _bQ bs ↔ ∃ idx < bs.length, i = _bQ + idx ∧ b = _b bs idx ∧ mask.testBit i = true := by
   induction bs generalizing _bQ i b with
   | nil =>
       simp [_cA,_cB]
   | cons x xs ih =>
       have _eT :
           (∃ idx < (x :: xs).length,
             i=_bQ+idx∧b=_b (x :: xs) idx ∧
               mask.testBit i=true) ↔
           (i=_bQ∧b=x∧mask.testBit i=true) ∨
             ∃ idx < xs.length,
               i=(_bQ+1)+idx∧b=_b xs idx ∧
                 mask.testBit i = true := by
         constructor
         · rintro ⟨k,hk,hi,hb,ht⟩
           cases k with
           | zero =>
               left
               simpa [_p,_q,_r] using And.intro hi (And.intro hb ht)
           | succ k =>
               right
               refine ⟨k, ?_, ?_, ?_,ht⟩
               · simp only [List.length_cons] at hk
                 omega
               · omega
               · simpa [_p,_q,_r] using hb
         · rintro (⟨hi,hb,ht⟩ | ⟨k,hk,hi,hb,ht⟩)
           · refine ⟨0, by simp, ?_, ?_, ht⟩
             · simpa using hi
             · simpa [_p,_q,_r] using hb
           · refine ⟨k+1, ?_, ?_, ?_,ht⟩
             · simp only [List.length_cons]
               omega
             · omega
             · simpa [_p,_q,_r] using hb
       rw [_eT]; simp only [_cA,_cB]; rw [_z9]
       cases h:mask.testBit _bQ
       · simp only [Bool.false_eq_true, ↓reduceIte,ih]
         constructor
         · exact Or.inr
         · rintro (⟨hi,_,ht⟩ | ht)
           · subst i
             rw [h] at ht
             cases ht
           · exact ht
       · simp only [↓reduceIte,List.mem_cons,Prod.mk.injEq,ih]
         constructor
         · rintro (⟨rfl,rfl⟩ | ht)
           · exact Or.inl ⟨rfl,rfl,h⟩
           · exact Or.inr ht
         · rintro (⟨rfl,rfl,_⟩ | ht)
           · exact Or.inl ⟨rfl,rfl⟩
           · exact Or.inr ht
 have _dE (mask _bQ : Nat) (bs : List Nat) : (_bC mask _bQ bs).Pairwise (fun p q => p.1 < q.1) := by
   induction bs generalizing _bQ with
   | nil =>
       simp [_cA,_cB]
   | cons x xs ih =>
       simp only [_cA,_cB,_z9]
       cases h:mask.testBit _bQ
       · simpa only [Bool.false_eq_true, ↓reduceIte] using ih (_bQ+1)
       · simp only [↓reduceIte,List.pairwise_cons]
         refine ⟨?_,ih (_bQ+1)⟩
         intro q hq
         rcases q with ⟨i,b⟩
         obtain ⟨k,hk,hi,hb,ht⟩ :=
           (_bK mask (_bQ+1) i b xs).mp hq
         change _bQ < i
         omega
 have _ee (ps : List (Nat × Nat)) : _cy ps = true ↔ ps.Pairwise (fun p q => q.2.testBit p.1 = true ∨ p.2.testBit q.1 = true) := by
   induction ps with
   | nil =>
       simp [_df,_dg]
   | cons p ps ih =>
       rcases p with ⟨a,ba⟩
       have hall :
           (ps.all fun (b,bb) =>
             Nat.beq (Nat.land (Nat.shiftRight bb a) 1) 1 ||
               Nat.beq (Nat.land (Nat.shiftRight ba b) 1) 1)=true ↔
           ∀ q ∈ ps, q.2.testBit a = true ∨ ba.testBit q.1 = true := by
         rw [List.all_eq_true]
         constructor
         · intro h q hq
           rcases q with ⟨b,bb⟩
           simpa only [Bool.or_eq_true,_z9] using h (b,bb) hq
         · intro h q hq
           rcases q with ⟨b,bb⟩
           simpa only [Bool.or_eq_true,_z9] using h (b,bb) hq
       change
         (((ps.all fun (b,bb) =>
           Nat.beq (Nat.land (Nat.shiftRight bb a) 1) 1 ||
             Nat.beq (Nat.land (Nat.shiftRight ba b) 1) 1) &&
           _cy ps)=true) ↔ _
       rw [Bool.and_eq_true,hall,ih,List.pairwise_cons]
 have _Z (below : List Nat) (mask : Nat) : _be below mask = true ↔ ∀ i < below.length, ∀ j < below.length, mask.testBit i = true → mask.testBit j = true → i ≠ j → ((_b below j).testBit i = true ∨ (_b below i).testBit j = true) := by
  rw [_b2,_ee,_z10 _ (_dE mask 0 below)]
  constructor
  ·intro h i hi j hj hmi hmj hij
   have hpi : (i, _b below i) ∈ _bC mask 0 below := by
    apply (_bK mask 0 i (_b below i) below).mpr
    exact ⟨i, hi, by simp, rfl, hmi⟩
   have hpj : (j, _b below j) ∈ _bC mask 0 below := by
    apply (_bK mask 0 j (_b below j) below).mpr
    exact ⟨j, hj, by simp, rfl, hmj⟩
   exact h (i,_b below i) hpi (j,_b below j) hpj hij
  ·intro h p hp q hq hne
   rcases p with ⟨i,bi⟩
   rcases q with ⟨j,bj⟩
   obtain ⟨ki,hki,hi,hbi,hmi⟩ :=
    (_bK mask 0 i bi below).mp hp
   obtain ⟨kj,hkj,hj,hbj,hmj⟩ :=
    (_bK mask 0 j bj below).mp hq
   simp only [Nat.zero_add] at hi hj
   subst i
   subst j
   subst bi
   subst bj
   exact h ki hki kj hkj hmi hmj hne
 try clear _ee _dE _bK
 have _u (u v : Nat) (l : List Nat) (_ah : l.Nodup) (h : _ax u v l = true) : u ∈ l ∧ v ∈ l ∧ u ≠ v := by
  induction l with
  | nil =>
    simp [_b6,_b7] at h
  | cons x xs ih =>
    have hn:x ∉ xs∧xs.Nodup:=List.nodup_cons.mp _ah
    by_cases hx:x=u
    ·subst x
     have hv : v ∈ xs := by
      simpa [_b6,_b7,List.any_eq_true] using h
     refine ⟨by simp, by simp [hv], ?_⟩
     intro he
     subst v
     exact hn.1 hv
    ·by_cases hy:x=v
     ·simp [_b6,_b7,hx,hy] at h
      exact (hx (hy.trans h.1)).elim
     ·have ht : _ax u v xs = true := by
       simpa [_b6,_b7,hx,hy] using h
      obtain ⟨hu,hv,hne⟩:=ih hn.2 ht
      exact ⟨by simp [hu], by simp [hv], hne⟩
 have _o (u v : Nat) (pref suf : List Nat) (_ah : (pref ++ v :: suf).Nodup) : _ax u v (pref ++ v :: suf) = true ↔ u ∈ pref := by
  induction pref with
  | nil =>
    have hn:v ∉ suf:=(List.nodup_cons.mp _ah).1
    by_cases hvu:v=u
    ·subst u
     simp [_b6,_b7,List.any_eq_true,hn]
    ·simp [_b6,_b7,hvu]
  | cons x xs ih =>
    have hn : x ∉ xs ++ v :: suf ∧ (xs ++ v :: suf).Nodup := by
     simpa using (List.nodup_cons.mp _ah)
    have hxv : x ≠ v := by
     intro h
     apply hn.1
     rw [h]
     simp
    by_cases hxu:x=u
    ·subst u
     simp [_b6,_b7,List.any_eq_true]
    ·simp [_b6,_b7,hxu,Ne.symm hxu,hxv,ih hn.2]
 have _dA (l : List Nat) (i mask : Nat) : (_cq l i mask).length = l.length := by
  induction l generalizing i with
  | nil => simp [_b3,_b4,_b5]
  | cons x xs ih =>
    cases i with
    | zero => simp [_b3,_b4,_b5]
    | succ i => simp [_b3,_b4,_b5,ih]
 have _d6 (k s : Nat) : (_s k s).length = k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp [_cF,_cG,ih]
 have _ef (xs acc : List Nat) (f : Nat → Bool) (g : Nat → Nat) : (xs.foldl (fun as v => if f v then _cq as v (g v) else as) acc).length = acc.length := by
   induction xs generalizing acc with
   | nil => rfl
   | cons x xs ih =>
       simp only [List.foldl_cons,ih]
       split <;> simp [_dA]
 have _bf (rB s0 s1 s2 _j : Nat) (below : List Nat) : (_eJ rB s0 s1 s2 _j below).length = _j := by
  simp only [_eJ,_ef,_dA,_z11,
   List.length_map,_d6,ite_self]
 try clear _d6 _ef _dA
 have _ex (_N _a7 : Nat) (bs : List Nat) (_bQ v : Nat) (hv : v ∈ _bv _N _a7 _bQ bs) : _bQ ≤ v := by
  induction bs generalizing _bQ with
  | nil =>
    simp [_cP,_cQ] at hv
  | cons a xs ih =>
    simp only [_cP,_cQ] at hv
    split at hv
    ·simp only [List.mem_cons] at hv
     rcases hv with h | h
     ·omega
     ·have hh:=ih (_bQ+1) h
      omega
    ·have hh:=ih (_bQ+1) hv
     omega
 have _dF (_N _a7 : Nat) (bs : List Nat) (_bQ : Nat) : (_bv _N _a7 _bQ bs).Pairwise (· < ·) := by
  induction bs generalizing _bQ with
  | nil =>
    simp [_cP,_cQ]
  | cons a xs ih =>
    simp only [_cP,_cQ]
    split
    ·apply List.pairwise_cons.mpr
     refine ⟨?_,ih (_bQ+1)⟩
     intro v hv
     have h:=_ex _N _a7 xs (_bQ+1) v hv
     omega
    ·exact ih (_bQ+1)
 try clear _ex
 have _ak (_N _a7:Nat) (below:List Nat) :
  (_bv _N _a7 0 below).Pairwise (· < ·):=_dF _N _a7 below 0
 try clear _dF
 have _aS (_N : Nat) (below : List Nat) : (_dC _N below).length = (_bv _N ((Nat.shiftLeft 1 _N) - 1) 0 below).length := by
  simp [_aU]
 have _bE (m bit : Nat) (os : List Nat) : (_b0 m bit os).length = os.length := by
  induction os generalizing m with
  | nil => rfl
  | cons o os ih =>
    simp only [_cJ,_cK,List.length_cons]
    rw [ih]
 have _cb (m bit : Nat) (os : List Nat) (i : Nat) (hi : i < os.length) : _b (_b0 m bit os) i = if m.testBit i then Nat.lor (_b os i) bit else _b os i := by
  induction os generalizing m i with
  | nil => simp at hi
  | cons o os ih =>
    cases i with
    | zero =>
      have hland : Nat.land m 1 = if m.testBit 0 then 1 else 0 := by
       simpa using _z0 m 0
      simp only [_cJ,_cK,_p,_q,_r]
      rw [hland]
      cases hm:m.testBit 0 <;> simp [hm]
    | succ i =>
      have hi' : i < os.length := by
       simpa using hi
      simpa [_cJ,_cK,_p,_q,_r,Nat.testBit_shiftRight,Nat.add_comm] using
       (ih (Nat.shiftRight m 1) i hi')
 have _M (rem : Nat) (rps : List Nat) : _eK rem rps = true ↔ ∃ rp ∈ rps, Nat.land rem rp = rp := by
  induction rps with
  | nil => simp [_c2,_c3]
  | cons rp rps ih =>
    simp only [_c2,_c3]
    cases h:Nat.beq (Nat.land rem rp) rp
    ·have hne : Nat.land rem rp ≠ rp := by
      intro he
      rw [he,Nat.beq_refl] at h
      cases h
     simp only [Bool.false_eq_true, ↓reduceIte,ih,List.mem_cons]
     constructor
     ·rintro ⟨a,ha,he⟩
      exact ⟨a,Or.inr ha,he⟩
     ·rintro ⟨a,rfl | ha,he⟩
      ·exact (hne he).elim
      ·exact ⟨a,ha,he⟩
    ·have heq:Nat.land rem rp=rp:=Nat.eq_of_beq_eq_true h
     simp only [↓reduceIte,List.mem_cons,true_iff]
     exact ⟨rp,Or.inl rfl,heq⟩
 have _et (l : List Nat) : ∀ a b, l.Pairwise (· < ·) → a ∈ l → b ∈ l → a ≤ b → [a, b] ∈ _er l := by
  induction l with
  | nil =>
    intro a b hpw ha hb hab
    simp at ha
  | cons x xs ih =>
    intro a b hpw ha hb hab
    have hx:=(List.pairwise_cons.mp hpw).1
    have hxs:=(List.pairwise_cons.mp hpw).2
    rcases List.mem_cons.mp ha with hax | ha
    ·subst a
     change [x,b] ∈ (x :: xs).map (fun y => [x,y]) ++ _er xs
     exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨b,hb,rfl⟩))
    ·have hb' : b ∈ xs := by
      rcases List.mem_cons.mp hb with hbx | hb
      ·subst b
       have hlt:=hx a ha
       omega
      ·exact hb
     change [a,b] ∈ (x :: xs).map (fun y => [x,y]) ++ _er xs
     exact List.mem_append.mpr (Or.inr (ih a b hxs ha hb' hab))
 have _eg (l : List Nat) : ∀ a b c, l.Pairwise (· < ·) → b ∈ l → c ∈ l → b ≤ c → [a, b, c] ∈ _de a l := by
  induction l with
  | nil =>
    intro a b c hpw hb hc hbc
    simp at hb
  | cons x xs ih =>
    intro a b c hpw hb hc hbc
    have hx:=(List.pairwise_cons.mp hpw).1
    have hxs:=(List.pairwise_cons.mp hpw).2
    rcases List.mem_cons.mp hb with hbx | hb
    ·subst b
     change [a,x,c] ∈
      (x :: xs).map (fun y => [a,x,y]) ++ _de a xs
     exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨c,hc,rfl⟩))
    ·have hc' : c ∈ xs := by
      rcases List.mem_cons.mp hc with hcx | hc
      ·subst c
       have hlt:=hx b hb
       omega
      ·exact hc
     change [a,b,c] ∈
      (x :: xs).map (fun y => [a,x,y]) ++ _de a xs
     exact List.mem_append.mpr (Or.inr (ih a b c hxs hb hc' hbc))
 have _eh (l : List Nat) : ∀ a b c, l.Pairwise (· < ·) → a ∈ l → b ∈ l → c ∈ l → a ≤ b → b ≤ c → [a, b, c] ∈ _dL l := by
  induction l with
  | nil =>
    intro a b c hpw ha hb hc hab hbc
    simp at ha
  | cons x xs ih =>
    intro a b c hpw ha hb hc hab hbc
    have hx:=(List.pairwise_cons.mp hpw).1
    have hxs:=(List.pairwise_cons.mp hpw).2
    rcases List.mem_cons.mp ha with hax | ha
    ·subst a
     change [x,b,c] ∈ _de x (x :: xs) ++ _dL xs
     exact List.mem_append.mpr
      (Or.inl (_eg (x :: xs) x b c hpw hb hc hbc))
    ·have hb' : b ∈ xs := by
      rcases List.mem_cons.mp hb with hbx | hb
      ·subst b
       have hlt:=hx a ha
       omega
      ·exact hb
     have hc' : c ∈ xs := by
      rcases List.mem_cons.mp hc with hcx | hc
      ·subst c
       have hlt:=hx a ha
       omega
      ·exact hc
     change [a,b,c] ∈ _de x (x :: xs) ++ _dL xs
     exact List.mem_append.mpr
      (Or.inr (ih a b c hxs ha hb' hc' hab hbc))
 try clear _eg
 have _aP (_fN _ff _e0 : List Nat) (a : Nat) (ha : a ∈ _fN) : [a] ∈ _dD _fN _ff _e0 := by
   have h:[a] ∈ _fN.map (fun x => [x]) :=
     List.mem_map.mpr ⟨a,ha,rfl⟩
   simp [_dD,h]
 have _aQ (_fN _ff _e0 : List Nat) (a b : Nat) (hpw : _ff.Pairwise (· < ·)) (ha : a ∈ _ff) (hb : b ∈ _ff) (hab : a ≤ b) : [a, b] ∈ _dD _fN _ff _e0 := by
  have h:=_et _ff a b hpw ha hb hab
  simp [_dD,h]
 try clear _et
 have _aR (_fN _ff _e0 : List Nat) (a b c : Nat) (hpw : _e0.Pairwise (· < ·)) (ha : a ∈ _e0) (hb : b ∈ _e0) (hc : c ∈ _e0) (hab : a ≤ b) (hbc : b ≤ c) : [a, b, c] ∈ _dD _fN _ff _e0 := by
  have h:=_eh _e0 a b c hpw ha hb hc hab hbc
  simp [_dD,h]
 try clear _eh
 have _eB (fuel _j : Nat) (req : List Nat) (_bB : Nat) (pref rem : List Nat) (_gg : ∀ w, _bB.testBit w = true ↔ w ∈ pref) (hpref_nd : pref.Nodup) : rem ∈ _dl fuel _j req _bB ↔ rem.length = fuel ∧ (pref ++ rem).Nodup ∧ (∀ v ∈ rem, v < _j) ∧ (∀ v ∈ rem, ∀ u, (_b req v).testBit u = true → _ax u v (pref ++ rem) = true) := by
  induction fuel generalizing _bB pref rem with
  | zero =>
    constructor
    ·intro h
     have hr : rem = [] := by simpa [ _c7, _c8] using h
     subst rem
     simp [hpref_nd]
    ·rintro ⟨_ba,_,_,_⟩
     have hr : rem = [] := by
      cases rem with
      | nil => rfl
      | cons x xs => simp at _ba
     subst rem
     simp [_c7,_c8]
  | succ fuel ih =>
    cases rem with
    | nil =>
      simp [_c7,_c8,List.mem_flatMap]
    | cons v rest =>
      have _eT :
        v :: rest ∈ _dl (fuel+1) _j req _bB ↔
         v < _j∧_bB.testBit v=false ∧
         (∀ u,(_b req v).testBit u=true →
          _bB.testBit u=true) ∧
         rest ∈ _dl fuel _j req
          (Nat.lor _bB (Nat.shiftLeft 1 v)) := by
       constructor
       ·intro h
        simp only [_c7,_c8,List.mem_flatMap] at h
        obtain ⟨w,hw,hm⟩:=h
        split at hm
        next hc =>
         obtain ⟨p,hp,heq⟩:=List.mem_map.mp hm
         have hwv:w=v:=(List.cons.inj heq).1
         have hpr:p=rest:=(List.cons.inj heq).2
         subst w
         subst p
         have hc' :
           Nat.beq (Nat.land (Nat.shiftRight _bB v) 1) 0=true ∧
           Nat.beq (Nat.land _bB (_b req v)) (_b req v) =
            true := by
          simpa using hc
         refine ⟨?_,(_z6 _bB v).mp hc'.1,
          ?_,hp⟩
         ·have:=(_P _j 0 v).mp hw
          omega
         ·apply (_z12 _bB (_b req v)).mp
          simpa using hc'.2
        next _ =>
         simp at hm
       ·rintro ⟨hv,hfree,hreq,hr⟩
        have hc :
          (Nat.beq (Nat.land (Nat.shiftRight _bB v) 1) 0 &&
           Nat.beq (Nat.land _bB (_b req v)) (_b req v)) =
           true := by
         have h1 :=
          (_z6 _bB v).mpr hfree
         have h2:Nat.beq (Nat.land _bB (_b req v))
           (_b req v) = true := by
          have heq :=
           (_z12 _bB (_b req v)).mpr hreq
          simpa using heq
         rw [h1,h2]
         rfl
        simp only [_c7,_c8,List.mem_flatMap]
        refine ⟨v, (_P _j 0 v).mpr (by omega), ?_⟩
        simp only [hc, ↓reduceIte,List.mem_map]
        exact ⟨rest,hr,rfl⟩
      have hbitone : ∀ k, (1 : Nat).testBit k = true ↔ k = 0 := by
       intro k
       cases k with
       | zero => simp
       | succ k =>
         have hz : (1 : Nat).testBit (k + 1) = false := by
          cases ht:(1:Nat).testBit (k+1) with
          | false => rfl
          | true =>
            have hlarge:2 ^ (k+1)≤1 :=
             Nat.ge_two_pow_of_testBit ht
            have hpow : 2 ≤ 2 ^ (k + 1) := by
             calc
              2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (k + 1) := by
               gcongr <;> omega
            omega
         simp [hz]
      have hshift : ∀ w, (Nat.shiftLeft 1 v).testBit w = true ↔ w = v := by
       intro w
       by_cases h:v ≤ w
       ·simp [Nat.testBit_shiftLeft,hbitone,h] <;> omega
       ·simp [Nat.testBit_shiftLeft,hbitone,h] <;> omega
      have hplaced' :
        ∀ w,(Nat.lor _bB (Nat.shiftLeft 1 v)).testBit w=true ↔
         w ∈ pref ++ [v] := by
       intro w
       change (_bB ||| Nat.shiftLeft 1 v).testBit w=true ↔ w ∈ pref ++ [v]
       rw [Nat.testBit_or,Bool.or_eq_true,_gg,hshift]
       simp
      constructor
      ·intro h
       obtain ⟨hv,hfree,hreq,hr⟩:=_eT.mp h
       have hvnot : v ∉ pref := by
        intro hm
        have ht:=(_gg v).mpr hm
        simp [hfree] at ht
       have hpref' : (pref ++ [v]).Nodup := by
        apply List.nodup_append.mpr
        refine ⟨hpref_nd, by simp, ?_⟩
        intro x hx y hy hxy
        have hyv : y = v := by simpa using hy
        subst y
        subst x
        exact hvnot hx
       obtain ⟨_ba,hnd',_fs,_gr⟩ :=
        (ih _ _ _ hplaced' hpref').mp hr
       have hnd : (pref ++ v :: rest).Nodup := by
        simpa [List.append_assoc] using hnd'
       refine ⟨by simp [_ba], hnd, ?_, ?_⟩
       ·intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        ·exact hv
        ·exact _fs x hx
       ·intro x hx u hu
        rcases List.mem_cons.mp hx with rfl | hx
        ·apply (_o u x pref rest hnd).mpr
         exact (_gg u).mp (hreq u hu)
        ·have hh:=_gr x hx u hu
         simpa [List.append_assoc] using hh
      ·rintro ⟨_ba,hnd,_fs,_gr⟩
       have hv : v < _j := _fs v (by simp)
       have hvnot : v ∉ pref := by
        intro hm
        have _gD:=(List.nodup_append.mp hnd).2.2
        exact _gD v hm v (by simp) rfl
       have hfree : _bB.testBit v = false := by
        cases ht:_bB.testBit v with
        | false => rfl
        | true => exact False.elim (hvnot ((_gg v).mp ht))
       have hreq:∀ u,(_b req v).testBit u=true →
         _bB.testBit u = true := by
        intro u hu
        apply (_gg u).mpr
        apply (_o u v pref rest hnd).mp
        exact _gr v (by simp) u hu
       have hpref' : (pref ++ [v]).Nodup := by
        apply List.nodup_append.mpr
        refine ⟨hpref_nd, by simp, ?_⟩
        intro x hx y hy hxy
        have hyv : y = v := by simpa using hy
        subst y
        subst x
        exact hvnot hx
       have hr:rest ∈ _dl fuel _j req
         (Nat.lor _bB (Nat.shiftLeft 1 v)) := by
        apply (ih _ _ _ hplaced' hpref').mpr
        refine ⟨?_, ?_, ?_, ?_⟩
        ·simp only [List.length_cons] at _ba
         omega
        ·simpa [List.append_assoc] using hnd
        ·intro x hx
         exact _fs x (by simp [hx])
        ·intro x hx u hu
         have hh := _gr x (by simp [hx]) u hu
         simpa [List.append_assoc] using hh
       exact _eT.mpr ⟨hv,hfree,hreq,hr⟩
 have _aH (_j : Nat) (req : List Nat) (perm : List Nat) : perm ∈ _dl _j _j req 0 ↔ perm.length = _j ∧ perm.Nodup ∧ (∀ v ∈ perm, v < _j) ∧ (∀ u, ∀ v < _j, (_b req v).testBit u = true → _ax u v perm = true) := by
  have hgen:=_eB _j _j req 0 [] perm
   (by intro w; simp) (by simp)
  simp only [List.nil_append] at hgen
  constructor
  ·intro h
   obtain ⟨_ba,hnd,_fs,_gr⟩:=hgen.mp h
   refine ⟨_ba,hnd,_fs, ?_⟩
   have _dU : perm.toFinset ⊆ Finset.range _j := by
    intro v hv
    exact Finset.mem_range.mpr (_fs v (List.mem_toFinset.mp hv))
   have _ez : perm.toFinset.card = _j := by
    rw [List.toFinset_card_of_nodup hnd,_ba]
   have heq : perm.toFinset = Finset.range _j := by
    apply Finset.eq_of_subset_of_card_le _dU
    simp [_ez]
   intro u v hv hu
   have _cm : v ∈ perm := by
    apply List.mem_toFinset.mp
    rw [heq]
    exact Finset.mem_range.mpr hv
   exact _gr v _cm u hu
  ·rintro ⟨_ba,hnd,_fs,_gr⟩
   apply hgen.mpr
   refine ⟨_ba,hnd,_fs, ?_⟩
   intro v hv u hu
   exact _gr u v (_fs v hv) hu
 try clear _eB
 have _db (_j : Nat) (req : List Nat) (perm : List Nat) (_ba : perm.length = _j) (_ah : perm.Nodup) (_cm : ∀ v ∈ perm, v < _j) (_cl : ∀ v < _j, _b req v < Nat.shiftLeft 1 _j) (_gr : ∀ u < _j, ∀ v < _j, (_b req v).testBit u = true → _ax u v perm = true) : perm ∈ _dl _j _j req 0 := by
  apply (_aH _j req perm).mpr
  refine ⟨_ba,_ah,_cm, ?_⟩
  intro u v hv hu
  apply _gr u ?_ v hv hu
  by_contra hn
  have hle : _j ≤ u := by omega
  have hp : 2 ^ _j ≤ 2 ^ u := by
   gcongr <;> omega
  have _bw:2 ^ u ≤ _b req v:=Nat.ge_two_pow_of_testBit hu
  have hb:=_cl v hv
  have hs : Nat.shiftLeft 1 _j = 2 ^ _j := by
   simp [Nat.shiftLeft_eq]
  rw [hs] at hb
  omega
 have _dB (xs : List Nat) (cond : Nat → Bool) (init : List Nat) (_j v u : Nat) (_ba : init.length = _j) (hv : v < _j) (hxs : ∀ w ∈ xs, w < _j) (_bw : (_b (xs.foldl (fun acc w => if cond w then _cq acc w (Nat.shiftLeft 1 (w - 1)) else acc) init) v).testBit u = true) : (_b init v).testBit u = true ∨ (v ∈ xs ∧ cond v = true ∧ u = v - 1) := by
   induction xs generalizing init with
   | nil =>
       exact Or.inl _bw
   | cons w ws ih =>
       have hw : w < _j := hxs w (by simp)
       have hws : ∀ x ∈ ws, x < _j := by
         intro x hx
         exact hxs x (by simp [hx])
       by_cases hc:cond w=true
       · have _hc : (_cq init w (Nat.shiftLeft 1 (w - 1))).length = _j := by
           simpa only [_dW] using _ba
         have hb :
             (_b
               (ws.foldl
                 (fun acc x =>
                   if cond x then _cq acc x (Nat.shiftLeft 1 (x - 1))
                   else acc)
                 (_cq init w (Nat.shiftLeft 1 (w - 1)))) v).testBit u = true := by
           simpa only [List.foldl_cons,hc,if_true] using _bw
         rcases ih _ _hc hws hb with h | h
         · have hw' : w < init.length := by simpa only [_ba] using hw
           rw [_fr init w v _ hw'] at h
           by_cases hvw:v=w
           · subst v
             simp only [if_pos rfl] at h
             have hh :
                 (_b init w).testBit u = true ∨ u = w - 1 := by
               have hpow : Nat.shiftLeft 1 (w - 1) = 2 ^ (w - 1) := by
                 simp [Nat.shiftLeft_eq]
               change ((_b init w) ||| Nat.shiftLeft 1 (w - 1)).testBit u=true at h
               rw [hpow,Nat.testBit_or,Nat.testBit_two_pow,
                 Bool.or_eq_true,decide_eq_true_eq] at h
               rcases h with h | h
               · exact Or.inl h
               · exact Or.inr h.symm
             rcases hh with hh | hh
             · exact Or.inl hh
             · exact Or.inr ⟨by simp, hc, hh⟩
           · simp only [if_neg hvw] at h
             exact Or.inl h
         · exact Or.inr ⟨List.mem_cons_of_mem _ h.1,h.2⟩
       · have hc' : cond w = false := by
           cases he:cond w with
           | false => rfl
           | true => exact False.elim (hc he)
         have hb :
             (_b
               (ws.foldl
                 (fun acc x =>
                   if cond x then _cq acc x (Nat.shiftLeft 1 (x - 1))
                   else acc) init) v).testBit u = true := by
           simpa only [List.foldl_cons,hc',Bool.false_eq_true,if_false] using _bw
         rcases ih _ _ba hws hb with h | h
         · exact Or.inl h
         · exact Or.inr ⟨List.mem_cons_of_mem _ h.1,h.2⟩
 have _dM (init : List Nat) (i mask v u : Nat) (hi : i < init.length) (_bw : (_b (_cq init i mask) v).testBit u = true) : (_b init v).testBit u = true ∨ (v = i ∧ mask.testBit u = true) := by
  rw [_fr init i v mask hi] at _bw
  by_cases h:v=i
  ·subst v
   simp only [if_pos rfl] at _bw
   have hh :
     (_b init i).testBit u = true ∨ mask.testBit u = true := by
    change ((_b init i) ||| mask).testBit u=true at _bw
    simpa [Nat.testBit_or] using _bw
   rcases hh with hh | hh
   ·exact Or.inl hh
   ·exact Or.inr ⟨rfl,hh⟩
  ·simp only [if_neg h] at _bw
   exact Or.inl _bw
 try clear _fr
 have _bb (rB s0 s1 s2 _j : Nat) (below : List Nat) (v u : Nat) (hv : v < _j) (_bw : (_b (_eJ rB s0 s1 s2 _j below) v).testBit u = true) : (u < _j ∧ (if u = v then (_b below v).testBit v = false else (_b below v).testBit u = true)) ∨ (2 ≤ _j ∧ v = 1 ∧ u = 0) ∨ (s0 = 3 ∧ 3 ≤ _j ∧ v = 2 ∧ u = 1) ∨ (1 ≤ rB ∧ s0 + 1 ≤ v ∧ v < min _j (s0 + s1) ∧ u = v - 1 ∧ Nat.xor (_b below v) (Nat.shiftLeft 1 v) = Nat.xor (_b below (v - 1)) (Nat.shiftLeft 1 (v - 1))) ∨ (2 ≤ rB ∧ s0 + s1 + 1 ≤ v ∧ v < min _j (s0 + s1 + s2) ∧ u = v - 1 ∧ Nat.xor (_b below v) (Nat.shiftLeft 1 v) = Nat.xor (_b below (v - 1)) (Nat.shiftLeft 1 (v - 1))) := by
   let req0 := (_s _j 0).map fun x =>
     Nat.xor (Nat.land (_b below x) ((Nat.shiftLeft 1 _j) - 1))
       (Nat.shiftLeft 1 x)
   let req1 := if Nat.ble 2 _j then _cq req0 1 1 else req0
   let req2 := if Nat.beq s0 3 && Nat.ble 3 _j then _cq req1 2 2 else req1
   let lim1 := if Nat.ble _j (s0 + s1) then _j else s0 + s1
   let lim2 := if Nat.ble _j (s0 + s1 + s2) then _j else s0 + s1 + s2
   let cond : Nat → Bool := fun x =>
     Nat.beq
       (Nat.xor (_b below x) (Nat.shiftLeft 1 x))
       (Nat.xor (_b below (x - 1)) (Nat.shiftLeft 1 (x - 1)))
   let req3 := if Nat.ble 1 rB then
     (_s (lim1 - (s0+1)) (s0+1)).foldl
       (fun acc x => if cond x then _cq acc x (Nat.shiftLeft 1 (x - 1)) else acc)
       req2
     else req2
   have hlen0 : req0.length = _j := by
     simp [req0,_O]
   have hlen1 : req1.length = _j := by
     dsimp only [req1]
     split <;> simp only [_dW,hlen0]
   have hlen2 : req2.length = _j := by
     dsimp only [req2]
     split <;> simp only [_dW,hlen1]
   have fold_len (xs:List Nat) (init:List Nat) :
       (xs.foldl
         (fun acc x => if cond x then _cq acc x (Nat.shiftLeft 1 (x - 1)) else acc)
         init).length = init.length := by
     induction xs generalizing init with
     | nil => rfl
     | cons x xs ih =>
         simp only [List.foldl_cons]
         rw [ih]
         split <;> simp only [_dW]
   have hlen3 : req3.length = _j := by
     dsimp only [req3]
     split
     · rw [fold_len,hlen2]
     · exact hlen2
   have hl1 : lim1 = min _j (s0 + s1) := by
     simp [lim1,Nat.min_def]
   have hl2 : lim2 = min _j (s0 + s1 + s2) := by
     simp [lim2,Nat.min_def]
   change
     (_b
       (if Nat.ble 2 rB then
         (_s (lim2 - (s0+s1+1)) (s0+s1+1)).foldl
           (fun acc x => if cond x then _cq acc x (Nat.shiftLeft 1 (x - 1)) else acc)
           req3
        else req3) v).testBit u=true at _bw
   have h3 :
       (_b req3 v).testBit u=true ∨
         (2 ≤ rB∧s0+s1+1 ≤ v∧v < min _j (s0+s1+s2) ∧
           u=v - 1 ∧
           Nat.xor (_b below v) (Nat.shiftLeft 1 v) =
             Nat.xor (_b below (v - 1)) (Nat.shiftLeft 1 (v - 1))) := by
     by_cases hr:2 ≤ rB
     · have hr' : Nat.ble 2 rB = true := by simpa using hr
       simp only [hr',if_true] at _bw
       have hxs :
           ∀ x ∈ _s (lim2 - (s0 + s1 + 1)) (s0 + s1 + 1), x < _j := by
         intro x hx
         have hx' := (_P _ _ _).1 hx
         rw [hl2] at hx'
         have hm:min _j (s0+s1+s2) ≤ _j:=min_le_left _ _
         omega
       rcases _dB _ cond req3 _j v u hlen3 hv hxs _bw with h | h
       · exact Or.inl h
       · have hm:=(_P _ _ _).1 h.1
         rw [hl2] at hm
         have heq :
             Nat.xor (_b below v) (Nat.shiftLeft 1 v) =
               Nat.xor (_b below (v - 1)) (Nat.shiftLeft 1 (v - 1)) := by
           simpa [cond] using h.2.1
         exact Or.inr ⟨hr, by omega, by omega, h.2.2, heq⟩
     · have hr' : Nat.ble 2 rB = false := by
         cases he:Nat.ble 2 rB with
         | false => rfl
         | true =>
             have hh : 2 ≤ rB := by simpa using he
             exact False.elim (hr hh)
       simp only [hr',Bool.false_eq_true,if_false] at _bw
       exact Or.inl _bw
   rcases h3 with h3 | h3
   · have h2 :
         (_b req2 v).testBit u=true ∨
           (1 ≤ rB∧s0+1 ≤ v∧v < min _j (s0+s1) ∧
             u=v - 1 ∧
             Nat.xor (_b below v) (Nat.shiftLeft 1 v) =
               Nat.xor (_b below (v - 1)) (Nat.shiftLeft 1 (v - 1))) := by
       by_cases hr:1 ≤ rB
       · have hr' : Nat.ble 1 rB = true := by simpa using hr
         simp only [req3,hr',if_true] at h3
         have hxs :
             ∀ x ∈ _s (lim1 - (s0 + 1)) (s0 + 1), x < _j := by
           intro x hx
           have hx' := (_P _ _ _).1 hx
           rw [hl1] at hx'
           have hm:min _j (s0+s1) ≤ _j:=min_le_left _ _
           omega
         rcases _dB _ cond req2 _j v u hlen2 hv hxs h3 with h | h
         · exact Or.inl h
         · have hm:=(_P _ _ _).1 h.1
           rw [hl1] at hm
           have heq :
               Nat.xor (_b below v) (Nat.shiftLeft 1 v) =
                 Nat.xor (_b below (v - 1)) (Nat.shiftLeft 1 (v - 1)) := by
             simpa [cond] using h.2.1
           exact Or.inr ⟨hr, by omega, by omega, h.2.2, heq⟩
       · have hr' : Nat.ble 1 rB = false := by
           cases he:Nat.ble 1 rB with
           | false => rfl
           | true =>
               have hh : 1 ≤ rB := by simpa using he
               exact False.elim (hr hh)
         simp only [req3,hr',Bool.false_eq_true,if_false] at h3
         exact Or.inl h3
     rcases h2 with h2 | h2
     · have h1 :
           (_b req1 v).testBit u=true ∨
             (s0 = 3 ∧ 3 ≤ _j ∧ v = 2 ∧ u = 1) := by
         by_cases hs:s0=3∧3 ≤ _j
         · have hs' : (Nat.beq s0 3 && Nat.ble 3 _j) = true := by
             simp [hs.1,hs.2]
           simp only [req2,hs',if_true] at h2
           have hi : 2 < req1.length := by rw [hlen1]; omega
           rcases _dM req1 2 2 v u hi h2 with h | h
           · exact Or.inl h
           · have ht:(2 ^ 1:Nat).testBit u=true:=h.2
             rw [Nat.testBit_two_pow] at ht
             have hu : u = 1 := by simpa [eq_comm] using ht
             exact Or.inr ⟨hs.1,hs.2,h.1,hu⟩
         · have hs' : (Nat.beq s0 3 && Nat.ble 3 _j) = false := by
             cases he:(Nat.beq s0 3 && Nat.ble 3 _j) with
             | false => rfl
             | true =>
                 have hh : s0 = 3 ∧ 3 ≤ _j := by simpa using he
                 exact False.elim (hs hh)
           simp only [req2,hs',Bool.false_eq_true,if_false] at h2
           exact Or.inl h2
       rcases h1 with h1 | h1
       · have h0 :
             (_b req0 v).testBit u=true ∨
               (2 ≤ _j ∧ v = 1 ∧ u = 0) := by
           by_cases hb:2 ≤ _j
           · have hb' : Nat.ble 2 _j = true := by simpa using hb
             simp only [req1,hb',if_true] at h1
             have hi : 1 < req0.length := by rw [hlen0]; omega
             rcases _dM req0 1 1 v u hi h1 with h | h
             · exact Or.inl h
             · have ht:(2 ^ 0:Nat).testBit u=true:=h.2
               rw [Nat.testBit_two_pow] at ht
               have hu : u = 0 := by simpa [eq_comm] using ht
               exact Or.inr ⟨hb,h.1,hu⟩
           · have hb' : Nat.ble 2 _j = false := by
               cases he:Nat.ble 2 _j with
               | false => rfl
               | true =>
                   have hh : 2 ≤ _j := by simpa using he
                   exact False.elim (hb hh)
             simp only [req1,hb',Bool.false_eq_true,if_false] at h1
             exact Or.inl h1
         rcases h0 with h0 | h0
         · left
           have hi : v < (_s _j 0).length := by
             simpa [_O] using hv
           have hg :
               _b req0 v =
                 Nat.xor
                   (Nat.land (_b below v) ((Nat.shiftLeft 1 _j) - 1))
                   (Nat.shiftLeft 1 v) := by
             simp only [req0,_bi _ _ _ hi,_T _ _ _ hi,
               Nat.zero_add]
           rw [hg] at h0
           by_cases huv:u=v
           · subst u
             have hbase : (_b below v).testBit v = false := by
               simpa [Nat.testBit_xor,Nat.testBit_land,Nat.shiftLeft_eq,
                 Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one,hv] using h0
             exact ⟨hv, by simp [hbase]⟩
           · have hvu:v ≠ u:=Ne.symm huv
             have hh : u < _j ∧ (_b below v).testBit u = true := by
               simpa [Nat.testBit_xor,Nat.testBit_land,Nat.shiftLeft_eq,
                 Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one,huv,hvu] using h0
             exact ⟨hh.1, by simp [huv, hh.2]⟩
         · exact Or.inr (Or.inl h0)
       · exact Or.inr (Or.inr (Or.inl h1))
     · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
   · exact Or.inr (Or.inr (Or.inr (Or.inr h3)))
 try clear _dB _dM _dW
 have _aI (rB s0 s1 s2 _j : Nat) (below : List Nat) (v : Nat) (hv : v < _j) : _b (_eJ rB s0 s1 s2 _j below) v < Nat.shiftLeft 1 _j := by
  let x := _b (_eJ rB s0 s1 s2 _j below) v
  have hbits : ∀ u, x.testBit u = true → u < _j := by
   intro u hu
   have hc:=_bb rB s0 s1 s2 _j below v u hv hu
   rcases hc with h | h | h | h | h
   ·exact h.1
   ·omega
   ·omega
   ·have hm:min _j (s0+s1) ≤ _j:=min_le_left _ _
    omega
   ·have hm:min _j (s0+s1+s2) ≤ _j:=min_le_left _ _
    omega
  by_contra hn
  have hp : 2 ^ _j ≤ x := by
   simpa [Nat.shiftLeft_eq,x] using Nat.le_of_not_gt hn
  have hx : 0 < x := lt_of_lt_of_le (pow_pos (by decide) _) hp
  have hne:x ≠ 0:=Nat.ne_of_gt hx
  have hb:x.testBit (Nat.log2 x)=true:=Nat.testBit_log2 hne
  have hl : _j ≤ Nat.log2 x := by
   first
   | exact Nat.le_log2 hne hp
   | exact (Nat.le_log2 hne).2 hp
   | exact (Nat.le_log2 hne).mpr hp
  have:=hbits (Nat.log2 x) hb
  omega
 have _ei (_N _a7 : Nat) (bs : List Nat) (_bQ v : Nat) : v ∈ _bv _N _a7 _bQ bs ↔ _bQ ≤ v ∧ v < _bQ + bs.length ∧ (v < _N ∨ Nat.land (_b bs (v - _bQ)) _a7 ≠ _a7) := by
   induction bs generalizing _bQ with
   | nil =>
       simp only [_cP,_cQ,List.not_mem_nil,List.length_nil,Nat.add_zero,false_iff,not_and]
       intro h1 h2 _
       omega
   | cons a bs ih =>
       have hc :
           (Nat.ble (_bQ+1) _N ||
             !Nat.beq (Nat.land a _a7) _a7)=true ↔
           _bQ < _N ∨ Nat.land a _a7 ≠ _a7 := by
         rw [Bool.or_eq_true,Nat.ble_eq]
         constructor
         · rintro (h1 | h2)
           · exact Or.inl (by omega)
           · refine Or.inr (fun he => ?_)
             rw [he,Nat.beq_refl] at h2
             cases h2
         · rintro (h1 | h2)
           · exact Or.inl (by omega)
           · right
             cases hb:Nat.beq (Nat.land a _a7) _a7
             · rfl
             · exact (h2 (Nat.eq_of_beq_eq_true hb)).elim
       simp only [_cP,_cQ]
       cases _fx:(Nat.ble (_bQ+1) _N || !Nat.beq (Nat.land a _a7) _a7)
       · have hprop : ¬ (_bQ < _N ∨ Nat.land a _a7 ≠ _a7) := by
           intro hp
           have ht:=hc.mpr hp
           rw [_fx] at ht
           cases ht
         simp only [Bool.false_eq_true, ↓reduceIte,ih,List.length_cons]
         constructor
         · rintro ⟨h1,h2,h3⟩
           have hgt : _bQ < v := by omega
           have _dU : v - _bQ = (v - (_bQ + 1)) + 1 := by omega
           rw [_dU]
           change _bQ ≤ v∧v < _bQ+(bs.length+1)∧(v < _N∨Nat.land (_b bs (v - (_bQ+1))) _a7 ≠ _a7)
           exact ⟨by omega, by omega, h3⟩
         · rintro ⟨h1,h2,h3⟩
           by_cases hv:v=_bQ
           · rw [hv,Nat.sub_self] at h3
             exact (hprop h3).elim
           · have _dU : v - _bQ = (v - (_bQ + 1)) + 1 := by omega
             rw [_dU] at h3
             exact ⟨by omega, by omega, h3⟩
       · have hprop:_bQ < _N∨Nat.land a _a7 ≠ _a7:=hc.mp _fx
         simp only [↓reduceIte,List.mem_cons,ih,List.length_cons]
         constructor
         · rintro (rfl | ⟨h1,h2,h3⟩)
           · have h0:v - v=0:=Nat.sub_self v
             rw [h0]
             exact ⟨le_rfl, by omega, hprop⟩
           · have _dU : v - _bQ = (v - (_bQ + 1)) + 1 := by omega
             rw [_dU]
             exact ⟨by omega, by omega, h3⟩
         · rintro ⟨h1,h2,h3⟩
           by_cases hv:v=_bQ
           · exact Or.inl hv
           · right
             have _dU : v - _bQ = (v - (_bQ + 1)) + 1 := by omega
             rw [_dU] at h3
             exact ⟨by omega, by omega, h3⟩
 have _by (_N _a7 : Nat) (below : List Nat) (v : Nat) : v ∈ _bv _N _a7 0 below ↔ v < below.length ∧ (v < _N ∨ Nat.land (_b below v) _a7 ≠ _a7) := by
  simpa using _ei _N _a7 below 0 v
 try clear _ei
 have _dX (bv:Nat) (keep:List Nat)
     (idx acc j:Nat) :
   (_cn bv idx keep acc).testBit j =
     (acc.testBit j ||
       if h:idx ≤ j∧j < idx+keep.length then
         bv.testBit (keep[j - idx]'(by omega))
       else false) := by
   induction keep generalizing idx acc with
   | nil =>
       simp [_di,_dj]
   | cons a bs ih =>
       have hc : Nat.beq (Nat.land (Nat.shiftRight bv a) 1) 1 = bv.testBit a := by
         apply Bool.eq_iff_iff.mpr
         exact _z5 bv a
       have _bw :
           (Nat.lor acc (Nat.shiftLeft 1 idx)).testBit j =
             (acc.testBit j || decide (idx = j)) := by
         have hpow : Nat.shiftLeft 1 idx = 2 ^ idx := by
           simp [Nat.shiftLeft_eq]
         change (acc ||| Nat.shiftLeft 1 idx).testBit j=_
         rw [hpow,Nat.testBit_or,Nat.testBit_two_pow]
       have _eT :
           (if Nat.beq (Nat.land (Nat.shiftRight bv a) 1) 1 then
               Nat.lor acc (Nat.shiftLeft 1 idx)
             else acc).testBit j =
             (acc.testBit j || (bv.testBit a && decide (idx = j))) := by
         rw [hc]
         cases h:bv.testBit a
         · simp only [Bool.false_eq_true, ↓reduceIte,Bool.false_and,Bool.or_false]
         · simp only [↓reduceIte,Bool.true_and]
           exact _bw
       simp only [_di,_dj,ih,_eT]
       by_cases hjlt:j < idx
       · have h₁ : ¬ idx ≤ j := by omega
         have h₂ : ¬ idx + 1 ≤ j := by omega
         have h₃ : idx ≠ j := by omega
         simp [h₁,h₂,h₃]
       · by_cases heq:idx=j
         · subst heq
           have h₁ : ¬ idx + 1 ≤ idx := by omega
           have h₂ : idx < idx + (a :: bs).length := by
             simp only [List.length_cons]
             omega
           simp [h₁,h₂]
         · have h₁ : idx ≤ j := by omega
           have h₂ : idx + 1 ≤ j := by omega
           have _dU : j - idx = (j - (idx + 1)) + 1 := by omega
           have _ba : idx + (bs.length + 1) = idx + 1 + bs.length := by omega
           simp only [heq,decide_false,Bool.and_false,Bool.or_false,
             List.length_cons,_ba,h₁,h₂,true_and]
           by_cases hlt2:j < idx+1+bs.length
           · simp [hlt2,_dU]
           · simp [hlt2]
 have _cw (bv : Nat) (keep : List Nat) (j : Nat) : (_cn bv 0 keep 0).testBit j = if h : j < keep.length then bv.testBit keep[j] else false := by
  simpa using _dX bv keep 0 0 j
 try clear _dX
 have _U (_N:Nat) (below:List Nat)
   (i j:Nat)
   (hi:i < (_bv _N ((Nat.shiftLeft 1 _N) - 1) 0 below).length) :
  let keep := _bv _N ((Nat.shiftLeft 1 _N) - 1) 0 below
  (_b (_dC _N below) i).testBit j =
   if hj : j < keep.length then (_b below keep[i]).testBit keep[j] else false := by
  try dsimp only
  rw [_aU,_bi _ _ _ hi,_cw]
 have _aV (x:Nat) (xs:List Nat) :
  _b (x :: xs) 0=x:=rfl
 have _ej (x:Nat) (xs:List Nat) (i:Nat) :
  _b (x :: xs) (i+1)=_b xs i:=rfl
 have _aW (im : Nat) (cs rs : List Nat) : _dK im cs = some rs ↔ rs.length = cs.length ∧ ∀ i < cs.length, _b rs i = _b cs i + (if im.testBit i then 1 else 0) ∧ _b rs i ≤ 6 := by
  induction cs generalizing im rs with
  | nil =>
    cases rs <;> simp [_cH,_cI]
  | cons c cs ih =>
    have _bw : Nat.land im 1 = if im.testBit 0 then 1 else 0 := by
     simpa using _z0 im 0
    constructor
    ·intro h
     simp only [_cH,_cI] at h
     try dsimp only at h
     cases hb:Nat.ble 7 (c+Nat.land im 1)
     ·rw [hb] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases he:_dK (Nat.shiftRight im 1) cs
      ·rw [he] at h
       cases h
      ·rename_i tail
       rw [he] at h
       simp only [Option.some.injEq] at h
       subst h
       have ht:=(ih (Nat.shiftRight im 1) tail).mp he
       have hc : c + Nat.land im 1 ≤ 6 := by
        have hn : ¬ 7 ≤ c + Nat.land im 1 := by
         intro h7
         have hbt:Nat.ble 7 (c+Nat.land im 1)=true:=Nat.ble_eq.mpr h7
         rw [hb] at hbt
         cases hbt
        omega
       refine ⟨by simp [ht.1], ?_⟩
       intro i hi
       cases i with
       | zero =>
         rw [_aV,_aV, ← _bw]
         exact ⟨rfl,hc⟩
       | succ i =>
         have hi' : i < cs.length := by
          simp only [List.length_cons] at hi
          omega
         have hp:=ht.2 i hi'
         (try dsimp only [_b]); (try dsimp only [_b]); rw [← _z13]
         exact hp
     ·rw [hb] at h
      simp only [↓reduceIte] at h
      cases h
    ·intro h
     cases rs with
     | nil =>
       simp at h
     | cons r rs =>
       have _ba : rs.length = cs.length := by
        simpa using h.1
       have _gL := h.2 0 (by simp)
       have hr : r = c + Nat.land im 1 := by
        have hh1:=_gL.1
        rw [_aV,_aV, ← _bw] at hh1
        exact hh1
       have hc : c + Nat.land im 1 ≤ 6 := by
        have hh2:=_gL.2
        rw [_aV] at hh2
        omega
       have _eY :
         rs.length=cs.length ∧
         ∀ i < cs.length,
          _b rs i =
            _b cs i +
             (if (Nat.shiftRight im 1).testBit i then 1 else 0) ∧
           _b rs i ≤ 6 := by
        refine ⟨_ba, ?_⟩
        intro i hi
        have hp := h.2 (i + 1) (by simp; omega)
        (try dsimp only [_b] at hp); (try dsimp only [_b] at hp)
        rw [_z13]
        exact hp
       have he:=(ih (Nat.shiftRight im 1) rs).mpr _eY
       have hb : Nat.ble 7 (c + Nat.land im 1) = false := by
        cases hbt:Nat.ble 7 (c+Nat.land im 1)
        ·rfl
        ·have h7:7 ≤ c+Nat.land im 1:=Nat.ble_eq.mp hbt
         omega
       simp only [_cH,_cI]
       try dsimp only
       rw [hb,he,hr]
       rfl
 have _dG (cs:List Nat) (idx acc j:Nat) :
   (_d4 idx cs acc).testBit j =
     (acc.testBit j ||
       decide (idx ≤ j ∧ j < idx + cs.length ∧ _b cs (j - idx) = 6)) := by
   induction cs generalizing idx acc with
   | nil =>
       simp only [_c4,_c5,List.length_nil,Nat.add_zero]
       have hf : decide (idx ≤ j ∧ j < idx ∧ _b [] (j - idx) = 6) = false := by
         apply decide_eq_false
         rintro ⟨h1,h2,_⟩
         omega
       rw [hf,Bool.or_false]
   | cons c cs ih =>
       simp only [_c4,_c5]
       try dsimp only
       rw [ih]
       have hlor : (Nat.lor acc (Nat.shiftLeft 1 idx)).testBit j = (acc.testBit j || decide (j = idx)) := by
         change (acc ||| Nat.shiftLeft 1 idx).testBit j=_
         rw [Nat.testBit_or,_z14]
       by_cases hc:c=6
       · subst hc
         simp only [Nat.beq_refl, ↓reduceIte,hlor,Bool.or_assoc]
         congr 1
         apply Bool.eq_iff_iff.mpr
         simp only [Bool.or_eq_true,decide_eq_true_eq,List.length_cons]
         constructor
         · rintro (rfl | ⟨h1,h2,h3⟩)
           · exact ⟨le_rfl, by omega, by simp [_aV]⟩
           · have hs : j - idx = (j - (idx + 1)) + 1 := by omega
             rw [hs]; (try dsimp only [_b])
             exact ⟨by omega, by omega, h3⟩
         · rintro ⟨h1,h2,h3⟩
           by_cases hj:j=idx
           · exact Or.inl hj
           · right
             have hs : j - idx = (j - (idx + 1)) + 1 := by omega
             rw [hs] at h3; (try dsimp only [_b] at h3)
             exact ⟨by omega, by omega, h3⟩
       · have hbeq : Nat.beq c 6 = false := by
           cases hb:Nat.beq c 6
           · rfl
           · exact (hc (Nat.eq_of_beq_eq_true hb)).elim
         simp only [hbeq,Bool.false_eq_true, ↓reduceIte]
         congr 1
         apply Bool.eq_iff_iff.mpr
         simp only [decide_eq_true_eq,List.length_cons]
         constructor
         · rintro ⟨h1,h2,h3⟩
           have hs : j - idx = (j - (idx + 1)) + 1 := by omega
           rw [hs]; (try dsimp only [_b])
           exact ⟨by omega, by omega, h3⟩
         · rintro ⟨h1,h2,h3⟩
           by_cases hj:j=idx
           · subst hj
             rw [Nat.sub_self,_aV] at h3
             exact (hc h3).elim
           · have hs : j - idx = (j - (idx + 1)) + 1 := by omega
             rw [hs] at h3; (try dsimp only [_b] at h3)
             exact ⟨by omega, by omega, h3⟩
 have _aq (cs : List Nat) (j : Nat) : (_d4 0 cs 0).testBit j = decide (j < cs.length ∧ _b cs j = 6) := by
  simpa using _dG cs 0 0 j
 try clear _dG
 have _bm (n full r : Nat) (ms nb no rps pds trs tds : List Nat) : (_br n full r ms nb no rps pds trs tds).1 = nb ++ (List.range ms.length).map (fun k => Nat.lor (_b ms k) (Nat.shiftLeft 1 (n + (r + k)))) := by
   induction ms generalizing r nb no rps pds trs tds with
   | nil =>
       simp [_cf,_cg]
   | cons m ms ih =>
       cases h :
           _z (Nat.shiftLeft 1 (n+r))
             (Nat.lor m (Nat.shiftLeft 1 (n+r)))
             (Nat.lor (Nat.xor full m)
               (Nat.shiftLeft ((Nat.shiftLeft 1 r) - 1) n))
             0 nb rps pds trs tds with
       | mk a rest =>
           rcases rest with ⟨b,c,d⟩
           simp [_cf,_cg,h,ih,List.range_succ_eq_map,
             List.map_map,Function.comp_def,List.append_assoc,
             _aV,_ej,
             Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
 try clear _ej _aV
 have _dY (full:Nat) (below _av _dP:List Nat) (u v:Nat) :
   (if Nat.beq (Nat.land (Nat.shiftRight (_b below v) u) 1) 1 then true
    else
      let dm := Nat.land (_b _av v) (Nat.xor full (_b _av u))
      let dp := Nat.land (_b _dP u) (Nat.xor full (_b _dP v))
      Nat.ble 2 (_bZ dm+_bZ dp) &&
      !(Nat.beq dm 0 && _be below dp) &&
      !(Nat.beq dp 0 && _be below dm))=true ↔
   (_b below v).testBit u=false →
     let dm := Nat.land (_b _av v) (Nat.xor full (_b _av u))
     let dp := Nat.land (_b _dP u) (Nat.xor full (_b _dP v))
     2 ≤ _bZ dm+_bZ dp ∧
     ¬ (dm=0∧_be below dp=true) ∧
     ¬ (dp = 0 ∧ _be below dm = true) := by
   try clear _cj _eV _b6 _b7 _cf _cg _cu _cv _af _aZ _df _dg _dp _dq _cT _cU _cR _cS _cL _cM _cA _cB _cX _cY _aU _c4 _c5 _at _p _q _r _c2 _c3 _az _cF _cG _b2 _b8 _b9 _cd _ce _cP _cQ _bx _bG _bH _bI _bJ _bs _a8 _ch _ci _ay _di _dj _c9 _da _co _cp _cZ _c0 _c1 _b3 _b4 _b5 _bj _dn _do _c7 _c8 _cH _cI _cJ _cK _bm _o _u _bb _ap _bL _bM _aG _ab _aI _v _bi _cb _T _M _Z _bf _aS _O _bE _L _aP _aQ _aR _P _by _a4 _db _aH _a5 _ak _J _a0 _aq _U _cw _aW
   cases _bw:(_b below v).testBit u with
   | false =>
       have hb :
           Nat.beq (Nat.land (Nat.shiftRight (_b below v) u) 1) 1 = false := by
         cases h:Nat.beq (Nat.land (Nat.shiftRight (_b below v) u) 1) 1 with
         | false => rfl
         | true =>
             have ht:=(_z5 (_b below v) u).mp h
             simp [_bw] at ht
       simp [hb,_bw,_z18] <;> tauto
   | true =>
       have hb :
           Nat.beq (Nat.land (Nat.shiftRight (_b below v) u) 1) 1=true :=
         (_z5 (_b below v) u).mpr _bw
       simp [hb,_bw]
 have _cc (u v w : Nat) (rest : List Nat) : _ax u v (w :: rest) = true ↔ (u = w ∧ v ∈ rest) ∨ (u ≠ w ∧ v ≠ w ∧ _ax u v rest = true) := by
   have hany : rest.any (Nat.beq v) = true ↔ v ∈ rest := by
     simp only [List.any_eq_true,_z17]
     constructor
     · rintro ⟨x,hx,he⟩
       subst x
       exact hx
     · intro hv
       exact ⟨v,hv,rfl⟩
   change
     (if Nat.beq w u then rest.any (Nat.beq v)
      else if Nat.beq w v then false else _ax u v rest)=true ↔ _
   by_cases hu:u=w
   · subst u
     simp only [Nat.beq_refl, ↓reduceIte,hany,eq_self_iff_true,
       true_and,ne_eq,not_true_eq_false,false_and,or_false]
   · have hwu : Nat.beq w u = false := by
       cases h:Nat.beq w u with
       | false => rfl
       | true =>
           have hw:w=u:=(_z17 w u).mp h
           exact False.elim (hu hw.symm)
     by_cases hv:v=w
     · subst v
       simp [hwu,hu]
     · have hwv : Nat.beq w v = false := by
         cases h:Nat.beq w v with
         | false => rfl
         | true =>
             have hw:w=v:=(_z17 w v).mp h
             exact False.elim (hv hw.symm)
       simp [hwu,hwv,hu,hv]
 have _B (full:Nat) (below _av _dP perm:List Nat) (_ah:perm.Nodup) :
  _cE full below _av _dP perm=true ↔
   ∀ u v,_ax u v perm=true →
    (_b below v).testBit u=false →
    let dm := Nat.land (_b _av v) (Nat.xor full (_b _av u))
    let dp := Nat.land (_b _dP u) (Nat.xor full (_b _dP v))
    2 ≤ _bZ dm+_bZ dp ∧
    ¬ (dm=0∧_be below dp=true) ∧
    ¬ (dp = 0 ∧ _be below dm = true) := by
  induction perm with
  | nil =>
    simp [_cX,_cY,_b6,_b7]
  | cons w rest ih =>
    have hn:=List.nodup_cons.mp _ah
    simp only [_cX,_cY,Bool.and_eq_true,List.all_eq_true,
     _dY,ih hn.2]
    constructor
    ·rintro ⟨_gL,_eY⟩ u v huv _bw
     rcases (_cc u v w rest).mp huv with
      ⟨rfl,hv⟩ | ⟨_,_,huv⟩
     ·exact _gL v hv _bw
     ·exact _eY u v huv _bw
    ·intro h
     constructor
     ·intro v hv _bw
      exact h w v
       ((_cc w v w rest).mpr
        (Or.inl ⟨rfl,hv⟩)) _bw
     ·intro u v huv _bw
      have hm:=_u u v rest hn.2 huv
      have hu : u ≠ w := by
       intro he
       subst u
       exact hn.1 hm.1
      have hv : v ≠ w := by
       intro he
       subst v
       exact hn.1 hm.2.1
      exact h u v
       ((_cc u v w rest).mpr
        (Or.inr ⟨hu,hv,huv⟩)) _bw
 try clear _cc _dY
 have _a1 (n full r : Nat) (ms nb no rps pds trs tds : List Nat) (hno : no.length = n + r) : (_br n full r ms nb no rps pds trs tds).2.1.length = n + r + ms.length := by
  induction ms generalizing r nb no rps pds trs tds with
  | nil =>
    simp [_cf,_cg,hno]
  | cons m ms ih =>
    cases h:_z
      (Nat.shiftLeft 1 (n+r))
      (Nat.lor m (Nat.shiftLeft 1 (n+r)))
      (Nat.lor (Nat.xor full m)
       (Nat.shiftLeft ((Nat.shiftLeft 1 r) - 1) n))
      0 nb rps pds trs tds with
    | mk nr rest =>
     rcases rest with ⟨np,nt,nd⟩
     have _ba :
       (_b0 m (Nat.shiftLeft 1 (n+r)) (no.take n) ++
        no.drop n ++ [0]).length = n + (r + 1) := by
      simp only [List.length_append,_bE,List.length_take,
       List.length_drop,List.length_cons,List.length_nil]
      omega
     have hh:=ih (r+1)
      (nb ++ [Nat.lor m (Nat.shiftLeft 1 (n+r))])
      (_b0 m (Nat.shiftLeft 1 (n+r)) (no.take n) ++
       no.drop n ++ [0])
      nr np nt nd _ba
     simp only [_cf,_cg,h]
     simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh
 have _bg (P:Type) [PartialOrder P] [Fintype P]
     (_du :
       let count (_ck : List (P × P)) :=
         Nat.card {σ : P ≃ Fin (Fintype.card P) //
           (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _ck, σ c.1 < σ c.2}
       ¬ (∃ x y u v:P,x ≠ y∧u ≠ v ∧
         ∀ p ∈ [(x,y),(y,x)], ∀ q ∈ [(u,v),(v,u)],
           count [p]+count [p,q] ≤ count []))
     (_hl :
       let ext : Finset (P ≃ Fin (Fintype.card P)) := by
         classical
         exact Finset.univ.filter (fun rank => StrictMono rank)
       ¬ (∃ x y:P,x ≠ y ∧
         1 / 3≤((ext.filter (fun r => r x < r y)).card:ℚ) / ext.card ∧
         ((ext.filter (fun r => r x < r y)).card:ℚ) / ext.card≤2 / 3)) :
   let count (_ck : List (P × P)) :=
     Nat.card {σ : P ≃ Fin (Fintype.card P) //
       (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _ck, σ c.1 < σ c.2}
   let _f (x y : P) : Prop := 2 * count [] < 3 * count [(x, y)]
   0 < count [] ∧
   (∀ x:P, ¬ _f x x) ∧
   (∀ x y:P,x ≠ y → _f x y∨_f y x) ∧
   (∀ x y z:P,_f x y → _f y z → _f x z) ∧
   (∀ x y : P, x < y → _f x y) := by
   try clear _cj _eV _b6 _b7 _cf _cg _cu _cv _af _aZ _df _dg _dp _dq _cT _cU _cR _cS _cL _cM _cA _cB _cX _cY _aU _c4 _c5 _at _p _q _r _c2 _c3 _az _cF _cG _b2 _b8 _b9 _cd _ce _cP _cQ _bx _bG _bH _bI _bJ _bs _a8 _ch _ci _ay _di _dj _c9 _da _co _cp _cZ _c0 _c1 _b3 _b4 _b5 _bj _dn _do _c7 _c8 _cH _cI _cJ _cK _bm _a1 _o _u _bb _B _ap _bL _bM _aG _ab _aI _v _bi _cb _T _M _Z _bf _aS _O _bE _L _aP _aQ _aR _P _by _a4 _db _aH _a5 _ak _J _a0 _aq _U _cw _aW
   classical
   let count (_ck : List (P × P)) :=
     Nat.card {σ : P ≃ Fin (Fintype.card P) //
       (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _ck, σ c.1 < σ c.2}
   let ext : Finset (P ≃ Fin (Fintype.card P)) :=
     Finset.univ.filter (fun rank => StrictMono rank)
   change 0 < count [] ∧
     (∀ x:P, ¬ (2 * count [] < 3 * count [(x,x)])) ∧
     (∀ x y:P,x ≠ y →
       2 * count [] < 3 * count [(x,y)] ∨
       2 * count [] < 3 * count [(y,x)]) ∧
     (∀ x y z:P,
       2 * count [] < 3 * count [(x,y)] →
       2 * count [] < 3 * count [(y,z)] →
       2 * count [] < 3 * count [(x,z)]) ∧
     (∀ x y:P,x < y → 2 * count [] < 3 * count [(x,y)])
   obtain ⟨den,num,split,_⟩ :=
     OMA.R_wp_1_3_2_3_conjecture_R1.comparison_counts P
   have den' : count []=ext.card:=den
   have num' (x y:P) :
       count [(x,y)]=(ext.filter (fun r => r x < r y)).card :=
     num x y
   obtain ⟨irrR,totR,transR⟩ :=
     OMA.R_wp_1_3_2_3_conjecture_R1.no_gold_majority_order P _du
   have hext : 0 < ext.card := by
     obtain ⟨⟨r,hr⟩⟩ :=
       OMA.R_wp_1_3_2_3_conjecture_R1.rank_exists P
     apply Finset.card_pos.mpr
     exact ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩⟩
   have _fg : 0 < count [] := by
     rw [den']
     exact hext
   have hmid (x y:P) (hxy:x ≠ y) :
       ¬ (count []≤3 * count [(x,y)] ∧
         3 * count [(x, y)] ≤ 2 * count []) := by
     intro h
     have hdq : (0 : ℚ) < (ext.card : ℚ) := by
       exact_mod_cast hext
     have _hn :
         (ext.card:ℚ) ≤
           3 * ((ext.filter (fun r => r x < r y)).card : ℚ) := by
       have hn:=h.1
       rw [den',num' x y] at hn
       exact_mod_cast hn
     have _gP :
         3 * ((ext.filter (fun r => r x < r y)).card:ℚ) ≤
           2 * (ext.card : ℚ) := by
       have hn:=h.2
       rw [den',num' x y] at hn
       exact_mod_cast hn
     apply _hl
     refine ⟨x,y,hxy, ?_, ?_⟩
     · apply (le_div_iff₀ hdq).2
       nlinarith
     · apply (div_le_iff₀ hdq).2
       nlinarith
   have equiv (x y:P) (hxy:x ≠ y) :
       2 * count [] < 3 * count [(x,y)] ↔
         count [] < 2 * count [(x, y)] := by
     have hs :
         count [(x, y)] + count [(y, x)] = count [] := by
       exact split [] x y hxy
     have hm:=hmid x y hxy
     omega
   refine ⟨_fg, ?_, ?_, ?_, ?_⟩
   · intro x hx
     have hxR : count [] < 2 * count [(x, x)] := by
       omega
     exact irrR x hxR
   · intro x y hxy
     rcases totR x y hxy with h | h
     · exact Or.inl ((equiv x y hxy).2 h)
     · exact Or.inr ((equiv y x (Ne.symm hxy)).2 h)
   · intro x y z hxy hyz
     have hxyR : count [] < 2 * count [(x, y)] := by
       omega
     have hyzR : count [] < 2 * count [(y, z)] := by
       omega
     have hxzR:count [] < 2 * count [(x,z)] :=
       transR hxyR hyzR
     have hxz : x ≠ z := by
       intro h
       subst z
       exact irrR x hxzR
     exact (equiv x z hxz).2 hxzR
   · intro x y hxy
     have hf : ext.filter (fun r => r x < r y) = ext := by
       apply Finset.ext
       intro r
       simp -zetaDelta only [Finset.mem_filter]
       constructor
       · intro h
         exact h.1
       · intro hr
         refine ⟨hr, ?_⟩
         have _go:StrictMono r:=(Finset.mem_filter.mp hr).2
         exact _go hxy
     have hn : count [(x, y)] = count [] := by
       rw [num' x y,hf, ← den']
     omega
 have _D (P:Type) [PartialOrder P] [Fintype P]
     (_du :
       let count (_ck : List (P × P)) :=
         Nat.card {σ : P ≃ Fin (Fintype.card P) //
           (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _ck, σ c.1 < σ c.2}
       ¬ (∃ x y u v:P,x ≠ y∧u ≠ v ∧
         ∀ p ∈ [(x,y),(y,x)], ∀ q ∈ [(u,v),(v,u)],
           count [p]+count [p,q] ≤ count []))
     (u v:P)
     (hprec :
       let count (_ck : List (P × P)) :=
         Nat.card {σ : P ≃ Fin (Fintype.card P) //
           (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _ck, σ c.1 < σ c.2}
       0 < count []∧2 * count [] < 3 * count [(u,v)])
     (hnuv:¬ u ≤ v) (hnvu:¬ v ≤ u) :
   ¬ ((∀ a:P,a < v → a < u) ∧
      (∀ a b:P,u < a → ¬ v < a → u < b → ¬ v < b → a ≤ b∨b ≤ a)) ∧
   ¬ ((∀ a:P,u < a → v < a) ∧
      (∀ a b:P,a < v → ¬ a < u → b < v → ¬ b < u → a ≤ b∨b ≤ a)) ∧
   2≤({a:P | a < v ∧ ¬ a < u}:Set P).ncard +
       ({a : P | u < a ∧ ¬ v < a} : Set P).ncard := by
   classical
   let count (_ck : List (P × P)) :=
     Nat.card {σ : P ≃ Fin (Fintype.card P) //
       (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _ck, σ c.1 < σ c.2}
   let dcount (_ck : List (Pᵒᵈ × Pᵒᵈ)) :=
     Nat.card {σ : Pᵒᵈ ≃ Fin (Fintype.card Pᵒᵈ) //
       (∀ a b:Pᵒᵈ,a < b → σ a < σ b) ∧ ∀ c ∈ _ck, σ c.1 < σ c.2}
   change 0 < count []∧2 * count [] < 3 * count [(u,v)] at hprec
   have hhalf : count [] ≤ 2 * count [(u, v)] := by omega
   have _e4 :
       ¬ ((∀ a:P,a < v → a < u) ∧
         (∀ a b:P,u < a → ¬ v < a → u < b → ¬ v < b →
           a ≤ b ∨ b ≤ a)) := by
     intro h
     apply _du
     apply OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1.good_pair_gold P u v hnuv hnvu
     all_goals first | assumption | exact h.1 | exact h.2 | omega
   have he0:=OMA.R_wp_1_3_2_3_conjecture_R1.dual_comparison_counts P []
   have he1:=OMA.R_wp_1_3_2_3_conjecture_R1.dual_comparison_counts P [(v,u)]
   first
   | change dcount []=count [] at he0
   | change count []=dcount [] at he0
   first
   | change dcount [(v,u)]=count [(u,v)] at he1
   | change count [(u,v)]=dcount [(v,u)] at he1
   have hdpos : 0 < dcount [] := by omega
   have hdhalf : dcount [] ≤ 2 * dcount [(v, u)] := by omega
   have hsecond :
       ¬ ((∀ a:P,u < a → v < a) ∧
         (∀ a b:P,a < v → ¬ a < u → b < v → ¬ b < u →
           a ≤ b ∨ b ≤ a)) := by
     intro h
     apply _du
     apply OMA.R_wp_1_3_2_3_conjecture_R1.gold_of_dual P
     apply OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1.good_pair_gold
       Pᵒᵈ (v:Pᵒᵈ) (u:Pᵒᵈ) hnuv hnvu
     all_goals
       first
       | assumption
       | exact h.1
       | exact fun a b ha hb hc hd => (h.2 a b ha hb hc hd).elim Or.inr Or.inl
       | omega
   refine ⟨_e4,hsecond, ?_⟩
   let S1 : Set P := {a | a < v ∧ ¬ a < u}
   let S2 : Set P := {a | u < a ∧ ¬ v < a}
   change 2 ≤ S1.ncard+S2.ncard
   by_contra h
   have hle : S1.ncard + S2.ncard ≤ 1 := by omega
   by_cases hz:S1.ncard=0
   · have hs:S1 = ∅ := (Set.ncard_eq_zero (s:=S1)).mp hz
     have hc : S2.ncard ≤ 1 := by omega
     apply _e4
     constructor
     · intro a hav
       by_contra hau
       have ha:a ∈ S1:=⟨hav,hau⟩
       rw [hs] at ha
       exact ha
     · intro a b ha hva hb hvb
       have ha' : a ∈ S2:=⟨ha,hva⟩
       have hb' : b ∈ S2:=⟨hb,hvb⟩
       have hab : a = b := by
         by_contra hab
         have _dU : ({a, b} : Set P) ⊆ S2 := by
           intro x hx
           simp -zetaDelta only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
           rcases hx with rfl | rfl
           · exact ha'
           · exact hb'
         have hm:=Set.ncard_le_ncard _dU
         have hn : ({a, b} : Set P).ncard = 2 := by
           simp -zetaDelta [hab,Ne.symm hab]
         omega
       exact Or.inl (le_of_eq hab)
   · have hz2 : S2.ncard = 0 := by omega
     have hs:S2 = ∅ := (Set.ncard_eq_zero (s:=S2)).mp hz2
     have hc : S1.ncard ≤ 1 := by omega
     apply hsecond
     constructor
     · intro a hua
       by_contra hva
       have ha:a ∈ S2:=⟨hua,hva⟩
       rw [hs] at ha
       exact ha
     · intro a b ha hua hb hub
       have ha' : a ∈ S1:=⟨ha,hua⟩
       have hb' : b ∈ S1:=⟨hb,hub⟩
       have hab : a = b := by
         by_contra hab
         have _dU : ({a, b} : Set P) ⊆ S1 := by
           intro x hx
           simp -zetaDelta only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
           rcases hx with rfl | rfl
           · exact ha'
           · exact hb'
         have hm:=Set.ncard_le_ncard _dU
         have hn : ({a, b} : Set P).ncard = 2 := by
           simp -zetaDelta [hab,Ne.symm hab]
         omega
       exact Or.inl (le_of_eq hab)
 have _eI (Q : Type) [PartialOrder Q] [Fintype Q] : W Q ∅ = 1 := by
   classical
   have emptyD (x : ↥(∅ : Finset Q)):False :=
     Finset.notMem_empty x.val x.property
   have emptyFin (x : Fin (∅ : Finset Q).card) : False := by
     have h : x.val < 0 := by
       simpa -zetaDelta only [Finset.card_empty] using x.isLt
     exact Nat.not_lt_zero _ h
   let e : ↥(∅ : Finset Q) ≃ Fin (∅ : Finset Q).card :=
     { toFun:=fun x => (emptyD x).elim
       invFun:=fun x => (emptyFin x).elim
       left_inv:=fun x => (emptyD x).elim
       right_inv:=fun x => (emptyFin x).elim }
   let s : {σ : ↥(∅ : Finset Q) ≃ Fin (∅ : Finset Q).card // StrictMono σ} :=
     ⟨e, by
       intro a b hab
       exact (emptyD a).elim⟩
   let E : {σ : ↥(∅ : Finset Q) ≃ Fin (∅ : Finset Q).card // StrictMono σ} ≃ PUnit.{1} :=
     { toFun:=fun _ => PUnit.unit
       invFun:=fun _ => s
       left_inv := by
         intro x
         apply Subtype.ext
         apply Equiv.ext
         intro a
         exact (emptyD a).elim
       right_inv := by
         intro x
         cases x
         rfl }
   calc
     W Q ∅ =
         Nat.card {σ : ↥(∅ : Finset Q) ≃ Fin (∅ : Finset Q).card // StrictMono σ}:=rfl
     _=Nat.card PUnit.{1}:=Nat.card_congr E
     _ = 1 := by simp -zetaDelta
 have _fd (Q:Type) [PartialOrder Q] [Fintype Q] [DecidableEq Q]
   (D:Finset Q) (hD:D.Nonempty) :
  (by
   classical
   exact
    let maxD := D.filter (fun z => ∀ y ∈ D, z < y → False)
    W Q D = ∑ z ∈ maxD, W Q (D.erase z)) := by
  classical
  intro maxD
  let LHS := {σ : ↥D ≃ Fin D.card // StrictMono σ}
  let _cC (z : Q) :=
   {τ : ↥(D.erase z) ≃ Fin (D.erase z).card // StrictMono τ}
  have _fg:0 < D.card:=Finset.card_pos.mpr hD
  let _cW : Fin D.card := ⟨D.card - 1, Nat.sub_lt _fg Nat.zero_lt_one⟩
  let zOf (σ : LHS) : ↥D := σ.1.symm _cW
  have _fJ (σ : LHS) : σ.1 (zOf σ) = _cW := by
   exact σ.1.apply_symm_apply _cW
  have zOf_mem (σ : LHS) : (zOf σ).val ∈ maxD := by
   change (zOf σ).val ∈
    D.filter (fun z => ∀ y ∈ D,z < y → False)
   apply Finset.mem_filter.mpr
   refine ⟨(zOf σ).property, ?_⟩
   intro y hy hzy
   have hlt:zOf σ < (⟨y,hy⟩ : ↥D):=hzy
   have hs := σ.2 hlt
   change (σ.1 (zOf σ)).val < (σ.1 ⟨y,hy⟩).val at hs
   rw [_fJ σ] at hs
   change D.card - 1 < (σ.1 ⟨y,hy⟩).val at hs
   have hv:=(σ.1 ⟨y,hy⟩).isLt
   omega
  let resFun (σ : LHS) (x : ↥(D.erase (zOf σ).val)) :
    Fin (D.erase (zOf σ).val).card :=
   ⟨(σ.1 ⟨x.val, Finset.mem_of_mem_erase x.property⟩).val, by
    let xD : ↥D := ⟨x.val, Finset.mem_of_mem_erase x.property⟩
    have hne : σ.1 xD ≠ _cW := by
     intro h
     have heq:xD=zOf σ := σ.1.injective (h.trans (_fJ σ).symm)
     exact (Finset.mem_erase.mp x.property).1 (congrArg Subtype.val heq)
    have _f8 : (σ.1 xD).val ≠ D.card - 1 := by
     intro h
     apply hne
     apply Fin.ext
     exact h
    have hv:=(σ.1 xD).isLt
    have hc:=Finset.card_erase_add_one (zOf σ).property
    change (σ.1 xD).val < (D.erase (zOf σ).val).card
    omega⟩
  have res_inj (σ : LHS) : Function.Injective (resFun σ) := by
   intro x y h
   apply Subtype.ext
   have hv:=congrArg Fin.val h
   have he :
     σ.1 ⟨x.val,Finset.mem_of_mem_erase x.property⟩ =
      σ.1 ⟨y.val, Finset.mem_of_mem_erase y.property⟩ := by
    apply Fin.ext
    exact hv
   exact congrArg (fun t : ↥D => t.val) (σ.1.injective he)
  have res_mono (σ : LHS) : StrictMono (resFun σ) := by
   intro a b hab
   change (σ.1 ⟨a.val,Finset.mem_of_mem_erase a.property⟩).val <
    (σ.1 ⟨b.val,Finset.mem_of_mem_erase b.property⟩).val
   exact σ.2 hab
  let resEquiv (σ : LHS) :
    ↥(D.erase (zOf σ).val) ≃ Fin (D.erase (zOf σ).val).card :=
   Equiv.ofBijective (resFun σ)
    ((Fintype.bijective_iff_injective_and_card _).mpr
     ⟨res_inj σ, by simp -zetaDelta only [Fintype.card_coe, Fintype.card_fin]⟩)
  let fwd (σ : LHS) : Σ z : ↥maxD, _cC z.val :=
   ⟨⟨(zOf σ).val,zOf_mem σ⟩,⟨resEquiv σ,res_mono σ⟩⟩
  let _a9 (z : ↥maxD) (τ : _cC z.val) (x : ↥D) : Fin D.card :=
   if hx:x.val=z.val then _cW
   else
    ⟨(τ.1 ⟨x.val, Finset.mem_erase.mpr ⟨hx, x.property⟩⟩).val, by
     have hzD:z.val ∈ D:=(Finset.mem_filter.mp z.property).1
     have hc:=Finset.card_erase_add_one hzD
     have hv:=(τ.1 ⟨x.val,Finset.mem_erase.mpr ⟨hx,x.property⟩⟩).isLt
     omega⟩
  have ext_inj (z : ↥maxD) (τ : _cC z.val) :
    Function.Injective (_a9 z τ) := by
   intro x y h
   by_cases hx:x.val=z.val
   ·by_cases hy:y.val=z.val
    ·apply Subtype.ext
     exact hx.trans hy.symm
    ·have hzD:z.val ∈ D:=(Finset.mem_filter.mp z.property).1
     have hc:=Finset.card_erase_add_one hzD
     have hv:=(τ.1 ⟨y.val,Finset.mem_erase.mpr ⟨hy,y.property⟩⟩).isLt
     have hh:=congrArg Fin.val h
     simp -zetaDelta only [_a9,dif_pos hx,dif_neg hy,_cW] at hh
     omega
   ·by_cases hy:y.val=z.val
    ·have hzD:z.val ∈ D:=(Finset.mem_filter.mp z.property).1
     have hc:=Finset.card_erase_add_one hzD
     have hv:=(τ.1 ⟨x.val,Finset.mem_erase.mpr ⟨hx,x.property⟩⟩).isLt
     have hh:=congrArg Fin.val h
     simp -zetaDelta only [_a9,dif_neg hx,dif_pos hy,_cW] at hh
     omega
    ·apply Subtype.ext
     have hh:=congrArg Fin.val h
     simp -zetaDelta only [_a9,dif_neg hx,dif_neg hy] at hh
     have he :
       τ.1 ⟨x.val,Finset.mem_erase.mpr ⟨hx,x.property⟩⟩ =
        τ.1 ⟨y.val, Finset.mem_erase.mpr ⟨hy, y.property⟩⟩ := by
      apply Fin.ext
      exact hh
     exact congrArg (fun t : ↥(D.erase z.val) => t.val) (τ.1.injective he)
  have ext_mono (z : ↥maxD) (τ : _cC z.val) :
    StrictMono (_a9 z τ) := by
   intro a b hab
   have hzMax:∀ y ∈ D,z.val < y → False :=
    (Finset.mem_filter.mp z.property).2
   have ha : a.val ≠ z.val := by
    intro h
    have hlt : z.val < b.val := by
     have hab' : a.val < b.val:=hab
     simpa -zetaDelta only [h] using hab'
    exact hzMax b.val b.property hlt
   by_cases hb:b.val=z.val
   ·have hzD:z.val ∈ D:=(Finset.mem_filter.mp z.property).1
    have hc:=Finset.card_erase_add_one hzD
    have hv:=(τ.1 ⟨a.val,Finset.mem_erase.mpr ⟨ha,a.property⟩⟩).isLt
    change (_a9 z τ a).val < (_a9 z τ b).val
    simp -zetaDelta only [_a9,dif_neg ha,dif_pos hb,_cW]
    omega
   ·have hlt :
      (⟨a.val,Finset.mem_erase.mpr ⟨ha,a.property⟩⟩ :
       ↥(D.erase z.val)) <
      ⟨b.val,Finset.mem_erase.mpr ⟨hb,b.property⟩⟩:=hab
    have hτ :
      (τ.1 ⟨a.val,Finset.mem_erase.mpr ⟨ha,a.property⟩⟩).val <
       (τ.1 ⟨b.val,Finset.mem_erase.mpr ⟨hb,b.property⟩⟩).val := τ.2 hlt
    change (_a9 z τ a).val < (_a9 z τ b).val
    simpa -zetaDelta only [_a9,dif_neg ha,dif_neg hb] using hτ
  let extEquiv (z : ↥maxD) (τ : _cC z.val) : ↥D ≃ Fin D.card :=
   Equiv.ofBijective (_a9 z τ)
    ((Fintype.bijective_iff_injective_and_card _).mpr
     ⟨ext_inj z τ, by simp -zetaDelta only [Fintype.card_coe, Fintype.card_fin]⟩)
  let bwd (p : Σ z : ↥maxD, _cC z.val) : LHS :=
   ⟨extEquiv p.1 p.2,ext_mono p.1 p.2⟩
  have left_inv : Function.LeftInverse bwd fwd := by
   intro σ
   apply Subtype.ext
   apply Equiv.ext
   intro x
   apply Fin.ext
   change (_a9 (fwd σ).1 (fwd σ).2 x).val=(σ.1 x).val
   by_cases hx:x.val=(zOf σ).val
   ·have hxeq:x=zOf σ := Subtype.ext hx
    have hs : σ.1 x = _cW := by
     rw [hxeq]
     exact _fJ σ
    simp -zetaDelta only [fwd,_a9,dif_pos hx]
    exact congrArg Fin.val hs.symm
   ·simp -zetaDelta only [fwd,_a9,dif_neg hx]
    rfl
  have fiber_heq
    (z₁ z₂ : Q) (h:z₁ = z₂) (τ₁ : _cC z₁) (τ₂ : _cC z₂)
    (hvals:∀ (x₁ : ↥(D.erase z₁)) (x₂ : ↥(D.erase z₂)),
     x₁.val=x₂.val → (τ₁.1 x₁).val=(τ₂.1 x₂).val) :
    HEq τ₁ τ₂ := by
   subst z₂
   apply heq_of_eq
   apply Subtype.ext
   apply Equiv.ext
   intro x
   apply Fin.ext
   exact hvals x x rfl
  have right_inv : Function.RightInverse bwd fwd := by
   intro p
   rcases p with ⟨z, τ⟩
   have hzD:z.val ∈ D:=(Finset.mem_filter.mp z.property).1
   have htop : (bwd ⟨z, τ⟩).1 ⟨z.val, hzD⟩ = _cW := by
    change _a9 z τ ⟨z.val,hzD⟩=_cW
    simp -zetaDelta only [_a9,dif_pos rfl]
   have hz : zOf (bwd ⟨z, τ⟩) = ⟨z.val, hzD⟩ := by
    apply (bwd ⟨z, τ⟩).1.injective
    simpa -zetaDelta only [zOf,Equiv.apply_symm_apply] using htop.symm
   have _f8:(zOf (bwd ⟨z, τ⟩)).val=z.val :=
    congrArg Subtype.val hz
   have _e4 : (fwd (bwd ⟨z, τ⟩)).1 = z := by
    apply Subtype.ext
    exact _f8
   apply Sigma.ext _e4
   apply fiber_heq _ _ _f8
   intro x y hxy
   have hyne:y.val ≠ z.val:=(Finset.mem_erase.mp y.property).1
   have hxne : x.val ≠ z.val := by
    rw [hxy]
    exact hyne
   change (_a9 z τ ⟨x.val,Finset.mem_of_mem_erase x.property⟩).val =
    (τ.1 y).val
   have he :
     (⟨x.val,Finset.mem_erase.mpr
      ⟨hxne,Finset.mem_of_mem_erase x.property⟩⟩ :
      ↥(D.erase z.val))=y:=Subtype.ext hxy
   simpa -zetaDelta only [_a9,dif_neg hxne] using
    congrArg (fun w : ↥(D.erase z.val) => (τ.1 w).val) he
  let E : LHS ≃ (Σ z : ↥maxD, _cC z.val) :=
   ⟨fwd,bwd,left_inv,right_inv⟩
  calc
   W Q D = Fintype.card LHS := by
    exact Nat.card_eq_fintype_card
   _=Fintype.card (Σ z : ↥maxD,_cC z.val):=Fintype.card_congr E
   _ = ∑ z : ↥maxD,Fintype.card (_cC z.val):=Fintype.card_sigma
   _ = ∑ z ∈ maxD, W Q (D.erase z) := by
    rw [← Finset.sum_coe_sort maxD (fun z => W Q (D.erase z))]
    apply Finset.sum_congr rfl
    intro z _
    simp -zetaDelta only [_eV,_cC,Nat.card_eq_fintype_card]
 have _gm (Q:Type) [PartialOrder Q] [Fintype Q] [DecidableEq Q]
     (D:Finset Q) (u v:Q) (huv:u ≠ v) (hu:u ∈ D) (hv:v ∈ D) :
   (by
     classical
     exact
       let maxD := D.filter (fun z => ∀ y ∈ D, z < y → False)
       F Q u v D = ∑ z ∈ maxD, F Q u v (D.erase z)) := by
   classical
   intro maxD
   let LHS := {σ : ↥D ≃ Fin D.card // StrictMono σ}
   let _cC (z : Q) :=
     {τ : ↥(D.erase z) ≃ Fin (D.erase z).card // StrictMono τ}
   have _fg:0 < D.card:=Finset.card_pos.mpr ⟨u,hu⟩
   let _cW : Fin D.card := ⟨D.card - 1, Nat.sub_lt _fg Nat.zero_lt_one⟩
   let zOf (σ : LHS) : ↥D := σ.1.symm _cW
   have _fJ (σ : LHS) : σ.1 (zOf σ) = _cW := by
     exact σ.1.apply_symm_apply _cW
   have zOf_mem (σ : LHS) : (zOf σ).val ∈ maxD := by
     change (zOf σ).val ∈
       D.filter (fun z => ∀ y ∈ D,z < y → False)
     apply Finset.mem_filter.mpr
     refine ⟨(zOf σ).property, ?_⟩
     intro y hy hzy
     have hlt:zOf σ < (⟨y,hy⟩ : ↥D):=hzy
     have hs := σ.2 hlt
     change (σ.1 (zOf σ)).val < (σ.1 ⟨y,hy⟩).val at hs
     rw [_fJ σ] at hs
     change D.card - 1 < (σ.1 ⟨y,hy⟩).val at hs
     have hv' := (σ.1 ⟨y,hy⟩).isLt
     omega
   let resFun (σ : LHS) (x : ↥(D.erase (zOf σ).val)) :
       Fin (D.erase (zOf σ).val).card :=
     ⟨(σ.1 ⟨x.val, Finset.mem_of_mem_erase x.property⟩).val, by
       let xD : ↥D := ⟨x.val, Finset.mem_of_mem_erase x.property⟩
       have hne : σ.1 xD ≠ _cW := by
         intro h
         have heq:xD=zOf σ := σ.1.injective (h.trans (_fJ σ).symm)
         exact (Finset.mem_erase.mp x.property).1 (congrArg Subtype.val heq)
       have _f8 : (σ.1 xD).val ≠ D.card - 1 := by
         intro h
         apply hne
         apply Fin.ext
         exact h
       have hv' := (σ.1 xD).isLt
       have hc:=Finset.card_erase_add_one (zOf σ).property
       change (σ.1 xD).val < (D.erase (zOf σ).val).card
       omega⟩
   have res_inj (σ : LHS) : Function.Injective (resFun σ) := by
     intro x y h
     apply Subtype.ext
     have hv' := congrArg Fin.val h
     have he :
         σ.1 ⟨x.val,Finset.mem_of_mem_erase x.property⟩ =
           σ.1 ⟨y.val, Finset.mem_of_mem_erase y.property⟩ := by
       apply Fin.ext
       exact hv'
     exact congrArg (fun t : ↥D => t.val) (σ.1.injective he)
   have res_mono (σ : LHS) : StrictMono (resFun σ) := by
     intro a b hab
     change (σ.1 ⟨a.val,Finset.mem_of_mem_erase a.property⟩).val <
       (σ.1 ⟨b.val,Finset.mem_of_mem_erase b.property⟩).val
     exact σ.2 hab
   let resEquiv (σ : LHS) :
       ↥(D.erase (zOf σ).val) ≃ Fin (D.erase (zOf σ).val).card :=
     Equiv.ofBijective (resFun σ)
       ((Fintype.bijective_iff_injective_and_card _).mpr
         ⟨res_inj σ, by simp -zetaDelta only [Fintype.card_coe, Fintype.card_fin]⟩)
   let fwd (σ : LHS) : Σ z : ↥maxD, _cC z.val :=
     ⟨⟨(zOf σ).val,zOf_mem σ⟩,⟨resEquiv σ,res_mono σ⟩⟩
   let _a9 (z : ↥maxD) (τ : _cC z.val) (x : ↥D) : Fin D.card :=
     if hx:x.val=z.val then _cW
     else
       ⟨(τ.1 ⟨x.val, Finset.mem_erase.mpr ⟨hx, x.property⟩⟩).val, by
         have hzD:z.val ∈ D:=(Finset.mem_filter.mp z.property).1
         have hc:=Finset.card_erase_add_one hzD
         have hv' := (τ.1 ⟨x.val,Finset.mem_erase.mpr ⟨hx,x.property⟩⟩).isLt
         omega⟩
   have ext_inj (z : ↥maxD) (τ : _cC z.val) :
       Function.Injective (_a9 z τ) := by
     intro x y h
     by_cases hx:x.val=z.val
     · by_cases hy:y.val=z.val
       · apply Subtype.ext
         exact hx.trans hy.symm
       · have hzD:z.val ∈ D:=(Finset.mem_filter.mp z.property).1
         have hc:=Finset.card_erase_add_one hzD
         have hv' := (τ.1 ⟨y.val,Finset.mem_erase.mpr ⟨hy,y.property⟩⟩).isLt
         have hh:=congrArg Fin.val h
         simp -zetaDelta only [_a9,dif_pos hx,dif_neg hy,_cW] at hh
         omega
     · by_cases hy:y.val=z.val
       · have hzD:z.val ∈ D:=(Finset.mem_filter.mp z.property).1
         have hc:=Finset.card_erase_add_one hzD
         have hv' := (τ.1 ⟨x.val,Finset.mem_erase.mpr ⟨hx,x.property⟩⟩).isLt
         have hh:=congrArg Fin.val h
         simp -zetaDelta only [_a9,dif_neg hx,dif_pos hy,_cW] at hh
         omega
       · apply Subtype.ext
         have hh:=congrArg Fin.val h
         simp -zetaDelta only [_a9,dif_neg hx,dif_neg hy] at hh
         have he :
             τ.1 ⟨x.val,Finset.mem_erase.mpr ⟨hx,x.property⟩⟩ =
               τ.1 ⟨y.val, Finset.mem_erase.mpr ⟨hy, y.property⟩⟩ := by
           apply Fin.ext
           exact hh
         exact congrArg (fun t : ↥(D.erase z.val) => t.val) (τ.1.injective he)
   have ext_mono (z : ↥maxD) (τ : _cC z.val) :
       StrictMono (_a9 z τ) := by
     intro a b hab
     have hzMax:∀ y ∈ D,z.val < y → False :=
       (Finset.mem_filter.mp z.property).2
     have ha : a.val ≠ z.val := by
       intro h
       have hlt : z.val < b.val := by
         have hab' : a.val < b.val:=hab
         simpa -zetaDelta only [h] using hab'
       exact hzMax b.val b.property hlt
     by_cases hb:b.val=z.val
     · have hzD:z.val ∈ D:=(Finset.mem_filter.mp z.property).1
       have hc:=Finset.card_erase_add_one hzD
       have hv' := (τ.1 ⟨a.val,Finset.mem_erase.mpr ⟨ha,a.property⟩⟩).isLt
       change (_a9 z τ a).val < (_a9 z τ b).val
       simp -zetaDelta only [_a9,dif_neg ha,dif_pos hb,_cW]
       omega
     · have hlt :
           (⟨a.val,Finset.mem_erase.mpr ⟨ha,a.property⟩⟩ :
             ↥(D.erase z.val)) <
           ⟨b.val,Finset.mem_erase.mpr ⟨hb,b.property⟩⟩:=hab
       have hτ :
           (τ.1 ⟨a.val,Finset.mem_erase.mpr ⟨ha,a.property⟩⟩).val <
             (τ.1 ⟨b.val,Finset.mem_erase.mpr ⟨hb,b.property⟩⟩).val := τ.2 hlt
       change (_a9 z τ a).val < (_a9 z τ b).val
       simpa -zetaDelta only [_a9,dif_neg ha,dif_neg hb] using hτ
   let extEquiv (z : ↥maxD) (τ : _cC z.val) : ↥D ≃ Fin D.card :=
     Equiv.ofBijective (_a9 z τ)
       ((Fintype.bijective_iff_injective_and_card _).mpr
         ⟨ext_inj z τ, by simp -zetaDelta only [Fintype.card_coe, Fintype.card_fin]⟩)
   let bwd (p : Σ z : ↥maxD, _cC z.val) : LHS :=
     ⟨extEquiv p.1 p.2,ext_mono p.1 p.2⟩
   have left_inv : Function.LeftInverse bwd fwd := by
     intro σ
     apply Subtype.ext
     apply Equiv.ext
     intro x
     apply Fin.ext
     change (_a9 (fwd σ).1 (fwd σ).2 x).val=(σ.1 x).val
     by_cases hx:x.val=(zOf σ).val
     · have hxeq:x=zOf σ := Subtype.ext hx
       have hs : σ.1 x = _cW := by
         rw [hxeq]
         exact _fJ σ
       simp -zetaDelta only [fwd,_a9,dif_pos hx]
       exact congrArg Fin.val hs.symm
     · simp -zetaDelta only [fwd,_a9,dif_neg hx]
       rfl
   have fiber_heq
       (z₁ z₂ : Q) (h:z₁ = z₂) (τ₁ : _cC z₁) (τ₂ : _cC z₂)
       (hvals:∀ (x₁ : ↥(D.erase z₁)) (x₂ : ↥(D.erase z₂)),
         x₁.val=x₂.val → (τ₁.1 x₁).val=(τ₂.1 x₂).val) :
       HEq τ₁ τ₂ := by
     subst z₂
     apply heq_of_eq
     apply Subtype.ext
     apply Equiv.ext
     intro x
     apply Fin.ext
     exact hvals x x rfl
   have right_inv : Function.RightInverse bwd fwd := by
     intro p
     rcases p with ⟨z, τ⟩
     have hzD:z.val ∈ D:=(Finset.mem_filter.mp z.property).1
     have htop : (bwd ⟨z, τ⟩).1 ⟨z.val, hzD⟩ = _cW := by
       change _a9 z τ ⟨z.val,hzD⟩=_cW
       simp -zetaDelta only [_a9,dif_pos rfl]
     have hz : zOf (bwd ⟨z, τ⟩) = ⟨z.val, hzD⟩ := by
       apply (bwd ⟨z, τ⟩).1.injective
       simpa -zetaDelta only [zOf,Equiv.apply_symm_apply] using htop.symm
     have _f8:(zOf (bwd ⟨z, τ⟩)).val=z.val :=
       congrArg Subtype.val hz
     have _e4 : (fwd (bwd ⟨z, τ⟩)).1 = z := by
       apply Subtype.ext
       exact _f8
     apply Sigma.ext _e4
     apply fiber_heq _ _ _f8
     intro x y hxy
     have hyne:y.val ≠ z.val:=(Finset.mem_erase.mp y.property).1
     have hxne : x.val ≠ z.val := by
       rw [hxy]
       exact hyne
     change (_a9 z τ ⟨x.val,Finset.mem_of_mem_erase x.property⟩).val =
       (τ.1 y).val
     have he :
         (⟨x.val,Finset.mem_erase.mpr
           ⟨hxne,Finset.mem_of_mem_erase x.property⟩⟩ :
           ↥(D.erase z.val))=y:=Subtype.ext hxy
     simpa -zetaDelta only [_a9,dif_neg hxne] using
       congrArg (fun w : ↥(D.erase z.val) => (τ.1 w).val) he
   let E : LHS ≃ (Σ z : ↥maxD, _cC z.val) :=
     ⟨fwd,bwd,left_inv,right_inv⟩
   let P (σ : LHS) : Prop := σ.1 ⟨u, hu⟩ < σ.1 ⟨v, hv⟩
   let A := {σ : LHS // P σ}
   let C := {p : (Σ z : ↥maxD, _cC z.val) // P (bwd p)}
   let B := Σ z : ↥maxD, {τ : _cC z.val // P (bwd ⟨z, τ⟩)}
   let EA : A ≃ C :=
     { toFun := fun s => ⟨E s.1, by
         change P (bwd (fwd s.1))
         rw [left_inv]
         exact s.2⟩
       invFun:=fun p => ⟨E.symm p.1,p.2⟩
       left_inv := by
         intro s
         apply Subtype.ext
         exact E.left_inv s.1
       right_inv := by
         intro p
         apply Subtype.ext
         exact E.right_inv p.1 }
   let CB : C ≃ B :=
     { toFun:=fun p => ⟨p.1.1,⟨p.1.2,p.2⟩⟩
       invFun:=fun p => ⟨⟨p.1,p.2.1⟩,p.2.2⟩
       left_inv := by
         rintro ⟨⟨z, τ⟩,h⟩
         rfl
       right_inv := by
         rintro ⟨z,⟨τ,h⟩⟩
         rfl }
   have hA : F Q u v D = Fintype.card A := by
     calc
       F Q u v D =
           Nat.card {σ : ↥D ≃ Fin D.card //
             StrictMono σ ∧ σ ⟨u, hu⟩ < σ ⟨v, hv⟩} := by
         simp -zetaDelta only [F,dif_pos hu,dif_pos hv]
       _ = Nat.card A := by
         exact _z21
           (fun σ : ↥D ≃ Fin D.card => StrictMono σ)
           (fun σ => σ ⟨u,hu⟩ < σ ⟨v,hv⟩)
       _=Fintype.card A:=Nat.card_eq_fintype_card
   have hFiber (z : ↥maxD) :
       Fintype.card {τ : _cC z.val // P (bwd ⟨z, τ⟩)} =
         F Q u v (D.erase z.val) := by
     by_cases hzu:z.val=u
     · have hfalse (τ : _cC z.val) : ¬ P (bwd ⟨z, τ⟩) := by
         intro h
         have hutop : (_a9 z τ ⟨u, hu⟩).val = D.card - 1 := by
           simp -zetaDelta only [_a9,dif_pos hzu.symm,_cW]
         have hvlt:=(_a9 z τ ⟨v,hv⟩).isLt
         change (_a9 z τ ⟨u,hu⟩).val <
           (_a9 z τ ⟨v,hv⟩).val at h
         omega
       letI:IsEmpty {τ : _cC z.val // P (bwd ⟨z, τ⟩)} :=
         ⟨fun t => hfalse t.1 t.2⟩
       have hun : u ∉ D.erase z.val := by
         simp -zetaDelta [hzu]
       simp -zetaDelta [F,hun]
     · by_cases hzv:z.val=v
       · have une : u ≠ z.val := by
           intro h
           exact huv (h.trans hzv)
         have hu' : u ∈ D.erase z.val:=Finset.mem_erase.mpr ⟨une,hu⟩
         have hv' : v ∉ D.erase z.val := by
           simp -zetaDelta [hzv]
         have hall (τ : _cC z.val) : P (bwd ⟨z, τ⟩) := by
           have hzD:z.val ∈ D:=(Finset.mem_filter.mp z.property).1
           have hc:=Finset.card_erase_add_one hzD
           have hτ := (τ.1 ⟨u,hu'⟩).isLt
           change (_a9 z τ ⟨u,hu⟩).val <
             (_a9 z τ ⟨v,hv⟩).val
           simp -zetaDelta only [_a9,dif_neg une,dif_pos hzv.symm,_cW]
           omega
         let e : {τ : _cC z.val // P (bwd ⟨z, τ⟩)} ≃ _cC z.val :=
           { toFun:=Subtype.val
             invFun:=fun τ => ⟨τ,hall τ⟩
             left_inv := by
               intro t
               apply Subtype.ext
               rfl
             right_inv := by
               intro τ
               rfl }
         calc
           Fintype.card {τ : _cC z.val // P (bwd ⟨z, τ⟩)} =
               Fintype.card (_cC z.val):=Fintype.card_congr e
           _ = W Q (D.erase z.val) := by
             exact Nat.card_eq_fintype_card.symm
           _ = F Q u v (D.erase z.val) := by
             simp -zetaDelta only [F,dif_pos hu',dif_neg hv']
       · have une:u ≠ z.val:=Ne.symm hzu
         have vne:v ≠ z.val:=Ne.symm hzv
         have hu' : u ∈ D.erase z.val:=Finset.mem_erase.mpr ⟨une,hu⟩
         have hv' : v ∈ D.erase z.val:=Finset.mem_erase.mpr ⟨vne,hv⟩
         have _fx (τ : _cC z.val) :
             P (bwd ⟨z, τ⟩) ↔ τ.1 ⟨u, hu'⟩ < τ.1 ⟨v, hv'⟩ := by
           change (_a9 z τ ⟨u,hu⟩).val <
               (_a9 z τ ⟨v,hv⟩).val ↔
             (τ.1 ⟨u,hu'⟩).val < (τ.1 ⟨v,hv'⟩).val
           simp -zetaDelta only [_a9,dif_neg une,dif_neg vne]
         let e :
             {τ : _cC z.val // P (bwd ⟨z, τ⟩)} ≃
               {σ : ↥(D.erase z.val) ≃ Fin (D.erase z.val).card //
                 StrictMono σ ∧ σ ⟨u,hu'⟩ < σ ⟨v,hv'⟩} :=
           { toFun:=fun t => ⟨t.1.1,t.1.2,(_fx t.1).mp t.2⟩
             invFun:=fun s => ⟨⟨s.1,s.2.1⟩,(_fx ⟨s.1,s.2.1⟩).mpr s.2.2⟩
             left_inv := by
               intro t
               apply Subtype.ext
               apply Subtype.ext
               rfl
             right_inv := by
               intro s
               apply Subtype.ext
               rfl }
         calc
           Fintype.card {τ : _cC z.val // P (bwd ⟨z, τ⟩)} =
               Nat.card {τ : _cC z.val // P (bwd ⟨z, τ⟩)} :=
             Nat.card_eq_fintype_card.symm
           _=Nat.card {σ : ↥(D.erase z.val) ≃ Fin (D.erase z.val).card //
               StrictMono σ ∧ σ ⟨u,hu'⟩ < σ ⟨v,hv'⟩}:=Nat.card_congr e
           _ = F Q u v (D.erase z.val) := by
             simp -zetaDelta only [F,dif_pos hu',dif_pos hv']
   calc
     F Q u v D=Fintype.card A:=hA
     _=Fintype.card C:=Fintype.card_congr EA
     _=Fintype.card B:=Fintype.card_congr CB
     _ = ∑ z : ↥maxD,Fintype.card {τ : _cC z.val // P (bwd ⟨z, τ⟩)} :=
       Fintype.card_sigma
     _ = ∑ z : ↥maxD, F Q u v (D.erase z.val) := by
       apply Finset.sum_congr rfl
       intro z hz
       exact hFiber z
     _ = ∑ z ∈ maxD, F Q u v (D.erase z) := by
       have _gQ:=Finset.sum_coe_sort maxD (fun z => F Q u v (D.erase z))
       first
       | exact _gQ
       | exact _gQ.symm
 have _dd (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (H B M : Finset P) : M ∈ _cs P H B ↔ M ⊆ H ∧ B ⊆ M ∧ ∀ x ∈ M, ∀ z ∈ H, z ≤ x → z ∈ M := by
  classical
  simp -zetaDelta only [_cs,Finset.mem_filter,Finset.mem_powerset]
 have _gI (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (H B M : Finset P) (_dT : ∀ x ∈ H, ∀ z : P, z ≤ x → z ∈ H) (hM : M ∈ _cs P H B) (y : P) (hy : y ∈ M) (x : P) (hxy : x ≤ y) : x ∈ M := by
  have hm:=(_dd P H B M).mp hM
  exact hm.2.2 y hy x (_dT y (hm.1 hy) x hxy) hxy
 try clear _gI
 have _dm (P : Type) [PartialOrder P] [Fintype P] : count P [] = Nat.card {σ : P ≃ Fin (Fintype.card P) // StrictMono σ} := by
   unfold count
   apply Nat.card_congr
   refine
     { toFun:=fun s => ⟨s.1,s.2.1⟩
       invFun := fun s => ⟨s.1, s.2, by simp -zetaDelta⟩
       left_inv := ?_
       right_inv := ?_ }
   · intro s
     apply Subtype.ext
     rfl
   · intro s
     apply Subtype.ext
     rfl
 have _bz (P : Type) [PartialOrder P] [Fintype P] (u v : P) : count P [(u, v)] = Nat.card {σ : P ≃ Fin (Fintype.card P) // StrictMono σ ∧ σ u < σ v} := by
   unfold count
   apply Nat.card_congr
   refine
     { toFun := fun s => ⟨s.1, s.2.1, s.2.2 (u, v) (by simp -zetaDelta)⟩
       invFun:=fun s => ⟨s.1,s.2.1, ?_⟩
       left_inv := ?_
       right_inv := ?_ }
   · intro c hc
     have hc' : c = (u, v) := by simpa -zetaDelta using hc
     subst c
     exact s.2.2
   · intro s
     apply Subtype.ext
     rfl
   · intro s
     apply Subtype.ext
     rfl
 have _ad (P:Type) [PartialOrder P] :
  _c P 0 = {x : P | ∀ z : P, ¬ z < x} := by
  ext x
  simp -zetaDelta [_bx,_c9,_da]
 have _bU (P:Type) [PartialOrder P] :
  _c P 1 =
   {y:P | y ∉ _c P 0 ∧
    ∀ z : P, z ∉ _c P 0 → ¬ z < y} := by
  ext y
  simp -zetaDelta [_bx,_c9,_da]
 have _ek (P : Type) [PartialOrder P] {s t : ℕ} (hst : s ≤ t) : _bk P t ⊆ _bk P s := by
   induction t with
   | zero =>
       have : s = 0 := by omega
       subst s
       exact Set.Subset.rfl
   | succ t ih =>
       intro x hx
       change x ∈ _bk P t∧x ∉ _c P t at hx
       by_cases h:s ≤ t
       · exact ih h hx.1
       · have : s = t + 1 := by omega
         subst s
         exact ⟨hx.1,hx.2⟩
 have _dN (P : Type) [PartialOrder P] {t : ℕ} {x : P} (hx : x ∈ _c P t) : x ∉ _bk P (t + 1) := by
  intro h
  change x ∈ _bk P t∧x ∉ _c P t at h
  exact h.2 hx
 have _aJ (P : Type) [PartialOrder P] {t₁ t₂ : ℕ} (hne : t₁ ≠ t₂) : Disjoint (_c P t₁) (_c P t₂) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases lt_or_gt_of_ne hne with hlt | hlt
  ·have _gE:x ∈ _bk P (t₁ + 1) :=
    (@_ek P _ (t₁ + 1) t₂ (by omega)) hy.1
   exact _dN P hx _gE
  ·have _gE:x ∈ _bk P (t₂ + 1) :=
    (@_ek P _ (t₂ + 1) t₁ (by omega)) hx.1
   exact _dN P hy _gE
 have _H (P : Type) [PartialOrder P] (t : ℕ) : (_c P t).Pairwise (fun a b => ¬ a ≤ b) := by
   intro a ha b hb habne hab
   have hablt:a < b:=lt_of_le_of_ne hab habne
   exact hb.2 a ha.1 hablt
 have _al (P : Type) [PartialOrder P] [Fintype P] (_gv : ∀ s : Finset P, (s : Set P).Pairwise (fun a b => ¬ a ≤ b) → s.card ≤ 3) (t : ℕ) : (_c P t).ncard ≤ 3 := by
   classical
   have h := _gv (_c P t).toFinset (by
     simpa -zetaDelta using _H P t)
   have _hd : ((_c P t).toFinset : Set P) = _c P t := by
     ext x
     simp -zetaDelta
   rw [← _hd,Set.ncard_coe_finset]
   exact h
 have _a2 (P : Type) [PartialOrder P] [Fintype P] (t : ℕ) : (_bk P t).Nonempty ↔ (_c P t).Nonempty := by
  constructor
  ·intro h
   obtain ⟨x,hx,_gV⟩:=(wellFounded_lt (α := P)).has_min (_bk P t) h
   exact ⟨x,hx,_gV⟩
  ·rintro ⟨x,hx⟩
   exact ⟨x,hx.1⟩
 have _aT (P : Type) [PartialOrder P] [Fintype P] (t : ℕ) : ∀ y ∈ _c P (t + 1), ∃ x ∈ _c P t, x < y := by
  classical
  intro y hy
  have hyrem : y ∈ _bk P t ∧ y ∉ _c P t := by
   have h:y ∈ _bk P (t+1):=hy.1
   change y ∈ _bk P t∧y ∉ _c P t at h
   exact h
  let S : Set P := {z | z ∈ _bk P t ∧ z < y}
  have hS : S.Nonempty := by
   by_contra h
   apply hyrem.2
   refine ⟨hyrem.1, ?_⟩
   intro z hz hzy
   apply h
   exact ⟨z,hz,hzy⟩
  obtain ⟨x,hx,_gV⟩:=(wellFounded_lt (α := P)).has_min S hS
  refine ⟨x,⟨hx.1, ?_⟩,hx.2⟩
  intro z hz hzx
  exact _gV z ⟨hz,lt_trans hzx hx.2⟩ hzx
 have _R (P : Type) [PartialOrder P] [Fintype P] (x : P) : ∃ t < Fintype.card P, x ∈ _c P t := by
  classical
  have _cl:∀ t:ℕ,(_bk P t).Nonempty →
    (_bk P t).toFinset.card + t ≤ Fintype.card P := by
   intro t
   induction t with
   | zero =>
     intro _
     simpa -zetaDelta using Finset.card_le_univ (_bk P 0).toFinset
   | succ t ih =>
     intro _gq
     have _ho : (_bk P t).Nonempty := by
      obtain ⟨z,hz⟩:=_gq
      change z ∈ _bk P t∧z ∉ _c P t at hz
      exact ⟨z,hz.1⟩
     obtain ⟨a,ha⟩ :=
      (_a2 P t).mp _ho
     have _hi :
       (_bk P (t+1)).toFinset.card <
        (_bk P t).toFinset.card := by
      apply Finset.card_lt_card
      apply lt_iff_le_not_ge.mpr
      constructor
      ·intro z hz
       simp -zetaDelta only [Set.mem_toFinset] at hz ⊢
       change z ∈ _bk P t∧z ∉ _c P t at hz
       exact hz.1
      ·intro _he
       have _hr : a ∈ (_bk P t).toFinset := by
        simpa -zetaDelta using ha.1
       have _hs:a ∈ (_bk P (t+1)).toFinset :=
        _he _hr
       have : a ∈ _bk P (t + 1) := by simpa -zetaDelta using _hs
       exact _dN P ha this
     have h:=ih _ho; simp -zetaDelta only [← Set.ncard_eq_toFinset_card'] at _hi h ⊢; omega
  have _el : ¬ (_bk P (Fintype.card P)).Nonempty := by
   intro h
   obtain ⟨z,hz⟩:=h
   have _fg : 0 < (_bk P (Fintype.card P)).toFinset.card := by
    apply Finset.card_pos.mpr
    exact ⟨z, by simpa -zetaDelta using hz⟩
   have hb:=_cl (Fintype.card P) ⟨z,hz⟩
   omega
  have hex : ∃ n : ℕ, x ∉ _bk P n := by
   refine ⟨Fintype.card P, ?_⟩
   intro hx
   exact _el ⟨x,hx⟩
  have _hf:=Nat.find_spec hex
  have hle : Nat.find hex ≤ Fintype.card P := by
   apply Nat.find_min'
   intro hx
   exact _el ⟨x,hx⟩
  cases heq:Nat.find hex with
  | zero =>
    rw [heq] at _hf
    exact False.elim (_hf (by simp -zetaDelta [ _c9, _da]))
  | succ t =>
    have hlt : t < Nat.find hex := by
     rw [heq]
     omega
    have _cm : x ∈ _bk P t := by
     by_contra h
     exact (Nat.find_min hex hlt) h
    have _gY : x ∉ _bk P (t + 1) := by
     simpa -zetaDelta [heq] using _hf
    have _ht : x ∈ _c P t := by
     by_contra h
     apply _gY
     change x ∈ _bk P t∧x ∉ _c P t
     exact ⟨_cm,h⟩
    refine ⟨t, ?_,_ht⟩
    rw [heq] at hle
    omega
 try clear _dN
 have _bp (P : Type) [PartialOrder P] [Fintype P] {t₁ t₂ : ℕ} {x y : P} (hx : x ∈ _c P t₁) (hy : y ∈ _c P t₂) (hxy : x < y) : t₁ < t₂ := by
  by_contra h
  have hle : t₂ ≤ t₁ := by omega
  have hxrem:x ∈ _bk P t₂ := _ek P hle hx.1
  exact hy.2 x hxrem hxy
 try clear _ek
 have _bR (P:Type) [PartialOrder P] [Fintype P]
   (_du :
    let count (_ck : List (P × P)) :=
     Nat.card {σ : P ≃ Fin (Fintype.card P) //
      (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _ck, σ c.1 < σ c.2}
    ¬ (∃ x y u v:P,x ≠ y∧u ≠ v ∧
     ∀ p ∈ [(x,y),(y,x)], ∀ q ∈ [(u,v),(v,u)],
      count [p]+count [p,q] ≤ count []))
   (H B:Set P) (_e5:∀ b ∈ B, ∀ z:P,z ∉ H → b < z)
   (t:Finset P) (_hj:t.card=3)
   (_hk:(t:Set P).Pairwise (fun a b => ¬ a ≤ b))
   (_hg:(t:Set P) ⊆ B) :
  (∃ k ∈ H,k ∉ t∧(∃ c ∈ t,k < c∨c < k) ∧
   ∃ a ∈ t, ¬ a ≤ k ∧ ¬ k ≤ a ∧ ∃ b ∈ t,b ≠ a ∧ ¬ k < b) ∧
  (∃ k ∈ H,k ∉ t∧(∃ c ∈ t,k < c∨c < k) ∧
   ∃ a ∈ t, ¬ a ≤ k ∧ ¬ k ≤ a ∧ ∃ b ∈ t, b ≠ a ∧ ¬ b < k) := by
  classical
  have h :=
   OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1.trace_obstructions
    P _du t _hj _hk
  rcases h with ⟨⟨k,hkt,hc,a₁,ha₁,hak,hka,b₁,hb₁,hba₁,hbk⟩,
   ⟨l,hlt,hd,a₂,ha₂,hal,hla,b₂,hb₂,hba₂,hbl⟩⟩
  constructor
  ·have hkH : k ∈ H := by
    by_contra hk
    have hlt' : a₁ < k:=_e5 a₁ (_hg ha₁) k hk
    exact hak hlt'.le
   exact ⟨k,hkH,hkt,hc,a₁,ha₁,hak,hka,b₁,hb₁,hba₁,hbk⟩
  ·have hlH : l ∈ H := by
    by_contra hl
    have hlt' : a₂ < l:=_e5 a₂ (_hg ha₂) l hl
    exact hal hlt'.le
   exact ⟨l,hlH,hlt,hd,a₂,ha₂,hal,hla,b₂,hb₂,hba₂,hbl⟩
 have _bq (P : Type) [PartialOrder P] [Fintype P] (r : ℕ) : ∀ x ∈ _bo P r, ∀ z : P, z ≤ x → z ∈ _bo P r := by
  intro x hx z hzx
  rcases hx with ⟨q,hqr,hxq⟩
  rcases lt_or_eq_of_le hzx with hlt | heq
  ·obtain ⟨q',_,hzq'⟩:=_R P z
   exact ⟨q',le_trans (le_of_lt (_bp P hzq' hxq hlt)) hqr,hzq'⟩
  ·subst z
   exact ⟨q,hqr,hxq⟩
 have _aK (P : Type) [PartialOrder P] [Fintype P] (r : ℕ) : ∀ x ∈ _Y P r, ∀ z : P, z ≤ x → z ∈ _Y P r := by
  intro x hx z hzx
  change x ∈ _bo P r ∨ ¬ (∀ y ∈ _bo P r,y < x) at hx
  change z ∈ _bo P r ∨ ¬ (∀ y ∈ _bo P r,y < z)
  rcases hx with hx | hx
  ·exact Or.inl (_bq P r x hx z hzx)
  ·right
   intro hall
   apply hx
   intro y hy
   exact lt_of_lt_of_le (hall y hy) hzx
 have _X (P : Type) [PartialOrder P] (r : ℕ) : _bo P r ⊆ _Y P r := by
  intro x hx
  exact Or.inl hx
 have _S (P : Type) [PartialOrder P] (r : ℕ) : ∀ x ∈ _bo P r, ∀ z : P, z ∉ _Y P r → x < z := by
  classical
  intro x hx z hz
  have hall : ∀ y ∈ _bo P r, y < z := by
   by_contra h
   apply hz
   exact Or.inr h
  exact hall x hx
 have _fZ (P : Type) [PartialOrder P] {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) : _Y P r₁ ⊆ _Y P r₂ := by
  have hB : _bo P r₁ ⊆ _bo P r₂ := by
   intro x hx
   rcases hx with ⟨q,hq,hxq⟩
   exact ⟨q,le_trans hq hr,hxq⟩
  intro w hw
  change w ∈ _bo P r₁ ∨ ¬ (∀ x ∈ _bo P r₁,x < w) at hw
  change w ∈ _bo P r₂ ∨ ¬ (∀ x ∈ _bo P r₂,x < w)
  rcases hw with hw | hw
  ·exact Or.inl (hB hw)
  ·right
   intro hall
   apply hw
   intro x hx
   exact hall x (hB hx)
 have _bF (P : Type) [PartialOrder P] (r : ℕ) (w : P) : w ∈ _Y P r ↔ w ∈ _bo P r ∨ ¬ (∀ x ∈ _bo P r, x ≤ w) := by
  classical
  change (w ∈ _bo P r ∨ ¬ (∀ x ∈ _bo P r,x < w)) ↔
   (w ∈ _bo P r ∨ ¬ (∀ x ∈ _bo P r,x ≤ w))
  constructor
  ·rintro (hw | hw)
   ·exact Or.inl hw
   ·by_cases _cm:w ∈ _bo P r
    ·exact Or.inl _cm
    ·right
     intro hall
     apply hw
     intro x hx
     rcases lt_or_eq_of_le (hall x hx) with hlt | heq
     ·exact hlt
     ·exact False.elim (_cm (heq ▸ hx))
  ·rintro (hw | hw)
   ·exact Or.inl hw
   ·right
    intro hall
    apply hw
    intro x hx
    exact (hall x hx).le
 have _fe (P : Type) [PartialOrder P] (r : ℕ) {x z : P} (hx : x ∈ _bo P r) (h1 : ¬ x ≤ z) (h2 : ¬ z ≤ x) : z ∈ _Y P r := by
  right
  intro hall
  exact h1 (hall x hx).le
 have _cN (P:Type) [PartialOrder P] [Fintype P] (r:ℕ)
   {x:P} (hx:x ∈ _bo P r) :
  ({z:P | z ∈ _Y P r ∧ ¬ x ≤ z ∧ ¬ z ≤ x}:Set P).ncard =
   ({z : P | ¬ x ≤ z ∧ ¬ z ≤ x} : Set P).ncard := by
  apply congrArg (fun s:Set P => s.ncard)
  ext z
  constructor
  ·intro h
   exact ⟨h.2.1,h.2.2⟩
  ·intro h
   exact ⟨_fe P r hx h.1 h.2,h.1,h.2⟩
 try clear _fe
 have _F (P : Type) [PartialOrder P] [Fintype P] (_e6 : ¬ ∃ L : Set P, L.Nonempty ∧ (∃ y, y ∉ L) ∧ ∀ x ∈ L, ∀ y ∉ L, x < y) (rigid : ∀ (e : P ≃o P) (x : P), e x = x) (_f4 : ∃ s : Finset P, (s : Set P).Pairwise (fun a b => ¬ a ≤ b) ∧ s.card = 3 ∧ ∀ t : Finset P, (t : Set P).Pairwise (fun a b => ¬ a ≤ b) → t.card ≤ 3) : (_c P 1 ∩ _Y P 0).Nonempty := by
   classical
   obtain ⟨s,_,hs,_⟩:=_f4
   obtain ⟨a, _⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
   have hne:(_c P 0).Nonempty :=
     (_a2 P 0).mp
       ⟨a, by simp -zetaDelta [ _c9, _da]⟩
   have _fO : ∃ z : P, z ∉ _c P 0 := by
     by_contra h
     push_neg at h
     have hle : ∀ x y : P, x ≤ y ↔ x = y := by
       intro x y
       constructor
       · intro hxy
         have _gV : ∀ z : P, ¬ z < y := by
           simpa -zetaDelta only [_ad,Set.mem_setOf_eq] using h y
         exact (lt_or_eq_of_le hxy).resolve_left (_gV x)
       · intro hxy
         subst y
         exact le_rfl
     have hall : ∀ x y : P, x = y := by
       intro x y
       by_contra hxy
       let e : P ≃o P :=
         { Equiv.swap x y with
           map_rel_iff' := by
             intro u v
             rw [hle,hle]
             exact (Equiv.swap x y).injective.eq_iff }
       have hfix:e x=x:=rigid e x
       have hyx : y = x := by
         simpa -zetaDelta [e] using hfix
       exact hxy hyx.symm
     have hsle : s.card ≤ 1 := Finset.card_le_one.mpr (by
       intro x _ y _
       exact hall x y)
     omega
   have hw : ∃ w : P, w ∈ _Y P 0 ∧ w ∉ _c P 0 := by
     by_contra h
     have _dU : ∀ w ∈ _Y P 0, w ∈ _c P 0 := by
       intro w hw
       by_contra hn
       exact h ⟨w,hw,hn⟩
     apply _e6
     refine ⟨_c P 0,hne,_fO, ?_⟩
     intro x hx y hy
     by_contra hxy
     have hyH : y ∈ _Y P 0 := by
       change y ∈ _bo P 0 ∨ ¬ (∀ z ∈ _bo P 0,z < y)
       right
       intro hz
       apply hxy
       exact hz x ⟨0,le_rfl,hx⟩
     exact hy (_dU y hyH)
   have htrace:∀ n:ℕ, ∀ x:P,
       x ∈ _c P (n+1) → x ∈ _Y P 0 →
         (_c P 1 ∩ _Y P 0).Nonempty := by
     intro n
     induction n with
     | zero =>
         intro x hx hxH
         exact ⟨x,hx,hxH⟩
     | succ n ih =>
         intro x hx hxH
         have hx' : x ∈ _c P ((n + 1) + 1) := by
           simpa -zetaDelta only [Nat.succ_eq_add_one] using hx
         obtain ⟨y,hy,hyx⟩:=_aT P (n+1) x hx'
         exact ih y hy (_aK P 0 x hxH y hyx.le)
   obtain ⟨w,hwH,hw0⟩:=hw
   obtain ⟨q,_,hq⟩:=_R P w
   cases q with
   | zero => exact False.elim (hw0 hq)
   | succ n =>
       apply htrace n w
       · simpa -zetaDelta only [Nat.succ_eq_add_one] using hq
       · exact hwH
 have _G (P : Type) [PartialOrder P] [Fintype P] (rigid : ∀ (e : P ≃o P) (x : P), e x = x) (_f4 : ∃ s : Finset P, (s : Set P).Pairwise (fun a b => ¬ a ≤ b) ∧ s.card = 3 ∧ ∀ t : Finset P, (t : Set P).Pairwise (fun a b => ¬ a ≤ b) → t.card ≤ 3) (_eZ : ¬ (∃ x y : P, x ≠ y ∧ (∀ k : P, k < x ↔ k < y) ∧ ∀ p ∈ [(x,y),(y,x)], ∀ a b : P, p.1 < a → ¬ p.2 < a → p.1 < b → ¬ p.2 < b → a < b ∨ a = b ∨ b < a)) (hM0 : (_c P 0).ncard = 2) : (_c P 1).Nonempty ∧ (_c P 2).Nonempty := by
   obtain ⟨w,hw0,hw1⟩ :=
     _z20 P rigid _f4 _eZ
       (by simpa -zetaDelta only [_ad] using hM0)
   have hw0' : w ∉ _c P 0 := by
     simpa -zetaDelta only [_ad] using hw0
   have hw1' : w ∉ _c P 1 := by
     simpa -zetaDelta only [_bU,_ad] using hw1
   have hr1 : w ∈ _bk P 1 := by
     change w ∈ _bk P 0∧w ∉ _c P 0
     exact ⟨by simp -zetaDelta [ _c9, _da], hw0'⟩
   have hr2 : w ∈ _bk P 2 := by
     change w ∈ _bk P 1∧w ∉ _c P 1
     exact ⟨hr1,hw1'⟩
   exact ⟨(_a2 P 1).mp ⟨w,hr1⟩,
     (_a2 P 2).mp ⟨w,hr2⟩⟩
 try clear _a2
 have _aA (P : Type) [PartialOrder P] [Fintype P] (r t : ℕ) (_el : _c P t ∩ _Y P r = ∅) : ∀ s ≥ t, _c P s ∩ _Y P r = ∅ := by
  have h : ∀ n : ℕ, _c P (t + n) ∩ _Y P r = ∅ := by
   intro n
   induction n with
   | zero =>
     simpa -zetaDelta using _el
   | succ n ih =>
     ext x
     constructor
     ·intro hx
      have hxLayer : x ∈ _c P ((t + n) + 1) := by
       simpa -zetaDelta only [Nat.add_succ] using hx.1
      obtain ⟨y,hy,hyx⟩:=_aT P (t+n) x hxLayer
      have hyH:y ∈ _Y P r:=_aK P r x hx.2 y hyx.le
      have hyMem:y ∈ _c P (t+n) ∩ _Y P r:=⟨hy,hyH⟩
      have hyEmpty : y ∈ (∅ : Set P) := by
       simpa -zetaDelta only [ih] using hyMem
      exact False.elim hyEmpty
     ·intro hx
      exact False.elim hx
  intro s hts
  obtain ⟨n,hn⟩:=Nat.exists_eq_add_of_le hts
  simpa -zetaDelta only [hn] using h n
 have _aN {P : Type} [PartialOrder P] (_a : List P) (w : P) : _m _a w < 2 ^ _a.length := by
  classical
  exact _z32 _a.length
   (fun i => ∃ hi:i < _a.length,_a[i] < w)
 have _dZ {α : Type} (r : α → α → Prop) (x : α) (l : List α) : (_dz r x l).Perm (x :: l) := by
  classical
  induction l with
  | nil => simp -zetaDelta [_b8,_b9]
  | cons y ys ih =>
    by_cases h:r x y
    ·simpa -zetaDelta [_b8,_b9,h] using (List.Perm.refl (x :: y :: ys))
    ·simpa -zetaDelta only [_b8,_b9,h, ↓reduceIte] using
      ((List.Perm.cons y ih).trans (List.Perm.swap x y ys))
 have _bA {α : Type} (r : α → α → Prop) (l : List α) : (_bl r l).Perm l := by
  induction l with
  | nil => simp -zetaDelta [_co,_cp]
  | cons x xs ih =>
    simpa -zetaDelta only [_co,_cp] using
     ((_dZ r x (_bl r xs)).trans (List.Perm.cons x ih))
 have _Q {P : Type} [Fintype P] (r : P → P → Prop) (S : Set P) (x : P) : x ∈ _aj r S ↔ x ∈ S := by
  classical
  change x ∈ _bl r S.toFinset.toList ↔ x ∈ S
  rw [(_bA r S.toFinset.toList).mem_iff]
  simp -zetaDelta
 have _aB {P : Type} [Fintype P] (r : P → P → Prop) (S : Set P) : (_aj r S).Nodup := by
  classical
  change (_bl r S.toFinset.toList).Nodup
  exact (_bA r S.toFinset.toList).nodup_iff.mpr (Finset.nodup_toList _)
 have _g {P : Type} [PartialOrder P] (_a : List P) : (_d _a).length = _a.length := by
  classical
  simp -zetaDelta [_af]
 have _ao {P : Type} [PartialOrder P] (_a : List P) : (_n _a).length = _a.length := by
  classical
  simp -zetaDelta [_ay]
 have _ac {P : Type} [PartialOrder P] (_a : List P) : (_aa _a).length = _a.length := by
  classical
  simp -zetaDelta [_az]
 have _dO (P:Type) [PartialOrder P] [Fintype P]
   (k:ℕ) (hk:1 ≤ k)
   (hM0:(_c P 0).ncard=k)
   (_d8:∀ x:P,({y:P | ¬ x ≤ y ∧ ¬ y ≤ x}:Set P).ncard≤6) :
  (_Y P 0).ncard ≤ k + k * (6 - (k - 1)) := by
  classical
  let M : Finset P := (_c P 0).toFinset
  let Out (x : P) : Finset P :=
   Finset.univ.filter (fun y => y ∉ _c P 0 ∧ ¬ x ≤ y ∧ ¬ y ≤ x)
  let Inc (x : P) : Finset P :=
   Finset.univ.filter (fun y => ¬ x ≤ y ∧ ¬ y ≤ x)
  have hM : (↑M : Set P) = _c P 0 := by
   ext x
   simp -zetaDelta [M]
  have _ez : M.card = k := by
   rw [← hM,Set.ncard_coe_finset] at hM0
   exact hM0
  have hb : _bo P 0 = _c P 0 := by
   ext x
   simp -zetaDelta [_bo]
  have hinc (x : P) : (Inc x).card ≤ 6 := by
   have hc : (↑(Inc x) : Set P) = {y : P | ¬ x ≤ y ∧ ¬ y ≤ x} := by
    ext y
    simp -zetaDelta [Inc]
   have ht:=_d8 x
   rw [← hc,Set.ncard_coe_finset] at ht
   exact ht
  have _fO (x : P) (hx : x ∈ M) : (Out x).card ≤ 6 - (k - 1) := by
   have hd : Disjoint (M.erase x) (Out x) := by
    apply Finset.disjoint_left.mpr
    intro y hy ho
    have hyM : y ∈ _c P 0 := by
     have:y ∈ M:=(Finset.mem_erase.mp hy).2
     simpa -zetaDelta [M] using this
    have ho' : y ∉ _c P 0 ∧ ¬ x ≤ y ∧ ¬ y ≤ x := by
     simpa -zetaDelta [Out] using ho
    exact ho'.1 hyM
   have hs : M.erase x ∪ Out x ⊆ Inc x := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    ·have hne:y ≠ x:=(Finset.mem_erase.mp hy).1
     have hyM : y ∈ _c P 0 := by
      simpa -zetaDelta [M] using (Finset.mem_erase.mp hy).2
     have hxM : x ∈ _c P 0 := by
      simpa -zetaDelta [M] using hx
     have hxy:=_H P 0 hxM hyM hne.symm
     have hyx:=_H P 0 hyM hxM hne
     simp -zetaDelta [Inc,hxy,hyx]
    ·have ho : y ∉ _c P 0 ∧ ¬ x ≤ y ∧ ¬ y ≤ x := by
      simpa -zetaDelta [Out] using hy
     simp -zetaDelta [Inc,ho.2.1,ho.2.2]
   have hc:=Finset.card_le_card hs
   rw [Finset.card_union_of_disjoint hd,Finset.card_erase_of_mem hx,_ez] at hc
   have hi:=hinc x
   omega
  have _gR : (_Y P 0).toFinset ⊆ M ∪ M.biUnion Out := by
   intro w hw
   have hwH : w ∈ _Y P 0 := by simpa -zetaDelta using hw
   by_cases hwM:w ∈ _c P 0
   ·apply Finset.mem_union_left
    simpa -zetaDelta [M] using hwM
   ·have hwNot : ¬ ∀ x ∈ _c P 0, x < w := by
     change w ∈ _bo P 0 ∨ ¬ ∀ x ∈ _bo P 0,x < w at hwH
     rw [hb] at hwH
     exact hwH.resolve_left hwM
    push_neg at hwNot
    obtain ⟨x,hx,hxw⟩:=hwNot
    have hxMin : ∀ z : P, ¬ z < x := by
     simpa -zetaDelta [_ad] using hx
    have hn1 : ¬ x ≤ w := by
     intro hle
     rcases lt_or_eq_of_le hle with hlt | heq
     ·exact hxw hlt
     ·exact hwM (heq ▸ hx)
    have hn2 : ¬ w ≤ x := by
     intro hle
     rcases lt_or_eq_of_le hle with hlt | heq
     ·exact hxMin w hlt
     ·exact hwM (heq.symm ▸ hx)
    apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    refine ⟨x, ?_, ?_⟩
    ·simpa -zetaDelta [M] using hx
    ·simp -zetaDelta [Out,hwM,hn1,hn2]
  have hH : (↑((_Y P 0).toFinset) : Set P) = _Y P 0 := by
   ext x
   simp -zetaDelta
  rw [← hH,Set.ncard_coe_finset]
  calc
   (_Y P 0).toFinset.card≤(M ∪ M.biUnion Out).card :=
    Finset.card_le_card _gR
   _ ≤ M.card+(M.biUnion Out).card:=Finset.card_union_le _ _
   _ ≤ M.card + ∑ x ∈ M, (Out x).card := by
    exact Nat.add_le_add_left Finset.card_biUnion_le _
   _ ≤ k + k * (6 - (k - 1)) := by
    have hs:(∑ x ∈ M,(Out x).card) ≤
      ∑ _x ∈ M, (6 - (k - 1)) := by
     apply Finset.sum_le_sum
     intro x hx
     exact _fO x hx
    simp -zetaDelta only [Finset.sum_const,nsmul_eq_mul,_ez] at hs
    rw [_ez]
    exact Nat.add_le_add_left hs k
 have _I (P:Type) [PartialOrder P] [Fintype P]
   (hM0:(_c P 0).ncard=3)
   (_d8:∀ x:P,({y:P | ¬ x ≤ y ∧ ¬ y ≤ x}:Set P).ncard≤6) :
  (_Y P 0).ncard ≤ 15 := by
  have h := _dO P 3 (by omega) hM0 _d8
  norm_num at h
  exact h
 have _V (P:Type) [PartialOrder P] [Fintype P]
   (hM0:(_c P 0).ncard=2)
   (_d8:∀ x:P,({y:P | ¬ x ≤ y ∧ ¬ y ≤ x}:Set P).ncard≤6) :
  (_Y P 0).ncard ≤ 12 := by
  have h := _dO P 2 (by omega) hM0 _d8
  norm_num at h
  exact h
 try clear _dO
 have _dQ (bv idx:Nat) (keep:List Nat)
     (acc j:Nat) :
   (_cn bv idx keep acc).testBit j =
     (acc.testBit j ||
       if h:idx ≤ j∧j < idx+keep.length then
         bv.testBit (keep[j - idx]'(by omega))
       else false) := by
   try clear _bq _S _X _gm _aK _aA _fZ _G _F _I _V _eI _fd _cj _eV _b6 _b7 _cf _cg _cu _cv _af _aZ _df _dg _dp _dq _cT _cU _cR _cS _cL _cM _cA _cB _cX _cY _aU _c4 _c5 _at _p _q _r _c2 _c3 _az _cF _cG _b2 _b8 _b9 _cd _ce _cP _cQ _bx _bG _bH _bI _bJ _bs _a8 _ch _ci _ay _c9 _da _co _cp _cZ _c0 _c1 _b3 _b4 _b5 _bj _dn _do _c7 _c8 _cH _cI _cJ _cK _bm _a1 _o _u _bb _B _dm _bz _R _ap _bL _bM _aG _ab _aI _v _bi _cb _T _M _D _bg _cN _dZ _Z _H _aJ _al _bU _aT _ad _g _bf _aS _ac _O _ao _bE _bR _aN _bp _L _dd _bF _aP _aQ _aR _P _by _Q _a4 _db _aH _a5 _aB _ak _J _a0 _bA _aq _U _cw _aW
   induction keep generalizing idx acc with
   | nil =>
       simp [_di,_dj]
   | cons x xs ih =>
       by_cases _bw:bv.testBit x=true
       · have hc:Nat.beq (Nat.land (Nat.shiftRight bv x) 1) 1=true :=
           (_z5 bv x).2 _bw
         simp only [_di,_dj]; rw [hc,ih]
         by_cases hj:j=idx
         · subst j
           simp [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,_bw]
         · by_cases hlt:j < idx
           · have hnot : ¬ idx ≤ j := by omega
             have hnot' : ¬ idx + 1 ≤ j := by omega
             simp [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,
               hj,Ne.symm hj,hnot,hnot']
           · have hge : idx + 1 ≤ j := by omega
             have hle : idx ≤ j := by omega
             have _dU : j - idx = (j - (idx + 1)) + 1 := by omega
             have _cl : idx + 1 + xs.length = idx + (xs.length + 1) := by omega
             simp [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,
               hj,Ne.symm hj,hge,hle,_dU,_cl]
       · have hb : bv.testBit x = false := by
           cases h:bv.testBit x <;> simp_all
         have hc : Nat.beq (Nat.land (Nat.shiftRight bv x) 1) 1 = false := by
           cases h:Nat.beq (Nat.land (Nat.shiftRight bv x) 1) 1 with
           | false => rfl
           | true =>
               have:=(_z5 bv x).1 h
               simp_all
         simp only [_di,_dj]; rw [hc,ih]
         by_cases hj:j=idx
         · subst j
           simp [hb]
         · by_cases hlt:j < idx
           · have hnot : ¬ idx ≤ j := by omega
             have hnot' : ¬ idx + 1 ≤ j := by omega
             simp [hnot,hnot']
           · have hge : idx + 1 ≤ j := by omega
             have hle : idx ≤ j := by omega
             have _dU : j - idx = (j - (idx + 1)) + 1 := by omega
             have _cl : idx + 1 + xs.length = idx + (xs.length + 1) := by omega
             simp [hge,hle,_dU,_cl]
 have _ae (bv : Nat) (keep : List Nat) (j : Nat) : (_cn bv 0 keep 0).testBit j = if h : j < keep.length then bv.testBit keep[j] else false := by
  simpa using _dQ bv 0 keep 0 j
 try clear _dQ
 have _eF (keep : List Nat) (m1 m2 : Nat) (hm1 : ∀ b, m1.testBit b = true → b ∈ keep) (hm2 : ∀ b, m2.testBit b = true → b ∈ keep) : _cn m1 0 keep 0 = _cn m2 0 keep 0 ↔ m1 = m2 := by
  constructor
  ·intro h
   apply Nat.eq_of_testBit_eq
   intro b
   by_cases hb:b ∈ keep
   ·obtain ⟨i,hi,heq⟩:=List.mem_iff_getElem.mp hb
    have hbits:=congrArg (fun n:Nat => n.testBit i) h
    rw [_ae,_ae] at hbits
    simpa [hi,heq] using hbits
   ·have h1 : m1.testBit b = false := by
     cases _bw:m1.testBit b with
     | false => rfl
     | true => exact False.elim (hb (hm1 b _bw))
    have h2 : m2.testBit b = false := by
     cases _bw:m2.testBit b with
     | false => rfl
     | true => exact False.elim (hb (hm2 b _bw))
    rw [h1,h2]
  ·rintro rfl
   rfl
 have _fz (keep : List Nat) (_f1 : keep.Pairwise (· < ·)) (m1 m2 : Nat) (hm1 : ∀ b, m1.testBit b = true → b ∈ keep) (hm2 : ∀ b, m2.testBit b = true → b ∈ keep) : _cn m1 0 keep 0 < _cn m2 0 keep 0 ↔ m1 < m2 := by
  try clear _bq _S _X _gm _aK _aA _fZ _G _F _I _V _eI _fd _cj _eV _b6 _b7 _cf _cg _cu _cv _af _aZ _df _dg _dp _dq _cT _cU _cR _cS _cL _cM _cA _cB _cX _cY _aU _c4 _c5 _at _p _q _r _c2 _c3 _az _cF _cG _b2 _b8 _b9 _cd _ce _cP _cQ _bx _bG _bH _bI _bJ _bs _a8 _ch _ci _ay _di _dj _c9 _da _co _cp _cZ _c0 _c1 _b3 _b4 _b5 _bj _dn _do _c7 _c8 _cH _cI _cJ _cK _bm _a1 _o _u _bb _B _dm _bz _R _ap _bL _bM _aG _ab _aI _v _bi _cb _T _M _D _bg _cN _dZ _Z _H _aJ _al _bU _aT _ad _g _bf _aS _ac _O _ao _bE _bR _aN _bp _L _dd _bF _aP _aQ _aR _P _by _Q _a4 _db _aH _a5 _aB _ak _J _a0 _eF _bA _aq _U _cw _aW
  have horder (i j:Nat) (hi:i < keep.length) (hj:j < keep.length)
    (hij:i < j):keep[i] < keep[j] :=
   (List.pairwise_iff_getElem.mp _f1) i j hi hj hij
  constructor
  ·intro h
   obtain ⟨i,hi1,hi2,himax⟩:=(_z33 _ _).1 h
   have hi : i < keep.length := by
    by_contra hn
    rw [_ae] at hi2
    simp [hn] at hi2
   have hk1 : m1.testBit keep[i] = false := by
    simpa [_ae,hi] using hi1
   have hk2 : m2.testBit keep[i] = true := by
    simpa [_ae,hi] using hi2
   apply (_z33 _ _).2
   refine ⟨keep[i],hk1,hk2, ?_⟩
   intro k hk
   by_cases _cm:k ∈ keep
   ·obtain ⟨j,hj,heq⟩:=List.mem_iff_getElem.mp _cm
    have hij : i < j := by
     by_contra hn
     have hji : j ≤ i := by omega
     rcases hji.eq_or_lt with he | hlt
     ·subst j
      simp_all
     ·have:=horder j i hj hi hlt
      omega
    have hb:=himax j hij
    rw [_ae,_ae] at hb
    simpa [hj,heq] using hb
   ·have h1 : m1.testBit k = false := by
     cases hb:m1.testBit k with
     | false => rfl
     | true => exact False.elim (_cm (hm1 k hb))
    have h2 : m2.testBit k = false := by
     cases hb:m2.testBit k with
     | false => rfl
     | true => exact False.elim (_cm (hm2 k hb))
    rw [h1,h2]
  ·intro h
   obtain ⟨k,hk1,hk2,hkmax⟩:=(_z33 _ _).1 h
   obtain ⟨i,hi,heq⟩:=List.mem_iff_getElem.mp (hm2 k hk2)
   apply (_z33 _ _).2
   refine ⟨i, ?_, ?_, ?_⟩
   ·simpa [_ae,hi,heq] using hk1
   ·simpa [_ae,hi,heq] using hk2
   ·intro j hij
    by_cases hj:j < keep.length
    ·have hkj : k < keep[j] := by
      rw [← heq]
      exact horder i j hi hj hij
     have hb:=hkmax keep[j] hkj
     simpa [_ae,hj] using hb
    ·simp [_ae,hj]
 try clear _ae
 have _y {P:Type} [PartialOrder P] (_a:List P)
   (w:P) (i:ℕ) :
  (_m _a w).testBit i =
   (by classical exact decide (∃ hi : i < _a.length, _a[i] < w)) := by
  classical
  simp -zetaDelta only [_bs]
  rw [_z35]
  have h :
    (i < _a.length ∧ ∃ hi:i < _a.length,_a[i] < w) ↔
     (∃ hi : i < _a.length, _a[i] < w) := by
   constructor
   ·rintro ⟨_,hi,h⟩
    exact ⟨hi,h⟩
   ·rintro ⟨hi,h⟩
    exact ⟨hi,hi,h⟩
  simp -zetaDelta only [h]
 have _e {P:Type} [PartialOrder P] (_a:List P)
   {j:ℕ} (hj:j < _a.length) (i:ℕ) :
  (_b (_d _a) j).testBit i =
   (by classical exact decide (∃ hi : i < _a.length, _a[i] ≤ _a[j])) := by
  classical
  simp -zetaDelta only [_af]
  rw [_bi _ _ _ (by simpa -zetaDelta using hj)]
  simp -zetaDelta only [List.getElem_range]
  rw [_z35]
  have h :
    (i < _a.length ∧
     ∃ (hi:i < _a.length) (hj' : j < _a.length),_a[i] ≤ _a[j]) ↔
     (∃ hi : i < _a.length, _a[i] ≤ _a[j]) := by
   constructor
   ·rintro ⟨_,hi,_,h⟩
    exact ⟨hi,h⟩
   ·rintro ⟨hi,h⟩
    exact ⟨hi,hi,hj,h⟩
  simp -zetaDelta only [h]
 have _i {P:Type} [PartialOrder P] (_a:List P)
   {i:ℕ} (hi:i < _a.length) (j:ℕ) :
  (_b (_n _a) i).testBit j =
   (by classical exact decide (∃ hj : j < _a.length, _a[i] < _a[j])) := by
  classical
  simp -zetaDelta only [_ay]
  rw [_bi _ _ _ (by simpa -zetaDelta using hi)]
  simp -zetaDelta only [List.getElem_range]
  rw [_z35]
  have h :
    (j < _a.length ∧
     ∃ (hi' : i < _a.length) (hj:j < _a.length),_a[i] < _a[j]) ↔
     (∃ hj : j < _a.length, _a[i] < _a[j]) := by
   constructor
   ·rintro ⟨_,_,hj,h⟩
    exact ⟨hj,h⟩
   ·rintro ⟨hj,h⟩
    exact ⟨hj,hi,hj,h⟩
  simp -zetaDelta only [h]
 have _ag {P : Type} [Fintype P] (r : P → P → Prop) (S : Set P) : (_aj r S).length = S.ncard := by
  classical
  simp -zetaDelta only [_bj]
  rw [(_bA r S.toFinset.toList).length_eq,Finset.length_toList]
  rw [← Set.ncard_coe_finset,Set.coe_toFinset]
 have _au {P : Type} [Fintype P] (r : P → P → Prop) (S : Set P) (_e1 : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → r a b ∨ r b a) (_ct : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, r a b → r b c → r a c) : (_aj r S).Pairwise r := by
   classical
   have hins:∀ (x:P) (l:List P),x ∈ S →
       (∀ y ∈ l,y ∈ S) → (∀ y ∈ l,y ≠ x) →
       l.Pairwise r → (_dz r x l).Pairwise r := by
     intro x l
     induction l with
     | nil =>
         intro hx hm hn hp
         simp -zetaDelta [_b8,_b9]
     | cons y ys ih =>
         intro hx hm hn hp
         have hy : y ∈ S := hm y (by simp -zetaDelta)
         have hys : ∀ z ∈ ys, z ∈ S := by
           intro z hz
           exact hm z (by simp -zetaDelta [hz])
         have hne : y ≠ x := hn y (by simp -zetaDelta)
         have hysne : ∀ z ∈ ys, z ≠ x := by
           intro z hz
           exact hn z (by simp -zetaDelta [hz])
         have hp' := List.pairwise_cons.mp hp
         by_cases hxy:r x y
         · have hall : ∀ z ∈ ys, r x z := by
             intro z hz
             exact _ct x hx y hy z (hys z hz) hxy (hp'.1 z hz)
           simp -zetaDelta only [_b8,_b9,if_pos hxy,List.pairwise_cons]
           exact ⟨by
                     intro z hz
                     simp -zetaDelta only [List.mem_cons] at hz
                     rcases hz with rfl | hz
                     · exact hxy
                     · exact hall z hz,
                  hp'⟩
         · have hyx:r y x:=(_e1 x hx y hy hne.symm).resolve_left hxy
           have _eY:=ih hx hys hysne hp'.2
           simp -zetaDelta only [_b8,_b9,if_neg hxy,List.pairwise_cons]
           refine ⟨?_,_eY⟩
           intro z hz
           have hz' : z ∈ x :: ys:=(_dZ r x ys).mem_iff.mp hz
           simp -zetaDelta only [List.mem_cons] at hz'
           rcases hz' with rfl | hz'
           · exact hyx
           · exact hp'.1 z hz'
   have hsort:∀ l:List P,l.Nodup → (∀ x ∈ l,x ∈ S) →
       (_bl r l).Pairwise r := by
     intro l
     induction l with
     | nil =>
         intro hn hm
         simp -zetaDelta [_co,_cp]
     | cons x xs ih =>
         intro hn hm
         have hn' := List.nodup_cons.mp hn
         have hx : x ∈ S := hm x (by simp -zetaDelta)
         have hxs : ∀ y ∈ xs, y ∈ S := by
           intro y hy
           exact hm y (by simp -zetaDelta [hy])
         have hs:(_bl r xs).Pairwise r:=ih hn'.2 hxs
         have hm' : ∀ y ∈ _bl r xs, y ∈ S := by
           intro y hy
           exact hxs y ((_bA r xs).mem_iff.mp hy)
         have hne : ∀ y ∈ _bl r xs, y ≠ x := by
           intro y hy heq
           subst y
           exact hn'.1 ((_bA r xs).mem_iff.mp hy)
         simpa -zetaDelta only [_co,_cp] using hins x (_bl r xs) hx hm' hne hs
   simp -zetaDelta only [_bj]
   apply hsort
   · exact Finset.nodup_toList _
   · intro x hx
     simpa -zetaDelta using hx
 try clear _dZ
 have _fA {P : Type} [Fintype P] (r : P → P → Prop) (S : Set P) (l : List P) (_gh : ∀ a ∈ S, ¬ r a a) (_e1 : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → r a b ∨ r b a) (_ct : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, r a b → r b c → r a c) (_ah : l.Nodup) (_cm : ∀ x, x ∈ l ↔ x ∈ S) (hpw : l.Pairwise r) : l = _aj r S := by
   classical
   have hp : l.Perm (_aj r S) := by
     apply (List.perm_ext_iff_of_nodup _ah (_aB r S)).2
     intro x
     exact (_cm x).trans (_Q r S x).symm
   have hunique:∀ l₁ l₂ : List P,l₁.Perm l₂ →
       (∀ x ∈ l₁, x ∈ S) → l₁.Pairwise r → l₂.Pairwise r → l₁ = l₂ := by
     intro l₁
     induction l₁ with
     | nil =>
         intro l₂ hp hm h₁ h₂
         exact List.Perm.nil_eq hp
     | cons a as ih =>
         intro l₂ hp hm h₁ h₂
         cases l₂ with
         | nil =>
             have:=hp.length_eq
             simp -zetaDelta at this
         | cons b bs =>
             have ha : a ∈ S := hm a (by simp -zetaDelta)
             have hbmem : b ∈ a :: as := hp.mem_iff.mpr (by simp -zetaDelta)
             have hb:b ∈ S:=hm b hbmem
             have hab : a = b := by
               by_contra hne
               have hbas : b ∈ as := by
                 have hne' : b ≠ a:=fun h => hne h.symm
                 simpa -zetaDelta [hne'] using hbmem
               have hamem : a ∈ b :: bs := hp.mem_iff.mp (by simp -zetaDelta)
               have habs : a ∈ bs := by
                 simpa -zetaDelta [hne] using hamem
               have hrab:r a b:=(List.pairwise_cons.mp h₁).1 b hbas
               have hrba:r b a:=(List.pairwise_cons.mp h₂).1 a habs
               exact _gh a ha (_ct a ha b hb a ha hrab hrba)
             subst b
             have _eY:as.Perm bs:=hp.cons_inv
             have hmas : ∀ x ∈ as, x ∈ S := by
               intro x hx
               exact hm x (by simp -zetaDelta [hx])
             have heq:=ih bs _eY hmas
               (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2
             simp -zetaDelta [heq]
   exact hunique l (_aj r S) hp (fun x hx => (_cm x).mp hx)
     hpw (_au r S _e1 _ct)
 have _aO (P : Type) [PartialOrder P] [Fintype P] (_f : P → P → Prop) (r t : ℕ) (x : P) : x ∈ _k P _f r t ↔ x ∈ _bo P t ∩ _Y P r := by
   induction t with
   | zero =>
       change x ∈ _aj _f (_c P 0) ↔ _
       rw [_Q]
       constructor
       · intro hx
         have hb:x ∈ _bo P 0:=⟨0,le_refl 0,hx⟩
         have hr:x ∈ _bo P r:=⟨0,Nat.zero_le r,hx⟩
         exact ⟨hb,_X P r hr⟩
       · rintro ⟨⟨q,hq,hx⟩,_⟩
         have : q = 0 := by omega
         simpa -zetaDelta [this] using hx
   | succ t ih =>
       change x ∈ _k P _f r t ++
         _aj (_E (_k P _f r t) _f)
           (_c P (t+1) ∩ _Y P r) ↔ _
       rw [List.mem_append,ih,_Q]
       constructor
       · rintro (⟨⟨q,hq,hx⟩,hh⟩ | ⟨hx,hh⟩)
         · exact ⟨⟨q, by omega, hx⟩, hh⟩
         · exact ⟨⟨t+1,le_refl _,hx⟩,hh⟩
       · rintro ⟨⟨q,hq,hx⟩,hh⟩
         by_cases hqt:q ≤ t
         · exact Or.inl ⟨⟨q,hqt,hx⟩,hh⟩
         · have hqeq : q = t + 1 := by omega
           exact Or.inr ⟨hqeq ▸ hx,hh⟩
 have _a3 (P : Type) [PartialOrder P] [Fintype P] (_f : P → P → Prop) (r t : ℕ) : (_k P _f r t).Nodup := by
  induction t with
  | zero =>
    change (_aj _f (_c P 0)).Nodup
    exact _aB _ _
  | succ t ih =>
    change (_k P _f r t ++
     _aj (_E (_k P _f r t) _f)
      (_c P (t+1) ∩ _Y P r)).Nodup
    rw [List.nodup_append]
    refine ⟨ih,_aB _ _, ?_⟩
    intro x hx y hy hxy
    subst y
    have hx' := (_aO P _f r t x).mp hx
    have hy' := (_Q
     (_E (_k P _f r t) _f)
     (_c P (t+1) ∩ _Y P r) x).mp hy
    obtain ⟨q,hq,hqx⟩:=hx'.1
    have hne : q ≠ t + 1 := by omega
    exact Set.disjoint_left.mp (_aJ P hne) hqx hy'.1
 have _l (P : Type) [PartialOrder P] [Fintype P] (_f : P → P → Prop) (r : ℕ) (x : P) : x ∈ _h P _f r ↔ x ∈ _Y P r := by
  rw [_at,_aO]
  constructor
  ·exact fun hx => hx.2
  ·intro hx
   obtain ⟨q,hq,hqx⟩:=_R P x
   exact ⟨⟨q, by omega, hqx⟩, hx⟩
 have _A (P : Type) [PartialOrder P] [Fintype P] (_f : P → P → Prop) (r : ℕ) : (_h P _f r).Nodup := by
  exact _a3 P _f r (Fintype.card P)
 have _t {P:Type} [PartialOrder P] [Fintype P]
     (_a:List P) (_ah:_a.Nodup) {i:ℕ} (hi:i < _a.length) :
   _b (_aa _a) i =
     ({z : P | z ∈ _a ∧ ¬ _a[i] ≤ z ∧ ¬ z ≤ _a[i]} : Set P).ncard := by
   classical
   let s : Finset ℕ := (Finset.range _a.length).filter
     (fun j => ∃ (hi' : i < _a.length) (hj:j < _a.length),
       ¬ _a[i] ≤ _a[j] ∧ ¬ _a[j] ≤ _a[i])
   let S : Set P := {z | z ∈ _a ∧ ¬ _a[i] ≤ z ∧ ¬ z ≤ _a[i]}
   have hs : _b (_aa _a) i = s.card := by
     simp -zetaDelta [_az,_bi,hi,s]
   rw [hs]
   change s.card=S.ncard
   rw [Set.ncard_eq_toFinset_card]
   apply Finset.card_bij (fun j hj =>
     _a[j]'(Finset.mem_range.mp (Finset.mem_filter.mp hj).1))
   · intro j hj
     have hj' := Finset.mem_filter.mp hj
     obtain ⟨_,_,h₁,h₂⟩:=hj'.2
     have _cm:_a[j]'(Finset.mem_range.mp hj'.1) ∈ S :=
       ⟨List.getElem_mem _,h₁,h₂⟩
     simpa -zetaDelta [S] using _cm
   · intro j hj k hk h
     exact (_ah.getElem_inj_iff).mp h
   · intro z hz
     have hz' : z ∈ S := by simpa -zetaDelta [S] using hz
     change z ∈ _a ∧ ¬ _a[i] ≤ z ∧ ¬ z ≤ _a[i] at hz'
     obtain ⟨j,hj,hjz⟩:=List.mem_iff_getElem.mp hz'.1
     refine ⟨j, ?_,hjz⟩
     simp -zetaDelta only [s,Finset.mem_filter,Finset.mem_range]
     refine ⟨hj,hi,hj, ?_, ?_⟩
     · simpa -zetaDelta [hjz] using hz'.2.1
     · simpa -zetaDelta [hjz] using hz'.2.2
 have _aD {P : Type} [PartialOrder P] (v1 v2 : List P) (hno_le : ∀ a ∈ v1, ∀ b ∈ v2, ¬ b ≤ a) : (_d (v1 ++ v2)).take v1.length = _d v1 := by
   classical
   apply List.ext_getElem
   · simp -zetaDelta [_g]
   · intro j hj₁ hj₂
     have hj : j < v1.length := by
       simpa -zetaDelta [_g] using hj₂
     have hj' : j < (v1 ++ v2).length := by simp -zetaDelta; omega
     have hj'' : j < v1.length + v2.length := by omega
     have hf :
         (Finset.range (v1 ++ v2).length).filter
             (fun i => ∃ (hi:i < (v1 ++ v2).length)
                 (hj:j < (v1 ++ v2).length),
               (v1 ++ v2)[i]≤(v1 ++ v2)[j]) =
         (Finset.range v1.length).filter
             (fun i => ∃ (hi:i < v1.length) (hj:j < v1.length),
               v1[i] ≤ v1[j]) := by
       ext i
       simp -zetaDelta only [Finset.mem_filter,Finset.mem_range]
       by_cases hi:i < v1.length
       · have hi' : i < (v1 ++ v2).length := by simp -zetaDelta; omega
         have hi'' : i < v1.length + v2.length := by omega
         simp -zetaDelta [hi,hi',hi'',hj,hj',hj'',List.getElem_append_left]
       · have hn:∀ (hi' : i < (v1 ++ v2).length),
             ¬ (v1 ++ v2)[i] ≤ (v1 ++ v2)[j] := by
           intro hi'
           have _cm : (v1 ++ v2)[i] ∈ v2 := by
             rw [List.getElem_append_right (by omega)]
             exact List.getElem_mem _
           have hmemj : (v1 ++ v2)[j] ∈ v1 := by
             rw [List.getElem_append_left hj]
             exact List.getElem_mem _
           exact hno_le _ hmemj _ _cm
         simp -zetaDelta [hi,hn]
     simp -zetaDelta only [_af,List.getElem_take,List.getElem_map,
       List.getElem_range]
     exact congrArg (fun s:Finset ℕ => ∑ i ∈ s,2 ^ i) hf
 have _bd {P : Type} [PartialOrder P] (_a : List P) (_ba : _a.length = 2) (_fh : ∀ i (hi : i < 2) j (hj : j < 2), i ≠ j → ¬ _a[i]'(_ba ▸ hi) ≤ _a[j]'(_ba ▸ hj)) : _d _a = [1, 2] ∧ _n _a = [0, 0] ∧ _aa _a = [1, 1] ∧ _w [1, 2] [3] [3] [] [] (fun i j => ∃ (hi : i < _a.length) (hj : j < _a.length), ¬ _a[i] ≤ _a[j] ∧ ¬ _a[j] ≤ _a[i]) := by
   classical
   have hle:∀ i j (hi:i < _a.length) (hj:j < _a.length),
       _a[i] ≤ _a[j] ↔ i = j := by
     intro i j hi hj
     constructor
     · intro h
       by_contra hn
       exact _fh i (by omega) j (by omega) hn h
     · rintro rfl
       exact le_rfl
   have hlt:∀ i j (hi:i < _a.length) (hj:j < _a.length),
       ¬ _a[i] < _a[j] := by
     intro i j hi hj h
     have hij:=(hle i j hi hj).mp h.le
     subst j
     exact (lt_irrefl _) h
   have hinc:∀ i j,
       (∃ (hi:i < _a.length) (hj:j < _a.length),
         ¬ _a[i] ≤ _a[j] ∧ ¬ _a[j] ≤ _a[i]) ↔
         i < 2 ∧ j < 2 ∧ i ≠ j := by
     intro i j
     constructor
     · rintro ⟨hi,hj,h₁,h₂⟩
       refine ⟨by omega, by omega, ?_⟩
       intro h
       subst j
       exact h₁ le_rfl
     · rintro ⟨hi,hj,hij⟩
       have hi' : i < _a.length := by omega
       have hj' : j < _a.length := by omega
       exact ⟨hi',hj',(hle i j hi' hj').not.mpr hij,
         (hle j i hj' hi').not.mpr (Ne.symm hij)⟩
   refine ⟨?_, ?_, ?_, ?_⟩
   · simp -zetaDelta [_af,_ba,List.range_succ,Finset.sum_filter,
       Finset.sum_range_succ,hle]
   · simp -zetaDelta [_ay,_ba,List.range_succ,Finset.sum_filter,
       Finset.sum_range_succ,hlt]
   · have hr : Finset.range 2 = ({0, 1} : Finset ℕ) := by decide
     simp -zetaDelta [_az,_ba,List.range_succ,hr,hinc,hle] <;> decide
   · change _w [1,2] [3] [3] [] [] _
     simp -zetaDelta only [_w,List.length_cons,List.length_nil]
     refine ⟨trivial, ?_, ?_, ?_, ?_, ?_⟩
     · intro idx _ft
       have : idx = 0 := by omega
       subst idx
       refine ⟨0, 1, by decide, by decide, ?_, by decide, by decide⟩
       rw [hinc]
       decide
     · intro b a hba ha hab
       have hb : b = 0 := by omega
       have ha' : a = 1 := by omega
       subst b
       subst a
       exact ⟨0, by decide, by decide, by decide⟩
     · intro t ht
       cases ht
     · intro td htd
       cases htd
     · intro c b a hcb hba ha
       omega
 have _aX {P : Type} [PartialOrder P] (_a : List P) (_ba : _a.length = 3) (_fh : ∀ i (hi : i < 3) j (hj : j < 3), i ≠ j → ¬ _a[i]'(_ba ▸ hi) ≤ _a[j]'(_ba ▸ hj)) : _d _a = [1, 2, 4] ∧ _n _a = [0, 0, 0] ∧ _aa _a = [2, 2, 2] ∧ _w [1, 2, 4] [3, 5, 6] [3, 5, 6] [7] [7] (fun i j => ∃ (hi : i < _a.length) (hj : j < _a.length), ¬ _a[i] ≤ _a[j] ∧ ¬ _a[j] ≤ _a[i]) := by
   classical
   have hle:∀ i j (hi:i < _a.length) (hj:j < _a.length),
       _a[i] ≤ _a[j] ↔ i = j := by
     intro i j hi hj
     constructor
     · intro h
       by_contra hn
       exact _fh i (by omega) j (by omega) hn h
     · rintro rfl
       exact le_rfl
   have hlt:∀ i j (hi:i < _a.length) (hj:j < _a.length),
       ¬ _a[i] < _a[j] := by
     intro i j hi hj h
     have hij:=(hle i j hi hj).mp h.le
     subst j
     exact (lt_irrefl _) h
   have hinc:∀ i j,
       (∃ (hi:i < _a.length) (hj:j < _a.length),
         ¬ _a[i] ≤ _a[j] ∧ ¬ _a[j] ≤ _a[i]) ↔
         i < 3 ∧ j < 3 ∧ i ≠ j := by
     intro i j
     constructor
     · rintro ⟨hi,hj,h₁,h₂⟩
       refine ⟨by omega, by omega, ?_⟩
       intro h
       subst j
       exact h₁ le_rfl
     · rintro ⟨hi,hj,hij⟩
       have hi' : i < _a.length := by omega
       have hj' : j < _a.length := by omega
       exact ⟨hi',hj',(hle i j hi' hj').not.mpr hij,
         (hle j i hj' hi').not.mpr (Ne.symm hij)⟩
   refine ⟨?_, ?_, ?_, ?_⟩
   · simp -zetaDelta [_af,_ba,List.range_succ,Finset.sum_filter,
       Finset.sum_range_succ,hle]
   · simp -zetaDelta [_ay,_ba,List.range_succ,Finset.sum_filter,
       Finset.sum_range_succ,hlt]
   · have hr : Finset.range 3 = ({0, 1, 2} : Finset ℕ) := by decide
     simp -zetaDelta [_az,_ba,List.range_succ,hr,hinc,hle] <;> decide
   · change _w [1,2,4] [3,5,6] [3,5,6] [7] [7] _
     simp -zetaDelta only [_w,List.length_cons,List.length_nil]
     refine ⟨trivial, ?_, ?_, ?_, ?_, ?_⟩
     · intro idx _ft
       have hb : idx < 3 := by omega
       interval_cases idx
       · refine ⟨0, 1, by decide, by decide, ?_, by decide, by decide⟩
         rw [hinc]
         decide
       · refine ⟨0, 2, by decide, by decide, ?_, by decide, by decide⟩
         rw [hinc]
         decide
       · refine ⟨1, 2, by decide, by decide, ?_, by decide, by decide⟩
         rw [hinc]
         decide
     · intro b a hba ha hab
       have hb : b < 3 := by omega
       have ha' : a < 3 := by omega
       interval_cases b <;> interval_cases a <;>
         first
         | exact ⟨0, by decide, by decide, by decide⟩
         | exact ⟨1, by decide, by decide, by decide⟩
         | exact ⟨2, by decide, by decide, by decide⟩
         | omega
     · intro t ht
       have ht' : t = 7 := by simpa -zetaDelta using ht
       subst t
       refine ⟨0, 1, 2, by decide, by decide, by decide, ?_, ?_, ?_, by decide⟩
       all_goals
         rw [hinc]
         decide
     · intro td htd
       have htd' : td = 7 := by simpa -zetaDelta using htd
       subst td
       refine ⟨0, 1, 2, by decide, by decide, by decide, ?_, ?_, ?_, by decide⟩
       all_goals
         rw [hinc]
         decide
     · intro c b a hcb hba ha h₁ h₂ h₃
       have hc : c = 0 := by omega
       have hb : b = 1 := by omega
       have ha' : a = 2 := by omega
       subst c
       subst b
       subst a
       decide
 have _bD {α : Type} (a : α) (l : List α) (p : α → Bool) : _C (a :: l) p = (if p a then [0] else []) ++ (_C l p).map Nat.succ := by
  cases hp:p a <;>
   simp [_C,List.range_succ_eq_map,List.filter_cons,
    List.filter_map,Function.comp_def,Nat.succ_le_iff,hp]
 have _ai {α : Type} (l : List α) (p : α → Bool) : (_C l p).length = (l.filter p).length := by
  induction l with
  | nil => simp [_C]
  | cons a l ih =>
   cases hp:p a <;> simp [_bD,hp,ih]
 have _aL {α : Type} (l:List α) (p : α → Bool)
     (j:Nat) (hj:j < (_C l p).length) :
   (l.filter p)[j]'(by simpa only [← _ai l p] using hj) =
     l[(_C l p)[j]]'(by
       have hm:=List.getElem_mem hj
       exact List.mem_range.mp (List.mem_of_mem_filter hm)) := by
   induction l generalizing j with
   | nil =>
     simp [_C] at hj
   | cons a l ih =>
     cases hp:p a with
     | false =>
       have hj' : j < (_C l p).length := by
         simpa [_bD,hp] using hj
       have h:=ih j hj'
       simpa [_bD,hp] using h
     | true =>
       cases j with
       | zero =>
         simp [_bD,hp]
       | succ j =>
         have hj' : j < (_C l p).length := by
           simpa [_bD,hp] using hj
         have h:=ih j hj'
         simpa [_bD,hp] using h
 try clear _bD
 have _as {P:Type} [PartialOrder P]
     (_a:List P) (S:Set P) [DecidablePred (· ∈ S)]
     (hdown:∀ w ∈ S, ∀ z:P,z ≤ w → z ∈ S) :
   let keep := (List.range _a.length).filter
     (fun i => if hi:i < _a.length then decide (_a[i] ∈ S) else false)
   keep.Pairwise (· < ·) ∧
   (∀ w ∈ S, ∀ b,(_m _a w).testBit b=true → b ∈ keep) ∧
   (∀ w ∈ S,_cn (_m _a w) 0 keep 0 =
     _m (_a.filter (fun x => decide (x ∈ S))) w) := by
   let keep := _C _a (fun x => decide (x ∈ S))
   change keep.Pairwise (· < ·) ∧
     (∀ w ∈ S, ∀ b,(_m _a w).testBit b=true → b ∈ keep) ∧
     (∀ w ∈ S,_cn (_m _a w) 0 keep 0 =
       _m (_a.filter (fun x => decide (x ∈ S))) w)
   constructor
   · exact (List.pairwise_lt_range :
       (List.range _a.length).Pairwise (· < ·)).filter _
   constructor
   · intro w hw b hb
     have hex : ∃ hi : b < _a.length, _a[b] < w := by
       simpa -zetaDelta only [_y,decide_eq_true_eq] using hb
     obtain ⟨hi,hlt⟩:=hex
     have hs:_a[b] ∈ S:=hdown w hw _a[b] (le_of_lt hlt)
     simp -zetaDelta [keep,_C,List.mem_filter,List.mem_range,hi,hs]
   · intro w hw
     have _ba : keep.length = (_a.filter (fun x => decide (x ∈ S))).length := by
       exact _ai _a (fun x => decide (x ∈ S))
     apply Nat.eq_of_testBit_eq
     intro j
     rw [_cw]
     by_cases hj:j < keep.length
     · have hi : keep[j] < _a.length := by
         have hm:keep[j] ∈ keep:=List.getElem_mem hj
         exact List.mem_range.mp (List.mem_of_mem_filter hm)
       have hj' : j < (_a.filter (fun x => decide (x ∈ S))).length := by
         simpa -zetaDelta only [← _ba] using hj
       have heq : (_a.filter (fun x => decide (x ∈ S)))[j] = _a[keep[j]] := by
         exact _aL _a (fun x => decide (x ∈ S)) j hj
       rw [dif_pos hj,_y,_y]
       simp -zetaDelta [hi,hj',heq]
     · have hj' : ¬ j < (_a.filter (fun x => decide (x ∈ S))).length := by
         simpa -zetaDelta only [← _ba] using hj
       rw [dif_neg hj,_y]
       simp -zetaDelta [hj']
 try clear _cw
 have _K (P : Type) [PartialOrder P] [Fintype P] (hremap : ∀ (_a : List P) (S : Set P) [DecidablePred (· ∈ S)], (∀ w ∈ S, ∀ z : P, z ≤ w → z ∈ S) → ∃ keep : List ℕ, keep.Pairwise (· < ·) ∧ (∀ w ∈ S, ∀ b, (_m _a w).testBit b = true → b ∈ keep) ∧ (∀ w ∈ S, _cn (_m _a w) 0 keep 0 = _m (_a.filter (fun x => decide (x ∈ S))) w)) (_f : P → P → Prop) (_gh : ∀ x : P, ¬ _f x x) (_e1 : ∀ x y : P, x ≠ y → _f x y ∨ _f y x) (_ct : ∀ x y z : P, _f x y → _f y z → _f x z) (r t : ℕ) [DecidablePred (· ∈ _Y P (r - 1))] (hr : 1 ≤ r) : (_k P _f r t).filter (fun x => decide (x ∈ _Y P (r - 1))) = _k P _f (r - 1) t := by
   classical
   have hmask_irr (vs : List P) (x : P) : ¬ _E vs _f x x := by
     simp -zetaDelta [_E,_gh x]
   have hmask_tot (vs:List P) (x y:P) (hne:x ≠ y) :
       _E vs _f x y ∨ _E vs _f y x := by
     unfold _E
     rcases lt_trichotomy (_m vs x) (_m vs y) with h | h | h
     · exact Or.inl (Or.inl h)
     · rcases _e1 x y hne with hp | hp
       · exact Or.inl (Or.inr ⟨h,hp⟩)
       · exact Or.inr (Or.inr ⟨h.symm,hp⟩)
     · exact Or.inr (Or.inl h)
   have hmask_trans (vs:List P) (x y z:P)
       (hxy:_E vs _f x y) (hyz:_E vs _f y z) :
       _E vs _f x z := by
     unfold _E at hxy hyz ⊢
     rcases hxy with hxy | ⟨hxy,hpxy⟩
     · rcases hyz with hyz | ⟨hyz,hpyz⟩
       · exact Or.inl (Nat.lt_trans hxy hyz)
       · left
         omega
     · rcases hyz with hyz | ⟨hyz,hpyz⟩
       · left
         omega
       · exact Or.inr ⟨hxy.trans hyz,_ct x y z hpxy hpyz⟩
   induction t with
   | zero =>
     rw [show _k P _f r 0 = _aj _f (_c P 0) by rfl,
       show _k P _f (r - 1) 0 = _aj _f (_c P 0) by rfl]
     apply List.filter_eq_self.mpr
     intro x hx
     apply decide_eq_true
     apply _X P (r - 1)
     exact ⟨0,Nat.zero_le _,(_Q _f (_c P 0) x).mp hx⟩
   | succ t ih =>
     have _eT (r' : ℕ) :
         _k P _f r' (t+1) =
           _k P _f r' t ++
             _aj (_E (_k P _f r' t) _f)
               (_c P (t + 1) ∩ _Y P r') := by
       simp -zetaDelta only [_aZ,_cL,_cM]
     obtain ⟨keep,_f1,hsupp,_gE⟩ :=
       hremap (_k P _f r t) (_Y P (r - 1))
         (_aK P (r - 1))
     have hconvert (x:P) (hx:x ∈ _Y P (r - 1))
         (y:P) (hy:y ∈ _Y P (r - 1))
         (hxy:_E (_k P _f r t) _f x y) :
         _E (_k P _f (r - 1) t) _f x y := by
       have hxrem:=_gE x hx
       have hyrem:=_gE y hy
       rw [ih] at hxrem hyrem
       unfold _E at hxy ⊢
       rcases hxy with hlt | ⟨heq,hp⟩
       · left
         have hh :=
           (_fz keep _f1 _ _ (hsupp x hx) (hsupp y hy)).2 hlt
         simpa -zetaDelta only [hxrem,hyrem] using hh
       · right
         refine ⟨?_,hp⟩
         have hh:=(_eF keep _ _ (hsupp x hx) (hsupp y hy)).2 heq
         simpa -zetaDelta only [hxrem,hyrem] using hh
     have hrestrict:∀ l:List P,
         l.Pairwise (_E (_k P _f r t) _f) →
         (l.filter (fun x => decide (x ∈ _Y P (r - 1)))).Pairwise
           (_E (_k P _f (r - 1) t) _f) := by
       intro l
       induction l with
       | nil =>
         intro _
         simp -zetaDelta
       | cons a l ihl =>
         intro hp
         have hphead:=(List.pairwise_cons.mp hp).1
         have hptail:=(List.pairwise_cons.mp hp).2
         by_cases ha:a ∈ _Y P (r - 1)
         · simp -zetaDelta only [List.filter_cons,decide_eq_true_eq,if_pos ha]
           apply List.pairwise_cons.mpr
           constructor
           · intro b hb
             have hb' := List.mem_filter.mp hb
             exact hconvert a ha b (of_decide_eq_true hb'.2) (hphead b hb'.1)
           · exact ihl hptail
         · simp -zetaDelta only [List.filter_cons,decide_eq_true_eq,if_neg ha]
           exact ihl hptail
     rw [_eT r,_eT (r - 1),List.filter_append,ih]
     congr 1
     apply _fA
     · intro x hx
       exact hmask_irr _ x
     · intro x hx y hy hne
       exact hmask_tot _ x y hne
     · intro x hx y hy z hz hxy hyz
       exact hmask_trans _ x y z hxy hyz
     · exact (_aB
         (_E (_k P _f r t) _f)
         (_c P (t+1) ∩ _Y P r)).filter _
     · intro x
       simp -zetaDelta only [List.mem_filter,_Q,decide_eq_true_eq,
         Set.mem_inter_iff]
       constructor
       · rintro ⟨⟨hl,hh⟩,hs⟩
         exact ⟨hl,hs⟩
       · rintro ⟨hl,hs⟩
         exact ⟨⟨hl, _fZ P (by omega : r - 1 ≤ r) hs⟩, hs⟩
     · apply hrestrict
       apply _au
       · intro x hx y hy hne
         exact hmask_tot _ x y hne
       · intro x hx y hy z hz hxy hyz
         exact hmask_trans _ x y z hxy hyz
 try clear _fZ _eF _fz _fA
 have _am (P : Type) [PartialOrder P] [Fintype P] (_f : P → P → Prop) (r s t : ℕ) (hst : s ≤ t) : ∃ suf : List P, _k P _f r t = _k P _f r s ++ suf ∧ ∀ a ∈ _k P _f r s, ∀ b ∈ suf, ¬ b ≤ a := by
  induction t,hst using Nat.le_induction with
  | base =>
    exact ⟨[], by simp -zetaDelta, by simp -zetaDelta⟩
  | succ t hst ih =>
    rcases ih with ⟨suf,heq,horder⟩
    let next := _aj (_E (_k P _f r t) _f)
     (_c P (t+1) ∩ _Y P r)
    have _eT:_k P _f r (t+1) =
      _k P _f r t ++ next:=rfl
    refine ⟨suf ++ next, ?_, ?_⟩
    ·rw [_eT,heq,List.append_assoc]
    ·intro a ha b hb
     rcases List.mem_append.mp hb with hb | hb
     ·exact horder a ha b hb
     ·have hblayer:b ∈ _c P (t+1) :=
       ((_Q _ _ b).mp hb).1
      have haB:a ∈ _bo P s :=
       ((_aO P _f r s a).mp ha).1
      rcases haB with ⟨q,hq,haq⟩
      intro hba
      rcases lt_or_eq_of_le hba with hlt | heqa
      ·have _fu:=@_bp P _ _ (t+1) q _ _ hblayer haq hlt
       omega
      ·subst b
       exact Set.disjoint_left.mp
        (_aJ P (by omega : t + 1 ≠ q)) hblayer haq
 have _W (P : Type) [PartialOrder P] [Fintype P] (_f : P → P → Prop) (r t : ℕ) (ht : Fintype.card P ≤ t) : _k P _f r t = _h P _f r := by
  induction t,ht using Nat.le_induction with
  | base =>
    rfl
  | succ t ht ih =>
    have _el : _c P (t + 1) = ∅ := by
     ext x
     constructor
     ·intro hx
      obtain ⟨q,hq,hxq⟩:=_R P x
      exact False.elim (Set.disjoint_left.mp
       (_aJ P (by omega : t + 1 ≠ q)) hx hxq)
     ·intro hx
      exact False.elim (by simpa -zetaDelta using hx)
    have hnil :
      _aj (_E (_k P _f r t) _f)
       (_c P (t + 1) ∩ _Y P r) = [] := by
     apply List.length_eq_zero_iff.mp
     rw [_ag,_el]
     simp -zetaDelta
    have _eT:_k P _f r (t+1) =
      _k P _f r t ++
       _aj (_E (_k P _f r t) _f)
        (_c P (t+1) ∩ _Y P r):=rfl
    rw [_eT,hnil,List.append_nil,ih]
 have _aM (P : Type) [PartialOrder P] [Fintype P] (_f : P → P → Prop) (r s : ℕ) (hs : s ≤ r) : (_k P _f r s).length = (_bo P s).ncard := by
  classical
  have hfin :
    (_k P _f r s).toFinset =
     (_aj _f (_bo P s)).toFinset := by
   ext x
   simp -zetaDelta only [List.mem_toFinset]
   rw [_aO,_Q]
   constructor
   ·exact fun h => h.1
   ·intro hx
    refine ⟨hx,_X P r ?_⟩
    rcases hx with ⟨q,hq,hxq⟩
    exact ⟨q,le_trans hq hs,hxq⟩
  have hc:=congrArg Finset.card hfin
  simpa -zetaDelta only [
   List.toFinset_card_of_nodup (_a3 P _f r s),
   List.toFinset_card_of_nodup (_aB _f (_bo P s)),
   _ag] using hc
 have _bt (P:Type) [PartialOrder P] [Fintype P]
   (lk r:ℕ) (_f:P → P → Prop)
   (hlk:_d5 lk P)
   (_g6:∃ suf,_h P _f r=_aj _f (_c P 0) ++ suf)
   (hm0:(Nat.beq lk 3 || Nat.beq lk 4 || Nat.beq lk 5)=true) :
  let _a := _h P _f r
  let incL := _aa _a
  _fY lk (_b incL 0) (_b incL 1) = true := by
  classical
  have _hh : lk = 3 ∨ lk = 4 ∨ lk = 5 := by
   simp -zetaDelta only [Bool.or_eq_true,Nat.beq_eq] at hm0
   omega
  have _ez : (_c P 0).ncard = 2 := by
   rcases _hh with h | h | h <;> subst lk <;> simp -zetaDelta [_d5] at hlk
   all_goals simpa -zetaDelta only [_ad] using hlk.1
  have _ba : (_aj _f (_c P 0)).length = 2 := by
   rw [_ag,_ez]
  obtain ⟨x0,x1,hl0⟩ :
    ∃ x0 x1, _aj _f (_c P 0) = [x0, x1] := by
   generalize heq:_aj _f (_c P 0)=xs at _ba ⊢
   cases xs with
   | nil => simp -zetaDelta at _ba
   | cons a xs =>
    cases xs with
    | nil => simp -zetaDelta at _ba
    | cons b xs =>
     cases xs with
     | nil => exact ⟨a,b,rfl⟩
     | cons c xs =>
      simp -zetaDelta only [List.length_cons] at _ba
      omega
  have hx0 : x0 ∈ _c P 0 := by
   apply (_Q _f (_c P 0) x0).1
   rw [hl0]
   simp -zetaDelta
  have hx1 : x1 ∈ _c P 0 := by
   apply (_Q _f (_c P 0) x1).1
   rw [hl0]
   simp -zetaDelta
  have _gR : ∀ x ∈ _c P 0, x = x0 ∨ x = x1 := by
   intro x hx
   have hx' := (_Q _f (_c P 0) x).2 hx
   rw [hl0] at hx'
   simpa -zetaDelta using hx'
  have hx0B:x0 ∈ _bo P r:=⟨0,Nat.zero_le r,hx0⟩
  have hx1B:x1 ∈ _bo P r:=⟨0,Nat.zero_le r,hx1⟩
  obtain ⟨suf,_e9⟩:=_g6
  rw [hl0] at _e9
  have h0 : 0 < (_h P _f r).length := by
   rw [_e9]
   simp -zetaDelta
  have h1 : 1 < (_h P _f r).length := by
   rw [_e9]
   simp -zetaDelta
  have h0val : (_h P _f r)[0]'h0 = x0 := by
   simp -zetaDelta [_e9]
  have h1val : (_h P _f r)[1]'h1 = x1 := by
   simp -zetaDelta [_e9]
  have hinc0 :
    _b (_aa (_h P _f r)) 0 =
     ({z : P | ¬ x0 ≤ z ∧ ¬ z ≤ x0} : Set P).ncard := by
   rw [_t _ (_A P _f r) h0,
    h0val]
   simpa -zetaDelta only [_l] using _cN P r hx0B
  have hinc1 :
    _b (_aa (_h P _f r)) 1 =
     ({z : P | ¬ x1 ≤ z ∧ ¬ z ≤ x1} : Set P).ncard := by
   rw [_t _ (_A P _f r) h1,
    h1val]
   simpa -zetaDelta only [_l] using _cN P r hx1B
  have hx0M : ∀ z : P, ¬ z < x0 := by
   simpa -zetaDelta only [_ad,Set.mem_setOf_eq] using hx0
  have hx1M : ∀ z : P, ¬ z < x1 := by
   simpa -zetaDelta only [_ad,Set.mem_setOf_eq] using hx1
  change _fY lk
   (_b (_aa (_h P _f r)) 0)
   (_b (_aa (_h P _f r)) 1)=true
  rw [hinc0,hinc1]
  rcases _hh with h | h | h
  ·subst lk
   simp -zetaDelta [_d5] at hlk
   rcases hlk with ⟨_,_,_,_cl⟩
   have hb0:=_cl x0 hx0M
   have hb1:=_cl x1 hx1M
   simp -zetaDelta [_fY,Nat.ble_eq,hb0,hb1]
  ·subst lk
   simp -zetaDelta [_d5] at hlk
   rcases hlk with ⟨_,_,_,_cl,hwit⟩
   have hb0:=_cl x0 hx0M
   have hb1:=_cl x1 hx1M
   have hor :
     4≤({z:P | ¬ x0 ≤ z ∧ ¬ z ≤ x0}:Set P).ncard ∨
     4 ≤ ({z : P | ¬ x1 ≤ z ∧ ¬ z ≤ x1} : Set P).ncard := by
    rcases hwit with ⟨x,hx,hx4⟩
    have hx' : x ∈ _c P 0 := by
     simpa -zetaDelta only [_ad,Set.mem_setOf_eq] using hx
    rcases _gR x hx' with h | h
    ·left
     simpa -zetaDelta only [h] using hx4
    ·right
     simpa -zetaDelta only [h] using hx4
   simp -zetaDelta [_fY,Nat.ble_eq,hb0,hb1,hor]
  ·subst lk
   simp -zetaDelta [_d5] at hlk
   rcases hlk with ⟨_,_,_,hwit⟩
   have hor :
     5≤({z:P | ¬ x0 ≤ z ∧ ¬ z ≤ x0}:Set P).ncard ∨
     5 ≤ ({z : P | ¬ x1 ≤ z ∧ ¬ z ≤ x1} : Set P).ncard := by
    rcases hwit with ⟨x,hx,hx5⟩
    have hx' : x ∈ _c P 0 := by
     simpa -zetaDelta only [_ad,Set.mem_setOf_eq] using hx
    rcases _gR x hx' with h | h
    ·left
     simpa -zetaDelta only [h] using hx5
    ·right
     simpa -zetaDelta only [h] using hx5
   simp -zetaDelta [_fY,Nat.ble_eq,hor]
 try clear _cN
 have _bN (P:Type) [PartialOrder P] [Fintype P]
     (_eZ:¬ (∃ x y:P,x ≠ y∧(∀ k:P,k < x ↔ k < y) ∧
       ∀ p ∈ [(x,y),(y,x)], ∀ a b:P,p.1 < a → ¬ p.2 < a → p.1 < b → ¬ p.2 < b →
         a < b∨a=b∨b < a))
     (_f:P → P → Prop) (r _j:ℕ)
     (_bY:_j≤(_h P _f r).length)
     (hbMem:∀ i (hi:i < _j),(_h P _f r)[i]'(Nat.lt_of_lt_of_le hi _bY) ∈ _bo P r) :
   let _a := _h P _f r
   let below := _d _a
   let outL := _n _a
   let n := below.length
   let full := (Nat.shiftLeft 1 n) - 1
   let _av := (_s n 0).map fun i => Nat.xor (_b below i) (Nat.shiftLeft 1 i)
   ((_s _j 0).any fun x =>
     (_s (_j - (x+1)) (x+1)).any fun y =>
       Nat.beq (_b _av x) (_b _av y) &&
       _be below (Nat.land (_b outL x) (Nat.xor full (_b outL y))) &&
       _be below (Nat.land (_b outL y) (Nat.xor full (_b outL x)))) = false := by
   try clear _bq _gm _aA _G _F _I _V _eI _fd _cj _eV _b6 _b7 _cf _cg _cu _cv _af _aZ _df _dg _dp _dq _cT _cU _cR _cS _cL _cM _cA _cB _cX _cY _aU _c4 _c5 _at _p _q _r _c2 _c3 _az _cF _cG _b2 _b8 _b9 _cd _ce _cP _cQ _bx _bG _bH _bI _bJ _bs _a8 _ch _ci _ay _di _dj _c9 _da _co _cp _cZ _c0 _c1 _b3 _b4 _b5 _bj _dn _do _c7 _c8 _cH _cI _cJ _cK _bm _a1 _o _u _aD _bb _W _K _am _B _dm _bz _R _ap _bL _bM _aG _ab _aI _v _t _cb _M _D _bg _aX _bd _H _aJ _al _bU _aT _ad _bf _aM _aS _ac _ao _ag _bE _bR _aN _bp _L _dd _bF _aP _aQ _aR _aO _by _Q _a4 _db _aH _a5 _a3 _aB _ak _J _au _a0 _bt _aL _ai _as _bA _aq _U _y _aW
   classical
   let _a := _h P _f r
   let below := _d _a
   let outL := _n _a
   let n := below.length
   let full := (Nat.shiftLeft 1 n) - 1
   let _av := (_s n 0).map fun i =>
     Nat.xor (_b below i) (Nat.shiftLeft 1 i)
   have hn : n = _a.length := by
     simp -zetaDelta [n,below,_g]
   have _ah:_a.Nodup:=_A P _f r
   have hne (i j:Nat) (hi:i < _a.length) (hj:j < _a.length)
       (hij : i ≠ j) : _a[i] ≠ _a[j] := by
     intro h
     apply hij
     exact (_ah.getElem_inj_iff).mp h
   have _gQ (m : Nat) : (∑ i ∈ Finset.range m, 2 ^ i) = 2 ^ m - 1 := by
     induction m with
     | zero => simp -zetaDelta
     | succ m ih =>
       rw [Finset.sum_range_succ,ih,pow_succ]
       have hp : 0 < 2 ^ m := pow_pos (by omega) _
       omega
   have _d7 (k : Nat) : full.testBit k = decide (k < n) := by
     have hs:=_z35 n (fun _ => True) k
     simp -zetaDelta only [Finset.filter_true,and_true] at hs
     rw [_gQ n] at hs
     simpa -zetaDelta [full,Nat.shiftLeft_eq] using hs
   have hlt (i k:Nat) (hi:i < _a.length) :
       (_b _av i).testBit k =
         decide (∃ hk : k < _a.length, _a[k] < _a[i]) := by
     have hi' : i < (_s n 0).length := by
       simpa -zetaDelta [_O,hn] using hi
     have hg:_b _av i =
         Nat.xor (_b below i) (Nat.shiftLeft 1 i) := by
       dsimp [_av]
       rw [_bi _ _ i hi']
       rw [_T]
       simp -zetaDelta
     rw [hg]
     change ((_b below i) ^^^ (1 <<< i)).testBit k=_
     rw [Nat.testBit_xor,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]
     rw [show (_b below i).testBit k =
         decide (∃ hk : k < _a.length, _a[k] ≤ _a[i]) by
       exact _e _a hi k]
     by_cases hk:k < _a.length
     · by_cases hki:k=i
       · subst k
         simp -zetaDelta [hi]
       · have hv:_a[k] ≠ _a[i]:=hne k i hk hi hki
         have horder : _a[k] ≤ _a[i] ↔ _a[k] < _a[i] := by
           constructor
           · intro h
             exact lt_of_le_of_ne h hv
           · exact le_of_lt
         simp -zetaDelta [hk,hi,hki,Ne.symm hki,horder]
     · have hki : k ≠ i := by omega
       simp -zetaDelta [hk,hki,Ne.symm hki]
   have _fu (a:P) (ha:a ∈ _Y P r) :
       ∃ i, ∃ hi : i < _a.length, _a[i] = a := by
     have hm:a ∈ _a:=(_l P _f r a).2 ha
     exact List.mem_iff_getElem.mp hm
   have _e7 (i j:Nat) (hi:i < _a.length) (hj:j < _a.length)
       (hc:_be below
         (Nat.land (_b outL i) (Nat.xor full (_b outL j)))=true) :
       ∀ a ∈ _Y P r, ∀ b ∈ _Y P r,
         _a[i] < a → ¬ _a[j] < a →
         _a[i] < b → ¬ _a[j] < b → a ≤ b ∨ b ≤ a := by
     intro a ha b hb hia hja hib hjb
     obtain ⟨ia,hia',rfl⟩:=_fu a ha
     obtain ⟨ib,hib',rfl⟩:=_fu b hb
     by_cases hab:ia=ib
     · subst ib
       exact Or.inl (le_refl _)
     · have hbitA :
           (Nat.land (_b outL i) (Nat.xor full (_b outL j))).testBit ia = true := by
         change ((_b outL i) &&& (full ^^^ _b outL j)).testBit ia=true
         rw [Nat.testBit_and,Nat.testBit_xor,_d7]
         rw [show (_b outL i).testBit ia =
             decide (∃ h : ia < _a.length, _a[i] < _a[ia]) by
           exact _i _a hi ia]
         rw [show (_b outL j).testBit ia =
             decide (∃ h : ia < _a.length, _a[j] < _a[ia]) by
           exact _i _a hj ia]
         simp -zetaDelta [hn,hia',hia,hja]
       have hbitB :
           (Nat.land (_b outL i) (Nat.xor full (_b outL j))).testBit ib = true := by
         change ((_b outL i) &&& (full ^^^ _b outL j)).testBit ib=true
         rw [Nat.testBit_and,Nat.testBit_xor,_d7]
         rw [show (_b outL i).testBit ib =
             decide (∃ h : ib < _a.length, _a[i] < _a[ib]) by
           exact _i _a hi ib]
         rw [show (_b outL j).testBit ib =
             decide (∃ h : ib < _a.length, _a[j] < _a[ib]) by
           exact _i _a hj ib]
         simp -zetaDelta [hn,hib',hib,hjb]
       have _f0:=(_Z below
         (Nat.land (_b outL i) (Nat.xor full (_b outL j)))).1 hc
         ia (by simpa -zetaDelta [below, _g] using hia')
         ib (by simpa -zetaDelta [below, _g] using hib')
         hbitA hbitB hab
       rw [show (_b below ib).testBit ia =
           decide (∃ h : ia < _a.length, _a[ia] ≤ _a[ib]) by
         exact _e _a hib' ia] at _f0
       rw [show (_b below ia).testBit ib =
           decide (∃ h : ib < _a.length, _a[ib] ≤ _a[ia]) by
         exact _e _a hia' ib] at _f0
       simpa -zetaDelta [hia',hib'] using _f0
   let bad := (_s _j 0).any fun x =>
     (_s (_j - (x+1)) (x+1)).any fun y =>
       Nat.beq (_b _av x) (_b _av y) &&
       _be below (Nat.land (_b outL x) (Nat.xor full (_b outL y))) &&
       _be below (Nat.land (_b outL y) (Nat.xor full (_b outL x)))
   change bad=false
   cases hbad:bad with
   | false => rfl
   | true =>
     dsimp [bad] at hbad
     simp -zetaDelta only [List.any_eq_true] at hbad
     obtain ⟨x,hx,y,hy,hall⟩:=hbad
     have hxlt : x < _j := by
       have:=(_P _j 0 x).1 hx
       omega
     have hyinfo:=(_P (_j - (x+1)) (x+1) y).1 hy
     have hxy : x < y := by omega
     have hylt : y < _j := by omega
     have hxv:x < _a.length:=Nat.lt_of_lt_of_le hxlt _bY
     have hyv:y < _a.length:=Nat.lt_of_lt_of_le hylt _bY
     simp -zetaDelta only [Bool.and_eq_true,Nat.beq_eq] at hall
     have heq : _b _av x = _b _av y := by tauto
     have hc1:_be below
         (Nat.land (_b outL x) (Nat.xor full (_b outL y))) = true := by
       tauto
     have hc2:_be below
         (Nat.land (_b outL y) (Nat.xor full (_b outL x))) = true := by
       tauto
     have hpred : ∀ k ∈ _Y P r, k < _a[x] ↔ k < _a[y] := by
       intro k hk
       obtain ⟨i,hi,rfl⟩:=_fu k hk
       have ht:=congrArg (fun m:Nat => m.testBit i) heq
       rw [hlt x i hxv,hlt y i hyv] at ht
       simpa -zetaDelta [hi] using ht
     exact False.elim (_z27 P _eZ (_Y P r) (_bo P r)
       (_X P r) (_aK P r)
       (_S P r)
       (hbMem x hxlt) (hbMem y hylt)
       (hne x y hxv hyv (by omega))
       hpred (_e7 x y hxv hyv hc1) (_e7 y x hyv hxv hc2))
 have _bO (P:Type) [PartialOrder P] [Fintype P]
     (_d8:∀ u:P,({z:P | ¬ u ≤ z ∧ ¬ z ≤ u}:Set P).ncard≤6)
     (_gt:¬ (∃ x y:P,x ≠ y∧(∀ k:P,x < k ↔ y < k) ∧
       ∀ p ∈ [(x,y),(y,x)], ∀ a b:P,a < p.1 → ¬ a < p.2 → b < p.1 → ¬ b < p.2 →
         b < a∨a=b∨a < b))
     (_f:P → P → Prop) (r:ℕ) :
   let _a := _h P _f r
   let below := _d _a
   let outL := _n _a
   let incL := _aa _a
   let n := below.length
   let full := (Nat.shiftLeft 1 n) - 1
   let _av := (_s n 0).map fun i => Nat.xor (_b below i) (Nat.shiftLeft 1 i)
   ((_s n 0).any fun x =>
     Nat.beq (_b incL x) 6 &&
     (_s (n - (x+1)) (x+1)).any fun y =>
       Nat.beq (_b incL y) 6 &&
       Nat.beq (_b outL x) (_b outL y) &&
       _be below (Nat.land (_b _av x) (Nat.xor full (_b _av y))) &&
       _be below (Nat.land (_b _av y) (Nat.xor full (_b _av x)))) = false := by
   classical
   let _a := _h P _f r
   let below := _d _a
   let outL := _n _a
   let incL := _aa _a
   let n := _a.length
   let full := Nat.shiftLeft 1 n - 1
   let _av := (_s n 0).map fun i =>
     Nat.xor (_b below i) (Nat.shiftLeft 1 i)
   have _ba:below.length=n:=_g _a
   change ((_s below.length 0).any fun x =>
     Nat.beq (_b incL x) 6 &&
     (_s (below.length - (x+1)) (x+1)).any fun y =>
       Nat.beq (_b incL y) 6 &&
       Nat.beq (_b outL x) (_b outL y) &&
       _be below (Nat.land (_b ((_s below.length 0).map
         (fun i => Nat.xor (_b below i) (Nat.shiftLeft 1 i))) x)
         (Nat.xor (Nat.shiftLeft 1 below.length - 1)
           (_b ((_s below.length 0).map
             (fun i => Nat.xor (_b below i) (Nat.shiftLeft 1 i))) y))) &&
       _be below (Nat.land (_b ((_s below.length 0).map
         (fun i => Nat.xor (_b below i) (Nat.shiftLeft 1 i))) y)
         (Nat.xor (Nat.shiftLeft 1 below.length - 1)
           (_b ((_s below.length 0).map
             (fun i => Nat.xor (_b below i) (Nat.shiftLeft 1 i))) x))))=false
   rw [_ba]
   change ((_s n 0).any fun x =>
     Nat.beq (_b incL x) 6 &&
     (_s (n - (x+1)) (x+1)).any fun y =>
       Nat.beq (_b incL y) 6 &&
       Nat.beq (_b outL x) (_b outL y) &&
       _be below (Nat.land (_b _av x) (Nat.xor full (_b _av y))) &&
       _be below (Nat.land (_b _av y) (Nat.xor full (_b _av x))))=false
   have _ah:_a.Nodup:=_A P _f r
   have hltbit (i k:ℕ) (hi:i < n) (hk:k < n) :
       (_b _av i).testBit k = decide (_a[k] < _a[i]) := by
     have hget:_b _av i =
         Nat.xor (_b below i) (Nat.shiftLeft 1 i) := by
       dsimp [_av]
       rw [_bi _ _ _ (by simpa -zetaDelta [_O] using hi)]
       rw [_T]
       simp -zetaDelta
     rw [hget]
     change ((_b below i) ^^^ (1 <<< i)).testBit k=_
     rw [Nat.testBit_xor,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]
     rw [show (_b below i).testBit k =
         decide (_a[k] ≤ _a[i]) by
       simpa -zetaDelta [below,n,hk] using _e _a hi k]
     by_cases hki:k=i
     · subst k
       simp -zetaDelta
     · have hne : _a[k] ≠ _a[i] := by
         intro heq
         have : k = i := by
           simpa -zetaDelta [_ah.getElem_inj_iff] using heq
         exact hki this
       simp -zetaDelta [hki,Ne.symm hki,hne,lt_iff_le_and_ne]
   have _d7 (k : ℕ) (hk : k < n) : full.testBit k = true := by
     simp -zetaDelta [full,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hk]
   have houtbit (i k:ℕ) (hi:i < n) (hk:k < n) :
       (_b outL i).testBit k = decide (_a[i] < _a[k]) := by
     simpa -zetaDelta [outL,n,hk] using _i _a hi k
   have hbelowbit (i k:ℕ) (hi:i < n) (hk:k < n) :
       (_b below i).testBit k = decide (_a[k] ≤ _a[i]) := by
     simpa -zetaDelta [below,n,hk] using _e _a hi k
   have _e7 (u v:ℕ) (hu:u < n) (hv:v < n)
       (hc:_be below
         (Nat.land (_b _av u) (Nat.xor full (_b _av v)))=true) :
       ∀ a ∈ _Y P r, ∀ b ∈ _Y P r,
         a < _a[u] → ¬ a < _a[v] →
         b < _a[u] → ¬ b < _a[v] → a ≤ b ∨ b ≤ a := by
     intro a ha b hb hau hav hbu hbv
     have ha' : a ∈ _a:=(_l P _f r a).2 ha
     have hb' : b ∈ _a:=(_l P _f r b).2 hb
     obtain ⟨i,hi,hia⟩:=List.mem_iff_getElem.mp ha'
     obtain ⟨j,hj,hjb⟩:=List.mem_iff_getElem.mp hb'
     have hi' : i < n:=hi
     have hj' : j < n:=hj
     have hmi : (Nat.land (_b _av u) (Nat.xor full (_b _av v))).testBit i = true := by
       change ((_b _av u) &&& (full ^^^ _b _av v)).testBit i=true
       rw [Nat.testBit_and,Nat.testBit_xor,hltbit u i hu hi',
         hltbit v i hv hi',_d7 i hi']
       simp -zetaDelta [hia,hau,hav]
     have hmj : (Nat.land (_b _av u) (Nat.xor full (_b _av v))).testBit j = true := by
       change ((_b _av u) &&& (full ^^^ _b _av v)).testBit j=true
       rw [Nat.testBit_and,Nat.testBit_xor,hltbit u j hu hj',
         hltbit v j hv hj',_d7 j hj']
       simp -zetaDelta [hjb,hbu,hbv]
     by_cases hij:i=j
     · subst j
       exact Or.inl (le_of_eq (hia.symm.trans hjb))
     · have hc' := (_Z below _).1 hc i (by simpa -zetaDelta [_ba] using hi')
         j (by simpa -zetaDelta [_ba] using hj') hmi hmj hij
       rcases hc' with hc' | hc'
       · left
         rw [hbelowbit j i hj' hi'] at hc'
         simpa -zetaDelta [hia,hjb] using of_decide_eq_true hc'
       · right
         rw [hbelowbit i j hi' hj'] at hc'
         simpa -zetaDelta [hia,hjb] using of_decide_eq_true hc'
   cases hbad:(_s n 0).any (fun x =>
     Nat.beq (_b incL x) 6 &&
     (_s (n - (x+1)) (x+1)).any (fun y =>
       Nat.beq (_b incL y) 6 &&
       Nat.beq (_b outL x) (_b outL y) &&
       _be below (Nat.land (_b _av x) (Nat.xor full (_b _av y))) &&
       _be below (Nat.land (_b _av y) (Nat.xor full (_b _av x))))) with
   | false => rfl
   | true =>
     obtain ⟨x,_eX,hx⟩:=List.any_eq_true.mp hbad
     have hxlt : x < n := by
       have:=(_P n 0 x).1 _eX
       omega
     simp -zetaDelta only [Bool.and_eq_true] at hx
     obtain ⟨hxinc,hyany⟩:=hx
     obtain ⟨y,hymem,hy⟩:=List.any_eq_true.mp hyany
     have hyrange:=(_P (n - (x+1)) (x+1) y).1 hymem
     have hxy : x < y := by omega
     have hylt : y < n := by omega
     simp -zetaDelta only [Bool.and_eq_true,and_assoc] at hy
     obtain ⟨hyinc,_fO,hc1,hc2⟩:=hy
     have hxH:_a[x] ∈ _Y P r :=
       (_l P _f r _).1 (List.getElem_mem hxlt)
     have hyH:_a[y] ∈ _Y P r :=
       (_l P _f r _).1 (List.getElem_mem hylt)
     have hne : _a[x] ≠ _a[y] := by
       intro heq
       have : x = y := by
         simpa -zetaDelta [_ah.getElem_inj_iff] using heq
       omega
     have _cm : ∀ z : P, z ∈ _a ↔ z ∈ _Y P r := by
       intro z
       exact _l P _f r z
     have hxinc' :
         ({z : P | z ∈ _Y P r ∧ ¬ _a[x] ≤ z ∧ ¬ z ≤ _a[x]} : Set P).ncard = 6 := by
       have h:=_t _a _ah hxlt
       have heq:=Nat.eq_of_beq_eq_true hxinc
       rw [show _b incL x=_ from h] at heq
       simpa -zetaDelta only [_cm] using heq
     have hyinc' :
         ({z : P | z ∈ _Y P r ∧ ¬ _a[y] ≤ z ∧ ¬ z ≤ _a[y]} : Set P).ncard = 6 := by
       have h:=_t _a _ah hylt
       have heq:=Nat.eq_of_beq_eq_true hyinc
       rw [show _b incL y=_ from h] at heq
       simpa -zetaDelta only [_cm] using heq
     have hout' : _b outL x=_b outL y:=Nat.eq_of_beq_eq_true _fO
     have houtH : ∀ k ∈ _Y P r, _a[x] < k ↔ _a[y] < k := by
       intro k hk
       have hk' : k ∈ _a:=(_l P _f r k).2 hk
       obtain ⟨i,hi,hik⟩:=List.mem_iff_getElem.mp hk'
       have hi' : i < n:=hi
       have hb:=congrArg (fun m:ℕ => m.testBit i) hout'
       rw [houtbit x i hxlt hi',houtbit y i hylt hi'] at hb
       simpa -zetaDelta [hik] using hb
     exact False.elim (_z28 P _d8 _gt (_Y P r)
       (_aK P r) hxH hyH hne hxinc' hyinc' houtH
       (_e7 x y hxlt hylt hc1) (_e7 y x hylt hxlt hc2))
 have _bP (P:Type) [PartialOrder P] [Fintype P]
   (_e6:¬ ∃ L:Set P,L.Nonempty∧(∃ y,y ∉ L) ∧
    ∀ x ∈ L, ∀ y ∉ L,x < y)
   (_f:P → P → Prop) (r _j:ℕ)
   (_em:(_h P _f r).length≤16)
   (_bY:_j≤(_h P _f r).length)
   (hbMem:∀ i (hi:i < _j),
    (_h P _f r)[i]'(Nat.lt_of_lt_of_le hi _bY) ∈ _bo P r) :
  let _a := _h P _f r
  let below := _d _a
  let n := below.length
  let _eR := (Nat.shiftLeft 1 _j) - 1
  let _av := (_s n 0).map fun i =>
   Nat.xor (_b below i) (Nat.shiftLeft 1 i)
  ((_s _eR 1).any fun sm =>
   Nat.ble (_bZ sm+1) n &&
   (_s n 0).all fun w =>
    if Nat.beq (Nat.land (Nat.shiftRight sm w) 1) 1 then true
    else Nat.beq (Nat.land (_b _av w) sm) sm) = false := by
  classical
  let _a := _h P _f r
  let below := _d _a
  let n := below.length
  let _eR := (Nat.shiftLeft 1 _j) - 1
  let _av := (_s n 0).map fun i =>
   Nat.xor (_b below i) (Nat.shiftLeft 1 i)
  have hn:n=_a.length:=_g _a
  have hn16 : n ≤ 16 := by simpa -zetaDelta [hn, _a] using _em
  have hbn : _j ≤ n := by simpa -zetaDelta [hn, _a] using _bY
  have _ah:_a.Nodup:=_A P _f r
  have _fu:∀ (l:List P),l.Nodup →
    ∀ (i j:Nat) (hi:i < l.length) (hj:j < l.length),
     l[i] = l[j] → i = j := by
   intro l hl
   induction l with
   | nil =>
    intro i j hi
    simp -zetaDelta at hi
   | cons a l ih =>
    have hnot:a ∉ l:=(List.nodup_cons.mp hl).1
    have _eY:l.Nodup:=(List.nodup_cons.mp hl).2
    intro i j hi hj heq
    cases i with
    | zero =>
     cases j with
     | zero => rfl
     | succ j =>
      have hjl : j < l.length := by simp -zetaDelta at hj; omega
      change a=l[j]'hjl at heq
      have hm:l[j]'hjl ∈ l:=List.getElem_mem hjl
      exact False.elim (hnot (heq.symm ▸ hm))
    | succ i =>
     cases j with
     | zero =>
      have hil : i < l.length := by simp -zetaDelta at hi; omega
      change l[i]'hil=a at heq
      have hm:l[i]'hil ∈ l:=List.getElem_mem hil
      exact False.elim (hnot (heq ▸ hm))
     | succ j =>
      have hil : i < l.length := by simp -zetaDelta at hi; omega
      have hjl : j < l.length := by simp -zetaDelta at hj; omega
      change l[i]'hil=l[j]'hjl at heq
      have hij:=ih _eY i j hil hjl heq
      exact congrArg Nat.succ hij
  have hinj:∀ (i j:Fin _a.length),
    _a.get i = _a.get j → i = j := by
   intro i j heq
   apply Fin.ext
   exact _fu _a _ah i.val j.val i.isLt j.isLt heq
  change ((_s _eR 1).any fun sm =>
    Nat.ble (_bZ sm+1) n &&
    (_s n 0).all fun w =>
     if Nat.beq (Nat.land (Nat.shiftRight sm w) 1) 1 then true
     else Nat.beq (Nat.land (_b _av w) sm) sm)=false
  cases hbad:((_s _eR 1).any fun sm =>
    Nat.ble (_bZ sm+1) n &&
    (_s n 0).all fun w =>
     if Nat.beq (Nat.land (Nat.shiftRight sm w) 1) 1 then true
     else Nat.beq (Nat.land (_b _av w) sm) sm) with
  | false => rfl
  | true =>
   exfalso
   obtain ⟨sm,hsmMem,hsmGood⟩:=List.any_eq_true.mp hbad
   have _gF:=(_P _eR 1 sm).mp hsmMem
   have hsmPos:1 ≤ sm:=_gF.1
   have hpowPos : 0 < 2 ^ _j := by positivity
   have hsmLt : sm < 2 ^ _j := by
    dsimp [_eR] at _gF
    simp -zetaDelta only [Nat.shiftLeft_eq,one_mul] at _gF
    omega
   have hb16 : _j ≤ 16 := by omega
   have hpow16 : 2 ^ _j ≤ 2 ^ 16 := by
    gcongr <;> omega
   have hsm16 : sm < 65536 := by
    have : 2 ^ 16 = 65536 := by norm_num
    omega
   have hbitBound : ∀ i, sm.testBit i = true → i < _j := by
    intro i hi
    by_contra h
    have hbi : _j ≤ i := by omega
    have hpow : 2 ^ _j ≤ 2 ^ i := by
     gcongr <;> omega
    have hb:sm.testBit i=false :=
     Nat.testBit_lt_two_pow (lt_of_lt_of_le hsmLt hpow)
    rw [hi] at hb
    contradiction
   have hexBit : ∃ i, i < _j ∧ sm.testBit i = true := by
    by_contra h
    have hz : sm = 0 := by
     apply Nat.eq_of_testBit_eq
     intro i
     have hf : sm.testBit i = false := by
      cases hi:sm.testBit i with
      | false => rfl
      | true =>
       exact False.elim (h ⟨i,hbitBound i hi,hi⟩)
     simp -zetaDelta [hf]
    omega
   have hgood :
     Nat.ble (_bZ sm+1) n=true ∧
     (_s n 0).all (fun w =>
      if Nat.beq (Nat.land (Nat.shiftRight sm w) 1) 1 then true
      else Nat.beq (Nat.land (_b _av w) sm) sm) = true := by
    simpa -zetaDelta only [Bool.and_eq_true] using hsmGood
   have hpopBool:Nat.ble (_bZ sm+1) n=true:=hgood.1
   have hpop:_bZ sm+1 ≤ n:=Nat.le_of_ble_eq_true hpopBool
   have hall:(_s n 0).all (fun w =>
     if Nat.beq (Nat.land (Nat.shiftRight sm w) 1) 1 then true
     else Nat.beq (Nat.land (_b _av w) sm) sm)=true :=
    hgood.2
   let bits := (Finset.range 16).filter (fun i => sm.testBit i = true)
   have _ez : bits.card = _bZ sm := by
    symm
    exact _a0 sm hsm16
   have hexZero : ∃ w, w < n ∧ sm.testBit w = false := by
    by_contra h
    have hAllBits : ∀ w, w < n → sm.testBit w = true := by
     intro w hw
     cases hwbit:sm.testBit w with
     | false => exact False.elim (h ⟨w,hw,hwbit⟩)
     | true => rfl
    have _dU : Finset.range n ⊆ bits := by
     intro w hw
     have hwn:w < n:=Finset.mem_range.mp hw
     simp -zetaDelta only [bits,Finset.mem_filter,Finset.mem_range]
     exact ⟨by omega, hAllBits w hwn⟩
    have hc:=Finset.card_le_card _dU
    simp -zetaDelta only [Finset.card_range] at hc
    omega
   let L : Set P := {x | ∃ (i : ℕ) (hi : i < _j),
    sm.testBit i=true∧x=_a[i]'(Nat.lt_of_lt_of_le hi _bY)}
   have hLB : L ⊆ _bo P r := by
    intro x hx
    obtain ⟨i,hi,_,rfl⟩:=hx
    exact hbMem i hi
   have hLne : L.Nonempty := by
    obtain ⟨i,hi,_bw⟩:=hexBit
    exact ⟨_a[i]'(Nat.lt_of_lt_of_le hi _bY),i,hi,_bw,rfl⟩
   obtain ⟨w0,hw0,hw0bit⟩:=hexZero
   have hw0v : w0 < _a.length := by omega
   have hw0H : _a[w0] ∈ _Y P r := by
    apply (_l P _f r _).mp
    exact List.getElem_mem hw0v
   have hw0not : _a[w0] ∉ L := by
    intro hwL
    obtain ⟨i,hi,hibit,heq⟩:=hwL
    have hiv:i < _a.length:=Nat.lt_of_lt_of_le hi _bY
    have hij : (⟨w0, hw0v⟩ : Fin _a.length) = ⟨i, hiv⟩ := by
     apply hinj
     exact heq
    have:w0=i:=congrArg Fin.val hij
    subst i
    rw [hw0bit] at hibit
    contradiction
   have hcut : ∀ x ∈ L, ∀ w ∈ _Y P r, w ∉ L → x < w := by
    intro x hx w hwH hwL
    obtain ⟨i,hi,hibit,rfl⟩:=hx
    have hiv:i < _a.length:=Nat.lt_of_lt_of_le hi _bY
    have hwMem:w ∈ _a:=(_l P _f r w).mpr hwH
    obtain ⟨j,hjv,hjw⟩:=List.mem_iff_getElem.mp hwMem
    have hj : j < n := by omega
    have hjbit : sm.testBit j = false := by
     cases hb:sm.testBit j with
     | false => rfl
     | true =>
      have hjb:j < _j:=hbitBound j hb
      apply False.elim
      apply hwL
      exact ⟨j,hjb,hb,hjw.symm⟩
    have htest : Nat.beq (Nat.land (Nat.shiftRight sm j) 1) 1 = false := by
     cases ht:Nat.beq (Nat.land (Nat.shiftRight sm j) 1) 1 with
     | false => rfl
     | true =>
      have ht' := (_z5 sm j).mp ht
      rw [hjbit] at ht'
      contradiction
    have hjmem : j ∈ _s n 0 := by
     exact (_P n 0 j).mpr (by omega)
    have hlandBool:=List.all_eq_true.mp hall j hjmem
    simp -zetaDelta only [htest,Bool.false_eq_true,if_false] at hlandBool
    have hland:Nat.land (_b _av j) sm=sm :=
     Nat.eq_of_beq_eq_true hlandBool
    have hltBit : (_b _av j).testBit i = true := by
     have hh:=congrArg (fun z:Nat => z.testBit i) hland
     change ((_b _av j) &&& sm).testBit i=sm.testBit i at hh
     rw [Nat.testBit_and,hibit] at hh
     simpa -zetaDelta using hh
    have hji : i ≠ j := by
     intro heq
     subst j
     rw [hjbit] at hibit
     contradiction
    have hjRange : j < (_s n 0).length := by
     simpa -zetaDelta [_O] using hj
    have hltGet:_b _av j =
      Nat.xor (_b below j) (Nat.shiftLeft 1 j) := by
     dsimp [_av]
     rw [_bi _ _ _ hjRange]
     rw [_T]
     simp -zetaDelta
    rw [hltGet] at hltBit
    change ((_b below j) ^^^ (1 <<< j)).testBit i=true at hltBit
    rw [Nat.testBit_xor] at hltBit
    have hshift : (1 <<< j).testBit i = false := by
     rw [Nat.shiftLeft_eq]
     simpa -zetaDelta [Nat.testBit_two_pow,hji,Ne.symm hji]
    rw [hshift] at hltBit
    have hbelowBit : (_b below j).testBit i = true := by
     simpa -zetaDelta using hltBit
    have hle : _a[i] ≤ _a[j] := by
     have hh:=_e _a hjv i
     change (_b below j).testBit i =
      decide (∃ hi:i < _a.length,_a[i] ≤ _a[j]) at hh
     rw [hbelowBit] at hh
     have he : ∃ hi : i < _a.length, _a[i] ≤ _a[j] := by
      exact of_decide_eq_true hh.symm
     exact he.choose_spec
    have hne : _a[i] ≠ _a[j] := by
     intro heq
     have hf : (⟨i, hiv⟩ : Fin _a.length) = ⟨j, hjv⟩ := by
      apply hinj
      exact heq
     exact hji (congrArg Fin.val hf)
    have hlt:_a[i] < _a[j]:=lt_of_le_of_ne hle hne
    simpa -zetaDelta [hjw] using hlt
   exact _z29 P _e6 (_Y P r) (_bo P r) L
    hLB (_X P r) (_S P r)
    hLne ⟨_a[w0],hw0H,hw0not⟩ hcut
 have _bV (P:Type) [PartialOrder P] [Fintype P]
     (_du :
       let cnt (_ck : List (P × P)) :=
         Nat.card {σ : P ≃ Fin (Fintype.card P) //
           (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _ck, σ c.1 < σ c.2}
       ¬ (∃ x y u v:P,x ≠ y∧u ≠ v ∧
         ∀ p ∈ [(x,y),(y,x)], ∀ q ∈ [(u,v),(v,u)],
           cnt [p]+cnt [p,q] ≤ cnt []))
     (_f:P → P → Prop) (r _j:ℕ)
     (_bY:_j≤(_h P _f r).length)
     (hbMem:∀ i (hi:i < _j),(_h P _f r)[i]'(Nat.lt_of_lt_of_le hi _bY) ∈ _bo P r)
     (rps pds trs tds:List ℕ)
     (_gy:_w (_d (_h P _f r)) rps pds trs tds
       (fun i j => ∃ (hi:i < (_h P _f r).length) (hj:j < (_h P _f r).length),
         ¬ (_h P _f r)[i]≤(_h P _f r)[j] ∧
         ¬ (_h P _f r)[j]≤(_h P _f r)[i])) :
   let _a := _h P _f r
   let below := _d _a
   let outL := _n _a
   let n := below.length
   let _eR := (Nat.shiftLeft 1 _j) - 1
   let _ev := _s n 0
   let _g7 := _s _j 0
   let _av := _ev.map fun i => Nat.xor (_b below i) (Nat.shiftLeft 1 i)
   (trs.any fun t =>
     if !Nat.beq (Nat.land t _eR) t then false
     else
       let tEls := _g7.filter fun i => Nat.beq (Nat.land (Nat.shiftRight t i) 1) 1
       let hasLt := _ev.any fun k =>
         Nat.beq (Nat.land (Nat.shiftRight t k) 1) 0 &&
         (tEls.any fun c =>
           Nat.beq (Nat.land (Nat.shiftRight (_b _av c) k) 1) 1 ||
           Nat.beq (Nat.land (Nat.shiftRight (_b outL c) k) 1) 1) &&
         (tEls.any fun a =>
           Nat.beq (Nat.land (Nat.shiftRight (_b _av a) k) 1) 0 &&
           Nat.beq (Nat.land (Nat.shiftRight (_b outL a) k) 1) 0 &&
           (tEls.any fun b => !Nat.beq b a && Nat.beq (Nat.land (Nat.shiftRight (_b _av b) k) 1) 0))
       let hasGt := _ev.any fun k =>
         Nat.beq (Nat.land (Nat.shiftRight t k) 1) 0 &&
         (tEls.any fun c =>
           Nat.beq (Nat.land (Nat.shiftRight (_b _av c) k) 1) 1 ||
           Nat.beq (Nat.land (Nat.shiftRight (_b outL c) k) 1) 1) &&
         (tEls.any fun a =>
           Nat.beq (Nat.land (Nat.shiftRight (_b _av a) k) 1) 0 &&
           Nat.beq (Nat.land (Nat.shiftRight (_b outL a) k) 1) 0 &&
           (tEls.any fun b => !Nat.beq b a && Nat.beq (Nat.land (Nat.shiftRight (_b outL b) k) 1) 0))
       !(hasLt && hasGt)) = false := by
   classical
   let _a := _h P _f r
   change _j ≤ _a.length at _bY
   change ∀ i (hi:i < _j),
     _a[i]'(Nat.lt_of_lt_of_le hi _bY) ∈ _bo P r at hbMem
   change _w (_d _a) rps pds trs tds
     (fun i j => ∃ (hi:i < _a.length) (hj:j < _a.length),
       ¬ _a[i] ≤ _a[j] ∧ ¬ _a[j] ≤ _a[i]) at _gy
   have htrs:=_gy.2.2.2.1
   try dsimp only
   simp -zetaDelta only [_g]
   have _ah:_a.Nodup:=_A P _f r
   let _ev := _s _a.length 0
   let _av := _ev.map fun i =>
     Nat.xor (_b (_d _a) i) (Nat.shiftLeft 1 i)
   have hlt (i j:Nat) (hi:i < _a.length) (hj:j < _a.length) :
       (_b _av i).testBit j = true ↔ _a[j] < _a[i] := by
     have hi' : i < _ev.length := by
       simpa -zetaDelta [_ev,_O] using hi
     have hget:_b _av i =
         Nat.xor (_b (_d _a) i) (Nat.shiftLeft 1 i) := by
       dsimp [_av]
       rw [_bi _ _ _ hi']
       rw [_T]
       simp -zetaDelta
     rw [hget]
     change ((_b (_d _a) i) ^^^ (1 <<< i)).testBit j=true ↔ _
     rw [Nat.testBit_xor]
     have _hu:(_b (_d _a) i).testBit j =
         decide (_a[j] ≤ _a[i]) := by
       rw [_e _a hi]
       simp -zetaDelta [hj]
     rw [_hu]
     have hshift : (1 <<< i).testBit j = decide (j = i) := by
       rw [Nat.shiftLeft_eq]
       simp -zetaDelta [Nat.testBit_two_pow,eq_comm]
     rw [hshift]
     by_cases hji:j=i
     · subst j
       simp -zetaDelta
     · have hne : _a[j] ≠ _a[i] := by
         intro he
         apply hji
         exact (_ah.getElem_inj_iff).mp he
       have hle : _a[j] ≤ _a[i] ↔ _a[j] < _a[i] := by
         constructor
         · intro h
           exact lt_of_le_of_ne h hne
         · exact le_of_lt
       simp -zetaDelta [hji,hle]
   have _fO (i j:Nat) (hi:i < _a.length) (hj:j < _a.length) :
       (_b (_n _a) i).testBit j = true ↔ _a[i] < _a[j] := by
     rw [_i _a hi]
     simp -zetaDelta [hj]
   have hinOn (i j:Nat) (hi:i < _a.length) (hj:j < _a.length) :
       Nat.beq (Nat.land (Nat.shiftRight (_b _av i) j) 1) 1=true ↔
         _a[j] < _a[i] :=
     (_z5 _ _).trans (hlt i j hi hj)
   have houtOn (i j:Nat) (hi:i < _a.length) (hj:j < _a.length) :
       Nat.beq (Nat.land (Nat.shiftRight (_b (_n _a) i) j) 1) 1=true ↔
         _a[i] < _a[j] :=
     (_z5 _ _).trans (_fO i j hi hj)
   have hinOff (i j:Nat) (hi:i < _a.length) (hj:j < _a.length) :
       Nat.beq (Nat.land (Nat.shiftRight (_b _av i) j) 1) 0=true ↔
         ¬ _a[j] < _a[i] := by
     rw [_z6]
     constructor
     · intro h hn
       have hh:=(hlt i j hi hj).2 hn
       rw [h] at hh
       contradiction
     · intro hn
       cases h:(_b _av i).testBit j with
       | false => rfl
       | true => exact False.elim (hn ((hlt i j hi hj).1 h))
   have houtOff (i j:Nat) (hi:i < _a.length) (hj:j < _a.length) :
       Nat.beq (Nat.land (Nat.shiftRight (_b (_n _a) i) j) 1) 0=true ↔
         ¬ _a[i] < _a[j] := by
     rw [_z6]
     constructor
     · intro h hn
       have hh:=(_fO i j hi hj).2 hn
       rw [h] at hh
       contradiction
     · intro hn
       cases h:(_b (_n _a) i).testBit j with
       | false => rfl
       | true => exact False.elim (hn ((_fO i j hi hj).1 h))
   apply List.any_eq_false.mpr
   intro t ht
   by_cases _dU:(!Nat.beq (Nat.land t (Nat.shiftLeft 1 _j - 1)) t)=true
   · rw [if_pos _dU]
     simp -zetaDelta
   · rw [if_neg _dU]
     have hsubeq : Nat.land t (Nat.shiftLeft 1 _j - 1) = t := by
       apply Nat.eq_of_beq_eq_true
       cases he:Nat.beq (Nat.land t (Nat.shiftLeft 1 _j - 1)) t with
       | false => exfalso; apply _dU; rw [he]; rfl
       | true => rfl
     obtain ⟨c,b,a,hcb,hba,ha,hincCB,hincCA,hincBA,htmask⟩ :=
       htrs t ht
     have ha' : a < _a.length := by
       simpa -zetaDelta only [_g] using ha
     have hb' : b < _a.length := by omega
     have hc' : c < _a.length := by omega
     obtain ⟨_,_,hcb1,hcb2⟩:=hincCB
     obtain ⟨_,_,hca1,hca2⟩:=hincCA
     obtain ⟨_,_,hba1,hba2⟩:=hincBA
     have hbits (j:Nat) :
         t.testBit j = true ↔ j = c ∨ j = b ∨ j = a := by
       rw [htmask]
       change (((1 <<< c) ||| (1 <<< b)) ||| (1 <<< a)).testBit j=true ↔
         j=c∨j=b∨j=a
       simp -zetaDelta only [Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,
         Bool.or_eq_true,decide_eq_true_eq] <;> omega
     have haB : a < _j := by
       have ho:t.testBit a=true:=(hbits a).2 (Or.inr (Or.inr rfl))
       rw [← hsubeq] at ho
       change (t &&& ((1 <<< _j) - 1)).testBit a=true at ho
       rw [Nat.testBit_and] at ho
       simp -zetaDelta only [Bool.and_eq_true] at ho
       have hm:((1 <<< _j) - 1).testBit a=true:=ho.2
       by_contra hn
       have hle : ((1 <<< _j) - 1) < 2 ^ a := by
         rw [Nat.shiftLeft_eq,one_mul]
         have hp : 0 < 2 ^ _j := pow_pos (by omega) _
         have hpow : 2 ^ _j ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega)
         omega
       rw [Nat.testBit_lt_two_pow hle] at hm
       contradiction
     have hbB : b < _j := by omega
     have hcB : c < _j := by omega
     let tf : Finset P := {_a[c], _a[b], _a[a]}
     have hcbne : _a[c] ≠ _a[b] := by
       intro h
       exact hcb1 (le_of_eq h)
     have hcane : _a[c] ≠ _a[a] := by
       intro h
       exact hca1 (le_of_eq h)
     have hbane : _a[b] ≠ _a[a] := by
       intro h
       exact hba1 (le_of_eq h)
     have _ez : tf.card = 3 := by
       simp -zetaDelta [tf,hcbne,hcane,hbane,Ne.symm hcbne,
         Ne.symm hcane,Ne.symm hbane]
     have _fh : (tf : Set P).Pairwise (fun x y => ¬ x ≤ y) := by
       intro x hx y hy hxy
       simp -zetaDelta only [Finset.mem_coe,tf,Finset.mem_insert,Finset.mem_singleton] at hx hy
       rcases hx with hx | hx | hx <;>
         rcases hy with hy | hy | hy <;>
         subst_vars <;>
         first
         | exact False.elim (hxy rfl)
         | exact hcb1
         | exact hcb2
         | exact hca1
         | exact hca2
         | exact hba1
         | exact hba2
     have htf (x:P) :
         x ∈ tf ↔ ∃ (i:Nat) (hi:i < _j),
           t.testBit i = true ∧ _a[i]'(Nat.lt_of_lt_of_le hi _bY) = x := by
       constructor
       · intro hx
         simp -zetaDelta only [tf,Finset.mem_insert,Finset.mem_singleton] at hx
         rcases hx with hx | hx | hx
         · exact ⟨c,hcB,(hbits c).2 (Or.inl rfl),hx.symm⟩
         · exact ⟨b,hbB,(hbits b).2 (Or.inr (Or.inl rfl)),hx.symm⟩
         · exact ⟨a,haB,(hbits a).2 (Or.inr (Or.inr rfl)),hx.symm⟩
       · rintro ⟨i,hi,_bw,he⟩
         rcases (hbits i).1 _bw with rfl | rfl | rfl
         · simp -zetaDelta [tf, ← he]
         · simp -zetaDelta [tf, ← he]
         · simp -zetaDelta [tf, ← he]
     have hsubB : (tf : Set P) ⊆ _bo P r := by
       intro x hx
       obtain ⟨i,hi,_,he⟩:=(htf x).1 hx
       rw [← he]
       exact hbMem i hi
     obtain ⟨hLtWitness,hGtWitness⟩ :=
       _bR P _du (_Y P r) (_bo P r)
         (_S P r) tf _ez _fh hsubB
     let tEls := (_s _j 0).filter fun i =>
       Nat.beq (Nat.land (Nat.shiftRight t i) 1) 1
     have hmemEls (i:Nat) :
         i ∈ tEls ↔ i < _j ∧ t.testBit i = true := by
       simp -zetaDelta only [tEls,List.mem_filter,_P,_z5]
       constructor
       · rintro ⟨⟨_,hi⟩,_bw⟩
         exact ⟨by omega, _bw⟩
       · rintro ⟨hi,_bw⟩
         exact ⟨⟨Nat.zero_le _, by omega⟩, _bw⟩
     let common (k : Nat) : Bool :=
       tEls.any fun i =>
         Nat.beq (Nat.land (Nat.shiftRight (_b _av i) k) 1) 1 ||
         Nat.beq (Nat.land (Nat.shiftRight (_b (_n _a) i) k) 1) 1
     let PLt (k : Nat) : Bool :=
       Nat.beq (Nat.land (Nat.shiftRight t k) 1) 0 &&
       common k &&
       (tEls.any fun i =>
         Nat.beq (Nat.land (Nat.shiftRight (_b _av i) k) 1) 0 &&
         Nat.beq (Nat.land (Nat.shiftRight (_b (_n _a) i) k) 1) 0 &&
         (tEls.any fun j =>
           !Nat.beq j i &&
           Nat.beq (Nat.land (Nat.shiftRight (_b _av j) k) 1) 0))
     let PGt (k : Nat) : Bool :=
       Nat.beq (Nat.land (Nat.shiftRight t k) 1) 0 &&
       common k &&
       (tEls.any fun i =>
         Nat.beq (Nat.land (Nat.shiftRight (_b _av i) k) 1) 0 &&
         Nat.beq (Nat.land (Nat.shiftRight (_b (_n _a) i) k) 1) 0 &&
         (tEls.any fun j =>
           !Nat.beq j i &&
           Nat.beq (Nat.land (Nat.shiftRight (_b (_n _a) j) k) 1) 0))
     have mkWitness (k z w x:P) (hkH:k ∈ _Y P r) (hknot:k ∉ tf)
         (hz:z ∈ tf) (hzrel:k < z∨z < k)
         (hw:w ∈ tf) (hw1:¬ w ≤ k) (hw2:¬ k ≤ w)
         (hx:x ∈ tf) (hxne:x ≠ w) :
         (¬ k < x → _ev.any PLt=true) ∧
         (¬ x < k → _ev.any PGt = true) := by
       have hkmem:k ∈ _a:=(_l P _f r k).2 hkH
       obtain ⟨ki,hki,hkieq⟩:=List.mem_iff_getElem.mp hkmem
       obtain ⟨zi,hziB,hziBit,hzieq⟩:=(htf z).1 hz
       obtain ⟨wi,hwiB,hwiBit,hwieq⟩:=(htf w).1 hw
       obtain ⟨xi,hxiB,hxiBit,hxieq⟩:=(htf x).1 hx
       have hzi:zi < _a.length:=Nat.lt_of_lt_of_le hziB _bY
       have hwi:wi < _a.length:=Nat.lt_of_lt_of_le hwiB _bY
       have hxi:xi < _a.length:=Nat.lt_of_lt_of_le hxiB _bY
       have hzmem:zi ∈ tEls:=(hmemEls zi).2 ⟨hziB,hziBit⟩
       have hwmem:wi ∈ tEls:=(hmemEls wi).2 ⟨hwiB,hwiBit⟩
       have _eX:xi ∈ tEls:=(hmemEls xi).2 ⟨hxiB,hxiBit⟩
       have hkbit : t.testBit ki = false := by
         cases hh:t.testBit ki with
         | false => rfl
         | true =>
           have hkB : ki < _j := by
             rcases (hbits ki).1 hh with he | he | he
             · simpa -zetaDelta [he] using hcB
             · simpa -zetaDelta [he] using hbB
             · simpa -zetaDelta [he] using haB
           exact False.elim (hknot ((htf k).2 ⟨ki,hkB,hh,hkieq⟩))
       have hkzero :
           Nat.beq (Nat.land (Nat.shiftRight t ki) 1) 0=true :=
         (_z6 t ki).2 hkbit
       have hkidx : ki ∈ _ev := by
         simp -zetaDelta [_ev,_P,hki]
       have hcommon : common ki = true := by
         apply List.any_eq_true.mpr
         refine ⟨zi,hzmem, ?_⟩
         rw [Bool.or_eq_true]
         rcases hzrel with h | h
         · left
           apply (hinOn zi ki hzi hki).2
           simpa -zetaDelta [hkieq,hzieq] using h
         · right
           apply (houtOn zi ki hzi hki).2
           simpa -zetaDelta [hkieq,hzieq] using h
       have hwin :
           Nat.beq (Nat.land (Nat.shiftRight (_b _av wi) ki) 1) 0 = true := by
         apply (hinOff wi ki hwi hki).2
         intro h
         apply hw2
         exact le_of_lt (by simpa -zetaDelta [hkieq, hwieq] using h)
       have hwout :
           Nat.beq (Nat.land (Nat.shiftRight (_b (_n _a) wi) ki) 1) 0 = true := by
         apply (houtOff wi ki hwi hki).2
         intro h
         apply hw1
         exact le_of_lt (by simpa -zetaDelta [hkieq, hwieq] using h)
       have hxwi : xi ≠ wi := by
         intro he
         apply hxne
         subst xi
         exact hxieq.symm.trans hwieq
       have hneBool : (!Nat.beq xi wi) = true := by
         cases hb:Nat.beq xi wi with
         | false => rfl
         | true => exact False.elim (hxwi (Nat.eq_of_beq_eq_true hb))
       constructor
       · intro hxnot
         apply List.any_eq_true.mpr
         refine ⟨ki,hkidx, ?_⟩
         change (Nat.beq (Nat.land (Nat.shiftRight t ki) 1) 0 &&
           common ki &&
           (tEls.any fun i =>
             Nat.beq (Nat.land (Nat.shiftRight (_b _av i) ki) 1) 0 &&
             Nat.beq (Nat.land (Nat.shiftRight (_b (_n _a) i) ki) 1) 0 &&
             (tEls.any fun j => !Nat.beq j i &&
               Nat.beq (Nat.land (Nat.shiftRight (_b _av j) ki) 1) 0)))=true
         simp -zetaDelta only [Bool.and_eq_true]
         refine ⟨⟨hkzero,hcommon⟩, ?_⟩
         apply List.any_eq_true.mpr
         refine ⟨wi,hwmem, ?_⟩
         simp -zetaDelta only [Bool.and_eq_true]
         refine ⟨⟨hwin,hwout⟩, ?_⟩
         apply List.any_eq_true.mpr
         refine ⟨xi,_eX, ?_⟩
         simp -zetaDelta only [Bool.and_eq_true]
         refine ⟨hneBool, ?_⟩
         apply (hinOff xi ki hxi hki).2
         simpa -zetaDelta [hkieq,hxieq] using hxnot
       · intro hxnot
         apply List.any_eq_true.mpr
         refine ⟨ki,hkidx, ?_⟩
         change (Nat.beq (Nat.land (Nat.shiftRight t ki) 1) 0 &&
           common ki &&
           (tEls.any fun i =>
             Nat.beq (Nat.land (Nat.shiftRight (_b _av i) ki) 1) 0 &&
             Nat.beq (Nat.land (Nat.shiftRight (_b (_n _a) i) ki) 1) 0 &&
             (tEls.any fun j => !Nat.beq j i &&
               Nat.beq (Nat.land (Nat.shiftRight (_b (_n _a) j) ki) 1) 0)))=true
         simp -zetaDelta only [Bool.and_eq_true]
         refine ⟨⟨hkzero,hcommon⟩, ?_⟩
         apply List.any_eq_true.mpr
         refine ⟨wi,hwmem, ?_⟩
         simp -zetaDelta only [Bool.and_eq_true]
         refine ⟨⟨hwin,hwout⟩, ?_⟩
         apply List.any_eq_true.mpr
         refine ⟨xi,_eX, ?_⟩
         simp -zetaDelta only [Bool.and_eq_true]
         refine ⟨hneBool, ?_⟩
         apply (houtOff xi ki hxi hki).2
         simpa -zetaDelta [hkieq,hxieq] using hxnot
     obtain ⟨k₁,hk₁H,hk₁not,⟨z₁,hz₁,hz₁rel⟩,
       w₁,hw₁,hw₁a,hw₁b,x₁,hx₁,hx₁ne,hx₁not⟩:=hLtWitness
     obtain ⟨k₂,hk₂H,hk₂not,⟨z₂,hz₂,hz₂rel⟩,
       w₂,hw₂,hw₂a,hw₂b,x₂,hx₂,hx₂ne,hx₂not⟩:=hGtWitness
     have hLt:_ev.any PLt=true :=
       (mkWitness k₁ z₁ w₁ x₁ hk₁H hk₁not hz₁ hz₁rel
         hw₁ hw₁a hw₁b hx₁ hx₁ne).1 hx₁not
     have hGt:_ev.any PGt=true :=
       (mkWitness k₂ z₂ w₂ x₂ hk₂H hk₂not hz₂ hz₂rel
         hw₂ hw₂a hw₂b hx₂ hx₂ne).2 hx₂not
     change ¬ ((!(_ev.any PLt && _ev.any PGt))=true)
     simp -zetaDelta [hLt,hGt]
 try clear _bR
 have _eC {α : Type} (r : α → α → Prop) (x z : α) (l : List α) : z ∈ _dz r x l ↔ z = x ∨ z ∈ l := by
  try clear _bq _S _X _gm _aK _aA _G _F _I _V _eI _fd _cj _eV _b6 _b7 _cf _cg _cu _cv _af _aZ _df _dg _dp _dq _cT _cU _cR _cS _cL _cM _cA _cB _cX _cY _aU _c4 _c5 _at _p _q _r _c2 _c3 _az _cF _cG _b2 _cd _ce _cP _cQ _bx _bG _bH _bI _bJ _bs _a8 _ch _ci _ay _di _dj _c9 _da _co _cp _cZ _c0 _c1 _b3 _b4 _b5 _bj _dn _do _c7 _c8 _cH _cI _cJ _cK _bm _a1 _o _u _aD _bb _W _K _am _B _dm _bz _R _ap _bL _bM _aG _ab _aI _v _t _bi _cb _T _M _D _bg _aX _bd _Z _H _aJ _al _bU _aT _ad _g _bf _aM _aS _ac _O _ao _ag _bE _aN _bp _L _dd _bF _aP _aQ _aR _aO _l _P _by _Q _a4 _db _aH _a5 _a3 _A _aB _ak _J _au _a0 _bP _bV _bN _bO _bt _aL _ai _as _bA _aq _e _U _i _y _aW
  classical
  induction l with
  | nil =>
    simp -zetaDelta [_b8,_b9]
  | cons y ys ih =>
    simp -zetaDelta only [_b8,_b9]
    split <;> simp_all -zetaDelta [or_assoc,or_left_comm,or_comm]
 have _ey {α : Type} (r : α → α → Prop) (S : α → Prop) (_e1 : ∀ a, S a → ∀ b, S b → a ≠ b → r a b ∨ r b a) (_ct : ∀ a, S a → ∀ b, S b → ∀ c, S c → r a b → r b c → r a c) (x : α) (l : List α) (hn : (x :: l).Nodup) (hp : l.Pairwise r) (hs : ∀ y ∈ x :: l, S y) : (_dz r x l).Pairwise r := by
   classical
   induction l with
   | nil =>
       simp -zetaDelta [_b8,_b9]
   | cons y ys ih =>
       have hx : S x := hs x (by simp -zetaDelta)
       have hy : S y := hs y (by simp -zetaDelta)
       have hys : ∀ z ∈ ys, S z := by
         intro z hz
         exact hs z (by simp -zetaDelta [hz])
       have hxyne : x ≠ y := by
         intro h
         subst x
         exact (List.nodup_cons.mp hn).1 (by simp -zetaDelta)
       have _eY:ys.Pairwise r:=(List.pairwise_cons.mp hp).2
       have hyr:∀ z ∈ ys,r y z:=(List.pairwise_cons.mp hp).1
       have hn' : (x :: ys).Nodup := by
         apply List.nodup_cons.mpr
         exact ⟨fun h => (List.nodup_cons.mp hn).1 (by simp -zetaDelta [h]),
           (List.nodup_cons.mp (List.nodup_cons.mp hn).2).2⟩
       simp -zetaDelta only [_b8,_b9]
       split
       next hxy =>
         apply List.pairwise_cons.mpr
         constructor
         · intro z hz
           rcases List.mem_cons.mp hz with rfl | hz
           · exact hxy
           · exact _ct x hx y hy z (hys z hz) hxy (hyr z hz)
         · exact hp
       next hxy =>
         have hyx:r y x:=(_e1 x hx y hy hxyne).resolve_left hxy
         apply List.pairwise_cons.mpr
         constructor
         · intro z hz
           rcases (_eC r x z ys).mp hz with rfl | hz
           · exact hyx
           · exact hyr z hz
         · apply ih hn' _eY
           intro z hz
           rcases List.mem_cons.mp hz with rfl | hz
           · exact hx
           · exact hys z hz
 try clear _eC
 have _eu {α : Type} (r : α → α → Prop) (S : α → Prop) (_e1 : ∀ a, S a → ∀ b, S b → a ≠ b → r a b ∨ r b a) (_ct : ∀ a, S a → ∀ b, S b → ∀ c, S c → r a b → r b c → r a c) (l : List α) (hn : l.Nodup) (hs : ∀ y ∈ l, S y) : (_bl r l).Pairwise r := by
  classical
  induction l with
  | nil =>
    simp -zetaDelta [_co,_cp]
  | cons x xs ih =>
    have hp:=_bA r xs
    have hnxs:xs.Nodup:=(List.nodup_cons.mp hn).2
    have hsxs : ∀ y ∈ xs, S y := by
     intro y hy
     exact hs y (by simp -zetaDelta [hy])
    have hn' : (x :: _bl r xs).Nodup := by
     apply List.nodup_cons.mpr
     constructor
     ·intro hx
      exact (List.nodup_cons.mp hn).1 (hp.mem_iff.mp hx)
     ·exact hp.nodup_iff.mpr hnxs
    have hs' : ∀ y ∈ x :: _bl r xs, S y := by
     intro y hy
     rcases List.mem_cons.mp hy with he | hy
     ·subst y
      exact hs x (by simp -zetaDelta)
     ·exact hsxs y (hp.mem_iff.mp hy)
    simpa -zetaDelta only [_co,_cp] using
     _ey r S _e1 _ct x (_bl r xs)
      hn' (ih hnxs hsxs) hs'
 try clear _ey
 have _cz {P:Type} (_a:List P) (_f:P → P → Prop) (_j:ℕ)
     (_ah:_a.Nodup) (_bY:_j ≤ _a.length)
     (_gh:∀ x:P, ¬ _f x x)
     (_e1:∀ x y:P,x ≠ y → _f x y∨_f y x)
     (_ct:∀ x y z:P,_f x y → _f y z → _f x z) :
   let perm := _gj _a _f _j
   perm.length=_j ∧
   perm.Nodup ∧
   (∀ v ∈ perm,v < _j) ∧
   (∀ u (hu:u < _j) v (hv:v < _j),
     _ax u v perm=true ↔
       _f (_a[u]'(Nat.lt_of_lt_of_le hu _bY))
            (_a[v]'(Nat.lt_of_lt_of_le hv _bY))) := by
   classical
   let rel (i j : ℕ) : Prop :=
     ∃ (hi:i < _a.length) (hj:j < _a.length),_f _a[i] _a[j]
   let perm := _bl rel (List.range _j)
   have hp:perm.Perm (List.range _j):=_bA rel _
   have _ba : perm.length = _j := by
     simpa -zetaDelta using hp.length_eq
   have hnd:perm.Nodup:=hp.nodup_iff.mpr List.nodup_range
   have _cm : ∀ v, v ∈ perm ↔ v < _j := by
     intro v
     simpa -zetaDelta using hp.mem_iff
   have hrel_total:∀ a,a < _j → ∀ b,b < _j →
       a ≠ b → rel a b ∨ rel b a := by
     intro a ha b hb hab
     have ha' : a < _a.length:=Nat.lt_of_lt_of_le ha _bY
     have hb' : b < _a.length:=Nat.lt_of_lt_of_le hb _bY
     have hvne : _a[a] ≠ _a[b] := by
       intro he
       apply hab
       exact _ah.getElem_inj_iff.mp he
     rcases _e1 _a[a] _a[b] hvne with h | h
     · exact Or.inl ⟨ha',hb',h⟩
     · exact Or.inr ⟨hb',ha',h⟩
   have hrel_trans:∀ a,a < _j → ∀ b,b < _j →
       ∀ c, c < _j → rel a b → rel b c → rel a c := by
     intro a ha b hb c hc hab hbc
     rcases hab with ⟨ha',hb',hab⟩
     rcases hbc with ⟨hb'',hc',hbc⟩
     exact ⟨ha',hc',_ct _ _ _ hab hbc⟩
   have hpw : perm.Pairwise rel := by
     apply _eu rel (fun i => i < _j)
       hrel_total hrel_trans
     · exact List.nodup_range
     · intro y hy
       simpa -zetaDelta using hy
   change perm.length=_j∧perm.Nodup ∧
     (∀ v ∈ perm,v < _j) ∧
     (∀ u (hu:u < _j) v (hv:v < _j),
       _ax u v perm=true ↔
         _f (_a[u]'(Nat.lt_of_lt_of_le hu _bY))
           (_a[v]'(Nat.lt_of_lt_of_le hv _bY)))
   refine ⟨_ba,hnd, ?_, ?_⟩
   · intro v hv
     exact (_cm v).mp hv
   · intro u hu v hv
     have hu' : u < _a.length:=Nat.lt_of_lt_of_le hu _bY
     have hv' : v < _a.length:=Nat.lt_of_lt_of_le hv _bY
     have hum:u ∈ perm:=(_cm u).mpr hu
     have hvm:v ∈ perm:=(_cm v).mpr hv
     have _fv:∀ l:List Nat,v ∈ l →
         ∃ pref suf, l = pref ++ v :: suf := by
       intro l
       induction l with
       | nil =>
           intro h
           simp -zetaDelta at h
       | cons a l ih =>
           intro h
           rcases List.mem_cons.mp h with he | h
           · subst a
             exact ⟨[],l,rfl⟩
           · rcases ih h with ⟨pref,suf,heq⟩
             refine ⟨a :: pref,suf, ?_⟩
             simp -zetaDelta only [List.cons_append]
             rw [heq]
     rcases _fv perm hvm with ⟨pref,suf,heq⟩
     have hnd' : (pref ++ v :: suf).Nodup := by
       simpa -zetaDelta only [heq] using hnd
     have hpw' : (pref ++ v :: suf).Pairwise rel := by
       simpa -zetaDelta only [heq] using hpw
     have hum' : u ∈ pref ++ v :: suf := by
       simpa -zetaDelta only [heq] using hum
     rw [heq,_o u v pref suf hnd']
     constructor
     · intro hup
       have _gD:=(List.pairwise_append.mp hpw').2.2
       have huv : rel u v := _gD u hup v (by simp -zetaDelta)
       rcases huv with ⟨_,_,huv⟩
       exact huv
     · intro huv
       simp -zetaDelta only [List.mem_append,List.mem_cons] at hum'
       rcases hum' with hup | he | hus
       · exact hup
       · subst u
         exact False.elim (_gh _ huv)
       · have _eY:=(List.pairwise_append.mp hpw').2.1
         have hvu:rel v u:=(List.pairwise_cons.mp _eY).1 u hus
         rcases hvu with ⟨_,_,hvu⟩
         exact False.elim (_gh _ (_ct _ _ _ huv hvu))
 try clear _eu _bA
 have _d0 {P : Type} [PartialOrder P] [Fintype P] (_f : P → P → Prop) (_e1 : ∀ x y : P, x ≠ y → _f x y ∨ _f y x) (_ct : ∀ x y z : P, _f x y → _f y z → _f x z) (pre : List P) (S : Set P) : (_aj (_E pre _f) S).Pairwise (_E pre _f) := by
  classical
  apply _au
  ·intro a ha b hb hab
   rcases lt_trichotomy (_m pre a) (_m pre b) with h | h | h
   ·exact Or.inl (Or.inl h)
   ·rcases _e1 a b hab with hp | hp
    ·exact Or.inl (Or.inr ⟨h,hp⟩)
    ·exact Or.inr (Or.inr ⟨h.symm,hp⟩)
   ·exact Or.inr (Or.inl h)
  ·intro a ha b hb c hc hab hbc
   rcases hab with hab | ⟨hab,hpab⟩
   ·rcases hbc with hbc | ⟨hbc,hpbc⟩
    ·exact Or.inl (lt_trans hab hbc)
    ·exact Or.inl (by simpa -zetaDelta [hbc] using hab)
   ·rcases hbc with hbc | ⟨hbc,hpbc⟩
    ·exact Or.inl (by simpa -zetaDelta [hab] using hbc)
    ·exact Or.inr ⟨hab.trans hbc,_ct a b c hpab hpbc⟩
 have _eN (P : Type) [PartialOrder P] [Fintype P] (x : P) : ∃ z ∈ _c P 0, z ≤ x := by
  have haux:∀ t (y:P),y ∈ _c P t →
    ∃ z ∈ _c P 0, z ≤ y := by
   intro t
   induction t with
   | zero =>
    intro y hy
    exact ⟨y,hy,le_rfl⟩
   | succ t ih =>
    intro y hy
    obtain ⟨w,hw,hwy⟩:=_aT P t (y:=y) hy
    obtain ⟨z,hz,hzw⟩:=ih w hw
    exact ⟨z,hz,le_trans hzw (le_of_lt hwy)⟩
  obtain ⟨t,ht,hx⟩:=_R P x
  exact haux t x hx
 have _dR {P : Type} [PartialOrder P] (_a pre suf : List P) (hv : _a = pre ++ suf) (hn : _a.Nodup) (a b : Nat) (ha : a < _a.length) (hb : b < _a.length) (hpa : pre.length ≤ a) (hpb : pre.length ≤ b) (heq : Nat.xor (_b (_d _a) a) (Nat.shiftLeft 1 a) = Nat.xor (_b (_d _a) b) (Nat.shiftLeft 1 b)) : _m pre _a[a] = _m pre _a[b] := by
  classical
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi:i < pre.length
  ·have hiv : i < _a.length := by
    rw [hv]
    simp -zetaDelta only [List.length_append]
    omega
   have hia : i ≠ a := by omega
   have hib : i ≠ b := by omega
   have hnea : _a[i] ≠ _a[a] := by
    intro h
    exact hia ((List.Nodup.getElem_inj_iff hn).1 h)
   have hneb : _a[i] ≠ _a[b] := by
    intro h
    exact hib ((List.Nodup.getElem_inj_iff hn).1 h)
   have hget : pre[i] = _a[i] := by
    simp -zetaDelta [hv,List.getElem_append,hi]
   have hsa : (1 <<< a).testBit i = false := by
    rw [Nat.shiftLeft_eq]
    simp -zetaDelta [Nat.testBit_two_pow,hia,Ne.symm hia]
   have hsb : (1 <<< b).testBit i = false := by
    rw [Nat.shiftLeft_eq]
    simp -zetaDelta [Nat.testBit_two_pow,hib,Ne.symm hib]
   have hba:(_b (_d _a) a).testBit i =
     decide (_a[i] ≤ _a[a]) := by
    rw [_e _a ha i]
    simp -zetaDelta [hiv]
   have hbb:(_b (_d _a) b).testBit i =
     decide (_a[i] ≤ _a[b]) := by
    rw [_e _a hb i]
    simp -zetaDelta [hiv]
   have hma:(_m pre _a[a]).testBit i =
     decide (_a[i] < _a[a]) := by
    rw [_y]
    simp -zetaDelta [hi,hget]
   have hmb:(_m pre _a[b]).testBit i =
     decide (_a[i] < _a[b]) := by
    rw [_y]
    simp -zetaDelta [hi,hget]
   have hla:(_a[i] ≤ _a[a]) ↔ (_a[i] < _a[a]) :=
    ⟨fun h => lt_of_le_of_ne h hnea,le_of_lt⟩
   have hlb:(_a[i] ≤ _a[b]) ↔ (_a[i] < _a[b]) :=
    ⟨fun h => lt_of_le_of_ne h hneb,le_of_lt⟩
   have _bw:=congrArg (fun m:Nat => m.testBit i) heq
   change ((_b (_d _a) a) ^^^ (1 <<< a)).testBit i =
    ((_b (_d _a) b) ^^^ (1 <<< b)).testBit i at _bw
   rw [Nat.testBit_xor,Nat.testBit_xor,hsa,hsb] at _bw
   simp -zetaDelta only [Bool.xor_false] at _bw
   rw [hba,hbb] at _bw
   rw [hma,hmb]
   simpa -zetaDelta only [hla,hlb] using _bw
  ·rw [_y,_y]
   simp -zetaDelta [hi]
 have _ar (P:Type) [PartialOrder P] [Fintype P]
     (_f:P → P → Prop)
     (_gh:∀ x:P, ¬ _f x x)
     (_e1:∀ x y:P,x ≠ y → _f x y∨_f y x)
     (_ct:∀ x y z:P,_f x y → _f y z → _f x z)
     (_go:∀ x y:P,x < y → _f x y)
     (r:ℕ) (hr:r≤2)
     (_a:List P)
     (hverts:_a=_h P _f r)
     (_g8:∃ suf,_a=_k P _f r 2 ++ suf)
     (_cl:_eD r (_c P 0).ncard (_c P 1 ∩ _Y P r).ncard (_c P 2 ∩ _Y P r).ncard ≤ _a.length) :
   let s0 := (_c P 0).ncard
   let s1 := (_c P 1 ∩ _Y P r).ncard
   let s2 := (_c P 2 ∩ _Y P r).ncard
   let _j := _eD r s0 s1 s2
   ∀ perm:List ℕ,
     perm.length=_j →
     perm.Nodup →
     (∀ v ∈ perm,v < _j) →
     (∀ u (hu:u < _j) v (hv:v < _j),
       _ax u v perm=true ↔
         _f (_a[u]'(Nat.lt_of_lt_of_le hu _cl)) (_a[v]'(Nat.lt_of_lt_of_le hv _cl))) →
     perm ∈ _dl _j _j (_eJ r s0 s1 s2 _j (_d _a)) 0 := by
   classical
   try dsimp only
   intro perm _ba _ah _cm _gr
   let s0 := (_c P 0).ncard
   let s1 := (_c P 1 ∩ _Y P r).ncard
   let s2 := (_c P 2 ∩ _Y P r).ncard
   let _j := _eD r s0 s1 s2
   let l0 := _aj _f (_c P 0)
   let l1 := _aj (_E l0 _f) (_c P 1 ∩ _Y P r)
   let l2 := _aj (_E (l0 ++ l1) _f) (_c P 2 ∩ _Y P r)
   change _j ≤ _a.length at _cl
   change perm.length=_j at _ba
   have hnd : _a.Nodup := by
     rw [hverts]
     exact _A P _f r
   have hl0:l0.length=s0:=_ag _f (_c P 0)
   have hl1:l1.length=s1 :=
     _ag (_E l0 _f) (_c P 1 ∩ _Y P r)
   have hl2:l2.length=s2 :=
     _ag (_E (l0 ++ l1) _f) (_c P 2 ∩ _Y P r)
   have hp0 : l0.Pairwise _f := by
     apply _au
     · intro a ha b hb hab
       exact _e1 a b hab
     · intro a ha b hb c hc hab hbc
       exact _ct a b c hab hbc
   have hp1:l1.Pairwise (_E l0 _f) :=
     _d0 _f _e1 _ct l0 (_c P 1 ∩ _Y P r)
   have hp2:l2.Pairwise (_E (l0 ++ l1) _f) :=
     _d0 _f _e1 _ct (l0 ++ l1) (_c P 2 ∩ _Y P r)
   obtain ⟨suf,hsuf⟩:=_g8
   have hcanon : _k P _f r 2 = (l0 ++ l1) ++ l2 := by
     rfl
   have hv : _a = l0 ++ l1 ++ l2 ++ suf := by
     rw [hcanon] at hsuf
     simpa -zetaDelta [List.append_assoc] using hsuf
   apply _db _ _ _ _ba _ah _cm
   · intro v hv'
     exact _aI _ _ _ _ _ _ v hv'
   · intro u hu v hv' _bw
     apply (_gr u hu v hv').2
     rcases _bb r s0 s1 s2 _j
         (_d _a) v u hv' _bw with h | h | h | h | h
     · rcases h with ⟨_,h⟩
       by_cases huv:u=v
       · subst u
         simp -zetaDelta only [if_pos rfl] at h
         have hvv : v < _a.length := by omega
         have hself : (_b (_d _a) v).testBit v = true := by
           rw [_e _a hvv v]
           simp -zetaDelta [hvv]
         rw [hself] at h
         contradiction
       · simp -zetaDelta only [if_neg huv] at h
         have huu : u < _a.length := by omega
         have hvv : v < _a.length := by omega
         have hle : _a[u] ≤ _a[v] := by
           rw [_e _a hvv u] at h
           simp -zetaDelta only [decide_eq_true_eq] at h
           rcases h with ⟨_,hle'⟩
           exact hle'
         have hne : _a[u] ≠ _a[v] := by
           intro heq
           exact huv ((List.Nodup.getElem_inj_iff hnd).1 heq)
         exact _go _ _ (lt_of_le_of_ne hle hne)
     · rcases h with ⟨hb,rfl,rfl⟩
       have h0 : 0 < _a.length := by omega
       have h1 : 1 < _a.length := by omega
       by_cases hs:2 ≤ s0
       · have _f0:=_z37 _f _a [] l0
           (l1 ++ l2 ++ suf) (by simpa -zetaDelta using hv) hp0 0 1 h0 h1
           (by simp -zetaDelta) (by simp -zetaDelta [hl0]; omega) (by omega)
         exact _f0
       · have hsle : s0 ≤ 1 := by omega
         obtain ⟨z,hz,hzle⟩:=_eN P _a[1]
         have hzl:z ∈ l0:=(_Q _f (_c P 0) z).2 hz
         have _fg : 0 < l0.length := by
           by_contra hn
           have hzlen : l0.length = 0 := by omega
           have hnil:l0=[]:=List.eq_nil_of_length_eq_zero hzlen
           simp -zetaDelta [hnil] at hzl
         have _ft:0 < l0.length:=_fg
         have hx : _a[0] = l0[0] := by
           simp -zetaDelta [hv,List.getElem_append,_ft]
         have _eX : _a[0] ∈ l0 := by
           rw [hx]
           exact List.getElem_mem _ft
         have heq:z=_a[0] :=
           _z38 l0 (by omega) hzl _eX
         rw [heq] at hzle
         have hne : _a[0] ≠ _a[1] := by
           intro he
           have:=(List.Nodup.getElem_inj_iff hnd).1 he
           omega
         exact _go _ _ (lt_of_le_of_ne hzle hne)
     · rcases h with ⟨hs,hb,rfl,rfl⟩
       have h1 : 1 < _a.length := by omega
       have h2 : 2 < _a.length := by omega
       exact _z37 _f _a [] l0
         (l1 ++ l2 ++ suf) (by simpa -zetaDelta using hv) hp0 1 2 h1 h2
         (by simp -zetaDelta) (by simp -zetaDelta [hl0, hs]) (by omega)
     · rcases h with ⟨hr1,hvlo,hvhi,rfl,_eO⟩
       have hvhi' : v < s0+s1:=lt_of_lt_of_le hvhi (min_le_right _ _)
       have ha : v - 1 < _a.length := by omega
       have hb : v < _a.length := by omega
       have hpre : l0.length ≤ v - 1 := by omega
       have hend : v < l0.length + l1.length := by omega
       have _f0:=_z37 (_E l0 _f)
         _a l0 l1 (l2 ++ suf) (by simpa -zetaDelta [List.append_assoc] using hv)
         hp1 (v - 1) v ha hb hpre hend (by omega)
       have heq:=_dR _a l0 (l1 ++ l2 ++ suf)
         (by simpa -zetaDelta [List.append_assoc] using hv) hnd (v - 1) v ha hb
         hpre (by omega) _eO.symm
       rcases _f0 with hlt | ⟨_,hp⟩
       · rw [heq] at hlt
         exact (lt_irrefl _ hlt).elim
       · exact hp
     · rcases h with ⟨hr2,hvlo,hvhi,rfl,_eO⟩
       have hvhi' : v < s0+s1+s2:=lt_of_lt_of_le hvhi (min_le_right _ _)
       have ha : v - 1 < _a.length := by omega
       have hb : v < _a.length := by omega
       have hpre : (l0 ++ l1).length ≤ v - 1 := by
         simp -zetaDelta only [List.length_append,hl0,hl1]
         omega
       have hend : v < (l0 ++ l1).length + l2.length := by
         simp -zetaDelta only [List.length_append,hl0,hl1,hl2]
         omega
       have _f0:=_z37 (_E (l0 ++ l1) _f)
         _a (l0 ++ l1) l2 suf (by simpa -zetaDelta [List.append_assoc] using hv)
         hp2 (v - 1) v ha hb hpre hend (by omega)
       have heq:=_dR _a (l0 ++ l1) (l2 ++ suf)
         (by simpa -zetaDelta [List.append_assoc] using hv) hnd (v - 1) v ha hb
         hpre (by omega) _eO.symm
       rcases _f0 with hlt | ⟨_,hp⟩
       · rw [heq] at hlt
         exact (lt_irrefl _ hlt).elim
       · exact hp
 try clear _eN _d0 _dR _bb _db
 have _bu {P : Type} [PartialOrder P] [Fintype P] (u v : P) (D : Finset P) (hu : u ∉ D) : F P u v D = 0 := by
  classical
  simp -zetaDelta [F,hu]
 have _d1 {P : Type} [PartialOrder P] [Fintype P] (u v : P) (D : Finset P) (hu : u ∈ D) (hv : v ∉ D) : F P u v D = W P D := by
  classical
  simp -zetaDelta [F,_eV,hu,hv]
 have _dt {P:Type} [PartialOrder P] [Fintype P]
     (u v:P) (huv:u ≠ v) (D:Finset P) :
   (by
     classical
     exact F P u v D =
       ∑ z ∈ D.filter (fun z => ∀ y ∈ D,z < y → False),
         (F P u v (D.erase z) +
           if z = u ∧ v ∉ D then W P (D.erase z) else 0)) := by
   classical
   by_cases hu:u ∈ D
   · by_cases hv:v ∈ D
     · rw [_gm P D u v huv hu hv]
       apply Finset.sum_congr rfl
       intro z hz
       simp -zetaDelta [hv]
     · rw [_d1 u v D hu hv,_fd P D ⟨u,hu⟩]
       apply Finset.sum_congr rfl
       intro z hz
       by_cases hzu:z=u
       · subst z
         have hnot : u ∉ D.erase u := by simp -zetaDelta
         simp -zetaDelta [_bu u v (D.erase u) hnot,hv]
       · have hue : u ∈ D.erase z := by
           simp -zetaDelta [hu,hzu,Ne.symm hzu]
         have hve : v ∉ D.erase z := by
           intro h
           exact hv (Finset.mem_of_mem_erase h)
         simp -zetaDelta [hzu,_d1 u v (D.erase z) hue hve]
   · rw [_bu u v D hu]
     symm
     apply Finset.sum_eq_zero
     intro z hz
     have hzu : z ≠ u := by
       intro h
       apply hu
       simpa -zetaDelta [h] using (Finset.mem_filter.mp hz).1
     have hue : u ∉ D.erase z := by
       intro h
       exact hu (Finset.mem_of_mem_erase h)
     simp -zetaDelta [hzu,_bu u v (D.erase z) hue]
 try clear _gm _d1
 have _ca {P : Type} [PartialOrder P] [Fintype P] (_a : List P) (_ah : _a.Nodup) (rps pds trs tds : List ℕ) (_gy : _w (_d _a) rps pds trs tds (fun i j => ∃ (hi : i < _a.length) (hj : j < _a.length), ¬ _a[i] ≤ _a[j] ∧ ¬ _a[j] ≤ _a[i])) (u v : ℕ) (hu : u < _a.length) (hv : v < _a.length) (huv : u ≠ v) : _gk _a u v 0 = 0 ∧ ∀ D ∈ _dc (_d _a) pds tds, _gk _a u v D = ∑ z ∈ (Finset.range _a.length).filter (fun z => D.testBit z = true ∧ Nat.land D (_b (_n _a) z) = 0), (_gk _a u v (Nat.xor D (Nat.shiftLeft 1 z)) + if z = u ∧ D.testBit v = false then _fV _a (Nat.xor D (Nat.shiftLeft 1 z)) else 0) := by
   try clear _bq _S _X _aK _aA _G _F _I _V _eI _fd _eV _b6 _b7 _cf _cg _cu _cv _af _aZ _df _dg _dp _dq _cT _cU _cR _cS _cL _cM _cA _cB _cX _cY _aU _c4 _c5 _at _p _q _r _c2 _c3 _az _cF _cG _b2 _b8 _b9 _cd _ce _cP _cQ _bx _bG _bH _bI _bJ _bs _ch _ci _ay _di _dj _c9 _da _co _cp _cZ _c0 _c1 _b3 _b4 _b5 _bj _dn _do _c7 _c8 _cH _cI _cJ _cK _bm _a1 _o _u _aD _W _K _am _B _dm _bz _R _ap _bL _bM _aG _ab _aI _v _t _bi _cb _T _M _D _bg _aX _bd _Z _H _aJ _al _bU _aT _ad _g _bf _aM _aS _ac _O _ao _ag _bE _aN _bp _L _dd _bF _aP _aQ _aR _aO _l _P _by _Q _a4 _aH _a5 _a3 _A _aB _ak _J _au _a0 _bP _bV _bN _bO _bt _aL _ai _as _aq _e _U _y _ar _cz _aW
   classical
   have _eO (M:Nat) (x:P) :
       x ∈ _aF _a M ↔
         ∃ i, ∃ hi : i < _a.length, M.testBit i = true ∧ _a[i] = x := by
     simp -zetaDelta only [_a8,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_range]
     constructor
     · rintro ⟨i,⟨hi,hb⟩,hm⟩
       refine ⟨i,hi,hb, ?_⟩
       have hm' : x = _a[i] := by simpa -zetaDelta [hi] using hm
       exact hm'.symm
     · rintro ⟨i,hi,hb,he⟩
       refine ⟨i,⟨hi,hb⟩, ?_⟩
       simpa -zetaDelta [hi] using he.symm
   have hentry (M i:Nat) (hi:i < _a.length) :
       _a[i] ∈ _aF _a M ↔ M.testBit i = true := by
     constructor
     · intro h
       obtain ⟨j,hj,hb,he⟩:=(_eO M _a[i]).1 h
       have hji:j=i:=_z39 _a _ah j i hj hi he
       simpa -zetaDelta [hji] using hb
     · intro hb
       exact (_eO M _a[i]).2 ⟨i,hi,hb,rfl⟩
   have hxor (M z i:Nat) :
       (Nat.xor M (Nat.shiftLeft 1 z)).testBit i =
         if i = z then !M.testBit i else M.testBit i := by
     change (M ^^^ (1 <<< z)).testBit i=_
     rw [Nat.testBit_xor,Nat.shiftLeft_eq]
     simp -zetaDelta only [one_mul,Nat.testBit_two_pow]
     by_cases h:i=z
     · subst i
       simp -zetaDelta
     · have hz:z ≠ i:=Ne.symm h
       simp -zetaDelta [h,hz]
   have herase (M z:Nat) (hz:z < _a.length) (hbz:M.testBit z=true) :
       _aF _a (Nat.xor M (Nat.shiftLeft 1 z)) =
         (_aF _a M).erase _a[z] := by
     apply Finset.ext
     intro x
     rw [Finset.mem_erase]
     constructor
     · intro hx
       obtain ⟨i,hi,hb,he⟩:=(_eO _ x).1 hx
       have hiz : i ≠ z := by
         intro e
         subst i
         rw [hxor] at hb
         simp -zetaDelta [hbz] at hb
       have hb' : M.testBit i = true := by
         rw [hxor] at hb
         simpa -zetaDelta [hiz] using hb
       refine ⟨?_,(_eO M x).2 ⟨i,hi,hb',he⟩⟩
       intro hxz
       exact hiz (_z39 _a _ah i z hi hz (he.trans hxz))
     · rintro ⟨hxz,hx⟩
       obtain ⟨i,hi,hb,he⟩:=(_eO M x).1 hx
       have hiz : i ≠ z := by
         intro e
         subst i
         exact hxz he.symm
       refine (_eO _ x).2 ⟨i,hi, ?_,he⟩
       rw [hxor]
       simpa -zetaDelta [hiz] using hb
   have hverts_ne : _a[u] ≠ _a[v] := by
     intro h
     exact huv (_z39 _a _ah u v hu hv h)
   have _gG : _aF _a 0 = ∅ := by
     simp -zetaDelta [_a8]
   constructor
   · simp -zetaDelta [_cj,hu,hv,_gG,_bu]
   · intro D hD
     have hland (z:Nat) (hz:z < _a.length) :
         Nat.land D (_b (_n _a) z)=0 ↔
           ∀ i (hi : i < _a.length), D.testBit i = true → ¬ _a[z] < _a[i] := by
       constructor
       · intro h i hi hb hlt
         have ho : (_b (_n _a) z).testBit i = true := by
           rw [_i _a hz]
           simp -zetaDelta [hi,hlt]
         have hh:=congrArg (fun n:Nat => n.testBit i) h
         change (D &&& _b (_n _a) z).testBit i =
           (0:Nat).testBit i at hh
         rw [Nat.testBit_and] at hh
         simp -zetaDelta [hb,ho] at hh
       · intro h
         apply Nat.eq_of_testBit_eq
         intro i
         change (D &&& _b (_n _a) z).testBit i =
           (0:Nat).testBit i
         rw [Nat.testBit_and]
         by_cases hi:i < _a.length
         · by_cases hb:D.testBit i=true
           · have hn:=h i hi hb
             have ho : (_b (_n _a) z).testBit i = false := by
               rw [_i _a hz]
               simp -zetaDelta [hi,hn]
             simp -zetaDelta [ho]
           · have hb' : D.testBit i = false := by
               cases he:D.testBit i <;> simp_all -zetaDelta
             simp -zetaDelta [hb']
         · rw [_i _a hz]
           simp -zetaDelta [hi]
     have hmax (z:Nat) (hz:z < _a.length) :
         _a[z] ∈ (_aF _a D).filter
             (fun x => ∀ y ∈ _aF _a D,x < y → False) ↔
           D.testBit z=true ∧
             Nat.land D (_b (_n _a) z) = 0 := by
       rw [Finset.mem_filter,hentry D z hz,hland z hz]
       constructor
       · rintro ⟨hb,hh⟩
         refine ⟨hb, ?_⟩
         intro i hi hbi hlt
         exact hh _a[i] ((hentry D i hi).2 hbi) hlt
       · rintro ⟨hb,hh⟩
         refine ⟨hb, ?_⟩
         intro y hy hlt
         obtain ⟨i,hi,hbi,he⟩:=(_eO D y).1 hy
         subst y
         exact hh i hi hbi hlt
     rw [_cj,dif_pos hu,dif_pos hv,_dt _a[u] _a[v] hverts_ne]
     symm
     refine Finset.sum_bij
       (fun z hz => _a[z]'(Finset.mem_range.mp (Finset.mem_filter.mp hz).1))
       ?_ ?_ ?_ ?_
     · intro z hz
       have hz' : z < _a.length:=Finset.mem_range.mp (Finset.mem_filter.mp hz).1
       exact (hmax z hz').2 (Finset.mem_filter.mp hz).2
     · intro i hi j hj he
       have hi' : i < _a.length:=Finset.mem_range.mp (Finset.mem_filter.mp hi).1
       have hj' : j < _a.length:=Finset.mem_range.mp (Finset.mem_filter.mp hj).1
       exact _z39 _a _ah i j hi' hj' he
     · intro x hx
       have _eX:x ∈ _aF _a D:=(Finset.mem_filter.mp hx).1
       obtain ⟨i,hi,hb,he⟩:=(_eO D x).1 _eX
       have hxi:_a[i] ∈ (_aF _a D).filter
           (fun z => ∀ y ∈ _aF _a D, z < y → False) := by
         simpa -zetaDelta [he] using hx
       have hm:=(hmax i hi).1 hxi
       refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,hm⟩, ?_⟩
       exact he
     · intro z hz
       have hz' : z < _a.length:=Finset.mem_range.mp (Finset.mem_filter.mp hz).1
       have hbz:D.testBit z=true:=(Finset.mem_filter.mp hz).2.1
       have heq : _a[z] = _a[u] ↔ z = u := by
         constructor
         · intro h
           exact _z39 _a _ah z u hz' hu h
         · intro h
           subst z
           rfl
       have hvnot : _a[v] ∉ _aF _a D ↔ D.testBit v = false := by
         rw [hentry D v hv]
         cases he:D.testBit v <;> simp -zetaDelta [he]
       simp -zetaDelta only [_cj,dif_pos hu,dif_pos hv,_fV,
         herase D z hz' hbz,heq,hvnot]
 try clear _bu _dt
 have _aC {P:Type} [PartialOrder P] [Fintype P]
     (_a:List P) (_ah:_a.Nodup) (_em:_a.length≤16)
     (m:ℕ) (q:P → Prop)
     (_bw:∀ k,m.testBit k=true ↔ ∃ hk:k < _a.length,q _a[k]) :
   _bZ m=({a:P | a ∈ _a∧q a}:Set P).ncard ∧
   (m=0 ↔ ({a:P | a ∈ _a∧q a}:Set P) = ∅) ∧
   (_be (_d _a) m=true ↔
     ∀ a ∈ ({x:P | x ∈ _a∧q x}:Set P),
       ∀ b ∈ ({x : P | x ∈ _a ∧ q x} : Set P), a ≤ b ∨ b ≤ a) := by
   classical
   have hhigh : ∀ k, 16 ≤ k → m.testBit k = false := by
     intro k hk
     cases hb:m.testBit k with
     | false => rfl
     | true =>
       obtain ⟨hi,_⟩:=(_bw k).mp hb
       omega
   have heq : m = m % 2 ^ 16 := by
     apply Nat.eq_of_testBit_eq
     intro k
     rw [Nat.testBit_mod_two_pow]
     by_cases hk:k < 16
     · simp -zetaDelta [hk]
     · have hb := hhigh k (by omega)
       simp -zetaDelta [hk,hb]
   have hm : m < 65536 := by
     have hp : 0 < 2 ^ 16 := by norm_num
     have hh:=Nat.mod_lt m hp
     rw [← heq] at hh
     norm_num at hh ⊢
     exact hh
   have _ez :
       _bZ m = ({a : P | a ∈ _a ∧ q a} : Set P).ncard := by
     rw [_a0 m hm,Set.ncard_eq_toFinset_card]
     have _ft (k:Nat)
         (hk:k ∈ (Finset.range 16).filter (fun k => m.testBit k=true)) :
         k < _a.length :=
       ((_bw k).mp (Finset.mem_filter.mp hk).2).choose
     refine Finset.card_bij (fun k hk => _a[k]'(_ft k hk)) ?_ ?_ ?_
     · intro k hk
       have hb:m.testBit k=true:=(Finset.mem_filter.mp hk).2
       obtain ⟨hi,hq⟩:=(_bw k).mp hb
       rw [Set.Finite.mem_toFinset]
       exact ⟨List.getElem_mem hi,hq⟩
     · intro i hii j hji hij
       exact _ah.getElem_inj_iff.mp hij
     · intro a ha
       rw [Set.Finite.mem_toFinset] at ha
       have ha' : a ∈ _a∧q a:=ha
       obtain ⟨k,hk,hka⟩:=List.mem_iff_getElem.mp ha'.1
       have hq : q _a[k] := by simpa -zetaDelta [hka] using ha'.2
       have hb:m.testBit k=true:=(_bw k).mpr ⟨hk,hq⟩
       refine ⟨k, ?_, ?_⟩
       · apply Finset.mem_filter.mpr
         exact ⟨Finset.mem_range.mpr (by omega), hb⟩
       · exact hka
   refine ⟨_ez, ?_, ?_⟩
   · constructor
     · intro hz
       ext a
       simp -zetaDelta only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
       rintro ⟨ha,hq⟩
       obtain ⟨k,hk,hka⟩:=List.mem_iff_getElem.mp ha
       have hq' : q _a[k] := by simpa -zetaDelta [hka] using hq
       have hb:=(_bw k).mpr ⟨hk,hq'⟩
       simp -zetaDelta [hz] at hb
     · intro hz
       apply Nat.eq_of_testBit_eq
       intro k
       by_cases hb:m.testBit k=true
       · obtain ⟨hk,hq⟩:=(_bw k).mp hb
         have ha:_a[k] ∈ ({a:P | a ∈ _a∧q a}:Set P) :=
           ⟨List.getElem_mem hk,hq⟩
         rw [hz] at ha
         exact False.elim ha
       · have hf : m.testBit k = false := by
           cases h:m.testBit k with
           | false => rfl
           | true => exact False.elim (hb h)
         simp -zetaDelta [hf]
   · rw [_Z]
     simp -zetaDelta only [_g]
     constructor
     · intro hc a ha b hb
       obtain ⟨i,hi,hia⟩:=List.mem_iff_getElem.mp ha.1
       obtain ⟨j,hj,hjb⟩:=List.mem_iff_getElem.mp hb.1
       have hqi : q _a[i] := by simpa -zetaDelta [hia] using ha.2
       have hqj : q _a[j] := by simpa -zetaDelta [hjb] using hb.2
       by_cases hij:i=j
       · subst j
         left
         rw [← hia, ← hjb]
       · have hmi:=(_bw i).mpr ⟨hi,hqi⟩
         have hmj:=(_bw j).mpr ⟨hj,hqj⟩
         rcases hc i hi j hj hmi hmj hij with h | h
         · left
           have hr : ∃ hk : i < _a.length, _a[i] ≤ _a[j] := by
             have ht:=h
             rw [_e _a hj i] at ht
             simpa -zetaDelta only [decide_eq_true_eq] using ht
           obtain ⟨_,hr⟩:=hr
           simpa -zetaDelta [hia,hjb] using hr
         · right
           have hr : ∃ hk : j < _a.length, _a[j] ≤ _a[i] := by
             have ht:=h
             rw [_e _a hi j] at ht
             simpa -zetaDelta only [decide_eq_true_eq] using ht
           obtain ⟨_,hr⟩:=hr
           simpa -zetaDelta [hia,hjb] using hr
     · intro hc i hi j hj hmi hmj hij
       have hqi:q _a[i]:=((_bw i).mp hmi).choose_spec
       have hqj:q _a[j]:=((_bw j).mp hmj).choose_spec
       have hai:_a[i] ∈ ({x:P | x ∈ _a∧q x}:Set P) :=
         ⟨List.getElem_mem hi,hqi⟩
       have haj:_a[j] ∈ ({x:P | x ∈ _a∧q x}:Set P) :=
         ⟨List.getElem_mem hj,hqj⟩
       rcases hc _a[i] hai _a[j] haj with h | h
       · left
         rw [_e _a hj i]
         simp -zetaDelta only [decide_eq_true_eq]
         exact ⟨hi,h⟩
       · right
         rw [_e _a hi j]
         simp -zetaDelta only [decide_eq_true_eq]
         exact ⟨hj,h⟩
 try clear _a0
 have _bT (n full:Nat) (_bh below outL rps pds trs tds:List Nat)
     (_fO:outL.length=n) (i j:Nat) (hi:i < n+_bh.length) :
   let no' := (_br n full 0 _bh below outL rps pds trs tds).2.1
   (_b no' i).testBit j =
     if i < n then
       ((_b outL i).testBit j ||
         decide (n ≤ j∧j < n+_bh.length∧(_b _bh (j - n)).testBit i=true))
     else false := by
   try clear _bq _S _X _ca _aK _aA _G _F _I _V _eI _fd _cj _eV _b6 _b7 _cu _cv _af _aZ _df _dg _dp _dq _cT _cU _cR _cS _cL _cM _cA _cB _cX _cY _aU _c4 _c5 _at _c2 _c3 _az _cF _cG _b2 _b8 _b9 _cd _ce _cP _cQ _bx _bG _bH _bI _bJ _bs _a8 _ch _ci _ay _di _dj _c9 _da _co _cp _cZ _c0 _c1 _b3 _b4 _b5 _bj _dn _do _c7 _c8 _cH _cI _cJ _cK _bm _a1 _o _u _aD _W _K _am _B _dm _bz _R _ap _bL _bM _aI _t _bi _T _M _D _bg _aX _bd _Z _H _aJ _al _bU _aT _ad _g _bf _aM _aS _ac _O _ao _ag _aN _bp _aC _L _dd _bF _aP _aQ _aR _aO _l _P _by _Q _a4 _aH _a5 _a3 _A _aB _ak _J _au _bP _bV _bN _bO _bt _aL _ai _as _aq _e _U _i _y _ar _cz _aW
   have aux (ms:List Nat) :
       ∀ (r:Nat) (nb no rps pds trs tds:List Nat),
         no.length=n+r →
         (∀ k,n ≤ k → k < n+r → _b no k=0) →
         i < n+r+ms.length →
         (_b (_br n full r ms nb no rps pds trs tds).2.1 i).testBit j =
           if i < n then
             ((_b no i).testBit j ||
               decide (n+r ≤ j∧j < n+r+ms.length ∧
                 (_b ms (j - (n+r))).testBit i=true))
           else false := by
     induction ms with
     | nil =>
       intro r nb no rps pds trs tds _ba _gG hi
       by_cases hin:i < n
       · have hf:¬ (n+r ≤ j∧j < n+r+([]:List Nat).length ∧
             (_b [] (j - (n + r))).testBit i = true) := by
           simp only [List.length_nil,Nat.add_zero]
           omega
         simp only [_cf,_cg,Prod.fst,Prod.snd,hin, ↓reduceIte,
           hf,decide_false,Bool.or_false]
       · have hni : n ≤ i := by omega
         have hir : i < n + r := by simpa using hi
         simp [_cf,_cg,hin,_gG i hni hir]
     | cons m ms ih =>
       intro r nb no rps pds trs tds _ba _gG hi
       let bit := Nat.shiftLeft 1 (n + r)
       let no1 := _b0 m bit (no.take n) ++ (no.drop n ++ [0])
       have htake : (no.take n).length = n := by
         simp [List.length_take, _ba, Nat.min_eq_left (by omega : n ≤ n + r)]
       have hdrop : (no.drop n).length = r := by
         simp [List.length_drop,_ba]
       have hup : (_b0 m bit (no.take n)).length = n := by
         rw [_bE,htake]
       have hlen1 : no1.length = n + (r + 1) := by
         simp [no1,hup,hdrop]
       have hzero1 : ∀ k, n ≤ k → k < n + (r + 1) → _b no1 k = 0 := by
         intro k hnk hk
         have hkfirst : (_b0 m bit (no.take n)).length ≤ k := by
           simpa [hup] using hnk
         change _b (_b0 m bit (no.take n) ++ (no.drop n ++ [0])) k=0
         rw [_ab _ _ _ hkfirst,hup]
         by_cases hkr:k < n+r
         · have hkd : k - n < (no.drop n).length := by
             rw [hdrop]
             omega
           rw [_aG _ _ _ hkd]
           have hget : _b (no.drop n) (k - n) = _b no k := by
             rw [_v _ _ hkd,
               _v _ _ (by omega : k < no.length)]
             simp only [List.getElem_drop]
             congr 1
             omega
           rw [hget,_gG k hnk hkr]
         · have hkeq : k = n + r := by omega
           subst k
           have hkd : (no.drop n).length ≤ n + r - n := by
             rw [hdrop]
             omega
           rw [_ab _ _ _ hkd]
           have _ft : n + r - n - (no.drop n).length = 0 := by
             rw [hdrop]
             omega
           rw [_ft]
           rfl
       have _bw (hin:i < n) :
           (_b no1 i).testBit j =
             ((_b no i).testBit j ||
               (m.testBit i && decide (j = n + r))) := by
         have hiup : i < (_b0 m bit (no.take n)).length := by
           simpa [hup] using hin
         have hitake : i < (no.take n).length := by
           simpa [htake] using hin
         have hget : _b (no.take n) i = _b no i := by
           have h:=_aG (no.take n) (no.drop n) i hitake
           simpa using h.symm
         change (_b (_b0 m bit (no.take n) ++ (no.drop n ++ [0])) i).testBit j=_
         rw [_aG _ _ _ hiup,
           _cb _ _ _ _ hitake,hget]
         by_cases hm:m.testBit i=true
         · simp only [hm,Bool.true_eq, ↓reduceIte,Bool.true_and]
           change ((_b no i) ||| bit).testBit j=_
           rw [Nat.testBit_or]
           simp [bit,Nat.shiftLeft_eq,Nat.testBit_two_pow,eq_comm]
         · have hm' : m.testBit i = false := by
             cases h:m.testBit i <;> simp_all
           simp [hm']
       rcases htr:_z bit
           (Nat.lor m bit)
           (Nat.lor (Nat.xor full m)
             (Nat.shiftLeft ((Nat.shiftLeft 1 r) - 1) n))
           0 nb rps pds trs tds with ⟨nrps,npds,ntrs,ntds⟩
       simp only [_cf,_cg]
       rw [show _z (Nat.shiftLeft 1 (n+r))
           (Nat.lor m (Nat.shiftLeft 1 (n+r)))
           (Nat.lor (Nat.xor full m)
             (Nat.shiftLeft ((Nat.shiftLeft 1 r) - 1) n))
           0 nb rps pds trs tds=(nrps,npds,ntrs,ntds) from htr]
       simp only [Prod.fst,Prod.snd,List.append_assoc]
       change (_b (_br n full (r+1) ms
         (nb ++ [Nat.lor m bit]) no1 nrps npds ntrs ntds).2.1 i).testBit j=_
       rw [ih (r + 1) _ no1 nrps npds ntrs ntds hlen1 hzero1 (by
         simp only [List.length_cons] at hi
         omega)]
       by_cases hin:i < n
       · simp only [hin, ↓reduceIte,_bw hin]
         by_cases hj1:j < n+r
         · have hj2 : j ≠ n + r := by omega
           have ha : ¬ (n + r ≤ j) := by omega
           have hb : ¬ (n + (r + 1) ≤ j) := by omega
           simp [hj2,ha,hb]
         · by_cases hj2:j=n+r
           · subst j
             have hb : ¬ (n + (r + 1) ≤ n + r) := by omega
             have hc : n + r < n + r + (m :: ms).length := by simp
             simp [hb,hc,_p,_q,_r]
           · have hj3 : n + r < j := by omega
             have hj4 : n + (r + 1) ≤ j := by omega
             have _dU : j - (n + r) = (j - (n + (r + 1))) + 1 := by omega
             have heq :
                 (n+(r+1) ≤ j∧j < n+(r+1)+ms.length ∧
                     (_b ms (j - (n+(r+1)))).testBit i=true) ↔
                 (n+r ≤ j∧j < n+r+(m :: ms).length ∧
                     (_b (m :: ms) (j - (n + r))).testBit i = true) := by
               constructor
               · rintro ⟨ha,hb,hc⟩
                 refine ⟨by omega, ?_, ?_⟩
                 · simp only [List.length_cons]
                   omega
                 · simpa only [_dU,_p,_q,_r] using hc
               · rintro ⟨ha,hb,hc⟩
                 refine ⟨by omega, ?_, ?_⟩
                 · simp only [List.length_cons] at hb
                   omega
                 · simpa only [_dU,_p,_q,_r] using hc
             have hd :
                 decide (n+(r+1) ≤ j∧j < n+(r+1)+ms.length ∧
                     (_b ms (j - (n+(r+1)))).testBit i=true) =
                 decide (n+r ≤ j∧j < n+r+(m :: ms).length ∧
                     (_b (m :: ms) (j - (n + r))).testBit i = true) := by
               by_cases h:n+(r+1) ≤ j∧j < n+(r+1)+ms.length ∧
                   (_b ms (j - (n+(r+1)))).testBit i=true
               · rw [decide_eq_true h,decide_eq_true (heq.mp h)]
               · rw [decide_eq_false h,decide_eq_false (fun hp => h (heq.mpr hp))]
             rw [decide_eq_false hj2,Bool.and_false,Bool.or_false,hd]
       · simp [hin]
   simpa using aux _bh 0 below outL rps pds trs tds _fO
     (by
       intro k hk hk'
       omega)
     (by simpa using hi)
 try clear _cb _bE
 have _aY {P:Type} [PartialOrder P]
     (hno_bit:∀ (n full:Nat) (_bh below outL rps pds trs tds:List Nat),
       outL.length=n → ∀ i j,i < n+_bh.length →
       (_b (_br n full 0 _bh below outL rps pds trs tds).2.1 i).testBit j =
         if i < n then
           ((_b outL i).testBit j ||
             decide (n ≤ j∧j < n+_bh.length∧(_b _bh (j - n)).testBit i=true))
         else false)
     (prev nxt:List P)
     (_dv:∀ u ∈ prev, ∀ w ∈ nxt, ¬ w ≤ u)
     (_dw:∀ i (hi:i < nxt.length) j (hj:j < nxt.length),i ≠ j → ¬ nxt[i] ≤ nxt[j])
     (rps pds trs tds:List ℕ) :
   let n := prev.length
   let full := (Nat.shiftLeft 1 n) - 1
   let _bh := nxt.map (_m prev)
   let res := _br n full 0 _bh (_d prev) (_n prev) rps pds trs tds
   res.1=_d (prev ++ nxt) ∧
   res.2.1 = _n (prev ++ nxt) := by
   classical
   let n := prev.length
   let full := (Nat.shiftLeft 1 n) - 1
   let _bh := nxt.map (_m prev)
   let res := _br n full 0 _bh (_d prev)
     (_n prev) rps pds trs tds
   change res.1=_d (prev ++ nxt) ∧
     res.2.1=_n (prev ++ nxt)
   have hc : _bh.length = nxt.length := by simp -zetaDelta [_bh]
   have hlen1 : res.1.length = (prev ++ nxt).length := by
     simp -zetaDelta [res,_bm,_g,hc,n]
   have hlen2 : res.2.1.length = (prev ++ nxt).length := by
     have h:=_a1 n full 0 _bh (_d prev)
       (_n prev) rps pds trs tds (by simp -zetaDelta [_ao, n])
     simpa -zetaDelta [res,hc,n] using h
   constructor
   · apply List.ext_getElem
     · simpa -zetaDelta [_g] using hlen1
     · intro i hi₁ hi₂
       have hi : i < n + nxt.length := by
         simpa -zetaDelta [_g,n] using hi₂
       have hiall : i < prev.length + nxt.length := by
         simpa -zetaDelta [n] using hi
       rw [← _v res.1 i hi₁,
         ← _v (_d (prev ++ nxt)) i hi₂]
       apply Nat.eq_of_testBit_eq
       intro j
       rw [_e (prev ++ nxt)
         (by simpa -zetaDelta [n] using hi) j]
       by_cases hip:i < n
       · have hip' : i < prev.length := by simpa -zetaDelta [n] using hip
         have _hn : _b res.1 i = _b (_d prev) i := by
           rw [show res.1 =
             _d prev ++
               (List.range _bh.length).map
                 (fun k => Nat.lor (_b _bh k)
                   (Nat.shiftLeft 1 (n + (0 + k)))) from by
               simpa -zetaDelta [res] using
                 _bm n full 0 _bh (_d prev)
                   (_n prev) rps pds trs tds]
           apply _aG
           simpa -zetaDelta [_g,n] using hip
         rw [_hn,_e prev hip' j]
         by_cases hjp:j < n
         · have hjp' : j < prev.length := by simpa -zetaDelta [n] using hjp
           have _d2 : j < prev.length + nxt.length := by omega
           simp -zetaDelta [List.getElem_append_left,hip',hjp',_d2]
         · have hjge : prev.length ≤ j := by
             dsimp [n] at hjp
             omega
           by_cases hj:j < n+nxt.length
           · have _d2 : j < prev.length + nxt.length := by simpa -zetaDelta [n] using hj
             have hjn : j - n < nxt.length := by omega
             have _ep:¬ nxt[j - n] ≤ prev[i] :=
               _dv prev[i] (List.getElem_mem hip')
                 nxt[j - n] (List.getElem_mem hjn)
             simp -zetaDelta [List.getElem_append_left,List.getElem_append_right,
               hip',hjge,_d2,_ep,n] at *
           · have _d2 : ¬ j < prev.length + nxt.length := by simpa -zetaDelta [n] using hj
             simp -zetaDelta [hip',hjge,_d2]
       · have hige : prev.length ≤ i := by
           dsimp [n] at hip
           omega
         have hin : i - n < nxt.length := by omega
         have _gP:_b res.1 i =
             Nat.lor (_b _bh (i - n)) (Nat.shiftLeft 1 i) := by
           rw [show res.1 =
             _d prev ++
               (List.range _bh.length).map
                 (fun k => Nat.lor (_b _bh k)
                   (Nat.shiftLeft 1 (n + (0 + k)))) from by
               simpa -zetaDelta [res] using
                 _bm n full 0 _bh (_d prev)
                   (_n prev) rps pds trs tds]
           rw [_ab _ _ i (by
             simpa -zetaDelta [_g] using hige)]
           have hk : i - (_d prev).length < (List.range _bh.length).length := by
             simp -zetaDelta only [_g,List.length_range]
             rw [hc]
             simpa -zetaDelta [n] using hin
           rw [_bi _ _ _ hk]
           simp -zetaDelta only [List.getElem_range,_g]
           have heq : n + (0 + (i - prev.length)) = i := by
             dsimp [n] at hip ⊢
             omega
           rw [heq]
         rw [_gP]
         change ((_b _bh (i - n)) ||| (Nat.shiftLeft 1 i)).testBit j=_
         rw [Nat.testBit_or]
         have _gW : _b _bh (i - n) = _m prev nxt[i - n] := by
           dsimp [_bh]
           rw [_bi _ _ _ hin]
         rw [_gW]
         by_cases hjp:j < n
         · have hjp' : j < prev.length := by simpa -zetaDelta [n] using hjp
           have _d2 : j < prev.length + nxt.length := by omega
           have _ep:¬ nxt[i - n] ≤ prev[j] :=
             _dv prev[j] (List.getElem_mem hjp')
               nxt[i - n] (List.getElem_mem hin)
           have _f0:prev[j] ≤ nxt[i - n] ↔ prev[j] < nxt[i - n] :=
             ⟨fun h => lt_of_le_of_ne h (fun he => _ep (le_of_eq he.symm)),
               le_of_lt⟩
           simp -zetaDelta only [n] at _f0
           simp -zetaDelta [_y,List.getElem_append_left,
             List.getElem_append_right,Nat.shiftLeft_eq,Nat.testBit_two_pow,
             hige,hjp',hiall,_d2,_f0,n] <;> omega
         · have hjge : prev.length ≤ j := by
             dsimp [n] at hjp
             omega
           by_cases hj:j < n+nxt.length
           · have _d2 : j < prev.length + nxt.length := by simpa -zetaDelta [n] using hj
             have hjn : j - n < nxt.length := by omega
             have _f0 : nxt[j - n] ≤ nxt[i - n] ↔ j = i := by
               constructor
               · intro h
                 by_contra hne
                 exact _dw (j - n) hjn (i - n) hin
                   (by omega) h
               · intro h
                 subst j
                 exact le_rfl
             simp -zetaDelta [_y,List.getElem_append_right,
               Nat.shiftLeft_eq,Nat.testBit_two_pow,
               hige,hjge,hiall,_d2,_f0,n,eq_comm] <;> omega
           · have _d2 : ¬ j < prev.length + nxt.length := by simpa -zetaDelta [n] using hj
             simp -zetaDelta [_y,Nat.shiftLeft_eq,Nat.testBit_two_pow,
               hige,hjge,hiall,_d2,n] <;> omega
   · apply List.ext_getElem
     · simpa -zetaDelta [_ao] using hlen2
     · intro i hi₁ hi₂
       have hi : i < n + nxt.length := by
         simpa -zetaDelta [_ao,n] using hi₂
       have hiall : i < prev.length + nxt.length := by
         simpa -zetaDelta [n] using hi
       rw [← _v res.2.1 i hi₁,
         ← _v (_n (prev ++ nxt)) i hi₂]
       apply Nat.eq_of_testBit_eq
       intro j
       have _fO:=hno_bit n full _bh (_d prev)
         (_n prev) rps pds trs tds
         (by simp -zetaDelta [_ao, n]) i j (by simpa -zetaDelta [hc] using hi)
       change (_b res.2.1 i).testBit j=_ at _fO
       rw [_fO,_i (prev ++ nxt)
         (by simpa -zetaDelta [n] using hi) j]
       by_cases hip:i < n
       · have hip' : i < prev.length := by simpa -zetaDelta [n] using hip
         simp -zetaDelta only [hip,if_true]
         rw [_i prev hip' j]
         by_cases hjp:j < n
         · have hjp' : j < prev.length := by simpa -zetaDelta [n] using hjp
           have _d2 : j < prev.length + nxt.length := by omega
           simp -zetaDelta [List.getElem_append_left,hip',hjp',_d2,hc,n]
         · have hjge : prev.length ≤ j := by
             dsimp [n] at hjp
             omega
           by_cases hj:j < n+nxt.length
           · have _d2 : j < prev.length + nxt.length := by simpa -zetaDelta [n] using hj
             have hjn : j - n < nxt.length := by omega
             have _gW : _b _bh (j - n) = _m prev nxt[j - n] := by
               dsimp [_bh]
               rw [_bi _ _ _ hjn]
             rw [_gW]
             simp -zetaDelta [_y,List.getElem_append_left,
               List.getElem_append_right,hip',hjge,_d2,hc,n]
           · have _d2 : ¬ j < prev.length + nxt.length := by simpa -zetaDelta [n] using hj
             simp -zetaDelta [hip',hjge,_d2,hc,n]
       · have hige : prev.length ≤ i := by
           dsimp [n] at hip
           omega
         simp -zetaDelta only [hip,if_false]
         have hin : i - n < nxt.length := by omega
         by_cases hjp:j < n
         · have hjp' : j < prev.length := by simpa -zetaDelta [n] using hjp
           have _d2 : j < prev.length + nxt.length := by omega
           have _ep:¬ nxt[i - n] ≤ prev[j] :=
             _dv prev[j] (List.getElem_mem hjp')
               nxt[i - n] (List.getElem_mem hin)
           have hlt:¬ nxt[i - n] < prev[j]:=fun h => _ep h.le
           simp -zetaDelta [List.getElem_append_left,List.getElem_append_right,
             hige,hjp',hiall,_d2,hlt,n]
         · have hjge : prev.length ≤ j := by
             dsimp [n] at hjp
             omega
           by_cases hj:j < n+nxt.length
           · have _d2 : j < prev.length + nxt.length := by simpa -zetaDelta [n] using hj
             have hjn : j - n < nxt.length := by omega
             have hlt : ¬ nxt[i - n] < nxt[j - n] := by
               by_cases hij:i=j
               · subst j
                 exact lt_irrefl _
               · intro h
                 exact _dw (i - n) hin (j - n) hjn
                   (by omega) h.le
             simp -zetaDelta [List.getElem_append_right,
               hige,hjge,hiall,_d2,hlt,n]
           · have _d2 : ¬ j < prev.length + nxt.length := by simpa -zetaDelta [n] using hj
             simp -zetaDelta [hige,hjge,hiall,_d2,n]
 try clear _bm _a1
 have _cx {P:Type} [PartialOrder P] [Fintype P]
     (prev nxt:List P)
     (_ah:(prev ++ nxt).Nodup)
     (_dv:∀ u ∈ prev, ∀ w ∈ nxt, ¬ w ≤ u)
     (_d8:∀ x:P,({y:P | ¬ x ≤ y ∧ ¬ y ≤ x}:Set P).ncard≤6) :
   let n := prev.length
   let full := (Nat.shiftLeft 1 n) - 1
   let _bh := nxt.map (_m prev)
   _bh.foldl (fun acc m =>
     match acc with
     | none => none
     | some il => _dK (Nat.xor full m) il) (some (_aa prev)) =
     some ((_aa (prev ++ nxt)).take n) := by
   classical
   let n := prev.length
   let full := (Nat.shiftLeft 1 n) - 1
   let state := fun done : List P => (_aa (prev ++ done)).take n
   have _ba (done : List P) : (state done).length = n := by
     simp -zetaDelta [state,n,_ac]
   have _f8 (done:List P) (hd:(prev ++ done).Nodup)
       (i:Nat) (hi:i < n) :
       _b (state done) i =
         ({z:P | z ∈ prev ++ done ∧
           ¬ prev[i] ≤ z ∧ ¬ z ≤ prev[i]} : Set P).ncard := by
     have hi' : i < prev.length:=hi
     have hij : i < (prev ++ done).length := by
       simp -zetaDelta only [List.length_append]
       omega
     have hi'' : i < (_aa (prev ++ done)).length := by
       simpa -zetaDelta [_ac] using hij
     have ht : _b (state done) i = _b (_aa (prev ++ done)) i := by
       rw [_v _ _ (by rw [_ba]; exact hi),
         _v _ _ hi'']
       simp -zetaDelta [state,hi]
     rw [ht,_t (prev ++ done) hd hij]
     simp -zetaDelta only [List.getElem_append_left hi']
   have _d7 (i : Nat) (hi : i < n) : full.testBit i = true := by
     simp -zetaDelta [full,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hi]
   have step (done:List P) (w:P)
       (hdw:(prev ++ (done ++ [w])).Nodup)
       (hb:∀ u ∈ prev, ¬ w ≤ u) :
       _dK (Nat.xor full (_m prev w)) (state done) =
         some (state (done ++ [w])) := by
     have hd : (prev ++ done).Nodup := by
       have h : ((prev ++ done) ++ [w]).Nodup := by
         simpa -zetaDelta [List.append_assoc] using hdw
       exact (List.nodup_append.mp h).1
     have hw : w ∉ prev ++ done := by
       have h : ((prev ++ done) ++ [w]).Nodup := by
         simpa -zetaDelta [List.append_assoc] using hdw
       have hdj:=(List.nodup_append.mp h).2.2
       intro hm
       exact hdj w hm w (by simp -zetaDelta) rfl
     apply (_aW _ _ _).2
     refine ⟨by simp -zetaDelta [_ba], ?_⟩
     intro i hi
     have hi' : i < n := by simpa -zetaDelta [_ba] using hi
     have hip:i < prev.length:=hi'
     have _ep:¬ w ≤ prev[i]:=hb _ (List.getElem_mem hip)
     have _bw :
         (Nat.xor full (_m prev w)).testBit i=true ↔
           ¬ prev[i] ≤ w ∧ ¬ w ≤ prev[i] := by
       change (full ^^^ _m prev w).testBit i=true ↔ _
       rw [Nat.testBit_xor,_d7 i hi',_y]
       simp -zetaDelta [hip,_ep,lt_iff_le_not_ge]
     let S : Set P :=
       {z | z ∈ prev ++ done ∧ ¬ prev[i] ≤ z ∧ ¬ z ≤ prev[i]}
     let T : Set P :=
       {z | z ∈ prev ++ (done ++ [w]) ∧ ¬ prev[i] ≤ z ∧ ¬ z ≤ prev[i]}
     have hwS : w ∉ S := by
       intro h
       exact hw h.1
     have hcount :
         T.ncard=S.ncard +
           (if (Nat.xor full (_m prev w)).testBit i then 1 else 0) := by
       by_cases hc:¬ prev[i] ≤ w ∧ ¬ w ≤ prev[i]
       · have hbt:(Nat.xor full (_m prev w)).testBit i=true :=
           _bw.mpr hc
         have _hd : T = insert w S := by
           ext z
           simp -zetaDelta only [T,S,Set.mem_setOf_eq,Set.mem_insert_iff,
             List.mem_append,List.mem_singleton]
           constructor
           · rintro ⟨hz,hz₁,hz₂⟩
             rcases hz with hz | hz
             · exact Or.inr ⟨Or.inl hz,hz₁,hz₂⟩
             · rcases hz with hz | rfl
               · exact Or.inr ⟨Or.inr hz,hz₁,hz₂⟩
               · exact Or.inl rfl
           · rintro (rfl | ⟨hz,hz₁,hz₂⟩)
             · exact ⟨Or.inr (Or.inr rfl),hc.1,hc.2⟩
             · exact ⟨by rcases hz with hz | hz
                         · exact Or.inl hz
                         · exact Or.inr (Or.inl hz),hz₁,hz₂⟩
         rw [_hd,Set.ncard_insert_of_notMem hwS,hbt]
         simp -zetaDelta
       · have hbt : (Nat.xor full (_m prev w)).testBit i = false := by
           cases he:(Nat.xor full (_m prev w)).testBit i with
           | false => rfl
           | true => exact False.elim (hc (_bw.mp he))
         have _hd : T = S := by
           ext z
           simp -zetaDelta only [T,S,Set.mem_setOf_eq,List.mem_append,
             List.mem_singleton]
           constructor
           · rintro ⟨hz,hz₁,hz₂⟩
             rcases hz with hz | hz
             · exact ⟨Or.inl hz,hz₁,hz₂⟩
             · rcases hz with hz | rfl
               · exact ⟨Or.inr hz,hz₁,hz₂⟩
               · exact False.elim (hc ⟨hz₁,hz₂⟩)
           · rintro ⟨hz,hz₁,hz₂⟩
             exact ⟨by rcases hz with hz | hz
                       · exact Or.inl hz
                       · exact Or.inr (Or.inl hz),hz₁,hz₂⟩
         rw [_hd,hbt]
         simp -zetaDelta
     have _cl : T.ncard ≤ 6 := by
       calc
         T.ncard≤({z:P | ¬ prev[i] ≤ z ∧ ¬ z ≤ prev[i]}:Set P).ncard :=
           Set.ncard_le_ncard (by intro z hz; exact ⟨hz.2.1, hz.2.2⟩)
             (Set.toFinite _)
         _≤6:=_d8 prev[i]
     constructor
     · rw [_f8 (done ++ [w]) hdw i hi',_f8 done hd i hi']
       exact hcount
     · rw [_f8 (done ++ [w]) hdw i hi']
       exact _cl
   have go :
       ∀ (ws done:List P),
         (prev ++ (done ++ ws)).Nodup →
         (∀ u ∈ prev, ∀ w ∈ ws, ¬ w ≤ u) →
         (ws.map (_m prev)).foldl
           (fun acc m =>
             match acc with
             | none => none
             | some il => _dK (Nat.xor full m) il)
           (some (state done)) = some (state (done ++ ws)) := by
     intro ws
     induction ws with
     | nil =>
         intro done hd hb
         simp -zetaDelta
     | cons w ws ih =>
         intro done hd hb
         have hdw : (prev ++ (done ++ [w])).Nodup := by
           have h : ((prev ++ (done ++ [w])) ++ ws).Nodup := by
             simpa -zetaDelta [List.append_assoc] using hd
           exact (List.nodup_append.mp h).1
         have hbw : ∀ u ∈ prev, ¬ w ≤ u := by
           intro u hu
           exact hb u hu w (by simp -zetaDelta)
         have hdr : (prev ++ ((done ++ [w]) ++ ws)).Nodup := by
           simpa -zetaDelta [List.append_assoc] using hd
         have hbr : ∀ u ∈ prev, ∀ v ∈ ws, ¬ v ≤ u := by
           intro u hu v hv
           exact hb u hu v (by simp -zetaDelta [hv])
         simp -zetaDelta only [List.map_cons,List.foldl_cons]
         rw [step done w hdw hbw]
         simpa -zetaDelta [List.append_assoc] using ih (done ++ [w]) hdr hbr
   have h := go nxt [] (by simpa -zetaDelta using _ah) _dv
   have htake : (_aa prev).take prev.length = _aa prev := by
     simp -zetaDelta [← _ac prev]
   simpa -zetaDelta [n,full,state,htake] using h
 try clear _aW
 have _an (P:Type) [PartialOrder P] [Fintype P]
     (_dJ:∀ (_a:List P),_a.Nodup → _a.length≤16 →
       ∀ (m:ℕ) (q:P → Prop),
       (∀ k,m.testBit k=true ↔ ∃ hk:k < _a.length,q _a[k]) →
       _bZ m=({a:P | a ∈ _a∧q a}:Set P).ncard ∧
       (m=0 ↔ ({a:P | a ∈ _a∧q a}:Set P) = ∅) ∧
       (_be (_d _a) m=true ↔
         ∀ a ∈ ({x:P | x ∈ _a∧q x}:Set P),
           ∀ b ∈ ({x:P | x ∈ _a∧q x}:Set P),a ≤ b∨b ≤ a))
     (_du :
       let cnt (_ck : List (P × P)) :=
         Nat.card {σ : P ≃ Fin (Fintype.card P) //
           (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _ck, σ c.1 < σ c.2}
       ¬ (∃ x y u v:P,x ≠ y∧u ≠ v ∧
         ∀ p ∈ [(x,y),(y,x)], ∀ q ∈ [(u,v),(v,u)],
           cnt [p]+cnt [p,q] ≤ cnt []))
     (_f:P → P → Prop)
     (_fg:0 < count P [])
     (_fw:∀ x y:P,_f x y ↔ 2 * count P [] < 3 * count P [(x,y)])
     (_go:∀ x y:P,x < y → _f x y)
     (_gh:∀ x:P, ¬ _f x x)
     (_ct:∀ x y z:P,_f x y → _f y z → _f x z)
     (r _j:ℕ)
     (_em:(_h P _f r).length≤16)
     (_bY:_j≤(_h P _f r).length)
     (hbMem:∀ i (hi:i < _j),
       (_h P _f r)[i]'(Nat.lt_of_lt_of_le hi _bY) ∈ _bo P r)
     (perm:List ℕ)
     (_fQ:perm.Nodup)
     (hperm_mem:∀ v ∈ perm,v < _j)
     (hperm_ord:∀ u (hu:u < _j) v (hv:v < _j),
       _ax u v perm=true ↔
         _f ((_h P _f r)[u]'(Nat.lt_of_lt_of_le hu _bY))
              ((_h P _f r)[v]'(Nat.lt_of_lt_of_le hv _bY))) :
   let _a := _h P _f r
   let below := _d _a
   let outL := _n _a
   let n := below.length
   let full := (Nat.shiftLeft 1 n) - 1
   let _av := (_s n 0).map fun i => Nat.xor (_b below i) (Nat.shiftLeft 1 i)
   _cE full below _av outL perm = true := by
   classical
   let _a := _h P _f r
   let below := _d _a
   let outL := _n _a
   let n := below.length
   let full := (Nat.shiftLeft 1 n) - 1
   let _av := (_s n 0).map fun i => Nat.xor (_b below i) (Nat.shiftLeft 1 i)
   have hn:n=_a.length:=_g _a
   have _ah:_a.Nodup:=_A P _f r
   have list_inj :
       ∀ (l:List P),l.Nodup →
         ∀ (a b:Nat) (ha:a < l.length) (hb:b < l.length),
           l[a] = l[b] → a = b := by
     intro l
     induction l with
     | nil =>
       intro hl a b ha
       simp -zetaDelta at ha
     | cons x xs ih =>
       intro hl a b ha hb heq
       have hc:=List.nodup_cons.mp hl
       cases a with
       | zero =>
         cases b with
         | zero => rfl
         | succ b =>
           have hb' : b < xs.length := by simpa -zetaDelta using hb
           have hm:xs[b] ∈ xs:=List.getElem_mem hb'
           have he : x = xs[b] := by simpa -zetaDelta using heq
           have hx : x ∈ xs := by simpa -zetaDelta [he] using hm
           exact False.elim (hc.1 hx)
       | succ a =>
         cases b with
         | zero =>
           have ha' : a < xs.length := by simpa -zetaDelta using ha
           have hm:xs[a] ∈ xs:=List.getElem_mem ha'
           have he : xs[a] = x := by simpa -zetaDelta using heq
           have hx : x ∈ xs := by simpa -zetaDelta [he] using hm
           exact False.elim (hc.1 hx)
         | succ b =>
           have ha' : a < xs.length := by simpa -zetaDelta using ha
           have hb' : b < xs.length := by simpa -zetaDelta using hb
           have he : xs[a] = xs[b] := by simpa -zetaDelta using heq
           have hab:=ih hc.2 a b ha' hb' he
           simpa -zetaDelta [hab]
   have _d7 (k : ℕ) : full.testBit k = decide (k < _a.length) := by
     simp -zetaDelta [full,hn,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one]
   have hin (j:ℕ) (hj:j < _a.length) (k:ℕ) :
       (_b _av j).testBit k =
         decide (∃ hk : k < _a.length, _a[k] < _a[j]) := by
     have hjn : j < n := by simpa -zetaDelta [hn] using hj
     have hjr : j < (_s n 0).length := by
       simpa -zetaDelta [_O] using hjn
     have hget:_b _av j =
         Nat.xor (_b below j) (Nat.shiftLeft 1 j) := by
       dsimp [_av]
       rw [_bi _ _ _ hjr,_T]
       simp -zetaDelta
     rw [hget]
     change ((_b below j) ^^^ (1 <<< j)).testBit k=_
     rw [Nat.testBit_xor]
     change Bool.xor ((_b below j).testBit k) ((1 <<< j).testBit k)=_
     rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]
     rw [show (_b below j).testBit k =
       decide (∃ hk:k < _a.length,_a[k] ≤ _a[j]) from
         _e _a hj k]
     by_cases hk:k < _a.length
     · have _ft : _a[k] = _a[j] ↔ k = j := by
         constructor
         · intro heq
           exact list_inj _a _ah k j hk hj heq
         · intro heq
           subst k
           rfl
       by_cases hkj:k=j
       · subst k
         simp -zetaDelta [hj]
       · have hne : _a[k] ≠ _a[j] := by
           intro heq
           exact hkj (_ft.mp heq)
         simp -zetaDelta [hk,hj,hkj,Ne.symm hkj,lt_iff_le_and_ne,hne]
     · have hkj : k ≠ j := by omega
       simp -zetaDelta [hk,hj,hkj,Ne.symm hkj]
   have _fO (j:ℕ) (hj:j < _a.length) (k:ℕ) :
       (_b outL j).testBit k =
         decide (∃ hk:k < _a.length,_a[j] < _a[k]) :=
     _i _a hj k
   apply (_B full below _av outL perm _fQ).2
   intro u v huv hnot
   have _cm:=_u u v perm _fQ huv
   have hu:u < _j:=hperm_mem u _cm.1
   have hv:v < _j:=hperm_mem v _cm.2.1
   have huvlen:u < _a.length:=Nat.lt_of_lt_of_le hu _bY
   have hvvlen:v < _a.length:=Nat.lt_of_lt_of_le hv _bY
   have hpuv:_f _a[u] _a[v]:=(hperm_ord u hu v hv).mp huv
   have hnle : ¬ _a[u] ≤ _a[v] := by
     intro hle
     have hb:=_e _a hvvlen u
     have ht : (_b below v).testBit u = true := by
       simpa -zetaDelta [below,huvlen,hle] using hb
     rw [hnot] at ht
     contradiction
   have hne : _a[u] ≠ _a[v] := by
     intro heq
     apply hnle
     rw [heq]
   have hnrev : ¬ _a[v] ≤ _a[u] := by
     intro hle
     have hlt:_a[v] < _a[u]:=lt_of_le_of_ne hle (Ne.symm hne)
     exact _gh _a[u] (_ct _ _ _ hpuv (_go _ _ hlt))
   have hheavy:=_D P _du _a[u] _a[v]
     ⟨_fg,(_fw _ _).mp hpuv⟩ hnle hnrev
   let dm := Nat.land (_b _av v) (Nat.xor full (_b _av u))
   let dp := Nat.land (_b outL u) (Nat.xor full (_b outL v))
   have hdm (k:ℕ) :
       dm.testBit k=true ↔
         ∃ hk : k < _a.length, _a[k] < _a[v] ∧ ¬ _a[k] < _a[u] := by
     change ((_b _av v) &&& (full ^^^ _b _av u)).testBit k=true ↔ _
     rw [Nat.testBit_and,Nat.testBit_xor,hin v hvvlen,_d7,hin u huvlen]
     by_cases hk:k < _a.length
     · simp -zetaDelta [hk]
     · simp -zetaDelta [hk]
   have hdp (k:ℕ) :
       dp.testBit k=true ↔
         ∃ hk : k < _a.length, _a[u] < _a[k] ∧ ¬ _a[v] < _a[k] := by
     change ((_b outL u) &&& (full ^^^ _b outL v)).testBit k=true ↔ _
     rw [Nat.testBit_and,Nat.testBit_xor,_fO u huvlen,_d7,_fO v hvvlen]
     by_cases hk:k < _a.length
     · simp -zetaDelta [hk]
     · simp -zetaDelta [hk]
   have hdmbridge:=_dJ _a _ah _em dm
     (fun a => a < _a[v] ∧ ¬ a < _a[u]) hdm
   have hdpbridge:=_dJ _a _ah _em dp
     (fun a => _a[u] < a ∧ ¬ _a[v] < a) hdp
   have hsetm :
       ({a:P | a ∈ _a∧a < _a[v] ∧ ¬ a < _a[u]}:Set P) =
         {a : P | a < _a[v] ∧ ¬ a < _a[u]} := by
     ext a
     constructor
     · intro ha
       exact ⟨ha.2.1,ha.2.2⟩
     · intro ha
       have hvH:_a[v] ∈ _Y P r :=
         _X P r (hbMem v hv)
       have haH:a ∈ _Y P r :=
         _aK P r _a[v] hvH a (le_of_lt ha.1)
       exact ⟨(_l P _f r a).mpr haH,ha.1,ha.2⟩
   have hsetp :
       ({a:P | a ∈ _a∧_a[u] < a ∧ ¬ _a[v] < a}:Set P) =
         {a : P | _a[u] < a ∧ ¬ _a[v] < a} := by
     ext a
     constructor
     · intro ha
       exact ⟨ha.2.1,ha.2.2⟩
     · intro ha
       have haH : a ∈ _Y P r := by
         by_contra h
         exact ha.2 (_S P r _a[v] (hbMem v hv) a h)
       exact ⟨(_l P _f r a).mpr haH,ha.1,ha.2⟩
   have hmcard:=hdmbridge.1
   have hpcard:=hdpbridge.1
   rw [hsetm] at hmcard
   rw [hsetp] at hpcard
   change 2 ≤ _bZ dm+_bZ dp ∧
     ¬ (dm=0∧_be below dp=true) ∧
     ¬ (dp=0∧_be below dm=true)
   refine ⟨?_, ?_, ?_⟩
   · rw [hmcard,hpcard]
     exact hheavy.2.2
   · rintro ⟨hm0,_e7⟩
     apply hheavy.1
     constructor
     · intro a hav
       have _el:=hdmbridge.2.1.mp hm0
       rw [hsetm] at _el
       by_contra hau
       have ha:a ∈ ({a:P | a < _a[v] ∧ ¬ a < _a[u]}:Set P) :=
         ⟨hav,hau⟩
       rw [_el] at ha
       exact ha
     · intro a b hua hva hub hvb
       have hc:=hdpbridge.2.2.mp _e7
       rw [hsetp] at hc
       exact hc a ⟨hua,hva⟩ b ⟨hub,hvb⟩
   · rintro ⟨hp0,_e7⟩
     apply hheavy.2.1
     constructor
     · intro a hua
       have _el:=hdpbridge.2.1.mp hp0
       rw [hsetp] at _el
       by_contra hva
       have ha:a ∈ ({a:P | _a[u] < a ∧ ¬ _a[v] < a}:Set P) :=
         ⟨hua,hva⟩
       rw [_el] at ha
       exact ha
     · intro a b hav hau hbv hbu
       have hc:=hdmbridge.2.2.mp _e7
       rw [hsetm] at hc
       exact hc a ⟨hav,hau⟩ b ⟨hbv,hbu⟩
 have _aw (P:Type) [PartialOrder P] [Fintype P]
     (_dJ:∀ (_a:List P),_a.Nodup → _a.length≤16 →
       ∀ (m:ℕ) (q:P → Prop),
       (∀ k,m.testBit k=true ↔ ∃ hk:k < _a.length,q _a[k]) →
       _bZ m=({a:P | a ∈ _a∧q a}:Set P).ncard ∧
       (m=0 ↔ ({a:P | a ∈ _a∧q a}:Set P) = ∅) ∧
       (_be (_d _a) m=true ↔
         ∀ a ∈ ({x:P | x ∈ _a∧q x}:Set P),
           ∀ b ∈ ({x:P | x ∈ _a∧q x}:Set P),a ≤ b∨b ≤ a))
     (_d8:∀ w:P,({z:P | ¬ w ≤ z ∧ ¬ z ≤ w}:Set P).ncard≤6)
     (_du :
       let cnt (_ck : List (P × P)) :=
         Nat.card {σ : P ≃ Fin (Fintype.card P) //
           (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _ck, σ c.1 < σ c.2}
       ¬ (∃ x y u v:P,x ≠ y∧u ≠ v ∧
         ∀ p ∈ [(x,y),(y,x)], ∀ q ∈ [(u,v),(v,u)],
           cnt [p]+cnt [p,q] ≤ cnt []))
     (_fg:0 < count P [])
     (_f:P → P → Prop) (r _j u v:ℕ)
     (_em:(_h P _f r).length≤16)
     (_bY:_j≤(_h P _f r).length)
     (_hm:∀ i (hi:i < (_h P _f r).length),
       (_h P _f r)[i] ∈ _bo P r ↔ i < _j)
     (hu:u < (_h P _f r).length)
     (hv:v < (_h P _f r).length)
     (hnuv:(_b (_d (_h P _f r)) v).testBit u=false)
     (hnvu:(_b (_d (_h P _f r)) u).testBit v=false)
     (hheavy:2 * count P [] < 3 * count P [((_h P _f r)[u],(_h P _f r)[v])]) :
   let _a := _h P _f r
   let below := _d _a
   let outL := _n _a
   let incL := _aa _a
   let full := (Nat.shiftLeft 1 below.length) - 1
   let _g9 := Nat.xor (_b below u) (Nat.shiftLeft 1 u)
   let _ha := Nat.xor (_b below v) (Nat.shiftLeft 1 v)
   let dm := Nat.land _ha (Nat.xor full _g9)
   let dp := Nat.land (_b outL u) (Nat.xor full (_b outL v))
   let slack := if v < _j then 0 else 6 - _b incL v
   2 ≤ _bZ dm+_bZ dp+slack ∧
   ¬ (slack = 0 ∧ dm = 0 ∧ _be below dp = true) := by
   classical
   let _a := _h P _f r
   let below := _d _a
   let outL := _n _a
   let full := Nat.shiftLeft 1 below.length - 1
   let lin (i : ℕ) := Nat.xor (_b below i) (Nat.shiftLeft 1 i)
   let dm := Nat.land (lin v) (Nat.xor full (lin u))
   let dp := Nat.land (_b outL u) (Nat.xor full (_b outL v))
   let inc := _b (_aa _a) v
   change 2 ≤ _bZ dm+_bZ dp+(if v < _j then 0 else 6 - inc) ∧
     ¬ ((if v < _j then 0 else 6 - inc)=0 ∧
       dm=0∧_be below dp=true)
   have _ah:_a.Nodup:=_A P _f r
   have _gQ (n : ℕ) : (∑ i ∈ Finset.range n, 2 ^ i) = 2 ^ n - 1 := by
     induction n with
     | zero => simp -zetaDelta
     | succ n ih =>
       rw [Finset.sum_range_succ,ih,pow_succ]
       have hp : 0 < 2 ^ n := pow_pos (by omega) n
       omega
   have _d7 (k : ℕ) : full.testBit k = decide (k < _a.length) := by
     have hs:=_z35 _a.length (fun _ => True) k
     have hf:(Finset.range _a.length).filter (fun _ => True) =
         Finset.range _a.length := by
       ext i
       simp -zetaDelta
     rw [hf,_gQ] at hs
     simpa -zetaDelta [full,below,_g,Nat.shiftLeft_eq] using hs
   have hlin (i:ℕ) (hi:i < _a.length) (k:ℕ) :
       (lin i).testBit k = decide (∃ hk : k < _a.length, _a[k] < _a[i]) := by
     by_cases hk:k < _a.length
     · by_cases hki:k=i
       · subst k
         simp -zetaDelta [lin,below,Nat.testBit_xor,Nat.shiftLeft_eq,
           Nat.testBit_two_pow,_e _a hi,hi]
       · have hne : _a[k] ≠ _a[i] := by
           intro heq
           apply hki
           exact (_ah.getElem_inj_iff).mp heq
         have hle:(_a[k] ≤ _a[i]) ↔ _a[k] < _a[i] :=
           ⟨fun h => lt_of_le_of_ne h hne,le_of_lt⟩
         simp -zetaDelta [lin,below,Nat.testBit_xor,Nat.shiftLeft_eq,
           Nat.testBit_two_pow,_e _a hi,
           hk,hki,Ne.symm hki,hle]
     · have hki : k ≠ i := by
         intro h
         subst k
         exact hk hi
       simp -zetaDelta [lin,below,Nat.testBit_xor,Nat.shiftLeft_eq,
         Nat.testBit_two_pow,_e _a hi,
         hk,hki,Ne.symm hki]
   have hdm (k:ℕ) :
       dm.testBit k=true ↔
         ∃ hk : k < _a.length, _a[k] < _a[v] ∧ ¬ _a[k] < _a[u] := by
     by_cases hk:k < _a.length
     · simp -zetaDelta [dm,Nat.testBit_and,Nat.testBit_xor,hlin v hv,
         hlin u hu,_d7,hk]
     · simp -zetaDelta [dm,Nat.testBit_and,Nat.testBit_xor,hlin v hv,
         hlin u hu,_d7,hk]
   have hdp (k:ℕ) :
       dp.testBit k=true ↔
         ∃ hk : k < _a.length, _a[u] < _a[k] ∧ ¬ _a[v] < _a[k] := by
     by_cases hk:k < _a.length
     · simp -zetaDelta [dp,outL,Nat.testBit_and,Nat.testBit_xor,
         _i _a hu,_i _a hv,
         _d7,hk]
     · simp -zetaDelta [dp,outL,Nat.testBit_and,Nat.testBit_xor,
         _i _a hu,_i _a hv,
         _d7,hk]
   have hd:=_dJ _a _ah _em dm
     (fun a => a < _a[v] ∧ ¬ a < _a[u]) hdm
   have hp:=_dJ _a _ah _em dp
     (fun a => _a[u] < a ∧ ¬ _a[v] < a) hdp
   let dmH : Set P := {a | a ∈ _Y P r ∧ a < _a[v] ∧ ¬ a < _a[u]}
   let dpH : Set P := {a | a ∈ _Y P r ∧ _a[u] < a ∧ ¬ _a[v] < a}
   have hdmcard : _bZ dm = dmH.ncard := by
     simpa -zetaDelta [dmH,_a,_l] using hd.1
   have hdmzero : dm = 0 ↔ dmH = ∅ := by
     simpa -zetaDelta [dmH,_a,_l] using hd.2.1
   have hdpcard : _bZ dp = dpH.ncard := by
     simpa -zetaDelta [dpH,_a,_l] using hp.1
   have hdpchain:_be below dp=true ↔
       ∀ a ∈ dpH, ∀ b ∈ dpH, a ≤ b ∨ b ≤ a := by
     simpa -zetaDelta [below,dpH,_a,_l] using hp.2.2
   have hinc:inc =
       ({z : P | z ∈ _Y P r ∧ ¬ _a[v] ≤ z ∧ ¬ z ≤ _a[v]} : Set P).ncard := by
     simpa -zetaDelta [inc,_a,_l] using
       _t _a _ah hv
   have huv : ¬ _a[u] ≤ _a[v] := by
     intro h
     have he : (_b (_d _a) v).testBit u = true := by
       rw [_e _a hv u]
       simp -zetaDelta only [decide_eq_true_eq]
       exact ⟨hu,h⟩
     rw [he] at hnuv
     contradiction
   have hvu : ¬ _a[v] ≤ _a[u] := by
     intro h
     have he : (_b (_d _a) u).testBit v = true := by
       rw [_e _a hu v]
       simp -zetaDelta only [decide_eq_true_eq]
       exact ⟨hv,h⟩
     rw [he] at hnvu
     contradiction
   have hdef:=_D P _du _a[u] _a[v]
     ⟨_fg,hheavy⟩ huv hvu
   have huH:_a[u] ∈ _Y P r :=
     (_l P _f r _).mp (List.getElem_mem hu)
   have hvH:_a[v] ∈ _Y P r :=
     (_l P _f r _).mp (List.getElem_mem hv)
   have hlift:=_z31 P _d8
     (_Y P r) (_bo P r) (_X P r)
     (_aK P r) (_S P r)
     huH hvH hdef.1 hdef.2.2
   have hvB:_a[v] ∈ _bo P r ↔ v < _j:=_hm v hv
   by_cases hvb:v < _j
   · have h:=hlift.1 (hvB.mpr hvb)
     simp -zetaDelta only [if_pos hvb,add_zero]
     constructor
     · rw [hdmcard,hdpcard]
       exact h.1
     · rintro ⟨_,hz,hc⟩
       apply h.2
       exact ⟨hdmzero.mp hz,hdpchain.mp hc⟩
   · have h:=hlift.2 (fun hm => hvb (hvB.mp hm))
     simp -zetaDelta only [if_neg hvb]
     constructor
     · rw [hdmcard,hdpcard,hinc]
       exact h.1
     · rintro ⟨hs,hz,hc⟩
       apply h.2
       exact ⟨by simpa -zetaDelta [hinc] using hs, hdmzero.mp hz, hdpchain.mp hc⟩
 have _bW (_fx:∀ c b a:Nat,c < b →
       (((Nat.land (Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 b)) (Nat.shiftLeft 1 a)=Nat.shiftLeft 1 a ∧
          Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 b)≤2 * Nat.shiftLeft 1 a) ↔ b=a) ∧
        (∀ im:Nat,Nat.land im (Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 b)) =
          Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 b) ↔ im.testBit c=true∧im.testBit b=true)))
     (a vid mv im:Nat) (nb' rps pds:List Nat)
     (ha:a < vid)
     (_ba:rps.length=pds.length)
     (_fB:∀ idx < rps.length, ∃ c b,c < b∧(b < vid∨(b=vid∧c < a)) ∧
       _b rps idx=Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 b) ∧
       _b pds idx=Nat.lor (_b nb' c) (_b nb' b)) :
   let pa := Nat.shiftLeft 1 a
   let bit := Nat.shiftLeft 1 vid
   let res := _bn pa bit mv im rps pds
   (∀ t ∈ res.1, ∃ idx < rps.length, ∃ c < a,
     im.testBit c=true∧im.testBit a=true ∧
     _b rps idx=Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 a) ∧
     t=Nat.lor (Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 a)) bit) ∧
   (∀ td ∈ res.2, ∃ idx < rps.length, ∃ c < a,
     im.testBit c=true∧im.testBit a=true ∧
     _b rps idx=Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 a) ∧
     td=Nat.lor (Nat.lor (_b nb' c) (_b nb' a)) mv) ∧
   (∀ idx < rps.length, ∀ c < a,
     _b rps idx=Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 a) →
     im.testBit c=true → im.testBit a=true →
     Nat.lor (Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 a)) bit ∈ res.1 ∧
     Nat.lor (Nat.lor (_b nb' c) (_b nb' a)) mv ∈ res.2) := by
   try clear _bq _S _X _ca _aK _aA _G _F _I _V _eI _fd _cj _eV _b6 _b7 _cf _cg _cu _cv _af _aZ _df _dg _dp _dq _cT _cU _cR _cS _cL _cM _cA _cB _cX _cY _aU _c4 _c5 _at _c2 _c3 _az _cF _cG _b2 _b8 _b9 _cd _ce _cP _cQ _bx _bG _bH _bI _bJ _bs _a8 _ch _ci _ay _di _dj _c9 _da _co _cp _b3 _b4 _b5 _bj _dn _do _c7 _c8 _cH _cI _cJ _cK _aY _bT _o _u _aD _W _K _am _B _cx _dm _bz _R _ap _bL _bM _aG _ab _aI _v _t _bi _T _M _D _bg _aX _bd _Z _H _aJ _al _bU _aT _ad _g _bf _aM _aS _ac _O _ao _ag _aN _bp _aC _L _dd _bF _aP _aQ _aR _aO _l _P _by _Q _a4 _aH _a5 _a3 _A _aB _ak _J _au _bP _bV _bN _bO _bt _aw _aL _ai _as _aq _e _U _i _y _an _ar _cz
   induction rps generalizing pds with
   | nil =>
       simp [_cZ,_c0,_c1]
   | cons rp rps ih =>
       cases pds with
       | nil =>
           simp at _ba
       | cons pd pds =>
           have _hc : rps.length = pds.length := by
             simpa using _ba
           have hs:∀ idx < rps.length, ∃ c b,c < b ∧
               (b < vid∨(b=vid∧c < a)) ∧
               _b rps idx=Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 b) ∧
               _b pds idx = Nat.lor (_b nb' c) (_b nb' b) := by
             intro idx _ft
             have h := _fB (idx + 1) (by simp; omega)
             simpa [_p,_q,_r] using h
           obtain ⟨c0,b0,hcb0,_,hrp0,hpd0⟩ :=
             _fB 0 (by simp)
           have hrp0 : rp = Nat.lor (Nat.shiftLeft 1 c0) (Nat.shiftLeft 1 b0) := by
             simpa [_p,_q,_r] using hrp0
           have hpd0 : pd = Nat.lor (_b nb' c0) (_b nb' b0) := by
             simpa [_p,_q,_r] using hpd0
           have hidentify:∀ c,c < a →
               rp=Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 a) →
               c0 = c ∧ b0 = a := by
             intro c hca hrp
             have hc:=(_fx c a a hca).1.mpr rfl
             rw [← hrp,hrp0] at hc
             have hb0:b0=a:=(_fx c0 b0 a hcb0).1.mp hc
             have hb:=congrArg (fun n:Nat => n.testBit c) (hrp0.symm.trans hrp)
             rw [hb0] at hb
             have hac : a ≠ c := by omega
             simp [Nat.shiftLeft_eq,Nat.testBit_or,Nat.testBit_two_pow,
               hac,Ne.symm hac] at hb
             constructor
             · omega
             · exact hb0
           have _gL:∀ c,c < a →
               rp=Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 a) →
               im.testBit c=true → im.testBit a=true →
               (Nat.beq (Nat.land rp (Nat.shiftLeft 1 a)) (Nat.shiftLeft 1 a) &&
                 Nat.ble rp (2 * Nat.shiftLeft 1 a) &&
                 Nat.beq (Nat.land im rp) rp) = true := by
             intro c hca hrp hic hia
             have hc:=(_fx c a a hca).1.mpr rfl
             have hi:=((_fx c a a hca).2 im).mpr ⟨hic,hia⟩
             rw [← hrp] at hc hi
             simp only [Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq]
             tauto
           obtain ⟨ih1,ih2,ih3⟩:=ih pds _hc hs
           cases _gs:_bn (Nat.shiftLeft 1 a) (Nat.shiftLeft 1 vid)
               mv im rps pds with
           | mk ts tds =>
             simp only [_gs,Prod.fst,Prod.snd] at ih1 ih2 ih3
             by_cases hq :
                 (Nat.beq (Nat.land rp (Nat.shiftLeft 1 a)) (Nat.shiftLeft 1 a) &&
                   Nat.ble rp (2 * Nat.shiftLeft 1 a) &&
                   Nat.beq (Nat.land im rp) rp)=true
             · have hq' := hq
               simp only [Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at hq'
               have hc:Nat.land rp (Nat.shiftLeft 1 a)=Nat.shiftLeft 1 a ∧
                   rp ≤ 2 * Nat.shiftLeft 1 a := by
                 tauto
               have hi : Nat.land im rp = rp := by
                 tauto
               rw [hrp0] at hc hi
               have hb0:b0=a:=(_fx c0 b0 a hcb0).1.mp hc
               have hbits:=((_fx c0 b0 a hcb0).2 im).mp hi
               subst b0
               have hc0:c0 < a:=hcb0
               simp only [_cZ,_c0,_c1,_gs,hq, ↓reduceIte,
                 Prod.fst,Prod.snd]
               refine ⟨?_, ?_, ?_⟩
               · intro t ht
                 simp only [List.mem_cons] at ht
                 rcases ht with ht | ht
                 · refine ⟨0, by simp, c0, hc0, hbits.1, hbits.2, ?_, ?_⟩
                   · simpa [_p,_q,_r] using hrp0
                   · simpa [hrp0] using ht
                 · obtain ⟨idx,_ft,c,hca,hic,hia,hr,ht⟩:=ih1 t ht
                   refine ⟨idx + 1, by simp; omega, c, hca, hic, hia, ?_, ht⟩
                   simpa [_p,_q,_r] using hr
               · intro td ht
                 simp only [List.mem_cons] at ht
                 rcases ht with ht | ht
                 · refine ⟨0, by simp, c0, hc0, hbits.1, hbits.2, ?_, ?_⟩
                   · simpa [_p,_q,_r] using hrp0
                   · simpa [hpd0] using ht
                 · obtain ⟨idx,_ft,c,hca,hic,hia,hr,ht⟩:=ih2 td ht
                   refine ⟨idx + 1, by simp; omega, c, hca, hic, hia, ?_, ht⟩
                   simpa [_p,_q,_r] using hr
               · intro idx _ft c hca hr hic hia
                 cases idx with
                 | zero =>
                     have hr' : rp = Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 a) := by
                       simpa [_p,_q,_r] using hr
                     have hid:=hidentify c hca hr'
                     have hpd : pd = Nat.lor (_b nb' c) (_b nb' a) := by
                       simpa [hid.1,hid.2] using hpd0
                     constructor
                     · simp [hr']
                     · simp [hpd]
                 | succ idx =>
                     have hidx' : idx < rps.length := by simpa using _ft
                     have hr' : _b rps idx =
                         Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 a) := by
                       simpa [_p,_q,_r] using hr
                     have ht:=ih3 idx hidx' c hca hr' hic hia
                     exact ⟨List.mem_cons_of_mem _ ht.1,List.mem_cons_of_mem _ ht.2⟩
             · simp only [_cZ,_c0,_c1,_gs,hq, ↓reduceIte,
                 Prod.fst,Prod.snd]
               refine ⟨?_, ?_, ?_⟩
               · intro t ht
                 obtain ⟨idx,_ft,c,hca,hic,hia,hr,ht⟩:=ih1 t ht
                 refine ⟨idx + 1, by simp; omega, c, hca, hic, hia, ?_, ht⟩
                 simpa [_p,_q,_r] using hr
               · intro td ht
                 obtain ⟨idx,_ft,c,hca,hic,hia,hr,ht⟩:=ih2 td ht
                 refine ⟨idx + 1, by simp; omega, c, hca, hic, hia, ?_, ht⟩
                 simpa [_p,_q,_r] using hr
               · intro idx _ft c hca hr hic hia
                 cases idx with
                 | zero =>
                     have hr' : rp = Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 a) := by
                       simpa [_p,_q,_r] using hr
                     exact False.elim (hq (_gL c hca hr' hic hia))
                 | succ idx =>
                     have hidx' : idx < rps.length := by simpa using _ft
                     have hr' : _b rps idx =
                         Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 a) := by
                       simpa [_p,_q,_r] using hr
                     exact ih3 idx hidx' c hca hr' hic hia
 have _dr {P:Type} [PartialOrder P] [Fintype P]
     (prev nxt:List P)
     (_ah:(prev ++ nxt).Nodup)
     (hprev_le16:prev.length≤16)
     (_dv:∀ u ∈ prev, ∀ w ∈ nxt, ¬ w ≤ u)
     (_dw:∀ i (hi:i < nxt.length) j (hj:j < nxt.length),
       i ≠ j → ¬ nxt[i] ≤ nxt[j]) :
   let n := prev.length
   let full := (Nat.shiftLeft 1 n) - 1
   let _bh := nxt.map (_m prev)
   (_aa (prev ++ nxt)).take n ++
     _bh.map (fun m => _bZ (Nat.xor full m)+(nxt.length - 1)) =
     _aa (prev ++ nxt) := by
   try clear _bq _S _X _ca _aK _aA _G _F _I _V _eI _fd _cj _eV _b6 _b7 _cf _cg _cu _cv _af _aZ _df _dg _dp _dq _cT _cU _cR _cS _cL _cM _cA _cB _cX _cY _aU _c4 _c5 _at _p _q _r _c2 _c3 _az _cF _cG _b2 _b8 _b9 _cd _ce _cP _cQ _bx _bG _bH _bI _bJ _bs _a8 _ch _ci _ay _di _dj _c9 _da _co _cp _cZ _c0 _c1 _b3 _b4 _b5 _bj _dn _do _c7 _c8 _cH _cI _cJ _cK _aY _bT _o _u _aD _W _K _am _B _cx _dm _bz _R _ap _bL _bM _aG _ab _aI _bi _T _M _D _bg _aX _bd _Z _H _aJ _al _bU _aT _ad _g _bf _aM _aS _O _ao _ag _aN _bp _L _dd _bF _aP _aQ _aR _aO _l _P _by _Q _a4 _aH _a5 _a3 _A _aB _ak _J _au _bP _bV _bN _bO _bt _aw _aL _ai _as _bW _aq _e _U _i _an _ar _cz
   classical
   try dsimp only
   have hnd_prev:prev.Nodup:=(List.nodup_append.mp _ah).1
   have hnd_nxt:nxt.Nodup:=(List.nodup_append.mp _ah).2.1
   have _hp:∀ a ∈ prev, ∀ b ∈ nxt,a ≠ b :=
     (List.nodup_append.mp _ah).2.2
   have _d7 (k:ℕ) :
       ((Nat.shiftLeft 1 prev.length) - 1).testBit k =
         decide (k < prev.length) := by
     simp -zetaDelta [Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one]
   have htake :
       ((_aa (prev ++ nxt)).take prev.length).length = prev.length := by
     simp -zetaDelta [_ac,Nat.min_eq_left (Nat.le_add_right _ _)]
   apply List.ext_getElem
   · simp -zetaDelta [_ac,Nat.min_eq_left (Nat.le_add_right _ _)]
   · intro i hiL hiR
     have hi : i < prev.length + nxt.length := by
       simpa -zetaDelta [_ac] using hiR
     by_cases hip:i < prev.length
     · simp -zetaDelta [List.getElem_append_left,htake,hip]
     · have hge : prev.length ≤ i := by omega
       let r := i - prev.length
       have hr : r < nxt.length := by dsimp [r]; omega
       let w := nxt[r]
       have hw:w ∈ nxt:=List.getElem_mem hr
       have _ft : (prev ++ nxt)[i]'(by simpa -zetaDelta using hi) = w := by
         simp -zetaDelta [List.getElem_append_right,hge,w,r]
       have _bw:∀ k,
           (Nat.xor ((Nat.shiftLeft 1 prev.length) - 1)
             (_m prev w)).testBit k=true ↔
           ∃ hk : k < prev.length, ¬ prev[k] ≤ w ∧ ¬ w ≤ prev[k] := by
         intro k
         change (((Nat.shiftLeft 1 prev.length - 1) ^^^
           _m prev w).testBit k=true ↔
           ∃ hk:k < prev.length, ¬ prev[k] ≤ w ∧ ¬ w ≤ prev[k])
         rw [Nat.testBit_xor,_d7,_y]
         by_cases hk:k < prev.length
         · have _ep:¬ w ≤ prev[k] :=
             _dv _ (List.getElem_mem hk) w hw
           have hne:prev[k] ≠ w :=
             _hp _ (List.getElem_mem hk) w hw
           have hle : prev[k] ≤ w ↔ prev[k] < w := by
             constructor
             · intro h
               exact lt_of_le_of_ne h hne
             · exact le_of_lt
           simp -zetaDelta [hk,_ep,hle]
         · simp -zetaDelta [hk]
       let S : Set P := {z | z ∈ prev ∧ ¬ w ≤ z ∧ ¬ z ≤ w}
       let T : Set P := {z | z ∈ nxt ∧ ¬ w ≤ z ∧ ¬ z ≤ w}
       have hpop :
           _bZ (Nat.xor ((Nat.shiftLeft 1 prev.length) - 1)
             (_m prev w)) = S.ncard := by
         have hp:=(_aC prev hnd_prev hprev_le16
           (Nat.xor ((Nat.shiftLeft 1 prev.length) - 1) (_m prev w))
           (fun a => ¬ a ≤ w ∧ ¬ w ≤ a) _bw).1
         convert hp using 1
         congr 1
         ext z
         simp -zetaDelta [S,and_comm,and_left_comm,and_assoc]
       have hT : T = {z | z ∈ nxt ∧ z ≠ w} := by
         ext z
         constructor
         · rintro ⟨hz,h1,h2⟩
           refine ⟨hz, ?_⟩
           intro heq
           subst z
           exact h1 le_rfl
         · rintro ⟨hz,hne⟩
           obtain ⟨j,hj,hjz⟩:=List.mem_iff_getElem.mp hz
           have hjr : j ≠ r := by
             intro heq
             subst j
             exact hne (by simpa -zetaDelta [w] using hjz.symm)
           have hrj:r ≠ j:=Ne.symm hjr
           refine ⟨hz, ?_, ?_⟩
           · intro h
             apply _dw r hr j hj hrj
             simpa -zetaDelta [w,hjz] using h
           · intro h
             apply _dw j hj r hr hjr
             simpa -zetaDelta [w,hjz] using h
       have _ez : ({z : P | z ∈ nxt} : Set P).ncard = nxt.length := by
         have hs : ({z : P | z ∈ nxt} : Set P) = (↑nxt.toFinset : Set P) := by
           ext z
           simp -zetaDelta
         rw [hs,Set.ncard_coe_finset,List.toFinset_card_of_nodup hnd_nxt]
       have hins : ({z : P | z ∈ nxt} : Set P) = insert w T := by
         rw [hT]
         ext z
         simp -zetaDelta only [Set.mem_setOf_eq,Set.mem_insert_iff]
         constructor
         · intro hz
           by_cases heq:z=w
           · exact Or.inl heq
           · exact Or.inr ⟨hz,heq⟩
         · rintro (rfl | ⟨hz,_⟩)
           · exact hw
           · exact hz
       have hwT : w ∉ T := by
         rw [hT]
         simp -zetaDelta
       have hTcard : T.ncard = nxt.length - 1 := by
         rw [hins,Set.ncard_insert_of_notMem hwT] at _ez
         omega
       have hST : Disjoint S T := by
         apply Set.disjoint_left.mpr
         intro z hzS hzT
         exact _hp z hzS.1 z hzT.1 rfl
       have hunion :
           ({z:P | z ∈ prev ++ nxt ∧ ¬ w ≤ z ∧ ¬ z ≤ w}:Set P) =
             S ∪ T := by
         ext z
         simp -zetaDelta only [S,T,Set.mem_setOf_eq,Set.mem_union,List.mem_append]
         tauto
       have _gP :
           (_aa (prev ++ nxt))[i] = S.ncard + T.ncard := by
         rw [← _v (_aa (prev ++ nxt)) i hiR]
         rw [_t (prev ++ nxt) _ah
           (by simpa -zetaDelta using hi)]
         rw [_ft,hunion,Set.ncard_union_eq hST (Set.toFinite _) (Set.toFinite _)]
       rw [_gP,hTcard, ← hpop]
       simp -zetaDelta [List.getElem_append_right,htake,hge,List.getElem_map,r,w]
 have _bc (hpair_inj:∀ c1 b1 c2 b2:Nat,c1 < b1 → c2 < b2 →
       Nat.lor (Nat.shiftLeft 1 c1) (Nat.shiftLeft 1 b1) =
         Nat.lor (Nat.shiftLeft 1 c2) (Nat.shiftLeft 1 b2) → c1=c2∧b1=b2)
     (hscan:∀ (a vid mv im:Nat) (nb' rps pds:List Nat),
       a < vid → rps.length=pds.length →
       (∀ idx < rps.length, ∃ c b,c < b∧(b < vid∨(b=vid∧c < a)) ∧
         _b rps idx=Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 b) ∧
         _b pds idx=Nat.lor (_b nb' c) (_b nb' b)) →
       let pa := Nat.shiftLeft 1 a; let bit := Nat.shiftLeft 1 vid
       let res := _bn pa bit mv im rps pds
       (∀ t ∈ res.1, ∃ idx < rps.length, ∃ c < a,
         im.testBit c=true∧im.testBit a=true ∧
         _b rps idx=Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 a) ∧
         t=Nat.lor (Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 a)) bit) ∧
       (∀ td ∈ res.2, ∃ idx < rps.length, ∃ c < a,
         im.testBit c=true∧im.testBit a=true ∧
         _b rps idx=Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 a) ∧
         td=Nat.lor (Nat.lor (_b nb' c) (_b nb' a)) mv) ∧
       (∀ idx < rps.length, ∀ c < a,
         _b rps idx=Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 a) →
         im.testBit c=true → im.testBit a=true →
         Nat.lor (Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 a)) bit ∈ res.1 ∧
         Nat.lor (Nat.lor (_b nb' c) (_b nb' a)) mv ∈ res.2))
     (nb rps pds trs tds:List Nat) (mv im:Nat)
     (_aE:Nat → Nat → Prop)
     (_gy:_w nb rps pds trs tds _aE)
     (him:∀ a < nb.length,im.testBit a=true ↔ _aE a nb.length) :
   let vid := nb.length
   let bit := Nat.shiftLeft 1 vid
   let res := _z bit mv im 0 nb rps pds trs tds
   _w (nb ++ [mv]) res.1 res.2.1 res.2.2.1 res.2.2.2 _aE := by
   classical
   let vid := nb.length
   let nb' := nb ++ [mv]
   let bit := Nat.shiftLeft 1 vid
   let P : Nat → Nat → Nat → Prop :=
     fun k b a => a < vid∨(a=vid∧b < k)
   let _fk : Nat → List Nat → List Nat → List Nat → List Nat → Prop :=
     fun k rs ds ts us =>
       rs.length=ds.length ∧
       (∀ idx < rs.length, ∃ b a,b < a∧P k b a∧_aE b a ∧
         _b rs idx=Nat.lor (Nat.shiftLeft 1 b) (Nat.shiftLeft 1 a) ∧
         _b ds idx=Nat.lor (_b nb' b) (_b nb' a)) ∧
       (∀ b a,b < a → P k b a → _aE b a →
         ∃ idx < rs.length,
           _b rs idx=Nat.lor (Nat.shiftLeft 1 b) (Nat.shiftLeft 1 a) ∧
           _b ds idx=Nat.lor (_b nb' b) (_b nb' a)) ∧
       (∀ t ∈ ts, ∃ c b a,c < b∧b < a∧P k b a ∧
         _aE c b∧_aE c a∧_aE b a ∧
         t=Nat.lor (Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 b))
           (Nat.shiftLeft 1 a)) ∧
       (∀ td ∈ us, ∃ c b a,c < b∧b < a∧P k b a ∧
         _aE c b∧_aE c a∧_aE b a ∧
         td=Nat.lor (Nat.lor (_b nb' c) (_b nb' b)) (_b nb' a)) ∧
       (∀ c b a,c < b → b < a → P k b a →
         _aE c b → _aE c a → _aE b a →
         Nat.lor (Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 b))
           (Nat.shiftLeft 1 a) ∈ ts ∧
         Nat.lor (Nat.lor (_b nb' c) (_b nb' b)) (_b nb' a) ∈ us)
   have hget : ∀ i < vid, _b nb' i = _b nb i := by
     intro i hi
     exact _aG nb [mv] i hi
   have hlast : _b nb' vid = mv := by
     dsimp [nb',vid]
     rw [_ab nb [mv] nb.length (Nat.le_refl _)]
     simp [_p,_q,_r]
   have hpmono : ∀ k b a, P k b a → P (k + 1) b a := by
     dsimp [P]
     omega
   have _gu:∀ k b a,P (k+1) b a →
       P k b a ∨ (a = vid ∧ b = k) := by
     dsimp [P]
     omega
   have hpzero : ∀ b a, P 0 b a ↔ a < vid := by
     dsimp [P]
     omega
   have hpend : ∀ b a, b < a → (P vid b a ↔ a < nb'.length) := by
     intro b a hba
     dsimp [P,nb',vid]
     simp only [List.length_append,List.length_singleton]
     omega
   have hstart : _fk 0 rps pds trs tds := by
     rcases _gy with ⟨_ba,hpair,hpairall,htr,htd,htrall⟩
     dsimp only [_fk]
     refine ⟨_ba, ?_, ?_, ?_, ?_, ?_⟩
     · intro idx hi
       obtain ⟨b,a,hba,ha,hab,hr,hd⟩:=hpair idx hi
       refine ⟨b,a,hba,(hpzero b a).2 ha,hab,hr, ?_⟩
       rw [hget b (by omega), hget a ha]
       exact hd
     · intro b a hba ha hab
       have ha' := (hpzero b a).1 ha
       obtain ⟨idx,hi,hr,hd⟩:=hpairall b a hba ha' hab
       refine ⟨idx,hi,hr, ?_⟩
       rw [hget b (by omega), hget a ha']
       exact hd
     · intro t ht
       obtain ⟨c,b,a,hcb,hba,ha,hcb',hca,hba',ht'⟩:=htr t ht
       exact ⟨c,b,a,hcb,hba,(hpzero b a).2 ha,hcb',hca,hba',ht'⟩
     · intro td ht
       obtain ⟨c,b,a,hcb,hba,ha,hcb',hca,hba',ht'⟩:=htd td ht
       refine ⟨c,b,a,hcb,hba,(hpzero b a).2 ha,hcb',hca,hba', ?_⟩
       rw [hget c (by omega), hget b (by omega), hget a ha]
       exact ht'
     · intro c b a hcb hba ha hcb' hca hba'
       have ha' := (hpzero b a).1 ha
       have h:=htrall c b a hcb hba ha' hcb' hca hba'
       rw [hget c (by omega), hget b (by omega), hget a ha']
       exact h
   have one_step:∀ k ba rs ds ts us,
       k < vid → ba=_b nb' k → _fk k rs ds ts us →
       let res := _z bit mv im k [ba] rs ds ts us
       _fk (k + 1) res.1 res.2.1 res.2.2.1 res.2.2.2 := by
     intro k ba rs ds ts us hk hba hL
     rcases hL with ⟨_ba,hp,hpa,ht,hd,hta⟩
     cases hx:Nat.beq (Nat.land (Nat.shiftRight im k) 1) 0 with
     | true =>
       have hfalse:im.testBit k=false :=
         (_z6 im k).1 hx
       have hnot : ¬ _aE k vid := by
         intro h
         have:=(him k hk).2 h
         simp [hfalse] at this
       simp only [_cu,_cv,hx,if_true]
       dsimp only [_fk]
       refine ⟨_ba, ?_, ?_, ?_, ?_, ?_⟩
       · intro idx hi
         obtain ⟨b,a,hba',ha,hab,hr,hd'⟩:=hp idx hi
         exact ⟨b,a,hba',hpmono k b a ha,hab,hr,hd'⟩
       · intro b a hba' ha hab
         rcases _gu k b a ha with ha' | ⟨rfl,rfl⟩
         · exact hpa b a hba' ha' hab
         · exact False.elim (hnot hab)
       · intro t _cm
         obtain ⟨c,b,a,hcb,hba',ha,hcbi,hcai,hbai,heq⟩:=ht t _cm
         exact ⟨c,b,a,hcb,hba',hpmono k b a ha,hcbi,hcai,hbai,heq⟩
       · intro t _cm
         obtain ⟨c,b,a,hcb,hba',ha,hcbi,hcai,hbai,heq⟩:=hd t _cm
         exact ⟨c,b,a,hcb,hba',hpmono k b a ha,hcbi,hcai,hbai,heq⟩
       · intro c b a hcb hba' ha hcbi hcai hbai
         rcases _gu k b a ha with ha' | ⟨rfl,rfl⟩
         · exact hta c b a hcb hba' ha' hcbi hcai hbai
         · exact False.elim (hnot hbai)
     | false =>
       have _bw : im.testBit k = true := by
         cases hb:im.testBit k with
         | false =>
           have hcontra:false=true :=
             hx.symm.trans ((_z6 im k).2 hb)
           cases hcontra
         | true => rfl
       have hinc:_aE k vid:=(him k hk).1 _bw
       have hpscan:∀ idx < rs.length, ∃ c b,c < b ∧
           (b < vid∨(b=vid∧c < k)) ∧
           _b rs idx=Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 b) ∧
           _b ds idx = Nat.lor (_b nb' c) (_b nb' b) := by
         intro idx hi
         obtain ⟨c,b,hcb,hb,_,hr,hd'⟩:=hp idx hi
         exact ⟨c,b,hcb,hb,hr,hd'⟩
       have hs:=hscan k vid mv im nb' rs ds hk _ba hpscan
       try dsimp only at hs
       cases _gs:_bn (Nat.shiftLeft 1 k) bit mv im rs ds with
       | mk nt nd =>
         have hresBit:_bn (Nat.shiftLeft 1 k) bit
             mv im rs ds=(nt,nd):=_gs
         change _bn (Nat.shiftLeft 1 k) (Nat.shiftLeft 1 vid)
           mv im rs ds=(nt,nd) at _gs
         have hs' : (∀ t ∈ nt, ∃ idx < rs.length, ∃ c < k,
               im.testBit c=true∧im.testBit k=true ∧
               _b rs idx=Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 k) ∧
               t=Nat.lor (Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 k)) bit) ∧
             (∀ td ∈ nd, ∃ idx < rs.length, ∃ c < k,
               im.testBit c=true∧im.testBit k=true ∧
               _b rs idx=Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 k) ∧
               td=Nat.lor (Nat.lor (_b nb' c) (_b nb' k)) mv) ∧
             (∀ idx < rs.length, ∀ c < k,
               _b rs idx=Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 k) →
               im.testBit c=true → im.testBit k=true →
               Nat.lor (Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 k)) bit ∈ nt ∧
               Nat.lor (Nat.lor (_b nb' c) (_b nb' k)) mv ∈ nd) := by
           simpa only [_gs,Prod.fst,Prod.snd] using hs
         rcases hs' with ⟨hst,hsd,hsa⟩
         have hpairSound:∀ idx < rs.length, ∀ c < k,
             _b rs idx=Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 k) →
             _aE c k := by
           intro idx hi c hc heq
           obtain ⟨b,a,hba',_,hab,hr,_⟩:=hp idx hi
           have hij:=hpair_inj b a c k hba' hc (hr.symm.trans heq)
           rcases hij with ⟨rfl,rfl⟩
           exact hab
         have hnewt:∀ t ∈ nt, ∃ c,c < k∧_aE c k ∧
             _aE c vid ∧
             t = Nat.lor (Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 k)) bit := by
           intro t _cm
           obtain ⟨idx,hi,c,hc,hcb,_,heq,ht'⟩:=hst t _cm
           exact ⟨c,hc,hpairSound idx hi c hc heq,
             (him c (by omega)).1 hcb, ht'⟩
         have hnewd:∀ t ∈ nd, ∃ c,c < k∧_aE c k ∧
             _aE c vid ∧
             t = Nat.lor (Nat.lor (_b nb' c) (_b nb' k)) mv := by
           intro t _cm
           obtain ⟨idx,hi,c,hc,hcb,_,heq,ht'⟩:=hsd t _cm
           exact ⟨c,hc,hpairSound idx hi c hc heq,
             (him c (by omega)).1 hcb, ht'⟩
         have hnewall:∀ c,c < k → _aE c k → _aE c vid →
             Nat.lor (Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 k)) bit ∈ nt ∧
             Nat.lor (Nat.lor (_b nb' c) (_b nb' k)) mv ∈ nd := by
           intro c hc hck hcv
           have hpk:P k c k:=Or.inl hk
           obtain ⟨idx,hi,heq,_⟩:=hpa c k hc hpk hck
           exact hsa idx hi c hc heq ((him c (by omega)).2 hcv) _bw
         simp only [_cu,_cv,hx,if_false,hresBit,Prod.fst,Prod.snd]
         dsimp only [_fk]
         refine ⟨by simp [_ba], ?_, ?_, ?_, ?_, ?_⟩
         · intro idx hi
           cases idx with
           | zero =>
             refine ⟨k,vid,hk, ?_,hinc, ?_, ?_⟩
             · exact Or.inr ⟨rfl, by omega⟩
             · simp [_p,_q,_r,bit]
             · simp [_p,_q,_r,hba,hlast]
           | succ idx =>
             have hi' : idx < rs.length := by simpa using hi
             obtain ⟨b,a,hba',ha,hab,hr,hd'⟩:=hp idx hi'
             exact ⟨b, a, hba', hpmono k b a ha, hab, by simpa [ _p, _q, _r] using hr,
               by simpa [ _p, _q, _r] using hd'⟩
         · intro b a hba' ha hab
           rcases _gu k b a ha with ha' | ⟨rfl,rfl⟩
           · obtain ⟨idx,hi,hr,hd'⟩:=hpa b a hba' ha' hab
             refine ⟨idx + 1, by simpa using hi, ?_, ?_⟩
             · simpa [_p,_q,_r] using hr
             · simpa [_p,_q,_r] using hd'
           · refine ⟨0, by simp, ?_, ?_⟩
             · simp [_p,_q,_r,bit]
             · simp [_p,_q,_r,hba,hlast]
         · intro t _cm
           rcases List.mem_append.mp _cm with _cm | _cm
           · obtain ⟨c,hc,hck,hcv,heq⟩:=hnewt t _cm
             exact ⟨c, k, vid, hc, hk, Or.inr ⟨rfl, by omega⟩,
               hck, hcv, hinc, by simpa [bit] using heq⟩
           · obtain ⟨c,b,a,hcb,hba',ha,hcbi,hcai,hbai,heq⟩:=ht t _cm
             exact ⟨c,b,a,hcb,hba',hpmono k b a ha,
               hcbi,hcai,hbai,heq⟩
         · intro t _cm
           rcases List.mem_append.mp _cm with _cm | _cm
           · obtain ⟨c,hc,hck,hcv,heq⟩:=hnewd t _cm
             exact ⟨c, k, vid, hc, hk, Or.inr ⟨rfl, by omega⟩,
               hck, hcv, hinc, by simpa [hlast] using heq⟩
           · obtain ⟨c,b,a,hcb,hba',ha,hcbi,hcai,hbai,heq⟩:=hd t _cm
             exact ⟨c,b,a,hcb,hba',hpmono k b a ha,
               hcbi,hcai,hbai,heq⟩
         · intro c b a hcb hba' ha hcbi hcai hbai
           rcases _gu k b a ha with ha' | ⟨rfl,rfl⟩
           · obtain ⟨ht',hd'⟩:=hta c b a hcb hba' ha' hcbi hcai hbai
             exact ⟨List.mem_append.mpr (Or.inr ht'),
               List.mem_append.mpr (Or.inr hd')⟩
           · obtain ⟨ht',hd'⟩:=hnewall c hcb hcbi hcai
             exact ⟨List.mem_append.mpr (Or.inl (by simpa [bit] using ht')),
               List.mem_append.mpr (Or.inl (by simpa [hlast] using hd'))⟩
   have loop:∀ bs k rs ds ts us,
       k+bs.length=vid →
       (∀ j < bs.length,_b bs j=_b nb' (k+j)) →
       _fk k rs ds ts us →
       let res := _z bit mv im k bs rs ds ts us
       _fk vid res.1 res.2.1 res.2.2.1 res.2.2.2 := by
     intro bs
     induction bs with
     | nil =>
       intro k rs ds ts us hk _ hL
       have : k = vid := by simpa using hk
       subst k
       simpa [_cu,_cv] using hL
     | cons ba bs ih =>
       intro k rs ds ts us hk hbs hL
       have hk' : k < vid := by simp at hk; omega
       have hba : ba = _b nb' k := by
         simpa [ _p, _q, _r] using hbs 0 (by simp)
       have _eY : ∀ j < bs.length, _b bs j = _b nb' (k + 1 + j) := by
         intro j hj
         have h := hbs (j + 1) (by simpa using hj)
         simpa [_p,_q,_r,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
       have _gq:=one_step k ba rs ds ts us hk' hba hL
       by_cases hx:Nat.beq (Nat.land (Nat.shiftRight im k) 1) 0=true
       · simp only [_cu,_cv,hx,if_true] at _gq ⊢
         exact ih (k + 1) rs ds ts us (by simp at hk; omega) _eY _gq
       · have hx' : Nat.beq (Nat.land (Nat.shiftRight im k) 1) 0 = false := by
           cases h:Nat.beq (Nat.land (Nat.shiftRight im k) 1) 0 with
           | false => rfl
           | true => exact False.elim (hx h)
         cases _gs:_bn (Nat.shiftLeft 1 k) bit mv im rs ds with
         | mk nt nd =>
           simp only [_cu,_cv,hx',if_false,_gs] at _gq ⊢
           exact ih (k+1)
             (Nat.lor (Nat.shiftLeft 1 k) bit :: rs)
             (Nat.lor ba mv :: ds) (nt ++ ts) (nd ++ us)
             (by simp at hk; omega) _eY _gq
   have hbs : ∀ j < nb.length, _b nb j = _b nb' (0 + j) := by
     intro j hj
     simpa using (hget j hj).symm
   have _gH := loop nb 0 rps pds trs tds (by simp [vid]) hbs hstart
   try dsimp only at _gH ⊢
   rcases _gH with ⟨_ba,hp,hpa,ht,hd,hta⟩
   unfold _w
   refine ⟨_ba, ?_, ?_, ?_, ?_, ?_⟩
   · intro idx hi
     obtain ⟨b,a,hba,ha,hab,hr,hd'⟩:=hp idx hi
     exact ⟨b,a,hba,(hpend b a hba).1 ha,hab,hr,hd'⟩
   · intro b a hba ha hab
     exact hpa b a hba ((hpend b a hba).2 ha) hab
   · intro t _cm
     obtain ⟨c,b,a,hcb,hba,ha,hcbi,hcai,hbai,heq⟩:=ht t _cm
     exact ⟨c,b,a,hcb,hba,(hpend b a hba).1 ha,
       hcbi,hcai,hbai,heq⟩
   · intro t _cm
     obtain ⟨c,b,a,hcb,hba,ha,hcbi,hcai,hbai,heq⟩:=hd t _cm
     exact ⟨c,b,a,hcb,hba,(hpend b a hba).1 ha,
       hcbi,hcai,hbai,heq⟩
   · intro c b a hcb hba ha hcbi hcai hbai
     exact hta c b a hcb hba ((hpend b a hba).2 ha) hcbi hcai hbai
 try clear _aG
 have _cr {P : Type} [PartialOrder P] (prev done : List P) (w : P) (_ep : ∀ u ∈ prev, ¬ w ≤ u) (hd : ∀ u ∈ done, ¬ u ≤ w ∧ ¬ w ≤ u) : _d (prev ++ done) ++ [Nat.lor (_m prev w) (Nat.shiftLeft 1 (prev.length + done.length))] = _d (prev ++ (done ++ [w])) := by
   classical
   let old := prev ++ done
   have _ba : old.length = prev.length + done.length := by simp -zetaDelta [old]
   have hn (i : ℕ) (hi : i < old.length) : ¬ w ≤ old[i] := by
     have hm : old[i] ∈ prev ++ done := by
       simpa -zetaDelta [old] using (List.getElem_mem hi)
     rcases List.mem_append.mp hm with hp | hp
     · exact _ep _ hp
     · exact (hd _ hp).2
   have hold (i:ℕ) (hi:i < old.length) :
       (old ++ [w])[i]'(by simp -zetaDelta; omega) = old[i] := by
     simp -zetaDelta [List.getElem_append_left,hi]
   have hlast : (old ++ [w])[old.length] = w := by simp -zetaDelta
   have _f0 (i:ℕ) (hi:i < prev.length) :
       prev[i] ≤ w ↔ prev[i] < w := by
     have hb:¬ w ≤ prev[i]:=_ep _ (List.getElem_mem hi)
     constructor
     · intro h
       exact lt_of_le_of_ne h (by
         intro he
         apply hb
         simpa -zetaDelta [he])
     · exact le_of_lt
   have hdone (i:ℕ) (hi:prev.length ≤ i) (hj:i < old.length) :
       ¬ old[i] ≤ w := by
     have hk : i - prev.length < done.length := by rw [_ba] at hj; omega
     have he : old[i] = done[i - prev.length] := by
       simp -zetaDelta [old,List.getElem_append_right,hi]
     rw [he]
     exact (hd _ (List.getElem_mem hk)).1
   rw [← List.append_assoc]
   change _d old ++
       [Nat.lor (_m prev w) (Nat.shiftLeft 1 (prev.length+done.length))] =
     _d (old ++ [w])
   apply List.ext_getElem
   · simp -zetaDelta [_g]
   · intro j hj₁ hj₂
     by_cases hj:j < old.length
     · have hjb : j < (_d old).length := by
         simpa -zetaDelta [_g] using hj
       have hjfull : j < (old ++ [w]).length := by simp -zetaDelta; omega
       rw [List.getElem_append_left hjb]
       apply Nat.eq_of_testBit_eq
       intro i
       rw [← _v (_d old) j hjb,
         ← _v (_d (old ++ [w])) j
           (by simpa -zetaDelta [_g] using hjfull)]
       rw [_e old hj,
         _e (old ++ [w]) hjfull]
       by_cases hi:i < old.length
       · have hle:i ≤ old.length:=Nat.le_of_lt hi
         simp -zetaDelta [hi,hle,hold i hi,hold j hj]
       · by_cases he:i=old.length
         · subst i
           simp -zetaDelta [hold j hj,hlast,hn j hj]
         · have hgt : ¬ i ≤ old.length := by omega
           simp -zetaDelta [hi,hold j hj,hgt]
     · have hjlen : j = old.length := by
         have : j < old.length + 1 := by
           simpa -zetaDelta [_g] using hj₁
         omega
       subst j
       have hge : (_d old).length ≤ old.length := by
         simp -zetaDelta [_g]
       rw [List.getElem_append_right hge]
       simp -zetaDelta only [_g,Nat.sub_self,List.getElem_cons_zero]
       apply Nat.eq_of_testBit_eq
       intro i
       rw [← _v (_d (old ++ [w])) old.length
         (by simp -zetaDelta [_g])]
       rw [_e (old ++ [w]) (by simp -zetaDelta)]
       change ((_m prev w) ||| (1 <<< (prev.length+done.length))).testBit i=_
       rw [Nat.testBit_or]
       rw [_y]
       simp -zetaDelta only [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]
       by_cases hp:i < prev.length
       · have hi : i < old.length := by rw [_ba]; omega
         have hle:i ≤ old.length:=Nat.le_of_lt hi
         have hle' : i ≤ prev.length + done.length := by rw [← _ba]; exact hle
         have hne : i ≠ prev.length + done.length := by rw [← _ba]; omega
         have he : old[i] = prev[i] := by
           simp -zetaDelta [old,List.getElem_append_left,hp]
         simp -zetaDelta [hp,hi,hle,hle',hold i hi,hlast,he,_f0 i hp,_ba,
           hne,Ne.symm hne]
       · by_cases hi:i < old.length
         · have hn' := hdone i (by omega) hi
           have hle:i ≤ old.length:=Nat.le_of_lt hi
           have hne : i ≠ prev.length + done.length := by rw [← _ba]; omega
           simp -zetaDelta [hp,hi,hle,hold i hi,hlast,hn',_ba,hne,Ne.symm hne]
         · by_cases he:i=old.length
           · subst i
             simp -zetaDelta [hp,hlast,_ba]
           · have hgt : ¬ i ≤ old.length := by omega
             have hgt' : ¬ i ≤ prev.length + done.length := by rw [← _ba]; omega
             have hne : i ≠ prev.length + done.length := by rw [← _ba]; exact he
             simp -zetaDelta [hp,hi,hgt,hgt',_ba,hne,Ne.symm hne,he]
 have _ds {P:Type} [PartialOrder P]
     (prev done:List P) (w:P)
     (_ep:∀ u ∈ prev, ¬ w ≤ u)
     (hd:∀ u ∈ done, ¬ u ≤ w ∧ ¬ w ≤ u)
     (a:ℕ) (ha:a < prev.length+done.length) :
   let n := prev.length
   let r := done.length
   let full := (Nat.shiftLeft 1 n) - 1
   let m := _m prev w
   let im := Nat.lor (Nat.xor full m) (Nat.shiftLeft ((Nat.shiftLeft 1 r) - 1) n)
   im.testBit a=true ↔
     ¬ (prev ++ (done ++ [w]))[a]'(by simp; omega) ≤ w ∧
     ¬ w ≤ (prev ++ (done ++ [w]))[a]'(by simp; omega) := by
   classical
   try dsimp only
   change (((((1 <<< prev.length) - 1) ^^^ _m prev w) |||
     (((1 <<< done.length) - 1) <<< prev.length)).testBit a=true ↔ _)
   rw [Nat.testBit_or,Nat.testBit_xor]
   have _d7:(((1 <<< prev.length) - 1):ℕ).testBit a =
       decide (a < prev.length) := by
     exact _z42 prev.length a
   rw [_d7,_y]
   rw [Nat.testBit_shiftLeft]
   by_cases hp:a < prev.length
   · have hb:¬ w ≤ prev[a]:=_ep _ (List.getElem_mem hp)
     have hr : prev[a] ≤ w ↔ prev[a] < w := by
       constructor
       · intro h
         exact lt_of_le_of_ne h (by
           intro he
           apply hb
           simpa -zetaDelta [he])
       · exact le_of_lt
     simp -zetaDelta [hp,Nat.not_le_of_gt hp,List.getElem_append_left,hb,hr]
   · have hdidx : a - prev.length < done.length := by omega
     have _cm:done[a - prev.length] ∈ done:=List.getElem_mem hdidx
     have hc:=hd _ _cm
     have hle : prev.length ≤ a := by omega
     have hget :
         (prev ++ (done ++ [w]))[a]'(by simp -zetaDelta; omega) =
           done[a - prev.length] := by
       simp -zetaDelta [List.getElem_append_right,hle,List.getElem_append_left,hdidx]
     have _eO:(((1 <<< done.length) - 1):ℕ).testBit
         (a - prev.length) = true := by
       have h:=_z42 done.length (a - prev.length)
       change (((1 <<< done.length) - 1):ℕ).testBit
         (a - prev.length)=_ at h
       simpa -zetaDelta [hdidx] using h
     rw [hget]
     simp -zetaDelta [hp,hle,_eO,hc.1,hc.2]
 have _bX {P:Type} [PartialOrder P]
     (hsnoc:∀ (prev done:List P) (w:P),
       (∀ u ∈ prev, ¬ w ≤ u) → (∀ u ∈ done, ¬ u ≤ w ∧ ¬ w ≤ u) →
       _d (prev ++ done) ++
         [Nat.lor (_m prev w) (Nat.shiftLeft 1 (prev.length+done.length))] =
         _d (prev ++ (done ++ [w])))
     (him_bit:∀ (prev done:List P) (w:P),
       (∀ u ∈ prev, ¬ w ≤ u) → (∀ u ∈ done, ¬ u ≤ w ∧ ¬ w ≤ u) →
       ∀ (a:ℕ) (ha:a < prev.length+done.length),
         (Nat.lor (Nat.xor ((Nat.shiftLeft 1 prev.length) - 1) (_m prev w))
           (Nat.shiftLeft ((Nat.shiftLeft 1 done.length) - 1) prev.length)).testBit a=true ↔
           ¬ (prev ++ (done ++ [w]))[a]'(by simp; omega) ≤ w ∧
           ¬ w ≤ (prev ++ (done ++ [w]))[a]'(by simp; omega))
     (_eT:∀ (nb rps pds trs tds:List Nat) (mv im:Nat) (_aE:Nat → Nat → Prop),
       _w nb rps pds trs tds _aE →
       (∀ a < nb.length,im.testBit a=true ↔ _aE a nb.length) →
       let res := _z (Nat.shiftLeft 1 nb.length) mv im 0 nb rps pds trs tds
       _w (nb ++ [mv]) res.1 res.2.1 res.2.2.1 res.2.2.2 _aE)
     (prev nxt:List P)
     (_dv:∀ u ∈ prev, ∀ w ∈ nxt, ¬ w ≤ u)
     (_dw:∀ i (hi:i < nxt.length) j (hj:j < nxt.length),i ≠ j → ¬ nxt[i] ≤ nxt[j])
     (rps pds trs tds:List ℕ)
     (_gy:_w (_d prev) rps pds trs tds
       (fun i j => ∃ (hi:i < prev.length) (hj:j < prev.length),
         ¬ prev[i] ≤ prev[j] ∧ ¬ prev[j] ≤ prev[i])) :
   let n := prev.length
   let full := (Nat.shiftLeft 1 n) - 1
   let _bh := nxt.map (_m prev)
   let res := _br n full 0 _bh (_d prev) (_n prev) rps pds trs tds
   _w (_d (prev ++ nxt)) res.2.2.1 res.2.2.2.1 res.2.2.2.2.1 res.2.2.2.2.2
     (fun i j => ∃ (hi:i < (prev ++ nxt).length) (hj:j < (prev ++ nxt).length),
       ¬ (prev ++ nxt)[i] ≤ (prev ++ nxt)[j] ∧ ¬ (prev ++ nxt)[j] ≤ (prev ++ nxt)[i]) := by
   classical
   have inv_congr (nb rp pd tr td:List Nat) (inc1 inc2:Nat → Nat → Prop)
       (heq:∀ b a,b < a → a < nb.length → (inc1 b a ↔ inc2 b a))
       (h:_w nb rp pd tr td inc1) :
       _w nb rp pd tr td inc2 := by
     rcases h with ⟨hl,hp,hc,ht,hd,htc⟩
     refine ⟨hl, ?_, ?_, ?_, ?_, ?_⟩
     · intro i hi
       obtain ⟨b,a,hba,ha,hab,hr,hp⟩:=hp i hi
       exact ⟨b,a,hba,ha,(heq b a hba ha).mp hab,hr,hp⟩
     · intro b a hba ha hab
       exact hc b a hba ha ((heq b a hba ha).mpr hab)
     · intro t htmem
       obtain ⟨c,b,a,hcb,hba,ha,hcb',hca,hba',he⟩:=ht t htmem
       exact ⟨c,b,a,hcb,hba,ha,
         (heq c b hcb (by omega)).mp hcb',
         (heq c a (by omega) ha).mp hca,
         (heq b a hba ha).mp hba',he⟩
     · intro t htmem
       obtain ⟨c,b,a,hcb,hba,ha,hcb',hca,hba',he⟩:=hd t htmem
       exact ⟨c,b,a,hcb,hba,ha,
         (heq c b hcb (by omega)).mp hcb',
         (heq c a (by omega) ha).mp hca,
         (heq b a hba ha).mp hba',he⟩
     · intro c b a hcb hba ha hcb' hca hba'
       exact htc c b a hcb hba ha
         ((heq c b hcb (by omega)).mpr hcb')
         ((heq c a (by omega) ha).mpr hca)
         ((heq b a hba ha).mpr hba')
   let inc : List P → Nat → Nat → Prop := fun xs i j =>
     ∃ (hi:i < xs.length) (hj:j < xs.length),
       ¬ xs[i] ≤ xs[j] ∧ ¬ xs[j] ≤ xs[i]
   have inc_append (xs ys:List P) (i j:Nat)
       (hi:i < xs.length) (hj:j < xs.length) :
       inc xs i j ↔ inc (xs ++ ys) i j := by
     have hi' : i < xs.length + ys.length := by omega
     have hj' : j < xs.length + ys.length := by omega
     simp -zetaDelta [inc,List.getElem_append_left,hi,hj,hi',hj']
   have go:∀ (ws done:List P) (no rp pd tr td:List Nat),
       nxt=done ++ ws →
       _w (_d (prev ++ done)) rp pd tr td
         (inc (prev ++ done)) →
       let res := _br prev.length ((Nat.shiftLeft 1 prev.length) - 1)
         done.length (ws.map (_m prev)) (_d (prev ++ done))
         no rp pd tr td
       _w (_d (prev ++ nxt))
         res.2.2.1 res.2.2.2.1 res.2.2.2.2.1 res.2.2.2.2.2
         (inc (prev ++ nxt)) := by
     intro ws
     induction ws with
     | nil =>
       intro done no rp pd tr td _fv hcur
       have hd : nxt = done := by simpa -zetaDelta using _fv
       simpa -zetaDelta [hd,_cf,_cg] using hcur
     | cons w ws ih =>
       intro done no rp pd tr td _fv hcur
       have hwmem : w ∈ nxt := by
         rw [_fv]
         simp -zetaDelta
       have _ep : ∀ u ∈ prev, ¬ w ≤ u := by
         intro u hu
         exact _dv u hu w hwmem
       have _fh : ∀ u ∈ done, ¬ u ≤ w ∧ ¬ w ≤ u := by
         intro u hu
         obtain ⟨i,hi,hui⟩:=List.mem_iff_getElem.mp hu
         have hiN : i < nxt.length := by
           rw [_fv]
           simp -zetaDelta
           omega
         have hwN : done.length < nxt.length := by
           rw [_fv]
           simp -zetaDelta
         have hival : nxt[i]'hiN = u := by
           simpa -zetaDelta [_fv,List.getElem_append_left,hi] using hui
         have hwval : nxt[done.length]'hwN = w := by
           simp -zetaDelta [_fv]
         have hne : i ≠ done.length := by omega
         constructor
         · have h:=_dw i hiN done.length hwN hne
           simpa -zetaDelta [hival,hwval] using h
         · have h:=_dw done.length hwN i hiN (Ne.symm hne)
           simpa -zetaDelta [hival,hwval] using h
       have hlift :
           _w (_d (prev ++ done)) rp pd tr td
             (inc (prev ++ (done ++ [w]))) := by
         apply inv_congr _ _ _ _ _ (inc (prev ++ done)) _ ?_ hcur
         intro b a hba ha
         have ha' : a < (prev ++ done).length := by
           simpa -zetaDelta [_g] using ha
         have hb' : b < (prev ++ done).length := by omega
         simpa -zetaDelta [List.append_assoc] using inc_append (prev ++ done) [w] b a hb' ha'
       have hlast :
           (prev ++ (done ++ [w]))[prev.length + done.length]'(by simp -zetaDelta) = w := by
         simpa -zetaDelta [List.append_assoc] using
           (show ((prev ++ done) ++ [w])[(prev ++ done).length]'(by simp -zetaDelta) = w by simp -zetaDelta)
       have hbits:∀ a < (_d (prev ++ done)).length,
           (Nat.lor
             (Nat.xor ((Nat.shiftLeft 1 prev.length) - 1) (_m prev w))
             (Nat.shiftLeft ((Nat.shiftLeft 1 done.length) - 1) prev.length)).testBit a=true ↔
           inc (prev ++ (done ++ [w])) a (_d (prev ++ done)).length := by
         intro a ha
         have ha' : a < prev.length + done.length := by
           simpa -zetaDelta [_g] using ha
         rw [him_bit prev done w _ep _fh a ha']
         constructor
         · intro h
           refine ⟨by simp -zetaDelta; omega, by simp -zetaDelta [_g], ?_, ?_⟩
           · simpa -zetaDelta [_g,hlast] using h.1
           · simpa -zetaDelta [_g,hlast] using h.2
         · rintro ⟨_,_,h₁,h₂⟩
           constructor
           · simpa -zetaDelta [_g,hlast] using h₁
           · simpa -zetaDelta [_g,hlast] using h₂
       let im := Nat.lor
         (Nat.xor ((Nat.shiftLeft 1 prev.length) - 1) (_m prev w))
         (Nat.shiftLeft ((Nat.shiftLeft 1 done.length) - 1) prev.length)
       let mv := Nat.lor (_m prev w)
         (Nat.shiftLeft 1 (prev.length+done.length))
       rcases _gs:_z
           (Nat.shiftLeft 1 (prev.length+done.length)) mv im 0
           (_d (prev ++ done)) rp pd tr td with ⟨rr,pp,tt,dd⟩
       have _gq:_w (_d (prev ++ (done ++ [w])))
           rr pp tt dd (inc (prev ++ (done ++ [w]))) := by
         have h:=_eT (_d (prev ++ done)) rp pd tr td mv im
           (inc (prev ++ (done ++ [w]))) hlift (by simpa -zetaDelta [im] using hbits)
         have _ba:(_d (prev ++ done)).length =
             prev.length + done.length := by
           simp -zetaDelta [_g]
         change _w (_d (prev ++ done) ++ [mv])
           (_z (Nat.shiftLeft 1 (_d (prev ++ done)).length)
             mv im 0 (_d (prev ++ done)) rp pd tr td).1
           (_z (Nat.shiftLeft 1 (_d (prev ++ done)).length)
             mv im 0 (_d (prev ++ done)) rp pd tr td).2.1
           (_z (Nat.shiftLeft 1 (_d (prev ++ done)).length)
             mv im 0 (_d (prev ++ done)) rp pd tr td).2.2.1
           (_z (Nat.shiftLeft 1 (_d (prev ++ done)).length)
             mv im 0 (_d (prev ++ done)) rp pd tr td).2.2.2
           (inc (prev ++ (done ++ [w]))) at h
         rw [_ba,_gs] at h
         simpa -zetaDelta only [mv,hsnoc prev done w _ep _fh] using h
       have hsplit' : nxt = (done ++ [w]) ++ ws := by
         simpa -zetaDelta [List.append_assoc] using _fv
       have hrec:=ih (done ++ [w])
         (_b0 (_m prev w)
           (Nat.shiftLeft 1 (prev.length+done.length)) (no.take prev.length) ++
           no.drop prev.length ++ [0])
         rr pp tt dd hsplit' _gq
       have _hq:=_gs
       dsimp only [mv,im] at _hq
       simpa -zetaDelta only [List.map_cons,_cf,_cg,List.length_append,
         List.length_singleton,Nat.add_assoc, ← hsnoc prev done w _ep _fh,
         _hq] using hrec
   have hstart :
       _w (_d (prev ++ [])) rps pds trs tds
         (inc (prev ++ [])) := by
     simpa -zetaDelta [inc] using _gy
   simpa -zetaDelta [inc] using
     go nxt [] (_n prev) rps pds trs tds (by simp -zetaDelta) hstart
 have _bS (P:Type) [PartialOrder P] [Fintype P]
     (_f:P → P → Prop) (r t:ℕ) [DecidablePred (· ∈ _Y P (r - 1))]
     (hr:1 ≤ r)
     (_e9:∃ suf,_k P _f r t=_k P _f r (r - 1) ++ suf)
     (hb_len:(_k P _f r (r - 1)).length=(_bo P (r - 1)).ncard) :
   let b := (_bo P (r - 1)).ncard
   _bv b ((Nat.shiftLeft 1 b) - 1) 0 (_d (_k P _f r t)) =
     _C (_k P _f r t) (fun x => decide (x ∈ _Y P (r - 1))) := by
   classical
   try dsimp only
   let _a := _k P _f r t
   let front := _k P _f r (r - 1)
   let b := (_bo P (r - 1)).ncard
   have _ba:front.length=b:=hb_len
   obtain ⟨suf,hsuf⟩:=_e9
   have hp:_a=front ++ suf:=hsuf
   have hn:_a.Nodup:=_a3 P _f r t
   have _dU : _bo P (r - 1) ⊆ _Y P r := by
     intro x hx
     apply _X P r
     change ∃ q ≤ r - 1,x ∈ _c P q at hx
     change ∃ q ≤ r,x ∈ _c P q
     obtain ⟨q,hq,hxq⟩:=hx
     exact ⟨q,le_trans hq (Nat.sub_le r 1),hxq⟩
   have hfront (x : P) : x ∈ front ↔ x ∈ _bo P (r - 1) := by
     change x ∈ _k P _f r (r - 1) ↔ _
     rw [_aO]
     constructor
     · intro h
       exact h.1
     · intro h
       exact ⟨h,_dU h⟩
   have hfrontlen : front.length ≤ _a.length := by
     rw [hp,List.length_append]
     omega
   have hget (i:Nat) (hi:i < front.length) :
       _a[i]'(by omega) = front[i] := by
     simp -zetaDelta [hp,hi]
   have _fu (i:Nat) (hi:i < _a.length) :
       i < b ↔ _a[i] ∈ _bo P (r - 1) := by
     constructor
     · intro hib
       have hif : i < front.length := by omega
       apply (hfront _).mp
       rw [hget i hif]
       exact List.getElem_mem hif
     · intro hm
       have hm' : _a[i] ∈ front:=(hfront _).mpr hm
       rw [List.mem_iff_getElem] at hm'
       obtain ⟨j,hj,he⟩:=hm'
       have hjv : j < _a.length := by omega
       have he' : _a[i] = _a[j] := by
         rw [hget j hj]
         exact he.symm
       have e:=_z44 _a hn i j hi hjv he'
       omega
   have hrepresent (x:P) :
       x ∈ _bo P (r - 1) ↔
         ∃ i, ∃ hi : i < _a.length, i < b ∧ _a[i] = x := by
     constructor
     · intro hx
       have hx' : x ∈ front:=(hfront x).mpr hx
       rw [List.mem_iff_getElem] at hx'
       obtain ⟨i,hi,he⟩:=hx'
       have hiv : i < _a.length := by omega
       refine ⟨i, hiv, by omega, ?_⟩
       rw [hget i hi]
       exact he
     · rintro ⟨i,hi,hib,he⟩
       rw [← he]
       exact (_fu i hi).mp hib
   have _gQ (n : Nat) : (∑ i ∈ Finset.range n, 2 ^ i) = 2 ^ n - 1 := by
     induction n with
     | zero => simp -zetaDelta
     | succ n ih =>
         rw [Finset.sum_range_succ,ih,pow_succ]
         have hpw : 0 < 2 ^ n := pow_pos (by omega) n
         omega
   have _eO (i:Nat) :
       ((Nat.shiftLeft 1 b) - 1).testBit i = decide (i < b) := by
     have h:=_z35 b (fun _ => True) i
     simp -zetaDelta only [Finset.filter_true,and_true] at h
     rw [_gQ] at h
     simpa -zetaDelta [Nat.shiftLeft_eq] using h
   have hland (v:Nat) (hv:v < _a.length) :
       Nat.land (_b (_d _a) v) ((Nat.shiftLeft 1 b) - 1) =
           ((Nat.shiftLeft 1 b) - 1) ↔
         ∀ x ∈ _bo P (r - 1), x ≤ _a[v] := by
     constructor
     · intro he x hx
       obtain ⟨i,hi,hib,hix⟩:=(hrepresent x).mp hx
       have hb:=congrArg (fun n:Nat => n.testBit i) he
       change ((_b (_d _a) v) &&& ((Nat.shiftLeft 1 b) - 1)).testBit i =
         ((Nat.shiftLeft 1 b) - 1).testBit i at hb
       rw [Nat.testBit_and,_eO,_e _a hv] at hb
       simp -zetaDelta only [hib,decide_true,Bool.and_true] at hb
       have hex:∃ hi:i < _a.length,_a[i] ≤ _a[v]:=of_decide_eq_true hb
       obtain ⟨_,hle⟩:=hex
       simpa -zetaDelta [hix] using hle
     · intro hall
       apply Nat.eq_of_testBit_eq
       intro i
       change ((_b (_d _a) v) &&& ((Nat.shiftLeft 1 b) - 1)).testBit i =
         ((Nat.shiftLeft 1 b) - 1).testBit i
       rw [Nat.testBit_and,_eO,_e _a hv]
       by_cases hib:i < b
       · have hi : i < _a.length := by omega
         have hx:_a[i] ∈ _bo P (r - 1):=(_fu i hi).mp hib
         have hex:∃ hi:i < _a.length,_a[i] ≤ _a[v] :=
           ⟨hi,hall _ hx⟩
         simp -zetaDelta [hib,hex]
       · simp -zetaDelta [hib]
   apply _z43
   · exact _ak b ((Nat.shiftLeft 1 b) - 1) (_d _a)
   · unfold _C
     exact List.pairwise_lt_range.filter _
   · intro v
     rw [_by,_g]
     have hrhs:v ∈ _C _a
         (fun x => decide (x ∈ _Y P (r - 1))) ↔
         ∃ hv : v < _a.length, _a[v] ∈ _Y P (r - 1) := by
       by_cases hv:v < _a.length
       · simp -zetaDelta [_C,hv]
       · simp -zetaDelta [_C,hv]
     rw [hrhs]
     change (v < _a.length ∧
       (v < b∨Nat.land (_b (_d _a) v) ((Nat.shiftLeft 1 b) - 1) ≠
         ((Nat.shiftLeft 1 b) - 1))) ↔
       (∃ hv:v < _a.length,_a[v] ∈ _Y P (r - 1))
     by_cases hv:v < _a.length
     · have hR:(∃ h:v < _a.length,_a[v] ∈ _Y P (r - 1)) ↔
           _a[v] ∈ _Y P (r - 1) := by
         constructor
         · rintro ⟨_,h⟩
           exact h
         · intro h
           exact ⟨hv,h⟩
       rw [hR,_bF P (r - 1) _a[v],
         ← _fu v hv, ← hland v hv]
       simp -zetaDelta only [hv,true_and]
     · simp -zetaDelta [hv]
 try clear _bF _by _ak
 have _a6 (P : Type) [PartialOrder P] [Fintype P] (_f : P → P → Prop) (r t : ℕ) [DecidablePred (· ∈ _Y P (r - 1))] (_f1 : _bv (_bo P (r - 1)).ncard ((Nat.shiftLeft 1 (_bo P (r - 1)).ncard) - 1) 0 (_d (_k P _f r t)) = _C (_k P _f r t) (fun x => decide (x ∈ _Y P (r - 1)))) (_ga : (_k P _f r t).filter (fun x => decide (x ∈ _Y P (r - 1))) = _k P _f (r - 1) t) : _dC (_bo P (r - 1)).ncard (_d (_k P _f r t)) = _d (_k P _f (r - 1) t) := by
   let vs := _k P _f r t
   let ws := _k P _f (r - 1) t
   let p : P → Bool := fun x => decide (x ∈ _Y P (r - 1))
   let ks := _C vs p
   let n := (_bo P (r - 1)).ncard
   change _bv n ((Nat.shiftLeft 1 n) - 1) 0 (_d vs)=ks at _f1
   change vs.filter p=ws at _ga
   change _dC n (_d vs)=_d ws
   have _ba : ks.length = ws.length := by
     dsimp only [ks]
     rw [_ai,_ga]
   have hkbound (k : Nat) (hk : k < ks.length) : ks[k] < vs.length := by
     have hm:ks[k] ∈ _C vs p:=List.getElem_mem hk
     have hm' : ks[k] ∈ List.range vs.length := by
       exact List.mem_of_mem_filter (show ks[k] ∈
         (List.range vs.length).filter
           (fun i => if hi:i < vs.length then p vs[i] else false) from hm)
     exact List.mem_range.mp hm'
   have hget (k:Nat) (hk:k < ks.length) :
       ws[k]'(by omega) = vs[ks[k]]'(hkbound k hk) := by
     simpa -zetaDelta only [_ga] using _aL vs p k hk
   apply List.ext_getElem
   · rw [_aS,_f1]
     change (_C vs p).length=_
     rw [_ai,_ga,_g]
   · intro i hi hi'
     have hiK : i < ks.length := by
       have he:=hi
       rw [_aS,_f1] at he
       exact he
     have hiw : i < ws.length := by
       simpa -zetaDelta only [_g] using hi'
     rw [← _v _ _ hi, ← _v _ _ hi']
     apply Nat.eq_of_testBit_eq
     intro j
     have ht :
         (_b (_dC n (_d vs)) i).testBit j =
           if hj:j < ks.length then
             (_b (_d vs) ks[i]).testBit ks[j]
           else false := by
       simpa -zetaDelta only [_f1] using
         (_U n (_d vs) i j
           (by simpa -zetaDelta only [_f1] using hiK))
     rw [ht]
     by_cases hj:j < ks.length
     · have hjw : j < ws.length := by omega
       simp -zetaDelta only [dif_pos hj]
       rw [_e vs (hkbound i hiK)]
       rw [_e ws hiw]
       simp -zetaDelta [hjw,hkbound j hj, ← hget i hiK, ← hget j hj]
     · have hjw : ¬ j < ws.length := by omega
       simp -zetaDelta only [dif_neg hj]
       rw [_e ws hiw]
       simp -zetaDelta [hjw]
 try clear _aS _aL _ai _U
 have _cO {P : Type} [PartialOrder P] [Fintype P] (_a : List P) (_ah : _a.Nodup) (pds tds : List ℕ) (hd_erase : ∀ D ∈ _dc (_d _a) pds tds, (∃ z0 < _a.length, D.testBit z0 = true) ∧ (∀ z < _a.length, D.testBit z = true → Nat.land D (_b (_n _a) z) = 0 → Nat.xor D (Nat.shiftLeft 1 z) = 0 ∨ Nat.xor D (Nat.shiftLeft 1 z) ∈ _dc (_d _a) pds tds)) : _fV _a 0 = 1 ∧ (∀ D ∈ _dc (_d _a) pds tds, ∀ z < _a.length, D.testBit z = true → Nat.land D (_b (_n _a) z) = 0 → Nat.xor D (Nat.shiftLeft 1 z) = 0 ∨ Nat.xor D (Nat.shiftLeft 1 z) ∈ _dc (_d _a) pds tds) ∧ (∀ D ∈ _dc (_d _a) pds tds, _fV _a D = ∑ z ∈ (Finset.range _a.length).filter (fun z => D.testBit z = true ∧ Nat.land D (_b (_n _a) z) = 0), _fV _a (Nat.xor D (Nat.shiftLeft 1 z))) := by
   try clear _bq _S _X _ca _aK _aA _G _F _I _V _cj _eV _b6 _b7 _cf _cg _cu _cv _af _aZ _df _dg _dp _dq _cT _cU _cR _cS _cL _cM _cA _cB _cX _cY _aU _c4 _c5 _at _p _q _r _c2 _c3 _az _cF _cG _b2 _b8 _b9 _cd _ce _cP _cQ _bx _bG _bH _bI _bJ _bs _ch _ci _ay _di _dj _c9 _da _co _cp _cZ _c0 _c1 _b3 _b4 _b5 _bj _dn _do _c7 _c8 _cH _cI _cJ _cK _bX _aY _bT _bc _o _u _aD _cr _W _K _am _B _ds _dr _cx _dm _bz _R _a6 _ap _bL _bM _ab _aI _v _t _bi _T _M _D _bg _aX _bd _Z _bS _H _aJ _al _bU _aT _ad _g _bf _aM _ac _O _ao _ag _aN _bp _aC _L _dd _aP _aQ _aR _aO _l _P _Q _a4 _aH _a5 _a3 _A _aB _J _au _bP _bV _bN _bO _bt _aw _as _bW _aq _e _y _an _ar _cz
   classical
   have mem_mask (M:ℕ) (x:P) :
       x ∈ _aF _a M ↔
         ∃ i, ∃ hi : i < _a.length, M.testBit i = true ∧ _a[i] = x := by
     simp -zetaDelta only [_a8]
     constructor
     · intro hx
       obtain ⟨i,hi,hx⟩:=Finset.mem_biUnion.mp hx
       have hir:=Finset.mem_filter.mp hi
       have hilt:i < _a.length:=Finset.mem_range.mp hir.1
       rw [dif_pos hilt] at hx
       exact ⟨i,hilt,hir.2,(Finset.mem_singleton.mp hx).symm⟩
     · rintro ⟨i,hi,hb,rfl⟩
       apply Finset.mem_biUnion.mpr
       refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,hb⟩, ?_⟩
       rw [dif_pos hi]
       exact Finset.mem_singleton_self _
   have mem_get (M i:ℕ) (hi:i < _a.length) :
       _a[i] ∈ _aF _a M ↔ M.testBit i = true := by
     rw [mem_mask]
     constructor
     · rintro ⟨j,hj,hb,heq⟩
       have hji:j=i:=(_ah.getElem_inj_iff).mp heq
       simpa -zetaDelta [hji] using hb
     · intro hb
       exact ⟨i,hi,hb,rfl⟩
   have erase_mask (D z:ℕ) (hz:z < _a.length)
       (hb:D.testBit z=true) :
       _aF _a (Nat.xor D (Nat.shiftLeft 1 z)) =
         (_aF _a D).erase _a[z] := by
     have _bw (i:ℕ) :
         (Nat.xor D (Nat.shiftLeft 1 z)).testBit i=true ↔
           D.testBit i = true ∧ i ≠ z := by
       by_cases hiz:i=z
       · subst i
         simp -zetaDelta [Nat.testBit_xor,Nat.shiftLeft_eq,Nat.testBit_two_pow,hb]
       · simp -zetaDelta [Nat.testBit_xor,Nat.shiftLeft_eq,Nat.testBit_two_pow,hiz,
           Ne.symm hiz]
     ext x
     rw [Finset.mem_erase,mem_mask,mem_mask]
     constructor
     · rintro ⟨i,hi,hbi,hix⟩
       have hh:=(_bw i).mp hbi
       refine ⟨?_,⟨i,hi,hh.1,hix⟩⟩
       intro hxz
       have heq:_a[i]=_a[z]:=hix.trans hxz
       exact hh.2 ((_ah.getElem_inj_iff).mp heq)
     · rintro ⟨hxz,i,hi,hbi,hix⟩
       refine ⟨i,hi,(_bw i).mpr ⟨hbi, ?_⟩,hix⟩
       intro hiz
       subst i
       exact hxz hix.symm
   have maximal_iff (D z:ℕ) (hz:z < _a.length) :
       _a[z] ∈ (_aF _a D).filter
           (fun x => ∀ y ∈ _aF _a D,x < y → False) ↔
         D.testBit z = true ∧ Nat.land D (_b (_n _a) z) = 0 := by
     rw [Finset.mem_filter,mem_get D z hz]
     constructor
     · rintro ⟨hb,hmax⟩
       refine ⟨hb, ?_⟩
       apply Nat.eq_of_testBit_eq
       intro i
       change (D &&& _b (_n _a) z).testBit i =
         (0:ℕ).testBit i
       rw [Nat.testBit_and]
       by_cases hbi:D.testBit i=true
       · rw [hbi,_i _a hz i]
         by_cases hi:i < _a.length
         · have hnlt : ¬ _a[z] < _a[i] := by
             intro hlt
             exact hmax _a[i] ((mem_get D i hi).mpr hbi) hlt
           simp -zetaDelta [hi,hnlt]
         · simp -zetaDelta [hi]
       · have hfalse : D.testBit i = false := by
           cases h:D.testBit i <;> simp_all -zetaDelta
         simp -zetaDelta [hfalse]
     · rintro ⟨hb,hland⟩
       refine ⟨hb, ?_⟩
       intro y hy hlt
       obtain ⟨i,hi,hbi,hiy⟩:=(mem_mask D y).mp hy
       have htest:=congrArg (fun n:ℕ => n.testBit i) hland
       change (D &&& _b (_n _a) z).testBit i =
         (0:ℕ).testBit i at htest
       rw [Nat.testBit_and,hbi,_i _a hz i] at htest
       have hex:∃ hj:i < _a.length,_a[z] < _a[i] :=
         ⟨hi,hiy ▸ hlt⟩
       simp -zetaDelta [hex] at htest
   constructor
   · have _gG : _aF _a 0 = ∅ := by
       simp -zetaDelta [_a8]
     simp -zetaDelta [_fV,_gG,_eI]
   constructor
   · intro D hD
     exact (hd_erase D hD).2
   · intro D hD
     obtain ⟨z0,hz0,hbz0⟩:=(hd_erase D hD).1
     have hne:(_aF _a D).Nonempty :=
       ⟨_a[z0],(mem_get D z0 hz0).mpr hbz0⟩
     change W P (_aF _a D) =
       ∑ z ∈ (Finset.range _a.length).filter
         (fun z => D.testBit z=true ∧
           Nat.land D (_b (_n _a) z)=0),
         W P (_aF _a (Nat.xor D (Nat.shiftLeft 1 z)))
     rw [_fd P (_aF _a D) hne]
     symm
     refine Finset.sum_bij
       (fun z hz => _a[z]'(Finset.mem_range.mp (Finset.mem_filter.mp hz).1))
       ?_ ?_ ?_ ?_
     · intro z hz
       have hzr:z < _a.length :=
         Finset.mem_range.mp (Finset.mem_filter.mp hz).1
       exact (maximal_iff D z hzr).mpr (Finset.mem_filter.mp hz).2
     · intro a ha b hb hab
       exact (_ah.getElem_inj_iff).mp hab
     · intro x hx
       have _eX:x ∈ _aF _a D:=(Finset.mem_filter.mp hx).1
       obtain ⟨i,hi,hbi,hix⟩:=(mem_mask D x).mp _eX
       refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩,hix⟩
       apply (maximal_iff D i hi).mp
       simpa -zetaDelta [hix] using hx
     · intro z hz
       have hzr:z < _a.length :=
         Finset.mem_range.mp (Finset.mem_filter.mp hz).1
       have hzb:D.testBit z=true:=(Finset.mem_filter.mp hz).2.1
       rw [erase_mask D z hzr hzb]
 try clear _eI _fd
 have _dS (P : Type) [PartialOrder P] [Fintype P] (_f : P → P → Prop) (r : ℕ) : (_h P _f r).length = (_Y P r).ncard := by
  classical
  have heq : (↑(_h P _f r).toFinset : Set P) = _Y P r := by
   ext x
   change x ∈ (_h P _f r).toFinset ↔ x ∈ _Y P r
   rw [List.mem_toFinset]
   exact _l P _f r x
  calc
   (_h P _f r).length =
     (_h P _f r).toFinset.card :=
    (List.toFinset_card_of_nodup (_A P _f r)).symm
   _ = (_Y P r).ncard := by
    rw [← heq,Set.ncard_coe_finset]
 have _dk (P:Type) [PartialOrder P] [Fintype P]
     (_f:P → P → Prop) (r:ℕ) (hr:r≤2) (hs0:2≤(_c P 0).ncard) :
   let _a := _h P _f r
   let s0 := (_c P 0).ncard
   let s1 := (_c P 1 ∩ _Y P r).ncard
   let s2 := (_c P 2 ∩ _Y P r).ncard
   let _j := _eD r s0 s1 s2
   _j=(_bo P r).ncard ∧
   _j ≤ _a.length ∧
   (∀ i (hi : i < _a.length), _a[i] ∈ _bo P r ↔ i < _j) := by
   classical
   let _a := _h P _f r
   let _j := _eD r (_c P 0).ncard
     (_c P 1 ∩ _Y P r).ncard (_c P 2 ∩ _Y P r).ncard
   change _j=(_bo P r).ncard∧_j ≤ _a.length ∧
     (∀ i (hi:i < _a.length),_a[i] ∈ _bo P r ↔ i < _j)
   have _ez : 2 ≤ Fintype.card P := by
     have h:=Set.ncard_le_ncard (Set.subset_univ (_c P 0))
       (Set.toFinite (Set.univ:Set P))
     simp -zetaDelta only [Set.ncard_univ,Nat.card_eq_fintype_card] at h
     omega
   have _ba : _j = (_k P _f r r).length := by
     dsimp only [_j]
     interval_cases r <;>
       simp -zetaDelta [_eD,_aZ,_cL,_cM,_ag,
         Nat.add_assoc]
   have hb:_j=(_bo P r).ncard :=
     _ba.trans (_aM P _f r r le_rfl)
   obtain ⟨suf,_e9,_⟩ :=
     _am P _f r r (Fintype.card P) (by omega)
   change _a=_k P _f r r ++ suf at _e9
   have hle : _j ≤ _a.length := by
     rw [_ba,_e9,List.length_append]
     omega
   have hget:∀ i (hi:i < (_k P _f r r).length),
       _a[i]'(by rw [_e9, List.length_append]; omega) =
         (_k P _f r r)[i] := by
     intro i hi
     simp -zetaDelta [_e9,hi]
   refine ⟨hb,hle, ?_⟩
   intro i hi
   constructor
   · intro hm
     have hm' : _a[i] ∈ _k P _f r r :=
       (_aO P _f r r _).2
         ⟨hm,_X P r hm⟩
     obtain ⟨j,hj,heq⟩:=List.getElem_of_mem hm'
     have hjv : j < _a.length := by omega
     have heqv:_a[j]'hjv=_a[i]:=(hget j hj).trans heq
     have hji:j=i :=
       (List.Nodup.getElem_inj_iff (_A P _f r)).mp heqv
     omega
   · intro hiB
     have hip : i < (_k P _f r r).length := by omega
     have hm:(_k P _f r r)[i] ∈ _k P _f r r :=
       List.getElem_mem hip
     have hm' : _a[i] ∈ _k P _f r r := by
       rw [hget i hip]
       exact hm
     exact ((_aO P _f r r _).1 hm').1
 have _eP (P:Type) [PartialOrder P] [Fintype P]
     (_f:P → P → Prop) (lk r t:ℕ) (hlk:_d5 lk P) :
   let prev := _k P _f r t
   let nxt := _fF P _f r (t + 1)
   _d3 r t lk (nxt.map (_m prev)) = true := by
   try clear _bq _S _ca _aK _aA _G _F _I _V _cO _cj _eV _b6 _b7 _cf _cg _cu _cv _af _aZ _df _dg _dp _dq _cT _cU _cR _cS _cL _cM _cA _cB _cX _cY _aU _c4 _c5 _at _p _q _r _c2 _c3 _az _cF _cG _b2 _b8 _b9 _cd _ce _cP _cQ _bx _bG _bH _bI _bJ _bs _a8 _ch _ci _ay _di _dj _c9 _da _co _cp _cZ _c0 _c1 _b3 _b4 _b5 _bj _dn _do _c7 _c8 _cH _cI _cJ _cK _bX _aY _bT _bc _o _u _aD _cr _W _K _am _B _ds _dr _cx _dm _bz _R _a6 _ap _bL _bM _dk _ab _aI _v _t _bi _T _M _D _bg _aX _bd _Z _bS _H _aJ _al _aT _g _bf _aM _dS _ac _O _ao _aN _bp _aC _L _dd _aP _aQ _aR _aO _l _P _a4 _aH _a5 _a3 _A _aB _J _au _bP _bV _bN _bO _bt _aw _as _bW _aq _e _i _an _ar _cz
   classical
   by_cases hr0:r=0
   · simp -zetaDelta [_d3,hr0]
   by_cases ht0:t=0
   · subst t
     by_cases hk0:lk=0
     · simp -zetaDelta [_d3,hk0]
     have beq_false (x y : Nat) (hxy : x ≠ y) : Nat.beq x y = false := by
       cases h:Nat.beq x y with
       | false => rfl
       | true => exact False.elim (hxy (Nat.eq_of_beq_eq_true h))
     have hrb:Nat.beq r 0=false:=beq_false r 0 hr0
     have hleaf :
         (if lk=0 then (_c P 0).ncard=3
          else if lk=1 then
            (_c P 0).ncard=2∧(_c P 1).ncard≤2
          else if lk=2 then
            (_c P 0).ncard=2∧(_c P 1).ncard=3 ∧
              ¬ (∃ y ∈ _c P 1, ∀ x ∈ _c P 0,x < y)
          else if lk=3 then
            (_c P 0).ncard=2∧(_c P 1).ncard=3 ∧
              (∃ y ∈ _c P 1, ∀ x ∈ _c P 0,x < y) ∧
              (∀ x ∈ _c P 0,
                ({z:P | ¬ x ≤ z ∧ ¬ z ≤ x}:Set P).ncard≤3)
          else if lk=4 then
            (_c P 0).ncard=2∧(_c P 1).ncard=3 ∧
              (∃ y ∈ _c P 1, ∀ x ∈ _c P 0,x < y) ∧
              (∀ x ∈ _c P 0,
                ({z:P | ¬ x ≤ z ∧ ¬ z ≤ x}:Set P).ncard≤4) ∧
              (∃ x ∈ _c P 0,
                4≤({z:P | ¬ x ≤ z ∧ ¬ z ≤ x}:Set P).ncard)
          else
            (_c P 0).ncard=2∧(_c P 1).ncard=3 ∧
              (∃ y ∈ _c P 1, ∀ x ∈ _c P 0,x < y) ∧
              (∃ x ∈ _c P 0,
                5 ≤ ({z : P | ¬ x ≤ z ∧ ¬ z ≤ x} : Set P).ncard)) := by
       simpa -zetaDelta only [_d5,_ad,_bU] using hlk
     have hm0 : (_c P 0).ncard = 2 := by
       have h:=hleaf
       simp -zetaDelta only [hk0,if_false] at h
       split_ifs at h <;> tauto
     have hinter : _c P 1 ∩ _Y P r = _c P 1 := by
       ext x
       constructor
       · exact fun h => h.1
       · intro hx
         exact ⟨hx, _X P r ⟨1, by omega, hx⟩⟩
     let prev := _k P _f r 0
     let nxt := _fF P _f r 1
     have hp : prev = _aj _f (_c P 0) := by
       rfl
     have hn:nxt =
         _aj (_E prev _f) (_c P 1) := by
       change _aj (_E prev _f)
         (_c P 1 ∩ _Y P r)=_
       rw [hinter]
     have hplen : prev.length = 2 := by
       rw [hp,_ag,hm0]
     have hnlen : nxt.length = (_c P 1).ncard := by
       rw [hn,_ag]
     have hpmem (x : P) : x ∈ prev ↔ x ∈ _c P 0 := by
       rw [hp,_Q]
     have _gY (x : P) : x ∈ nxt ↔ x ∈ _c P 1 := by
       rw [hn,_Q]
     have _d7 (y:P) :
         Nat.land (_m prev y) 3=3 ↔
           ∀ x ∈ _c P 0, x < y := by
       have hb := (_z40 0 1 1 (by omega)).2 (_m prev y)
       change Nat.land (_m prev y) 3=3 ↔
         (_m prev y).testBit 0=true ∧
           (_m prev y).testBit 1=true at hb
       rw [hb,_y,_y]
       simp -zetaDelta only [decide_eq_true_eq]
       constructor
       · rintro ⟨⟨h0,hy0⟩,⟨h1,hy1⟩⟩ x hx
         have hx' : x ∈ prev:=(hpmem x).2 hx
         obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp hx'
         have hi' : i = 0 ∨ i = 1 := by omega
         rcases hi' with rfl | rfl
         · simpa -zetaDelta [he] using hy0
         · simpa -zetaDelta [he] using hy1
       · intro hy
         have h0 : 0 < prev.length := by omega
         have h1 : 1 < prev.length := by omega
         refine ⟨⟨h0, ?_⟩,⟨h1, ?_⟩⟩
         · exact hy prev[0] ((hpmem prev[0]).1 (by simp -zetaDelta))
         · exact hy prev[1] ((hpmem prev[1]).1 (by simp -zetaDelta))
     change _d3 r 0 lk (nxt.map (_m prev))=true
     by_cases hk1:lk=1
     · have hsize : (_c P 1).ncard ≤ 2 := by
         have h:=hleaf
         simp -zetaDelta only [hk0,hk1,if_false,if_true] at h
         exact h.2
       simp -zetaDelta [_d3,hr0,hk1,hnlen,hsize]
     · by_cases hk2:lk=2
       · have h2 :
             (_c P 1).ncard=3 ∧
               ¬ (∃ y ∈ _c P 1, ∀ x ∈ _c P 0, x < y) := by
           have h:=hleaf
           simp -zetaDelta only [hk0,hk1,hk2,if_false,if_true] at h
           exact h.2
         have hall :
             (nxt.map (_m prev)).all
               (fun m => !Nat.beq (Nat.land m 3) 3) = true := by
           apply List.all_eq_true.mpr
           intro m hm
           obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hm
           have hne : Nat.land (_m prev y) 3 ≠ 3 := by
             intro he
             exact h2.2 ⟨y,(_gY y).1 hy,(_d7 y).1 he⟩
           have hb:Nat.beq (Nat.land (_m prev y) 3) 3=false :=
             beq_false _ _ hne
           simp -zetaDelta only [hb,Bool.not_false]
         subst lk
         unfold _d3
         rw [hrb]
         change (Nat.beq (nxt.map (_m prev)).length 3 &&
           (nxt.map (_m prev)).all
             (fun m => !Nat.beq (Nat.land m 3) 3))=true
         rw [List.length_map,hnlen,h2.1]
         exact hall
       · have hother :
             (_c P 1).ncard=3 ∧
               ∃ y ∈ _c P 1, ∀ x ∈ _c P 0, x < y := by
           have h:=hleaf
           simp -zetaDelta only [hk0,hk1,hk2,if_false] at h
           split_ifs at h <;> tauto
         obtain ⟨y,hy,hyall⟩:=hother.2
         have hany :
             (nxt.map (_m prev)).any
               (fun m => Nat.beq (Nat.land m 3) 3) = true := by
           apply List.any_eq_true.mpr
           refine ⟨_m prev y,List.mem_map.mpr ⟨y,(_gY y).2 hy,rfl⟩, ?_⟩
           rw [(_d7 y).2 hyall]
           rfl
         have hk0b:Nat.beq lk 0=false:=beq_false lk 0 hk0
         have hk1b:Nat.beq lk 1=false:=beq_false lk 1 hk1
         have hk2b:Nat.beq lk 2=false:=beq_false lk 2 hk2
         unfold _d3
         rw [hrb,hk0b,hk1b,hk2b]
         change (Nat.beq (nxt.map (_m prev)).length 3 &&
           (nxt.map (_m prev)).any
             (fun m => Nat.beq (Nat.land m 3) 3))=true
         rw [List.length_map,hnlen,hother.1]
         exact hany
   · have htb : Nat.beq t 0 = false := by
       cases h:Nat.beq t 0 with
       | false => rfl
       | true => exact False.elim (ht0 (Nat.eq_of_beq_eq_true h))
     simp -zetaDelta [_d3,htb]
 have _fl (P:Type) [PartialOrder P] [Fintype P]
     (_d8:∀ x:P,({y:P | ¬ x ≤ y ∧ ¬ y ≤ x}:Set P).ncard≤6)
     (_du :
       let cnt (_ck : List (P × P)) :=
         Nat.card {σ : P ≃ Fin (Fintype.card P) //
           (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _ck, σ c.1 < σ c.2}
       ¬ (∃ x y u v:P,x ≠ y∧u ≠ v ∧
         ∀ p ∈ [(x,y),(y,x)], ∀ q ∈ [(u,v),(v,u)],
           cnt [p]+cnt [p,q] ≤ cnt []))
     (_f:P → P → Prop)
     (_fg:0 < count P [])
     (_fw:∀ x y:P,_f x y ↔ 2 * count P [] < 3 * count P [(x,y)])
     (_e1:∀ x y:P,x ≠ y → _f x y∨_f y x)
     (_ct:∀ x y z:P,_f x y → _f y z → _f x z)
     (lk r t:ℕ) (hlk:_d5 lk P)
     (_em:(_k P _f r (t+1)).length≤16) :
   let verts' := _k P _f r (t + 1)
   let no := _n verts'
   let ni := _aa verts'
   let s0 := (_c P 0).ncard
   let o0 := _b no 0
   let o1 := _b no 1
   (if Nat.beq s0 2 then
      Nat.ble (_bZ (Nat.xor o0 (Nat.land o0 o1))+(6 - _b ni 1)) 1
    else
      let o2 := _b no 2
      Nat.ble (_bZ (Nat.xor o0 (Nat.land o0 o1))+(6 - _b ni 1)) 1 ||
      Nat.ble (_bZ (Nat.xor o0 (Nat.land o0 o2))+(6 - _b ni 2)) 1 ||
      Nat.ble (_bZ (Nat.xor o1 (Nat.land o1 o2)) + (6 - _b ni 2)) 1) = false := by
   classical
   let _a := _k P _f r (t + 1)
   let l0 := _aj _f (_c P 0)
   let s0 := (_c P 0).ncard
   let no := _n _a
   let ni := _aa _a
   let Q := _bo P (t + 1) ∩ _Y P r
   have hs : s0 = 2 ∨ s0 = 3 := by
     dsimp [s0]
     rw [_ad]
     unfold _d5 at hlk
     split_ifs at hlk <;>
       first
       | exact Or.inr hlk
       | exact Or.inl hlk.1
   have hl0len : l0.length = s0 := by
     exact _ag _f (_c P 0)
   obtain ⟨suf,_e9,_⟩ :=
     _am P _f r 0 (t+1) (Nat.zero_le _)
   have hverts : _a = l0 ++ suf := by
     simpa -zetaDelta [_a,l0,_aZ,_cL,_cM] using _e9
   have hsorted : l0.Pairwise _f := by
     apply _au
     · intro a ha b hb hab
       exact _e1 a b hab
     · intro a ha b hb c hc hab hbc
       exact _ct a b c hab hbc
   have hl0nodup:l0.Nodup:=_aB _f (_c P 0)
   have _ah:_a.Nodup:=_a3 P _f r (t+1)
   have _ba:_a.length≤16:=_em
   have hdown : ∀ w ∈ Q, ∀ z : P, z ≤ w → z ∈ Q := by
     intro w hw z hzw
     exact ⟨_bq P (t+1) w hw.1 z hzw,
       _aK P r w hw.2 z hzw⟩
   have _cm : ∀ x : P, x ∈ _a ↔ x ∈ Q := by
     intro x
     exact _aO P _f r (t+1) x
   have pair_bound (i j:ℕ) (hij:i < j) (hj:j < s0) :
       2 ≤ _bZ (Nat.xor (_b no i) (Nat.land (_b no i) (_b no j))) +
         (6 - _b ni j) := by
     have hi0 : i < l0.length := by rw [hl0len]; omega
     have hj0 : j < l0.length := by rw [hl0len]; omega
     have hi : i < _a.length := by rw [hverts]; simp -zetaDelta; omega
     have hjv : j < _a.length := by rw [hverts]; simp -zetaDelta; omega
     have hgeti : _a[i] = l0[i] := by
       simp -zetaDelta [hverts,hi0]
     have hgetj : _a[j] = l0[j] := by
       simp -zetaDelta [hverts,hj0]
     have hpre : _f _a[i] _a[j] := by
       rw [hgeti,hgetj]
       exact (List.pairwise_iff_getElem.mp hsorted) i j hi0 hj0 hij
     have hne : _a[i] ≠ _a[j] := by
       rw [hgeti,hgetj]
       have hp:l0.Pairwise (· ≠ ·):=hl0nodup
       exact (List.pairwise_iff_getElem.mp hp) i j hi0 hj0 hij
     have hmi : _a[i] ∈ _c P 0 := by
       rw [hgeti]
       apply (_Q _f (_c P 0) l0[i]).1
       exact List.getElem_mem hi0
     have hmj : _a[j] ∈ _c P 0 := by
       rw [hgetj]
       apply (_Q _f (_c P 0) l0[j]).1
       exact List.getElem_mem hj0
     have hnij:¬ _a[i] ≤ _a[j] :=
       _H P 0 hmi hmj hne
     have hnji:¬ _a[j] ≤ _a[i] :=
       _H P 0 hmj hmi hne.symm
     have _gV : ∀ z : P, ¬ z < _a[j] := by
       simpa -zetaDelta [_ad] using hmj
     have hvQ:_a[j] ∈ Q:=(_cm _).1 (List.getElem_mem hjv)
     have hdef :=
       (_D P _du _a[i] _a[j]
         ⟨_fg,(_fw _ _).mp hpre⟩ hnij hnji).2.2
     have hslack :=
       _z30 P _d8 Q hdown hvQ _gV hdef
     let m := Nat.xor (_b no i) (Nat.land (_b no i) (_b no j))
     have _bw:∀ k,m.testBit k=true ↔
         ∃ hk : k < _a.length, _a[i] < _a[k] ∧ ¬ _a[j] < _a[k] := by
       intro k
       change ((_b no i) ^^^ ((_b no i) &&& (_b no j))).testBit k=true ↔ _
       rw [Nat.testBit_xor,Nat.testBit_and]
       rw [_i _a hi,_i _a hjv]
       by_cases hk:k < _a.length
       · by_cases ha:_a[i] < _a[k]
         · by_cases hb:_a[j] < _a[k] <;> simp -zetaDelta [hk,ha,hb]
         · simp -zetaDelta [hk,ha]
       · simp -zetaDelta [hk]
     have hpop :=
       (_aC _a _ah _ba m
         (fun a => _a[i] < a ∧ ¬ _a[j] < a) _bw).1
     have hinc:=_t _a _ah hjv
     have hpop' : _bZ m =
         ({a : P | a ∈ Q ∧ _a[i] < a ∧ ¬ _a[j] < a} : Set P).ncard := by
       simpa -zetaDelta only [_cm] using hpop
     have hinc' : _b ni j =
         ({z : P | z ∈ Q ∧ ¬ _a[j] ≤ z ∧ ¬ z ≤ _a[j]} : Set P).ncard := by
       simpa -zetaDelta only [_cm] using hinc
     rw [hpop',hinc']
     exact hslack
   have ble_false (a : Nat) (ha : 2 ≤ a) : Nat.ble a 1 = false := by
     cases a with
     | zero => omega
     | succ a =>
       cases a with
       | zero => omega
       | succ a => rfl
   have hb01:Nat.ble (_bZ (Nat.xor (_b no 0)
       (Nat.land (_b no 0) (_b no 1))) + (6 - _b ni 1)) 1 = false := by
     exact ble_false _ (pair_bound 0 1 (by omega) (by rcases hs with h | h <;> omega))
   change (if Nat.beq s0 2 then
     Nat.ble (_bZ (Nat.xor (_b no 0) (Nat.land (_b no 0) (_b no 1))) +
       (6 - _b ni 1)) 1
     else
       Nat.ble (_bZ (Nat.xor (_b no 0) (Nat.land (_b no 0) (_b no 1))) +
         (6 - _b ni 1)) 1 ||
       Nat.ble (_bZ (Nat.xor (_b no 0) (Nat.land (_b no 0) (_b no 2))) +
         (6 - _b ni 2)) 1 ||
       Nat.ble (_bZ (Nat.xor (_b no 1) (Nat.land (_b no 1) (_b no 2))) +
         (6 - _b ni 2)) 1)=false
   by_cases htwo:s0=2
   · have hc : Nat.beq s0 2 = true := by rw [htwo]; rfl
     simp -zetaDelta only [hc, ↓reduceIte]
     exact hb01
   · have hthree : s0 = 3 := by rcases hs with h | h <;> omega
     have hb02:Nat.ble (_bZ (Nat.xor (_b no 0)
         (Nat.land (_b no 0) (_b no 2))) + (6 - _b ni 2)) 1 = false := by
       exact ble_false _ (pair_bound 0 2 (by omega) (by omega))
     have hb12:Nat.ble (_bZ (Nat.xor (_b no 1)
         (Nat.land (_b no 1) (_b no 2))) + (6 - _b ni 2)) 1 = false := by
       exact ble_false _ (pair_bound 1 2 (by omega) (by omega))
     have hc : Nat.beq s0 2 = false := by
       rw [hthree]
       rfl
     simp -zetaDelta only [hc,Bool.false_eq_true, ↓reduceIte]
     rw [hb01,hb02,hb12]
     rfl
 have _dH (P:Type) [PartialOrder P] [Fintype P]
     (_f:P → P → Prop)
     (lk r:ℕ) (hlk1:1 ≤ lk) (hlk5:lk≤5) (hr:r=1∨r=2)
     (hn_eq:(_h P _f (r - 1)).length=(_Y P (r - 1)).ncard)
     (_f9:List (List ℕ))
     (hsurv:_d (_h P _f (r - 1)) ∈ _f9)
     (hok:_dV lk r _f9=true)
     (hspecs :
       let _a := _h P _f (r - 1); let b := _d _a; let n := b.length
       let l1 := (List.range n).filter (fun i => Nat.ble 2 i && Nat.ble (Nat.xor (_b b i) (Nat.shiftLeft 1 i) + 1) 4)
       let _e8 := if Nat.beq r 1 then 2 else 2 + l1.length
       let lrIn := if Nat.beq r 1 then l1 else
         (List.range n).filter (fun i => Nat.ble _e8 i && Nat.ble (Nat.xor (_b b i) (Nat.shiftLeft 1 i)+1) (Nat.shiftLeft 1 _e8))
       let incB (i : Nat) : Nat := ((List.range n).filter (fun j => !Nat.beq j i &&
         Nat.beq (Nat.land (Nat.shiftRight (_b b i) j) 1) 0 && Nat.beq (Nat.land (Nat.shiftRight (_b b j) i) 1) 0)).length
       _e8=(_bo P (r - 1)).ncard∧lrIn.Nodup ∧
       (∀ i,i ∈ lrIn ↔ ∃ hi:i < _a.length,_a[i] ∈ _c P r) ∧
       lrIn.length=(_c P r ∩ _Y P (r - 1)).ncard ∧
       (∀ i (hi:i < _a.length),incB i=({z:P | z ∈ _Y P (r - 1) ∧ ¬ _a[i] ≤ z ∧ ¬ z ≤ _a[i]}:Set P).ncard))
     (_cl :
       let _ec := _Y P (r - 1); let _gz := _bo P (r - 1)
       let Lin := _c P r ∩ _ec; let Lout := _c P r \ _ec
       let cIn := Lin.ncard; let k := Lout.ncard; let _dI := _ec.ncard - _gz.ncard
       let _e2 (y : P) : ℕ := ({z : P | z ∈ _ec ∧ ¬ y ≤ z ∧ ¬ z ≤ y} : Set P).ncard
       cIn+k≤(if lk=1∧r=1 then 2 else 3) ∧
       ¬ (lk=2∧r=1∧1 ≤ k) ∧
       (1 ≤ k → _dI+k - 1≤6) ∧
       (∀ y ∈ Lin,_e2 y+k≤6) ∧
       (∀ lr_list:List P,lr_list.Nodup → (∀ y,y ∈ lr_list ↔ y ∈ Lin) →
         (_Y P r).ncard ≤ _ec.ncard+k +
           (if 1 ≤ k then k * (7 - _dI - k) else 0) +
           (lr_list.map (fun y => 6 - _e2 y - k)).sum)) :
   (_Y P r).ncard ≤ 16 := by
   classical
   let _a := _h P _f (r - 1)
   let b := _d _a
   let n := b.length
   let l1 := (List.range n).filter (fun i =>
     Nat.ble 2 i && Nat.ble (Nat.xor (_b b i) (Nat.shiftLeft 1 i)+1) 4)
   let bp := if Nat.beq r 1 then 2 else 2 + l1.length
   let li := if Nat.beq r 1 then l1 else
     (List.range n).filter (fun i =>
       Nat.ble bp i && Nat.ble (Nat.xor (_b b i) (Nat.shiftLeft 1 i)+1)
         (Nat.shiftLeft 1 bp))
   let ib (i : ℕ) := ((List.range n).filter (fun j => !Nat.beq j i &&
     Nat.beq (Nat.land (Nat.shiftRight (_b b i) j) 1) 0 &&
     Nat.beq (Nat.land (Nat.shiftRight (_b b j) i) 1) 0)).length
   let H := _Y P (r - 1)
   let B := _bo P (r - 1)
   let L := _c P r ∩ H
   let k := (_c P r \ H).ncard
   let rem := n - bp
   let ip (y : P) := ({z : P | z ∈ H ∧ ¬ y ≤ z ∧ ¬ z ≤ y} : Set P).ncard
   let mx := if lk = 1 ∧ r = 1 then 2 else 3
   change bp=B.ncard∧li.Nodup ∧
     (∀ i,i ∈ li ↔ ∃ hi:i < _a.length,_a[i] ∈ _c P r) ∧
     li.length=L.ncard ∧
     (∀ i (hi:i < _a.length),ib i=ip _a[i]) at hspecs
   change L.ncard+k ≤ mx ∧
     ¬ (lk=2∧r=1∧1 ≤ k) ∧
     (1 ≤ k → H.ncard - B.ncard+k - 1≤6) ∧
     (∀ y ∈ L,ip y+k≤6) ∧
     (∀ lr_list:List P,lr_list.Nodup → (∀ y,y ∈ lr_list ↔ y ∈ L) →
       (_Y P r).ncard ≤ H.ncard+k +
         (if 1 ≤ k then k * (7 - (H.ncard - B.ncard) - k) else 0) +
         (lr_list.map (fun y => 6 - ip y - k)).sum) at _cl
   have hn : n = H.ncard := by
     dsimp [n,b,_a,H]
     rw [_g,hn_eq]
   have _gE : rem = H.ncard - B.ncard := by
     simp -zetaDelta only [rem,hn,hspecs.1]
   have hcap : li.length + k ≤ mx := by
     simpa -zetaDelta only [hspecs.2.2.2.1] using _cl.1
   have hk_mem : k ∈ List.range (mx + 1 - li.length) := by
     simp -zetaDelta only [List.mem_range]
     omega
   have _eQ (i:ℕ) (hi:i ∈ li):i < _a.length :=
     ((hspecs.2.2.1 i).mp hi).choose
   have hi_layer (i:ℕ) (hi:i ∈ li) :
       _a[i]'(_eQ i hi) ∈ _c P r :=
     ((hspecs.2.2.1 i).mp hi).choose_spec
   have hi_L (i:ℕ) (hi:i ∈ li) :
       _a[i]'(_eQ i hi) ∈ L := by
     refine ⟨hi_layer i hi, ?_⟩
     apply (_l P _f (r - 1) _).mp
     exact List.getElem_mem (_eQ i hi)
   have hib (i : ℕ) (hi : i ∈ li) : ib i + k ≤ 6 := by
     have h:=_cl.2.2.2.1 _ (hi_L i hi)
     rw [hspecs.2.2.2.2 i (_eQ i hi)]
     exact h
   have hg1 :
       (Nat.ble 1 k && Nat.ble 7 (rem + k - 1)) = false := by
     cases h:(Nat.ble 1 k && Nat.ble 7 (rem+k - 1)) with
     | false => rfl
     | true =>
       have hh : 1 ≤ k ∧ 7 ≤ rem + k - 1 := by
         simpa -zetaDelta only [Bool.and_eq_true,Nat.ble_eq] using h
       have hb:=_cl.2.2.1 hh.1
       rw [← _gE] at hb
       omega
   have hg2 :
       (Nat.beq lk 2 && Nat.beq r 1 && Nat.ble 1 k) = false := by
     cases h:(Nat.beq lk 2 && Nat.beq r 1 && Nat.ble 1 k) with
     | false => rfl
     | true =>
       have hh : (lk = 2 ∧ r = 1) ∧ 1 ≤ k := by
         simpa -zetaDelta only [Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] using h
       exact False.elim (_cl.2.1 ⟨hh.1.1,hh.1.2,hh.2⟩)
   have hg3 : li.any (fun y => Nat.ble 7 (ib y + k)) = false := by
     apply List.any_eq_false.mpr
     intro i hi
     cases h:Nat.ble 7 (ib i+k) with
     | false => simp -zetaDelta
     | true =>
       have hh : 7 ≤ ib i + k := by
         simpa -zetaDelta only [Nat.ble_eq] using h
       have hb:=hib i hi
       omega
   have hs : _dx lk r b = true := by
     exact (List.all_eq_true.mp hok) b hsurv
   have hs' :
       (List.range (mx+1 - li.length)).all (fun j =>
         if (Nat.ble 1 j && Nat.ble 7 (rem+j - 1)) ||
             (Nat.beq lk 2 && Nat.beq r 1 && Nat.ble 1 j) ||
             li.any (fun y => Nat.ble 7 (ib y+j)) then true
         else
           Nat.ble (n+j+(if Nat.ble 1 j then j * (7 - rem - j) else 0) +
             (li.map (fun y => 6 - ib y - j)).sum) 16) = true := by
     simpa -zetaDelta [_dx,_a,b,n,l1,bp,li,ib,rem,mx,
       Nat.beq_eq,Nat.ble_eq] using hs
   have hcalc:=(List.all_eq_true.mp hs') k hk_mem
   rw [hg1,hg2,hg3] at hcalc
   simp -zetaDelta only [Bool.false_or,Bool.or_false,Bool.false_eq_true, ↓reduceIte,
     Nat.ble_eq] at hcalc
   let vOf (i : {i // i ∈ li}) : P := _a[i.1]'(_eQ i.1 i.2)
   let lr : List P := li.attach.map vOf
   have hv_inj : Function.Injective vOf := by
     intro a b hab
     apply Subtype.ext
     have hnd:=_A P _f (r - 1)
     have heq:_a[a.1]'(_eQ a.1 a.2) =
         _a[b.1]'(_eQ b.1 b.2):=hab
     exact hnd.getElem_inj_iff.mp heq
   have hlr_nodup : lr.Nodup := by
     exact hspecs.2.1.attach.map hv_inj
   have hlr_mem (y : P) : y ∈ lr ↔ y ∈ L := by
     constructor
     · intro hy
       obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hy
       exact hi_L i.1 i.2
     · intro hy
       have hv : y ∈ _a := by
         apply (_l P _f (r - 1) y).mpr
         exact hy.2
       obtain ⟨i,hi,hiy⟩:=List.mem_iff_getElem.mp hv
       have hil : i ∈ li := by
         apply (hspecs.2.2.1 i).mpr
         refine ⟨hi, ?_⟩
         simpa -zetaDelta only [hiy] using hy.1
       apply List.mem_map.mpr
       refine ⟨⟨i,hil⟩,List.mem_attach _ _, ?_⟩
       exact hiy
   have hmap :
       (lr.map (fun y => 6 - ip y - k)) =
         li.map (fun i => 6 - ib i - k) := by
     dsimp only [lr]
     rw [List.map_map]
     calc
       li.attach.map (fun i => 6 - ip (vOf i) - k) =
           li.attach.map (fun i => 6 - ib i.1 - k) := by
             apply List.map_congr_left
             intro i hi
             simp -zetaDelta only [vOf]
             rw [hspecs.2.2.2.2 i.1 (_eQ i.1 i.2)]
       _ = li.map (fun i => 6 - ib i - k) := by
             simp -zetaDelta [List.map_map]
   have _gH:=_cl.2.2.2.2 lr hlr_nodup hlr_mem
   rw [hmap, ← _gE, ← hn] at _gH
   exact le_trans _gH hcalc
 have _fK (P:Type) [PartialOrder P] [Fintype P]
   (_gv:∀ t:Finset P,(t:Set P).Pairwise (fun a b => ¬ a ≤ b) → t.card≤3)
   (_d8:∀ x:P,({y:P | ¬ x ≤ y ∧ ¬ y ≤ x}:Set P).ncard≤6)
   (lk r:ℕ) (hlk1:1 ≤ lk) (hlk5:lk≤5) (hr:r=1∨r=2)
   (hlk:_d5 lk P) :
  let _ec := _Y P (r - 1)
  let _gz := _bo P (r - 1)
  let Lin := _c P r ∩ _ec
  let Lout := _c P r \ _ec
  let cIn := Lin.ncard
  let k := Lout.ncard
  let _dI := _ec.ncard - _gz.ncard
  let _e2 (y : P) : ℕ :=
   ({z:P | z ∈ _ec ∧ ¬ y ≤ z ∧ ¬ z ≤ y}:Set P).ncard
  cIn+k≤(if lk=1∧r=1 then 2 else 3) ∧
  ¬ (lk=2∧r=1∧1 ≤ k) ∧
  (1 ≤ k → _dI+k - 1≤6) ∧
  (∀ y ∈ Lin, _e2 y + k ≤ 6) := by
  try clear _bq _ca _aA _dH _G _F _I _V _cO _cj _eV _b6 _b7 _cf _cg _cu _cv _af _aZ _df _dg _dp _dq _cT _cU _cR _cS _cL _cM _cA _cB _cX _cY _aU _c4 _c5 _at _p _q _r _c2 _c3 _az _cF _cG _b2 _b8 _b9 _cd _ce _cP _cQ _bx _bG _bH _bI _bJ _bs _a8 _ch _ci _ay _di _dj _c9 _da _co _cp _cZ _c0 _c1 _b3 _b4 _b5 _bj _dn _do _c7 _c8 _cH _cI _cJ _cK _bX _aY _bT _bc _o _u _aD _cr _W _K _am _fl _eP _B _ds _dr _cx _dm _bz _a6 _ap _bL _bM _dk _ab _aI _v _t _bi _T _M _D _bg _aX _bd _Z _bS _aJ _aT _g _bf _aM _dS _ac _O _ao _ag _aN _aC _L _dd _aP _aQ _aR _aO _l _P _Q _a4 _aH _a5 _a3 _A _aB _J _au _bP _bV _bN _bO _bt _aw _as _bW _aq _e _i _y _an _ar _cz
  classical
  have _g1:=_al P _gv r
  have _dU:_bo P (r - 1) ⊆ _Y P (r - 1) :=
   _X P (r - 1)
  have _gX :
    (_c P r ∩ _Y P (r - 1)) ∪
     (_c P r \ _Y P (r - 1)) = _c P r := by
   ext x
   simp -zetaDelta only [Set.mem_union,Set.mem_inter_iff,Set.mem_diff]
   tauto
  have _g0 :
    Disjoint (_c P r ∩ _Y P (r - 1))
     (_c P r \ _Y P (r - 1)) := by
   apply Set.disjoint_left.mpr
   intro x hx hy
   exact hy.2 hx.2
  have _gQ :
    (_c P r ∩ _Y P (r - 1)).ncard +
     (_c P r \ _Y P (r - 1)).ncard =
    (_c P r).ncard := by
   rw [← Set.ncard_union_eq _g0,_gX]
  have _gD :
    ∀ u ∈ _Y P (r - 1) \ _bo P (r - 1),
     ∀ y ∈ _c P r \ _Y P (r - 1),
      ¬ u ≤ y ∧ ¬ y ≤ u := by
   intro u hu y hy
   have hne : u ≠ y := by
    intro h
    apply hy.2
    simpa -zetaDelta [← h] using hu.1
   constructor
   ·intro hle
    have hlt:u < y:=lt_of_le_of_ne hle hne
    obtain ⟨q,hq,huq⟩:=_R P u
    have hqr:q < r:=_bp P huq hy.1 hlt
    apply hu.2
    exact ⟨q, by omega, huq⟩
   ·intro hle
    exact hy.2 (_aK P (r - 1) u hu.1 y hle)
  have _gE :
    (_Y P (r - 1) \ _bo P (r - 1)).ncard =
     (_Y P (r - 1)).ncard - (_bo P (r - 1)).ncard := by
   have hd:Disjoint (_Y P (r - 1) \ _bo P (r - 1))
     (_bo P (r - 1)) := by
    apply Set.disjoint_left.mpr
    intro x hx hb
    exact hx.2 hb
   have hp:(_Y P (r - 1) \ _bo P (r - 1)) ∪
     _bo P (r - 1) = _Y P (r - 1) := by
    ext x
    simp -zetaDelta only [Set.mem_union,Set.mem_diff]
    constructor
    ·rintro (⟨hx,_⟩ | hx)
     ·exact hx
     ·exact _dU hx
    ·intro hx
     by_cases hb:x ∈ _bo P (r - 1)
     ·exact Or.inr hb
     ·exact Or.inl ⟨hx,hb⟩
   have hc:=Set.ncard_union_eq hd
   rw [hp] at hc
   omega
  try dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  ·by_cases h:lk=1∧r=1
   ·rcases h with ⟨rfl,rfl⟩
    have hleaf:(_c P 0).ncard=2 ∧
      (_c P 1).ncard ≤ 2 := by
     dsimp only [_d5] at hlk; rw [← _ad P, ← _bU P] at hlk; simpa -zetaDelta using hlk
    simp -zetaDelta only [true_and,if_true]
    omega
   ·simp -zetaDelta only [h,if_false]
    omega
  ·intro h
   rcases h with ⟨hl,hr1,hk⟩
   subst lk
   subst r
   have hex : ∃ y, y ∈ _c P 1 \ _Y P 0 := by
    by_contra hn
    have he : _c P 1 \ _Y P 0 = ∅ := by
     ext y
     simp -zetaDelta only [Set.mem_empty_iff_false,iff_false]
     intro hy
     exact hn ⟨y,hy⟩
    simp -zetaDelta [he] at hk
   obtain ⟨y,hy⟩:=hex
   have hleaf :
     (_c P 0).ncard=2 ∧
     (_c P 1).ncard=3 ∧
     ¬ (∃ y ∈ _c P 1, ∀ x ∈ _c P 0, x < y) := by
    dsimp only [_d5] at hlk; rw [← _ad P, ← _bU P] at hlk; simpa -zetaDelta using hlk
   apply hleaf.2.2
   refine ⟨y,hy.1, ?_⟩
   intro x hx
   exact _S P 0 x ⟨0,le_rfl,hx⟩ y hy.2
  ·intro hk
   have hex : ∃ y, y ∈ _c P r \ _Y P (r - 1) := by
    by_contra hn
    have he : _c P r \ _Y P (r - 1) = ∅ := by
     ext y
     simp -zetaDelta only [Set.mem_empty_iff_false,iff_false]
     intro hy
     exact hn ⟨y,hy⟩
    simp -zetaDelta [he] at hk
   obtain ⟨y,hy⟩:=hex
   let A := _Y P (r - 1) \ _bo P (r - 1)
   let C := (_c P r \ _Y P (r - 1)) \ {y}
   have hd : Disjoint A C := by
    apply Set.disjoint_left.mpr
    intro z hz hzc
    exact hzc.1.2 hz.1
   have hs : A ∪ C ⊆ {z : P | ¬ y ≤ z ∧ ¬ z ≤ y} := by
    intro z hz
    rcases hz with hz | hz
    ·have hc:=_gD z hz y hy
     exact ⟨hc.2,hc.1⟩
    ·have hne : y ≠ z := by
      intro he
      apply hz.2
      simp -zetaDelta [← he]
     have hne' : z ≠ y:=Ne.symm hne
     exact ⟨_H P r hy.1 hz.1.1 hne,
      _H P r hz.1.1 hy.1 hne'⟩
   have hc:(A ∪ C).ncard ≤
     ({z:P | ¬ y ≤ z ∧ ¬ z ≤ y}:Set P).ncard :=
    Set.ncard_mono hs
   have hsdis : Disjoint C ({y} : Set P) := by
    apply Set.disjoint_left.mpr
    intro z hz hzy
    exact hz.2 hzy
   have hsun : C ∪ ({y} : Set P) = _c P r \ _Y P (r - 1) := by
    ext z
    simp -zetaDelta only [C,Set.mem_union,Set.mem_diff,Set.mem_singleton_iff]
    constructor
    ·rintro (⟨hz,_⟩ | rfl)
     ·exact hz
     ·exact hy
    ·intro hz
     by_cases hzy:z=y
     ·exact Or.inr hzy
     ·exact Or.inl ⟨hz,hzy⟩
   have hsc:=Set.ncard_union_eq hsdis
   rw [hsun] at hsc
   have ht:=_d8 y
   rw [Set.ncard_union_eq hd] at hc
   simp -zetaDelta only [Set.ncard_singleton] at hsc
   dsimp only [A] at hc
   rw [_gE] at hc
   omega
  ·intro y hy
   let A : Set P := {z | z ∈ _Y P (r - 1) ∧ ¬ y ≤ z ∧ ¬ z ≤ y}
   let C := _c P r \ _Y P (r - 1)
   have hd : Disjoint A C := by
    apply Set.disjoint_left.mpr
    intro z hz hzc
    exact hzc.2 hz.1
   have hs : A ∪ C ⊆ {z : P | ¬ y ≤ z ∧ ¬ z ≤ y} := by
    intro z hz
    rcases hz with hz | hz
    ·exact ⟨hz.2.1,hz.2.2⟩
    ·have hne : y ≠ z := by
      intro he
      apply hz.2
      simpa -zetaDelta [← he] using hy.2
     exact ⟨_H P r hy.1 hz.1 hne,
      _H P r hz.1 hy.1 (Ne.symm hne)⟩
   have hc:(A ∪ C).ncard ≤
     ({z:P | ¬ y ≤ z ∧ ¬ z ≤ y}:Set P).ncard :=
    Set.ncard_mono hs
   rw [Set.ncard_union_eq hd] at hc
   exact le_trans hc (_d8 y)
 exact ⟨⟨⟨⟨⟨⟨_a4,⟨_J,_a5⟩⟩,⟨_bL,⟨_bM,_ap⟩⟩⟩,⟨⟨_v,⟨_ab,_bi⟩⟩,⟨_L,⟨_O,_P⟩⟩⟩⟩,⟨⟨⟨_T,⟨_Z,_u⟩⟩,⟨_o,⟨_bf,_M⟩⟩⟩,⟨⟨_aP,⟨_aQ,_aR⟩⟩,⟨⟨_aH,_aI⟩,⟨_aq,_B⟩⟩⟩⟩⟩,⟨⟨⟨⟨_bg,⟨_D,_dd⟩⟩,⟨_dm,⟨_bz,_ad⟩⟩⟩,⟨⟨_bU,⟨_aJ,_H⟩⟩,⟨_al,⟨_aT,_R⟩⟩⟩⟩,⟨⟨⟨_bp,⟨_bq,_aK⟩⟩,⟨_X,⟨_S,_F⟩⟩⟩,⟨⟨_G,⟨_aA,_aN⟩⟩,⟨⟨_Q,_aB⟩,⟨_g,_ao⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨_ac,⟨_I,_V⟩⟩,⟨_y,⟨_e,_i⟩⟩⟩,⟨⟨_ag,⟨_au,_aO⟩⟩,⟨_a3,⟨_l,_A⟩⟩⟩⟩,⟨⟨⟨_t,⟨_aD,_bd⟩⟩,⟨_aX,⟨_as,_K⟩⟩⟩,⟨⟨_am,⟨_W,_aM⟩⟩,⟨⟨_bt,_bN⟩,⟨_bO,_bP⟩⟩⟩⟩⟩,⟨⟨⟨⟨_bV,⟨_cz,_ar⟩⟩,⟨_ca,⟨_aC,_bT⟩⟩⟩,⟨⟨_aY,⟨_cx,_an⟩⟩,⟨_aw,⟨_bW,_dr⟩⟩⟩⟩,⟨⟨⟨_bc,⟨_cr,_ds⟩⟩,⟨_bX,⟨_bS,_a6⟩⟩⟩,⟨⟨_cO,⟨_dS,_dk⟩⟩,⟨⟨_eP,_fl⟩,⟨_dH,_fK⟩⟩⟩⟩⟩⟩⟩

end OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1

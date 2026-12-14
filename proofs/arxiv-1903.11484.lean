import OMAStatements.S_arxiv_1903_11484

namespace OMA.P_arxiv_1903_11484

open OMA.S_arxiv_1903_11484 SimpleGraph

/-! ### Part 1: Basic properties of `ClosedAdj` and `CopWinFrom` -/

lemma q17 {V : Type*} (G : SimpleGraph V) (u : V) : ClosedAdj G u u :=
  Or.inl rfl

lemma q18 {V : Type*} {G : SimpleGraph V} {u v : V} (h : ClosedAdj G u v) :
    ClosedAdj G v u :=
  h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)

lemma q15 {V : Type*} {G : SimpleGraph V} {c₁ c₂ r : V}
    (h : CopWinFrom G (c₁, c₂) r) : CopWinFrom G (c₂, c₁) r := by
  generalize hpair : (c₁, c₂) = p at h
  induction h generalizing c₁ c₂ with
  | caught hc =>
    cases hpair
    exact CopWinFrom.caught hc.symm
  | capture hm₁ hm₂ hcap =>
    cases hpair
    exact CopWinFrom.capture hm₂ hm₁ hcap.symm
  | step hm₁ hm₂ hnext ih =>
    cases hpair
    exact CopWinFrom.step hm₂ hm₁ fun r' hr' => ih r' hr' rfl

lemma q6 {V : Type*} {G : SimpleGraph V} {c₁ c₂ r : V}
    (h : ClosedAdj G c₁ r ∨ ClosedAdj G c₂ r) : CopWinFrom G (c₁, c₂) r := by
  rcases h with h1 | h2
  · exact CopWinFrom.capture h1 (q17 G c₂) (Or.inl rfl)
  · exact CopWinFrom.capture (q17 G c₁) h2 (Or.inr rfl)

lemma q11 {V : Type*} {G : SimpleGraph V} {u x₁ x₂ : V}
    (htrap : ∀ w, ClosedAdj G u w → ClosedAdj G x₁ w ∨ ClosedAdj G x₂ w) :
    ∀ r', ClosedAdj G u r' → CopWinFrom G (x₁, x₂) r' :=
  fun r' hr' => q6 (htrap r' hr')

lemma q2 {V : Type*} {G : SimpleGraph V}
    {u v : V} (q116 : ∀ w, G.Adj v w → ClosedAdj G u w) :
    ∀ {x : V} (_ : G.Walk x v), CopWinFrom G (u, x) v
  | _, .nil => CopWinFrom.caught (Or.inr rfl)
  | x, .cons q111 q => by
    refine CopWinFrom.step (q17 G u) (Or.inr q111) fun r' hr' => ?_
    rcases hr' with rfl | hadjv
    · exact q2 q116 q
    · exact q6 (Or.inl (q116 r' hadjv))

lemma q3 {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {u v x : V} (q116 : ∀ w, G.Adj v w → ClosedAdj G u w) :
    CopWinFrom G (u, x) v := by
  obtain ⟨p⟩ := hconn x v
  exact q2 q116 p

lemma q21 {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} (huv : u ≠ v) (q116 : ∀ w, G.Adj v w → ClosedAdj G u w)
    (q133 : CopNumberLeTwo (G.induce {x : V | x ≠ v})) : CopNumberLeTwo G := by
  let S : Set V := {x : V | x ≠ v}
  let G' := G.induce S
  let u' : S := ⟨u, huv⟩
  have q98 : ∀ {c₁ c₂ r : S}, CopWinFrom G' (c₁, c₂) r →
      CopWinFrom G (c₁.val, c₂.val) r.val ∧ (r = u' → CopWinFrom G (c₁.val, c₂.val) v) := by
    intro c₁ c₂ r h
    generalize hp : (c₁, c₂) = pair at h
    induction h generalizing c₁ c₂ with
    | caught hc =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      refine ⟨CopWinFrom.caught (hc.imp (congrArg Subtype.val) (congrArg Subtype.val)), ?_⟩
      intro hr
      subst hr
      rcases hc with rfl | rfl
      · exact q3 hconn q116
      · exact q15 (q3 hconn q116)
    | @capture a b r0 c₁' c₂' hm₁ hm₂ hcap =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      have q126 : ClosedAdj G c₁.val c₁'.val := hm₁.imp (congrArg Subtype.val) id
      have q127 : ClosedAdj G c₂.val c₂'.val := hm₂.imp (congrArg Subtype.val) id
      constructor
      · exact CopWinFrom.capture q126 q127 (hcap.imp (congrArg Subtype.val) (congrArg Subtype.val))
      · intro hr
        subst hr
        refine CopWinFrom.step q126 q127 fun r' hr' => ?_
        rcases hcap with h1 | h2
        · rcases hr' with rfl | hadjv
          · rw [h1]; exact q3 hconn q116
          · rw [h1]; exact q6 (Or.inl (q116 r' hadjv))
        · rcases hr' with rfl | hadjv
          · rw [h2]; exact q15 (q3 hconn q116)
          · rw [h2]; exact q6 (Or.inr (q116 r' hadjv))
    | @step a b r0 c₁' c₂' hm₁ hm₂ hnext ih =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      have q126 : ClosedAdj G c₁.val c₁'.val := hm₁.imp (congrArg Subtype.val) id
      have q127 : ClosedAdj G c₂.val c₂'.val := hm₂.imp (congrArg Subtype.val) id
      constructor
      · refine CopWinFrom.step q126 q127 fun r' hr' => ?_
        by_cases hrv : r' = v
        · subst r'
          have q111 : G.Adj v r0.val := by
            rcases hr' with heq | q111
            · exact absurd heq r0.property
            · exact q111.symm
          have hcu : ClosedAdj G' r0 u' := by
            rcases q116 r0.val q111 with heq | hadju
            · exact Or.inl (Subtype.ext heq.symm)
            · exact Or.inr hadju.symm
          exact (ih u' hcu rfl).2 rfl
        · have hcr : ClosedAdj G' r0 ⟨r', hrv⟩ :=
            hr'.imp (fun heq => Subtype.ext heq) id
          exact (ih ⟨r', hrv⟩ hcr rfl).1
      · intro hr
        subst hr
        refine CopWinFrom.step q126 q127 fun r' hr' => ?_
        rcases hr' with rfl | hadjv
        · exact (ih u' (q17 G' u') rfl).2 rfl
        · have hrv : r' ≠ v := hadjv.ne.symm
          have hcu : ClosedAdj G' u' ⟨r', hrv⟩ :=
            (q116 r' hadjv).imp (fun heq => Subtype.ext heq) id
          exact (ih ⟨r', hrv⟩ hcu rfl).1
  obtain ⟨c₁, c₂, hwin⟩ := q133
  refine ⟨c₁.val, c₂.val, fun r => ?_⟩
  by_cases hrv : r = v
  · subst hrv
    exact (q98 (hwin u')).2 rfl
  · exact (q98 (hwin ⟨r, hrv⟩)).1

/-! ### Part 2: Structural lemmas for `2K_2`-free graphs -/

lemma q12 {V : Type*} {G : SimpleGraph V} (h2k2 : IsTwoK2Free G)
    (S : Set V) : IsTwoK2Free (G.induce S) := by
  intro a b c d hab hcd hac had hbc hbd
  exact h2k2 a.val b.val c.val d.val hab hcd
    (fun h => hac (Subtype.ext h)) (fun h => had (Subtype.ext h))
    (fun h => hbc (Subtype.ext h)) (fun h => hbd (Subtype.ext h))

lemma q22 {V : Type*} {G : SimpleGraph V} (h2k2 : IsTwoK2Free G)
    {u v w x : V} (hv : ¬ ClosedAdj G u v) (hw : ¬ ClosedAdj G u w)
    (hvw : G.Adj v w) (hux : G.Adj u x) : G.Adj x v ∨ G.Adj x w := by
  have huv : u ≠ v := fun h => hv (Or.inl h)
  have huw : u ≠ w := fun h => hw (Or.inl h)
  have hxv : x ≠ v := fun h => hv (Or.inr (h ▸ hux))
  have hxw : x ≠ w := fun h => hw (Or.inr (h ▸ hux))
  rcases h2k2 u x v w hux hvw huv huw hxv hxw with h1 | h2 | h3 | h4
  · exact absurd (Or.inr h1) hv
  · exact absurd (Or.inr h2) hw
  · exact Or.inl h3
  · exact Or.inr h4

lemma q13 {V : Type*} {G : SimpleGraph V} (h2k2 : IsTwoK2Free G)
    {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d) : G.Reachable a c := by
  by_cases hac : a = c
  · subst hac; exact Reachable.refl _
  by_cases had : a = d
  · subst had; exact hcd.symm.reachable
  by_cases hbc : b = c
  · subst hbc; exact hab.reachable
  by_cases hbd : b = d
  · subst hbd; exact hab.reachable.trans hcd.symm.reachable
  rcases h2k2 a b c d hab hcd hac had hbc hbd with h1 | h2 | h3 | h4
  · exact h1.reachable
  · exact h2.reachable.trans hcd.symm.reachable
  · exact hab.reachable.trans h3.reachable
  · exact hab.reachable.trans (h4.reachable.trans hcd.symm.reachable)

lemma q5 {V : Type*} [Nonempty V] {G : SimpleGraph V}
    (h2k2 : IsTwoK2Free G) (q88 : ∀ v : V, ∃ w : V, G.Adj v w) : G.Connected := by
  constructor
  intro u v
  obtain ⟨u', hu'⟩ := q88 u
  obtain ⟨v', hv'⟩ := q88 v
  exact q13 h2k2 hu' hv'

lemma q4 {V : Type*} {G : SimpleGraph V}
    (h2k2 : IsTwoK2Free G) (hconn : G.Connected) (x y : V) :
    ∃ p : G.Walk x y, p.length ≤ 3 := by
  classical
  have hex : ∃ n : ℕ, ∃ p : G.Walk x y, p.length = n := by
    obtain ⟨p⟩ := hconn x y
    exact ⟨p.length, p, rfl⟩
  let n := Nat.find hex
  obtain ⟨p, hp⟩ := Nat.find_spec hex
  have q125 : ∀ (q : G.Walk x y), n ≤ q.length := fun q => Nat.find_min' hex ⟨q, rfl⟩
  by_contra hgt
  push Not at hgt
  have hn4 : 4 ≤ n := by
    have : 3 < p.length := hgt p
    omega
  -- Unpack first 4 edges of p: x - a - b - c - d ... y
  cases p with
  | nil => simp at hp; omega
  | @cons _ a _ hxa p1 =>
    cases p1 with
    | nil => simp at hp; omega
    | @cons _ b _ hab p2 =>
      cases p2 with
      | nil => simp at hp; omega
      | @cons _ c _ hbc p3 =>
        cases p3 with
        | nil => simp at hp; omega
        | @cons _ d _ hcd p4 =>
          have q55 : p4.length + 4 = n := by simp [Walk.length_cons] at hp; omega
          have hxc : x ≠ c := by
            intro h; subst h
            have hq : (Walk.cons hcd p4).length < n := by simp [Walk.length_cons]; omega
            exact absurd (q125 (Walk.cons hcd p4)) (by omega)
          have hxd : x ≠ d := by
            intro h; subst h
            exact absurd (q125 p4) (by omega)
          have hac : a ≠ c := by
            intro h; subst h
            have hq : (Walk.cons hxa (Walk.cons hcd p4)).length < n := by simp [Walk.length_cons]; omega
            exact absurd (q125 (Walk.cons hxa (Walk.cons hcd p4))) (by omega)
          have had : a ≠ d := by
            intro h; subst h
            have hq : (Walk.cons hxa p4).length < n := by simp [Walk.length_cons]; omega
            exact absurd (q125 (Walk.cons hxa p4)) (by omega)
          rcases h2k2 x a c d hxa hcd hxc hxd hac had with h1 | h2 | h3 | h4
          · have hq : (Walk.cons h1 (Walk.cons hcd p4)).length < n := by simp [Walk.length_cons]; omega
            exact absurd (q125 (Walk.cons h1 (Walk.cons hcd p4))) (by omega)
          · have hq : (Walk.cons h2 p4).length < n := by simp [Walk.length_cons]; omega
            exact absurd (q125 (Walk.cons h2 p4)) (by omega)
          · have hq : (Walk.cons hxa (Walk.cons h3 (Walk.cons hcd p4))).length < n := by
              simp [Walk.length_cons]; omega
            exact absurd (q125 (Walk.cons hxa (Walk.cons h3 (Walk.cons hcd p4)))) (by omega)
          · have hq : (Walk.cons hxa (Walk.cons h4 p4)).length < n := by
              simp [Walk.length_cons]; omega
            exact absurd (q125 (Walk.cons hxa (Walk.cons h4 p4))) (by omega)

/-! ### Part 3: Traps, `C_5`, and existence of connected traps (Turcotte Section 3) -/

def q19 {V : Type*} (G : SimpleGraph V) (u x₁ x₂ : V) : Prop :=
  x₁ ≠ u ∧ x₂ ≠ u ∧ ∀ w, ClosedAdj G u w → ClosedAdj G x₁ w ∨ ClosedAdj G x₂ w

def q14 {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ u x₁ x₂ : V, q19 G u x₁ x₂ ∧ G.Adj x₁ x₂

def q23 {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ a : Fin 5 → V, Function.Bijective a ∧
    ∀ i j : Fin 5, G.Adj (a i) (a j) ↔ (i + 1 = j ∨ j + 1 = i)

lemma q8 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (h2k2 : IsTwoK2Free G) (u : V)
    (hC5 : q23 (G.induce {v : V | ¬ ClosedAdj G u v})) : q14 G := by
  classical
  let R : Set V := {v : V | ¬ ClosedAdj G u v}
  obtain ⟨a', ha'_bij, ha'_adj⟩ := hC5
  let a : Fin 5 → V := fun i => (a' i).val
  have q81 : ∀ i : Fin 5, ¬ ClosedAdj G u (a i) := fun i => (a' i).property
  have q80 : Function.Injective a := fun i j h => ha'_bij.1 (Subtype.ext h)
  have q79 : ∀ i j : Fin 5, G.Adj (a i) (a j) ↔ (i + 1 = j ∨ j + 1 = i) := ha'_adj
  have q52 : ∀ v : V, ¬ ClosedAdj G u v → ∃ i : Fin 5, a i = v := by
    intro v hv
    obtain ⟨i, hi⟩ := ha'_bij.2 ⟨v, hv⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  -- Every neighbor x of u is adjacent to a_i or a_{i+1} for every i : Fin 5
  have q87 : ∀ x : V, G.Adj u x → ∀ i : Fin 5, G.Adj x (a i) ∨ G.Adj x (a (i + 1)) := by
    intro x hux i
    exact q22 h2k2 (q81 i) (q81 (i + 1)) ((q79 i (i + 1)).mpr (Or.inl rfl)) hux
  -- Case 1: Some x ∈ N(u) is adjacent to 3 consecutive vertices a_{i-1}, a_i, a_{i+1}
  by_cases h3consec : ∃ x : V, G.Adj u x ∧ ∃ i : Fin 5,
      G.Adj x (a (i - 1)) ∧ G.Adj x (a i) ∧ G.Adj x (a (i + 1))
  · obtain ⟨x, hux, i, hx1, hx2, hx3⟩ := h3consec
    refine ⟨a i, u, x, ⟨fun h => q81 i (Or.inl h), fun h => q81 i (Or.inr (h ▸ hux)), ?_⟩, hux⟩
    intro w hw
    by_cases hwu : ClosedAdj G u w
    · exact Or.inl hwu
    · obtain ⟨j, rfl⟩ := q52 w hwu
      have hj : j = i ∨ j = i - 1 ∨ j = i + 1 := by
        rcases hw with heq | q111
        · exact Or.inl (q80 heq.symm)
        · rw [q79] at q111
          rcases q111 with h1 | h2
          · exact Or.inr (Or.inr h1.symm)
          · right; left; exact eq_sub_of_add_eq h2
      rcases hj with rfl | rfl | rfl
      · exact Or.inr (Or.inr hx2)
      · exact Or.inr (Or.inr hx1)
      · exact Or.inr (Or.inr hx3)
  · -- For every x ∈ N(u), x has a unique index i : Fin 5 such that x is adjacent to {a i, a (i+2), a (i+3)}
    -- and NOT adjacent to a (i+1), a (i+4)!
    have q89 : ∀ x : V, G.Adj u x → ∃ i : Fin 5,
        G.Adj x (a i) ∧ ¬ G.Adj x (a (i + 1)) ∧ G.Adj x (a (i + 2)) ∧
        G.Adj x (a (i + 3)) ∧ ¬ G.Adj x (a (i + 4)) := by
      intro x hux
      have q130 : ∀ i : Fin 5, ¬ (G.Adj x (a (i - 1)) ∧ G.Adj x (a i) ∧ G.Adj x (a (i + 1))) :=
        fun i h => h3consec ⟨x, hux, i, h⟩
      have hc := q87 x hux
      have q54 : ∃ k : Fin 5, ¬ G.Adj x (a k) := by
        by_contra hall
        push Not at hall
        exact q130 1 ⟨hall 0, hall 1, hall 2⟩
      obtain ⟨k, hnk⟩ := q54
      have hk1 : G.Adj x (a (k + 1)) := (hc k).resolve_left hnk
      have q122 : G.Adj x (a (k - 1)) := by
        have h := hc (k - 1)
        rw [sub_add_cancel] at h
        exact h.resolve_right hnk
      by_cases hk2 : G.Adj x (a (k + 2))
      · have q129 : ¬ G.Adj x (a (k + 3)) := by
          intro hk3
          apply q130 (k + 2)
          refine ⟨?_, hk2, ?_⟩
          · rw [show k + 2 - 1 = k + 1 by fin_cases k <;> decide]; exact hk1
          · rw [show k + 2 + 1 = k + 3 by fin_cases k <;> decide]; exact hk3
        refine ⟨k + 4, ?_, ?_, ?_, ?_, ?_⟩
        · rw [show k + 4 = k - 1 by fin_cases k <;> decide]; exact q122
        · rw [show k + 4 + 1 = k by fin_cases k <;> decide]; exact hnk
        · rw [show k + 4 + 2 = k + 1 by fin_cases k <;> decide]; exact hk1
        · rw [show k + 4 + 3 = k + 2 by fin_cases k <;> decide]; exact hk2
        · rw [show k + 4 + 4 = k + 3 by fin_cases k <;> decide]; exact q129
      · have hk3 : G.Adj x (a (k + 3)) := by
          have h := hc (k + 2)
          rw [show k + 2 + 1 = k + 3 by fin_cases k <;> decide] at h
          exact h.resolve_left hk2
        refine ⟨k + 1, hk1, ?_, ?_, ?_, ?_⟩
        · rw [show k + 1 + 1 = k + 2 by fin_cases k <;> decide]; exact hk2
        · rw [show k + 1 + 2 = k + 3 by fin_cases k <;> decide]; exact hk3
        · rw [show k + 1 + 3 = k - 1 by fin_cases k <;> decide]; exact q122
        · rw [show k + 1 + 4 = k by fin_cases k <;> decide]; exact hnk
    -- Case 2: Two distinct neighbors x₁, x₂ of u have the same neighborhood in R
    by_cases hdup : ∃ x₁ x₂ : V, G.Adj u x₁ ∧ G.Adj u x₂ ∧ x₁ ≠ x₂ ∧
        ∀ i : Fin 5, G.Adj x₁ (a i) ↔ G.Adj x₂ (a i)
    · obtain ⟨x₁, x₂, q134, q135, hne, hsame⟩ := hdup
      refine ⟨x₁, x₂, u, ⟨hne.symm, q134.ne, ?_⟩, q135.symm⟩
      intro w hw
      by_cases hwu : ClosedAdj G u w
      · exact Or.inr hwu
      · obtain ⟨j, rfl⟩ := q52 w hwu
        rcases hw with rfl | q111
        · exact absurd (Or.inr q134) hwu
        · exact Or.inl (Or.inr ((hsame j).mp q111))
    · -- Every neighbor x of u has a distinct type i ∈ Fin 5!
      -- First, N(u) is nonempty (since G is connected and a 0 ∉ N[u])
      have q75 : ∃ x : V, G.Adj u x := by
        have q102 : ∀ w0 : V, a 0 = w0 → G.Walk u w0 → ∃ x : V, G.Adj u x := by
          intro w0 hw0 p
          cases p with
          | nil => exact absurd (Or.inl hw0.symm) (q81 0)
          | @cons _ x _ q111 _ => exact ⟨x, q111⟩
        obtain ⟨p⟩ := hconn u (a 0)
        exact q102 (a 0) rfl p
      obtain ⟨x₀, hux₀⟩ := q75
      obtain ⟨i₀, hx₀0, hx₀1, hx₀2, hx₀3, hx₀4⟩ := q89 x₀ hux₀
      -- Claim: u is c-trapped by x₀ and a i₀!
      refine ⟨u, x₀, a i₀, ⟨hux₀.ne.symm, fun h => q81 i₀ (Or.inl h.symm), ?_⟩, hx₀0⟩
      intro w hw
      rcases hw with rfl | huw
      · exact Or.inl (Or.inr hux₀.symm)
      · obtain ⟨j, hj0, hj1, hj2, hj3, hj4⟩ := q89 w huw
        -- If j = i₀, then w = x₀ (since no duplicates!)
        by_cases heq : j = i₀
        · subst heq
          have hwx : w = x₀ := by
            by_contra hne
            apply hdup
            refine ⟨w, x₀, huw, hux₀, hne, fun k => ?_⟩
            have hk : k = j ∨ k = j + 1 ∨ k = j + 2 ∨ k = j + 3 ∨ k = j + 4 := by
              fin_cases k <;> fin_cases j <;> decide
            rcases hk with rfl | rfl | rfl | rfl | rfl <;> tauto
          exact Or.inl (Or.inl hwx.symm)
        · -- Check the 4 remaining values of j relative to i₀:
          have q132 : j = i₀ + 1 ∨ j = i₀ + 2 ∨ j = i₀ + 3 ∨ j = i₀ + 4 := by
            revert heq; fin_cases j <;> fin_cases i₀ <;> decide
          rcases q132 with rfl | rfl | rfl | rfl
          · -- j = i₀ + 1: compare edges x₀ - a(i₀+2) and w - a(i₀+4)
            have h1 : G.Adj x₀ (a (i₀ + 2)) := hx₀2
            have h2 : G.Adj w (a (i₀ + 1 + 3)) := hj3
            have q118 : i₀ + 1 + 3 = i₀ + 4 := by fin_cases i₀ <;> decide
            rw [q118] at h2
            have hxw : x₀ ≠ w := fun h => hx₀1 (h ▸ hj0)
            have q139 : x₀ ≠ a (i₀ + 4) := fun h => q81 (i₀ + 4) (Or.inr (h ▸ hux₀))
            have q108 : a (i₀ + 2) ≠ w := fun h => q81 (i₀ + 2) (Or.inr (h.symm ▸ huw))
            have q107 : a (i₀ + 2) ≠ a (i₀ + 4) := fun h => by
              have h' := q80 h
              revert h'; fin_cases i₀ <;> decide
            have q56 : ¬ G.Adj (a (i₀ + 2)) (a (i₀ + 4)) := by
              rw [q79]; fin_cases i₀ <;> decide
            have q60 : ¬ G.Adj w (a (i₀ + 2)) := by
              have : i₀ + 1 + 1 = i₀ + 2 := by fin_cases i₀ <;> decide
              rw [← this]; exact hj1
            rcases h2k2 x₀ (a (i₀ + 2)) w (a (i₀ + 4)) h1 h2 hxw q139 q108 q107 with c1 | c2 | c3 | c4
            · exact Or.inl (Or.inr c1)
            · exact absurd c2 hx₀4
            · exact absurd c3.symm q60
            · exact absurd c4 q56
          · -- j = i₀ + 2: j + 3 = i₀, so G.Adj w (a i₀)!
            have : i₀ + 2 + 3 = i₀ := by fin_cases i₀ <;> decide
            rw [this] at hj3
            exact Or.inr (Or.inr hj3.symm)
          · -- j = i₀ + 3: j + 2 = i₀, so G.Adj w (a i₀)!
            have : i₀ + 3 + 2 = i₀ := by fin_cases i₀ <;> decide
            rw [this] at hj2
            exact Or.inr (Or.inr hj2.symm)
          · -- j = i₀ + 4: compare edges x₀ - a(i₀+3) and w - a(i₀+1)
            have h1 : G.Adj x₀ (a (i₀ + 3)) := hx₀3
            have h2 : G.Adj w (a (i₀ + 4 + 2)) := hj2
            have q117 : i₀ + 4 + 2 = i₀ + 1 := by fin_cases i₀ <;> decide
            rw [q117] at h2
            have hxw : x₀ ≠ w := fun h => hx₀4 (h ▸ hj0)
            have q138 : x₀ ≠ a (i₀ + 1) := fun h => q81 (i₀ + 1) (Or.inr (h ▸ hux₀))
            have q110 : a (i₀ + 3) ≠ w := fun h => q81 (i₀ + 3) (Or.inr (h.symm ▸ huw))
            have q109 : a (i₀ + 3) ≠ a (i₀ + 1) := fun h => by
              have h' := q80 h
              revert h'; fin_cases i₀ <;> decide
            have q57 : ¬ G.Adj (a (i₀ + 3)) (a (i₀ + 1)) := by
              rw [q79]; fin_cases i₀ <;> decide
            have q61 : ¬ G.Adj w (a (i₀ + 3)) := by
              have : i₀ + 4 + 4 = i₀ + 3 := by fin_cases i₀ <;> decide
              rw [← this]; exact hj4
            rcases h2k2 x₀ (a (i₀ + 3)) w (a (i₀ + 1)) h1 h2 hxw q138 q110 q109 with c1 | c2 | c3 | c4
            · exact Or.inl (Or.inr c1)
            · exact absurd c2 hx₀1
            · exact absurd c3.symm q61
            · exact absurd c4 q57

lemma q1 :
    ∀ (n : ℕ) {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V),
      Fintype.card V = n → G.Connected → IsTwoK2Free G →
      Fintype.card V ≤ 2 ∨ q23 G ∨ q14 G := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G q96 hconn h2k2
    classical
    by_cases q123 : Fintype.card V ≤ 2
    · exact Or.inl q123
    have q119 : 3 ≤ Fintype.card V := by omega
    obtain ⟨u⟩ := ‹Nonempty V›
    let R : Set V := {v : V | ¬ ClosedAdj G u v}
    let GR := G.induce R
    -- Case 1: R is empty (u dominates G)
    by_cases hRempty : IsEmpty R
    · -- u has at least 2 distinct neighbors x₁, x₂
      have q41 : 2 ≤ Fintype.card {x : V // x ≠ u} := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        omega
      have q120 : 1 < Fintype.card {x : V // x ≠ u} := by omega
      obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, hne⟩ := Fintype.exists_pair_of_one_lt_card q120
      have q128 : x₁ ≠ x₂ := fun h => hne (Subtype.ext h)
      have q134 : G.Adj u x₁ := by
        have q124 : ClosedAdj G u x₁ := by
          by_contra hnot
          exact hRempty.false ⟨x₁, hnot⟩
        exact q124.resolve_left hx₁.symm
      have q135 : G.Adj u x₂ := by
        have q124 : ClosedAdj G u x₂ := by
          by_contra hnot
          exact hRempty.false ⟨x₂, hnot⟩
        exact q124.resolve_left hx₂.symm
      refine Or.inr (Or.inr ⟨x₁, u, x₂, ⟨hx₁.symm, q128.symm, ?_⟩, q135⟩)
      intro w _
      by_contra hnot
      push Not at hnot
      exact hRempty.false ⟨w, hnot.1⟩
    · have : Nonempty R := not_isEmpty_iff.mp hRempty
      -- Case 2: R has an isolated vertex y
      by_cases q121 : ∃ y : R, ∀ z : R, ¬ GR.Adj y z
      · obtain ⟨⟨y, hy⟩, hy_iso⟩ := q121
        -- y has at least one neighbor x in G (since G is connected and y ≠ u); x must be in N(u)!
        have hyu : y ≠ u := fun h => hy (Or.inl h.symm)
        obtain ⟨p⟩ := hconn y u
        cases p with
        | nil => exact absurd rfl hyu
        | @cons _ x _ hyx _ =>
          have hxu : ClosedAdj G u x := by
            by_contra hnot
            exact hy_iso ⟨x, hnot⟩ hyx
          have hux : G.Adj u x := hxu.resolve_left (fun h => hy (Or.inr (h ▸ hyx.symm)))
          refine Or.inr (Or.inr ⟨y, u, x, ⟨hyu.symm, hyx.ne.symm, ?_⟩, hux⟩)
          intro w hw
          rcases hw with rfl | hyw
          · exact Or.inr (Or.inr hyx.symm)
          · by_contra hnot
            push Not at hnot
            exact hy_iso ⟨w, hnot.1⟩ hyw
      · -- R has no isolated vertex, so GR is connected and |R| >= 2
        push Not at q121
        have q49 : IsTwoK2Free GR := q12 h2k2 R
        have q33 : GR.Connected := q5 q49 q121
        have q94 : Fintype.card R < Fintype.card V := by
          have hle := Fintype.card_subtype_le (p := fun v : V => ¬ ClosedAdj G u v)
          have hlt : Fintype.card {v : V // ¬ ClosedAdj G u v} < Fintype.card V := by
            apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
            intro hsurj
            obtain ⟨⟨w, hw⟩, hwu⟩ := hsurj u
            exact hw (Or.inl hwu.symm)
          exact hlt
        have q76 : 2 ≤ Fintype.card R := by
          obtain ⟨y⟩ := ‹Nonempty R›
          obtain ⟨z, hyz⟩ := q121 y
          have hne : y ≠ z := hyz.ne
          have q133 : ({y, z} : Finset R) ⊆ Finset.univ := Finset.subset_univ _
          have := Finset.card_le_card q133
          rw [Finset.card_pair hne, Finset.card_univ] at this
          exact this
        -- Case 3: |R| = 2 (GR is an edge v₁v₂)
        by_cases hR2 : Fintype.card R = 2
        · obtain ⟨v₁⟩ := ‹Nonempty R›
          obtain ⟨v₂, hv₁₂⟩ := q121 v₁
          have q99 : v₁ ≠ v₂ := hv₁₂.ne
          have q93 : ∀ z : R, z = v₁ ∨ z = v₂ := by
            have q26 : ({v₁, v₂} : Finset R).card = Fintype.card R := by
              rw [Finset.card_pair q99, hR2]
            have q103 : ({v₁, v₂} : Finset R) = Finset.univ :=
              Finset.eq_univ_of_card _ q26
            intro z
            have hz : z ∈ ({v₁, v₂} : Finset R) := by rw [q103]; exact Finset.mem_univ z
            simpa using hz
          -- Subcase 3a: v₁ and v₂ share a common neighbor t ∈ N(u)
          by_cases hcom : ∃ t : V, G.Adj u t ∧ G.Adj t v₁.val ∧ G.Adj t v₂.val
          · obtain ⟨t, hut, htv₁, htv₂⟩ := hcom
            refine Or.inr (Or.inr ⟨v₁.val, t, u, ⟨htv₁.ne, fun h => v₁.property (Or.inl h), ?_⟩, hut.symm⟩)
            intro w hw
            by_cases hwu : ClosedAdj G u w
            · exact Or.inr hwu
            · rcases q93 ⟨w, hwu⟩ with h1 | h2
              · have : w = v₁.val := congrArg Subtype.val h1
                rw [this]; exact Or.inl (Or.inr htv₁)
              · have : w = v₂.val := congrArg Subtype.val h2
                rw [this]; exact Or.inl (Or.inr htv₂)
          · -- Subcase 3b: No common neighbor in N(u). Partition N(u) into A (adj v₁) and B (adj v₂).
            push Not at hcom
            have hAB : ∀ x : V, G.Adj u x → G.Adj x v₁.val ∨ G.Adj x v₂.val := fun x hux =>
              q22 h2k2 v₁.property v₂.property hv₁₂ hux
            -- If A has >= 2 distinct vertices a₁, a₂, then a₁ is c-trapped by a₂ and u!
            by_cases hA2 : ∃ a₁ a₂ : V, G.Adj u a₁ ∧ G.Adj u a₂ ∧ a₁ ≠ a₂ ∧
                G.Adj a₁ v₁.val ∧ G.Adj a₂ v₁.val
            · obtain ⟨a₁, a₂, hua₁, hua₂, hne, ha₁v₁, ha₂v₁⟩ := hA2
              refine Or.inr (Or.inr ⟨a₁, a₂, u, ⟨hne.symm, hua₁.ne, ?_⟩, hua₂.symm⟩)
              intro w hw
              by_cases hwu : ClosedAdj G u w
              · exact Or.inr hwu
              · rcases q93 ⟨w, hwu⟩ with h1 | h2
                · have : w = v₁.val := congrArg Subtype.val h1
                  rw [this]; exact Or.inl (Or.inr ha₂v₁)
                · have : w = v₂.val := congrArg Subtype.val h2
                  rw [this] at hw
                  rcases hw with heq | q111
                  · exact absurd (Or.inr hua₁) (heq ▸ v₂.property)
                  · exact absurd q111 (hcom a₁ hua₁ ha₁v₁)
            -- Symmetrically if B has >= 2 distinct vertices b₁, b₂
            by_cases hB2 : ∃ b₁ b₂ : V, G.Adj u b₁ ∧ G.Adj u b₂ ∧ b₁ ≠ b₂ ∧
                G.Adj b₁ v₂.val ∧ G.Adj b₂ v₂.val
            · obtain ⟨b₁, b₂, hub₁, hub₂, hne, hb₁v₂, hb₂v₂⟩ := hB2
              refine Or.inr (Or.inr ⟨b₁, b₂, u, ⟨hne.symm, hub₁.ne, ?_⟩, hub₂.symm⟩)
              intro w hw
              by_cases hwu : ClosedAdj G u w
              · exact Or.inr hwu
              · rcases q93 ⟨w, hwu⟩ with h1 | h2
                · have : w = v₁.val := congrArg Subtype.val h1
                  rw [this] at hw
                  rcases hw with heq | q111
                  · exact absurd (Or.inr hub₁) (heq ▸ v₁.property)
                  · exact absurd hb₁v₂ (hcom b₁ hub₁ q111)
                · have : w = v₂.val := congrArg Subtype.val h2
                  rw [this]; exact Or.inl (Or.inr hb₂v₂)
            -- Now |A| <= 1 and |B| <= 1, and |A| + |B| >= 1 (since G is connected).
            push Not at hA2 hB2
            have q46 : (∃ a : V, G.Adj u a ∧ G.Adj a v₁.val) ∨
                (∃ b : V, G.Adj u b ∧ G.Adj b v₂.val) := by
              have q102 : ∀ w1 : V, v₁.val = w1 → G.Walk u w1 → ∃ x : V, G.Adj u x := by
                intro w1 hw1 p
                cases p with
                | nil => exact absurd (Or.inl hw1.symm) v₁.property
                | @cons _ x _ hux _ => exact ⟨x, hux⟩
              obtain ⟨p⟩ := hconn u v₁.val
              obtain ⟨x, hux⟩ := q102 v₁.val rfl p
              rcases hAB x hux with h1 | h2
              · exact Or.inl ⟨x, hux, h1⟩
              · exact Or.inr ⟨x, hux, h2⟩
            by_cases hboth : (∃ a : V, G.Adj u a ∧ G.Adj a v₁.val) ∧
                (∃ b : V, G.Adj u b ∧ G.Adj b v₂.val)
            · obtain ⟨⟨a, hua, hav₁⟩, ⟨b, hub, hbv₂⟩⟩ := hboth
              have q83 : a ≠ b := fun h => hcom a hua hav₁ (h ▸ hbv₂)
              -- Every neighbor of u is a or b
              have q74 : ∀ x : V, G.Adj u x → x = a ∨ x = b := by
                intro x hux
                rcases hAB x hux with hx1 | hx2
                · left; by_contra hne; exact hA2 x a hux hua hne hx1 hav₁
                · right; by_contra hne; exact hB2 x b hux hub hne hx2 hbv₂
              by_cases hab_adj : G.Adj a b
              · -- u is c-trapped by a and b!
                refine Or.inr (Or.inr ⟨u, a, b, ⟨hua.ne.symm, hub.ne.symm, ?_⟩, hab_adj⟩)
                intro w hw
                rcases hw with rfl | huw
                · exact Or.inl (Or.inr hua.symm)
                · rcases q74 w huw with rfl | rfl
                  · exact Or.inl (Or.inl rfl)
                  · exact Or.inr (Or.inl rfl)
              · -- G ≃ C_5 with vertices (u, a, v₁, v₂, b)!
                refine Or.inr (Or.inl ?_)
                let f : Fin 5 → V := ![u, a, v₁.val, v₂.val, b]
                have q112 : ¬ G.Adj a v₂.val := hcom a hua hav₁
                have q115 : ¬ G.Adj b v₁.val := fun h => hcom b hub h hbv₂
                have q62 : u ≠ a := hua.ne
                have q63 : u ≠ b := hub.ne
                have q44 : u ≠ v₁.val := fun h => v₁.property (Or.inl h)
                have q45 : u ≠ v₂.val := fun h => v₂.property (Or.inl h)
                have q37 : a ≠ v₁.val := hav₁.ne
                have q38 : a ≠ v₂.val := fun h => v₂.property (Or.inr (h ▸ hua))
                have q39 : b ≠ v₁.val := fun h => v₁.property (Or.inr (h ▸ hub))
                have q40 : b ≠ v₂.val := hbv₂.ne
                have q31 : v₁.val ≠ v₂.val := fun h => q99 (Subtype.ext h)
                have q58 : ¬ G.Adj u v₁.val := fun h => v₁.property (Or.inr h)
                have q59 : ¬ G.Adj u v₂.val := fun h => v₂.property (Or.inr h)
                refine ⟨f, ⟨?_, ?_⟩, ?_⟩
                · intro i j hij
                  fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;>
                    try first
                      | rfl
                      | exact absurd hij q62 | exact absurd hij.symm q62
                      | exact absurd hij q63 | exact absurd hij.symm q63
                      | exact absurd hij q44 | exact absurd hij.symm q44
                      | exact absurd hij q45 | exact absurd hij.symm q45
                      | exact absurd hij q37 | exact absurd hij.symm q37
                      | exact absurd hij q38 | exact absurd hij.symm q38
                      | exact absurd hij q39 | exact absurd hij.symm q39
                      | exact absurd hij q40 | exact absurd hij.symm q40
                      | exact absurd hij q83 | exact absurd hij.symm q83
                      | exact absurd hij q31 | exact absurd hij.symm q31
                · intro w
                  by_cases hwu : ClosedAdj G u w
                  · rcases hwu with rfl | huw
                    · exact ⟨0, rfl⟩
                    · rcases q74 w huw with rfl | rfl
                      · exact ⟨1, rfl⟩
                      · exact ⟨4, rfl⟩
                  · rcases q93 ⟨w, hwu⟩ with h1 | h2
                    · exact ⟨2, (congrArg Subtype.val h1).symm⟩
                    · exact ⟨3, (congrArg Subtype.val h2).symm⟩
                · intro i j
                  fin_cases i <;> fin_cases j <;> simp [f] <;>
                    first
                      | exact G.loopless _
                      | exact hua | exact hua.symm | exact hub | exact hub.symm
                      | exact hav₁ | exact hav₁.symm | exact hbv₂ | exact hbv₂.symm
                      | exact hv₁₂ | exact hv₁₂.symm
                      | exact q58 | exact (fun h => q58 h.symm)
                      | exact q59 | exact (fun h => q59 h.symm)
                      | exact hab_adj | exact (fun h => hab_adj h.symm)
                      | exact q112 | exact (fun h => q112 h.symm)
                      | exact q115 | exact (fun h => q115 h.symm)
            · -- Exactly one of A, B is nonempty (and has size 1): G is P_4, has a connected trap!
              rcases q46 with ⟨a, hua, hav₁⟩ | ⟨b, hub, hbv₂⟩
              · have q48 : ∀ x : V, G.Adj u x → ¬ G.Adj x v₂.val :=
                  fun x hux hxv₂ => hboth ⟨⟨a, hua, hav₁⟩, ⟨x, hux, hxv₂⟩⟩
                -- v₂ has ONLY neighbor v₁! So v₂ is c-trapped by v₁ and a!
                refine Or.inr (Or.inr ⟨v₂.val, v₁.val, a, ⟨fun h => hv₁₂.ne (Subtype.ext h), fun h => v₂.property (Or.inr (h ▸ hua)), ?_⟩, hav₁.symm⟩)
                intro w hw
                rcases hw with rfl | hv₂w
                · exact Or.inl (Or.inr hv₁₂)
                · by_cases hwu : ClosedAdj G u w
                  · rcases hwu with rfl | huw
                    · exact absurd (Or.inr hv₂w.symm) v₂.property
                    · exact absurd hv₂w.symm (q48 w huw)
                  · rcases q93 ⟨w, hwu⟩ with h1 | h2
                    · exact Or.inl (Or.inl (congrArg Subtype.val h1).symm)
                    · exact absurd (congrArg Subtype.val h2) hv₂w.ne.symm
              · have q47 : ∀ x : V, G.Adj u x → ¬ G.Adj x v₁.val :=
                  fun x hux hxv₁ => hboth ⟨⟨x, hux, hxv₁⟩, ⟨b, hub, hbv₂⟩⟩
                -- v₁ has ONLY neighbor v₂! So v₁ is c-trapped by v₂ and b!
                refine Or.inr (Or.inr ⟨v₁.val, v₂.val, b, ⟨fun h => hv₁₂.ne.symm (Subtype.ext h), fun h => v₁.property (Or.inr (h ▸ hub)), ?_⟩, hbv₂.symm⟩)
                intro w hw
                rcases hw with rfl | hv₁w
                · exact Or.inl (Or.inr hv₁₂.symm)
                · by_cases hwu : ClosedAdj G u w
                  · rcases hwu with rfl | huw
                    · exact absurd (Or.inr hv₁w.symm) v₁.property
                    · exact absurd hv₁w.symm (q47 w huw)
                  · rcases q93 ⟨w, hwu⟩ with h1 | h2
                    · exact absurd (congrArg Subtype.val h1) hv₁w.ne.symm
                    · exact Or.inl (Or.inl (congrArg Subtype.val h2).symm)
        · -- Case 4: |R| >= 3! Apply IH to GR!
          have q77 : 3 ≤ Fintype.card R := by omega
          rcases ih (Fintype.card R) (q96 ▸ q94) GR rfl q33 q49 with hsmall | hC5 | htrap
          · omega
          · exact Or.inr (Or.inr (q8 hconn h2k2 u hC5))
          · obtain ⟨v, w₁, w₂, ⟨hw₁v, hw₂v, hdomR⟩, hw₁₂⟩ := htrap
            refine Or.inr (Or.inr ⟨v.val, w₁.val, w₂.val,
              ⟨fun h => hw₁v (Subtype.ext h), fun h => hw₂v (Subtype.ext h), ?_⟩, hw₁₂⟩)
            intro z hz
            by_cases hzu : ClosedAdj G u z
            · rcases hzu with rfl | huz
              · rcases hz with heq | q111
                · exact absurd (Or.inl heq.symm) v.property
                · exact absurd (Or.inr q111.symm) v.property
              · rcases q22 h2k2 w₁.property w₂.property hw₁₂ huz with h1 | h2
                · exact Or.inl (Or.inr h1.symm)
                · exact Or.inr (Or.inr h2.symm)
            · have hzR : ClosedAdj GR v ⟨z, hzu⟩ := hz.imp (fun h => Subtype.ext h) id
              rcases hdomR ⟨z, hzu⟩ hzR with h1 | h2
              · exact Or.inl (h1.imp (congrArg Subtype.val) id)
              · exact Or.inr (h2.imp (congrArg Subtype.val) id)

/-! ### Part 4: Minimal counterexample elimination (Turcotte Section 4) -/

lemma q0 {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hle : Fintype.card V ≤ 2) : CopNumberLeTwo G := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  by_cases hex : ∃ v₁ : V, v₁ ≠ v₀
  · obtain ⟨v₁, hv₁⟩ := hex
    refine ⟨v₀, v₁, fun r => CopWinFrom.caught ?_⟩
    have q96 : ({v₀, v₁} : Finset V).card = 2 := Finset.card_pair hv₁.symm
    have q123 : Fintype.card V = 2 := by
      have := Finset.card_le_univ ({v₀, v₁} : Finset V)
      omega
    have q103 : ({v₀, v₁} : Finset V) = Finset.univ := Finset.eq_univ_of_card _ (by omega)
    have hr : r ∈ ({v₀, v₁} : Finset V) := by rw [q103]; exact Finset.mem_univ r
    simpa [eq_comm] using hr
  · push Not at hex
    exact ⟨v₀, v₀, fun r => CopWinFrom.caught (Or.inl (hex r).symm)⟩

lemma q7 {V : Type*} {G : SimpleGraph V} (hC5 : q23 G) :
    CopNumberLeTwo G := by
  obtain ⟨a, ha_bij, q79⟩ := hC5
  refine ⟨a 0, a 2, fun r => ?_⟩
  obtain ⟨i, rfl⟩ := ha_bij.2 r
  apply q6
  fin_cases i
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr ((q79 0 1).mpr (Or.inl rfl)))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ((q79 2 3).mpr (Or.inl rfl)))
  · exact Or.inl (Or.inr ((q79 0 4).mpr (Or.inr rfl)))

lemma q16 {V : Type*} {G : SimpleGraph V}
    (h2k2 : IsTwoK2Free G) {u : V}
    (q50 : CopNumberLeTwo (G.induce {x : V | x ≠ u}))
    (hR_conn : (G.induce {x : V | ¬ ClosedAdj G u x}).Connected)
    (hR_noiso : ∀ v : {x : V | ¬ ClosedAdj G u x}, ∃ w : {x : V | ¬ ClosedAdj G u x},
      (G.induce {x : V | ¬ ClosedAdj G u x}).Adj v w)
    {v₀ w₀ : V} (hv₀ : ¬ ClosedAdj G u v₀) (hw₀ : ¬ ClosedAdj G u w₀) (hv₀w₀ : G.Adj v₀ w₀)
    (hwin_edge : CopWinFrom G (v₀, w₀) u) : CopNumberLeTwo G := by
  classical
  let R : Set V := {x : V | ¬ ClosedAdj G u x}
  let GR := G.induce R
  have q49 : IsTwoK2Free GR := q12 h2k2 R
  -- Step 1: Moving cops from any valid position into an edge (a, b) ∈ E(GR) where CopWinFrom G (a, b) u wins!
  have q24 : ∀ {z₁ z₂ a b : V}, ClosedAdj G z₁ a → ClosedAdj G z₂ b →
      ¬ ClosedAdj G u a → ¬ ClosedAdj G u b → G.Adj a b → CopWinFrom G (a, b) u →
      CopWinFrom G (z₁, z₂) u := by
    intro z₁ z₂ a b hm₁ hm₂ ha hb hab hwin
    refine CopWinFrom.step hm₁ hm₂ fun r' hr' => ?_
    rcases hr' with rfl | hur'
    · exact hwin
    · rcases q22 h2k2 ha hb hab hur' with h1 | h2
      · exact q6 (Or.inl (Or.inr h1.symm))
      · exact q6 (Or.inr (Or.inr h2.symm))
  -- Step 2: Every edge (a, b) in GR satisfies CopWinFrom G (a, b) u!
  have q25 : ∀ a b : R, GR.Adj a b → CopWinFrom G (a.val, b.val) u := by
    have q104 : ∀ {x y : R} (_ : GR.Walk x y),
        (∀ z : R, GR.Adj z y → CopWinFrom G (z.val, y.val) u) →
        ∀ z : R, GR.Adj z x → CopWinFrom G (z.val, x.val) u := by
      intro x y p
      induction p with
      | nil => intro hbase z hz; exact hbase z hz
      | @cons x m y hxm q ih =>
        intro hbase z hz
        have q67 : CopWinFrom G (x.val, m.val) u := ih hbase x hxm
        exact q24 (Or.inr hz) (Or.inr hxm) x.property m.property hxm q67
    intro a b hab
    obtain ⟨p⟩ := hR_conn b ⟨v₀, hv₀⟩
    exact q104 p (fun z hz => q24 (Or.inr hz) (Or.inr hv₀w₀) hv₀ hw₀ hv₀w₀ hwin_edge) a hab
  -- Step 3: Every pair (z₁, z₂) in R × R satisfies CopWinFrom G (z₁, z₂) u!
  have q84 : ∀ z₁ z₂ : R, CopWinFrom G (z₁.val, z₂.val) u := by
    intro z₁ z₂
    obtain ⟨p, hp⟩ := q4 q49 hR_conn z₁ z₂
    cases p with
    | nil =>
      obtain ⟨w, hw⟩ := hR_noiso z₁
      exact q24 (q17 G z₁.val) (Or.inr hw) z₁.property w.property hw
        (q25 z₁ w hw)
    | @cons _ m1 _ h1 p1 =>
      cases p1 with
      | nil => exact q25 z₁ z₂ h1
      | @cons _ m2 _ h2 p2 =>
        cases p2 with
        | nil =>
          exact q24 (q17 G z₁.val) (Or.inr h2.symm)
            z₁.property m1.property h1 (q25 z₁ m1 h1)
        | @cons _ m3 _ h3 p3 =>
          cases p3 with
          | nil =>
            exact q24 (Or.inr h1) (Or.inr h3.symm)
              m1.property m2.property h2 (q25 m1 m2 h2)
          | cons _ _ =>
            simp [Walk.length_cons] at hp; omega
  -- Step 4: Every pair (z₁, z₂) in V × V satisfies CopWinFrom G (z₁, z₂) u!
  have q85 : ∀ z₁ z₂ : V, CopWinFrom G (z₁, z₂) u := by
    intro z₁ z₂
    by_cases h1 : ClosedAdj G u z₁
    · exact q6 (Or.inl (q18 h1))
    by_cases h2 : ClosedAdj G u z₂
    · exact q6 (Or.inr (q18 h2))
    exact q84 ⟨z₁, h1⟩ ⟨z₂, h2⟩
  -- Step 5: Lift the winning strategy on G - u to G!
  let S : Set V := {x : V | x ≠ u}
  let Gu := G.induce S
  have q98 : ∀ {c₁ c₂ r : S}, CopWinFrom Gu (c₁, c₂) r → CopWinFrom G (c₁.val, c₂.val) r.val := by
    intro c₁ c₂ r h
    generalize hpair : (c₁, c₂) = pair at h
    induction h generalizing c₁ c₂ with
    | caught hc =>
      cases hpair
      exact CopWinFrom.caught (hc.imp (congrArg Subtype.val) (congrArg Subtype.val))
    | capture hm₁ hm₂ hcap =>
      cases hpair
      exact CopWinFrom.capture (hm₁.imp (congrArg Subtype.val) id) (hm₂.imp (congrArg Subtype.val) id)
        (hcap.imp (congrArg Subtype.val) (congrArg Subtype.val))
    | step hm₁ hm₂ hnext ih =>
      cases hpair
      rename_i r0 c₁' c₂'
      refine CopWinFrom.step (hm₁.imp (congrArg Subtype.val) id) (hm₂.imp (congrArg Subtype.val) id) fun r' hr' => ?_
      by_cases hru : r' = u
      · subst hru; exact q85 c₁'.val c₂'.val
      · exact ih ⟨r', hru⟩ (hr'.imp (fun heq => Subtype.ext heq) id) rfl
  obtain ⟨c₁, c₂, hwin⟩ := q50
  refine ⟨c₁.val, c₂.val, fun r => ?_⟩
  by_cases hru : r = u
  · subst hru; exact q85 c₁.val c₂.val
  · exact q98 (hwin ⟨r, hru⟩)

lemma q9 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h2k2 : IsTwoK2Free G) (hconn : G.Connected)
    (A B : Set V) (q100 : ∀ v : V, v ∈ A ∨ v ∈ B) (q97 : ∀ v : V, ¬ (v ∈ A ∧ v ∈ B))
    (q69 : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) (q70 : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (q92 : B.Nonempty) :
    ∃ b ∈ B, ∀ a ∈ A, G.Adj b a := by
  classical
  -- Choose b ∈ B maximizing (G.neighborFinset b).card!
  let q106 : Finset V := Finset.univ.filter (fun v => v ∈ B)
  have q32 : q106.Nonempty := by
    obtain ⟨b0, hb0⟩ := q92
    exact ⟨b0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb0⟩⟩
  obtain ⟨b, hb_mem, hb_max⟩ := Finset.exists_max_image q106 (fun v => (G.neighborFinset v).card) q32
  have hbB : b ∈ B := (Finset.mem_filter.mp hb_mem).2
  refine ⟨b, hbB, fun a haA => ?_⟩
  by_contra hno
  -- Since G is connected and B is nonempty, a must have some neighbor b' (necessarily in B)
  have q83 : a ≠ b := fun h => q97 a ⟨haA, h ▸ hbB⟩
  obtain ⟨p⟩ := hconn a b
  cases p with
  | nil => exact absurd rfl q83
  | @cons _ b' _ hab' _ =>
    have q113 : b' ∈ B := by
      rcases q100 b' with h1 | h2
      · exact absurd hab' (q69 a haA b' h1)
      · exact h2
    -- Every neighbor x of b is in A, and by 2K_2-freeness is also adjacent to b'!
    have q133 : G.neighborFinset b ⊆ G.neighborFinset b' := by
      intro x hx
      rw [G.mem_neighborFinset] at hx ⊢
      have hxA : x ∈ A := by
        rcases q100 x with h1 | h2
        · exact h1
        · exact absurd hx (q70 b hbB x h2)
      have hba : b ≠ a := q83.symm
      have q114 : b ≠ b' := fun h => hno (h ▸ hab'.symm)
      have hxa : x ≠ a := fun h => hno (h ▸ hx)
      have q140 : x ≠ b' := fun h => q97 x ⟨hxA, h ▸ q113⟩
      rcases h2k2 b x b' a hx hab'.symm q114 hba q140 hxa with c1 | c2 | c3 | c4
      · exact absurd c1 (q70 b hbB b' q113)
      · exact absurd c2 hno
      · exact c3.symm
      · exact absurd c4 (q69 x hxA a haA)
    have q95 : a ∈ G.neighborFinset b' := (G.mem_neighborFinset b' a).mpr hab'.symm
    have q82 : a ∉ G.neighborFinset b := fun h => hno ((G.mem_neighborFinset b a).mp h)
    have q101 : G.neighborFinset b ⊂ G.neighborFinset b' :=
      Finset.ssubset_iff_subset_ne.mpr ⟨q133, fun h => q82 (h ▸ q95)⟩
    have hlt := Finset.card_lt_card q101
    have hle := hb_max b' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, q113⟩)
    omega

/-! ### Part 5: Main Theorem (Strong Induction on `Fintype.card V`) -/

theorem q10 :
    ∀ (n : ℕ) {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V),
      Fintype.card V = n → G.Connected → IsTwoK2Free G → CopNumberLeTwo G := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G q96 hconn h2k2
    classical
    by_contra hnot_win
    -- Helper: every proper connected induced subgraph is 2-cop-win!
    have q125 : ∀ (S : Set V) [Fintype S] [Nonempty S], Fintype.card S < Fintype.card V →
        (G.induce S).Connected → CopNumberLeTwo (G.induce S) := by
      intro S _ _ hlt hSconn
      exact ih (Fintype.card S) (q96 ▸ hlt) (G.induce S) rfl hSconn (q12 h2k2 S)
    -- Lemma 4.1a: G - u is connected and 2-cop-win for every u ∈ V
    have q34 : ∀ u : V, (G.induce {x : V | x ≠ u}).Connected := by
      intro u
      have q78 : 3 ≤ Fintype.card V := by
        by_contra hlt
        exact hnot_win (q0 G (by omega))
      have q71 : Nonempty {x : V | x ≠ u} := by
        have : 1 < Fintype.card V := by omega
        obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card this
        by_cases hau : a = u
        · exact ⟨⟨b, fun h => hab (hau.trans h.symm)⟩⟩
        · exact ⟨⟨a, hau⟩⟩
      by_contra hdisc
      -- Since G - u is 2K_2-free and disconnected, some vertex x is isolated in G - u!
      have q121 : ∃ x : {v : V | v ≠ u}, ∀ y : {v : V | v ≠ u}, ¬ (G.induce {v : V | v ≠ u}).Adj x y := by
        by_contra hall
        push Not at hall
        exact hdisc (q5 (q12 h2k2 _) hall)
      obtain ⟨⟨x, hxu⟩, hx_iso⟩ := q121
      -- Then every neighbor of x in G is u!
      have q68 : ∀ w : V, G.Adj x w → w = u := by
        intro w hxw
        by_contra hwu
        exact hx_iso ⟨w, hwu⟩ hxw
      have q116 : ∀ w : V, G.Adj x w → ClosedAdj G u w := fun w hxw => Or.inl (q68 w hxw).symm
      -- And G - x is connected!
      have q73 : Nonempty {v : V | v ≠ x} := ⟨⟨u, hxu.symm⟩⟩
      have q35 : (G.induce {v : V | v ≠ x}).Connected := by
        constructor
        intro a b
        obtain ⟨p⟩ := hconn a.val b.val
        have q86 : ∀ (len : ℕ) {y z : V} (q : G.Walk y z), q.length = len →
            ∀ (hy : y ≠ x) (hz : z ≠ x), (G.induce {v : V | v ≠ x}).Reachable ⟨y, hy⟩ ⟨z, hz⟩ := by
          intro len
          induction len using Nat.strong_induction_on with
          | h len ihq =>
            intro y z q hlen hy hz
            cases q with
            | nil => exact Reachable.refl _
            | @cons _ w _ hyw q' =>
              by_cases hwx : w = x
              · subst w
                have hyu : y = u := q68 y hyw.symm
                cases q' with
                | nil => exact absurd rfl hz
                | @cons _ w2 _ hxw2 q'' =>
                  have q136 : w2 = u := q68 w2 hxw2
                  have q137 : w2 ≠ x := q136.symm ▸ hxu.symm
                  have heq : (⟨y, hy⟩ : {v : V | v ≠ x}) = ⟨w2, q137⟩ := Subtype.ext (hyu.trans q136.symm)
                  rw [heq]
                  have hlt : q''.length < len := by simp [Walk.length_cons] at hlen; omega
                  exact ihq q''.length hlt q'' rfl q137 hz
              · have hlt : q'.length < len := by simp [Walk.length_cons] at hlen; omega
                exact (show (G.induce {v : V | v ≠ x}).Adj ⟨y, hy⟩ ⟨w, hwx⟩ from hyw).reachable.trans
                  (ihq q'.length hlt q' rfl hwx hz)
        exact q86 p.length p rfl a.property b.property
      have q72 : Fintype.card {v : V | v ≠ x} < Fintype.card V := by
        apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
        intro hsurj; obtain ⟨⟨w, hw⟩, hwx⟩ := hsurj x; exact hw hwx
      have q51 : CopNumberLeTwo (G.induce {v : V | v ≠ x}) := q125 _ q72 q35
      exact hnot_win (q21 hconn hxu.symm q116 q51)
    have q50 : ∀ u : V, CopNumberLeTwo (G.induce {x : V | x ≠ u}) := by
      intro u
      have q78 : 3 ≤ Fintype.card V := by
        by_contra hlt
        exact hnot_win (q0 G (by omega))
      have : Nonempty {x : V | x ≠ u} := by
        have : 1 < Fintype.card V := by omega
        obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card this
        by_cases hau : a = u
        · exact ⟨⟨b, fun h => hab (hau.trans h.symm)⟩⟩
        · exact ⟨⟨a, hau⟩⟩
      have hlt : Fintype.card {x : V | x ≠ u} < Fintype.card V := by
        apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
        intro hsurj; obtain ⟨⟨w, hw⟩, hwu⟩ := hsurj u; exact hw hwu
      exact q125 _ hlt (q34 u)
    -- Lemma 4.1b: G - N[u] is nonempty, has no isolated vertex, and is connected!
    have q36 : ∀ u : V,
        Nonempty {x : V | ¬ ClosedAdj G u x} ∧
        (∀ v : {x : V | ¬ ClosedAdj G u x}, ∃ w : {x : V | ¬ ClosedAdj G u x},
          (G.induce {x : V | ¬ ClosedAdj G u x}).Adj v w) ∧
        (G.induce {x : V | ¬ ClosedAdj G u x}).Connected := by
      intro u
      have hne : Nonempty {x : V | ¬ ClosedAdj G u x} := by
        by_contra hempty
        rw [not_nonempty_iff] at hempty
        apply hnot_win
        refine ⟨u, u, fun r => q6 (Or.inl ?_)⟩
        by_contra hnot
        exact hempty.false ⟨r, hnot⟩
      have q88 : ∀ v : {x : V | ¬ ClosedAdj G u x}, ∃ w : {x : V | ¬ ClosedAdj G u x},
          (G.induce {x : V | ¬ ClosedAdj G u x}).Adj v w := by
        intro v
        by_contra q121
        push Not at q121
        have q116 : ∀ w : V, G.Adj v.val w → ClosedAdj G u w := by
          intro w hvw
          by_contra hnot
          exact q121 ⟨w, hnot⟩ hvw
        have huv : u ≠ v.val := fun h => v.property (Or.inl h)
        exact hnot_win (q21 hconn huv q116 (q50 v.val))
      exact ⟨hne, q88, q5 (q12 h2k2 _) q88⟩
    -- Lemma 4.3: G has no type-I trap!
    have q29 : ∀ u x v : V, q19 G u x v → G.Adj u x → ¬ ClosedAdj G u v → False := by
      intro u x v htrap hux hvR
      obtain ⟨_, hR_noiso, hR_conn⟩ := q36 u
      obtain ⟨⟨w, hwR⟩, hvw⟩ := hR_noiso ⟨v, hvR⟩
      have q65 : CopWinFrom G (v, w) u := by
        by_cases hwx : G.Adj w x
        · exact CopWinFrom.step (q17 G v) (Or.inr hwx)
            (q11 (fun z hz => (htrap.2.2 z hz).symm))
        · have hxv : G.Adj x v := (q22 h2k2 hvR hwR hvw hux).resolve_right (fun h => hwx h.symm)
          exact CopWinFrom.step (Or.inr hxv.symm) (Or.inr hvw.symm)
            (q11 htrap.2.2)
      exact hnot_win (q16 h2k2 (q50 u) hR_conn hR_noiso hvR hwR hvw q65)
    -- Lemma 4.5: G has no type-II trap!
    have q27 : ∀ u x₁ x₂ : V, q19 G u x₁ x₂ → G.Adj u x₁ → G.Adj u x₂ → False := by
      intro u x₁ x₂ htrap q134 q135
      obtain ⟨hR_ne, hR_noiso, hR_conn⟩ := q36 u
      -- Every w ∈ R is adjacent to x₁ iff adjacent to x₂
      have q30 : ∀ w : V, ¬ ClosedAdj G u w → (G.Adj x₁ w ↔ G.Adj x₂ w) := by
        have q131 : ∀ (y₁ y₂ : V), q19 G u y₁ y₂ → G.Adj u y₁ → G.Adj u y₂ →
            ∀ w : V, ¬ ClosedAdj G u w → G.Adj y₁ w → G.Adj y₂ w := by
          intro y₁ y₂ htr huy₁ huy₂ w hwR hy₁w
          by_contra hno
          obtain ⟨⟨v, hvR⟩, hwv⟩ := hR_noiso ⟨w, hwR⟩
          have q141 : G.Adj y₂ v := (q22 h2k2 hwR hvR hwv huy₂).resolve_left hno
          have q66 : CopWinFrom G (w, v) u :=
            CopWinFrom.step (Or.inr hy₁w.symm) (Or.inr q141.symm)
              (q11 htr.2.2)
          exact hnot_win (q16 h2k2 (q50 u) hR_conn hR_noiso hwR hvR hwv q66)
        intro w hwR
        refine ⟨q131 x₁ x₂ htrap q134 q135 w hwR,
          q131 x₂ x₁ ⟨htrap.2.1, htrap.1, fun z hz => (htrap.2.2 z hz).symm⟩ q135 q134 w hwR⟩
      let R : Set V := {x : V | ¬ ClosedAdj G u x}
      let GR := G.induce R
      let A : Set R := {w : R | G.Adj x₁ w.val}
      let B : Set R := {w : R | ¬ G.Adj x₁ w.val}
      have q100 : ∀ w : R, w ∈ A ∨ w ∈ B := fun w => em _
      have q97 : ∀ w : R, ¬ (w ∈ A ∧ w ∈ B) := fun _ ⟨h1, h2⟩ => h2 h1
      have q70 : ∀ w₁ ∈ B, ∀ w₂ ∈ B, ¬ GR.Adj w₁ w₂ := by
        intro w₁ hw₁ w₂ hw₂ q111
        rcases q22 h2k2 w₁.property w₂.property q111 q134 with h1 | h2
        · exact hw₁ h1
        · exact hw₂ h2
      have q69 : ∀ w₁ ∈ A, ∀ w₂ ∈ A, ¬ GR.Adj w₁ w₂ := by
        intro w₁ hw₁ w₂ hw₂ q111
        have q105 : G.Adj x₂ w₂.val := (q30 w₂.val w₂.property).mp hw₂
        have q64 : CopWinFrom G (w₁.val, w₂.val) u :=
          CopWinFrom.step (Or.inr hw₁.symm) (Or.inr q105.symm)
            (q11 htrap.2.2)
        exact hnot_win (q16 h2k2 (q50 u) hR_conn hR_noiso
          w₁.property w₂.property q111 q64)
      have q92 : B.Nonempty := by
        obtain ⟨w⟩ := hR_ne
        by_cases hwA : w ∈ A
        · obtain ⟨z, hwz⟩ := hR_noiso w
          exact ⟨z, fun hzA => q69 w hwA z hzA hwz⟩
        · exact ⟨w, hwA⟩
      obtain ⟨b, hbB, hb_univ⟩ :=
        q9 (q12 h2k2 R) hR_conn A B q100 q97 q69 q70 q92
      -- Then x₁ is a type-I trap, trapped by u and b.val!
      have q43 : q19 G x₁ u b.val := by
        refine ⟨q134.ne, fun h => b.property (Or.inr (h ▸ q134)), fun z hz => ?_⟩
        by_cases hzu : ClosedAdj G u z
        · exact Or.inl hzu
        · rcases hz with rfl | hx₁z
          · exact Or.inl (Or.inr q134)
          · exact Or.inr (Or.inr (hb_univ ⟨z, hzu⟩ hx₁z))
      have q28 : ¬ ClosedAdj G x₁ b.val := by
        rintro (heq | q111)
        · exact b.property (Or.inr (heq ▸ q134))
        · exact hbB q111
      exact q29 x₁ u b.val q43 q134.symm q28
    -- Finally, G has no trap at all, hence no connected trap!
    have q42 : ¬ q14 G := by
      rintro ⟨u, x₁, x₂, htrap, _⟩
      -- Note u ∈ N[u] ⊆ N[x₁] ∪ N[x₂], so at least one of x₁, x₂ is adjacent to u!
      have q91 := htrap.2.2 u (q17 G u)
      have q53 : G.Adj u x₁ ∨ G.Adj u x₂ := by
        rcases q91 with h1 | h2
        · exact Or.inl (h1.resolve_left htrap.1).symm
        · exact Or.inr (h2.resolve_left htrap.2.1).symm
      by_cases h1 : G.Adj u x₁
      · by_cases h2 : G.Adj u x₂
        · exact q27 u x₁ x₂ htrap h1 h2
        · exact q29 u x₁ x₂ htrap h1 (fun h => h2 (h.resolve_left htrap.2.1.symm))
      · have h2 : G.Adj u x₂ := q53.resolve_left h1
        have q90 : q19 G u x₂ x₁ := ⟨htrap.2.1, htrap.1, fun z hz => (htrap.2.2 z hz).symm⟩
        exact q29 u x₂ x₁ q90 h2 (fun h => h1 (h.resolve_left htrap.1.symm))
    -- By Proposition 3.4, |V| ≤ 2 or G ≃ C_5, contradiction!
    rcases q1 n G q96 hconn h2k2 with q123 | hC5 | hct
    · exact hnot_win (q0 G q123)
    · exact hnot_win (q7 hC5)
    · exact q42 hct

theorem q20 : type_of% @OMA.S_arxiv_1903_11484.main := by
  intro V _ _ G hconn h2k2
  exact q10 (Fintype.card V) G rfl hconn h2k2

end OMA.P_arxiv_1903_11484

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_11484.main :=
  OMA.P_arxiv_1903_11484.q20

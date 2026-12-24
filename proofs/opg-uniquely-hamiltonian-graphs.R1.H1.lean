import OMAReductions.R_opg_uniquely_hamiltonian_graphs_R1

-- Step opg-uniquely-hamiltonian-graphs.R1.H1: hypothesis H1 of reduction opg-uniquely-hamiltonian-graphs.R1
-- Credit: @lzvxck

/-!
Thomason's edge-parity argument (odd degrees). H1 is the same statement as the upstream step
LovaszPlummerConjecture.sheehan_conjecture.R1.H1, up to the name of the (identical) Hamilton
cycle predicate. The proof below is that step's proof (PR #5313 by 27mgz45t8z-svg), itself adapting
the rotation code of the proof of LovaszPlummerConjecture.sheehan_conjecture.variants.thomassen.R1.H2
by luciusacarr; only the predicate name is changed. Thanks to both authors.
-/

open SimpleGraph Finset

private def q1 (n k j : ℕ) : ℕ :=
  if j ≤ k then j else n + k - j

private lemma q2 {n k j : ℕ} (_hk : k + 2 < n) (hj : j < n) : q1 n k j < n := by
  unfold q1
  split_ifs <;> omega

private lemma q3 {n k j : ℕ} (_hk : k + 2 < n) (hj : j < n) :
    q1 n k (q1 n k j) = j := by
  unfold q1
  split_ifs <;> omega

private lemma q4 {n k j₁ j₂ : ℕ} (hk : k + 2 < n) (h1 : j₁ < n) (h2 : j₂ < n) :
    q1 n k j₁ = q1 n k j₂ ↔ j₁ = j₂ := by
  constructor
  · intro h
    have := congrArg (q1 n k) h
    rwa [q3 hk h1, q3 hk h2] at this
  · rintro rfl; rfl

private def rotFin {n : ℕ} (P : Fin n → Fin n) (k : ℕ) (hk : k + 2 < n) : Fin n → Fin n :=
  fun j => P ⟨q1 n k j.val, q2 hk j.isLt⟩

private lemma q5 {n : ℕ} (P : Fin n → Fin n) (k : ℕ) (hk : k + 2 < n) :
    rotFin (rotFin P k hk) k hk = P := by
  ext ⟨j, hj⟩
  simp only [rotFin, q3 hk hj]

private lemma q6 {n : ℕ} {P : Fin n → Fin n} (hP : Function.Injective P)
    {k : ℕ} (hk : k + 2 < n) : Function.Injective (rotFin P k hk) := by
  intro ⟨j₁, z112⟩ ⟨j₂, z113⟩ h
  have h1 := hP h
  simp only [Fin.mk.injEq, q4 hk z112 z113] at h1
  exact Fin.ext h1

private lemma q7 {V : Type*} (G : SimpleGraph V) (l : List V) (hl : l ≠ [])
    (z4 : ∀ i : ℕ, (hi : i + 1 < l.length) → G.Adj l[i] l[i + 1]) :
    ∃ p : G.Walk (l.head hl) (l.getLast hl),
      p.support = l ∧ p.length + 1 = l.length ∧
      ∀ e, e ∈ p.edges ↔ ∃ i : ℕ, ∃ (hi : i + 1 < l.length), e = s(l[i], l[i + 1]) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil =>
      refine ⟨Walk.nil, by simp, by simp, ?_⟩
      intro e
      simp
    | cons b t' =>
      have z33 : b :: t' ≠ [] := List.cons_ne_nil _ _
      have z70 : ∀ i : ℕ, (hi : i + 1 < (b :: t').length) →
          G.Adj (b :: t')[i] (b :: t')[i + 1] := by
        intro i hi
        have h1 := z4 (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
        simpa only [List.getElem_cons_succ] using h1
      obtain ⟨q, hq_sup, hq_len, hq_edges⟩ := ih z33 z70
      have z108 : G.Adj a ((b :: t').head z33) := z4 0 (by simp)
      refine ⟨(Walk.cons z108 q).copy (List.head_cons (a := a) (l := b :: t') (h := hl)).symm
          (List.getLast_cons z33).symm, ?_, ?_, ?_⟩
      · simp only [Walk.support_copy, Walk.support_cons, hq_sup]
      · rw [Walk.length_copy, Walk.length_cons, hq_len]
        rfl
      · intro e
        simp only [Walk.edges_copy, Walk.edges_cons, List.mem_cons, hq_edges]
        constructor
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact ⟨0, by simp, rfl⟩
          · exact ⟨i + 1, by simp only [List.length_cons] at hi ⊢; omega, by simp⟩
        · rintro ⟨i, hi, rfl⟩
          cases i with
          | zero => left; rfl
          | succ i' =>
            right
            exact ⟨i', by simp only [List.length_cons] at hi ⊢; omega, by simp⟩

private lemma q8 {V : Type} [Fintype V] [DecidableEq V] [NeZero (Fintype.card V)]
    (G : SimpleGraph V) (v : V) (c : G.Walk v v)
    (hc : OMA.S_opg_uniquely_hamiltonian_graphs.IsHamiltonCycle G c) :
    3 ≤ Fintype.card V ∧
    ∃ (e : Fin (Fintype.card V) ≃ V),
      (∀ i : Fin (Fintype.card V), G.Adj (e i) (e (i + 1))) ∧
      (∀ x y : V, s(x, y) ∈ c.edges ↔
        ∃ i : Fin (Fintype.card V), s(x, y) = s(e i, e (i + 1))) := by
  have z72 : c.IsCycle := hc.1
  have z102 : ∀ w, w ∈ c.support := hc.2
  have h3 : 3 ≤ c.length := z72.three_le_length
  have z40 : c.support.dropLast.Nodup := z72.nodup_dropLast_support
  have z27 : c.support.length = c.length + 1 := Walk.length_support c
  have z8 : c.support.dropLast.length = c.length := by
    rw [List.length_dropLast, z27]; omega
  have z67 : ∀ w : V, w ∈ c.support.dropLast := by
    intro w
    have hw := z102 w
    have z56 : c.support ≠ [] := Walk.support_ne_nil c
    have z84 : c.support = c.support.dropLast ++ [c.support.getLast z56] :=
      (List.dropLast_append_getLast z56).symm
    rw [z84, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · exact hw
    · have z1 : c.support.getLast z56 = v := Walk.getLast_support c
      have z51 : 0 < c.support.dropLast.length := by rw [z8]; omega
      have h0 : c.support.dropLast[0] = v := by
        rw [List.getElem_dropLast (by omega), ← List.head_eq_getElem_zero z56, Walk.head_support c]
      have z17 : v ∈ c.support.dropLast :=
        Eq.subst (motive := fun x => x ∈ c.support.dropLast) h0 (List.getElem_mem z51)
      rw [z1]
      exact z17
  have hcard : c.length = Fintype.card V := by
    have h1 : c.support.dropLast.toFinset = Finset.univ := by
      ext w; simp [z67 w]
    have h2 := congrArg Finset.card h1
    rw [List.toFinset_card_of_nodup z40, Finset.card_univ, z8] at h2
    exact h2
  have z82 : 3 ≤ Fintype.card V := hcard ▸ h3
  have z99 : Function.Bijective (fun i : Fin (Fintype.card V) =>
      c.support.dropLast[i.val]'(by rw [z8, hcard]; exact i.isLt)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j z110 => ?_, by simp⟩
    exact Fin.ext (z40.getElem_inj_iff.mp z110)
  let e : Fin (Fintype.card V) ≃ V := Equiv.ofBijective _ z99
  have z37 : ∀ i : Fin (Fintype.card V),
      e i = c.support.dropLast[i.val]'(by rw [z8, hcard]; exact i.isLt) :=
    fun _ => rfl
  have z0 : ∀ i : ℕ, (hi : i < Fintype.card V) →
      c.getVert i = e ⟨i, hi⟩ := by
    intro i hi
    rw [z37, Walk.getVert_eq_support_getElem c (by rw [hcard]; omega),
      List.getElem_dropLast]
  have z16 : c.getVert (Fintype.card V) = e ⟨0, by omega⟩ := by
    calc
      c.getVert (Fintype.card V) = c.getVert c.length := by rw [hcard]
      _ = v := Walk.getVert_length c
      _ = c.support.head (Walk.support_ne_nil c) := (Walk.head_support c).symm
      _ = c.support[0]'(by rw [z27]; omega) := List.head_eq_getElem_zero _
      _ = c.support.dropLast[0]'(by rw [z8]; omega) := (List.getElem_dropLast _).symm
      _ = e ⟨0, by omega⟩ := (z37 ⟨0, by omega⟩).symm
  have z12 : ∀ i : Fin (Fintype.card V), i.val + 1 = Fintype.card V →
      i + 1 = ⟨0, by omega⟩ := fun i h => by
    ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < Fintype.card V), h]
  have z21 : ∀ (i : Fin (Fintype.card V)) (hlt : i.val + 1 < Fintype.card V),
      i + 1 = ⟨i.val + 1, hlt⟩ := fun i hlt => by
    ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < Fintype.card V),
      Nat.mod_eq_of_lt hlt]
  have z4 : ∀ i : Fin (Fintype.card V), G.Adj (e i) (e (i + 1)) := by
    intro i
    have z79 : i.val < c.length := by rw [hcard]; exact i.isLt
    have z25 := c.adj_getVert_succ z79
    rw [z0 i.val i.isLt] at z25
    by_cases z1 : i.val + 1 = Fintype.card V
    · have z13 := z12 i z1
      have z77 : c.getVert (i.val + 1) = e (i + 1) := by
        rw [z1, z13]; exact z16
      rwa [z77] at z25
    · have z6 : i.val + 1 < Fintype.card V := by omega
      have z13 := z21 i z6
      have z77 : c.getVert (i.val + 1) = e (i + 1) := by
        rw [z13]; exact z0 (i.val + 1) z6
      rwa [z77] at z25
  have z74 : ∀ x y : V, s(x, y) ∈ c.edges ↔
      ∃ i : Fin (Fintype.card V), s(x, y) = s(e i, e (i + 1)) := by
    intro x y
    rw [Walk.mk_mem_edges_iff_exists]
    constructor
    · rintro ⟨i, hi, hs⟩
      have z55 : i < Fintype.card V := hcard ▸ hi
      refine ⟨⟨i, z55⟩, ?_⟩
      rw [← hs, z0 i z55]
      by_cases z1 : i + 1 = Fintype.card V
      · have z13 := z12 ⟨i, z55⟩ z1
        rw [z1, z13, z16]
      · have z6 : i + 1 < Fintype.card V := by omega
        have z13 := z21 ⟨i, z55⟩ z6
        rw [z13, z0 (i + 1) z6]
    · rintro ⟨i, hs⟩
      refine ⟨i.val, by rw [hcard]; exact i.isLt, ?_⟩
      rw [hs, z0 i.val i.isLt]
      by_cases z1 : i.val + 1 = Fintype.card V
      · have z13 := z12 i z1
        rw [z1, z13, z16]
      · have z6 : i.val + 1 < Fintype.card V := by omega
        have z13 := z21 i z6
        rw [z13, z0 (i.val + 1) z6]
  exact ⟨z82, e, z4, z74⟩
/-- With the starting edge fixed, a path has odd rotation degree exactly
when its endpoint is adjacent to its start. The endpoints of the starting
edge never occur as the terminal vertex. -/
private lemma q9 (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : ∀ i : Fin n, G.Adj i (i + 1))
    (z22 : ∀ z : Fin n, z ≠ 0 → z ≠ 1 → G.degree z % 2 = 1) :
    ∃ (p : Fin n → Fin n), Function.Injective p ∧
      p ⟨0, by omega⟩ = 0 ∧ p ⟨1, by omega⟩ = 1 ∧
      (∀ i : ℕ, (hi : i + 1 < n) → G.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)) ∧
      G.Adj (p ⟨n - 1, by omega⟩) 0 ∧
      ∃ i : ℕ, ∃ (hi : i < n), p ⟨i, hi⟩ ≠ ⟨i, hi⟩ := by
  classical
  let IsGood (P : Fin n → Fin n) : Prop :=
    Function.Injective P ∧
    P ⟨0, by omega⟩ = 0 ∧
    P ⟨1, by omega⟩ = 1 ∧
    (∀ i : ℕ, (hi : i + 1 < n) → G.Adj (P ⟨i, by omega⟩) (P ⟨i + 1, hi⟩))
  let LVert := { P : Fin n → Fin n // IsGood P }
  let LAdj : LVert → LVert → Prop := fun P Q =>
    ∃ k : ℕ, ∃ hk : k + 2 < n, 1 ≤ k ∧
      G.Adj (P.1 ⟨n - 1, by omega⟩) (P.1 ⟨k, by omega⟩) ∧
      Q.1 = rotFin P.1 k hk
  have z58 : ∀ P Q, LAdj P Q → LAdj Q P := by
    rintro ⟨P, hP⟩ ⟨Q, hQ⟩ ⟨k, hk, z29, z4, z14⟩
    dsimp only at z4 z14
    refine ⟨k, hk, z29, ?_, ?_⟩
    · have z88 : Q ⟨n - 1, by omega⟩ = P ⟨k + 1, by omega⟩ := by
        rw [z14]
        dsimp only [rotFin]
        have z9 : (⟨q1 n k (n - 1), q2 hk (by omega : n - 1 < n)⟩ : Fin n) =
            ⟨k + 1, by omega⟩ := by
          ext; simp only [q1, show ¬ (n - 1 ≤ k) by omega, ↓reduceIte]; omega
        rw [z9]
      have z97 : Q ⟨k, by omega⟩ = P ⟨k, by omega⟩ := by
        rw [z14]
        dsimp only [rotFin]
        have z9 : (⟨q1 n k k, q2 hk (by omega : k < n)⟩ : Fin n) =
            ⟨k, by omega⟩ := by
          ext; simp only [q1, le_refl, ↓reduceIte]
        rw [z9]
      change G.Adj (Q ⟨n - 1, by omega⟩) (Q ⟨k, by omega⟩)
      rw [z88, z97]
      exact (hP.2.2.2 k (by omega)).symm
    · exact (q5 P k hk).symm.trans (congrArg (fun f => rotFin f k hk) z14.symm)
  have z35 : ∀ P, ¬ LAdj P P := by
    rintro ⟨P, hP⟩ ⟨k, hk, _, _, z53⟩
    dsimp only at z53
    have hv := congrArg (fun f => f ⟨k + 1, by omega⟩) z53
    have z9 : (⟨q1 n k (k + 1), q2 hk (by omega : k + 1 < n)⟩ : Fin n) =
        ⟨n - 1, by omega⟩ := by
      ext; simp only [q1, show ¬ (k + 1 ≤ k) by omega, ↓reduceIte]; omega
    have z106 : rotFin P k hk ⟨k + 1, by omega⟩ = P ⟨n - 1, by omega⟩ := by
      dsimp only [rotFin]; rw [z9]
    rw [z106] at hv
    have z18 := congrArg Fin.val (hP.1 hv)
    simp at z18
    omega
  let L : SimpleGraph LVert := ⟨LAdj, ⟨fun _ _ => z58 _ _⟩, ⟨z35⟩⟩
  have z41 : ∀ (P : LVert) (k : ℕ) (hk : k + 2 < n), 1 ≤ k →
      G.Adj (P.1 ⟨n - 1, by omega⟩) (P.1 ⟨k, by omega⟩) →
      IsGood (rotFin P.1 k hk) := by
    intro ⟨P, hP⟩ k hk z29 z4
    dsimp only at z4
    refine ⟨q6 hP.1 hk, ?_, ?_, ?_⟩
    · dsimp only [rotFin]
      have z9 : (⟨q1 n k 0, q2 hk (by omega : 0 < n)⟩ : Fin n) = ⟨0, by omega⟩ := by
        ext; simp [q1]
      rw [z9]; exact hP.2.1
    · dsimp only [rotFin]
      have z9 : (⟨q1 n k 1, q2 hk (by omega : 1 < n)⟩ : Fin n) = ⟨1, by omega⟩ := by
        ext; simp [q1, z29]
      rw [z9]; exact hP.2.2.1
    · intro i hi
      dsimp only [rotFin]
      by_cases hik : i + 1 ≤ k
      · have z10 : (⟨q1 n k i, q2 hk (by omega : i < n)⟩ : Fin n) = ⟨i, by omega⟩ := by
          ext; simp [q1, show i ≤ k by omega]
        have z11 : (⟨q1 n k (i + 1), q2 hk hi⟩ : Fin n) = ⟨i + 1, hi⟩ := by
          ext; simp [q1, hik]
        rw [z10, z11]
        exact hP.2.2.2 i hi
      · by_cases hik0 : i ≤ k
        · have z111 : i = k := by omega
          subst i
          have z10 : (⟨q1 n k k, q2 hk (by omega : k < n)⟩ : Fin n) = ⟨k, by omega⟩ := by
            ext; simp [q1]
          have z11 : (⟨q1 n k (k + 1), q2 hk hi⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
            ext; simp only [q1, show ¬ (k + 1 ≤ k) by omega, ↓reduceIte]; omega
          rw [z10, z11]
          exact z4.symm
        · have z10 : (⟨q1 n k i, q2 hk (by omega : i < n)⟩ : Fin n) =
              ⟨n + k - i, by omega⟩ := by
            ext; simp [q1, hik0]
          have z11 : (⟨q1 n k (i + 1), q2 hk hi⟩ : Fin n) =
              ⟨n + k - (i + 1), by omega⟩ := by
            ext; simp [q1, hik]
          rw [z10, z11]
          have z92 : n + k - (i + 1) + 1 < n := by omega
          have z71 := (hP.2.2.2 (n + k - (i + 1)) z92).symm
          convert z71 using 2 <;> ext <;> dsimp <;> omega
  have z43 : IsGood (fun i : Fin n => i) := by
    refine ⟨Function.injective_id, rfl, by ext; simp [Nat.mod_eq_of_lt (by omega : 1 < n)], ?_⟩
    intro i hi
    have z93 : (⟨i, by omega⟩ : Fin n) + 1 = ⟨i + 1, hi⟩ := by
      ext
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hi]
    exact z93 ▸ hc ⟨i, by omega⟩
  let P0 : LVert := ⟨fun i : Fin n => i, z43⟩
  have z63 : ∀ P : LVert, L.degree P =
      (Finset.univ.filter fun k : Fin n =>
        1 ≤ k.val ∧ k.val < n - 2 ∧ G.Adj (P.1 ⟨n - 1, by omega⟩) (P.1 k)).card := by
    intro P
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
    have z103 :
        (Finset.univ.filter fun k : Fin n =>
          1 ≤ k.val ∧ k.val < n - 2 ∧ G.Adj (P.1 ⟨n - 1, by omega⟩) (P.1 k)).card =
        (L.neighborSet P).toFinset.card := by
      have z42 : ∀ (a b : Fin n), 1 ≤ a.val → ∀ (hlt : a.val < b.val) (z28 : b.val + 2 < n),
          rotFin P.1 a.val (lt_trans (Nat.add_lt_add_right hlt 2) z28) ≠
            rotFin P.1 b.val z28 := by
        intro a b _ hlt z28 z2
        have z95 : a.val + 2 < n := lt_trans (Nat.add_lt_add_right hlt 2) z28
        have hv := congrArg (fun f => f ⟨a.val + 1, by omega⟩) z2
        have z10 : (⟨q1 n a.val (a.val + 1), q2 z95
            (by omega : a.val + 1 < n)⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
          ext; simp only [q1, show ¬ (a.val + 1 ≤ a.val) by omega, ↓reduceIte]; omega
        have z11 : (⟨q1 n b.val (a.val + 1), q2 z28
            (by omega : a.val + 1 < n)⟩ : Fin n) = ⟨a.val + 1, by omega⟩ := by
          ext; simp only [q1, show a.val + 1 ≤ b.val by omega, ↓reduceIte]
        have h1 : rotFin P.1 a.val z95 ⟨a.val + 1, by omega⟩ = P.1 ⟨n - 1, by omega⟩ := by
          dsimp only [rotFin]; rw [z10]
        have h2 : rotFin P.1 b.val z28 ⟨a.val + 1, by omega⟩ = P.1 ⟨a.val + 1, by omega⟩ := by
          dsimp only [rotFin]; rw [z11]
        rw [h1, h2] at hv
        have z18 := congrArg Fin.val (P.2.1 hv)
        simp at z18; omega
      refine Finset.card_bij
        (fun k hk =>
          have z39 := (mem_filter.mp hk).2
          have z96 : k.val + 2 < n := by omega
          ⟨rotFin P.1 k.val z96, z41 P k.val z96 z39.1 z39.2.2⟩)
        ?_ ?_ ?_
      · intro k hk
        have z39 := (mem_filter.mp hk).2
        rw [Set.mem_toFinset, mem_neighborSet]
        exact ⟨k.val, by omega, z39.1, z39.2.2, rfl⟩
      · intro k₁ z116 k₂ z117 z2
        have z65 := (mem_filter.mp z116).2
        have z66 := (mem_filter.mp z117).2
        have z76 : rotFin P.1 k₁.val (by omega) = rotFin P.1 k₂.val (by omega) :=
          congrArg Subtype.val z2
        rcases lt_trichotomy k₁.val k₂.val with hlt | z100 | z109
        · exact absurd z76 (z42 k₁ k₂ z65.1 hlt (by omega))
        · exact Fin.ext z100
        · exact absurd z76.symm (z42 k₂ k₁ z66.1 z109 (by omega))
      · rintro ⟨Q, hQ⟩ z17
        rw [Set.mem_toFinset, mem_neighborSet] at z17
        rcases z17 with ⟨k, hk, z29, z4, z14⟩
        refine ⟨⟨k, by omega⟩, mem_filter.mpr ⟨mem_univ _, z29, by simp; omega, z4⟩, ?_⟩
        exact Subtype.ext z14.symm
    exact z103.symm.trans (by simp)
  have z23 : ∀ P : LVert,
      (Odd (L.degree P) ↔ G.Adj (P.1 ⟨n - 1, by omega⟩) 0) := by
    intro P
    rw [z63 P]
    set z := P.1 ⟨n - 1, by omega⟩
    have z118 : G.degree z % 2 = 1 := by
      apply z22
      · intro h
        have z2 := P.2.1 (h.trans P.2.2.1.symm)
        have hv := congrArg Fin.val z2
        dsimp at hv
        omega
      · intro h
        have z2 := P.2.1 (h.trans P.2.2.2.1.symm)
        have hv := congrArg Fin.val z2
        dsimp at hv
        omega
    have z69 : Function.Bijective P.1 := (Fintype.bijective_iff_injective_and_card _).mpr ⟨P.2.1, rfl⟩
    let S_idx : Finset (Fin n) := (Finset.univ.filter fun i : Fin n => G.Adj z (P.1 i))
    have z60 : S_idx.card = G.degree z := by
      have : S_idx.card = (G.neighborFinset z).card := by
        refine Finset.card_bij (fun i _ => P.1 i) ?_ ?_ ?_
        · intro i hi; rw [mem_neighborFinset]; exact (mem_filter.mp hi).2
        · intro i₁ _ i₂ _ h; exact P.2.1 h
        · intro w hw
          rw [mem_neighborFinset] at hw
          obtain ⟨i, rfl⟩ := z69.2 w
          exact ⟨i, mem_filter.mpr ⟨mem_univ _, hw⟩, rfl⟩
      exact this
    let z24 : Fin n := ⟨n - 2, by omega⟩
    have z48 : z24 ∈ S_idx := by
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have z68 : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
        ext; simp; omega
      have z44 := (P.2.2.2.2 (n - 2) (by omega)).symm
      rwa [z68] at z44
    have z36 : ∀ i ∈ S_idx, i = z24 ∨ i = ⟨0, by omega⟩ ∨ (1 ≤ i.val ∧ i.val < n - 2) := by
      intro i hi
      by_cases h1 : i = z24
      · left; exact h1
      · by_cases h0 : i = ⟨0, by omega⟩
        · right; left; exact h0
        · right; right
          have z47 : i ≠ ⟨n - 1, by omega⟩ := by
            intro z2
            exact G.loopless.irrefl z (by simpa [z, z2] using (mem_filter.mp hi).2)
          have z119 : i.val ≠ 0 := fun h => h0 (Fin.ext h)
          have z121 : i.val ≠ n - 2 := fun h => h1 (Fin.ext h)
          have z120 : i.val ≠ n - 1 := fun h => z47 (Fin.ext h)
          omega
    let K_idx : Finset (Fin n) := Finset.univ.filter fun i : Fin n =>
      1 ≤ i.val ∧ i.val < n - 2 ∧ G.Adj z (P.1 i)
    change Odd K_idx.card ↔ G.Adj z 0
    have z20 : (S_idx.erase z24).card = G.degree z - 1 := by
      rw [Finset.card_erase_of_mem z48, z60]
    by_cases hadj0 : G.Adj z 0
    · have z34 : (⟨0, by omega⟩ : Fin n) ∈ S_idx.erase z24 := by
        rw [mem_erase, mem_filter]
        refine ⟨?_, mem_univ _, by rw [P.2.2.1]; exact hadj0⟩
        intro z2
        have z18 := congrArg Fin.val z2
        dsimp only [z24] at z18
        omega
      have z7 : K_idx = (S_idx.erase z24).erase ⟨0, by omega⟩ := by
        ext i
        simp only [K_idx, S_idx, mem_filter, mem_erase, mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2, z15⟩
          refine ⟨fun h => by have hv : i.val = 0 := congrArg Fin.val h; omega,
            fun h => by have hv : i.val = n - 2 := congrArg Fin.val h; omega, z15⟩
        · rintro ⟨h0, h2, z15⟩
          have z78 : i ∈ S_idx := mem_filter.mpr ⟨mem_univ _, z15⟩
          rcases z36 i z78 with rfl | rfl | hk
          · exact absurd rfl h2
          · exact absurd rfl h0
          · exact ⟨hk.1, hk.2, z15⟩
      rw [z7, Finset.card_erase_of_mem z34, z20]
      have z51 := Finset.card_pos.mpr ⟨_, z34⟩
      rw [z20] at z51
      simp only [hadj0, iff_true, Nat.odd_iff]
      omega
    · have z7 : K_idx = S_idx.erase z24 := by
        ext i
        simp only [K_idx, S_idx, mem_filter, mem_erase, mem_univ, true_and]
        constructor
        · rintro ⟨_, h2, z15⟩
          exact ⟨fun h => by have hv : i.val = n - 2 := congrArg Fin.val h; omega, z15⟩
        · rintro ⟨h2, z15⟩
          have z78 : i ∈ S_idx := mem_filter.mpr ⟨mem_univ _, z15⟩
          rcases z36 i z78 with rfl | rfl | hk
          · exact absurd rfl h2
          · exfalso
            apply hadj0
            rwa [P.2.2.1] at z15
          · exact ⟨hk.1, hk.2, z15⟩
      rw [z7, z20]
      simp only [hadj0, iff_false, Nat.odd_iff]
      omega
  have z59 : Odd (L.degree P0) := by
    rw [z23 P0]
    change G.Adj ⟨n - 1, by omega⟩ 0
    have z107 : (⟨n - 1, by omega⟩ : Fin n) + 1 = 0 := by
      ext
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n)]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
    exact z107 ▸ hc ⟨n - 1, by omega⟩
  obtain ⟨P1, hP1_ne, hP1_odd⟩ := L.exists_ne_odd_degree_of_exists_odd_degree P0 z59
  have z30 : G.Adj (P1.1 ⟨n - 1, by omega⟩) 0 := (z23 P1).mp hP1_odd
  have z31 : P1.1 ≠ fun i : Fin n => i := by
    intro z2
    exact hP1_ne (Subtype.ext z2)
  have z89 : ∃ i : Fin n, P1.1 i ≠ i := by
    by_contra h
    push Not at h
    exact z31 (funext h)
  rcases z89 with ⟨i_diff, hi_diff⟩
  exact ⟨P1.1, P1.2.1, P1.2.2.1, P1.2.2.2.1, P1.2.2.2.2, z30,
    i_diff.val, i_diff.isLt, hi_diff⟩

private lemma q10 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (c : G.Walk v v)
    (hc : OMA.S_opg_uniquely_hamiltonian_graphs.IsHamiltonCycle G c)
    (edge : Sym2 V) (onCycle : edge ∈ c.edges)
    (exceptional : ∀ u, G.degree u % 2 ≠ 1 → u ∈ edge) :
    ∃ (w : V) (c' : G.Walk w w), OMA.S_opg_uniquely_hamiltonian_graphs.IsHamiltonCycle G c' ∧
      c'.edges.toFinset ≠ c.edges.toFinset := by
  have : Nonempty V := ⟨v⟩
  obtain ⟨z82, e₀, hadj₀, hedges₀⟩ := q8 G v c hc
  let n := Fintype.card V
  have hn : 3 ≤ n := z82
  have z52 : ∀ f ∈ c.edges, ∃ i : Fin n, f = s(e₀ i, e₀ (i + 1)) := by
    intro f
    induction f using Sym2.inductionOn with
    | _ x y => exact (hedges₀ x y).mp
  obtain ⟨i₀, hedge⟩ := z52 edge onCycle
  let z5 : Fin n ≃ Fin n :=
    ⟨fun i => i + i₀, fun i => i - i₀, fun i => add_sub_cancel_right i i₀, fun i => sub_add_cancel i i₀⟩
  let e : Fin n ≃ V := z5.trans e₀
  have z75 : edge = s(e 0, e 1) := by
    simpa [e, z5, add_comm] using hedge
  have z73 : ∀ i : Fin n, G.Adj (e i) (e (i + 1)) := by
    intro i
    dsimp only [e, Equiv.trans_apply, z5, Equiv.coe_fn_mk]
    have z98 : i + 1 + i₀ = (i + i₀) + 1 := by abel
    rw [z98]
    exact hadj₀ (i + i₀)
  have z45 : ∀ x y : V, s(x, y) ∈ c.edges ↔ ∃ i : Fin n, s(x, y) = s(e i, e (i + 1)) := by
    intro x y
    rw [hedges₀ x y]
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨j - i₀, ?_⟩
      dsimp only [e, Equiv.trans_apply, z5, Equiv.coe_fn_mk]
      have h1 : j - i₀ + i₀ = j := sub_add_cancel j i₀
      have h2 : j - i₀ + 1 + i₀ = j + 1 := by abel
      rw [h1, h2, hj]
    · rintro ⟨i, hi⟩
      refine ⟨i + i₀, ?_⟩
      dsimp only [e, Equiv.trans_apply, z5, Equiv.coe_fn_mk] at hi
      have h2 : i + 1 + i₀ = i + i₀ + 1 := by abel
      rwa [h2] at hi
  let G' : SimpleGraph (Fin n) := SimpleGraph.comap e G
  let ge : G' ≃g G := ⟨e, Iff.rfl⟩
  have z22 (z : Fin n) (hz0 : z ≠ 0) (hz1 : z ≠ 1) : G'.degree z % 2 = 1 := by
    have z64 : G.degree (e z) = G'.degree z := ge.degree_eq z
    by_contra h
    have hz := exceptional (e z) (by rwa [z64])
    rw [z75, Sym2.mem_iff] at hz
    exact hz.elim (fun h0 => hz0 (e.injective h0)) (fun h1 => hz1 (e.injective h1))
  obtain ⟨p, hp_inj, hp0, hp1, hp_adj, hp_last, i_diff, hi_diff_lt, hi_diff⟩ :=
    q9 n hn G' z73 z22
  let l : List V := List.ofFn fun i : Fin n => e (p i)
  have z3 : l ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [l] at this
    omega
  have z19 : l.length = n := by simp [l]
  have z46 : l.Nodup := by
    rw [List.nodup_ofFn]
    exact e.injective.comp hp_inj
  have z80 : ∀ i : ℕ, (hi : i + 1 < l.length) → G.Adj l[i] l[i + 1] := by
    intro i hi
    rw [z19] at hi
    simp only [l, List.getElem_ofFn]
    exact hp_adj i hi
  obtain ⟨q, hq_sup, hq_len, hq_edges⟩ := q7 G l z3 z80
  have z54 : l.head z3 = e ⟨0, by omega⟩ := by
    rw [List.head_eq_getElem_zero]
    simp only [l, List.getElem_ofFn, hp0]
    rfl
  have z1 : l.getLast z3 = e (p ⟨n - 1, by omega⟩) := by
    rw [List.getLast_eq_getElem]
    simp only [l, z19, List.getElem_ofFn]
  have z32 : G.Adj (l.head z3) (l.getLast z3) := by
    rw [z54, z1]
    exact hp_last.symm
  let c' : G.Walk (l.head z3) (l.head z3) := Walk.cons z32 q.reverse
  have z26 : s(l.head z3, l.getLast z3) ∉ q.reverse.edges := by
    rw [Walk.edges_reverse, List.mem_reverse, hq_edges]
    rintro ⟨i, hi, z2⟩
    rw [z19] at hi
    simp only [l, List.getElem_ofFn] at z2
    rw [z54, z1] at z2
    rw [Sym2.eq_iff] at z2
    rcases z2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have z49 : p ⟨0, by omega⟩ = p ⟨i, by omega⟩ := hp0.symm ▸ e.injective h1
      have z85 := congrArg Fin.val (hp_inj z49)
      simp only at z85
      have z86 := congrArg Fin.val (hp_inj (e.injective h2))
      simp only at z86
      omega
    · have z49 : p ⟨0, by omega⟩ = p ⟨i + 1, hi⟩ := hp0.symm ▸ e.injective h1
      have z85 := congrArg Fin.val (hp_inj z49)
      simp only at z85
      have z86 := congrArg Fin.val (hp_inj (e.injective h2))
      simp only at z86
      omega
  have z61 : c'.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, z26⟩
    rw [Walk.isPath_def, Walk.support_reverse, hq_sup]
    exact List.nodup_reverse.mpr z46
  have z62 : ∀ w : V, w ∈ c'.support := by
    intro w
    simp only [c', Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse, hq_sup]
    right
    have z83 : Function.Bijective p := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hp_inj, rfl⟩
    obtain ⟨i, hi⟩ := (e.bijective.comp z83).2 w
    rw [← hi]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  refine ⟨l.head z3, c', ⟨z61, z62⟩, ?_⟩
  intro z101
  have z38 : ∀ i : ℕ, (hi : i + 1 < n) →
      ∃ j : Fin n, s(e (p ⟨i, by omega⟩), e (p ⟨i + 1, hi⟩)) = s(e j, e (j + 1)) := by
    intro i hi
    have z17 : s(e (p ⟨i, by omega⟩), e (p ⟨i + 1, hi⟩)) ∈ c'.edges.toFinset := by
      rw [List.mem_toFinset]
      simp only [c', Walk.edges_cons, List.mem_cons, Walk.edges_reverse, List.mem_reverse, hq_edges]
      right
      refine ⟨i, by rw [z19]; exact hi, ?_⟩
      simp [l]
    rw [z101, List.mem_toFinset] at z17
    exact (z45 _ _).mp z17
  have z50 : ∀ k : ℕ, (hk : k < n) → p ⟨k, hk⟩ = ⟨k, hk⟩ := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | z114
      · exact hp0
      · rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt z114)) with rfl | z29
        · exact hp1.trans (by ext; simp [Nat.mod_eq_of_lt hk])
        · have z90 : k - 1 < k := by omega
          have z91 : k - 2 < k := by omega
          have z104 := ih (k - 1) z90 (by omega)
          have z105 := ih (k - 2) z91 (by omega)
          obtain ⟨j, hj⟩ := z38 (k - 1) (by omega)
          rw [Sym2.eq_iff] at hj
          have z57 : p ⟨k, hk⟩ = p ⟨k - 1, by omega⟩ + 1 ∨
              p ⟨k - 1, by omega⟩ = p ⟨k, hk⟩ + 1 := by
            rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left
              have ha := e.injective h1
              have hb := e.injective h2
              have hc : (⟨k - 1 + 1, by omega⟩ : Fin n) = ⟨k, hk⟩ := by ext; simp; omega
              rw [hc] at hb
              rw [ha, hb]
            · right
              have ha := e.injective h1
              have hb := e.injective h2
              have hc : (⟨k - 1 + 1, by omega⟩ : Fin n) = ⟨k, hk⟩ := by ext; simp; omega
              rw [hc] at hb
              rw [ha, hb]
          rw [z104] at z57
          rcases z57 with z94 | z81
          · have z87 : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < n)
            rw [z94, Fin.ext_iff, Fin.val_add, z87]
            change (k - 1 + 1) % n = k
            rw [Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.mod_eq_of_lt hk]
          · exfalso
            have z115 : p ⟨k, hk⟩ = ⟨k - 2, by omega⟩ := by
              have h1 := congrArg (· - 1) z81
              have h2 : p ⟨k, hk⟩ = (⟨k - 1, by omega⟩ : Fin n) - 1 := by
                simpa using h1.symm
              rw [h2]
              ext
              have hv : ((⟨k - 1, by omega⟩ : Fin n) - 1).val = k - 2 := by
                rw [Fin.val_sub_one_of_ne_zero (by intro h; have := congrArg Fin.val h; simp at this; omega)]
                simp; omega
              exact hv
            have z2 := hp_inj (z115.trans z105.symm)
            have z18 := congrArg Fin.val z2
            simp at z18; omega
  exact hi_diff (z50 i_diff hi_diff_lt)

theorem OMA.solution : OMA.R_opg_uniquely_hamiltonian_graphs_R1.H1 := by
  intro V _ _ G _ v c hc z2 z1 z0
  exact q10 G v c hc z2 z1 z0

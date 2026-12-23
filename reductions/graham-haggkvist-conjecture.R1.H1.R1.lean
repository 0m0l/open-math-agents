import OMAReductions.R_graham_haggkvist_conjecture_R1

/-!
# Reduction of graham-haggkvist-conjecture.R1.H1: Häggkvist girth > diameter theorem

Reduces hypothesis `OMA.R_graham_haggkvist_conjecture_R1.H1` (connected bipartite `2m`-regular
graphs, `3 ≤ m`, non-star trees on `Fin (m + 1)`) by proving unconditionally:
1. Every cycle in a bipartite simple graph has length at least `4` (`bipartite_cycle_four_le_length`).
2. König/Hall 1-factorization of any `d`-regular bipartite relation (`one_factorization`), yielding
   a decomposition of any `d`-regular bipartite simple graph into `d` edge-disjoint perfect
   matchings realized as color-reversing involutions (`bipartite_regular_involutions`).
3. **Häggkvist's 1989 girth > diameter theorem** (`haggkvist_bipartite_girth_gt_diam`): whenever
   every cycle of `G` has length strictly greater than `T.dist x y` for all `x, y`, the edge set
   of `G` decomposes into edge-disjoint injective copies of `T`. This resolves all double stars
   (`diam(T) ≤ 3`) and all `m = 3` (`6`-regular bipartite graphs).
4. Tree diameter bound `T.dist x y ≤ m` (`tree_dist_le_m`).

Splits the remaining low-girth bipartite cases into:
- `H1`: `m = 4` (`T` a path of length `4` on `Fin 5`, and `G` containing a `4`-cycle).
- `H2`: `5 ≤ m` (`T` with `4 ≤ diam(T)`, and `G` containing a cycle of length `4 ≤ c.length ≤ T.dist x y`).
-/

namespace OMA.R_graham_haggkvist_conjecture_R1_H1_R1

open scoped BigOperators
open OMA.S_graham_haggkvist_conjecture
open OMA.R_graham_haggkvist_conjecture_R1

/-! ### Part 1: Bipartite cycle parity -/

private lemma fin2_ne_iff (a b : Fin 2) :
    a ≠ b ↔ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  fin_cases a <;> fin_cases b <;> decide

private lemma fin2_eq_one_of_ne_zero {a : Fin 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a <;> simp_all

private lemma fin2_eq_zero_of_ne_one {a : Fin 2} (h : a ≠ 1) : a = 0 := by
  fin_cases a <;> simp_all

private lemma coloring_parity_walk {V : Type} {G : SimpleGraph V}
    (col : G.Coloring (Fin 2)) {u v : V} (p : G.Walk u v) :
    col u = col v ↔ Even p.length := by
  induction p with
  | nil => simp
  | cons hadj p' ih =>
    rename_i u v w
    have hne : col u ≠ col v := col.valid hadj
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ← ih]
    generalize col u = a at hne ⊢
    generalize col v = b at hne ⊢
    generalize col w = c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private lemma bipartite_cycle_four_le_length {V : Type} {G : SimpleGraph V}
    (col : G.Coloring (Fin 2)) {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    4 ≤ c.length := by
  have h3 : 3 ≤ c.length := hc.isCircuit.three_le_length
  have heven : Even c.length := (coloring_parity_walk col c).mp rfl
  rcases heven with ⟨k, hk⟩
  omega

/-! ### Part 2: König/Hall 1-factorization of regular bipartite graphs -/

private lemma regular_bipartite_card_eq {A B : Type} [Fintype A] [Fintype B]
    (R : A → B → Prop) [DecidableRel R] {d : ℕ} (hd : 0 < d)
    (hA : ∀ a : A, (Finset.univ.filter fun b : B => R a b).card = d)
    (hB : ∀ b : B, (Finset.univ.filter fun a : A => R a b).card = d) :
    Fintype.card A = Fintype.card B := by
  have hsumA : ∑ a : A, (Finset.univ.filter fun b : B => R a b).card = Fintype.card A * d := by
    calc ∑ a : A, (Finset.univ.filter fun b : B => R a b).card
        = ∑ _a : A, d := Finset.sum_congr rfl (fun a _ => hA a)
      _ = Fintype.card A * d := by simp
  have hsumB : ∑ b : B, (Finset.univ.filter fun a : A => R a b).card = Fintype.card B * d := by
    calc ∑ b : B, (Finset.univ.filter fun a : A => R a b).card
        = ∑ _b : B, d := Finset.sum_congr rfl (fun b _ => hB b)
      _ = Fintype.card B * d := by simp
  have hswap : ∑ a : A, (Finset.univ.filter fun b : B => R a b).card =
      ∑ b : B, (Finset.univ.filter fun a : A => R a b).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hmul : Fintype.card A * d = Fintype.card B * d := by rw [← hsumA, hswap, hsumB]
  exact Nat.eq_of_mul_eq_mul_right hd hmul

private lemma exists_perfect_matching {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (R : A → B → Prop) [DecidableRel R] {d : ℕ} (hd : 0 < d)
    (hA : ∀ a : A, (Finset.univ.filter fun b : B => R a b).card = d)
    (hB : ∀ b : B, (Finset.univ.filter fun a : A => R a b).card = d) :
    ∃ f : A ≃ B, ∀ a : A, R a (f a) := by
  let t : A → Finset B := fun a => Finset.univ.filter fun b : B => R a b
  have hHall : ∀ s : Finset A, s.card ≤ (s.biUnion t).card := by
    intro s
    let U : Finset B := s.biUnion t
    have hlow : s.card * d = ∑ a ∈ s, (U.filter fun b => R a b).card := by
      have heq : ∀ a ∈ s, (U.filter fun b => R a b).card = d := by
        intro a ha
        have hsub : U.filter (fun b => R a b) = t a := by
          ext b
          simp only [Finset.mem_filter, t, Finset.mem_univ, true_and]
          constructor
          · exact And.right
          · intro hRab
            refine ⟨Finset.mem_biUnion.mpr ⟨a, ha, ?_⟩, hRab⟩
            simp [t, hRab]
        rw [hsub]
        exact hA a
      calc s.card * d
          = ∑ _a ∈ s, d := by simp
        _ = ∑ a ∈ s, (U.filter fun b => R a b).card :=
            Finset.sum_congr rfl (fun a ha => (heq a ha).symm)
    have hup : ∑ a ∈ s, (U.filter fun b => R a b).card ≤ U.card * d := by
      have hswap : ∑ a ∈ s, (U.filter fun b => R a b).card =
          ∑ b ∈ U, (s.filter fun a => R a b).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap]
      calc ∑ b ∈ U, (s.filter fun a => R a b).card
          ≤ ∑ b ∈ U, (Finset.univ.filter fun a : A => R a b).card := by
            refine Finset.sum_le_sum fun b _ => Finset.card_le_card ?_
            intro a ha
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2⟩
        _ = ∑ _b ∈ U, d := Finset.sum_congr rfl (fun b _ => hB b)
        _ = U.card * d := by simp
    exact Nat.le_of_mul_le_mul_right (hlow.le.trans hup) hd
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  have hcard : Fintype.card A = Fintype.card B := regular_bipartite_card_eq R hd hA hB
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard⟩
  refine ⟨Equiv.ofBijective f hfbij, fun a => ?_⟩
  exact (Finset.mem_filter.mp (hfmem a)).2

private lemma one_factorization {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] :
    ∀ (d : ℕ) (R : A → B → Prop) [DecidableRel R],
      (∀ a : A, (Finset.univ.filter fun b : B => R a b).card = d) →
      (∀ b : B, (Finset.univ.filter fun a : A => R a b).card = d) →
      ∃ σ : Fin d → (A ≃ B),
        (∀ i a, R a (σ i a)) ∧
        (∀ i j a, σ i a = σ j a → i = j) ∧
        (∀ a b, R a b → ∃ i, σ i a = b) := by
  intro d
  induction d with
  | zero =>
    intro R _ hA _
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    intro a b hRab
    have hmem : b ∈ Finset.univ.filter (fun b' : B => R a b') := by simp [hRab]
    have hpos : 0 < (Finset.univ.filter fun b' : B => R a b').card := Finset.card_pos.mpr ⟨b, hmem⟩
    have hz := hA a
    omega
  | succ d ih =>
    intro R _ hA hB
    obtain ⟨f, hfR⟩ := exists_perfect_matching R (Nat.succ_pos d) hA hB
    let R' : A → B → Prop := fun a b => R a b ∧ b ≠ f a
    have hA' : ∀ a : A, (Finset.univ.filter fun b : B => R' a b).card = d := by
      intro a
      have hset : (Finset.univ.filter fun b : B => R' a b) =
          (Finset.univ.filter fun b : B => R a b).erase (f a) := by
        ext b
        simp [R', and_comm]
      rw [hset, Finset.card_erase_of_mem (by simp [hfR a]), hA a]
      omega
    have hB' : ∀ b : B, (Finset.univ.filter fun a : A => R' a b).card = d := by
      intro b
      have hset : (Finset.univ.filter fun a : A => R' a b) =
          (Finset.univ.filter fun a : A => R a b).erase (f.symm b) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, R']
        constructor
        · rintro ⟨hRab, hne⟩
          refine ⟨fun heq => hne ?_, hRab⟩
          rw [heq, Equiv.apply_symm_apply]
        · rintro ⟨hne, hRab⟩
          refine ⟨hRab, fun heq => hne ?_⟩
          have := congrArg f.symm heq
          simpa using this.symm
      have hmem : f.symm b ∈ Finset.univ.filter (fun a : A => R a b) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa using hfR (f.symm b)
      rw [hset, Finset.card_erase_of_mem hmem, hB b]
      omega
    obtain ⟨σ', hσ'R, hσ'inj, hσ'cov⟩ := ih R' hA' hB'
    refine ⟨Fin.cons f σ', ?_, ?_, ?_⟩
    · intro i a
      cases i using Fin.cases with
      | zero => simpa using hfR a
      | succ j => simpa using (hσ'R j a).1
    · intro i j a hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j' =>
          simp only [Fin.cons_zero, Fin.cons_succ] at hij
          exact absurd hij.symm (hσ'R j' a).2
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ] at hij
          exact absurd hij (hσ'R i' a).2
        | succ j' =>
          simp only [Fin.cons_succ] at hij
          exact congrArg Fin.succ (hσ'inj i' j' a hij)
    · intro a b hRab
      by_cases hbeq : b = f a
      · exact ⟨0, by simp [hbeq]⟩
      · obtain ⟨j, hj⟩ := hσ'cov a b ⟨hRab, hbeq⟩
        exact ⟨j.succ, by simpa using hj⟩

private lemma bipartite_regular_involutions {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (col : G.Coloring (Fin 2)) (d : ℕ)
    (hreg : ∀ v : V, (G.neighborSet v).ncard = d) :
    ∃ inv : Fin d → (V ≃ V),
      (∀ k v, inv k (inv k v) = v) ∧
      (∀ k v, G.Adj v (inv k v)) ∧
      (∀ k v, col (inv k v) ≠ col v) ∧
      (∀ k₁ k₂ v, inv k₁ v = inv k₂ v → k₁ = k₂) ∧
      (∀ u v, G.Adj u v → ∃ k, inv k u = v) := by
  classical
  let A := {v : V // col v = 0}
  let B := {v : V // col v = 1}
  let R : A → B → Prop := fun a b => G.Adj a.1 b.1
  have hA : ∀ a : A, (Finset.univ.filter fun b : B => R a b).card = d := by
    intro a
    have himg : Subtype.val '' ((Finset.univ.filter fun b : B => R a b) : Set B) =
        G.neighborSet a.1 := by
      ext w
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborSet, Subtype.exists]
      constructor
      · rintro ⟨w', _, haw, rfl⟩; exact haw
      · intro haw
        have hw1 : col w = 1 := by
          have hne : col a.1 ≠ col w := col.valid haw
          rw [a.2] at hne
          exact fin2_eq_one_of_ne_zero (Ne.symm hne)
        exact ⟨w, hw1, haw, rfl⟩
    have hcard : (Finset.univ.filter fun b : B => R a b).card = (G.neighborSet a.1).ncard := by
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
    rw [hcard, hreg a.1]
  have hB : ∀ b : B, (Finset.univ.filter fun a : A => R a b).card = d := by
    intro b
    have himg : Subtype.val '' ((Finset.univ.filter fun a : A => R a b) : Set A) =
        G.neighborSet b.1 := by
      ext w
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborSet, Subtype.exists]
      constructor
      · rintro ⟨w', _, hwb, rfl⟩; exact hwb.symm
      · intro hbw
        have hw0 : col w = 0 := by
          have hne : col b.1 ≠ col w := col.valid hbw
          rw [b.2] at hne
          exact fin2_eq_zero_of_ne_one (Ne.symm hne)
        exact ⟨w, hw0, hbw.symm, rfl⟩
    have hcard : (Finset.univ.filter fun a : A => R a b).card = (G.neighborSet b.1).ncard := by
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
    rw [hcard, hreg b.1]
  obtain ⟨τ, hτR, hτinj, hτcov⟩ := one_factorization d R hA hB
  let f : Fin d → V → V := fun k v =>
    if h0 : col v = 0 then (τ k ⟨v, h0⟩).1
    else ((τ k).symm ⟨v, fin2_eq_one_of_ne_zero h0⟩).1
  have hfinv : ∀ k v, f k (f k v) = v := by
    intro k v
    by_cases h0 : col v = 0
    · have h1 : col (τ k ⟨v, h0⟩).1 = 1 := (τ k ⟨v, h0⟩).2
      have hne0 : col (τ k ⟨v, h0⟩).1 ≠ 0 := by rw [h1]; decide
      simp [f, h0, hne0]
    · have h1 : col v = 1 := fin2_eq_one_of_ne_zero h0
      have h0' : col ((τ k).symm ⟨v, h1⟩).1 = 0 := ((τ k).symm ⟨v, h1⟩).2
      simp [f, h0, h0']
  let inv : Fin d → (V ≃ V) := fun k =>
    { toFun := f k
      invFun := f k
      left_inv := hfinv k
      right_inv := hfinv k }
  refine ⟨inv, hfinv, ?_, ?_, ?_, ?_⟩
  · intro k v
    by_cases h0 : col v = 0
    · change G.Adj v (f k v)
      simp only [f, h0, dif_pos]
      exact hτR k ⟨v, h0⟩
    · change G.Adj v (f k v)
      simp only [f, h0, dif_neg, not_false_eq_true]
      have h := hτR k ((τ k).symm ⟨v, fin2_eq_one_of_ne_zero h0⟩)
      have h' : G.Adj ((τ k).symm ⟨v, fin2_eq_one_of_ne_zero h0⟩).1 v := by simpa [R] using h
      exact h'.symm
  · intro k v
    by_cases h0 : col v = 0
    · change col (f k v) ≠ col v
      simp only [f, h0, dif_pos]
      rw [(τ k ⟨v, h0⟩).2]; decide
    · change col (f k v) ≠ col v
      simp only [f, h0, dif_neg, not_false_eq_true]
      rw [((τ k).symm ⟨v, fin2_eq_one_of_ne_zero h0⟩).2, fin2_eq_one_of_ne_zero h0]; decide
  · intro k₁ k₂ v heq
    by_cases h0 : col v = 0
    · change f k₁ v = f k₂ v at heq
      simp only [f, h0, dif_pos] at heq
      have heq' : τ k₁ ⟨v, h0⟩ = τ k₂ ⟨v, h0⟩ := Subtype.ext heq
      exact hτinj k₁ k₂ ⟨v, h0⟩ heq'
    · have h1 : col v = 1 := fin2_eq_one_of_ne_zero h0
      change f k₁ v = f k₂ v at heq
      simp only [f, h0, dif_neg, not_false_eq_true] at heq
      set a := (τ k₁).symm ⟨v, h1⟩
      have ha2 : (τ k₂).symm ⟨v, h1⟩ = a := Subtype.ext heq.symm
      have hval1 : τ k₁ a = ⟨v, h1⟩ := Equiv.apply_symm_apply _ _
      have hval2 : τ k₂ a = ⟨v, h1⟩ := by rw [← ha2, Equiv.apply_symm_apply]
      exact hτinj k₁ k₂ a (hval1.trans hval2.symm)
  · intro u v huv
    by_cases h0 : col u = 0
    · have hv1 : col v = 1 := by
        have hne : col u ≠ col v := col.valid huv
        rw [h0] at hne
        exact fin2_eq_one_of_ne_zero (Ne.symm hne)
      obtain ⟨k, hk⟩ := hτcov ⟨u, h0⟩ ⟨v, hv1⟩ huv
      refine ⟨k, ?_⟩
      change f k u = v
      simp only [f, h0, dif_pos, hk]
    · have hu1 : col u = 1 := fin2_eq_one_of_ne_zero h0
      have hv0 : col v = 0 := by
        have hne : col u ≠ col v := col.valid huv
        rw [hu1] at hne
        exact fin2_eq_zero_of_ne_one (Ne.symm hne)
      obtain ⟨k, hk⟩ := hτcov ⟨v, hv0⟩ ⟨u, hu1⟩ huv.symm
      refine ⟨k, ?_⟩
      change f k u = v
      simp only [f, h0, dif_neg, not_false_eq_true]
      have hsymm : (τ k).symm ⟨u, hu1⟩ = ⟨v, hv0⟩ := by
        rw [← hk, Equiv.symm_apply_apply]
      simpa using congrArg Subtype.val hsymm

/-! ### Part 3: Tree edge-coloring involution walk action -/

private def walkAct {m : ℕ} {T : SimpleGraph (Fin (m + 1))} {V : Type}
    (edgeColor : ∀ {x y : Fin (m + 1)}, T.Adj x y → Fin m)
    (σ : Fin m → (V ≃ V)) :
    ∀ {x y : Fin (m + 1)}, T.Walk x y → V → V
  | _, _, .nil, v => v
  | _, _, .cons h p, v => walkAct edgeColor σ p (σ (edgeColor h) v)

private lemma walkAct_append {m : ℕ} {T : SimpleGraph (Fin (m + 1))} {V : Type}
    (edgeColor : ∀ {x y : Fin (m + 1)}, T.Adj x y → Fin m)
    (σ : Fin m → (V ≃ V)) {x y z : Fin (m + 1)}
    (p : T.Walk x y) (q : T.Walk y z) (v : V) :
    walkAct edgeColor σ (p.append q) v = walkAct edgeColor σ q (walkAct edgeColor σ p v) := by
  induction p generalizing v with
  | nil => rfl
  | cons h p' ih => simp [walkAct, ih]

private lemma walkAct_reverse {m : ℕ} {T : SimpleGraph (Fin (m + 1))} {V : Type}
    (edgeColor : ∀ {x y : Fin (m + 1)}, T.Adj x y → Fin m)
    (hsymm : ∀ {x y : Fin (m + 1)} (h : T.Adj x y), edgeColor h.symm = edgeColor h)
    (σ : Fin m → (V ≃ V))
    (hinv : ∀ c v, σ c (σ c v) = v)
    {x y : Fin (m + 1)} (p : T.Walk x y) (v : V) :
    walkAct edgeColor σ p.reverse (walkAct edgeColor σ p v) = v := by
  induction p generalizing v with
  | nil => rfl
  | cons h p' ih =>
    rw [SimpleGraph.Walk.reverse_cons, walkAct_append]
    simp only [walkAct]
    rw [ih, hsymm h, hinv]

private lemma walkAct_bijective {m : ℕ} {T : SimpleGraph (Fin (m + 1))} {V : Type}
    (edgeColor : ∀ {x y : Fin (m + 1)}, T.Adj x y → Fin m)
    (hsymm : ∀ {x y : Fin (m + 1)} (h : T.Adj x y), edgeColor h.symm = edgeColor h)
    (σ : Fin m → (V ≃ V))
    (hinv : ∀ c v, σ c (σ c v) = v)
    {x y : Fin (m + 1)} (p : T.Walk x y) :
    Function.Bijective (walkAct edgeColor σ p) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨walkAct edgeColor σ p.reverse, ?_, ?_⟩
  · intro v
    exact walkAct_reverse edgeColor hsymm σ hinv p v
  · intro v
    have h := walkAct_reverse edgeColor hsymm σ hinv p.reverse v
    simpa [SimpleGraph.Walk.reverse_reverse] using h

private lemma walkAct_col_parity {m : ℕ} {T : SimpleGraph (Fin (m + 1))} {V : Type}
    {G : SimpleGraph V} (col : G.Coloring (Fin 2))
    (edgeColor : ∀ {x y : Fin (m + 1)}, T.Adj x y → Fin m)
    (σ : Fin m → (V ≃ V))
    (hflip : ∀ c v, col (σ c v) ≠ col v)
    {x y : Fin (m + 1)} (p : T.Walk x y) (v : V) :
    col (walkAct edgeColor σ p v) = col v ↔ Even p.length := by
  induction p generalizing v with
  | nil => simp [walkAct]
  | cons h p' ih =>
    simp only [walkAct, SimpleGraph.Walk.length_cons, Nat.even_add_one]
    have hne : col (σ (edgeColor h) v) ≠ col v := hflip (edgeColor h) v
    rw [← ih (σ (edgeColor h) v)]
    generalize col (σ (edgeColor h) v) = b at hne ⊢
    generalize col v = a at hne ⊢
    generalize col (walkAct edgeColor σ p' (σ (edgeColor h) v)) = c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private lemma tree_adj_pathFromRoot {m : ℕ} {T : SimpleGraph (Fin (m + 1))} (hT : T.IsTree)
    (pathFromRoot : ∀ x : Fin (m + 1), T.Walk 0 x)
    (hpath : ∀ x, (pathFromRoot x).IsPath)
    {x y : Fin (m + 1)} (h : T.Adj x y) :
    pathFromRoot y = (pathFromRoot x).append (.cons h .nil) ∨
    pathFromRoot x = (pathFromRoot y).append (.cons h.symm .nil) := by
  by_cases hy : y ∈ (pathFromRoot x).support
  · right
    have hqy_path : ((pathFromRoot x).takeUntil y hy).IsPath := (hpath x).takeUntil hy
    have hpy_eq : pathFromRoot y = (pathFromRoot x).takeUntil y hy :=
      (hT.existsUnique_path 0 y).unique (hpath y) hqy_path
    have hx_not_mem : x ∉ (pathFromRoot y).support := by
      rw [hpy_eq]
      have hspec : ((pathFromRoot x).takeUntil y hy).append ((pathFromRoot x).dropUntil y hy) =
          pathFromRoot x := SimpleGraph.Walk.take_spec (pathFromRoot x) hy
      have hnd : ((pathFromRoot x).takeUntil y hy).support.Nodup ∧
          ((pathFromRoot x).dropUntil y hy).support.tail.Nodup ∧
          ∀ a ∈ ((pathFromRoot x).takeUntil y hy).support,
            ∀ b ∈ ((pathFromRoot x).dropUntil y hy).support.tail, a ≠ b := by
        have hnod := (hpath x).support_nodup
        rw [← hspec, SimpleGraph.Walk.support_append] at hnod
        exact List.nodup_append.mp hnod
      have hx_in_tail : x ∈ ((pathFromRoot x).dropUntil y hy).support.tail := by
        have hne : y ≠ x := (T.ne_of_adj h).symm
        cases hdrop : (pathFromRoot x).dropUntil y hy with
        | nil => exact absurd rfl hne
        | cons _ r =>
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
          exact r.end_mem_support
      intro hx_in_take
      exact hnd.2.2 x hx_in_take x hx_in_tail rfl
    have hpx_path : ((pathFromRoot y).append (.cons h.symm .nil)).IsPath := by
      refine SimpleGraph.Walk.IsPath.mk' ?_
      rw [SimpleGraph.Walk.support_append]
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons]
      refine List.nodup_append.mpr ⟨(hpath y).support_nodup, List.nodup_singleton x, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      exact fun heq => hx_not_mem (heq ▸ ha)
    exact (hT.existsUnique_path 0 x).unique (hpath x) hpx_path
  · left
    have hpy_path : ((pathFromRoot x).append (.cons h .nil)).IsPath := by
      refine SimpleGraph.Walk.IsPath.mk' ?_
      rw [SimpleGraph.Walk.support_append]
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons]
      refine List.nodup_append.mpr ⟨(hpath x).support_nodup, List.nodup_singleton y, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      exact fun heq => hy (heq ▸ ha)
    exact (hT.existsUnique_path 0 y).unique (hpath y) hpy_path

/-! ### Part 4: Häggkvist's girth > diameter theorem for bipartite 2m-regular graphs -/

private lemma half_mul_add_lt {m : ℕ} (half : Fin 2) (c : Fin m) :
    half.1 * m + c.1 < 2 * m := by
  fin_cases half <;> simp <;> omega

private lemma half_mul_add_inj {m : ℕ} {h1 h2 : Fin 2} {c1 c2 : Fin m}
    (heq : h1.1 * m + c1.1 = h2.1 * m + c2.1) : h1 = h2 ∧ c1 = c2 := by
  fin_cases h1 <;> fin_cases h2 <;> simp only [zero_mul, one_mul, zero_add] at heq
  · exact ⟨rfl, Fin.ext heq⟩
  · omega
  · omega
  · exact ⟨rfl, Fin.ext (by omega)⟩

private lemma haggkvist_bipartite_girth_gt_diam {m : ℕ} (hm : 0 < m)
    (T : SimpleGraph (Fin (m + 1))) (hT : T.IsTree)
    {V : Type} [Finite V] (G : SimpleGraph V)
    (col : G.Coloring (Fin 2))
    (hreg : ∀ v, (G.neighborSet v).ncard = 2 * m)
    (hNoShort : ∀ (u : V) (c : G.Walk u u), c.IsCycle →
      ∀ x y : Fin (m + 1), T.dist x y < c.length) :
    HasTDecomposition T G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨inv, hinv_self, hinv_adj, hinv_flip, hinv_inj, hinv_cov⟩ :=
    bipartite_regular_involutions G col (2 * m) hreg
  let σ : Fin 2 → Fin m → (V ≃ V) := fun half c =>
    inv ⟨half.1 * m + c.1, half_mul_add_lt half c⟩
  have hσ_self : ∀ half c v, σ half c (σ half c v) = v := fun half c v => hinv_self _ v
  have hσ_adj : ∀ half c v, G.Adj v (σ half c v) := fun half c v => hinv_adj _ v
  have hσ_flip : ∀ half c v, col (σ half c v) ≠ col v := fun half c v => hinv_flip _ v
  have hTcard : T.edgeFinset.card = m := by
    have h := hT.card_edgeFinset
    simp only [Fintype.card_fin] at h
    omega
  let edgeEquiv : T.edgeFinset ≃ Fin m :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard])
  let edgeColor : ∀ {x y : Fin (m + 1)}, T.Adj x y → Fin m := fun h =>
    edgeEquiv ⟨s(_, _), SimpleGraph.mem_edgeFinset.mpr h⟩
  have hEC_symm : ∀ {x y : Fin (m + 1)} (h : T.Adj x y), edgeColor h.symm = edgeColor h := by
    intro x y h
    change edgeEquiv ⟨s(y, x), _⟩ = edgeEquiv ⟨s(x, y), _⟩
    congr 1
    exact Subtype.ext (Sym2.eq_swap)
  let pathFromRoot : ∀ x : Fin (m + 1), T.Walk 0 x := fun x =>
    Classical.choose (hT.existsUnique_path 0 x)
  have hpath : ∀ x, (pathFromRoot x).IsPath := fun x =>
    (Classical.choose_spec (hT.existsUnique_path 0 x)).1
  let A := {v : V // col v = 0}
  let φFun : Fin 2 → A → Fin (m + 1) → V := fun half a x =>
    walkAct edgeColor (σ half) (pathFromRoot x) a.1
  have hstep : ∀ half a {x y : Fin (m + 1)} (h : T.Adj x y),
      φFun half a y = σ half (edgeColor h) (φFun half a x) := by
    intro half a x y h
    rcases tree_adj_pathFromRoot hT pathFromRoot hpath h with hy | hx
    · change walkAct edgeColor (σ half) (pathFromRoot y) a.1 =
        σ half (edgeColor h) (walkAct edgeColor (σ half) (pathFromRoot x) a.1)
      rw [hy, walkAct_append]
      rfl
    · change walkAct edgeColor (σ half) (pathFromRoot y) a.1 =
        σ half (edgeColor h) (walkAct edgeColor (σ half) (pathFromRoot x) a.1)
      rw [hx, walkAct_append]
      simp only [walkAct, hEC_symm h, hσ_self]
  let φHom : Fin 2 → A → (T →g G) := fun half a =>
    { toFun := φFun half a
      map_rel' := fun {x y} h => by
        rw [hstep half a h]
        exact hσ_adj half (edgeColor h) (φFun half a x) }
  have hφ_edge_inj : ∀ half a {e1 e2 : Sym2 (Fin (m + 1))},
      e1 ∈ T.edgeSet → e2 ∈ T.edgeSet →
      Sym2.map ⇑(φHom half a) e1 = Sym2.map ⇑(φHom half a) e2 → e1 = e2 := by
    intro half a e1 e2 he1 he2 hmap
    induction e1 using Sym2.ind with
    | _ x1 y1 =>
      induction e2 using Sym2.ind with
      | _ x2 y2 =>
        have h1 : T.Adj x1 y1 := he1
        have h2 : T.Adj x2 y2 := he2
        simp only [Sym2.map_mk] at hmap
        have hcol_eq : edgeColor h1 = edgeColor h2 := by
          rcases Sym2.eq_iff.mp hmap with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · have hstep1 : φFun half a y1 = σ half (edgeColor h1) (φFun half a x1) :=
              hstep half a h1
            have hstep2 : φFun half a y2 = σ half (edgeColor h2) (φFun half a x2) :=
              hstep half a h2
            have heq : σ half (edgeColor h1) (φFun half a x1) =
                σ half (edgeColor h2) (φFun half a x1) := by
              change φFun half a x1 = φFun half a x2 at hx
              change φFun half a y1 = φFun half a y2 at hy
              rw [← hstep1, hy, hstep2, ← hx]
            have hinj := hinv_inj ⟨half.1 * m + (edgeColor h1).1, half_mul_add_lt half _⟩
              ⟨half.1 * m + (edgeColor h2).1, half_mul_add_lt half _⟩ (φFun half a x1) heq
            exact (half_mul_add_inj (congrArg Fin.val hinj)).2
          · have hstep1 : φFun half a y1 = σ half (edgeColor h1) (φFun half a x1) :=
              hstep half a h1
            have hstep2 : φFun half a x2 = σ half (edgeColor h2) (φFun half a y2) :=
              hstep half a h2.symm |>.trans (by rw [hEC_symm h2])
            have heq : σ half (edgeColor h1) (φFun half a x1) =
                σ half (edgeColor h2) (φFun half a x1) := by
              change φFun half a x1 = φFun half a y2 at hx
              change φFun half a y1 = φFun half a x2 at hy
              rw [← hstep1, hy, hstep2, ← hx]
            have hinj := hinv_inj ⟨half.1 * m + (edgeColor h1).1, half_mul_add_lt half _⟩
              ⟨half.1 * m + (edgeColor h2).1, half_mul_add_lt half _⟩ (φFun half a x1) heq
            exact (half_mul_add_inj (congrArg Fin.val hinj)).2
        have hsub : (⟨s(x1, y1), SimpleGraph.mem_edgeFinset.mpr h1⟩ : T.edgeFinset) =
            ⟨s(x2, y2), SimpleGraph.mem_edgeFinset.mpr h2⟩ := edgeEquiv.injective hcol_eq
        exact congrArg Subtype.val hsub
  have hφ_inj : ∀ half a, Function.Injective ⇑(φHom half a) := by
    intro half a x y hxy
    by_contra hne
    obtain ⟨p0, hp0len⟩ := hT.connected.exists_walk_length_eq_dist x y
    let p : T.Walk x y := p0.bypass
    have hp : p.IsPath := p0.bypass_isPath
    have hplen : p.length ≤ T.dist x y := p0.length_bypass_le_length.trans_eq hp0len
    let q : G.Walk (φHom half a x) (φHom half a x) := (p.map (φHom half a)).copy rfl hxy.symm
    have hq_ne : q ≠ .nil := by
      intro hnil
      have hlen0 : q.length = 0 := by rw [hnil]; rfl
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map] at hlen0
      have hpnil : p.Nil := SimpleGraph.Walk.length_eq_zero_iff.mp hlen0
      exact hne hpnil.eq
    have hq_edges_nodup : q.edges.Nodup := by
      rw [SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_map]
      refine hp.isTrail.edges_nodup.map_on ?_
      intro e1 he1 e2 he2 hmap
      exact hφ_edge_inj half a (SimpleGraph.Walk.edges_subset_edgeSet p he1)
        (SimpleGraph.Walk.edges_subset_edgeSet p he2) hmap
    have hq_trail : q.IsTrail := ⟨hq_edges_nodup⟩
    have hc : q.cycleBypass.IsCycle := hq_trail.isCycle_cycleBypass hq_ne
    have hclen : q.cycleBypass.length ≤ T.dist x y := by
      calc q.cycleBypass.length
          ≤ q.length := SimpleGraph.Walk.length_cycleBypass_le_length q
        _ = p.length := by rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map]
        _ ≤ T.dist x y := hplen
    have hlt := hNoShort (φHom half a x) q.cycleBypass hc x y
    omega
  let eIdx : Fin 2 × A ≃ Fin (Fintype.card (Fin 2 × A)) := Fintype.equivFin (Fin 2 × A)
  refine ⟨Fintype.card (Fin 2 × A), fun i => φHom (eIdx.symm i).1 (eIdx.symm i).2, ?_, ?_⟩
  · intro i
    exact hφ_inj (eIdx.symm i).1 (eIdx.symm i).2
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := he
      obtain ⟨k, hk⟩ := hinv_cov u v huv
      let half0 : Fin 2 := ⟨k.1 / m, Nat.div_lt_of_lt_mul (by linarith [k.2])⟩
      let c0 : Fin m := ⟨k.1 % m, Nat.mod_lt _ hm⟩
      have hkc : half0.1 * m + c0.1 = k.1 := by
        have := Nat.div_add_mod k.1 m
        dsimp only [half0, c0]
        linarith
      let eT0 : Sym2 (Fin (m + 1)) := (edgeEquiv.symm c0).1
      have heT0 : eT0 ∈ T.edgeSet := SimpleGraph.mem_edgeFinset.mp (edgeEquiv.symm c0).2
      have huniq_raw : ∃! q : (Fin 2 × A) × Sym2 (Fin (m + 1)),
          q.2 ∈ T.edgeSet ∧ Sym2.map ⇑(φHom q.1.1 q.1.2) q.2 = s(u, v) := by
        induction heT0_eq : eT0 using Sym2.ind with
        | _ x y =>
          have hxyT : T.Adj x y := by
            rw [← SimpleGraph.mem_edgeSet, ← heT0_eq]
            exact heT0
          have hEC_xy : edgeColor hxyT = c0 := by
            have hsub : (⟨s(x, y), SimpleGraph.mem_edgeFinset.mpr hxyT⟩ : T.edgeFinset) =
                edgeEquiv.symm c0 := Subtype.ext heT0_eq.symm
            change edgeEquiv ⟨s(x, y), _⟩ = c0
            rw [hsub, Equiv.apply_symm_apply]
          let ψ : V ≃ V := Equiv.ofBijective _ (walkAct_bijective edgeColor hEC_symm (σ half0)
            (hσ_self half0) (pathFromRoot x))
          have hcol_uv : col (ψ.symm u) ≠ col (ψ.symm v) := by
            intro hcol_eq
            have hpu := walkAct_col_parity col edgeColor (σ half0) (hσ_flip half0)
              (pathFromRoot x) (ψ.symm u)
            have hpv := walkAct_col_parity col edgeColor (σ half0) (hσ_flip half0)
              (pathFromRoot x) (ψ.symm v)
            have hu_eq : walkAct edgeColor (σ half0) (pathFromRoot x) (ψ.symm u) = u :=
              ψ.apply_symm_apply u
            have hv_eq : walkAct edgeColor (σ half0) (pathFromRoot x) (ψ.symm v) = v :=
              ψ.apply_symm_apply v
            rw [hu_eq] at hpu
            rw [hv_eq] at hpv
            have hne_uv : col u ≠ col v := col.valid huv
            rw [hcol_eq] at hpu
            rcases (fin2_ne_iff _ _).mp hne_uv with ⟨h0, h1⟩ | ⟨h1, h0⟩
            · rw [h0] at hpu; rw [h1] at hpv
              have hiff : (0 : Fin 2) = col (ψ.symm v) ↔ (1 : Fin 2) = col (ψ.symm v) :=
                hpu.trans hpv.symm
              generalize col (ψ.symm v) = z at hiff
              fin_cases z <;> simp at hiff
            · rw [h1] at hpu; rw [h0] at hpv
              have hiff : (1 : Fin 2) = col (ψ.symm v) ↔ (0 : Fin 2) = col (ψ.symm v) :=
                hpu.trans hpv.symm
              generalize col (ψ.symm v) = z at hiff
              fin_cases z <;> simp at hiff
          have hσ_eq_inv : ∀ w, σ half0 c0 w = inv k w := by
            intro w
            change inv ⟨half0.1 * m + c0.1, _⟩ w = inv k w
            exact congrArg (fun idx => inv idx w) (Fin.ext hkc)
          have h_ex_a : ∃ a0 : A, Sym2.map ⇑(φHom half0 a0) s(x, y) = s(u, v) := by
            by_cases hu0 : col (ψ.symm u) = 0
            · refine ⟨⟨ψ.symm u, hu0⟩, ?_⟩
              simp only [Sym2.map_mk]
              have hx_val : φHom half0 ⟨ψ.symm u, hu0⟩ x = u := ψ.apply_symm_apply u
              have hy_val : φHom half0 ⟨ψ.symm u, hu0⟩ y = v := by
                change φFun half0 ⟨ψ.symm u, hu0⟩ y = v
                rw [hstep half0 _ hxyT, hEC_xy, hσ_eq_inv]
                change inv k (φHom half0 ⟨ψ.symm u, hu0⟩ x) = v
                rw [hx_val, hk]
              rw [hx_val, hy_val]
            · have hv0 : col (ψ.symm v) = 0 := by
                rcases (fin2_ne_iff _ _).mp hcol_uv with ⟨h0, _⟩ | ⟨_, h0⟩
                · exact absurd h0 hu0
                · exact h0
              refine ⟨⟨ψ.symm v, hv0⟩, ?_⟩
              simp only [Sym2.map_mk]
              have hx_val : φHom half0 ⟨ψ.symm v, hv0⟩ x = v := ψ.apply_symm_apply v
              have hy_val : φHom half0 ⟨ψ.symm v, hv0⟩ y = u := by
                change φFun half0 ⟨ψ.symm v, hv0⟩ y = u
                rw [hstep half0 _ hxyT, hEC_xy, hσ_eq_inv]
                change inv k (φHom half0 ⟨ψ.symm v, hv0⟩ x) = u
                rw [hx_val, ← hk, hinv_self]
              rw [hx_val, hy_val, Sym2.eq_swap]
          obtain ⟨a0, ha0⟩ := h_ex_a
          refine ⟨((half0, a0), s(x, y)), ⟨hxyT, ha0⟩, ?_⟩
          rintro ⟨⟨half', a'⟩, eT'⟩ ⟨heT', hmap'⟩
          induction eT' using Sym2.ind with
          | _ x' y' =>
            have hxy' : T.Adj x' y' := heT'
            simp only [Sym2.map_mk] at hmap'
            have hk_eq : (⟨half'.1 * m + (edgeColor hxy').1, half_mul_add_lt half' _⟩ :
                Fin (2 * m)) = k := by
              rcases Sym2.eq_iff.mp hmap' with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
              · have heq : inv ⟨half'.1 * m + (edgeColor hxy').1, half_mul_add_lt half' _⟩ u =
                    inv k u := by
                  change φFun half' a' x' = u at hx'
                  change φFun half' a' y' = v at hy'
                  calc inv ⟨half'.1 * m + (edgeColor hxy').1, half_mul_add_lt half' _⟩ u
                      = σ half' (edgeColor hxy') (φFun half' a' x') := by rw [hx']
                    _ = φFun half' a' y' := (hstep half' a' hxy').symm
                    _ = v := hy'
                    _ = inv k u := hk.symm
                exact hinv_inj _ _ u heq
              · have heq : inv ⟨half'.1 * m + (edgeColor hxy').1, half_mul_add_lt half' _⟩ v =
                    inv k v := by
                  change φFun half' a' x' = v at hx'
                  change φFun half' a' y' = u at hy'
                  calc inv ⟨half'.1 * m + (edgeColor hxy').1, half_mul_add_lt half' _⟩ v
                      = σ half' (edgeColor hxy') (φFun half' a' x') := by rw [hx']
                    _ = φFun half' a' y' := (hstep half' a' hxy').symm
                    _ = u := hy'
                    _ = inv k (inv k u) := (hinv_self k u).symm
                    _ = inv k v := by rw [hk]
                exact hinv_inj _ _ v heq
            have hpair_eq : half' = half0 ∧ edgeColor hxy' = c0 :=
              half_mul_add_inj ((congrArg Fin.val hk_eq).trans hkc.symm)
            have hhalf_eq : half' = half0 := hpair_eq.1
            have hc_eq : edgeColor hxy' = c0 := hpair_eq.2
            have heT_eq : s(x', y') = s(x, y) := by
              have hsub : (⟨s(x', y'), SimpleGraph.mem_edgeFinset.mpr hxy'⟩ : T.edgeFinset) =
                  ⟨s(x, y), SimpleGraph.mem_edgeFinset.mpr hxyT⟩ :=
                edgeEquiv.injective (hc_eq.trans hEC_xy.symm)
              exact congrArg Subtype.val hsub
            subst hhalf_eq
            have hmap_xy : Sym2.map ⇑(φHom half0 a') s(x, y) = s(u, v) := by
              rw [← heT_eq, Sym2.map_mk]
              exact hmap'
            have ha_eq : a' = a0 := by
              simp only [Sym2.map_mk] at hmap_xy ha0
              have hx_a' : φHom half0 a' x = u ∨ φHom half0 a' x = v := by
                rcases Sym2.eq_iff.mp hmap_xy with ⟨hx', _⟩ | ⟨hx', _⟩
                · exact Or.inl hx'
                · exact Or.inr hx'
              have hx_a0 : φHom half0 a0 x = u ∨ φHom half0 a0 x = v := by
                rcases Sym2.eq_iff.mp ha0 with ⟨hx0, _⟩ | ⟨hx0, _⟩
                · exact Or.inl hx0
                · exact Or.inr hx0
              have ha'_val : a'.1 = ψ.symm u ∨ a'.1 = ψ.symm v := by
                rcases hx_a' with hu' | hv'
                · exact Or.inl (by change ψ a'.1 = u at hu'; rw [← hu', Equiv.symm_apply_apply])
                · exact Or.inr (by change ψ a'.1 = v at hv'; rw [← hv', Equiv.symm_apply_apply])
              have ha0_val : a0.1 = ψ.symm u ∨ a0.1 = ψ.symm v := by
                rcases hx_a0 with hu0 | hv0
                · exact Or.inl (by change ψ a0.1 = u at hu0; rw [← hu0, Equiv.symm_apply_apply])
                · exact Or.inr (by change ψ a0.1 = v at hv0; rw [← hv0, Equiv.symm_apply_apply])
              apply Subtype.ext
              rcases ha'_val with ha'u | ha'v <;> rcases ha0_val with ha0u | ha0v
              · exact ha'u.trans ha0u.symm
              · exfalso
                have hc1 : col (ψ.symm u) = 0 := ha'u ▸ a'.2
                have hc2 : col (ψ.symm v) = 0 := ha0v ▸ a0.2
                exact hcol_uv (hc1.trans hc2.symm)
              · exfalso
                have hc1 : col (ψ.symm v) = 0 := ha'v ▸ a'.2
                have hc2 : col (ψ.symm u) = 0 := ha0u ▸ a0.2
                exact hcol_uv (hc2.trans hc1.symm)
              · exact ha'v.trans ha0v.symm
            subst ha_eq
            exact Prod.ext rfl heT_eq
      obtain ⟨⟨⟨half0', a0'⟩, eT0'⟩, ⟨heT0', hmap0'⟩, huniq0'⟩ := huniq_raw
      refine ⟨(eIdx (half0', a0'), eT0'), ⟨heT0', ?_⟩, ?_⟩
      · simpa [Equiv.symm_apply_apply] using hmap0'
      · rintro ⟨i, eT'⟩ ⟨heT', hmap'⟩
        have h := huniq0' (eIdx.symm i, eT') ⟨heT', hmap'⟩
        have h1 : eIdx.symm i = (half0', a0') := congrArg Prod.fst h
        have h2 : eT' = eT0' := congrArg Prod.snd h
        apply Prod.ext
        · rw [← eIdx.apply_symm_apply i, h1]
        · exact h2

/-! ### Part 5: Tree diameter bound -/

private lemma tree_dist_le_m {m : ℕ} (T : SimpleGraph (Fin (m + 1))) (hT : T.IsTree)
    (x y : Fin (m + 1)) : T.dist x y ≤ m := by
  obtain ⟨p, hp⟩ := (hT.connected x y).exists_isPath
  have hlen_supp : p.support.length = p.length + 1 := SimpleGraph.Walk.length_support p
  have hcard := hp.support_nodup.length_le_card
  rw [hlen_supp, Fintype.card_fin] at hcard
  exact (SimpleGraph.dist_le p).trans (by omega)

/-! ### Hypotheses and main reduction theorem -/

/-- Remaining `m = 4` bipartite case: `T` is the 4-edge path on `Fin 5` and `G` is a connected
bipartite `8`-regular finite graph containing a `4`-cycle. -/
def H1 : Prop :=
  ∀ (T : SimpleGraph (Fin 5)), T.IsTree →
    (∃ x y : Fin 5, T.dist x y = 4) →
    ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      G.Connected → Nonempty (G.Coloring (Fin 2)) →
      (∀ v, (G.neighborSet v).ncard = 8) →
      (∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = 4) →
      HasTDecomposition T G

/-- Remaining `5 ≤ m` low-girth bipartite case: `T` has diameter at least `4` and `G` contains a
cycle of length at most `T.dist x y`. -/
def H2 : Prop :=
  ∀ (m : ℕ), 5 ≤ m → ∀ (T : SimpleGraph (Fin (m + 1))), T.IsTree →
    (∃ x y : Fin (m + 1), 4 ≤ T.dist x y) →
    ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      G.Connected → Nonempty (G.Coloring (Fin 2)) →
      (∀ v, (G.neighborSet v).ncard = 2 * m) →
      (∃ (u : V) (c : G.Walk u u) (x y : Fin (m + 1)),
        c.IsCycle ∧ 4 ≤ c.length ∧ c.length ≤ T.dist x y) →
      HasTDecomposition T G

theorem main : H1 → H2 → OMA.R_graham_haggkvist_conjecture_R1.H1 := by
  intro h1 h2 m hm3 T hT _hnostar V _ G hconn hbip hreg
  rcases hbip with ⟨col⟩
  by_cases hNoShort : ∀ (u : V) (c : G.Walk u u), c.IsCycle →
      ∀ x y : Fin (m + 1), T.dist x y < c.length
  · exact haggkvist_bipartite_girth_gt_diam (by omega) T hT G col hreg hNoShort
  · push Not at hNoShort
    obtain ⟨u, c, hc, x, y, hle⟩ := hNoShort
    have h4c : 4 ≤ c.length := bipartite_cycle_four_le_length col hc
    have hdm : T.dist x y ≤ m := tree_dist_le_m T hT x y
    by_cases hm4 : m = 4
    · subst hm4
      exact h1 T hT ⟨x, y, by omega⟩ V G hconn ⟨col⟩ (by simpa using hreg) ⟨u, c, hc, by omega⟩
    · exact h2 m (by omega) T hT ⟨x, y, by omega⟩ V G hconn ⟨col⟩ hreg ⟨u, c, x, y, hc, h4c, hle⟩

end OMA.R_graham_haggkvist_conjecture_R1_H1_R1

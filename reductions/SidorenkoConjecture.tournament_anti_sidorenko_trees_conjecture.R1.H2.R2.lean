import OMAReductions.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R1

/-!
For any orientation of a finite tree with `e` edges, the number of homomorphisms
to a digraph on `n` vertices with every in- and out-degree at most `m` is at most
`n * m^e`. Delete a leaf and restrict the homomorphism to the remaining tree.
Once this restriction is fixed, the image of the deleted leaf has at most `m`
choices among the directed neighbors of its parent's image.

At `m = n / 2` this proves the required density bound for every orientation and
every host with both directed degrees at most half its order. In particular it
covers regular odd-order tournaments and even-order tournaments whose degrees
differ by at most one. Only the other tournaments need to be tested against a
chosen orientation. The residual non-star trees are split by maximum degree.
-/

open SimpleGraph
open OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R1

namespace OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R1_H2_R2

private theorem bounded_hom_count {W : Type} [Fintype W] [DecidableEq W]
    (G : Digraph W) [DecidableRel G.Adj] (m : ℕ)
    (hIn : ∀ w, (Finset.univ.filter (fun z => G.Adj z w)).card ≤ m)
    (hOut : ∀ w, (Finset.univ.filter (fun z => G.Adj w z)).card ≤ m) (n : ℕ) :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
      (D : Digraph V) [DecidableRel D.Adj],
      T.IsTree → D.IsOrientation T → T.edgeFinset.card = n →
      Digraph.homCount D G ≤ Fintype.card W * m ^ n := by
  classical
  induction n with
  | zero =>
    intro V _ _ T _ D _ hT _ hn
    have hcard := hT.card_edgeFinset
    let _ : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨v⟩ := hT.connected.nonempty
    have hInj : Function.Injective (fun f : Digraph.Hom D G => f.toFun v) := by
      intro f g h
      apply hom_ext
      funext u
      simpa only [Subsingleton.elim u v] using h
    simpa only [Digraph.homCount, pow_zero, Nat.mul_one] using Fintype.card_le_of_injective _ hInj
  | succ n ih =>
    intro V _ _ T _ D _ hT hOr hn
    have hcard := hT.card_edgeFinset
    let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨v, hv⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨u, hvu, _⟩ := T.degree_eq_one_iff_existsUnique_adj.mp hv
    let A : Set V := ({v} : Set V)ᶜ
    let S := T.induce A
    let E : Digraph A := ⟨fun x y => D.Adj x.val y.val⟩
    have hS : S.IsTree := ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hv,
      hT.isAcyclic.induce _⟩
    have hA : Fintype.card A = Fintype.card V - 1 := by
      dsimp only [A]
      rw [Fintype.card_compl_set]
      simp
    have hs : S.edgeFinset.card = n := by
      have h := hS.card_edgeFinset
      omega
    have hE : E.IsOrientation S := ⟨fun _ _ h => hOr.1 _ _ h, fun _ _ h => hOr.2 _ _ h⟩
    let parent : A := ⟨u, by simpa [A] using hvu.ne.symm⟩
    let restrict (f : Digraph.Hom D G) : Digraph.Hom E G :=
      ⟨fun x => f.toFun x.val, fun h => f.map_adj' h⟩
    let choices (w : W) : Finset W :=
      if D.Adj v u then Finset.univ.filter (fun z => G.Adj z w)
      else Finset.univ.filter (fun z => G.Adj w z)
    have hc (w : W) : (choices w).card ≤ m := by
      by_cases h : D.Adj v u
      · simpa only [choices, if_pos h] using hIn w
      · simpa only [choices, if_neg h] using hOut w
    have hmem (f : Digraph.Hom D G) : f.toFun v ∈ choices ((restrict f).toFun parent) := by
      change f.toFun v ∈ choices (f.toFun u)
      by_cases h : D.Adj v u
      · simpa only [choices, if_pos h, Finset.mem_filter, Finset.mem_univ, true_and] using f.map_adj' h
      · have hr : D.Adj u v := by
          by_contra hn'
          exact h ((hOr.2 v u hvu).mpr hn')
        simpa only [choices, if_neg h, Finset.mem_filter, Finset.mem_univ, true_and] using f.map_adj' hr
    let encode (f : Digraph.Hom D G) : Σ g : Digraph.Hom E G, ↥(choices (g.toFun parent)) :=
      ⟨restrict f, ⟨f.toFun v, hmem f⟩⟩
    have hinj : Function.Injective encode := by
      intro f g hfg
      apply hom_ext
      funext x
      by_cases hx : x = v
      · subst x
        exact congrArg (fun p : Σ g : Digraph.Hom E G, ↥(choices (g.toFun parent)) => p.2.val) hfg
      · let x' : A := ⟨x, by simpa [A] using hx⟩
        have hrest := congrArg Sigma.fst hfg
        exact congrArg (fun f : Digraph.Hom E G => f.toFun x') hrest
    have hsm := ih S E hS hE hs
    calc
      Digraph.homCount D G ≤ Fintype.card (Σ g : Digraph.Hom E G, ↥(choices (g.toFun parent))) :=
        Fintype.card_le_of_injective encode hinj
      _ = ∑ g : Digraph.Hom E G, (choices (g.toFun parent)).card := by
        simp only [Fintype.card_sigma, Fintype.card_coe]
      _ ≤ ∑ _g : Digraph.Hom E G, m := Finset.sum_le_sum (fun g _ => hc (g.toFun parent))
      _ = Digraph.homCount E G * m := by simp [Digraph.homCount]
      _ ≤ (Fintype.card W * m ^ n) * m := Nat.mul_le_mul_right _ hsm
      _ = Fintype.card W * m ^ (n + 1) := by rw [pow_succ, Nat.mul_assoc]

private theorem balanced_host_density {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Nonempty W] (T : SimpleGraph V) [DecidableRel T.Adj]
    (D : Digraph V) [DecidableRel D.Adj] (G : Digraph W) [DecidableRel G.Adj]
    (hT : T.IsTree) (hD : D.IsOrientation T)
    (hIn : ∀ w, 2 * (Finset.univ.filter (fun z => G.Adj z w)).card ≤ Fintype.card W)
    (hOut : ∀ w, 2 * (Finset.univ.filter (fun z => G.Adj w z)).card ≤ Fintype.card W) :
    Digraph.homDensity D G ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card := by
  let m := Fintype.card W / 2
  have hi (w : W) : (Finset.univ.filter (fun z => G.Adj z w)).card ≤ m := by
    have := hIn w
    dsimp [m]
    omega
  have ho (w : W) : (Finset.univ.filter (fun z => G.Adj w z)).card ≤ m := by
    have := hOut w
    dsimp [m]
    omega
  have hcount := bounded_hom_count G m hi ho T.edgeFinset.card T D hT hD rfl
  have hnat : 0 < Fintype.card W := Fintype.card_pos
  have hpos : (0 : ℝ) < Fintype.card W := by exact_mod_cast hnat
  have h2m : 2 * m ≤ Fintype.card W := by dsimp [m]; omega
  have hhalf : (m : ℝ) ≤ (Fintype.card W : ℝ) / 2 := by
    have hr : (2 : ℝ) * m ≤ Fintype.card W := by exact_mod_cast h2m
    linarith
  unfold Digraph.homDensity
  rw [← hT.card_edgeFinset, pow_succ]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    (Digraph.homCount D G : ℝ) ≤ (Fintype.card W : ℝ) * (m : ℝ) ^ T.edgeFinset.card := by
      exact_mod_cast hcount
    _ ≤ (Fintype.card W : ℝ) * ((Fintype.card W : ℝ) / 2) ^ T.edgeFinset.card :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hhalf _) hpos.le
    _ = _ := by
      rw [show (Fintype.card W : ℝ) / 2 = (1 / 2 : ℝ) * Fintype.card W by ring, mul_pow]
      ring

open scoped Classical in
/-- The non-star subcubic case, tested only on hosts with a larger directed degree. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree → (¬ ∃ c : V, ∀ u v : V, T.Adj u v → u = c ∨ v = c) → T.maxDegree ≤ 3 →
      ∃ D : Digraph V, D.IsOrientation T ∧
        ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W) [DecidableRel G.Adj],
          G.IsTournament →
          (∃ w, Fintype.card W < 2 * (Finset.univ.filter (fun z => G.Adj z w)).card ∨
                Fintype.card W < 2 * (Finset.univ.filter (fun z => G.Adj w z)).card) →
          Digraph.homDensity D G ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card

open scoped Classical in
/-- The non-star case of maximum degree at least four, with the same host restriction. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree → (¬ ∃ c : V, ∀ u v : V, T.Adj u v → u = c ∨ v = c) → 4 ≤ T.maxDegree →
      ∃ D : Digraph V, D.IsOrientation T ∧
        ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W) [DecidableRel G.Adj],
          G.IsTournament →
          (∃ w, Fintype.card W < 2 * (Finset.univ.filter (fun z => G.Adj z w)).card ∨
                Fintype.card W < 2 * (Finset.univ.filter (fun z => G.Adj w z)).card) →
          Digraph.homDensity D G ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card

theorem main : H1 → H2 → OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R1.H2 := by
  intro h1 h2 V _ _ T _ hT hStar
  classical
  have h : ∃ D : Digraph V, D.IsOrientation T ∧
      ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W) [DecidableRel G.Adj],
        G.IsTournament →
        (∃ w, Fintype.card W < 2 * (Finset.univ.filter (fun z => G.Adj z w)).card ∨
              Fintype.card W < 2 * (Finset.univ.filter (fun z => G.Adj w z)).card) →
        Digraph.homDensity D G ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card := by
    by_cases hLow : T.maxDegree ≤ 3
    · exact h1 T hT hStar hLow
    · exact h2 T hT hStar (by omega)
  obtain ⟨D, hD, hU⟩ := h
  refine ⟨D, hD, ?_⟩
  intro W _ _ _ G _ hG
  by_cases hu : ∃ w, Fintype.card W < 2 * (Finset.univ.filter (fun z => G.Adj z w)).card ∨
                     Fintype.card W < 2 * (Finset.univ.filter (fun z => G.Adj w z)).card
  · exact hU G hG hu
  · exact balanced_host_density T D G hT hD
      (fun w => le_of_not_gt (fun h => hu ⟨w, Or.inl h⟩))
      (fun w => le_of_not_gt (fun h => hu ⟨w, Or.inr h⟩))

end OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R1_H2_R2

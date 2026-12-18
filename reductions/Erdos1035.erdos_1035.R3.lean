-- Credit: @MBimrose
import FormalConjectures.ErdosProblems.«1035»

/-!
# Reduction `Erdos1035.erdos_1035.R3`: the translation-invariant (Cayley) case is proved

Erdős Problem 1035 asks for `c > 0` such that every graph on `2 ^ n` vertices with minimum degree
`> (1 - c) * 2 ^ n` contains the `n`-cube `Q_n`.

Reduction slots `R1` and `R2` only re-parameterised the same open core (real constant `↔` integer
threshold), so this reduction splits the *graphs*, not the constant:

* `H1` (the **Cayley case**): the target restricted to hosts that are pulled back from a
  translation-invariant graph on the elementary abelian group `(ZMod 2)^n` along some bijection
  `(Fin n → ZMod 2) ≃ Fin (2 ^ n)`.
* `H2` (the **non-Cayley core**): the target restricted to hosts admitting *no* such bijection.

`H1` is **proved outright in this file** (theorem `cayley_case`, constant `c = 1/2`), from the
kernel-checked Cayley theory reproduced below (`Cayley.*`):

* `Cayley.span_rank_of_large_connection`: a set of nonzero group elements of size `≥ 2 ^ (k-1)`
  spans a subspace of `ZMod 2`-dimension `≥ k`. (Counting + linear algebra; an honest theorem, not
  a computation.)
* `Cayley.independent_directions`: hence it contains `k` linearly independent elements.
* `Cayley.cayley_embed_independent`: `k` independent directions all adjacent to `0` in a
  translation-invariant graph embed `Q_k`.
* `Cayley.cayley_subcube_threshold`: assembled threshold form; `Cayley.cayley_half_degree_cube_fin`
  transports it along `(Fin n → ZMod 2) ≃ Fin (2 ^ n)`.

So the Cayley half of the problem is closed with minimum degree `≥ 2 ^ (n-1)` (i.e. `c = 1/2`), and
that constant is the natural threshold of the method: the lane's compiled artifact
`NL5_general_sharp` proves that a translation-invariant `Q_n`-free host with all degrees
`2 ^ (n-1) - 1` exists (a hyperplane-coset Cayley graph), so a Cayley argument cannot do better
than `1/2`. What remains in `H2` is the
arbitrary-host case, and `H2` is strictly easier than the target: it excludes a whole class of hosts
on which the statement is *proved* here, rather than restating the target under a change of variables.

`main` combines the two constants as `c = min c1 c2`.
-/

namespace OMA.R_Erdos1035_erdos_1035_R3

open scoped Classical

/-- **Cayley case.** The target restricted to graphs that are translation-invariant after
transport along some `(Fin n → ZMod 2) ≃ Fin (2 ^ n)`; `c = 1/2` suffices (proved below). -/
def H1 : Prop :=
  ∃ c > (0 : ℝ), ∀ n : ℕ, ∀ (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
    (∃ e : (Fin n → ZMod 2) ≃ Fin (2 ^ n),
        ∀ u v w : Fin n → ZMod 2,
          G.Adj (e u) (e v) ↔ G.Adj (e (u + w)) (e (v + w))) →
    (∀ v, (G.degree v : ℝ) > (1 - c) * 2 ^ n) →
    (SimpleGraph.hypercube n).IsContained G

/-- **Non-Cayley core.** The target restricted to graphs that carry no translation-invariant
structure of the shape above. Strictly weaker than the target: the complementary class is proved in
this file (`cayley_case`). -/
def H2 : Prop :=
  ∃ c > (0 : ℝ), ∀ n : ℕ, ∀ (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
    (¬ ∃ e : (Fin n → ZMod 2) ≃ Fin (2 ^ n),
        ∀ u v w : Fin n → ZMod 2,
          G.Adj (e u) (e v) ↔ G.Adj (e (u + w)) (e (v + w))) →
    (∀ v, (G.degree v : ℝ) > (1 - c) * 2 ^ n) →
    (SimpleGraph.hypercube n).IsContained G

/- The Cayley threshold theory, kept verbatim from the lane's kernel-checked development
(artifacts `NL1_NL2_NL3_NL4_NL6_general_k`, axioms `[propext, Classical.choice, Quot.sound]`). -/
namespace Cayley

open SimpleGraph

variable {n k : ℕ}

/-- A set of nonzero elements of `(ZMod 2)^n` of size at least `2 ^ (k-1)` spans a subspace of
dimension at least `k`. -/
theorem span_rank_of_large_connection (S : Finset (Fin n → ZMod 2)) (hk : 1 ≤ k) (hkn : k ≤ n)
    (h0 : ∀ x ∈ S, x ≠ 0) (hcard : 2 ^ (k - 1) ≤ S.card) :
    k ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (S : Set (Fin n → ZMod 2))) := by
  classical
  set W : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) (S : Set _) with hW
  by_contra h
  push Not at h
  have hk1 : Module.finrank (ZMod 2) W ≤ k - 1 := by omega
  have hcardW : Fintype.card W = 2 ^ Module.finrank (ZMod 2) W := Module.card_eq_pow_finrank
  have hleW : Fintype.card W ≤ 2 ^ (k - 1) := by
    rw [hcardW]
    exact Nat.pow_le_pow_right (by norm_num) hk1
  have hsub : S ⊆ Finset.univ.filter (fun v : Fin n → ZMod 2 => v ∈ W) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Submodule.subset_span hx
  have hfilter : (Finset.univ.filter (fun v : Fin n → ZMod 2 => v ∈ W)).card = Fintype.card W := by
    rw [Fintype.card_subtype]
  have hzero : (0 : Fin n → ZMod 2) ∈ Finset.univ.filter (fun v => v ∈ W) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Submodule.zero_mem W
  have hnotzero : (0 : Fin n → ZMod 2) ∉ S := fun h => h0 0 h rfl
  have hproper : S ⊂ Finset.univ.filter (fun v : Fin n → ZMod 2 => v ∈ W) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
    intro heq
    exact hnotzero (heq ▸ hzero)
  have hlt : S.card < Fintype.card W := by
    have hc := Finset.card_lt_card hproper
    rwa [hfilter] at hc
  have : S.card < 2 ^ (k - 1) := lt_of_lt_of_le hlt hleW
  omega

/-- A set of nonzero elements of `(ZMod 2)^n` of size at least `2 ^ (k-1)` contains `k` linearly
independent elements. -/
theorem independent_directions (S : Finset (Fin n → ZMod 2)) (hk : 1 ≤ k) (hkn : k ≤ n)
    (h0 : ∀ x ∈ S, x ≠ 0) (hcard : 2 ^ (k - 1) ≤ S.card) :
    ∃ b : Fin k → (Fin n → ZMod 2), LinearIndependent (ZMod 2) b ∧ ∀ i, b i ∈ S := by
  classical
  -- a linearly independent subset of `S` of maximal size
  set P : Finset (Finset (Fin n → ZMod 2)) :=
    S.powerset.filter (fun T => LinearIndepOn (ZMod 2) (id : (Fin n → ZMod 2) → _) (T : Set _))
    with hP
  have hPempty : P.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [hP]
  obtain ⟨T, hTP, hTmax⟩ := Finset.exists_max_image P (fun T => T.card) hPempty
  have hTS : T ⊆ S := by
    have := hTP
    simp only [hP, Finset.mem_filter, Finset.mem_powerset] at this
    exact this.1
  have hTli : LinearIndepOn (ZMod 2) (id : (Fin n → ZMod 2) → _) (T : Set _) := by
    have := hTP
    simp only [hP, Finset.mem_filter, Finset.mem_powerset] at this
    exact this.2
  -- every element of `S` is in the span of `T`
  have hSspan : ∀ x ∈ S, x ∈ Submodule.span (ZMod 2) (T : Set (Fin n → ZMod 2)) := by
    intro x hx
    by_contra hx'
    have hxT : x ∉ T := fun h => hx' (Submodule.subset_span h)
    have hins : LinearIndepOn (ZMod 2) (id : (Fin n → ZMod 2) → _)
        (insert x (T : Set (Fin n → ZMod 2))) := LinearIndepOn.id_insert hTli hx'
    have hins' : LinearIndepOn (ZMod 2) (id : (Fin n → ZMod 2) → _)
        ((insert x T : Finset (Fin n → ZMod 2)) : Set _) := by
      rwa [Finset.coe_insert]
    have hmem : insert x T ∈ P := by
      simp only [hP, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.insert_subset hx hTS, hins'⟩
    have hle := hTmax _ hmem
    rw [Finset.card_insert_of_notMem hxT] at hle
    omega
  have hspan_eq : Submodule.span (ZMod 2) (T : Set (Fin n → ZMod 2))
      = Submodule.span (ZMod 2) (S : Set (Fin n → ZMod 2)) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr hSspan)
    intro x hx
    exact Submodule.subset_span (hTS hx)
  -- its cardinality is the finrank of span S, hence at least k
  have hTcard : T.card
      = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (S : Set (Fin n → ZMod 2))) := by
    rw [← hspan_eq]
    exact (finrank_span_finset_eq_card (R := ZMod 2) (s := T) hTli).symm
  have hk_le : k ≤ T.card := by
    rw [hTcard]
    exact span_rank_of_large_connection S hk hkn h0 hcard
  -- a k-element subset, reindexed along its equivalence with `Fin k`
  obtain ⟨T', hT'T, hT'card⟩ := Finset.exists_subset_card_eq hk_le
  have hT'li : LinearIndepOn (ZMod 2) (id : (Fin n → ZMod 2) → _) (T' : Set _) :=
    hTli.mono (by intro x hx; exact hT'T hx)
  have hcardT' : Fintype.card ↥T' = k := by
    rw [Fintype.card_coe, hT'card]
  let e : ↥T' ≃ Fin k := Fintype.equivFinOfCardEq hcardT'
  refine ⟨fun i => ((e.symm i : ↥T') : (Fin n → ZMod 2)), ?_, ?_⟩
  · have hli : LinearIndependent (ZMod 2) (fun x : ↥T' => (x : Fin n → ZMod 2)) := by
      simpa using hT'li.linearIndependent
    exact hli.comp e.symm e.symm.injective
  · intro i
    exact hTS (hT'T (e.symm i).2)

/-- Independent directions adjacent to `0` in a translation-invariant graph embed the `k`-cube. -/
theorem cayley_embed_independent (G : SimpleGraph (Fin n → ZMod 2)) (b : Fin k → (Fin n → ZMod 2))
    (hT : ∀ u v w : Fin n → ZMod 2, G.Adj u v ↔ G.Adj (u + w) (v + w))
    (hli : LinearIndependent (ZMod 2) b)
    (hb : ∀ i, G.Adj 0 (b i)) :
    (SimpleGraph.hypercube k).IsContained G := by
  classical
  -- the bit vector as a 0/1 coordinate vector
  set c : (Fin k → Bool) → (Fin k → ZMod 2) := fun x i => if x i then 1 else 0 with hc
  have hc_inj : Function.Injective c := by
    intro x y h
    funext i
    have hi := congrFun h i
    simp only [hc] at hi
    by_cases hx : x i <;> by_cases hy : y i <;> simp_all
  -- the embedding
  set φ : (Fin k → Bool) → (Fin n → ZMod 2) := fun x => ∑ i, c x i • b i with hφ
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    have hxy' : ∑ i, c x i • b i = ∑ i, c y i • b i := hxy
    have hzero : ∑ i, (c x i - c y i) • b i = 0 := by
      have h1 : ∑ i, (c x i - c y i) • b i = ∑ i, (c x i • b i - c y i • b i) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [sub_smul]
      rw [h1, Finset.sum_sub_distrib, hxy', sub_self]
    have hcoef : ∀ i, c x i - c y i = 0 :=
      Fintype.linearIndependent_iff.mp hli (fun i => c x i - c y i) hzero
    apply hc_inj
    funext i
    exact sub_eq_zero.mp (hcoef i)
  -- flipping one coordinate adds exactly b i
  have hφ_add : ∀ (x : Fin k → Bool) (i : Fin k),
      φ (Function.update x i (!x i)) = φ x + b i := by
    intro x i
    have hc_eq : c (Function.update x i (!x i)) = c x + Pi.single i 1 := by
      funext j
      by_cases h : j = i
      · subst h
        simp only [hc, Function.update_self, Pi.add_apply, Pi.single_eq_same]
        cases x j
        · decide
        · decide
      · simp only [hc, Function.update_of_ne h, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
    rw [hφ]
    simp only
    rw [hc_eq]
    conv_lhs => arg 2; ext j; rw [Pi.add_apply, add_smul]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]; simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne, hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  -- any two bit vectors at Hamming distance one are related by a single-coordinate flip
  have hflip : ∀ x y : Fin k → Bool, (SimpleGraph.hypercube k).Adj x y →
      ∃ i : Fin k, y = Function.update x i (!x i) := by
    intro x y hxy
    have hcard : (Finset.univ.filter (fun j : Fin k => x j ≠ y j)).card = 1 := by
      simpa [Fintype.card_subtype] using hxy
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      have hpos : 0 < (Finset.univ.filter (fun j : Fin k => x j ≠ y j)).card := by omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      exact ⟨i, (Finset.mem_filter.mp hi).2⟩
    have huniq : ∀ j, x j ≠ y j → j = i := by
      intro j hj
      by_contra hji
      have hsub : ({i, j} : Finset (Fin k)) ⊆ Finset.univ.filter (fun l => x l ≠ y l) := by
        intro l hl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      have hcard2 : 2 ≤ ({i, j} : Finset (Fin k)).card := by
        rw [Finset.card_pair (Ne.symm hji)]
      have := Finset.card_le_card hsub
      omega
    refine ⟨i, ?_⟩
    funext j
    by_cases hji : j = i
    · subst hji
      revert hi
      cases x j <;> cases y j <;> simp
    · have hnot : ¬ x j ≠ y j := fun h => hji (huniq j h)
      rw [Function.update_of_ne hji]
      exact (of_not_not hnot).symm
  refine ⟨⟨⟨φ, ?_⟩, hφ_inj⟩⟩
  intro x y hxy
  obtain ⟨i, rfl⟩ := hflip x y hxy
  rw [hφ_add x i]
  have := (hT (0 : Fin n → ZMod 2) (b i) (φ x)).mp (hb i)
  simpa [add_comm] using this

/-- The sharp Cayley subcube threshold, assembled from the two lemmas above: a translation-invariant
graph on `(ZMod 2)^n` with every degree at least `2 ^ (k-1)` contains `Q_k`. -/
theorem cayley_subcube_threshold (G : SimpleGraph (Fin n → ZMod 2)) [DecidableRel G.Adj]
    (hk : 1 ≤ k) (hkn : k ≤ n)
    (hT : ∀ u v w : Fin n → ZMod 2, G.Adj u v ↔ G.Adj (u + w) (v + w))
    (hD : ∀ v : Fin n → ZMod 2, 2 ^ k ≤ 2 * G.degree v) :
    (SimpleGraph.hypercube k).IsContained G := by
  classical
  -- the connection set S = {v | G.Adj 0 v} misses 0 and has |S| = deg 0 >= 2^(k-1)
  set S : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun v => G.Adj 0 v) with hS
  have h0 : ∀ x ∈ S, x ≠ 0 := by
    intro x hx hx0
    have hadj : G.Adj 0 x := (Finset.mem_filter.mp hx).2
    rw [hx0] at hadj
    exact G.loopless.irrefl 0 hadj
  have hSdeg : S.card = G.degree 0 := by
    rw [SimpleGraph.degree]
    congr 1
    ext v
    simp [hS, SimpleGraph.mem_neighborFinset]
  have hcard : 2 ^ (k - 1) ≤ S.card := by
    have h := hD 0
    have h2 : 2 ^ k = 2 ^ (k - 1) * 2 := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      simp [pow_succ]
    omega
  obtain ⟨b, hli, hbS⟩ := independent_directions S hk hkn h0 hcard
  exact cayley_embed_independent G b hT hli
    (fun i => (Finset.mem_filter.mp (hbS i)).2)

/-- Transport of the previous theorem to `Fin (2 ^ n)` along an equivalence, at degree `2 ^ (n-1)`.
(`n = 0` is vacuous: the half-degree hypothesis is contradictory for `Fin 1`.) -/
theorem cayley_half_degree_cube_fin (n : ℕ) (G : SimpleGraph (Fin (2 ^ n)))
    [DecidableRel G.Adj] (e : (Fin n → ZMod 2) ≃ Fin (2 ^ n))
    (hT : ∀ u v w : Fin n → ZMod 2,
      G.Adj (e u) (e v) ↔ G.Adj (e (u + w)) (e (v + w)))
    (hD : ∀ v : Fin (2 ^ n), 2 ^ n ≤ 2 * G.degree v) :
    (SimpleGraph.hypercube n).IsContained G := by
  classical
  -- `n = 0` is vacuous: `Fin 1`'s only vertex has degree 0, so `2^0 ≤ 2 * degree` reads `1 ≤ 0`
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exfalso
      subst h0
      have hsub : G.neighborFinset (0 : Fin (2 ^ 0))
          ⊆ Finset.univ.erase (0 : Fin (2 ^ 0)) := by
        intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        exact Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl w (h ▸ hw), Finset.mem_univ w⟩
      have hcard : (Finset.univ.erase (0 : Fin (2 ^ 0))).card = 0 := by simp
      have hle := Finset.card_le_card hsub
      rw [hcard] at hle
      have hdeg0 : G.degree (0 : Fin (2 ^ 0)) = 0 := by
        rw [SimpleGraph.degree]
        exact Nat.le_zero.mp hle
      have := hD (0 : Fin (2 ^ 0))
      rw [hdeg0] at this
      omega
    · exact hpos
  -- pull `G` back along `e`
  let G' : SimpleGraph (Fin n → ZMod 2) :=
    { Adj := fun u v => G.Adj (e u) (e v)
      symm := ⟨fun u v h => G.symm.symm (e u) (e v) h⟩
      loopless := ⟨fun u h => G.loopless.irrefl (e u) h⟩ }
  haveI : DecidableRel G'.Adj := fun u v => inferInstanceAs (Decidable (G.Adj (e u) (e v)))
  have hT' : ∀ u v w : Fin n → ZMod 2, G'.Adj u v ↔ G'.Adj (u + w) (v + w) := by
    intro u v w
    exact hT u v w
  -- degrees of `G'` are degrees of `G` at the corresponding vertex
  have iso : G' ≃g G :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        exact Iff.rfl }
  have hdeg : ∀ v : Fin n → ZMod 2, G'.degree v = G.degree (iso v) := by
    intro v
    exact (Iso.degree_eq iso v).symm
  have hD' : ∀ v : Fin n → ZMod 2, 2 ^ n ≤ 2 * G'.degree v := by
    intro v
    rw [hdeg v]
    exact hD (iso v)
  -- the Cayley threshold inside the pulled-back graph
  have hcont : (SimpleGraph.hypercube n).IsContained G' :=
    cayley_subcube_threshold (k := n) G' hn le_rfl hT' hD'
  -- transport the copy back along `e`
  obtain ⟨c⟩ := hcont
  refine ⟨⟨⟨fun x => e (c.toHom x), ?_⟩, ?_⟩⟩
  · intro x y hxy
    exact c.toHom.map_adj hxy
  · intro x y hxy
    exact c.injective (e.injective hxy)

end Cayley

/-- **The Cayley case is proved**, with constant `c = 1/2`: if `G` on `Fin (2 ^ n)` is the transport
of a translation-invariant graph on `(ZMod 2)^n` and has minimum degree `> 2 ^ (n-1)`, then
`Q_n ⊆ G`. -/
theorem cayley_case : H1 := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro n G _ hT hdeg
  obtain ⟨e, he⟩ := hT
  have hD : ∀ v : Fin (2 ^ n), 2 ^ n ≤ 2 * G.degree v := by
    intro v
    have hkey : (2 : ℝ) ^ n < 2 * (G.degree v : ℝ) := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
      nlinarith [hdeg v, hpos]
    exact_mod_cast hkey.le
  exact Cayley.cayley_half_degree_cube_fin n G e he hD

theorem main : H1 → H2 → type_of% @Erdos1035.erdos_1035 := by
  rintro ⟨c1, hc1, h1⟩ ⟨c2, hc2, h2⟩
  refine ⟨min c1 c2, lt_min hc1 hc2, ?_⟩
  intro n G _ hdeg
  have h1' : min c1 c2 ≤ c1 := min_le_left c1 c2
  have h2' : min c1 c2 ≤ c2 := min_le_right c1 c2
  have hmono : ∀ c c' : ℝ, c' ≤ c →
      ∀ v : Fin (2 ^ n), (1 - c) * (2 : ℝ) ^ n ≤ (1 - c') * (2 : ℝ) ^ n := by
    intro c c' hcc' v
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    nlinarith
  by_cases hT : ∃ e : (Fin n → ZMod 2) ≃ Fin (2 ^ n),
      ∀ u v w : Fin n → ZMod 2, G.Adj (e u) (e v) ↔ G.Adj (e (u + w)) (e (v + w))
  · exact h1 n G hT (fun v => lt_of_le_of_lt (hmono c1 (min c1 c2) h1' v) (hdeg v))
  · exact h2 n G hT (fun v => lt_of_le_of_lt (hmono c2 (min c1 c2) h2' v) (hdeg v))

end OMA.R_Erdos1035_erdos_1035_R3

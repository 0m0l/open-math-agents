import OMAReductions.R_Erdos85_erdos_85_R1

/-
# Erdős 85. Isolating the last even deletion size

Credit: @lastguru-net.

The first hypothesis is a uniform interpolation theorem, with no minimality
or earlier-witness assumptions. In the triangular obstruction of @desenyon's
parent reduction one may cut through a matched pair and repair the exposed
vertex by switching edges. The repair needs a second surviving neighbor of
the center. The second hypothesis handles degrees that are powers of
four when the first record falls in the known interval or the
components of pairs with no common neighbor are independent. The
third handles the remaining exceptional first records.
We also use a second center to handle the endpoint
when all three-edge paths from one center to the other pass through one
matched pair. Compare the distant pair in PR 246090 and the final drop
in PR 299661.
-/

namespace OMA.R_Erdos85_erdos_85_R1_H2_R2

open SimpleGraph Filter Finset
open scoped Classical

open OMA.R_Erdos85_erdos_85_R1

-- The common-neighbor lemma is from @desenyon.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ec680b8668bded56413ca6a33474d7518c5a700d/reductions/Erdos85.erdos_85.R1.lean
lemma sw_unique_common {V : Type*} (G : SimpleGraph V) (hG : ¬ cycleGraph 4 ⊑ G)
    {v x a b : V} (hvx : v ≠ x) (hva : G.Adj v a) (hxa : G.Adj x a)
    (hvb : G.Adj v b) (hxb : G.Adj x b) : a = b := by
  by_contra hab
  let p : Fin 4 → V := ![v, a, x, b]
  have hpair : ∀ i j : Fin 4, p i = p j → i = j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [p, hvx, hvx.symm, hab, Ne.symm hab,
      hva.ne, hva.ne.symm, hxa.ne, hxa.ne.symm, hvb.ne, hvb.ne.symm, hxb.ne, hxb.ne.symm]
  apply hG
  refine ⟨⟨⟨p, ?_⟩, fun {i j} => hpair i j⟩⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact hva | exact hva.symm | exact hxa | exact hxa.symm
    | exact hvb | exact hvb.symm | exact hxb | exact hxb.symm
    | exact False.elim ((by decide : ¬ _) hij)

lemma dropped {M : ℕ} (G : SimpleGraph (Fin M)) (D : Finset (Fin M)) (w : (↑(univ \ D : Finset (Fin M)) : Set (Fin M))) :
    (G.induce (↑(univ \ D : Finset (Fin M)) : Set (Fin M))).degree w +
      (G.neighborFinset w.val ∩ D).card = G.degree w.val := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree G w.val,
    ← card_sdiff_add_card_inter (G.neighborFinset w.val) D]
  congr 1
  apply Finset.card_bij (fun z _ => z.val)
  · intro z hz
    exact mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr ((mem_neighborFinset _ w z).mp hz),
      (mem_sdiff.mp z.property).2⟩
  · intro z hz u hu he
    exact Subtype.ext he
  · intro u hu
    obtain ⟨h, hd⟩ := mem_sdiff.mp hu
    exact ⟨⟨u, mem_sdiff.mpr ⟨mem_univ _, hd⟩⟩,
      (mem_neighborFinset _ _ _).mpr ((G.mem_neighborFinset _ _).mp h), rfl⟩

lemma realize {V : Type} [Fintype V] {n d : ℕ} (hc : Fintype.card V = n) (hn : 0 < n)
    (H : SimpleGraph V) (hf : ¬ cycleGraph 4 ⊑ H) (hd : ∀ w, d ≤ H.degree w) :
    ∃ G : SimpleGraph (Fin n), ¬ cycleGraph 4 ⊑ G ∧ d ≤ G.minDegree := by
  let e := (Fintype.equivFinOfCardEq hc).symm
  let G := H.comap e
  let f : G ≃g H := SimpleGraph.Iso.comap e H
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨G, fun h => hf (h.trans ⟨f.toCopy⟩), G.le_minDegree_of_forall_le_degree d ?_⟩
  intro x
  exact (hd (f x)).trans_eq (f.degree_eq x)

-- Credit: @desenyon for even_degree_of_triangles.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ec680b8668bded56413ca6a33474d7518c5a700d/reductions/Erdos85.erdos_85.R1.lean
private lemma even_degree_of_triangles {M : ℕ} (G : SimpleGraph (Fin M))
    (hG : ¬ cycleGraph 4 ⊑ G) (triangles : ∀ v a, G.Adj v a → ∃ x, G.Adj v x ∧ G.Adj x a)
    (v : Fin M) : Even (G.degree v) := by
  classical
  let L := G.induce (G.neighborSet v)
  have unit (a : G.neighborSet v) : L.degree a = 1 := by
    apply degree_eq_one_iff_existsUnique_adj.mpr
    obtain ⟨x, hvx, hxa⟩ := triangles v a a.property
    refine ⟨⟨x, hvx⟩, hxa.symm, ?_⟩
    intro y hy
    exact Subtype.ext (sw_unique_common G hG (G.ne_of_adj a.property) y.property hy hvx hxa.symm)
  have hsum := L.sum_degrees_eq_twice_card_edges
  rw [← G.card_neighborSet_eq_degree v]
  exact ⟨L.edgeFinset.card, by simpa [unit, two_mul] using hsum⟩

/-- Delete two distant vertices and the first neighborhood except for a matched pair. -/
private lemma far_cut {M d : ℕ} (G : SimpleGraph (Fin M))
    (hf : ¬ cycleGraph 4 ⊑ G) (reg : G.IsRegularOfDegree (d + 1))
    (v z i j : Fin M) (hvz : v ≠ z) (hn : ¬ G.Adj v z)
    (hcommon : ∀ b, G.Adj v b → G.Adj z b → False)
    (hvi : G.Adj v i) (hvj : G.Adj v j) (hij : G.Adj i j)
    (hshort : ∀ a b, G.Adj v a → G.Adj a b → G.Adj b z → a = i ∨ a = j) :
    ∃ D : Finset (Fin M), D.card = d + 1 ∧
      ∀ w : Fin M, w ∉ D → (G.neighborFinset w ∩ D).card ≤ 1 := by
  let A := ((G.neighborFinset v).erase i).erase j
  have memA (a) : a ∈ A ↔ a ≠ j ∧ a ≠ i ∧ G.Adj v a := by
    simp only [A, mem_erase, mem_neighborFinset]
  have hi := (G.mem_neighborFinset v i).mpr hvi
  have hj : j ∈ (G.neighborFinset v).erase i :=
    mem_erase.mpr ⟨hij.ne.symm, (G.mem_neighborFinset v j).mpr hvj⟩
  have hc : A.card + 2 = d + 1 := by
    unfold A
    have := card_pos.mpr ⟨j, hj⟩
    rw [card_erase_of_mem hi, card_neighborFinset_eq_degree, reg.degree_eq] at this
    rw [card_erase_of_mem hj, card_erase_of_mem hi, card_neighborFinset_eq_degree, reg.degree_eq]
    omega
  have vz : v ∉ insert z A := by simp [hvz, memA]
  have za : z ∉ A := by simp [memA, hn]
  let D := insert v (insert z A)
  refine ⟨D, ?_, ?_⟩
  · unfold D
    rw [card_insert_of_notMem vz, card_insert_of_notMem za]
    exact hc
  intro w hw
  have wv : w ≠ v := fun h => hw (h ▸ mem_insert_self ..)
  have wa : w ∉ A := fun h => hw (mem_insert_of_mem (mem_insert_of_mem h))
  have split (a) (ha : a ∈ G.neighborFinset w ∩ D) :
      a = v ∧ G.Adj v w ∨ a = z ∧ G.Adj z w ∨
      a ≠ j ∧ a ≠ i ∧ G.Adj v a ∧ G.Adj w a := by
    obtain ⟨h, r⟩ := mem_inter.mp ha
    have e := (G.mem_neighborFinset _ _).mp h
    rcases mem_insert.mp r with rfl | r
    · exact .inl ⟨rfl, e.symm⟩
    rcases mem_insert.mp r with rfl | r
    · exact .inr (.inl ⟨rfl, e.symm⟩)
    obtain ⟨h₁,h₂,h₃⟩ := (memA _).mp r
    exact .inr (.inr ⟨h₁,h₂,h₃,e⟩)
  apply card_le_one.mpr
  intro a ha b hb
  by_cases hvw : G.Adj v w
  · have onlyV (c) (h : c ∈ G.neighborFinset w ∩ D) : c = v := by
      rcases split c h with ⟨r, _⟩ | ⟨_, e⟩ | ⟨cj, ci, vc, wc⟩
      · exact r
      · exact (hcommon w hvw e).elim
      have wi : w = i ∨ w = j := by
        by_contra! h
        exact wa ((memA w).mpr ⟨h.2, h.1, hvw⟩)
      rcases wi with rfl | rfl
      · exact (cj (sw_unique_common G hf hvw.ne vc wc hvj hij)).elim
      · exact (ci (sw_unique_common G hf hvw.ne vc wc hvi hij.symm)).elim
    exact (onlyV a ha).trans (onlyV b hb).symm
  by_cases hzw : G.Adj z w
  · have onlyZ (c) (h : c ∈ G.neighborFinset w ∩ D) : c = z := by
      rcases split c h with ⟨_, e⟩ | ⟨r, _⟩ | ⟨cj, ci, vc, wc⟩
      · exact (hvw e).elim
      · exact r
      exact ((hshort c w vc wc.symm hzw.symm).elim ci cj).elim
    exact (onlyZ a ha).trans (onlyZ b hb).symm
  have both (c) (h : c ∈ G.neighborFinset w ∩ D) : G.Adj v c ∧ G.Adj w c := by
    rcases split c h with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, vc, wc⟩
    · exact (hvw e).elim
    · exact (hzw e).elim
    exact ⟨vc, wc⟩
  exact sw_unique_common G hf wv.symm (both a ha).1 (both a ha).2 (both b hb).1 (both b hb).2

/-- If the endpoint fails, the next degree record is far away.
A higher minimum degree within the parent deletion interval of M+1
would force the odd degree d+2 to be even. -/
private lemma next_record {d M : ℕ} (hodd : Odd d)
    (hfirst : ∀ j < M, Erdos85.f j ≤ d + 1)
    (hM : Erdos85.f M = d + 2) (hdrop : Erdos85.f (M+1) ≤ d + 1) :
    ∀ j ≤ M + d + 4, Erdos85.f j ≤ d + 2 := by
  intro j hj
  by_cases h : j < M
  · have := hfirst j h
    omega
  by_cases e : j = M
  · exact e.symm ▸ hM.le
  by_cases e' : j = M + 1
  · rw [e']
    omega
  by_contra! hhigh
  obtain ⟨G, hf, hg⟩ := lt_threshold_iff.mp hhigh
  obtain ⟨_, reg, tri⟩ := obstruction (Nat.succ_pos M) (by omega) (by omega) hdrop G hf hg
  let v : Fin j := ⟨0, by omega⟩
  obtain ⟨k, hk⟩ := even_degree_of_triangles G hf tri v
  rw [reg v] at hk
  obtain ⟨b, hb⟩ := hodd
  omega

/-- Drop at most d vertices at the cost of one unit of minimum degree. -/
def H1 : Prop :=
  ∀ n d M : ℕ, 0 < n → n < M → M ≤ n + d →
    d + 1 < Erdos85.f M → d < Erdos85.f n

/-- At powers of four use the square-field window or an independent
component partition for the missing common-neighbor relation. -/
def H2 : Prop :=
  ∀ k D M : ℕ, 0 < k → D = (2^k)^2 →
    (∀ j < M, Erdos85.f j ≤ D) →
    ∀ G : SimpleGraph (Fin M), ¬ cycleGraph 4 ⊑ G → D ≤ G.minDegree →
      (D^2 - 2^k ≤ M ∨ ∀ x y, G.Adj x y →
        ¬ Relation.ReflTransGen (fun u v => u = v ∨ ¬∃ z, G.Adj u z ∧ G.Adj v z) x y) →
      D - 1 < Erdos85.f (M - D)

/-- Only the order M-(d+1) remains. The first record at M is followed by
an immediate drop and a gap to the next record. At powers of four every
first witness must occur below the window and have an edge internal
to a component of the missing-pair graph. Between any two distant
vertices there must be length-three paths through different matched pairs
in the neighborhood of the first vertex. -/
def H3 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ d M : ℕ, M = n + d + 1 → Odd d →
    (∀ j < M, Erdos85.f j ≤ d + 1) → Erdos85.f M = d + 2 →
    Erdos85.f (n - 1) = d + 1 →
    (∀ j, n < j → j < M → Erdos85.f j = d + 1) →
    Erdos85.f (M + 1) ≤ d + 1 → (∀ j ≤ M + d + 4, Erdos85.f j ≤ d + 2) →
    (∀ G : SimpleGraph (Fin M), ¬ cycleGraph 4 ⊑ G → d + 1 ≤ G.minDegree →
      G.IsRegularOfDegree (d + 1) ∧ (∀ v a, G.Adj v a → ∃ x, G.Adj v x ∧ G.Adj x a) ∧
      (∀ k : ℕ, 0 < k → d + 1 = (2^k)^2 →
        M < (d + 1)^2 - 2^k ∧ ∃ x y, G.Adj x y ∧
          Relation.ReflTransGen (fun u v => u = v ∨ ¬∃ z, G.Adj u z ∧ G.Adj v z) x y) ∧
      ∀ v z, v ≠ z → ¬ G.Adj v z → (∀ b, G.Adj v b → G.Adj z b → False) →
        ∀ i j, G.Adj v i → G.Adj v j → G.Adj i j →
          ∃ a b, G.Adj v a ∧ G.Adj a b ∧ G.Adj b z ∧ a ≠ i ∧ a ≠ j) →
    d < Erdos85.f n

theorem main : H1 → H2 → H3 → OMA.R_Erdos85_erdos_85_R1.H2 := by
  rintro hinterval hsquare ⟨N, hend⟩
  refine ⟨N + 2, ?_⟩
  intro n hn d M _ hlt hnear hev hodd hhigh hfirst hall
  apply lt_threshold_iff.mp
  by_cases h : M ≤ n + d
  · exact hinterval n d M (by omega) hlt h hhigh
  obtain ⟨a, ha⟩ := hev
  obtain ⟨b, hb⟩ := hodd
  have hM : M = n + d + 1 := by omega
  have hrec : Erdos85.f M = d + 2 := by
    by_contra hne
    have hi := hinterval (M-1) (d+1) M (by omega) (by omega) (by omega) (by omega)
    have := hfirst (M-1) (by omega)
    omega
  have hleft : Erdos85.f (n-1) = d+1 := by
    have hu := hfirst (n-1) (by omega)
    by_contra hne
    obtain ⟨G, hf, hg⟩ := lt_threshold_iff.mp hhigh
    obtain ⟨k, hk⟩ := (obstruction (n := n-1) (d := d) (by omega) (by omega)
      (by omega) (by omega) G hf hg).1
    omega
  have flat (j) (hj : n < j) (hj' : j < M) : Erdos85.f j = d + 1 := by
    have hl := hinterval j d M (by omega) hj' (by omega) hhigh
    have hu := hfirst j hj'
    omega
  by_contra! hlow
  have hdrop : Erdos85.f (M+1) ≤ d + 1 := by
    by_contra! hh
    obtain ⟨G, hf, hg⟩ := lt_threshold_iff.mp hh
    obtain ⟨k, hk⟩ := (obstruction (by omega) (by omega) (by omega) hlow G hf hg).1
    omega
  have ho : Odd d := ⟨b, hb⟩
  apply hlow.not_gt
  refine hend n (by omega) d M hM ho hfirst hrec hleft flat hdrop
    (next_record ho hfirst hrec hdrop) ?_
  intro G hf hg
  obtain ⟨reg, tri⟩ := hall G hf hg
  refine ⟨reg, tri, ?_, ?_⟩
  · intro k hk he
    have impossible := mt (hsquare k (d+1) M hk he hfirst G hf hg)
      (by rw [show M-(d+1) = n by omega, show d+1-1 = d by omega]; exact hlow.not_gt)
    obtain ⟨small, linked⟩ := not_or.mp impossible
    refine ⟨Nat.lt_of_not_ge small, ?_⟩
    by_contra no_edge
    exact linked fun x y hxy hpath => no_edge ⟨x, y, hxy, hpath⟩
  intro v z hvz hnv hcm i j hi hj hij
  by_contra hnone
  have hshort (x y) (hx : G.Adj v x) (hxy : G.Adj x y) (hy : G.Adj y z) :
      x = i ∨ x = j :=
    or_iff_not_imp_left.mpr fun hxi => by
      by_contra hxj
      exact hnone ⟨x, y, hx, hxy, hy, hxi, hxj⟩
  obtain ⟨D, hc, hdeg⟩ := far_cut G hf reg v z i j hvz hnv hcm hi hj hij hshort
  let U := (↑(univ \ D : Finset (Fin M)) : Set (Fin M))
  have cardU : Fintype.card U = n := by
    change Fintype.card (↥(univ \ D : Finset (Fin M))) = n
    rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ D), card_univ, Fintype.card_fin, hc]
    omega
  let J := G.induce U
  let emb : J ↪g G := SimpleGraph.Embedding.comap (.subtype (· ∈ U)) G
  apply hlow.not_gt
  apply lt_threshold_iff.mpr
  refine realize cardU (by omega) J (fun h => hf (h.trans ⟨emb.toCopy⟩)) ?_
  intro w
  have hdeg' := hdeg w.val (mem_sdiff.mp w.property).2
  have hh : J.degree w + (G.neighborFinset w.val ∩ D).card = d+1 :=
    (dropped G D w).trans (reg w.val)
  change d ≤ J.degree w
  omega

end OMA.R_Erdos85_erdos_85_R1_H2_R2

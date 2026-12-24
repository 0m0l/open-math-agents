import OMAReductions.R_Erdos85_erdos_85_R1_H2_R1
import Mathlib

/- The two-vertex deletion case follows from the finite friendship theorem.
For general even deletions, choose two centers with no walk of length at most
three and remove them together with an even selection of neighbors of one
center. This leaves exactly the diameter-three case and deletion sizes at
least four. The first unresolved size and the remaining sizes are separated.
Matched-neighborhood selection and induced-subgraph relabeling are taken
from @desenyon's first Erdős 85 reduction. The modular-trace proof of the
regular friendship obstruction is due to @Salofe (PR 6825, Erdős 552).
-/

namespace OMA.R_Erdos85_erdos_85_R1_H2_R1_H1_R1
open SimpleGraph Filter Finset OMA.R_Erdos85_erdos_85_R1
open scoped Classical

private lemma unique_common {V : Type*} (G : SimpleGraph V) (hG : ¬ cycleGraph 4 ⊑ G)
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

/-- A matching together with isolated vertices has a union of components of every
even size up to its order. -/
private lemma even_selection {V : Type*} (G : SimpleGraph V)
    (T : Finset V) (matching : ∀ x ∈ T, ∀ a ∈ T, ∀ b ∈ T,
      G.Adj x a → G.Adj x b → a = b)
    (r : ℕ) (hsize : 2 * r ≤ T.card) :
    ∃ S ⊆ T, S.card = 2 * r ∧ ∀ x ∈ T, x ∉ S → ∀ y ∈ S, ¬ G.Adj x y := by
  classical
  induction r generalizing T with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ r ih =>
    obtain ⟨a, ha, b, hb, hab, hclosed⟩ :
        ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧
          ∀ x ∈ T, x ≠ a → x ≠ b → ¬ G.Adj x a ∧ ¬ G.Adj x b := by
      by_cases hedge : ∃ a ∈ T, ∃ b ∈ T, G.Adj a b
      · obtain ⟨a, ha, b, hb, e⟩ := hedge
        exact ⟨a, ha, b, hb, e.ne, fun x hx hxa hxb =>
          ⟨fun h => hxb (matching a ha x hx b hb h.symm e),
           fun h => hxa (matching b hb x hx a ha h.symm e.symm)⟩⟩
      · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
        exact ⟨a, ha, b, hb, hab, fun x hx _ _ =>
          ⟨fun h => hedge ⟨x,hx,a,ha,h⟩, fun h => hedge ⟨x,hx,b,hb,h⟩⟩⟩
    let U := (T.erase a).erase b
    have hb' : b ∈ T.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
    have hcard : U.card + 2 = T.card := by
      dsimp [U]
      rw [card_erase_of_mem hb', card_erase_of_mem ha]
      omega
    have hUT : U ⊆ T := (erase_subset ..).trans (erase_subset ..)
    obtain ⟨S, hS, hc, hs⟩ := ih U
      (fun x hx a ha b hb => matching x (hUT hx) a (hUT ha) b (hUT hb)) (by omega)
    have haS : a ∉ S := by intro h; simpa [U] using hS h
    have hbS : b ∉ S := by intro h; simpa [U] using hS h
    refine ⟨insert a (insert b S), ?_, ?_, ?_⟩
    · exact insert_subset ha (insert_subset hb (hS.trans hUT))
    · simp [hab, haS, hbS, hc, Nat.mul_succ]
    · intro x hx hxout y hy
      simp only [mem_insert, not_or] at hxout
      obtain ⟨hxa, hxb, hxs⟩ := hxout
      have hxU : x ∈ U := by simp [U, hxa, hxb, hx]
      rcases mem_insert.mp hy with rfl | hy
      · exact (hclosed x hx hxa hxb).1
      rcases mem_insert.mp hy with rfl | hy
      · exact (hclosed x hx hxa hxb).2
      · exact hs x hxU hxs y hy

/-- Relabel the induced graph on the retained vertices and retain the degree
bound measured there. -/
private lemma realize_induced {M n d : ℕ} (G : SimpleGraph (Fin M))
    (hG : ¬ cycleGraph 4 ⊑ G) (R : Finset (Fin M)) (hn : 0 < n) (hc : R.card = n)
    (hd : ∀ x ∈ R, d ≤ ((G.neighborFinset x) ∩ R).card) : d < Erdos85.f n := by
  classical
  have hc' : Fintype.card R = n := by simpa using hc
  let e := (Fintype.equivFinOfCardEq hc').symm
  let I := G.induce (R : Set (Fin M))
  let H := I.comap e
  let iso : H ≃g I := SimpleGraph.Iso.comap e I
  let emb : I ↪g G := SimpleGraph.Embedding.comap (.subtype (· ∈ R)) G
  apply lt_threshold_iff.mpr
  refine ⟨H, fun h => hG ((h.trans ⟨iso.toCopy⟩).trans ⟨emb.toCopy⟩), ?_⟩
  have : NeZero n := ⟨by omega⟩
  apply H.le_minDegree_of_forall_le_degree
  intro x
  let U := G.neighborFinset (e x).1 ∩ R
  let liftNeighbor (z : U) : H.neighborSet x := by
    let w : R := ⟨z.1, (mem_inter.mp z.property).2⟩
    refine ⟨e.symm w, ?_⟩
    change G.Adj (e x).1 (e (e.symm w)).1
    rw [e.apply_symm_apply]
    exact (G.mem_neighborFinset _ _).mp (mem_inter.mp z.property).1
  have inj : Function.Injective liftNeighbor := by
    intro a b hab
    apply Subtype.ext
    simpa [liftNeighbor] using congrArg (fun w : H.neighborSet x => (e w.1).1) hab
  calc
    d ≤ U.card := hd (e x) (e x).property
    _ = Fintype.card U := (Fintype.card_coe U).symm
    _ ≤ Fintype.card (H.neighborSet x) := Fintype.card_le_of_injective liftNeighbor inj
    _ = H.degree x := H.card_neighborSet_eq_degree x

/-- Removing both centers and an even selection of matched neighbors of the
first center costs each remaining vertex at most one incident edge. -/
theorem remote_delete {M n d k : ℕ} (G : SimpleGraph (Fin M))
    (hG : ¬ cycleGraph 4 ⊑ G) (hg : d+1 ≤ G.minDegree) (hn : 0 < n)
    (hM : M = n+2*k+2) (v w : Fin M) (hdist : (v ≠ w ∧ ¬ G.Adj v w ∧ (∀ x, G.Adj v x → ¬ G.Adj x w) ∧ ∀ a x, G.Adj v a → G.Adj a x → ¬ G.Adj x w))
    (hk : 2*k ≤ G.degree v) : d < Erdos85.f n := by
  classical
  rcases hdist with ⟨hvw, hnedge, htwo, hthree⟩
  have matching : ∀ x ∈ G.neighborFinset v, ∀ a ∈ G.neighborFinset v,
      ∀ b ∈ G.neighborFinset v, G.Adj x a → G.Adj x b → a = b := by
    intro x hx a ha b hb hxa hxb
    exact unique_common G hG ((G.mem_neighborFinset _ _).mp hx).ne
      ((G.mem_neighborFinset _ _).mp ha) hxa ((G.mem_neighborFinset _ _).mp hb) hxb
  obtain ⟨S,hS,hcard,hcut⟩ := even_selection G (G.neighborFinset v) matching k
    (by simpa using hk)
  have adjacent {y} (hy : y ∈ S) : G.Adj v y := (G.mem_neighborFinset _ _).mp (hS hy)
  let D := insert w (insert v S)
  let R := univ \ D
  have hvS : v ∉ S := fun h => G.irrefl (adjacent h)
  have hwS : w ∉ S := fun h => hnedge (adjacent h)
  have hD : D.card = 2*k+2 := by simp [D,hvw.symm,hwS,hvS,hcard]
  have hR : R.card = n := by simp [R,Finset.card_sdiff_of_subset,hD,hM]
  apply realize_induced G hG R hn hR
  intro x hx
  have hxD := (mem_sdiff.mp hx).2
  have hxv : x ≠ v := fun heq => hxD (heq ▸ mem_insert_of_mem (mem_insert_self ..))
  have hxS : x ∉ S := fun h => hxD (mem_insert_of_mem (mem_insert_of_mem h))
  let A := G.neighborFinset x
  have hSingle : (A ∩ D).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨hxa,haD⟩ := mem_inter.mp ha
    obtain ⟨hxb,hbD⟩ := mem_inter.mp hb
    have ea : G.Adj x a := (G.mem_neighborFinset _ _).mp hxa
    have eb : G.Adj x b := (G.mem_neighborFinset _ _).mp hxb
    have side {y} (hy : y ∈ S) (exy : G.Adj x y) : ¬ G.Adj x v := by
      intro exv
      exact hcut x ((G.mem_neighborFinset _ _).mpr exv.symm) hxS y hy exy
    rcases mem_insert.mp haD with rfl | haD
    · rcases mem_insert.mp hbD with rfl | hbD
      · rfl
      · rcases mem_insert.mp hbD with rfl | hbS
        · exact (htwo x eb.symm ea).elim
        · exact (hthree _ _ (adjacent hbS) eb.symm ea).elim
    · rcases mem_insert.mp haD with rfl | haS
      · rcases mem_insert.mp hbD with rfl | hbD
        · exact (htwo x ea.symm eb).elim
        · rcases mem_insert.mp hbD with rfl | hbS
          · rfl
          · exact (side hbS eb ea).elim
      · rcases mem_insert.mp hbD with rfl | hbD
        · exact (hthree _ _ (adjacent haS) ea.symm eb).elim
        · rcases mem_insert.mp hbD with rfl | hbS
          · exact (side haS ea eb).elim
          · exact unique_common G hG hxv.symm (adjacent haS) ea (adjacent hbS) eb
  have parts : A.card = (A ∩ R).card + (A ∩ D).card := by
    have eqR : A ∩ R = A \ D := by ext; simp [R]
    rw [eqR,card_sdiff_add_card_inter]
  have hmin : d+1 ≤ A.card := hg.trans (G.minDegree_le_degree x)
  change d ≤ (A ∩ R).card
  omega

/-- Thus a failure in the full allowed even interval forces every vertex pair
of every extremal witness to be joined by a walk of length at most three. -/
theorem short_walk_obstruction {M n d : ℕ} (G : SimpleGraph (Fin M))
    (hG : ¬ cycleGraph 4 ⊑ G) (hg : d+1 ≤ G.minDegree) (hn : 0 < n)
    (hlt : n < M) (hnear : M ≤ n+d+2) (heven : Even (M-n))
    (hmiss : Erdos85.f n ≤ d) : ∀ v w, ¬ (v ≠ w ∧ ¬ G.Adj v w ∧ (∀ x, G.Adj v x → ¬ G.Adj x w) ∧ ∀ a x, G.Adj v a → G.Adj a x → ¬ G.Adj x w) := by
  rintro v w hdist
  obtain ⟨t,ht⟩ := heven
  let k := t-1
  have hM : M = n+2*k+2 := by dsimp only [k]; omega
  have hk : 2*k ≤ G.degree v := by
    have hmin := hg.trans (G.minDegree_le_degree v)
    omega
  exact hmiss.not_gt (remote_delete G hG hg hn hM v w hdist hk)

theorem no_friendship {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hreg : ∀ v, G.degree v = d)
    (hone : ∀ u w, u ≠ w → ((G.neighborFinset u).filter (fun x => G.Adj x w)).card = 1)
    (hN : N = d * (d - 1) + 1) (hd : 3 ≤ d) : False := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show d - 1 ≠ 1 by omega)
  have := Fact.mk hp
  have hd1 : ((d - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpd
  have hdeq : (d : ZMod p) = 1 := by
    have : d = (d - 1) + 1 := by omega
    rw [this, Nat.cast_add, hd1, Nat.cast_one, zero_add]
  have hAA : G.adjMatrix (ZMod p) * G.adjMatrix (ZMod p) = Matrix.of fun _ _ => 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [adjMatrix_mul_self_apply_self, hreg]
      simp [hdeq]
    · rw [adjMatrix_mul_apply]
      simp only [adjMatrix_apply]
      rw [Finset.sum_boole, hone i j hij]
      simp
  have hAJ : G.adjMatrix (ZMod p) * (Matrix.of fun _ _ => (1 : ZMod p)) =
      Matrix.of fun _ _ => 1 := by
    ext i j
    rw [adjMatrix_mul_apply]
    simp only [Matrix.of_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [card_neighborFinset_eq_degree, hreg, hdeq]
  have hpow : ∀ k : ℕ, G.adjMatrix (ZMod p) ^ (k + 2) = Matrix.of fun _ _ => 1 := by
    intro k
    induction k with
    | zero => rw [zero_add, pow_two, hAA]
    | succ k ih => rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ', ih, hAJ]
  have htr : Matrix.trace (G.adjMatrix (ZMod p) ^ p) = 0 := by
    rw [ZMod.trace_pow_card, trace_adjMatrix, zero_pow hp.ne_zero]
  obtain ⟨k, hk⟩ : ∃ k, p = k + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  have hAp := hpow k
  rw [← hk] at hAp
  rw [hAp] at htr
  have htrJ : Matrix.trace (Matrix.of fun _ _ => (1 : ZMod p) : Matrix (Fin N) (Fin N) (ZMod p))
      = (N : ZMod p) := by
    simp [Matrix.trace]
  rw [htrJ, hN] at htr
  push_cast at htr
  rw [hd1, mul_zero, zero_add] at htr
  exact one_ne_zero htr

/-- Two vertices with no common neighbor can be deleted at a cost of at most
one incident edge per remaining vertex. -/
theorem delete_pair {M n d : ℕ} (G : SimpleGraph (Fin M)) (hfree : ¬ cycleGraph 4 ⊑ G)
    (hdeg : d+1 ≤ G.minDegree) (hn : 0 < n) (hM : M = n+2)
    {u v : Fin M} (hne : u ≠ v) (hsep : ¬ ∃ w, G.Adj u w ∧ G.Adj w v) :
    d < Erdos85.f n := by
  classical
  let D : Finset (Fin M) := {u,v}
  let R := univ \ D
  have hD : D.card = 2 := Finset.card_pair hne
  have hR : R.card = n := by simp [R, Finset.card_sdiff_of_subset, hD, hM]
  apply realize_induced G hfree R hn hR
  intro x _
  let A := G.neighborFinset x
  have split : A.card = (A ∩ R).card + (A ∩ D).card := by
    have heq : A ∩ R = A \ D := by ext; simp [R]
    rw [heq, Finset.card_sdiff_add_card_inter]
  have small : (A ∩ D).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha, hd⟩ := Finset.mem_inter.mp ha
    obtain ⟨hb, he⟩ := Finset.mem_inter.mp hb
    have ha' := (G.mem_neighborFinset x a).mp ha
    have hb' := (G.mem_neighborFinset x b).mp hb
    simp only [D, mem_insert, mem_singleton] at hd he
    rcases hd with rfl|rfl <;> rcases he with rfl|rfl
    · rfl
    · exact False.elim (hsep ⟨x,ha'.symm,hb'⟩)
    · exact False.elim (hsep ⟨x,hb'.symm,ha'⟩)
    · rfl
  have low : d+1 ≤ A.card := hdeg.trans (G.minDegree_le_degree x)
  change d ≤ (A ∩ R).card
  omega

/-- The strongly regular graph parameter identity counts the edges from a fixed
vertex's neighbors to its nonneighbors. With a unique common neighbor for every
pair of distinct vertices it determines the order. -/
theorem regular_unique_order {M r : ℕ} (G : SimpleGraph (Fin M)) [DecidableRel G.Adj]
    (hM : 0 < M) (hr : 2 ≤ r) (hreg : ∀ v, G.degree v = r)
    (hone : ∀ u w, u ≠ w → ((G.neighborFinset u).filter (fun x => G.Adj x w)).card = 1) :
    M = r*(r-1)+1 := by
  have hcommon (u w : Fin M) (hne : u ≠ w) : Fintype.card (G.commonNeighbors u w) = 1 := by
    rw [← Set.toFinset_card]
    convert hone u w hne using 2
    ext x
    simp only [Set.mem_toFinset, mem_commonNeighbors, mem_filter, mem_neighborFinset]
    exact and_congr_right fun _ => G.adj_comm w x
  have srg : G.IsSRGWith M r 1 1 :=
    ⟨Fintype.card_fin M, hreg, fun u w edge => hcommon u w edge.ne,
      fun u w distinct _ => hcommon u w distinct⟩
  have count := srg.param_eq G hM
  simp only [mul_one] at count
  have bound := G.degree_lt_card_verts ⟨0,hM⟩
  rw [hreg,Fintype.card_fin] at bound
  have exp : r-1 = r-1-1+1 := by omega
  calc
    M = r*(r-1-1)+r+1 := by omega
    _ = r*(r-1)+1 := by conv_rhs => rw [exp, Nat.mul_add, Nat.mul_one]

/-- A regular C4-free graph on more than three vertices of degree at least two
always contains two vertices without a common neighbor. -/
theorem separated_pair {M r : ℕ} (G : SimpleGraph (Fin M))
    (hM : 3 < M) (hr : 2 ≤ r) (hfree : ¬ cycleGraph 4 ⊑ G) (hreg : G.IsRegularOfDegree r) :
    ∃ u v, u ≠ v ∧ ¬ ∃ x, G.Adj u x ∧ G.Adj x v := by
  classical
  by_contra nope
  have one (u v : Fin M) (hne : u ≠ v) :
      ((G.neighborFinset u).filter (fun x => G.Adj x v)).card = 1 := by
    have ex : ∃ x, G.Adj u x ∧ G.Adj x v := by
      by_contra h
      exact nope ⟨u,v,hne,h⟩
    obtain ⟨x,hux,hxv⟩ := ex
    apply Finset.card_eq_one.mpr
    refine ⟨x, ?_⟩
    ext y
    simp only [mem_filter, mem_neighborFinset, mem_singleton]
    constructor
    · rintro ⟨huy,hyv⟩
      exact unique_common G hfree hne huy hyv.symm hux hxv.symm
    · rintro rfl
      exact ⟨hux,hxv⟩
  have order := regular_unique_order G (by omega) hr hreg one
  by_cases h : r = 2
  · subst r
    omega
  · exact no_friendship G hreg one order (by omega)

/-- The two-deletion case of the exceptional interval for every odd target
degree and every retained order at least two. -/
theorem interpolate_two {M n d : ℕ} (hn : 2 ≤ n) (hM : M = n+2) (hd : Odd d)
    (hhigh : d+1 < Erdos85.f M)
    (hobs : ∀ G : SimpleGraph (Fin M), ¬ cycleGraph 4 ⊑ G → d+1 ≤ G.minDegree →
        G.IsRegularOfDegree (d+1) ∧ ∀ v a, G.Adj v a → ∃ x, G.Adj v x ∧ G.Adj x a) :
    d < Erdos85.f n := by
  obtain ⟨G,hfree,hdeg⟩ := lt_threshold_iff.mp hhigh
  have hreg := (hobs G hfree hdeg).1
  obtain ⟨t,ht⟩ := hd
  obtain ⟨u,v,huv,hsep⟩ := separated_pair G (by omega) (by omega) hfree hreg
  exact delete_pair G hfree hdeg (by omega) hM huv hsep

/-- Every witness to a failed interpolation is connected with diameter exactly three. -/
theorem diameter_three {M n d : ℕ} (G : SimpleGraph (Fin M))
    (hG : ¬ cycleGraph 4 ⊑ G) (hg : d+1 ≤ G.minDegree) (hn : 2 ≤ n)
    (hM : 3 < M) (hlt : n < M) (hnear : M ≤ n+d+2) (heven : Even (M-n))
    (hodd : Odd d) (hreg : G.IsRegularOfDegree (d+1))
    (tri : ∀ v a, G.Adj v a → ∃ x, G.Adj v x ∧ G.Adj x a) (hmiss : Erdos85.f n ≤ d) :
    (∀ u v, u=v ∨ G.Adj u v ∨ (∃ x, G.Adj u x ∧ G.Adj x v) ∨
      ∃ a b, G.Adj u a ∧ G.Adj a b ∧ G.Adj b v) ∧
    (∃ u v, u≠v ∧ ¬ G.Adj u v ∧ (¬ ∃ x, G.Adj u x ∧ G.Adj x v) ∧
      ∃ a b, G.Adj u a ∧ G.Adj a b ∧ G.Adj b v) := by
  have upper (u v : Fin M) : u=v ∨ G.Adj u v ∨ (∃ x, G.Adj u x ∧ G.Adj x v) ∨
      ∃ a b, G.Adj u a ∧ G.Adj a b ∧ G.Adj b v := by
    by_contra h
    apply short_walk_obstruction G hG hg (by omega) hlt hnear heven hmiss u v
    exact ⟨fun e => h (Or.inl e), fun e => h (Or.inr (Or.inl e)),
      fun x ux xv => h (Or.inr (Or.inr (Or.inl ⟨x,ux,xv⟩))),
      fun a b ua ab bv => h (Or.inr (Or.inr (Or.inr ⟨a,b,ua,ab,bv⟩)))⟩
  obtain ⟨t,ht⟩ := hodd
  obtain ⟨u,v,huv,hno⟩ := separated_pair G hM (by omega) hG hreg
  have edge : ¬ G.Adj u v := fun e => hno (tri u v e)
  exact ⟨upper,u,v,huv,edge,hno,((upper u v).resolve_left huv).resolve_left edge |>.resolve_left hno⟩


/-- The first remaining even deletion size in a diameter-three graph. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ d M : ℕ, M = n+4 →
    (∃ j < n, d < Erdos85.f j) →
    n < M → M ≤ n+d+2 → Even (M-n) → Odd d →
    d+1 < Erdos85.f M → (∀ j < M, Erdos85.f j ≤ d+1) →
    (∀ G : SimpleGraph (Fin M), ¬ cycleGraph 4 ⊑ G → d+1 ≤ G.minDegree →
      G.IsRegularOfDegree (d+1) ∧ (∀ v a, G.Adj v a → ∃ x, G.Adj v x ∧ G.Adj x a) ∧
      (∀ u v, u=v ∨ G.Adj u v ∨ (∃ x, G.Adj u x ∧ G.Adj x v) ∨
         ∃ a b, G.Adj u a ∧ G.Adj a b ∧ G.Adj b v) ∧
      (∃ u v, u≠v ∧ ¬ G.Adj u v ∧ (¬ ∃ x, G.Adj u x ∧ G.Adj x v) ∧
         ∃ a b, G.Adj u a ∧ G.Adj a b ∧ G.Adj b v)) → d < Erdos85.f n

/-- Even deletion sizes of at least six in a diameter-three graph. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ d M : ℕ, n+6 ≤ M →
    (∃ j < n, d < Erdos85.f j) →
    n < M → M ≤ n+d+2 → Even (M-n) → Odd d →
    d+1 < Erdos85.f M → (∀ j < M, Erdos85.f j ≤ d+1) →
    (∀ G : SimpleGraph (Fin M), ¬ cycleGraph 4 ⊑ G → d+1 ≤ G.minDegree →
      G.IsRegularOfDegree (d+1) ∧ (∀ v a, G.Adj v a → ∃ x, G.Adj v x ∧ G.Adj x a) ∧
      (∀ u v, u=v ∨ G.Adj u v ∨ (∃ x, G.Adj u x ∧ G.Adj x v) ∨
         ∃ a b, G.Adj u a ∧ G.Adj a b ∧ G.Adj b v) ∧
      (∃ u v, u≠v ∧ ¬ G.Adj u v ∧ (¬ ∃ x, G.Adj u x ∧ G.Adj x v) ∧
         ∃ a b, G.Adj u a ∧ G.Adj a b ∧ G.Adj b v)) → d < Erdos85.f n

theorem main : H1 → H2 → OMA.R_Erdos85_erdos_85_R1_H2_R1.H1 := by
  rintro ⟨N₁,h₁⟩ ⟨N₂,h₂⟩
  refine ⟨max 3 (max N₁ N₂), ?_⟩
  intro n hn d M earlier gt near ev od high first obs
  have bounds := max_le_iff.mp hn
  obtain ⟨a,b⟩ := max_le_iff.mp bounds.2
  by_cases two : M=n+2
  · exact interpolate_two (by omega) two od high obs
  by_contra! missing
  have extra (G : SimpleGraph (Fin M)) (hf : ¬ cycleGraph 4 ⊑ G) (hd : d+1 ≤ G.minDegree) := by
    exact And.intro (obs G hf hd).1 (And.intro (obs G hf hd).2
      (diameter_three G hf hd (by omega) (by omega) gt near ev od (obs G hf hd).1 (obs G hf hd).2 missing))
  obtain ⟨t,ht⟩ := ev
  by_cases four : M=n+4
  · exact missing.not_gt (h₁ n a d M four earlier gt near ⟨t,ht⟩ od high first extra)
  · exact missing.not_gt (h₂ n b d M (by omega) earlier gt near ⟨t,ht⟩ od high first extra)

end OMA.R_Erdos85_erdos_85_R1_H2_R1_H1_R1

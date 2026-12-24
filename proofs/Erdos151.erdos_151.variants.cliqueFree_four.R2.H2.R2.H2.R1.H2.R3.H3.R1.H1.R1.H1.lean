import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1
import Mathlib

/-!
# The non-full critical core at order 61 in Erdős 151

Credit: Astra 6.3 Medium. Original problem https://www.erdosproblems.com/151.

For B the C-neighborhood of v, let J count oriented C-edges in B and K
sum their C-codegrees clipped at five. Summing K over v weights a pair
of codegree t by t min(t,5), at least 5t-6. We show locally
2 K + 15 J < 63 d_C(v) at every active vertex, contradicting the global
triangle count.

When J ≥ 22, release forces |B| = 8. At most 13 other vertices miss B
by the free-set version of the elementary (3,5) Ramsey bound. Of the
remaining vertices, excluding v, each has 2g-m ≥ 2, with g and m its
G- and C-degrees into B. Indeed a unique G-contact along a C-edge
would give a free 9-set of active vertices containing B and another
internal edge, violating release. The total excess of 2g-m over two
is at most 26-J. Thus m ≤ 6 and the oriented edge count in these
m vertices is at most m + 6 (2g-m-2). Summation gives K + 6J ≤ 212.

The private helpers from Good through sum_common_eq_six_triangles are
reproduced from the parent, Apache-2.0, @NickPlaysCrypto (#247870),
reductions/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R3.H3.R1.H1.R1.lean
at 10beb9078865617c6cffce58a4e4e0e27a77cc83. Parent credits retained:
@shawnveltman, @SanskarX10, @tameraktasTU, @Exten298, @divmxnd0x
and @FelixDou. The proof below those helpers is new.
-/

open Finset SimpleGraph
open scoped BigOperators Classical
namespace CoreOrder61
private def Good {n : ℕ} (Q : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Bool) : Prop :=
  ∀ t : Finset (Fin n), Q.IsNClique 3 t →
    (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
    (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)

private def Lone {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
  G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z

private theorem lone_symm {V : Type} {G : SimpleGraph V} {x y : V} (h : Lone G x y) :
    Lone G y x :=
  ⟨h.1.symm, fun ⟨z, hy, hx⟩ => h.2 ⟨z, hx, hy⟩⟩

private def FreeSet {V : Type} (G : SimpleGraph V) (F : Finset V) : Prop :=
  (∀ a ∈ F, ∀ b ∈ F, ¬ Lone G a b) ∧
  (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))

private theorem free_subset {V : Type} {G : SimpleGraph V} {A B : Finset V}
    (h : A ⊆ B) (hf : FreeSet G B) : FreeSet G A :=
  ⟨fun a ha b hb => hf.1 a (h ha) b (h hb),
   fun a ha b hb c hc => hf.2 a (h ha) b (h hb) c (h hc)⟩

private theorem free_insert {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {x : V} (hS : FreeSet G S)
    (hl : ∀ a ∈ S, ¬ Lone G x a)
    (ht : ∀ a ∈ S, ∀ b ∈ S, G.Adj x a → G.Adj x b → ¬ G.Adj a b) :
    FreeSet G (insert x S) := by
  constructor
  · intro a ha b hb h
    rcases mem_insert.mp ha with rfl | haS <;> rcases mem_insert.mp hb with rfl | hbS
    · exact h.1.ne rfl
    · exact hl b hbS h
    · exact hl a haS (lone_symm h)
    · exact hS.1 a haS b hbS h
  · intro a ha b hb c hc ⟨hab, hac, hbc⟩
    rcases mem_insert.mp ha with rfl | haS <;>
      rcases mem_insert.mp hb with rfl | hbS <;>
      rcases mem_insert.mp hc with rfl | hcS
    · exact hab.ne rfl
    · exact hab.ne rfl
    · exact hac.ne rfl
    · exact ht b hbS c hcS hab hac hbc
    · exact hbc.ne rfl
    · exact ht a haS c hcS hab.symm hbc hac
    · exact ht a haS b hbS hac.symm hbc.symm hab
    · exact hS.2 a haS b hbS c hcS ⟨hab, hac, hbc⟩

private theorem not_k4 {V : Type} [DecidableEq V] {G : SimpleGraph V} (hG : G.CliqueFree 4)
    {a b c d : V} (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d)
    (hbc : G.Adj b c) (hbd : G.Adj b d) (hcd : G.Adj c d) : False := by
  apply hG {a, b, c, d}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hab
    · exact hac
    · exact had
    · exact hab.symm
    · exact (hxy rfl).elim
    · exact hbc
    · exact hbd
    · exact hac.symm
    · exact hbc.symm
    · exact (hxy rfl).elim
    · exact hcd
    · exact had.symm
    · exact hbd.symm
    · exact hcd.symm
    · exact (hxy rfl).elim
  · rw [card_insert_of_notMem (by simp [hab.ne, hac.ne, had.ne]),
        card_insert_of_notMem (by simp [hbc.ne, hbd.ne]),
        card_insert_of_notMem (by simp [hcd.ne]), card_singleton]

private theorem free_neighbors {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.CliqueFree 4) (v : V) : FreeSet G (univ.filter (G.Adj v)) := by
  constructor
  · intro a ha b hb hab
    exact hab.2 ⟨v, (mem_filter.mp ha).2.symm, (mem_filter.mp hb).2.symm⟩
  · intro a ha b hb c hc ⟨hab, hac, hbc⟩
    exact not_k4 hG (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hc).2 hab hac hbc

private theorem free_no_bigMaxClique {n : ℕ} {G : SimpleGraph (Fin n)} {U : Finset (Fin n)}
    (hU : FreeSet G U) : ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ K ⊆ U := by
  intro K hK hKU
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp (show 1 < K.card by
    have := hK.2; omega)
  have hadj : G.Adj a b := hK.1.1 ha hb hab
  have heq : K = {a, b} := by
    apply Subset.antisymm
    · intro z hz
      by_contra he
      have hza : z ≠ a := fun h => he (mem_insert.mpr (Or.inl h))
      have hzb : z ≠ b := fun h => he (mem_insert.mpr (Or.inr (mem_singleton.mpr h)))
      exact hU.2 a (hKU ha) b (hKU hb) z (hKU hz)
        ⟨hadj, hK.1.1 ha hz hza.symm, hK.1.1 hb hz hzb.symm⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact ha
      · obtain rfl := mem_singleton.mp hz; exact hb
  have hl : Lone G a b := by
    refine ⟨hadj, ?_⟩
    rintro ⟨z, haz, hbz⟩
    have hzi : z ∉ K := by simp [heq, haz.ne', hbz.ne']
    have hins : G.IsClique ((insert z K : Finset (Fin n)) : Set (Fin n)) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, mem_insert] at hx hy
      rcases hx with rfl | hxK <;> rcases hy with rfl | hyK
      · exact (hxy rfl).elim
      · rw [heq] at hyK
        rcases mem_insert.mp hyK with rfl | hy'
        · exact haz.symm
        · obtain rfl := mem_singleton.mp hy'; exact hbz.symm
      · rw [heq] at hxK
        rcases mem_insert.mp hxK with rfl | hx'
        · exact haz
        · obtain rfl := mem_singleton.mp hx'; exact hbz
      · exact hK.1.1 hxK hyK hxy
    exact hzi (hK.1.2 hins (subset_insert _ _) (mem_insert_self _ _))
  exact hU.1 a (hKU ha) b (hKU hb) hl

private theorem single_common {n : ℕ} {C : SimpleGraph (Fin n)}
    (hbad : ¬ ∃ c, Good C c)
    (hdel : ∀ e ∈ C.edgeSet, ∃ c, Good (C.deleteEdges {e}) c)
    {a b : Fin n} (hab : C.Adj a b) :
    ∃ w : Fin n, C.Adj a w ∧ C.Adj b w := by
  by_contra hno
  obtain ⟨c, hc⟩ := hdel s(a, b) hab
  apply hbad
  refine ⟨c, fun t ht => hc t ⟨?_, ht.2⟩⟩
  intro x hx y hy hxy
  refine ⟨ht.1 hx hy hxy, ?_⟩
  intro hmem
  have heq : s(x, y) = s(a, b) := Set.mem_singleton_iff.mp hmem.1
  have hsub : ({a, b} : Finset (Fin n)) ⊆ t := by
    intro u hu
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases mem_insert.mp hu with rfl | hu
    · exact hx
    · obtain rfl := mem_singleton.mp hu; exact hy
    · exact hy
    · obtain rfl := mem_singleton.mp hu; exact hx
  have hgt : ({a, b} : Finset (Fin n)).card < t.card := by
    rw [ht.2, card_pair hab.ne]; omega
  obtain ⟨w, hwt, hwab⟩ := Finset.exists_mem_notMem_of_card_lt_card hgt
  have hwa : w ≠ a := fun h => hwab (by simp [h])
  have hwb : w ≠ b := fun h => hwab (by simp [h])
  exact hno ⟨w, ht.1 (hsub (by simp)) hwt hwa.symm, ht.1 (hsub (by simp)) hwt hwb.symm⟩

private theorem sum_filter_counts {V : Type} (R : V → V → Prop)
    (hR : ∀ a b, R a b ↔ R b a) (A B : Finset V) :
    (∑ x ∈ A, (B.filter (R x)).card) = ∑ y ∈ B, (A.filter (R y)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  rw [hR x y]

private theorem triangleFree_card_le {V : Type} [DecidableEq V]
    (R : V → V → Prop) (hRsym : ∀ x y, R x y → R y x)
    (hRirr : ∀ x, ¬ R x x) :
    ∀ (q : ℕ) (S : Finset V),
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬ (R x y ∧ R x z ∧ R y z)) →
      (∀ U ⊆ S, (∀ x ∈ U, ∀ y ∈ U, ¬ R x y) → U.card ≤ q) →
      2 * S.card ≤ q * (q + 3) := by
  intro q
  induction q with
  | zero =>
    intro S _ hind
    have hempty : S = ∅ := by
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have h1 := hind {x} (singleton_subset_iff.mpr hx) (by
        intro u hu v hv
        obtain rfl := mem_singleton.mp hu
        obtain rfl := mem_singleton.mp hv
        exact hRirr _)
      simp at h1
    simp [hempty]
  | succ q ih =>
    intro S htf hind
    by_cases hempty : S = ∅
    · simp [hempty]
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      let Nx := S.filter (R x)
      let S' := (S.erase x).filter (fun y => ¬ R x y)
      have hNx_ind : ∀ u ∈ Nx, ∀ v ∈ Nx, ¬ R u v := by
        intro u hu v hv huv
        exact htf x hx u (mem_filter.mp hu).1 v (mem_filter.mp hv).1
          ⟨(mem_filter.mp hu).2, (mem_filter.mp hv).2, huv⟩
      have hNx_le : Nx.card ≤ q + 1 := hind Nx (filter_subset _ S) hNx_ind
      have hS'_sub : S' ⊆ S := (filter_subset _ _).trans (erase_subset x S)
      have hS'_tf : ∀ u ∈ S', ∀ v ∈ S', ∀ w ∈ S', ¬ (R u v ∧ R u w ∧ R v w) :=
        fun u hu v hv w hw => htf u (hS'_sub hu) v (hS'_sub hv) w (hS'_sub hw)
      have hS'_ind : ∀ U ⊆ S', (∀ u ∈ U, ∀ v ∈ U, ¬ R u v) → U.card ≤ q := by
        intro U hU hUind
        have hxU : x ∉ U := fun h => (mem_erase.mp (mem_filter.mp (hU h)).1).1 rfl
        have hins_sub : insert x U ⊆ S := by
          intro u hu
          rcases mem_insert.mp hu with rfl | hu
          · exact hx
          · exact hS'_sub (hU hu)
        have hins_ind : ∀ u ∈ insert x U, ∀ v ∈ insert x U, ¬ R u v := by
          intro u hu v hv huv
          rcases mem_insert.mp hu with rfl | huU <;> rcases mem_insert.mp hv with rfl | hvU
          · exact hRirr _ huv
          · exact (mem_filter.mp (hU hvU)).2 huv
          · exact (mem_filter.mp (hU huU)).2 (hRsym _ _ huv)
          · exact hUind u huU v hvU huv
        have hle := hind (insert x U) hins_sub hins_ind
        rw [card_insert_of_notMem hxU] at hle
        omega
      have hih := ih S' hS'_tf hS'_ind
      have hcov : S ⊆ insert x (Nx ∪ S') := by
        intro y hy
        by_cases hyx : y = x
        · subst hyx; exact mem_insert_self _ _
        · apply mem_insert_of_mem
          by_cases hRxy : R x y
          · exact mem_union_left _ (mem_filter.mpr ⟨hy, hRxy⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_erase.mpr ⟨hyx, hy⟩, hRxy⟩)
      have hScard : S.card ≤ 1 + Nx.card + S'.card := by
        have h1 := card_le_card hcov
        have h2 := card_insert_le x (Nx ∪ S')
        have h3 := card_union_le Nx S'
        omega
      have hmul : 2 * S.card ≤ 2 * (q + 2) + q * (q + 3) := by omega
      have halg : 2 * (q + 2) + q * (q + 3) = (q + 1) * (q + 1 + 3) := by ring
      omega

private noncomputable def wInc {V : Type} [DecidableEq V] (G : SimpleGraph V) (F : Finset V) (x : V) : ℕ :=
  (F.filter (G.Adj x)).card + (F.filter (Lone G x)).card

private noncomputable def chg {V : Type} [DecidableEq V] (G : SimpleGraph V) (F : Finset V) (a x : V) : ℕ :=
  let N := F.filter (G.Adj x)
  let P := F.filter (Lone G x)
  if 4 ≤ N.card + P.card then 0
  else if P.card = 1 ∧ N.card = 1 then (if a ∈ P then 4 else 0)
  else if P.card = 1 ∧ N.card = 2 then (if a ∈ P then 2 else 0)
  else if P.card = 0 ∧ N.card = 2 then (if a ∈ N then 2 else 0)
  else if P.card = 0 ∧ N.card = 3 then
    if ∃ u ∈ N, (N.filter (G.Adj u)).card = 2 then
      (if a ∈ N ∧ (N.filter (G.Adj a)).card = 2 then 2 else 0)
    else
      (if a ∈ N ∧ (N.filter (G.Adj a)).card = 1 then 1 else 0)
  else 0

private theorem chg_sum_outsider {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {F : Finset V} (hF : FreeSet G F)
    (hins_max : ∀ x ∉ F, ¬ FreeSet G (insert x F))
    {x : V} (hx : x ∉ F) :
    8 + 2 * (wInc G F x - 4) ≤ 2 * wInc G F x + ∑ a ∈ F, chg G F a x := by
  let N := F.filter (G.Adj x)
  let P := F.filter (Lone G x)
  have hPN : P ⊆ N := fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2.1⟩
  have hPN_le : P.card ≤ N.card := card_le_card hPN
  have hNF : N ⊆ F := filter_subset _ F
  have hPF : P ⊆ F := filter_subset _ F
  change 8 + 2 * ((N.card + P.card) - 4) ≤ 2 * (N.card + P.card) + ∑ a ∈ F, chg G F a x
  by_cases hge : 4 ≤ N.card + P.card
  · omega
  by_cases hP1 : P.card = 1
  · have hN12 : N.card = 1 ∨ N.card = 2 := by omega
    obtain ⟨a, hPeq⟩ := Finset.card_eq_one.mp hP1
    have haP : a ∈ P := by rw [hPeq]; simp
    have haF : a ∈ F := hPF haP
    rcases hN12 with hN1 | hN2
    · have hsum : (∑ u ∈ F, chg G F u x) = 4 := by
        rw [Finset.sum_eq_single a]
        · simp [chg, N, P, hP1, hN1, haP]
        · intro u _ hua
          have huP : u ∉ P := by rw [hPeq]; simp [hua]
          simp [chg, N, P, hP1, hN1, huP]
        · intro h; exact (h haF).elim
      omega
    · have hsum : (∑ u ∈ F, chg G F u x) = 2 := by
        rw [Finset.sum_eq_single a]
        · simp [chg, N, P, hP1, hN2, haP]
        · intro u _ hua
          have huP : u ∉ P := by rw [hPeq]; simp [hua]
          simp [chg, N, P, hP1, hN2, huP]
        · intro h; exact (h haF).elim
      omega
  · have hP0 : P.card = 0 := by omega
    have hnoLone : ∀ b ∈ F, ¬ Lone G x b := by
      intro b hb hl
      have : b ∈ P := mem_filter.mpr ⟨hb, hl⟩
      rw [card_eq_zero.mp hP0] at this
      exact notMem_empty _ this
    have hNge2 : 2 ≤ N.card := by
      by_contra hlt
      apply hins_max x hx
      apply free_insert hF hnoLone
      intro b hb c hc hxb hxc hbc
      exact hbc.ne (Finset.card_le_one.mp (by omega : N.card ≤ 1)
        b (mem_filter.mpr ⟨hb, hxb⟩) c (mem_filter.mpr ⟨hc, hxc⟩))
    have hN23 : N.card = 2 ∨ N.card = 3 := by omega
    rcases hN23 with hN2 | hN3
    · have hsum : (∑ u ∈ F, chg G F u x) = 4 := by
        calc
          (∑ u ∈ F, chg G F u x) = ∑ u ∈ F, if u ∈ N then (2 : ℕ) else 0 := by
            apply Finset.sum_congr rfl
            intro u _
            simp [chg, N, P, hP0, hN2]
          _ = ∑ _u ∈ F.filter (· ∈ N), (2 : ℕ) := by rw [← Finset.sum_filter]
          _ = 2 * N.card := by
            have heq : F.filter (· ∈ N) = N := by
              ext u; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hNF h, h⟩⟩
            rw [heq]; simp [Nat.mul_comm]
          _ = 4 := by omega
      omega
    · obtain ⟨a, b, c, hab, hac, hbc, hNeq⟩ := Finset.card_eq_three.mp hN3
      have haF : a ∈ F := hNF (by rw [hNeq]; simp)
      have hbF : b ∈ F := hNF (by rw [hNeq]; simp)
      have hcF : c ∈ F := hNF (by rw [hNeq]; simp)
      have hnot_tri : ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := hF.2 a haF b hbF c hcF
      have hhas_edge : G.Adj a b ∨ G.Adj a c ∨ G.Adj b c := by
        by_contra hnone
        push Not at hnone
        apply hins_max x hx
        apply free_insert hF hnoLone
        intro u hu v hv hxu hxv huv
        have huN : u ∈ N := mem_filter.mpr ⟨hu, hxu⟩
        have hvN : v ∈ N := mem_filter.mpr ⟨hv, hxv⟩
        rw [hNeq] at huN hvN
        simp only [mem_insert, mem_singleton] at huN hvN
        rcases huN with rfl | rfl | rfl <;> rcases hvN with rfl | rfl | rfl
        · exact huv.ne rfl
        · exact hnone.1 huv
        · exact hnone.2.1 huv
        · exact hnone.1 huv.symm
        · exact huv.ne rfl
        · exact hnone.2.2 huv
        · exact hnone.2.1 huv.symm
        · exact hnone.2.2 huv.symm
        · exact huv.ne rfl
      have hdeg_a : (N.filter (G.Adj a)).card = (if G.Adj a b then 1 else 0) + (if G.Adj a c then 1 else 0) := by
        rw [hNeq, filter_insert, if_neg (G.loopless.irrefl a),
            filter_insert, filter_singleton]
        by_cases h1 : G.Adj a b <;> by_cases h2 : G.Adj a c <;> simp [h1, h2, hbc]
      have hdeg_b : (N.filter (G.Adj b)).card = (if G.Adj a b then 1 else 0) + (if G.Adj b c then 1 else 0) := by
        rw [hNeq, filter_insert, filter_insert, if_neg (G.loopless.irrefl b), filter_singleton]
        have hba : G.Adj b a ↔ G.Adj a b := G.adj_comm b a
        by_cases h1 : G.Adj a b <;> by_cases h2 : G.Adj b c <;>
          simp [hba, h1, h2, hac]
      have hdeg_c : (N.filter (G.Adj c)).card = (if G.Adj a c then 1 else 0) + (if G.Adj b c then 1 else 0) := by
        rw [hNeq, filter_insert, filter_insert, filter_singleton, if_neg (G.loopless.irrefl c)]
        have hca : G.Adj c a ↔ G.Adj a c := G.adj_comm c a
        have hcb : G.Adj c b ↔ G.Adj b c := G.adj_comm c b
        by_cases h1 : G.Adj a c <;> by_cases h2 : G.Adj b c <;>
          simp [hca, hcb, h1, h2, hab]
      have hsum_eq_2 : (∑ u ∈ F, chg G F u x) = 2 := by
        have h11 : ¬ (P.card = 1 ∧ N.card = 1) := by omega
        have h12 : ¬ (P.card = 1 ∧ N.card = 2) := by omega
        have h02 : ¬ (P.card = 0 ∧ N.card = 2) := by omega
        have h03 : P.card = 0 ∧ N.card = 3 := ⟨hP0, hN3⟩
        have hsumN : (∑ u ∈ F, chg G F u x) = ∑ u ∈ N, chg G F u x := by
          symm
          apply Finset.sum_subset hNF
          intro u _ huN
          simp [chg, N, P, hP0, hN3, huN]
        rw [hsumN, hNeq, Finset.sum_insert (by simp [hab, hac]),
            Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
        by_cases hex : ∃ u ∈ N, (N.filter (G.Adj u)).card = 2
        · have heval : ∀ u ∈ N, chg G F u x = if (N.filter (G.Adj u)).card = 2 then 2 else 0 := by
            intro u hu
            unfold chg; dsimp only
            change (if 4 ≤ N.card + P.card then 0
              else if P.card = 1 ∧ N.card = 1 then _
              else if P.card = 1 ∧ N.card = 2 then _
              else if P.card = 0 ∧ N.card = 2 then _
              else if P.card = 0 ∧ N.card = 3 then
                if ∃ t ∈ N, (N.filter (G.Adj t)).card = 2 then
                  (if u ∈ N ∧ (N.filter (G.Adj u)).card = 2 then 2 else 0)
                else
                  (if u ∈ N ∧ (N.filter (G.Adj u)).card = 1 then 1 else 0)
              else 0) = _
            rw [if_neg hge, if_neg h11, if_neg h12, if_neg h02, if_pos h03, if_pos hex]
            simp only [hu, true_and]
          rw [heval a (by rw [hNeq]; simp), heval b (by rw [hNeq]; simp),
              heval c (by rw [hNeq]; simp)]
          by_cases h1 : G.Adj a b <;> by_cases h2 : G.Adj a c <;> by_cases h3 : G.Adj b c
          · exact (hnot_tri ⟨h1, h2, h3⟩).elim
          · simp [hdeg_a, hdeg_b, hdeg_c, h1, h2, h3]
          · simp [hdeg_a, hdeg_b, hdeg_c, h1, h2, h3]
          · exfalso
            obtain ⟨u, huN, hu2⟩ := hex
            rw [hNeq] at huN
            simp only [mem_insert, mem_singleton] at huN
            rcases huN with rfl | rfl | rfl <;>
              simp [hdeg_a, hdeg_b, hdeg_c, h1, h2, h3] at hu2
          · simp [hdeg_a, hdeg_b, hdeg_c, h1, h2, h3]
          · exfalso
            obtain ⟨u, huN, hu2⟩ := hex
            rw [hNeq] at huN
            simp only [mem_insert, mem_singleton] at huN
            rcases huN with rfl | rfl | rfl <;>
              simp [hdeg_a, hdeg_b, hdeg_c, h1, h2, h3] at hu2
          · exfalso
            obtain ⟨u, huN, hu2⟩ := hex
            rw [hNeq] at huN
            simp only [mem_insert, mem_singleton] at huN
            rcases huN with rfl | rfl | rfl <;>
              simp [hdeg_a, hdeg_b, hdeg_c, h1, h2, h3] at hu2
          · exact (hhas_edge.elim h1 (fun h => h.elim h2 h3)).elim
        · have heval : ∀ u ∈ N, chg G F u x = if (N.filter (G.Adj u)).card = 1 then 1 else 0 := by
            intro u hu
            unfold chg; dsimp only
            change (if 4 ≤ N.card + P.card then 0
              else if P.card = 1 ∧ N.card = 1 then _
              else if P.card = 1 ∧ N.card = 2 then _
              else if P.card = 0 ∧ N.card = 2 then _
              else if P.card = 0 ∧ N.card = 3 then
                if ∃ t ∈ N, (N.filter (G.Adj t)).card = 2 then
                  (if u ∈ N ∧ (N.filter (G.Adj u)).card = 2 then 2 else 0)
                else
                  (if u ∈ N ∧ (N.filter (G.Adj u)).card = 1 then 1 else 0)
              else 0) = _
            rw [if_neg hge, if_neg h11, if_neg h12, if_neg h02, if_pos h03, if_neg hex]
            simp only [hu, true_and]
          rw [heval a (by rw [hNeq]; simp), heval b (by rw [hNeq]; simp),
              heval c (by rw [hNeq]; simp)]
          have hno2a : (N.filter (G.Adj a)).card ≠ 2 := fun h => hex ⟨a, by rw [hNeq]; simp, h⟩
          have hno2b : (N.filter (G.Adj b)).card ≠ 2 := fun h => hex ⟨b, by rw [hNeq]; simp, h⟩
          have hno2c : (N.filter (G.Adj c)).card ≠ 2 := fun h => hex ⟨c, by rw [hNeq]; simp, h⟩
          by_cases h1 : G.Adj a b <;> by_cases h2 : G.Adj a c <;> by_cases h3 : G.Adj b c
          · exact (hnot_tri ⟨h1, h2, h3⟩).elim
          · exact (hno2a (by simp [hdeg_a, h1, h2])).elim
          · exact (hno2b (by simp [hdeg_b, h1, h3])).elim
          · simp [hdeg_a, hdeg_b, hdeg_c, h1, h2, h3]
          · exact (hno2c (by simp [hdeg_c, h2, h3])).elim
          · simp [hdeg_a, hdeg_b, hdeg_c, h1, h2, h3]
          · simp [hdeg_a, hdeg_b, hdeg_c, h1, h2, h3]
          · exact (hhas_edge.elim h1 (fun h => h.elim h2 h3)).elim
      omega

private theorem chg_props {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (hG : G.CliqueFree 4) {F : Finset V} (hF : FreeSet G F)
    (hins_max : ∀ x ∉ F, ¬ FreeSet G (insert x F))
    {a x : V} (hx : x ∉ F) (hpos : 0 < chg G F a x) :
    G.Adj a x ∧ FreeSet G (insert x (F.erase a)) ∧ chg G F a x ≤ 4 ∧
      (2 ≤ chg G F a x → ∀ y : V, y ∉ F → G.Adj a y → G.Adj x y →
        ∀ z ∈ F.erase a, ¬ (G.Adj x z ∧ G.Adj y z)) := by
  let N := F.filter (G.Adj x)
  let P := F.filter (Lone G x)
  have hkey_of_del :
      (∀ u ∈ F.erase a, ¬ Lone G x u) →
      (∀ u ∈ F.erase a, ∀ w ∈ F.erase a, G.Adj x u → G.Adj x w → ¬ G.Adj u w) →
      FreeSet G (insert x (F.erase a)) := fun hl ht =>
    free_insert (free_subset (erase_subset a F) hF) hl ht
  by_cases hge : 4 ≤ N.card + P.card
  · simp [chg, N, P, hge] at hpos
  by_cases h11 : P.card = 1 ∧ N.card = 1
  · have hchg : chg G F a x = if a ∈ P then 4 else 0 := by
      unfold chg; dsimp only; change (if 4 ≤ N.card + P.card then _ else _) = _
      rw [if_neg hge, if_pos h11]
    rw [hchg] at hpos
    have haP : a ∈ P := by by_contra h; simp [h] at hpos
    have hax : G.Adj a x := (mem_filter.mp haP).2.1.symm
    have hPeq : P = {a} := (Finset.card_eq_one.mp h11.1).elim fun u hu => by
      have hau : a = u := mem_singleton.mp (hu ▸ haP)
      rw [hu, hau]
    have hNeq : N = {a} := (Finset.card_eq_one.mp h11.2).elim fun u hu => by
      have haN : a ∈ N := mem_filter.mpr ⟨(mem_filter.mp haP).1, hax.symm⟩
      have hau : a = u := mem_singleton.mp (hu ▸ haN)
      rw [hu, hau]
    refine ⟨hax, ?_, by rw [hchg]; simp [haP], ?_⟩
    · apply hkey_of_del
      · intro u hu hlu
        have huP : u ∈ P := mem_filter.mpr ⟨mem_of_mem_erase hu, hlu⟩
        rw [hPeq] at huP; exact (mem_erase.mp hu).1 (mem_singleton.mp huP)
      · intro u hu w _ hxu _ _
        have huN : u ∈ N := mem_filter.mpr ⟨mem_of_mem_erase hu, hxu⟩
        rw [hNeq] at huN; exact (mem_erase.mp hu).1 (mem_singleton.mp huN)
    · intro _ y _ hay hxy _ _ _
      exact (mem_filter.mp haP).2.2 ⟨y, hxy, hay⟩
  by_cases h12 : P.card = 1 ∧ N.card = 2
  · have hchg : chg G F a x = if a ∈ P then 2 else 0 := by
      unfold chg; dsimp only; change (if 4 ≤ N.card + P.card then _ else _) = _
      rw [if_neg hge, if_neg h11, if_pos h12]
    rw [hchg] at hpos
    have haP : a ∈ P := by by_contra h; simp [h] at hpos
    have hax : G.Adj a x := (mem_filter.mp haP).2.1.symm
    have hPeq : P = {a} := (Finset.card_eq_one.mp h12.1).elim fun u hu => by
      have hau : a = u := mem_singleton.mp (hu ▸ haP)
      rw [hu, hau]
    refine ⟨hax, ?_, by rw [hchg]; simp [haP], ?_⟩
    · apply hkey_of_del
      · intro u hu hlu
        have huP : u ∈ P := mem_filter.mpr ⟨mem_of_mem_erase hu, hlu⟩
        rw [hPeq] at huP; exact (mem_erase.mp hu).1 (mem_singleton.mp huP)
      · intro u hu w hw hxu hxw huw
        have haN : a ∈ N := mem_filter.mpr ⟨(mem_filter.mp haP).1, hax.symm⟩
        have huN : u ∈ N := mem_filter.mpr ⟨mem_of_mem_erase hu, hxu⟩
        have hwN : w ∈ N := mem_filter.mpr ⟨mem_of_mem_erase hw, hxw⟩
        have hsub : ({a, u, w} : Finset V) ⊆ N := by
          intro t ht
          rcases mem_insert.mp ht with rfl | ht
          · exact haN
          rcases mem_insert.mp ht with rfl | ht
          · exact huN
          obtain rfl := mem_singleton.mp ht; exact hwN
        have h3 := card_le_card hsub
        have hua := (mem_erase.mp hu).1
        have hwa := (mem_erase.mp hw).1
        rw [card_insert_of_notMem (by simp [hua.symm, hwa.symm]),
            card_insert_of_notMem (by simp [huw.ne]), card_singleton] at h3
        omega
    · intro _ y _ hay hxy _ _ _
      exact (mem_filter.mp haP).2.2 ⟨y, hxy, hay⟩
  by_cases h02 : P.card = 0 ∧ N.card = 2
  · have hchg : chg G F a x = if a ∈ N then 2 else 0 := by
      unfold chg; dsimp only; change (if 4 ≤ N.card + P.card then _ else _) = _
      rw [if_neg hge, if_neg h11, if_neg h12, if_pos h02]
    rw [hchg] at hpos
    have haN : a ∈ N := by by_contra h; simp [h] at hpos
    have hax : G.Adj a x := (mem_filter.mp haN).2.symm
    have hnoLone : ∀ u ∈ F, ¬ Lone G x u := by
      intro u hu hl
      have : u ∈ P := mem_filter.mpr ⟨hu, hl⟩
      rw [card_eq_zero.mp h02.1] at this; exact notMem_empty _ this
    obtain ⟨u, v, huv, hNeq⟩ := Finset.card_eq_two.mp h02.2
    have hother : ∃ b ∈ N, b ≠ a ∧ N = {a, b} := by
      have ha' := haN; rw [hNeq] at ha'
      rcases mem_insert.mp ha' with rfl | ha'
      · exact ⟨v, by rw [hNeq]; simp, huv.symm, hNeq⟩
      · obtain rfl := mem_singleton.mp ha'
        exact ⟨u, by rw [hNeq]; simp, huv, by rw [hNeq, Finset.pair_comm]⟩
    obtain ⟨b, hbN, hba, hNab⟩ := hother
    have hab : G.Adj a b := by
      by_contra hnab
      apply hins_max x hx
      apply free_insert hF hnoLone
      intro s hs t ht hxs hxt hst
      have hsN : s ∈ N := mem_filter.mpr ⟨hs, hxs⟩
      have htN : t ∈ N := mem_filter.mpr ⟨ht, hxt⟩
      rw [hNab] at hsN htN
      rcases mem_insert.mp hsN with rfl | hs' <;> rcases mem_insert.mp htN with rfl | ht'
      · exact hst.ne rfl
      · obtain rfl := mem_singleton.mp ht'; exact hnab hst
      · obtain rfl := mem_singleton.mp hs'; exact hnab hst.symm
      · obtain rfl := mem_singleton.mp hs'; obtain rfl := mem_singleton.mp ht'; exact hst.ne rfl
    refine ⟨hax, ?_, by rw [hchg]; simp [haN], ?_⟩
    · apply hkey_of_del (fun s hs => hnoLone s (mem_of_mem_erase hs))
      intro s hs t ht hxs hxt hst
      have hsN : s ∈ N := mem_filter.mpr ⟨mem_of_mem_erase hs, hxs⟩
      have htN : t ∈ N := mem_filter.mpr ⟨mem_of_mem_erase ht, hxt⟩
      rw [hNab] at hsN htN
      have hsa := (mem_erase.mp hs).1
      have hta := (mem_erase.mp ht).1
      simp [hsa, hta] at hsN htN
      exact hst.ne (hsN.trans htN.symm)
    · intro _ y _ hay hxy z hz ⟨hxz, hyz⟩
      have hzN : z ∈ N := mem_filter.mpr ⟨mem_of_mem_erase hz, hxz⟩
      rw [hNab] at hzN
      have hza := (mem_erase.mp hz).1
      simp [hza] at hzN
      subst hzN
      exact not_k4 hG hab hax hay hxz.symm hyz.symm hxy
  by_cases h03 : P.card = 0 ∧ N.card = 3
  · have hnoLone : ∀ u ∈ F, ¬ Lone G x u := by
      intro u hu hl
      have : u ∈ P := mem_filter.mpr ⟨hu, hl⟩
      rw [card_eq_zero.mp h03.1] at this; exact notMem_empty _ this
    obtain ⟨u, v, w, huv, huw, hvw, hNeq⟩ := Finset.card_eq_three.mp h03.2
    by_cases hex : ∃ t ∈ N, (N.filter (G.Adj t)).card = 2
    · have hchg : chg G F a x = if a ∈ N ∧ (N.filter (G.Adj a)).card = 2 then 2 else 0 := by
        unfold chg; dsimp only; change (if 4 ≤ N.card + P.card then _ else _) = _
        rw [if_neg hge, if_neg h11, if_neg h12, if_neg h02, if_pos h03, if_pos hex]
      rw [hchg] at hpos
      have ⟨haN, ha2⟩ : a ∈ N ∧ (N.filter (G.Adj a)).card = 2 := by
        by_contra h; simp [h] at hpos
      have hax : G.Adj a x := (mem_filter.mp haN).2.symm
      have hsub_all : N.filter (G.Adj a) = N.erase a := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          exact mem_erase.mpr ⟨(mem_filter.mp hz).2.ne', (mem_filter.mp hz).1⟩
        · rw [card_erase_of_mem haN, h03.2, ha2]
      have hall_adj : ∀ z ∈ N.erase a, G.Adj a z := fun z hz =>
        (mem_filter.mp (hsub_all.symm ▸ hz)).2
      refine ⟨hax, ?_, by rw [hchg]; simp [haN, ha2], ?_⟩
      · apply hkey_of_del (fun s hs => hnoLone s (mem_of_mem_erase hs))
        intro s hs t ht hxs hxt hst
        have hsN : s ∈ N.erase a :=
          mem_erase.mpr ⟨(mem_erase.mp hs).1, mem_filter.mpr ⟨mem_of_mem_erase hs, hxs⟩⟩
        have htN : t ∈ N.erase a :=
          mem_erase.mpr ⟨(mem_erase.mp ht).1, mem_filter.mpr ⟨mem_of_mem_erase ht, hxt⟩⟩
        exact hF.2 a (mem_filter.mp haN).1 s (mem_of_mem_erase hs) t (mem_of_mem_erase ht)
          ⟨hall_adj s hsN, hall_adj t htN, hst⟩
      · intro _ y _ hay hxy z hz ⟨hxz, hyz⟩
        have hzN : z ∈ N.erase a :=
          mem_erase.mpr ⟨(mem_erase.mp hz).1, mem_filter.mpr ⟨mem_of_mem_erase hz, hxz⟩⟩
        exact not_k4 hG (hall_adj z hzN) hax hay hxz.symm hyz.symm hxy
    · have hchg : chg G F a x = if a ∈ N ∧ (N.filter (G.Adj a)).card = 1 then 1 else 0 := by
        unfold chg; dsimp only; change (if 4 ≤ N.card + P.card then _ else _) = _
        rw [if_neg hge, if_neg h11, if_neg h12, if_neg h02, if_pos h03, if_neg hex]
      rw [hchg] at hpos
      have ⟨haN, ha1⟩ : a ∈ N ∧ (N.filter (G.Adj a)).card = 1 := by
        by_contra h; simp [h] at hpos
      have hax : G.Adj a x := (mem_filter.mp haN).2.symm
      obtain ⟨b, hbEq⟩ := Finset.card_eq_one.mp ha1
      have hbM : b ∈ N.filter (G.Adj a) := by rw [hbEq]; simp
      have hbN : b ∈ N := (mem_filter.mp hbM).1
      have hab : G.Adj a b := (mem_filter.mp hbM).2
      have hrem : (N.erase a).card = 2 := by rw [card_erase_of_mem haN, h03.2]
      obtain ⟨p, q, hpq, hErEq⟩ := Finset.card_eq_two.mp hrem
      have hbEr : b ∈ N.erase a := mem_erase.mpr ⟨hab.ne', hbN⟩
      have hother : ∃ c ∈ N.erase a, c ≠ b ∧ N.erase a = {b, c} := by
        rw [hErEq] at hbEr
        rcases mem_insert.mp hbEr with rfl | hbEr
        · exact ⟨q, by rw [hErEq]; simp, hpq.symm, hErEq⟩
        · obtain rfl := mem_singleton.mp hbEr
          exact ⟨p, by rw [hErEq]; simp, hpq, by rw [hErEq, Finset.pair_comm]⟩
      obtain ⟨c, hcEr, hcb, hErBC⟩ := hother
      have hbc : ¬ G.Adj b c := by
        intro hadj
        have hba : G.Adj b a := hab.symm
        have hac_ne : a ≠ c := (mem_erase.mp hcEr).1.symm
        have hsub2 : ({a, c} : Finset V) ⊆ N.filter (G.Adj b) := by
          intro t ht
          rcases mem_insert.mp ht with rfl | ht
          · exact mem_filter.mpr ⟨haN, hba⟩
          · obtain rfl := mem_singleton.mp ht
            exact mem_filter.mpr ⟨mem_of_mem_erase hcEr, hadj⟩
        have hge2 := card_le_card hsub2
        rw [card_pair hac_ne] at hge2
        have hle2 : (N.filter (G.Adj b)).card ≤ 2 := by
          have hsub' : N.filter (G.Adj b) ⊆ N.erase b := fun t ht =>
            mem_erase.mpr ⟨(mem_filter.mp ht).2.ne', (mem_filter.mp ht).1⟩
          have := card_le_card hsub'
          rw [card_erase_of_mem hbN, h03.2] at this
          omega
        exact hex ⟨b, hbN, by omega⟩
      refine ⟨hax, ?_, by rw [hchg]; simp [haN, ha1], ?_⟩
      · apply hkey_of_del (fun s hs => hnoLone s (mem_of_mem_erase hs))
        intro s hs t ht hxs hxt hst
        have hsEr : s ∈ N.erase a :=
          mem_erase.mpr ⟨(mem_erase.mp hs).1, mem_filter.mpr ⟨mem_of_mem_erase hs, hxs⟩⟩
        have htEr : t ∈ N.erase a :=
          mem_erase.mpr ⟨(mem_erase.mp ht).1, mem_filter.mpr ⟨mem_of_mem_erase ht, hxt⟩⟩
        rw [hErBC] at hsEr htEr
        rcases mem_insert.mp hsEr with rfl | hs' <;> rcases mem_insert.mp htEr with rfl | ht'
        · exact hst.ne rfl
        · obtain rfl := mem_singleton.mp ht'; exact hbc hst
        · obtain rfl := mem_singleton.mp hs'; exact hbc hst.symm
        · obtain rfl := mem_singleton.mp hs'; obtain rfl := mem_singleton.mp ht'; exact hst.ne rfl
      · intro h2; rw [hchg] at h2; simp [haN, ha1] at h2
  · unfold chg at hpos; dsimp only at hpos
    change 0 < (if 4 ≤ N.card + P.card then _ else _) at hpos
    rw [if_neg hge, if_neg h11, if_neg h12, if_neg h02, if_neg h03] at hpos
    omega

private theorem row_chg_le {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.CliqueFree 4) {B F : Finset V} (hF : FreeSet G F) (hBF : B ⊆ F)
    (hFmax : ∀ F', FreeSet G F' → B ⊆ F' → F'.card ≤ F.card)
    {D : ℕ} (hcap : ∀ F', FreeSet G F' → F'.card ≤ D)
    (ht4 : D - F.card ≤ 4) {a : V} (ha : a ∈ F) :
    (∑ x ∈ Fᶜ, chg G F a x) ≤ 4 * (if a ∈ B then 1 + (D - F.card) else 1) := by
  have hins_max : ∀ x ∉ F, ¬ FreeSet G (insert x F) := by
    intro x hx hins
    have hle := hFmax (insert x F) hins (hBF.trans (subset_insert x F))
    rw [card_insert_of_notMem hx] at hle
    omega
  let R : V → V → Prop := fun x y => G.Adj x y ∧ ∃ z ∈ F.erase a, G.Adj x z ∧ G.Adj y z
  have hRsym : ∀ x y, R x y → R y x := fun _ _ ⟨h1, z, hz, h2, h3⟩ => ⟨h1.symm, z, hz, h3, h2⟩
  have hRirr : ∀ x, ¬ R x x := fun _ ⟨h1, _⟩ => h1.ne rfl
  let X := Fᶜ.filter (fun x => 0 < chg G F a x)
  let H := X.filter (fun x => 2 ≤ chg G F a x)
  let L := X.filter (fun x => chg G F a x = 1)
  have hX_prop : ∀ x ∈ X, G.Adj a x ∧ FreeSet G (insert x (F.erase a)) ∧ chg G F a x ≤ 4 := by
    intro x hx
    have ⟨hxF, hpos⟩ := mem_filter.mp hx
    have h := chg_props hG hF hins_max (mem_compl.mp hxF) hpos
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have hH_iso : ∀ x ∈ H, ∀ y ∈ X, ¬ R x y := by
    intro x hx y hy ⟨hxy, z, hz, hxz, hyz⟩
    have hxX := (mem_filter.mp hx).1
    have hx2 := (mem_filter.mp hx).2
    have ⟨hxF, hpos⟩ := mem_filter.mp hxX
    have hyF := (mem_filter.mp hy).1
    have hay := (hX_prop y hy).1
    exact (chg_props hG hF hins_max (mem_compl.mp hxF) hpos).2.2.2 hx2 y
      (mem_compl.mp hyF) hay hxy z hz ⟨hxz, hyz⟩
  let r : ℕ := if a ∈ B then 1 + (D - F.card) else 1
  have hr5 : r ≤ 5 := by dsimp [r]; split_ifs <;> omega
  have hInd_le : ∀ U ⊆ X, (∀ x ∈ U, ∀ y ∈ U, ¬ R x y) → U.card ≤ r := by
    intro U hUX hUind
    have hU_free : FreeSet G ((F.erase a) ∪ U) := by
      constructor
      · intro u hu v hv hl
        rcases mem_union.mp hu with huF | huU <;> rcases mem_union.mp hv with hvF | hvU
        · exact hF.1 u (mem_of_mem_erase huF) v (mem_of_mem_erase hvF) hl
        · exact (hX_prop v (hUX hvU)).2.1.1 u (mem_insert_of_mem huF) v (mem_insert_self _ _) hl
        · exact (hX_prop u (hUX huU)).2.1.1 u (mem_insert_self _ _) v (mem_insert_of_mem hvF) hl
        · exact hl.2 ⟨a, (hX_prop u (hUX huU)).1.symm, (hX_prop v (hUX hvU)).1.symm⟩
      · intro u hu v hv w hw ⟨huv, huw, hvw⟩
        rcases mem_union.mp hu with huF | huU <;>
          rcases mem_union.mp hv with hvF | hvU <;>
          rcases mem_union.mp hw with hwF | hwU
        · exact hF.2 u (mem_of_mem_erase huF) v (mem_of_mem_erase hvF) w (mem_of_mem_erase hwF)
            ⟨huv, huw, hvw⟩
        · exact (hX_prop w (hUX hwU)).2.1.2 u (mem_insert_of_mem huF) v (mem_insert_of_mem hvF)
            w (mem_insert_self _ _) ⟨huv, huw, hvw⟩
        · exact (hX_prop v (hUX hvU)).2.1.2 u (mem_insert_of_mem huF) v (mem_insert_self _ _)
            w (mem_insert_of_mem hwF) ⟨huv, huw, hvw⟩
        · exact hUind v hvU w hwU ⟨hvw, u, huF, huv.symm, huw.symm⟩
        · exact (hX_prop u (hUX huU)).2.1.2 u (mem_insert_self _ _) v (mem_insert_of_mem hvF)
            w (mem_insert_of_mem hwF) ⟨huv, huw, hvw⟩
        · exact hUind u huU w hwU ⟨huw, v, hvF, huv, hvw.symm⟩
        · exact hUind u huU v hvU ⟨huv, w, hwF, huw, hvw⟩
        · exact not_k4 hG (hX_prop u (hUX huU)).1 (hX_prop v (hUX hvU)).1 (hX_prop w (hUX hwU)).1
            huv huw hvw
    have hdisj : Disjoint (F.erase a) U :=
      Finset.disjoint_left.mpr fun z hzF hzU =>
        (mem_compl.mp (mem_filter.mp (hUX hzU)).1) (mem_of_mem_erase hzF)
    have hcard_u : ((F.erase a) ∪ U).card = F.card - 1 + U.card := by
      rw [card_union_of_disjoint hdisj, card_erase_of_mem ha]
    have hFpos : 1 ≤ F.card := Finset.card_pos.mpr ⟨a, ha⟩
    by_cases haB : a ∈ B
    · have hle := hcap _ hU_free
      dsimp [r]; rw [if_pos haB]; omega
    · have hBsub : B ⊆ (F.erase a) ∪ U := fun z hz =>
        mem_union_left _ (mem_erase.mpr ⟨fun h => haB (h ▸ hz), hBF hz⟩)
      have hle := hFmax _ hU_free hBsub
      dsimp [r]; rw [if_neg haB]; omega
  have hH_le : H.card ≤ r :=
    hInd_le H (filter_subset _ X) (fun x hx y hy => hH_iso x hx y (filter_subset _ X hy))
  have hL_tf : ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, ¬ (R x y ∧ R x z ∧ R y z) := by
    intro x hx y hy z hz ⟨hxy, hxz, hyz⟩
    exact not_k4 hG (hX_prop x (filter_subset _ X hx)).1
      (hX_prop y (filter_subset _ X hy)).1 (hX_prop z (filter_subset _ X hz)).1
      hxy.1 hxz.1 hyz.1
  have hL_ind : ∀ U ⊆ L, (∀ x ∈ U, ∀ y ∈ U, ¬ R x y) → U.card ≤ r - H.card := by
    intro U hUL hUind
    have hUX : U ⊆ X := hUL.trans (filter_subset _ X)
    have hdisj : Disjoint H U :=
      Finset.disjoint_left.mpr fun z hzH hzU => by
        have h2 := (mem_filter.mp hzH).2
        have h1 := (mem_filter.mp (hUL hzU)).2
        omega
    have hHU_ind : ∀ x ∈ H ∪ U, ∀ y ∈ H ∪ U, ¬ R x y := by
      intro x hx y hy
      rcases mem_union.mp hx with hxH | hxU <;> rcases mem_union.mp hy with hyH | hyU
      · exact hH_iso x hxH y (filter_subset _ X hyH)
      · exact hH_iso x hxH y (hUX hyU)
      · exact fun h => hH_iso y hyH x (hUX hxU) (hRsym _ _ h)
      · exact hUind x hxU y hyU
    have hle := hInd_le (H ∪ U) (union_subset (filter_subset _ X) hUX) hHU_ind
    rw [card_union_of_disjoint hdisj] at hle
    omega
  let q := r - H.card
  have hq5 : q ≤ 5 := by omega
  have hL_2 : 2 * L.card ≤ q * (q + 3) := triangleFree_card_le R hRsym hRirr q L hL_tf hL_ind
  have hL_4q : L.card ≤ 4 * q := by
    have hpoly : q * (q + 3) ≤ 8 * q := by
      have : q * q ≤ 5 * q := Nat.mul_le_mul_right q hq5
      linarith
    omega
  have hX_split : X = H ∪ L := by
    ext x
    simp only [mem_union, H, L, mem_filter]
    constructor
    · intro hxX
      have hpos := (mem_filter.mp hxX).2
      by_cases h2 : 2 ≤ chg G F a x
      · exact Or.inl ⟨hxX, h2⟩
      · exact Or.inr ⟨hxX, by omega⟩
    · rintro (⟨hxX, _⟩ | ⟨hxX, _⟩) <;> exact hxX
  have hHL_disj : Disjoint H L :=
    Finset.disjoint_left.mpr fun z hzH hzL => by
      have h2 := (mem_filter.mp hzH).2
      have h1 := (mem_filter.mp hzL).2
      omega
  have hsum_eq : (∑ x ∈ Fᶜ, chg G F a x) = ∑ x ∈ X, chg G F a x := by
    symm
    apply Finset.sum_subset (filter_subset _ Fᶜ)
    intro x hx hxX
    simp only [mem_filter] at hxX
    have : ¬ 0 < chg G F a x := fun h => hxX ⟨hx, h⟩
    omega
  rw [hsum_eq, hX_split, Finset.sum_union hHL_disj]
  have hH_sum : (∑ x ∈ H, chg G F a x) ≤ 4 * H.card := by
    calc
      (∑ x ∈ H, chg G F a x) ≤ ∑ _x ∈ H, (4 : ℕ) :=
        Finset.sum_le_sum fun x hx => (hX_prop x (filter_subset _ X hx)).2.2
      _ = 4 * H.card := by simp [Nat.mul_comm]
  have hL_sum : (∑ x ∈ L, chg G F a x) = L.card := by
    calc
      (∑ x ∈ L, chg G F a x) = ∑ _x ∈ L, (1 : ℕ) :=
        Finset.sum_congr rfl fun x hx => (mem_filter.mp hx).2
      _ = L.card := by simp
  change (∑ x ∈ H, chg G F a x) + (∑ x ∈ L, chg G F a x) ≤ 4 * r
  omega

private theorem anchored_release_bound {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.CliqueFree 4) {B F : Finset (Fin n)} (hF : FreeSet G F) (hBF : B ⊆ F)
    (hFmax : ∀ F', FreeSet G F' → B ⊆ F' → F'.card ≤ F.card)
    {D : ℕ} (hcap : ∀ F', FreeSet G F' → F'.card ≤ D) (ht4 : D - F.card ≤ 4) :
    4 * (n - F.card) + (∑ x ∈ Fᶜ, (wInc G F x - 4)) + (∑ a ∈ F, (F.filter (G.Adj a)).card) ≤
      (∑ a ∈ F, ((univ.filter (G.Adj a)).card + (univ.filter (Lone G a)).card)) +
        2 * F.card + 2 * (D - F.card) * B.card := by
  have hins_max : ∀ x ∉ F, ¬ FreeSet G (insert x F) := by
    intro x hx hins
    have hle := hFmax (insert x F) hins (hBF.trans (subset_insert x F))
    rw [card_insert_of_notMem hx] at hle
    omega
  have hsum_out :
      8 * Fᶜ.card + 2 * (∑ x ∈ Fᶜ, (wInc G F x - 4)) ≤
        2 * (∑ x ∈ Fᶜ, wInc G F x) + ∑ x ∈ Fᶜ, ∑ a ∈ F, chg G F a x := by
    calc
      8 * Fᶜ.card + 2 * (∑ x ∈ Fᶜ, (wInc G F x - 4))
          = ∑ x ∈ Fᶜ, (8 + 2 * (wInc G F x - 4)) := by
            simp [Finset.sum_add_distrib, Finset.mul_sum, Nat.mul_comm]
      _ ≤ ∑ x ∈ Fᶜ, (2 * wInc G F x + ∑ a ∈ F, chg G F a x) :=
            Finset.sum_le_sum fun x hx => chg_sum_outsider hF hins_max (mem_compl.mp hx)
      _ = 2 * (∑ x ∈ Fᶜ, wInc G F x) + ∑ x ∈ Fᶜ, ∑ a ∈ F, chg G F a x := by
            simp [Finset.sum_add_distrib, Finset.mul_sum]
  have hsum_chg : (∑ x ∈ Fᶜ, ∑ a ∈ F, chg G F a x) ≤ 4 * F.card + 4 * (D - F.card) * B.card := by
    rw [Finset.sum_comm]
    calc
      (∑ a ∈ F, ∑ x ∈ Fᶜ, chg G F a x)
          ≤ ∑ a ∈ F, (4 * (if a ∈ B then 1 + (D - F.card) else 1)) :=
            Finset.sum_le_sum fun a ha => row_chg_le hG hF hBF hFmax hcap ht4 ha
      _ = ∑ a ∈ F, (4 + if a ∈ B then 4 * (D - F.card) else 0) := by
            apply Finset.sum_congr rfl; intro a _; split_ifs <;> ring
      _ = 4 * F.card + ∑ a ∈ F.filter (· ∈ B), (4 * (D - F.card)) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_filter]; simp [Nat.mul_comm]
      _ = 4 * F.card + 4 * (D - F.card) * B.card := by
            have heq : F.filter (· ∈ B) = B := by
              ext a; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hBF h, h⟩⟩
            rw [heq]; simp [Nat.mul_comm]
  have hadj_dc :
      (∑ x ∈ Fᶜ, (F.filter (G.Adj x)).card) + (∑ a ∈ F, (F.filter (G.Adj a)).card) =
        ∑ a ∈ F, (univ.filter (G.Adj a)).card := by
    rw [sum_filter_counts G.Adj (fun _ _ => G.adj_comm _ _) Fᶜ F, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    have hdis : Disjoint (Fᶜ.filter (G.Adj a)) (F.filter (G.Adj a)) :=
      Finset.disjoint_left.mpr fun _ hx hy =>
        (mem_compl.mp (mem_filter.mp hx).1) (mem_filter.mp hy).1
    rw [← Finset.card_union_of_disjoint hdis]
    congr 1; ext y; simp only [mem_union, mem_filter, mem_compl, mem_univ, true_and]; tauto
  have hlone_dc :
      (∑ x ∈ Fᶜ, (F.filter (Lone G x)).card) = ∑ a ∈ F, (univ.filter (Lone G a)).card := by
    rw [sum_filter_counts (Lone G) (fun _ _ => ⟨lone_symm, lone_symm⟩) Fᶜ F]
    apply Finset.sum_congr rfl
    intro a ha
    congr 1; ext y; simp only [mem_filter, mem_compl, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨fun hyF => hF.1 a ha y hyF h, h⟩⟩
  have hW : (∑ x ∈ Fᶜ, wInc G F x) + (∑ a ∈ F, (F.filter (G.Adj a)).card) =
      ∑ a ∈ F, ((univ.filter (G.Adj a)).card + (univ.filter (Lone G a)).card) := by
    have h1 : (∑ x ∈ Fᶜ, wInc G F x) =
        (∑ x ∈ Fᶜ, (F.filter (G.Adj x)).card) + ∑ x ∈ Fᶜ, (F.filter (Lone G x)).card :=
      Finset.sum_add_distrib
    rw [h1, Finset.sum_add_distrib]
    omega
  have hcard : Fᶜ.card = n - F.card := by rw [Finset.card_compl, Fintype.card_fin]
  have h2t : 4 * (D - F.card) * B.card = 2 * (2 * (D - F.card) * B.card) := by ring
  omega

private theorem sum_common_eq_six_triangles {n : ℕ} (C : SimpleGraph (Fin n)) :
    (∑ v : Fin n, ∑ a ∈ C.neighborFinset v, (C.neighborFinset v ∩ C.neighborFinset a).card) =
      6 * (C.cliqueFinset 3).card := by
  let S : Finset (Fin n × Fin n × Fin n) :=
    univ.filter (fun p => C.Adj p.1 p.2.1 ∧ C.Adj p.1 p.2.2 ∧ C.Adj p.2.1 p.2.2)
  have hLHS :
      (∑ v : Fin n, ∑ a ∈ C.neighborFinset v, (C.neighborFinset v ∩ C.neighborFinset a).card) =
        S.card := by
    have h1 : S.card = ∑ v : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        if C.Adj v a ∧ C.Adj v b ∧ C.Adj a b then (1 : ℕ) else 0 := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type]
    rw [h1]
    apply Finset.sum_congr rfl
    intro v _
    have hfv : (univ.filter (fun a => C.Adj v a)) = C.neighborFinset v := by
      ext a; simp [SimpleGraph.mem_neighborFinset]
    calc
      (∑ a ∈ C.neighborFinset v, (C.neighborFinset v ∩ C.neighborFinset a).card)
          = ∑ a ∈ C.neighborFinset v, ∑ b : Fin n,
              if C.Adj v b ∧ C.Adj a b then (1 : ℕ) else 0 := by
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
            congr 1; ext b; simp [SimpleGraph.mem_neighborFinset]
      _ = ∑ a : Fin n, if C.Adj v a then
            (∑ b : Fin n, if C.Adj v b ∧ C.Adj a b then (1 : ℕ) else 0) else 0 := by
            rw [← hfv, Finset.sum_filter]
      _ = ∑ a : Fin n, ∑ b : Fin n,
            if C.Adj v a ∧ C.Adj v b ∧ C.Adj a b then (1 : ℕ) else 0 := by
            apply Finset.sum_congr rfl; intro a _
            by_cases hva : C.Adj v a <;> simp [hva]
  have hRHS : S.card = 6 * (C.cliqueFinset 3).card := by
    let f : Fin n × Fin n × Fin n → Finset (Fin n) := fun p => {p.1, p.2.1, p.2.2}
    have hmaps : ∀ p ∈ S, f p ∈ C.cliqueFinset 3 := by
      intro p hp
      obtain ⟨h1, h2, h3⟩ := (mem_filter.mp hp).2
      rw [SimpleGraph.mem_cliqueFinset_iff]
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [f, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact (hxy rfl).elim
        · exact h1
        · exact h2
        · exact h1.symm
        · exact (hxy rfl).elim
        · exact h3
        · exact h2.symm
        · exact h3.symm
        · exact (hxy rfl).elim
      · dsimp [f]
        rw [card_insert_of_notMem (by simp [h1.ne, h2.ne]),
            card_insert_of_notMem (by simp [h3.ne]), card_singleton]
    have hfib := Finset.card_eq_sum_card_fiberwise hmaps
    rw [hfib]
    calc
      (∑ t ∈ C.cliqueFinset 3, (S.filter (fun p => f p = t)).card)
          = ∑ _t ∈ C.cliqueFinset 3, (6 : ℕ) := by
            apply Finset.sum_congr rfl
            intro t ht
            obtain ⟨htcl, ht3⟩ := SimpleGraph.mem_cliqueFinset_iff.mp ht
            obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp ht3
            have h1 : C.Adj x y := htcl (by simp) (by simp) hxy
            have h2 : C.Adj x z := htcl (by simp) (by simp) hxz
            have h3 : C.Adj y z := htcl (by simp) (by simp) hyz
            have heq : S.filter (fun p => f p = {x, y, z}) =
                {(x, y, z), (x, z, y), (y, x, z), (y, z, x), (z, x, y), (z, y, x)} := by
              ext ⟨u, v, w⟩
              simp only [S, f, mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
                Prod.mk.injEq]
              constructor
              · rintro ⟨⟨huv, huw, hvw⟩, hset⟩
                have hu : u ∈ ({x, y, z} : Finset (Fin n)) := hset ▸ by simp
                have hv : v ∈ ({x, y, z} : Finset (Fin n)) := hset ▸ by simp
                have hw : w ∈ ({x, y, z} : Finset (Fin n)) := hset ▸ by simp
                simp only [mem_insert, mem_singleton] at hu hv hw
                rcases hu with rfl | rfl | rfl <;>
                  rcases hv with rfl | rfl | rfl <;>
                  rcases hw with rfl | rfl | rfl <;>
                  first
                  | exact (huv.ne rfl).elim
                  | exact (huw.ne rfl).elim
                  | exact (hvw.ne rfl).elim
                  | simp
              · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                  ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
                · exact ⟨⟨h1, h2, h3⟩, rfl⟩
                · refine ⟨⟨h2, h1, h3.symm⟩, ?_⟩; ext t; simp; tauto
                · refine ⟨⟨h1.symm, h3, h2⟩, ?_⟩; ext t; simp; tauto
                · refine ⟨⟨h3, h1.symm, h2.symm⟩, ?_⟩; ext t; simp; tauto
                · refine ⟨⟨h2.symm, h3.symm, h1⟩, ?_⟩; ext t; simp; tauto
                · refine ⟨⟨h3.symm, h2.symm, h1.symm⟩, ?_⟩; ext t; simp; tauto
            rw [heq]
            rw [card_insert_of_notMem (by simp [hxy, hxz, hyz]),
                card_insert_of_notMem (by simp [hxy, hxz, hyz]),
                card_insert_of_notMem (by simp [hxy, hxz, hyz, hxz.symm, hyz.symm]),
                card_insert_of_notMem (by simp [hxy, hyz, hyz.symm]),
                card_insert_of_notMem (by simp [hxy]),
                card_singleton]
      _ = 6 * (C.cliqueFinset 3).card := by simp [Nat.mul_comm]
  rw [hLHS, hRHS]


private abbrev V := Fin 61
private abbrev Nodes := Finset V
private abbrev Gr := SimpleGraph V

private lemma free_union {G : Gr} {S T : Nodes} (hS : FreeSet G S) (hT : FreeSet G T)
    (no : ∀ a ∈ S, ∀ b ∈ T, ¬ G.Adj a b) : FreeSet G (S ∪ T) := by
  constructor
  · intro a ha b hb h
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact hS.1 a ha b hb h
    · exact no a ha b hb h.1
    · exact no b hb a ha h.1.symm
    · exact hT.1 a ha b hb h
  · intro a ha b hb c hc h
    rcases mem_union.mp ha with ha|ha
    · exact hS.2 a ha b ((mem_union.mp hb).resolve_right fun hb => no a ha b hb h.1)
        c ((mem_union.mp hc).resolve_right fun hc => no a ha c hc h.2.1) h
    · exact hT.2 a ha b ((mem_union.mp hb).resolve_left fun hb => no b hb a ha h.1.symm)
        c ((mem_union.mp hc).resolve_left fun hc => no c hc a ha h.2.1.symm) h

private lemma hand (G : Gr) (S : Nodes) : Even (∑ a ∈ S, (S.filter (G.Adj a)).card) := by
  let f := fun a b => if G.Adj a b ∧ a < b then 1 else 0
  refine ⟨∑ a ∈ S, ∑ b ∈ S, f a b, ?_⟩
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib, card_eq_sum_ones, Finset.sum_filter]
  refine sum_congr rfl fun b _ => ?_
  dsimp [f]
  rw [G.adj_comm b a]
  by_cases h : G.Adj a b
  · rcases h.ne.lt_or_gt with l|l <;> simp [h,l,l.not_gt]
  · simp [h]

private lemma ram (G : Gr) (hG : G.CliqueFree 4) (q : ℕ) (S : Nodes)
    (cap : ∀ T ⊆ S, FreeSet G T → T.card ≤ q) :
    S.card ≤ (if q = 0 then 0 else if q = 1 then 2 else if q = 2 then 5 else if q = 3 then 8 else 13)
      ∨ 4 < q := by
  induction q generalizing S with
  | zero =>
    by_cases hn : S.Nonempty
    · obtain ⟨x,hx⟩ := hn
      have h := cap {x} (singleton_subset_iff.mpr hx) (by simp [FreeSet,Lone])
      simp at h
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  | succ q ih =>
    by_cases hq : 4 ≤ q
    · exact .inr (by omega)
    have bounds : ∀ x ∈ S, (S.filter (G.Adj x)).card ≤ q+1 ∧
        S.card ≤ 1 + (S.filter (G.Adj x)).card +
          (if q=0 then 0 else if q=1 then 2 else if q=2 then 5 else if q=3 then 8 else 13) := by
      intro x hx
      let U := (S.erase x).filter (fun y => ¬ G.Adj x y)
      have small := ih U (by
        intro T sub good
        have hnx : ∀ y ∈ T, ¬ G.Adj x y := fun y hy => (mem_filter.mp (sub hy)).2
        have h := cap (insert x T) (insert_subset hx (sub.trans
          ((filter_subset _ _).trans (erase_subset _ _)))) (free_insert good
          (fun a ha h => hnx a ha h.1) (fun a ha b _ hadj => (hnx a ha hadj).elim))
        rw [card_insert_of_notMem (by intro h; exact (mem_erase.mp (mem_filter.mp (sub h)).1).1 rfl)] at h
        omega)
      have e := card_filter_add_card_filter_not (s := S.erase x) (p := G.Adj x)
      have eq : (S.erase x).filter (G.Adj x) = S.filter (G.Adj x) := by
        ext y
        simp only [mem_filter,mem_erase]
        exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩
      rw [eq,card_erase_of_mem hx] at e
      have up := cap _ (filter_subset (G.Adj x) S) (free_subset
        (fun y hy => mem_filter.mpr ⟨mem_univ y, (mem_filter.mp hy).2⟩) (free_neighbors hG x))
      dsimp [U] at small
      exact ⟨up, by omega⟩
    by_cases hn : S.Nonempty
    · obtain ⟨x,hx⟩ := hn
      have b := bounds x hx
      have not9 : q = 2 → S.card ≠ 9 := by
        rintro rfl hnine
        have h := hand G S
        have heq : (∑ a ∈ S, (S.filter (G.Adj a)).card) = ∑ _a ∈ S, 3 := by
          apply sum_congr rfl
          intro a ha
          have := bounds a ha
          norm_num at this
          omega
        rw [heq,sum_const,smul_eq_mul,hnine] at h
        norm_num at h
      interval_cases q <;> norm_num at * <;> omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

private noncomputable def N (C : Gr) (v : V) := univ.filter (C.Adj v)
private lemma nmem {C : Gr} {v a : V} : a ∈ N C v ↔ C.Adj v a := by simp [N]
private lemma ncard (C : Gr) (v : V) : (N C v).card = C.degree v := by
  rw [← card_neighborFinset_eq_degree]
  congr 1
  ext a; simp [N]

private noncomputable def J (C : Gr) (B : Nodes) := ∑ a ∈ B, (B.filter (C.Adj a)).card
private noncomputable def K (C : Gr) (B : Nodes) :=
  ∑ a ∈ B, ∑ b ∈ B.filter (C.Adj a), min 5 ((N C a ∩ N C b).card)

private lemma jmono {C G : Gr} (cg : C ≤ G) {B F : Nodes} (bf : B ⊆ F) :
    J C B ≤ J G F := by
  unfold J
  refine le_trans (b := ∑ a ∈ B, (F.filter (G.Adj a)).card) ?_ (sum_le_sum_of_subset bf)
  exact sum_le_sum fun a _ => card_le_card fun b hb =>
    mem_filter.mpr ⟨bf (mem_filter.mp hb).1,cg (mem_filter.mp hb).2⟩

private lemma local_bound (G C : Gr) (hg : G.CliqueFree 4) (cg : C ≤ G)
    (cap : ∀ F, FreeSet G F → F.card ≤ 12)
    (rows : ∀ a, wInc G univ a ≤ 24)
    (active : ∀ a, 0 < C.degree a → wInc G univ a ≤ 14)
    (v : V) (hv : 8 ≤ C.degree v) (common : ∀ a b, C.Adj a b → ∃ x, C.Adj a x ∧ C.Adj b x)
    (S : Nodes) (hs : FreeSet G S) (sub : N C v ⊆ S)
    (act : ∀ a ∈ S, 0 < C.degree a) :
    J G S + C.degree v + 10 * S.card ≤ 120 := by
  have bs := card_le_card sub
  rw [ncard] at bs
  let L := univ.powerset.filter fun F => FreeSet G F ∧ S ⊆ F
  have m : S ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hs,Subset.rfl⟩
  obtain ⟨F,hF,hm⟩ := exists_max_image L Finset.card ⟨S,m⟩
  have ⟨good,sf⟩ := (mem_filter.mp hF).2
  have maxF : ∀ T, FreeSet G T → S ⊆ T → T.card ≤ F.card := fun T g ht =>
    hm T (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),g,ht⟩)
  have fc := cap F good
  have sc := card_le_card sf
  have rel := anchored_release_bound hg good sf maxF cap (by omega)
  have bf := sub.trans sf
  have vo : v ∉ F := by
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (N C v).card by rw [ncard]; omega)
    obtain ⟨b,hb,h⟩ := common v a (nmem.mp ha)
    exact fun h' => good.2 v h' a (bf ha) b (bf (nmem.mpr hb)) ⟨cg (nmem.mp ha),cg hb,cg h⟩
  have sur : C.degree v - 4 ≤ ∑ x ∈ Fᶜ, (wInc G F x - 4) := by
    have ll : N C v ⊆ F.filter (G.Adj v) := fun a ha => mem_filter.mpr ⟨bf ha,cg (nmem.mp ha)⟩
    have h := card_le_card ll
    rw [ncard] at h
    refine le_trans ?_ (single_le_sum (f := fun x => wInc G F x - 4)
      (fun _ _ => Nat.zero_le _) (mem_compl.mpr vo))
    unfold wInc; omega
  have budget : (∑ a ∈ F, wInc G univ a) + 10*S.card ≤ 24*F.card := by
    have e := sum_sdiff sf (f := fun a => wInc G univ a)
    have l : (∑ a ∈ F \ S, wInc G univ a) ≤ ∑ _a ∈ F \ S, 24 :=
      sum_le_sum fun a _ => rows a
    have r : (∑ a ∈ S, wInc G univ a) ≤ ∑ _a ∈ S, 14 :=
      sum_le_sum fun a ha => active a (act a ha)
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset sf] at l
    rw [sum_const,smul_eq_mul] at r
    omega
  have jm := jmono (le_refl G) sf
  have mul := Nat.mul_le_mul_left (2*(12-F.card)) (sc.trans fc)
  change 4*(61-F.card) + (∑ x ∈ Fᶜ, (wInc G F x - 4)) + J G F ≤ (∑ a ∈ F, wInc G univ a) + 2*F.card + 2*(12-F.card)*S.card at rel
  omega

private lemma double (C : Gr) (B : Nodes) :
    (∑ x : V, J C (B.filter (C.Adj x))) =
    ∑ a ∈ B, ∑ b ∈ B.filter (C.Adj a), (N C a ∩ N C b).card := by
  have exp (x : V) : J C (B.filter (C.Adj x)) =
      ∑ a ∈ B, ∑ b ∈ B.filter (C.Adj a), if x ∈ N C a ∩ N C b then 1 else 0 := by
    unfold J
    rw [sum_filter]
    apply sum_congr rfl; intro a _
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    by_cases ha : C.Adj x a
    · rw [if_pos ha]
      congr 1
      ext b
      simp only [mem_filter,mem_inter,nmem,ha.symm,true_and,C.adj_comm b x]
      tauto
    · rw [if_neg ha,eq_comm,card_eq_zero]
      exact eq_empty_iff_forall_notMem.mpr fun b hb => ha (nmem.mp (mem_inter.mp (mem_filter.mp hb).2).1).symm
  simp_rw [exp]
  rw [sum_comm]
  apply sum_congr rfl; intro a _
  rw [sum_comm]
  apply sum_congr rfl; intro b _
  rw [sum_ite_mem,univ_inter,sum_const,smul_eq_mul,mul_one]

private lemma global (C : Gr) :
    5*(∑ v, J C (N C v)) ≤ (∑ v, K C (N C v)) + 6*(∑ v, C.degree v) := by
  have eq (v : V) : K C (N C v) =
      ∑ a : V, ∑ b ∈ N C a, if v ∈ N C a ∩ N C b then min 5 (N C a ∩ N C b).card else 0 := by
    unfold K
    conv_lhs => arg 1; unfold N
    rw [sum_filter]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_filter]
    by_cases ha : C.Adj v a
    · rw [if_pos ha]
      apply sum_congr _ (fun b _ => rfl)
      ext b
      simp only [mem_filter,mem_inter,nmem,ha.symm,true_and,C.adj_comm b v]
      tauto
    · rw [if_neg ha,eq_comm]
      exact sum_eq_zero fun b hb => (ha (nmem.mp (mem_inter.mp (mem_filter.mp hb).2).1).symm).elim
  have ke : (∑ v, K C (N C v)) =
      ∑ a : V, ∑ b ∈ N C a, (N C a ∩ N C b).card * min 5 (N C a ∩ N C b).card := by
    simp_rw [eq]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_ite_mem,univ_inter,sum_const,smul_eq_mul]
  have je := double C univ
  change (∑ v, J C (N C v)) = ∑ a : V, ∑ b ∈ N C a, (N C a ∩ N C b).card at je
  rw [je,ke,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [mul_sum,← ncard C a,show 6*(N C a).card = ∑ _b ∈ N C a, 6 by simp [Nat.mul_comm],
    ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  generalize (N C a ∩ N C b).card = n
  by_cases hn : 5 ≤ n
  · rw [min_eq_left hn]; omega
  · interval_cases n <;> decide

private lemma high (G C : Gr) (v : V) (B : Nodes) (bv : B = N C v)
    (hg : G.CliqueFree 4) (cg : C ≤ G)
    (cap : ∀ F, FreeSet G F → F.card ≤ 12)
    (bc : B.card = 8) (hdeg : ∀ a ∈ B, 8 ≤ C.degree a ∧ G.degree a ≤ 11)
    (bf : FreeSet G B)
    (hJ : 22 ≤ J C B)
    (two : ∀ x ∉ B, 0 < (B.filter (G.Adj x)).card →
      (B.filter (C.Adj x)).card + 2 ≤ 2 * (B.filter (G.Adj x)).card) :
    2 * K C B + 15 * J C B < 504 := by
  let Z := univ \ insert v B
  let D := Z.filter (fun x => 0 < (B.filter (G.Adj x)).card)
  have vo : v ∉ B := by simp [bv,N]
  have zc : Z.card = 52 := by simp [Z,card_sdiff_of_subset,vo,bc]
  have dc : 39 ≤ D.card := by
    let Y := Z \ D
    have lon : ∀ a ∈ B, ∀ x ∈ Y, ¬ G.Adj a x := by
      intro a ha x hx h
      exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,
        card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,h.symm⟩⟩⟩)
    have bd := ram G hg 4 Y (by
      intro U sub good
      have h := cap _ (free_union bf good fun a ha x hx => lon a ha x (sub hx))
      have dis : Disjoint B U := disjoint_left.mpr fun a ha hU =>
        (mem_sdiff.mp (mem_sdiff.mp (sub hU)).1).2 (mem_insert_of_mem ha)
      rw [card_union_of_disjoint dis] at h
      omega)
    have y : Y.card ≤ 13 := by norm_num at bd; exact bd
    dsimp [Y] at y
    rw [card_sdiff_of_subset (show D ⊆ Z from filter_subset _ _)] at y
    omega
  let hits (H : Gr) (x : V) := (B.filter (H.Adj x)).card
  have part (f : V → ℕ) (zero : ∀ x ∈ Z, x ∉ D → f x = 0) :
      (∑ x, f x) = (∑ x ∈ D, f x) + (f v + ∑ x ∈ B, f x) := by
    rw [sum_subset (show D ⊆ Z from filter_subset _ _) zero, ← sum_insert vo]
    exact (sum_sdiff (subset_univ (insert v B)) (f := f)).symm
  have co (x : V) : hits C x ≤ hits G x :=
    card_le_card fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,cg (mem_filter.mp ha).2⟩
  have z (x : V) (hx : x ∈ Z) (hn : x ∉ D) : hits G x = 0 :=
    Nat.eq_zero_of_not_pos fun h => hn (mem_filter.mpr ⟨hx,h⟩)
  have partH (H : Gr) (sub : H ≤ G) (sub' : C ≤ H) :
      (∑ x ∈ D, hits H x) + (8 + J H B) = ∑ a ∈ B, H.degree a := by
    have hv : B.filter (H.Adj v) = B := filter_true_of_mem fun a ha =>
      sub' (nmem.mp (bv ▸ ha : a ∈ N C v))
    have eq := part (hits H) (by
      intro x hx hn
      have h : hits H x ≤ hits G x := card_le_card fun a ha =>
        mem_filter.mpr ⟨(mem_filter.mp ha).1,sub (mem_filter.mp ha).2⟩
      exact Nat.eq_zero_of_le_zero (h.trans (z x hx hn).le))
    have vv : hits H v = 8 := by unfold hits; rw [hv,bc]
    rw [vv] at eq
    rw [← show (∑ x, hits H x) = (∑ x ∈ D, hits H x) + (8 + J H B) from eq]
    unfold hits
    rw [sum_filter_counts H.Adj (fun a b => H.adj_comm a b)]
    exact sum_congr rfl fun a _ => ncard H a
  have SG : (∑ x ∈ D, hits G x) + J C B ≤ 80 := by
    have q := partH G le_rfl cg
    have r : (∑ a ∈ B, G.degree a) ≤ ∑ _a ∈ B, 11 :=
      sum_le_sum fun a ha => (hdeg a ha).2
    rw [sum_const,smul_eq_mul,bc] at r
    have h := jmono cg (Subset.refl B)
    omega
  have SC : 56 ≤ (∑ x ∈ D, hits C x) + J C B := by
    have q := partH C cg le_rfl
    have r : (∑ _a ∈ B, 8) ≤ ∑ a ∈ B, C.degree a :=
      sum_le_sum fun a ha => (hdeg a ha).1
    rw [sum_const,smul_eq_mul,bc] at r
    omega
  have tw (x : V) (hx : x ∈ D) : hits C x + 2 ≤ 2*hits G x :=
    two x (fun h => (mem_sdiff.mp (mem_filter.mp hx).1).2 (mem_insert_of_mem h)) (mem_filter.mp hx).2
  have all (S : Nodes) (s : S ⊆ D) :
      (∑ x ∈ S, hits C x) + S.card * 2 ≤ 2*∑ x ∈ S, hits G x := by
    simpa only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] using
      sum_le_sum (s := S) fun x hx => tw x (s hx)
  have jle : J C B ≤ 26 := by have := all D (Subset.refl _); omega
  let r (x : V) := J C (B.filter (C.Adj x))
  have small (x : V) (hx : x ∈ D) : r x + 5*hits C x + 12 ≤ 12*hits G x := by
    have short := all (D.erase x) (erase_subset _ _)
    rw [card_erase_of_mem hx] at short
    have ec := sum_erase_add _ (hits C) hx
    have eg := sum_erase_add _ (hits G) hx
    have tx := tw x hx
    have cx := co x
    have six : hits C x ≤ 6 := by omega
    let U := B.filter (C.Adj x)
    have b : r x ≤ hits C x * (hits C x - 1) := by
      change J C U ≤ U.card*(U.card-1)
      unfold J
      rw [← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun a ha => ?_
      rw [← card_erase_of_mem ha]
      exact card_le_card fun b hb => mem_erase.mpr ⟨(mem_filter.mp hb).2.ne.symm,(mem_filter.mp hb).1⟩
    generalize hits C x = t at b six tx cx ⊢
    interval_cases t <;> norm_num at b tx cx ⊢ <;> omega
  have rr := sum_le_sum small
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at rr
  have k : K C B ≤ (∑ x ∈ D, r x) + J C B := by
    have eq := part r (by
      intro x hx hn
      have h : (B.filter (C.Adj x)).card = 0 := Nat.eq_zero_of_le_zero ((co x).trans (z x hx hn).le)
      simp [r,card_eq_zero.mp h,J])
    have inside (x : V) (hx : x ∈ B) : r x = 0 := by
      refine sum_eq_zero fun a ha => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
      intro b hb
      obtain ⟨hb,ab⟩ := mem_filter.mp hb
      exact bf.2 x hx a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
        ⟨cg (mem_filter.mp ha).2,cg (mem_filter.mp hb).2,cg ab⟩
    have rv : r v = J C B := by
      unfold r
      rw [filter_true_of_mem (show ∀ a ∈ B, C.Adj v a from fun a ha => nmem.mp (bv ▸ ha))]
    rw [rv,sum_eq_zero inside,add_zero] at eq
    rw [← eq]
    unfold r
    rw [double]
    exact sum_le_sum fun a _ => sum_le_sum fun b _ => min_le_right _ _
  omega

private lemma criticalImpossible (G C : Gr) (hg : G.CliqueFree 4) (cg : C ≤ G)
    (cap : ∀ F, FreeSet G F → F.card ≤ 12)
    (dG : ∀ v, G.degree v ≤ 12)
    (edge : ∃ u v, C.Adj u v)
    (dense : C.edgeFinset.card ≤ (C.cliqueFinset 3).card)
    (dC : ∀ v, 0 < C.degree v → 8 ≤ C.degree v)
    (common : ∀ a b, C.Adj a b → ∃ w, C.Adj a w ∧ C.Adj b w)
    (nonfull : ∀ v, 0 < C.degree v → G.degree v < 12) : False := by
  have pos {a b : V} (h : C.Adj a b) : 0 < C.degree a := by
    rw [← ncard]
    exact card_pos.mpr ⟨b,nmem.mpr h⟩
  have live (x a : V) (h : C.Adj x a) : ¬ Lone G x a := by
    obtain ⟨w,xw,aw⟩ := common x a h
    exact fun l => l.2 ⟨w,cg xw,cg aw⟩
  have row (a : V) : wInc G univ a + C.degree a ≤ 2 * G.degree a := by
    let L := univ.filter (Lone G a)
    have sub : L ∪ N C a ⊆ N G a := union_subset
      (fun b hb => nmem.mpr (mem_filter.mp hb).2.1) (fun b hb => nmem.mpr (cg (nmem.mp hb)))
    have dis : Disjoint L (N C a) := disjoint_left.mpr fun b hb h => live a b (nmem.mp h) (mem_filter.mp hb).2
    have le := card_le_card sub
    rw [card_union_of_disjoint dis,ncard,ncard] at le
    change (N G a).card + L.card + C.degree a ≤ _
    rw [ncard]; omega
  have rows (a : V) : wInc G univ a ≤ 24 := by have := row a; have := dG a; omega
  have active (a : V) (h : 0 < C.degree a) : wInc G univ a ≤ 14 := by
    have := row a; have := nonfull a h; have := dC a h; omega
  have strict (v : V) (hv : 0 < C.degree v) :
      2 * K C (N C v) + 15 * J C (N C v) < 63 * C.degree v := by
    let B := N C v
    have vv := dC v hv
    have bf : FreeSet G B := free_subset
      (fun a ha => mem_filter.mpr ⟨mem_univ _,cg (nmem.mp ha)⟩) (free_neighbors hg v)
    have act : ∀ a ∈ B, 0 < C.degree a := fun a ha => pos (nmem.mp ha).symm
    have loc := local_bound G C hg cg cap rows active v vv common
    have jo := loc B bf (Subset.refl _) act
    have bc : B.card = C.degree v := ncard C v
    have jm : J C B ≤ J G B := jmono cg (Subset.refl _)
    change 2*K C B + 15*J C B < 63*C.degree v
    by_cases lo : J C B ≤ 20
    · have le : K C B ≤ 5 * J C B := by
        unfold K J
        rw [mul_sum]
        refine sum_le_sum fun a _ => ?_
        refine le_trans (b := ∑ _b ∈ B.filter (C.Adj a), 5)
          (sum_le_sum fun b _ => min_le_left _ _) ?_
        simp [Nat.mul_comm]
      omega
    have e : Even (J C B) := hand C B
    obtain ⟨u,hu⟩ := e
    have hj : 22 ≤ J C B := by omega
    have b8 : B.card = 8 := by omega
    suffices 2*K C B + 15*J C B < 504 by omega
    refine high G C v B rfl hg cg cap b8
      (fun a ha => ⟨dC a (act a ha),by have := nonfull a (act a ha); omega⟩) bf hj ?_
    intro x hx hp
    have sub : B.filter (C.Adj x) ⊆ B.filter (G.Adj x) :=
      fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,cg (mem_filter.mp ha).2⟩
    have le := card_le_card sub
    by_contra! hh
    have one : (B.filter (G.Adj x)).card = 1 := by omega
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (B.filter (C.Adj x)).card by omega)
    have ca := (mem_filter.mp ha).2
    have unique (b : V) (hb : b ∈ B) (h : G.Adj x b) : b = a :=
      card_le_one.mp one.le b (mem_filter.mpr ⟨hb,h⟩) a (sub ha)
    have ins := free_insert bf (x := x)
      (fun b hb hl => live x a ca (unique b hb hl.1 ▸ hl))
      (fun b hb c hc ab ac h => h.ne ((unique b hb ab).trans (unique c hc ac).symm))
    have l := loc _ ins (subset_insert x B) (by
      intro b hb
      rcases mem_insert.mp hb with rfl|hb
      · exact pos ca
      · exact act b hb)
    rw [card_insert_of_notMem hx] at l
    have inc : 1 + J G B ≤ J G (insert x B) := by
      unfold J
      rw [sum_insert hx]
      exact Nat.add_le_add (one.symm.le.trans (card_le_card
        (filter_subset_filter _ (subset_insert x B)))) (sum_le_sum fun b _ =>
          card_le_card (filter_subset_filter _ (subset_insert x B)))
    omega
  have lt : (∑ v, (2*K C (N C v) + 15*J C (N C v))) < ∑ v, 63*C.degree v := by
    apply sum_lt_sum
    · intro v _
      by_cases h : 0 < C.degree v
      · exact (strict v h).le
      have e : N C v = ∅ := card_eq_zero.mp ((ncard C v).trans (Nat.eq_zero_of_not_pos h))
      simp [e,K,J]
    · obtain ⟨u,v,h⟩ := edge
      exact ⟨u,mem_univ _,strict u (pos h)⟩
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at lt
  have eq : (∑ v, J C (N C v)) = 6*(C.cliqueFinset 3).card := by
    rw [← sum_common_eq_six_triangles]
    have nn (v : V) : N C v = C.neighborFinset v := by ext a; simp [N]
    refine sum_congr rfl fun v _ => ?_
    unfold J
    rw [nn]
    refine sum_congr rfl fun a _ => ?_
    congr 1
    ext x; simp
  have ll := global C
  have dd := C.sum_degrees_eq_twice_card_edges
  omega

end CoreOrder61
open CoreOrder61
theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1.H1 := by
  intro G C hg cg no dg edge dense dc bad del nf _
  exact criticalImpossible G C hg cg (fun F hf => no F (free_no_bigMaxClique hf)) dg edge dense dc
    (fun _ _ h => single_common bad del h) nf

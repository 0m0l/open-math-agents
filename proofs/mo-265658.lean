import OMAStatements.S_mo_265658
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Max

open OMA.S_mo_265658

namespace OMA.P_mo_265658

-- ============================================================================
-- Section 1: Bipartite graph helper and general unsplit / block lemmas
-- ============================================================================

def bipGraph {A B : Type*} (R : A → B → Prop) : SimpleGraph (A ⊕ B) where
  Adj
    | Sum.inl a, Sum.inr b => R a b
    | Sum.inr b, Sum.inl a => R a b
    | _, _ => False
  symm := ⟨by
    rintro (a | b) (a' | b') h <;> simpa using h⟩
  loopless := ⟨by
    rintro (a | b) <;> simp⟩

lemma bipGraph_degree_inl {A B : Type*} [Fintype A] [Fintype B]
    (R : A → B → Prop) [DecidableRel R] [DecidableRel (bipGraph R).Adj] (a : A) :
    (bipGraph R).degree (Sum.inl a) = (Finset.univ.filter (R a)).card := by
  rw [SimpleGraph.degree]
  refine Eq.symm (Finset.card_bij (fun b _ => Sum.inr b) ?_ ?_ ?_)
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rw [SimpleGraph.mem_neighborFinset]
    exact hb
  · intro b₁ _ b₂ _ h
    exact Sum.inr.inj h
  · rintro (a' | b) hx
    · rw [SimpleGraph.mem_neighborFinset] at hx
      exact False.elim hx
    · rw [SimpleGraph.mem_neighborFinset] at hx
      exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩

lemma bipGraph_degree_inr {A B : Type*} [Fintype A] [Fintype B]
    (R : A → B → Prop) [DecidableRel R] [DecidableRel (bipGraph R).Adj] (b : B) :
    (bipGraph R).degree (Sum.inr b) = (Finset.univ.filter (fun a => R a b)).card := by
  rw [SimpleGraph.degree]
  refine Eq.symm (Finset.card_bij (fun a _ => Sum.inl a) ?_ ?_ ?_)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [SimpleGraph.mem_neighborFinset]
    exact ha
  · intro a₁ _ a₂ _ h
    exact Sum.inl.inj h
  · rintro (a | b') hx
    · rw [SimpleGraph.mem_neighborFinset] at hx
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
    · rw [SimpleGraph.mem_neighborFinset] at hx
      exact False.elim hx

lemma bipGraph_sum_degree_inl_eq_sum_inr {A B : Type*} [Fintype A] [Fintype B]
    (R : A → B → Prop) [DecidableRel R] [DecidableRel (bipGraph R).Adj] :
    ∑ a : A, (bipGraph R).degree (Sum.inl a) = ∑ b : B, (bipGraph R).degree (Sum.inr b) := by
  classical
  simp_rw [bipGraph_degree_inl, bipGraph_degree_inr, Finset.card_filter]
  exact Finset.sum_comm

lemma bipGraph_card_edgeFinset {A B : Type*} [Fintype A] [Fintype B]
    (R : A → B → Prop) [DecidableRel R] [DecidableRel (bipGraph R).Adj] :
    (bipGraph R).edgeFinset.card = ∑ a : A, (bipGraph R).degree (Sum.inl a) := by
  have h := SimpleGraph.sum_degrees_eq_twice_card_edges (bipGraph R)
  rw [Fintype.sum_sum_type, ← bipGraph_sum_degree_inl_eq_sum_inr] at h
  omega

lemma bipGraph_card_edgeFinset_inr {A B : Type*} [Fintype A] [Fintype B]
    (R : A → B → Prop) [DecidableRel R] [DecidableRel (bipGraph R).Adj] :
    (bipGraph R).edgeFinset.card = ∑ b : B, (bipGraph R).degree (Sum.inr b) := by
  rw [bipGraph_card_edgeFinset, bipGraph_sum_degree_inl_eq_sum_inr]

lemma exists_isBlock_of_unsplit {n : ℕ} {G : SimpleGraph (Fin n)} {s : Finset (Fin n)}
    (hs : unsplit G s) : ∃ b, s ⊆ b ∧ isBlock G b := by
  classical
  let S : Finset (Finset (Fin n)) := Finset.univ.filter (fun u => s ⊆ u ∧ unsplit G u)
  have hS : S.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.refl _, hs⟩⟩
  obtain ⟨b, hbS, hmax⟩ := S.exists_maximal hS
  rw [Finset.mem_filter] at hbS
  refine ⟨b, hbS.2.1, hbS.2.2, fun u hbu hu => ?_⟩
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbS.2.1.trans hbu, hu⟩
  exact Finset.Subset.antisymm (hmax huS hbu) hbu

lemma unsplit_singleton {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    unsplit G ({v} : Finset (Fin n)) := by
  have : Nonempty ({v} : Finset (Fin n)) := ⟨⟨v, Finset.mem_singleton_self v⟩⟩
  refine ⟨⟨?_⟩, fun w hw => ?_⟩
  · intro ⟨x, hx⟩ ⟨y, hy⟩
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
    subst hx; subst hy
    exact SimpleGraph.Reachable.refl _
  · intro ⟨x, hx⟩ ⟨y, hy⟩
    simp only [Finset.mem_singleton] at hw
    subst hw
    simp at hx

lemma unsplit_pair {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} (hadj : G.Adj u v) :
    unsplit G ({u, v} : Finset (Fin n)) := by
  have : Nonempty ({u, v} : Finset (Fin n)) := ⟨⟨u, by simp⟩⟩
  refine ⟨⟨?_⟩, fun w hw => ?_⟩
  · intro ⟨x, hx⟩ ⟨y, hy⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable hadj
    · exact SimpleGraph.Adj.reachable hadj.symm
    · exact SimpleGraph.Reachable.refl _
  · intro ⟨x, hx⟩ ⟨y, hy⟩
    simp only [Finset.coe_erase, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    have hxy : x = y := by
      rcases hw with rfl | rfl <;> rcases hx.1 with rfl | rfl <;> rcases hy.1 with rfl | rfl <;>
        tauto
    subst hxy
    exact SimpleGraph.Reachable.refl _

lemma unsplit_clique {n : ℕ} {G : SimpleGraph (Fin n)} {s : Finset (Fin n)}
    (hne : s.Nonempty) (hclique : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v) :
    unsplit G s := by
  obtain ⟨v₀, hv₀⟩ := hne
  have : Nonempty (s : Set (Fin n)) := ⟨⟨v₀, hv₀⟩⟩
  refine ⟨⟨?_⟩, fun w _ => ?_⟩
  · intro ⟨x, hx⟩ ⟨y, hy⟩
    by_cases hxy : x = y
    · subst hxy; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (hclique x hx y hy hxy)
  · intro ⟨x, hx⟩ ⟨y, hy⟩
    simp only [Finset.coe_erase, Set.mem_diff, Finset.mem_coe, Set.mem_singleton_iff] at hx hy
    by_cases hxy : x = y
    · subst hxy; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (hclique x hx.1 y hy.1 hxy)

lemma induce_reachable_mono {V : Type*} {G : SimpleGraph V} {s t : Set V}
    (hst : s ⊆ t) {x y : s} (h : (G.induce s).Reachable x y) :
    (G.induce t).Reachable ⟨x.1, hst x.2⟩ ⟨y.1, hst y.2⟩ := by
  obtain ⟨p⟩ := h
  exact ⟨p.map ⟨Set.inclusion hst, fun hadj => hadj⟩⟩

-- ============================================================================
-- Section 2: Forward direction (realized -> numerical characterization)
-- ============================================================================

section Forward

variable {n k : ℕ} {G : SimpleGraph (Fin n)} {B : Fin k → Finset (Fin n)}

private def bcGraph (B : Fin k → Finset (Fin n)) : SimpleGraph (Fin k ⊕ Fin n) :=
  bipGraph (fun i v => v ∈ B i)

private lemma bcGraph_connected (hn : 0 < n) (hG : G.Connected)
    (hB_iff : ∀ s, isBlock G s ↔ ∃ i, B i = s) :
    (bcGraph B).Connected := by
  have hnonempty : ∀ i : Fin k, (B i).Nonempty := by
    intro i
    have hblk : isBlock G (B i) := (hB_iff (B i)).mpr ⟨i, rfl⟩
    obtain ⟨⟨v, hv⟩⟩ := hblk.1.1.nonempty
    exact ⟨v, hv⟩
  have hreach_v : ∀ u v : Fin n, (bcGraph B).Reachable (Sum.inr u) (Sum.inr v) := by
    intro u v
    obtain ⟨p⟩ := hG.preconnected u v
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u' v' _ hadj _ ih =>
      obtain ⟨b, hsub, hblk⟩ := exists_isBlock_of_unsplit (unsplit_pair hadj)
      obtain ⟨i, rfl⟩ := (hB_iff b).mp hblk
      have hu : u' ∈ B i := hsub (by simp)
      have hv : v' ∈ B i := hsub (by simp)
      have h1 : (bcGraph B).Adj (Sum.inr u') (Sum.inl i) := hu
      have h2 : (bcGraph B).Adj (Sum.inl i) (Sum.inr v') := hv
      exact (h1.reachable.trans h2.reachable).trans ih
  have : Nonempty (Fin k ⊕ Fin n) := ⟨Sum.inr ⟨0, hn⟩⟩
  refine ⟨?_⟩
  rintro (i₁ | v₁) (i₂ | v₂)
  · obtain ⟨v₁, hv₁⟩ := hnonempty i₁
    obtain ⟨v₂, hv₂⟩ := hnonempty i₂
    have h1 : (bcGraph B).Adj (Sum.inl i₁) (Sum.inr v₁) := hv₁
    have h2 : (bcGraph B).Adj (Sum.inr v₂) (Sum.inl i₂) := hv₂
    exact (h1.reachable.trans (hreach_v v₁ v₂)).trans h2.reachable
  · obtain ⟨v₁, hv₁⟩ := hnonempty i₁
    have h1 : (bcGraph B).Adj (Sum.inl i₁) (Sum.inr v₁) := hv₁
    exact h1.reachable.trans (hreach_v v₁ v₂)
  · obtain ⟨v₂, hv₂⟩ := hnonempty i₂
    have h2 : (bcGraph B).Adj (Sum.inr v₂) (Sum.inl i₂) := hv₂
    exact (hreach_v v₁ v₂).trans h2.reachable
  · exact hreach_v v₁ v₂

private def bcMem (B : Fin k → Finset (Fin n)) (a : Fin k ⊕ Fin n) (x : Fin n) : Prop :=
  match a with | Sum.inl i => x ∈ B i | Sum.inr v => x = v

private lemma reach_along_bcWalk {s : Finset (Fin n)} {I : Finset (Fin k)}
    (hconn : ∀ i ∈ I, ∀ x ∈ B i, ∀ y ∈ B i,
      (hx : x ∈ s) → (hy : y ∈ s) →
      (G.induce (s : Set (Fin n))).Reachable ⟨x, hx⟩ ⟨y, hy⟩) :
    ∀ {a b : Fin k ⊕ Fin n} (p : (bcGraph B).Walk a b),
      (∀ i, Sum.inl i ∈ p.support → i ∈ I) →
      (∀ v, Sum.inr v ∈ p.support → v ∈ s) →
      ∀ x y : Fin n, (hx : x ∈ s) → (hy : y ∈ s) →
      bcMem B a x → bcMem B b y →
      (G.induce (s : Set (Fin n))).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  intro a b p
  induction p with
  | @nil u =>
    intro hI _ x y hx hy ha hb
    cases u with
    | inl i => exact hconn i (hI i (by simp)) x ha y hb hx hy
    | inr v =>
      simp only [bcMem] at ha hb
      subst ha; subst hb
      exact SimpleGraph.Reachable.refl _
  | @cons u v c hadj q ih =>
    intro hI hs x y hx hy ha hb
    have hI' : ∀ i, Sum.inl i ∈ q.support → i ∈ I := fun i hi => hI i (by simp [hi])
    have hs' : ∀ z, Sum.inr z ∈ q.support → z ∈ s := fun z hz => hs z (by simp [hz])
    cases u with
    | inl i =>
      cases v with
      | inl _ => simp [bcGraph, bipGraph] at hadj
      | inr z =>
        have hi : i ∈ I := hI i (by simp)
        have hz_s : z ∈ s := hs z (by simp)
        have hz_Bi : z ∈ B i := hadj
        have h1 := hconn i hi x ha z hz_Bi hx hz_s
        have h2 := ih hI' hs' z y hz_s hy rfl hb
        exact h1.trans h2
    | inr z =>
      cases v with
      | inr _ => simp [bcGraph, bipGraph] at hadj
      | inl i =>
        simp only [bcMem] at ha
        subst ha
        have hx_Bi : x ∈ B i := hadj
        exact ih hI' hs' x y hx hy hx_Bi hb

private lemma bcGraph_acyclic (hB_inj : Function.Injective B)
    (hB_iff : ∀ s, isBlock G s ↔ ∃ i, B i = s) :
    (bcGraph B).IsAcyclic := by
  classical
  intro x c hc
  have hblk : ∀ i : Fin k, isBlock G (B i) := fun i => (hB_iff (B i)).mpr ⟨i, rfl⟩
  -- Find some block vertex on the cycle c
  have hex_i : ∃ i₀ : Fin k, Sum.inl i₀ ∈ c.support := by
    cases c with
    | nil => exact absurd rfl hc.ne_nil
    | @cons _ v _ hadj _ =>
      cases x with
      | inl i => exact ⟨i, by simp⟩
      | inr _ =>
        cases v with
        | inl i => exact ⟨i, by simp⟩
        | inr _ => simp [bcGraph, bipGraph] at hadj
  obtain ⟨i₀, hi₀⟩ := hex_i
  let c' := c.rotate (Sum.inl i₀) hi₀
  have hc' : c'.IsCycle := hc.rotate hi₀
  let I : Finset (Fin k) := Finset.univ.filter (fun i => Sum.inl i ∈ c'.support)
  let U : Finset (Fin n) := I.biUnion B
  have hI_mem : ∀ i, i ∈ I ↔ Sum.inl i ∈ c'.support := by
    intro i; simp [I]
  -- Show unsplit G U
  have hU_unsplit : unsplit G U := by
    have hU_sub : ∀ i ∈ I, B i ⊆ U := fun i hi => Finset.subset_biUnion_of_mem B hi
    have hU_nonempty : U.Nonempty := by
      have hi₀I : i₀ ∈ I := (hI_mem i₀).mpr c'.start_mem_support
      obtain ⟨⟨v, hv⟩⟩ := (hblk i₀).1.1.nonempty
      exact ⟨v, hU_sub i₀ hi₀I hv⟩
    have : Nonempty (U : Set (Fin n)) := ⟨⟨hU_nonempty.choose, hU_nonempty.choose_spec⟩⟩
    refine ⟨⟨?_⟩, fun w hw => ?_⟩
    · intro ⟨x, hx⟩ ⟨y, hy⟩
      have hx' : x ∈ U := hx
      have hy' : y ∈ U := hy
      rw [Finset.mem_biUnion] at hx' hy'
      obtain ⟨i, hiI, hxi⟩ := hx'
      obtain ⟨j, hjI, hyj⟩ := hy'
      have hi_sup : Sum.inl i ∈ c'.support := (hI_mem i).mp hiI
      let r := c'.rotate (Sum.inl i) hi_sup
      have hj_sup : Sum.inl j ∈ r.support := (c'.mem_support_rotate_iff (Sum.inl i) hi_sup).mpr ((hI_mem j).mp hjI)
      let p := r.takeUntil (Sum.inl j) hj_sup
      have hp_sub : ∀ z ∈ p.support, z ∈ c'.support := fun z hz =>
        (c'.mem_support_rotate_iff (Sum.inl i) hi_sup).mp (r.support_takeUntil_subset hj_sup hz)
      refine reach_along_bcWalk (s := U) (I := I) ?_ p ?_ ?_ x y hx hy hxi hyj
      · intro m hm a ha b hb haU hbU
        have hreach := (hblk m).1.1.preconnected ⟨a, ha⟩ ⟨b, hb⟩
        exact induce_reachable_mono (Finset.coe_subset.mpr (hU_sub m hm)) hreach
      · intro m hm; exact (hI_mem m).mpr (hp_sub _ hm)
      · intro v hv
        -- Every inr v on p is adjacent in bcGraph to some inl m on p, wait:
        -- simpler: v is in some block on c', because c' is a non-nil cycle!
        have hv_c' : Sum.inr v ∈ c'.support := hp_sub _ hv
        -- In c', any vertex in c'.support has an incident edge in c'
        -- Since c' starts at inl i₀, inr v ≠ inl i₀, so inr v is adjacent to some inl m in c'.support
        have hstep : ∃ m, Sum.inl m ∈ c'.support ∧ v ∈ B m := by
          have : ∀ {a b : Fin k ⊕ Fin n} (q : (bcGraph B).Walk a b),
              a ≠ Sum.inr v → Sum.inr v ∈ q.support →
              ∃ m, Sum.inl m ∈ q.support ∧ v ∈ B m := by
            intro a b q
            induction q with
            | nil => intro hne hmem; simp at hmem; exact absurd hmem.symm hne
            | @cons u₁ u₂ _ hadj' q' ih =>
              intro hne hmem
              simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
              rcases hmem with rfl | hmem'
              · exact absurd rfl hne
              · by_cases hu₂ : u₂ = Sum.inr v
                · subst hu₂
                  cases u₁ with
                  | inl m => exact ⟨m, by simp, hadj'⟩
                  | inr _ => simp [bcGraph, bipGraph] at hadj'
                · obtain ⟨m, hm1, hm2⟩ := ih hu₂ hmem'
                  exact ⟨m, by simp [hm1], hm2⟩
          exact this c' (by simp) hv_c'
        obtain ⟨m, hm, hvm⟩ := hstep
        exact Finset.mem_biUnion.mpr ⟨m, (hI_mem m).mpr hm, hvm⟩
    · intro ⟨x, hx⟩ ⟨y, hy⟩
      have hx' : x ∈ U.erase w := hx
      have hy' : y ∈ U.erase w := hy
      have hxw : x ≠ w := (Finset.mem_erase.mp hx').1
      have hyw : y ≠ w := (Finset.mem_erase.mp hy').1
      have hxU : x ∈ U := (Finset.mem_erase.mp hx').2
      have hyU : y ∈ U := (Finset.mem_erase.mp hy').2
      rw [Finset.mem_biUnion] at hxU hyU
      obtain ⟨i, hiI, hxi⟩ := hxU
      obtain ⟨j, hjI, hyj⟩ := hyU
      have hi_sup : Sum.inl i ∈ c'.support := (hI_mem i).mp hiI
      let r := c'.rotate (Sum.inl i) hi_sup
      have hr : r.IsCycle := hc'.rotate hi_sup
      have hj_sup : Sum.inl j ∈ r.support := (c'.mem_support_rotate_iff (Sum.inl i) hi_sup).mpr ((hI_mem j).mp hjI)
      let p := r.takeUntil (Sum.inl j) hj_sup
      let q := r.dropUntil (Sum.inl j) hj_sup
      have hdisj : Sum.inr w ∉ p.support ∨ Sum.inr w ∉ q.support := by
        by_contra hboth
        push Not at hboth
        have hp_tail : Sum.inr w ∈ p.support.tail := by
          cases hps : p.support with
          | nil => exact absurd hps (SimpleGraph.Walk.support_ne_nil p)
          | cons hd tl =>
            have hhd : hd = Sum.inl i := by
              have := SimpleGraph.Walk.head_support p
              simp [hps] at this
              exact this
            rw [hps] at hboth
            simp only [List.mem_cons] at hboth
            rcases hboth.1 with h | h
            · rw [hhd] at h; exact absurd h (by simp)
            · simpa [hps] using h
        have hq_tail : Sum.inr w ∈ q.support.tail := by
          cases hqs : q.support with
          | nil => exact absurd hqs (SimpleGraph.Walk.support_ne_nil q)
          | cons hd tl =>
            have hhd : hd = Sum.inl j := by
              have := SimpleGraph.Walk.head_support q
              simp [hqs] at this
              exact this
            rw [hqs] at hboth
            simp only [List.mem_cons] at hboth
            rcases hboth.2 with h | h
            · rw [hhd] at h; exact absurd h (by simp)
            · simpa [hqs] using h
        have hnodup : (p.support.tail ++ q.support.tail).Nodup := by
          rw [← SimpleGraph.Walk.tail_support_append, r.take_spec hj_sup]
          exact hr.support_nodup
        exact (List.nodup_append.mp hnodup).2.2 _ hp_tail _ hq_tail rfl
      have hconn_erase : ∀ m ∈ I, ∀ a ∈ B m, ∀ b ∈ B m,
          (ha : a ∈ U.erase w) → (hb : b ∈ U.erase w) →
          (G.induce (U.erase w : Set (Fin n))).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro m hm a haB b hbB haE hbE
        have haw : a ≠ w := (Finset.mem_erase.mp haE).1
        have hbw : b ≠ w := (Finset.mem_erase.mp hbE).1
        by_cases hwm : w ∈ B m
        · have hpre := (hblk m).1.2 w hwm
          have hreach := hpre ⟨a, Finset.mem_erase.mpr ⟨haw, haB⟩⟩ ⟨b, Finset.mem_erase.mpr ⟨hbw, hbB⟩⟩
          exact induce_reachable_mono (Finset.coe_subset.mpr (Finset.erase_subset_erase w (hU_sub m hm))) hreach
        · have hreach := (hblk m).1.1.preconnected ⟨a, haB⟩ ⟨b, hbB⟩
          exact induce_reachable_mono
            (fun z hz => Finset.mem_coe.mpr (Finset.mem_erase.mpr
              ⟨fun hzw => hwm (by rw [← hzw]; exact Finset.mem_coe.mp hz),
               hU_sub m hm (Finset.mem_coe.mp hz)⟩))
            hreach
      have hv_in_U : ∀ v, Sum.inr v ∈ c'.support → v ∈ U := by
        intro v hv_c'
        have : ∀ {a b : Fin k ⊕ Fin n} (t : (bcGraph B).Walk a b),
            a ≠ Sum.inr v → Sum.inr v ∈ t.support →
            ∃ m, Sum.inl m ∈ t.support ∧ v ∈ B m := by
          intro a b t
          induction t with
          | nil => intro hne hmem; simp at hmem; exact absurd hmem.symm hne
          | @cons u₁ u₂ _ hadj' t' ih =>
            intro hne hmem
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
            rcases hmem with rfl | hmem'
            · exact absurd rfl hne
            · by_cases hu₂ : u₂ = Sum.inr v
              · subst hu₂
                cases u₁ with
                | inl m => exact ⟨m, by simp, hadj'⟩
                | inr _ => simp [bcGraph, bipGraph] at hadj'
              · obtain ⟨m, hm1, hm2⟩ := ih hu₂ hmem'
                exact ⟨m, by simp [hm1], hm2⟩
        obtain ⟨m, hm, hvm⟩ := this c' (by simp) hv_c'
        exact Finset.mem_biUnion.mpr ⟨m, (hI_mem m).mpr hm, hvm⟩
      rcases hdisj with hp_nw | hq_nw
      · refine reach_along_bcWalk (s := U.erase w) (I := I) hconn_erase p ?_ ?_ x y hx hy hxi hyj
        · intro m hm
          exact (hI_mem m).mpr ((c'.mem_support_rotate_iff (Sum.inl i) hi_sup).mp
            (r.support_takeUntil_subset hj_sup hm))
        · intro v hv
          refine Finset.mem_erase.mpr ⟨fun hvw => hp_nw (hvw ▸ hv), hv_in_U v ?_⟩
          exact (c'.mem_support_rotate_iff (Sum.inl i) hi_sup).mp (r.support_takeUntil_subset hj_sup hv)
      · refine reach_along_bcWalk (s := U.erase w) (I := I) hconn_erase q.reverse ?_ ?_ x y hx hy hxi hyj
        · intro m hm
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hm
          exact (hI_mem m).mpr ((c'.mem_support_rotate_iff (Sum.inl i) hi_sup).mp
            (r.support_dropUntil_subset hj_sup hm))
        · intro v hv
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv
          refine Finset.mem_erase.mpr ⟨fun hvw => hq_nw (hvw ▸ hv), hv_in_U v ?_⟩
          exact (c'.mem_support_rotate_iff (Sum.inl i) hi_sup).mp (r.support_dropUntil_subset hj_sup hv)
  -- Find a second block i₁ ∈ I with i₁ ≠ i₀
  have hex_i₁ : ∃ i₁ ∈ I, i₁ ≠ i₀ := by
    cases hc'_eq : c' with
    | nil => exact absurd hc'_eq hc'.ne_nil
    | @cons _ v₁ _ h1 q1 =>
      cases v₁ with
      | inl _ => simp [bcGraph, bipGraph] at h1
      | inr v =>
        cases q1 with
        | @cons _ u₂ _ h2 q2 =>
          cases u₂ with
          | inr _ => simp [bcGraph, bipGraph] at h2
          | inl i₁ =>
            have hi₁_mem : i₁ ∈ I := by
              rw [hI_mem, hc'_eq]
              simp
            have hi₁_ne : i₁ ≠ i₀ := by
              intro heq
              subst heq
              have hnodup := hc'.edges_nodup
              rw [hc'_eq] at hnodup
              simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnodup
              exact hnodup.1 (Or.inl (Sym2.eq_swap))
            exact ⟨i₁, hi₁_mem, hi₁_ne⟩
  obtain ⟨i₁, hi₁I, hi₁_ne⟩ := hex_i₁
  have hU_eq_i₀ : U = B i₀ := (hblk i₀).2 U
    (Finset.subset_biUnion_of_mem B ((hI_mem i₀).mpr c'.start_mem_support)) hU_unsplit
  have hBi₁_sub : B i₁ ⊆ B i₀ := hU_eq_i₀ ▸ Finset.subset_biUnion_of_mem B hi₁I
  have hBi₀_eq : B i₀ = B i₁ := (hblk i₁).2 (B i₀) hBi₁_sub (hblk i₀).1
  exact hi₁_ne (hB_inj hBi₀_eq.symm)

private lemma bcGraph_isTree (hn : 0 < n) (hG : G.Connected) (hB_inj : Function.Injective B)
    (hB_iff : ∀ s, isBlock G s ↔ ∃ i, B i = s) :
    (bcGraph B).IsTree :=
  ⟨bcGraph_connected hn hG hB_iff, bcGraph_acyclic hB_inj hB_iff⟩

private lemma cutVertex_iff_two_le_degree (hn : 0 < n) (hG : G.Connected)
    (hB_inj : Function.Injective B) (hB_iff : ∀ s, isBlock G s ↔ ∃ i, B i = s)
    (hB_size : ∀ i, 2 ≤ (B i).card) [DecidableRel (bcGraph B).Adj] (v : Fin n) :
    cutVertex G v ↔ 2 ≤ (bcGraph B).degree (Sum.inr v) := by
  classical
  have htree := bcGraph_isTree hn hG hB_inj hB_iff
  have hblk : ∀ i : Fin k, isBlock G (B i) := fun i => (hB_iff (B i)).mpr ⟨i, rfl⟩
  constructor
  · intro hcut
    by_contra hlt
    push Not at hlt
    apply hcut
    -- v is in at most one block, and in fact in some block B i₀
    obtain ⟨b₀, hvb₀, hb₀_blk⟩ := exists_isBlock_of_unsplit (unsplit_singleton G v)
    obtain ⟨i₀, rfl⟩ := (hB_iff b₀).mp hb₀_blk
    have hv_i₀ : v ∈ B i₀ := hvb₀ (Finset.mem_singleton_self v)
    have huniq : ∀ i, v ∈ B i → i = i₀ := by
      intro i hvi
      by_contra hne
      have h2 : 2 ≤ (Finset.univ.filter (fun j : Fin k => v ∈ B j)).card := by
        have hsub : ({i, i₀} : Finset (Fin k)) ⊆ Finset.univ.filter (fun j => v ∈ B j) := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> simp [hvi, hv_i₀]
        calc 2 = ({i, i₀} : Finset (Fin k)).card := (Finset.card_pair hne).symm
          _ ≤ _ := Finset.card_le_card hsub
      have hd : (bcGraph B).degree (Sum.inr v) = (Finset.univ.filter (fun j : Fin k => v ∈ B j)).card := by
        convert bipGraph_degree_inr (fun i v => v ∈ B i) v; rfl
      omega
    -- Show G.induce {v}ᶜ is preconnected
    intro ⟨x, hx⟩ ⟨y, hy⟩
    have hxv : x ≠ v := hx
    have hyv : y ≠ v := hy
    obtain ⟨p₀⟩ := hG.preconnected x y
    let p := p₀.toPath
    have hp_path : p.val.IsPath := p.property
    by_cases hv_sup : v ∈ p.val.support
    · let p₁ := p.val.takeUntil v hv_sup
      let p₂ := p.val.dropUntil v hv_sup
      -- p₁ goes from x to v, p₂ goes from v to y, both paths
      have hp₁_ne : ¬ p₁.Nil := by
        rw [SimpleGraph.Walk.nil_takeUntil]; exact hxv
      have hp₂_ne : ¬ p₂.Nil := by
        intro hnil
        have : v = y := SimpleGraph.Walk.Nil.eq hnil
        exact hyv this.symm
      -- Extract the neighbor b of v in p₂
      cases hp₂_eq : p₂ with
      | nil => exact absurd (hp₂_eq ▸ SimpleGraph.Walk.Nil.nil) hp₂_ne
      | @cons _ b _ hvb q₂ =>
        -- Extract the neighbor a of v in p₁ (via p₁.reverse)
        cases hp₁r_eq : p₁.reverse with
        | nil =>
          have : p₁.Nil := by
            have := congrArg SimpleGraph.Walk.length hp₁r_eq
            simpa using this
          exact absurd this hp₁_ne
        | @cons _ a _ hva q₁r =>
          have hq₁_nv : v ∉ q₁r.support := by
            have hnodup : p₁.reverse.support.Nodup :=
              (hp_path.takeUntil hv_sup).reverse.support_nodup
            rw [hp₁r_eq] at hnodup
            exact (List.nodup_cons.mp hnodup).1
          have hq₂_nv : v ∉ q₂.support := by
            have hnodup : p₂.support.Nodup := (hp_path.dropUntil hv_sup).support_nodup
            rw [hp₂_eq] at hnodup
            exact (List.nodup_cons.mp hnodup).1
          have hav : a ≠ v := hva.ne.symm
          have hbv : b ≠ v := hvb.ne.symm
          -- Lift q₁r.reverse (from x to a) and q₂ (from b to y) to G.induce {v}ᶜ
          have hlift : ∀ {u w : Fin n} (t : G.Walk u w),
              v ∉ t.support → (hu : u ≠ v) → (hw : w ≠ v) →
              (G.induce ({v}ᶜ : Set (Fin n))).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
            intro u w t
            induction t with
            | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
            | @cons u₁ u₂ _ hadj' t' ih =>
              intro hnv hu₁ hw
              have hu₂ : u₂ ≠ v := fun h =>
            hnv (SimpleGraph.Walk.support_cons hadj' t' ▸ List.mem_cons_of_mem _ (h ▸ t'.start_mem_support))
              have hnv' : v ∉ t'.support := fun h => hnv (by simp [h])
              have hstep : (G.induce ({v}ᶜ : Set (Fin n))).Adj ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ := hadj'
              exact hstep.reachable.trans (ih hnv' hu₂ hw)
          have hxa : (G.induce ({v}ᶜ : Set (Fin n))).Reachable ⟨x, hxv⟩ ⟨a, hav⟩ :=
            hlift q₁r.reverse (by simpa using hq₁_nv) hxv hav
          have hby : (G.induce ({v}ᶜ : Set (Fin n))).Reachable ⟨b, hbv⟩ ⟨y, hyv⟩ :=
            hlift q₂ hq₂_nv hbv hyv
          -- Both a and b belong to B i₀
          have ha_Bi₀ : a ∈ B i₀ := by
            obtain ⟨b₁, hsub, hblk₁⟩ := exists_isBlock_of_unsplit (unsplit_pair hva.symm)
            obtain ⟨i₁, rfl⟩ := (hB_iff b₁).mp hblk₁
            have hi₁ : i₁ = i₀ := huniq i₁ (hsub (by simp))
            subst hi₁
            exact hsub (by simp)
          have hb_Bi₀ : b ∈ B i₀ := by
            obtain ⟨b₂, hsub, hblk₂⟩ := exists_isBlock_of_unsplit (unsplit_pair hvb)
            obtain ⟨i₂, rfl⟩ := (hB_iff b₂).mp hblk₂
            have hi₂ : i₂ = i₀ := huniq i₂ (hsub (by simp))
            subst hi₂
            exact hsub (by simp)
          have hab : (G.induce ({v}ᶜ : Set (Fin n))).Reachable ⟨a, hav⟩ ⟨b, hbv⟩ := by
            have hreach := (hblk i₀).1.2 v hv_i₀
              ⟨a, Finset.mem_erase.mpr ⟨hav, ha_Bi₀⟩⟩
              ⟨b, Finset.mem_erase.mpr ⟨hbv, hb_Bi₀⟩⟩
            exact induce_reachable_mono (fun z hz => (Finset.mem_erase.mp hz).1) hreach
          exact (hxa.trans hab).trans hby
    · -- v ∉ p.val.support: lift directly
      have hlift : ∀ {u w : Fin n} (t : G.Walk u w),
          v ∉ t.support → (hu : u ≠ v) → (hw : w ≠ v) →
          (G.induce ({v}ᶜ : Set (Fin n))).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
        intro u w t
        induction t with
        | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
        | @cons u₁ u₂ _ hadj' t' ih =>
          intro hnv hu₁ hw
          have hu₂ : u₂ ≠ v := fun h =>
            hnv (SimpleGraph.Walk.support_cons hadj' t' ▸ List.mem_cons_of_mem _ (h ▸ t'.start_mem_support))
          have hnv' : v ∉ t'.support := fun h => hnv (by simp [h])
          have hstep : (G.induce ({v}ᶜ : Set (Fin n))).Adj ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ := hadj'
          exact hstep.reachable.trans (ih hnv' hu₂ hw)
      exact hlift p.val hv_sup hxv hyv
  · intro hdeg
    have hcard : 2 ≤ (Finset.univ.filter (fun j : Fin k => v ∈ B j)).card := by
      have hd : (bcGraph B).degree (Sum.inr v) = (Finset.univ.filter (fun j : Fin k => v ∈ B j)).card := by
        convert bipGraph_degree_inr (fun i v => v ∈ B i) v; rfl
      omega
    obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp
      (show 1 < (Finset.univ.filter (fun j : Fin k => v ∈ B j)).card by omega)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    obtain ⟨x, hx₁, hxv⟩ := Finset.exists_mem_ne (show 1 < (B i₁).card by have := hB_size i₁; omega) v
    obtain ⟨y, hy₂, hyv⟩ := Finset.exists_mem_ne (show 1 < (B i₂).card by have := hB_size i₂; omega) v
    intro hpre
    obtain ⟨p⟩ := hpre ⟨x, hxv⟩ ⟨y, hyv⟩
    -- Lift walk p in G.induce {v}ᶜ to a walk in bcGraph B avoiding Sum.inr v
    have hlift : ∀ {a b : ({v}ᶜ : Set (Fin n))} (t : (G.induce ({v}ᶜ : Set (Fin n))).Walk a b),
        ((bcGraph B).induce ({Sum.inr v}ᶜ : Set (Fin k ⊕ Fin n))).Reachable
          ⟨Sum.inr a.1, fun h => a.2 (Sum.inr.inj h)⟩
          ⟨Sum.inr b.1, fun h => b.2 (Sum.inr.inj h)⟩ := by
      intro a b t
      induction t with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a₁ a₂ _ hadj' _ ih =>
        obtain ⟨b₀, hsub, hblk₀⟩ := exists_isBlock_of_unsplit (unsplit_pair hadj')
        obtain ⟨r, rfl⟩ := (hB_iff b₀).mp hblk₀
        have h1 : ((bcGraph B).induce ({Sum.inr v}ᶜ : Set (Fin k ⊕ Fin n))).Adj
            ⟨Sum.inr a₁.1, fun h => a₁.2 (Sum.inr.inj h)⟩ ⟨Sum.inl r, by simp⟩ := hsub (by simp)
        have h2 : ((bcGraph B).induce ({Sum.inr v}ᶜ : Set (Fin k ⊕ Fin n))).Adj
            ⟨Sum.inl r, by simp⟩ ⟨Sum.inr a₂.1, fun h => a₂.2 (Sum.inr.inj h)⟩ := hsub (by simp)
        exact (h1.reachable.trans h2.reachable).trans ih
    have hxy := hlift p
    have hx_i₁ : ((bcGraph B).induce ({Sum.inr v}ᶜ : Set (Fin k ⊕ Fin n))).Adj
        ⟨Sum.inl i₁, by simp⟩ ⟨Sum.inr x, by simp [hxv]⟩ := hx₁
    have hy_i₂ : ((bcGraph B).induce ({Sum.inr v}ᶜ : Set (Fin k ⊕ Fin n))).Adj
        ⟨Sum.inr y, by simp [hyv]⟩ ⟨Sum.inl i₂, by simp⟩ := hy₂
    obtain ⟨q₀⟩ := (hx_i₁.reachable.trans hxy).trans hy_i₂.reachable
    let q := q₀.toPath
    let q_bc : (bcGraph B).Path (Sum.inl i₁) (Sum.inl i₂) :=
      ⟨q.val.map ⟨Subtype.val, fun h => h⟩,
        q.property.map Subtype.val_injective⟩
    have hv_not_q : Sum.inr v ∉ q_bc.val.support := by
      intro hmem
      simp only [q_bc, SimpleGraph.Walk.support_map, List.mem_map] at hmem
      obtain ⟨⟨z, hz⟩, _, hzv⟩ := hmem
      exact hz hzv
    -- Direct path of length 2 through Sum.inr v
    let d_walk : (bcGraph B).Walk (Sum.inl i₁) (Sum.inl i₂) :=
      SimpleGraph.Walk.cons (show (bcGraph B).Adj (Sum.inl i₁) (Sum.inr v) from hi₁)
        (SimpleGraph.Walk.cons (show (bcGraph B).Adj (Sum.inr v) (Sum.inl i₂) from hi₂)
          SimpleGraph.Walk.nil)
    have hd_path : d_walk.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      simp [d_walk, hne]
    have heq := (htree.isAcyclic.subsingleton_path _ _).elim q_bc ⟨d_walk, hd_path⟩
    have hv_in_d : Sum.inr v ∈ d_walk.support := by simp [d_walk]
    have hv_in_q : Sum.inr v ∈ q_bc.val.support := by
      rw [congrArg Subtype.val heq]; exact hv_in_d
    exact hv_not_q hv_in_q

private lemma forward_dir {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (size cuts : Fin k → ℕ)
    (hreal : realized n k size cuts) :
    n = 1 + ∑ i, (size i - 1) ∧
    ((k = 1 ∧ ∀ i, 1 ≤ size i ∧ cuts i = 0) ∨
     (2 ≤ k ∧ (∀ i, 2 ≤ size i ∧ 1 ≤ cuts i ∧ cuts i ≤ size i) ∧
      1 + ∑ i, (cuts i - 1) ≤ k - 1)) := by
  classical
  obtain ⟨G, B, hG, hB_inj, hB_iff, hB_info⟩ := hreal
  have hB_card : ∀ i, (B i).card = size i := fun i => (hB_info i).1
  have hB_cuts : ∀ i, cutsIn G (B i) = cuts i := fun i => (hB_info i).2
  have hblk : ∀ i : Fin k, isBlock G (B i) := fun i => (hB_iff (B i)).mpr ⟨i, rfl⟩
  have hsize_pos : ∀ i, 1 ≤ size i := by
    intro i
    rw [← hB_card i]
    obtain ⟨⟨v, hv⟩⟩ := (hblk i).1.1.nonempty
    exact Finset.card_pos.mpr ⟨v, hv⟩
  have htree := bcGraph_isTree hn hG hB_inj hB_iff
  have hedge := htree.card_edgeFinset
  rw [bcGraph, bipGraph_card_edgeFinset] at hedge
  have hdeg_inl : ∀ i : Fin k, (bipGraph (fun i v => v ∈ B i)).degree (Sum.inl i) = size i := by
    intro i
    rw [bipGraph_degree_inl, ← hB_card i]
    congr 1
    ext v
    simp
  simp_rw [hdeg_inl] at hedge
  simp only [Fintype.card_sum, Fintype.card_fin] at hedge
  -- hedge : ∑ i, size i + 1 = k + n
  have hn_eq : n = 1 + ∑ i, (size i - 1) := by
    have hsum_sub : ∑ i : Fin k, (size i - 1) + k = ∑ i : Fin k, size i := by
      have : ∀ i : Fin k, size i - 1 + 1 = size i := fun i => Nat.sub_add_cancel (hsize_pos i)
      calc ∑ i : Fin k, (size i - 1) + k
          = ∑ i : Fin k, (size i - 1) + ∑ _i : Fin k, 1 := by simp
        _ = ∑ i : Fin k, (size i - 1 + 1) := (Finset.sum_add_distrib).symm
        _ = ∑ i : Fin k, size i := Finset.sum_congr rfl (fun i _ => this i)
    omega
  refine ⟨hn_eq, ?_⟩
  by_cases hk1 : k = 1
  · left
    refine ⟨hk1, fun i => ⟨hsize_pos i, ?_⟩⟩
    have hcard_univ : (B i).card = n := by
      have hsum1 : ∑ j : Fin k, (size j - 1) = size i - 1 := by
        have huniq : Finset.univ = ({i} : Finset (Fin k)) := by
          ext j
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          have : Subsingleton (Fin k) := by rw [hk1]; infer_instance
          exact Subsingleton.elim j i
        rw [huniq, Finset.sum_singleton]
      rw [hB_card i]
      have := hsize_pos i
      omega
    have hB_univ : B i = Finset.univ := Finset.eq_univ_of_card (B i) (by simpa using hcard_univ)
    rw [← hB_cuts i, cutsIn, hB_univ]
    have hemp : Finset.univ.filter (cutVertex G) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v _ hcut
      apply hcut
      have hpre := (hblk i).1.2 v (hB_univ ▸ Finset.mem_univ v)
      have hset : ((B i).erase v : Set (Fin n)) = ({v}ᶜ : Set (Fin n)) := by
        ext x; simp [hB_univ]
      rwa [hset] at hpre
    simp [hemp]
  · right
    have hk2 : 2 ≤ k := by omega
    have hB_ge2 : ∀ i, 2 ≤ (B i).card := by
      intro i
      by_contra hlt
      push Not at hlt
      have hcard1 : (B i).card = 1 := by
        have := hsize_pos i; rw [← hB_card i] at this; omega
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard1
      have hn2 : 2 ≤ n := by
        by_contra hn1
        have hn_eq1 : n = 1 := by omega
        obtain ⟨i₁, i₂, hne⟩ : ∃ i₁ i₂ : Fin k, i₁ ≠ i₂ :=
          ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
        have h1 : B i₁ = Finset.univ := Finset.eq_univ_of_card _ (by
          have := hsize_pos i₁; rw [← hB_card i₁] at this
          have hle := Finset.card_le_univ (B i₁)
          simp only [Fintype.card_fin] at hle ⊢; omega)
        have h2 : B i₂ = Finset.univ := Finset.eq_univ_of_card _ (by
          have := hsize_pos i₂; rw [← hB_card i₂] at this
          have hle := Finset.card_le_univ (B i₂)
          simp only [Fintype.card_fin] at hle ⊢; omega)
        exact hne (hB_inj (h1.trans h2.symm))
      obtain ⟨w, hne_wv⟩ : ∃ w : Fin n, w ≠ v := by
        have : 1 < Fintype.card (Fin n) := by simp; omega
        obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card this
        by_cases ha : a = v
        · exact ⟨b, ha ▸ hab.symm⟩
        · exact ⟨a, ha⟩
      obtain ⟨p⟩ := hG.preconnected v w
      cases p with
      | nil => exact hne_wv rfl
      | @cons _ u _ huv _ =>
        have hsub : B i ⊆ ({v, u} : Finset (Fin n)) := by rw [hv]; simp
        have heq := (hblk i).2 {v, u} hsub (unsplit_pair huv)
        have hcard2 : ({v, u} : Finset (Fin n)).card = 2 := Finset.card_pair huv.ne
        rw [heq, hcard1] at hcard2
        omega
    have hcut_iff := cutVertex_iff_two_le_degree hn hG hB_inj hB_iff hB_ge2
    -- Every block contains at least one cut vertex
    have hcuts_ge1 : ∀ i, 1 ≤ cuts i := by
      intro i
      obtain ⟨j, hij⟩ : ∃ j : Fin k, j ≠ i := by
        by_cases h0 : i = ⟨0, by omega⟩
        · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
        · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
      obtain ⟨p, hp, _⟩ := htree.existsUnique_path (Sum.inl i) (Sum.inl j)
      cases p with
      | nil => exact absurd rfl hij.symm
      | @cons _ u₁ _ h1 q1 =>
        cases u₁ with
        | inl _ => simp [bcGraph, bipGraph] at h1
        | inr v =>
          cases q1 with
          | @cons _ u₂ _ h2 q2 =>
            cases u₂ with
            | inr _ => simp [bcGraph, bipGraph] at h2
            | inl i' =>
              have hi'_ne : i' ≠ i := by
                have hnd := hp.support_nodup
                simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
                intro heq; subst heq
                exact hnd.1 (Or.inr q2.start_mem_support)
              have hdeg2 : 2 ≤ (bcGraph B).degree (Sum.inr v) := by
                have hd := bipGraph_degree_inr (fun r w => w ∈ B r) v
                change (bcGraph B).degree (Sum.inr v) = _ at hd
                rw [hd]
                calc 2 = ({i, i'} : Finset (Fin k)).card := (Finset.card_pair hi'_ne.symm).symm
                  _ ≤ (Finset.univ.filter (fun r => v ∈ B r)).card := by
                    refine Finset.card_le_card ?_
                    intro r hr
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
                    rcases hr with rfl | rfl
                    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
                    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
              have hv_cut : cutVertex G v := (hcut_iff v).mpr hdeg2
              rw [← hB_cuts i, cutsIn]
              exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨h1, hv_cut⟩⟩
    have hcuts_le : ∀ i, cuts i ≤ size i := by
      intro i
      rw [← hB_cuts i, ← hB_card i, cutsIn]
      exact Finset.card_filter_le _ _
    -- Build the reduced block-cut tree H' on Fin k ⊕ C
    let C : Finset (Fin n) := Finset.univ.filter (cutVertex G)
    let H' : SimpleGraph (Fin k ⊕ {v : Fin n // v ∈ C}) :=
      bipGraph (fun i v => v.1 ∈ B i)
    have hH'_acyc : H'.IsAcyclic := by
      let emb : H' →g bcGraph B :=
        { toFun := Sum.map id Subtype.val
          map_rel' := by rintro (i₁ | v₁) (i₂ | v₂) h <;> exact h }
      have hinj : Function.Injective emb := by
        rintro (i₁ | v₁) (i₂ | v₂) h <;> simp [emb] at h
        · rw [h]
        · exact congrArg Sum.inr h
      exact htree.isAcyclic.comap emb hinj
    have hH'_conn : H'.Connected := by
      have hC_ne : C.Nonempty := by
        have h1 := hcuts_ge1 ⟨0, by omega⟩
        rw [← hB_cuts ⟨0, by omega⟩, cutsIn] at h1
        obtain ⟨v, hv⟩ := Finset.card_pos.mp h1
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩⟩
      have : Nonempty (Fin k ⊕ {v : Fin n // v ∈ C}) := ⟨Sum.inl ⟨0, by omega⟩⟩
      refine ⟨?_⟩
      intro a b
      let f : Fin k ⊕ {v : Fin n // v ∈ C} → Fin k ⊕ Fin n := Sum.map id Subtype.val
      obtain ⟨p, hp, _⟩ := htree.existsUnique_path (f a) (f b)
      -- Every vertex inr v on p is in C (either endpoint or internal vertex of degree ≥ 2)
      have hmem_C : ∀ v, Sum.inr v ∈ p.support → v ∈ C := by
        intro v hv
        by_cases hstart : Sum.inr v = f a
        · cases a with
          | inl _ => simp [f] at hstart
          | inr a' => simp [f] at hstart; rw [hstart]; exact a'.2
        · by_cases hend : Sum.inr v = f b
          · cases b with
            | inl _ => simp [f] at hend
            | inr b' => simp [f] at hend; rw [hend]; exact b'.2
          · -- Internal vertex of path p: has two distinct neighbors in p!
            let p₁ := p.takeUntil (Sum.inr v) hv
            let p₂ := p.dropUntil (Sum.inr v) hv
            have hp₁_ne : ¬ p₁.Nil := by
              rw [SimpleGraph.Walk.nil_takeUntil]; exact Ne.symm hstart
            have hp₂_ne : ¬ p₂.Nil := fun h => hend (SimpleGraph.Walk.Nil.eq h)
            have hp₂_cons : ∃ u₂, ∃ (h2 : (bcGraph B).Adj (Sum.inr v) u₂),
                ∃ (q2 : (bcGraph B).Walk u₂ (f b)), p₂ = SimpleGraph.Walk.cons h2 q2 := by
              have haux : ∀ {w : Fin k ⊕ Fin n} (t : (bcGraph B).Walk (Sum.inr v) w),
                  ¬ t.Nil → ∃ u₂, ∃ (h2 : (bcGraph B).Adj (Sum.inr v) u₂),
                  ∃ (q2 : (bcGraph B).Walk u₂ w), t = SimpleGraph.Walk.cons h2 q2 := by
                intro w t ht
                cases t with
                | nil => exact absurd SimpleGraph.Walk.Nil.nil ht
                | cons h2 q2 => exact ⟨_, h2, q2, rfl⟩
              exact haux p₂ hp₂_ne
            obtain ⟨u₂, h2, q2, hp₂_eq⟩ := hp₂_cons
            have hp₁_cons : ∃ u₁, ∃ (h1 : (bcGraph B).Adj (Sum.inr v) u₁),
                ∃ (q1r : (bcGraph B).Walk u₁ (f a)), p₁.reverse = SimpleGraph.Walk.cons h1 q1r := by
              have haux : ∀ {w : Fin k ⊕ Fin n} (t : (bcGraph B).Walk (Sum.inr v) w),
                  ¬ t.Nil → ∃ u₁, ∃ (h1 : (bcGraph B).Adj (Sum.inr v) u₁),
                  ∃ (q1r : (bcGraph B).Walk u₁ w), t = SimpleGraph.Walk.cons h1 q1r := by
                intro w t ht
                cases t with
                | nil => exact absurd SimpleGraph.Walk.Nil.nil ht
                | cons h1 q1r => exact ⟨_, h1, q1r, rfl⟩
              exact haux p₁.reverse (by
                intro hnil
                apply hp₁_ne
                rw [← SimpleGraph.Walk.length_eq_zero_iff]
                have := SimpleGraph.Walk.length_eq_zero_iff.mpr hnil
                simpa using this)
            obtain ⟨u₁, h1, q1r, hp₁r_eq⟩ := hp₁_cons
            cases u₁ with
            | inr _ => simp [bcGraph, bipGraph] at h1
            | inl i₁ =>
              cases u₂ with
              | inr _ => simp [bcGraph, bipGraph] at h2
              | inl i₂ =>
                have hne₁₂ : i₁ ≠ i₂ := by
                  intro heq; subst heq
                  have h1_in : Sum.inl i₁ ∈ p₁.support := by
                    rw [← List.mem_reverse, ← SimpleGraph.Walk.support_reverse, hp₁r_eq]
                    simp
                  have h2_in : Sum.inl i₁ ∈ p₂.support.tail := by
                    rw [hp₂_eq]; simp
                  have hnd : p.support.Nodup := hp.support_nodup
                  rw [← p.take_spec hv, SimpleGraph.Walk.support_append] at hnd
                  exact (List.nodup_append.mp hnd).2.2 _ h1_in _ h2_in rfl
                have hdeg2 : 2 ≤ (bcGraph B).degree (Sum.inr v) := by
                  have hd := bipGraph_degree_inr (fun r w => w ∈ B r) v
                  change (bcGraph B).degree (Sum.inr v) = _ at hd
                  rw [hd]
                  calc 2 = ({i₁, i₂} : Finset (Fin k)).card := (Finset.card_pair hne₁₂).symm
                    _ ≤ (Finset.univ.filter (fun r => v ∈ B r)).card := by
                      refine Finset.card_le_card ?_
                      intro r hr
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
                      rcases hr with rfl | rfl
                      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
                      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcut_iff v).mpr hdeg2⟩
      -- Lift p to H'
      have hlift : ∀ {u w : Fin k ⊕ Fin n} (t : (bcGraph B).Walk u w),
          (∀ v, Sum.inr v ∈ t.support → v ∈ C) →
          ∀ (a' b' : Fin k ⊕ {v : Fin n // v ∈ C}), f a' = u → f b' = w →
          H'.Reachable a' b' := by
        intro u w t
        induction t with
        | nil =>
          intro _ a' b' ha hb
          have : a' = b' := by
            have h := ha.trans hb.symm
            cases a' <;> cases b' <;> simp [f] at h
            · rw [h]
            · exact congrArg Sum.inr h
          rw [this]
        | @cons u₁ u₂ _ hadj' t' ih =>
          intro hC a' b' ha hb
          have hC' : ∀ v, Sum.inr v ∈ t'.support → v ∈ C := fun v hv => hC v (by simp [hv])
          cases u₂ with
          | inl i₂ =>
            have hstep : H'.Adj a' (Sum.inl i₂) := by
              cases a' with
              | inl _ => simp [f] at ha; subst ha; simp [bcGraph, bipGraph] at hadj'
              | inr v' => simp [f] at ha; subst ha; exact hadj'
            exact hstep.reachable.trans (ih hC' (Sum.inl i₂) b' rfl hb)
          | inr v₂ =>
            have hv₂ : v₂ ∈ C := hC v₂ (by simp)
            have hstep : H'.Adj a' (Sum.inr ⟨v₂, hv₂⟩) := by
              cases a' with
              | inl i₁ => simp [f] at ha; subst ha; exact hadj'
              | inr _ => simp [f] at ha; subst ha; simp [bcGraph, bipGraph] at hadj'
            exact hstep.reachable.trans (ih hC' (Sum.inr ⟨v₂, hv₂⟩) b' rfl hb)
      exact hlift p hmem_C a b rfl rfl
    have hH'_tree : H'.IsTree := ⟨hH'_conn, hH'_acyc⟩
    have hH'_edge := hH'_tree.card_edgeFinset
    have hH'_inl := bipGraph_card_edgeFinset (fun (i : Fin k) (v : {v : Fin n // v ∈ C}) => v.1 ∈ B i)
    have hH'_inr := bipGraph_card_edgeFinset_inr (fun (i : Fin k) (v : {v : Fin n // v ∈ C}) => v.1 ∈ B i)
    -- Left sum = ∑ cuts i
    have hsum_inl : ∑ i : Fin k, H'.degree (Sum.inl i) = ∑ i : Fin k, cuts i := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hd := bipGraph_degree_inl (fun (i : Fin k) (v : {v : Fin n // v ∈ C}) => v.1 ∈ B i) i
      change H'.degree (Sum.inl i) = _ at hd
      rw [hd, ← hB_cuts i, cutsIn]
      refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact Finset.mem_filter.mpr ⟨hv, (Finset.mem_filter.mp v.2).2⟩
      · intro v₁ _ v₂ _ h; exact Subtype.ext h
      · intro v hv
        rw [Finset.mem_filter] at hv
        exact ⟨⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.2⟩⟩, by simp [hv.1], rfl⟩
    -- Right sum ≥ 2 * C.card
    have hsum_inr : 2 * C.card ≤ ∑ v : {v : Fin n // v ∈ C}, H'.degree (Sum.inr v) := by
      have hge2 : ∀ v : {v : Fin n // v ∈ C}, 2 ≤ H'.degree (Sum.inr v) := by
        intro v
        have hd := bipGraph_degree_inr (fun (i : Fin k) (w : {w : Fin n // w ∈ C}) => w.1 ∈ B i) v
        change H'.degree (Sum.inr v) = _ at hd
        have hd2 := bipGraph_degree_inr (fun (i : Fin k) (w : Fin n) => w ∈ B i) v.1
        change (bcGraph B).degree (Sum.inr v.1) = _ at hd2
        rw [hd, ← hd2]
        exact (hcut_iff v.1).mp (Finset.mem_filter.mp v.2).2
      calc 2 * C.card = ∑ _v : {v : Fin n // v ∈ C}, 2 := by simp [mul_comm]
        _ ≤ ∑ v : {v : Fin n // v ∈ C}, H'.degree (Sum.inr v) :=
          Finset.sum_le_sum (fun v _ => hge2 v)
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at hH'_edge
    have hsum_cuts_sub : ∑ i : Fin k, (cuts i - 1) + k = ∑ i : Fin k, cuts i := by
      have : ∀ i : Fin k, cuts i - 1 + 1 = cuts i := fun i => Nat.sub_add_cancel (hcuts_ge1 i)
      calc ∑ i : Fin k, (cuts i - 1) + k
          = ∑ i : Fin k, (cuts i - 1) + ∑ _i : Fin k, 1 := by simp
        _ = ∑ i : Fin k, (cuts i - 1 + 1) := (Finset.sum_add_distrib).symm
        _ = ∑ i : Fin k, cuts i := Finset.sum_congr rfl (fun i _ => this i)
    refine ⟨hk2, fun i => ⟨by rw [← hB_card i]; exact hB_ge2 i, hcuts_ge1 i, hcuts_le i⟩, ?_⟩
    change H'.edgeFinset.card = ∑ i : Fin k, H'.degree (Sum.inl i) at hH'_inl
    change H'.edgeFinset.card = ∑ v : {v : Fin n // v ∈ C}, H'.degree (Sum.inr v) at hH'_inr
    omega

end Forward

-- ============================================================================
-- Section 3: Backward direction (numerical characterization -> realized)
-- ============================================================================

section Backward

open Classical

private lemma exists_bip_tree :
    ∀ (c : ℕ) (k : ℕ) (t : Fin k → ℕ),
      1 ≤ c → c ≤ k - 1 →
      (∀ i, 1 ≤ t i) →
      1 + ∑ i, (t i - 1) = c →
      ∃ R : Fin k → Fin c → Prop,
        (bipGraph R).IsTree ∧
        (∀ i, (Finset.univ.filter (R i)).card = t i) ∧
        (∀ j, 2 ≤ (Finset.univ.filter (fun i => R i j)).card) := by
  classical
  intro c
  induction c with
  | zero => intro _ _ hc; omega
  | succ c ih =>
    intro k t _ hck ht hsum
    by_cases hc0 : c = 0
    · subst hc0
      have ht1 : ∀ i, t i = 1 := by
        intro i
        have hle : t i - 1 ≤ ∑ j : Fin k, (t j - 1) :=
          Finset.single_le_sum (f := fun j => t j - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have := ht i
        omega
      refine ⟨fun _ _ => True, ?_, ?_, ?_⟩
      · rw [SimpleGraph.isTree_iff_connected_and_card]
        refine ⟨?_, ?_⟩
        · have : Nonempty (Fin k ⊕ Fin 1) := ⟨Sum.inr ⟨0, by omega⟩⟩
          refine ⟨?_⟩
          rintro (i₁ | j₁) (i₂ | j₂)
          · have h1 : (bipGraph (fun (_ : Fin k) (_ : Fin 1) => True)).Adj
                (Sum.inl i₁) (Sum.inr 0) := trivial
            have h2 : (bipGraph (fun (_ : Fin k) (_ : Fin 1) => True)).Adj
                (Sum.inr 0) (Sum.inl i₂) := trivial
            exact h1.reachable.trans h2.reachable
          · exact SimpleGraph.Adj.reachable (show (bipGraph (fun _ _ => True)).Adj _ _ from trivial)
          · exact SimpleGraph.Adj.reachable (show (bipGraph (fun _ _ => True)).Adj _ _ from trivial)
          · have : j₁ = j₂ := Fin.ext (by omega)
            rw [this]
        · let R0 : Fin k → Fin 1 → Prop := fun _ _ => True
          change Nat.card (bipGraph R0).edgeSet + 1 = Nat.card (Fin k ⊕ Fin 1)
          rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
          rw [bipGraph_card_edgeFinset R0]
          simp_rw [bipGraph_degree_inl]
          simp [R0]
      · intro i; simp [ht1 i]
      · intro j; simp; omega
    · have hc_pos : 1 ≤ c := by omega
      have hk_ge3 : 3 ≤ k := by omega
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      -- Find i₁ with t i₁ ≥ 2
      have hex1 : ∃ i₁ : Fin (k' + 1), 2 ≤ t i₁ := by
        by_contra hall
        push Not at hall
        have h0 : ∑ i : Fin (k' + 1), (t i - 1) = 0 :=
          Finset.sum_eq_zero (fun i _ => by have := hall i; omega)
        omega
      -- Find i₀ with t i₀ = 1
      have hex0 : ∃ i₀ : Fin (k' + 1), t i₀ = 1 := by
        by_contra hall
        push Not at hall
        have hge2 : ∀ i : Fin (k' + 1), 1 ≤ t i - 1 := fun i => by
          have := ht i; have := hall i; omega
        have hsum_ge : k' + 1 ≤ ∑ i : Fin (k' + 1), (t i - 1) := by
          calc k' + 1 = ∑ _i : Fin (k' + 1), 1 := by simp
            _ ≤ ∑ i : Fin (k' + 1), (t i - 1) := Finset.sum_le_sum (fun i _ => hge2 i)
        omega
      obtain ⟨i₁, hi₁⟩ := hex1
      obtain ⟨i₀, hi₀⟩ := hex0
      have hne01 : i₀ ≠ i₁ := by intro h; rw [h] at hi₀; omega
      obtain ⟨i₁', hi₁'⟩ := Fin.exists_succAbove_eq hne01.symm
      let t' : Fin k' → ℕ := fun r =>
        if r = i₁' then t (i₀.succAbove r) - 1 else t (i₀.succAbove r)
      have ht'_ge1 : ∀ r, 1 ≤ t' r := by
        intro r
        dsimp only [t']
        split_ifs with hr
        · subst hr; rw [hi₁']; omega
        · exact ht _
      have hsum' : 1 + ∑ r : Fin k', (t' r - 1) = c := by
        have hsplit := Fin.sum_univ_succAbove (fun i => t i - 1) i₀
        rw [hi₀] at hsplit
        simp only [Nat.sub_self, zero_add] at hsplit
        have hdiff : ∑ r : Fin k', (t' r - 1) + 1 = ∑ r : Fin k', (t (i₀.succAbove r) - 1) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁'),
              ← Finset.add_sum_erase _ (fun r => t (i₀.succAbove r) - 1) (Finset.mem_univ i₁')]
          have hrest : ∑ r ∈ Finset.univ.erase i₁', (t' r - 1) =
              ∑ r ∈ Finset.univ.erase i₁', (t (i₀.succAbove r) - 1) := by
            refine Finset.sum_congr rfl (fun r hr => ?_)
            have hne : r ≠ i₁' := (Finset.mem_erase.mp hr).1
            simp [t', hne]
          rw [hrest]
          have h1 : t' i₁' - 1 + 1 = t (i₀.succAbove i₁') - 1 := by
            simp only [t', ↓reduceIte, hi₁']; omega
          omega
        omega
      obtain ⟨R', hR'_tree, hR'_inl, hR'_inr⟩ := ih k' t' hc_pos (by omega) ht'_ge1 hsum'
      let R : Fin (k' + 1) → Fin (c + 1) → Prop := fun i j =>
        Fin.lastCases (i = i₀ ∨ i = i₁)
          (fun j' => ∃ r : Fin k', i₀.succAbove r = i ∧ R' r j') j
      have hR_last : ∀ i, R i (Fin.last c) ↔ i = i₀ ∨ i = i₁ := by
        intro i; simp [R]
      have hR_cast : ∀ i (j' : Fin c), R i j'.castSucc ↔ ∃ r : Fin k', i₀.succAbove r = i ∧ R' r j' := by
        intro i j'; simp [R]
      have hcard_inl : ∀ i, (Finset.univ.filter (R i)).card = t i := by
        intro i
        have hsplit : (Finset.univ.filter (R i)).card =
            (if R i (Fin.last c) then 1 else 0) +
            (Finset.univ.filter (fun j' : Fin c => R i j'.castSucc)).card := by
          rw [Finset.card_filter, Fin.sum_univ_castSucc, add_comm, Finset.card_filter]
        rw [hsplit]
        by_cases hi : i = i₀
        · rw [hi]
          have hlast : R i₀ (Fin.last c) := (hR_last i₀).mpr (Or.inl rfl)
          have hcast : ∀ j' : Fin c, ¬ R i₀ j'.castSucc := by
            intro j' h
            obtain ⟨r, hr, _⟩ := (hR_cast i₀ j').mp h
            exact Fin.succAbove_ne i₀ r hr
          simp [hlast, hcast, hi₀]
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
          have hcast_eq : Finset.univ.filter (fun j' : Fin c => R (i₀.succAbove r) j'.castSucc) =
              Finset.univ.filter (R' r) := by
            ext j'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hR_cast]
            constructor
            · rintro ⟨r', hr', h⟩
              have : r' = r := Fin.succAbove_right_injective hr'
              rwa [← this]
            · intro h; exact ⟨r, rfl, h⟩
          rw [hcast_eq, hR'_inl r]
          by_cases hr1 : r = i₁'
          · rw [hr1]
            have hlast : R (i₀.succAbove i₁') (Fin.last c) := (hR_last _).mpr (Or.inr hi₁')
            rw [if_pos hlast]
            simp only [t', ↓reduceIte, hi₁']
            omega
          · have hne1 : i₀.succAbove r ≠ i₁ := by
              rw [← hi₁']; exact fun h => hr1 (Fin.succAbove_right_injective h)
            have hlast : ¬ R (i₀.succAbove r) (Fin.last c) := by
              rw [hR_last]; push Not; exact ⟨Fin.succAbove_ne i₀ r, hne1⟩
            simp [hlast, t', hr1]
      have hcard_inr : ∀ j, 2 ≤ (Finset.univ.filter (fun i => R i j)).card := by
        intro j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · have heq : Finset.univ.filter (fun i => R i (Fin.last c)) = {i₀, i₁} := by
            ext i; simp [hR_last]
          rw [heq, Finset.card_pair hne01]
        · have heq : Finset.univ.filter (fun i => R i j'.castSucc) =
              (Finset.univ.filter (fun r : Fin k' => R' r j')).map
                ⟨i₀.succAbove, Fin.succAbove_right_injective⟩ := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hR_cast, Finset.mem_map,
              Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨r, rfl, h⟩; exact ⟨r, h, rfl⟩
            · rintro ⟨r, h, rfl⟩; exact ⟨r, rfl, h⟩
          rw [heq, Finset.card_map]
          exact hR'_inr j'
      refine ⟨R, ?_, hcard_inl, hcard_inr⟩
      rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨?_, ?_⟩
      · -- Connected
        let lift : Fin k' ⊕ Fin c → Fin (k' + 1) ⊕ Fin (c + 1) :=
          Sum.map i₀.succAbove Fin.castSucc
        have hlift_reach : ∀ x y : Fin k' ⊕ Fin c, (bipGraph R).Reachable (lift x) (lift y) := by
          intro x y
          obtain ⟨p⟩ := hR'_tree.connected.preconnected x y
          induction p with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons u v _ hadj _ ih =>
            have hstep : (bipGraph R).Adj (lift u) (lift v) := by
              cases u <;> cases v <;> simp [bipGraph, lift] at hadj ⊢
              · rw [hR_cast]; exact ⟨_, rfl, hadj⟩
              · rw [hR_cast]; exact ⟨_, rfl, hadj⟩
            exact hstep.reachable.trans ih
        have hlast_to_i1 : (bipGraph R).Adj (Sum.inr (Fin.last c)) (Sum.inl i₁) :=
          (hR_last i₁).mpr (Or.inr rfl)
        have hi0_to_last : (bipGraph R).Adj (Sum.inl i₀) (Sum.inr (Fin.last c)) :=
          (hR_last i₀).mpr (Or.inl rfl)
        have hto_i1 : ∀ x : Fin (k' + 1) ⊕ Fin (c + 1), (bipGraph R).Reachable x (Sum.inl i₁) := by
          rintro (i | j)
          · by_cases hi : i = i₀
            · subst hi; exact hi0_to_last.reachable.trans hlast_to_i1.reachable
            · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
              have := hlift_reach (Sum.inl r) (Sum.inl i₁')
              simpa [lift, hi₁'] using this
          · refine Fin.lastCases ?_ (fun j' => ?_) j
            · exact hlast_to_i1.reachable
            · have := hlift_reach (Sum.inr j') (Sum.inl i₁')
              simpa [lift, hi₁'] using this
        have : Nonempty (Fin (k' + 1) ⊕ Fin (c + 1)) := ⟨Sum.inl i₁⟩
        exact ⟨fun x y => (hto_i1 x).trans (hto_i1 y).symm⟩
      · -- Edge count
        rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card,
          bipGraph_card_edgeFinset R]
        simp_rw [bipGraph_degree_inl, hcard_inl]
        have hsum_t : ∑ i : Fin (k' + 1), t i = (k' + 1) + (c + 1) - 1 := by
          have : ∑ i : Fin (k' + 1), (t i - 1) + (k' + 1) = ∑ i : Fin (k' + 1), t i := by
            calc ∑ i : Fin (k' + 1), (t i - 1) + (k' + 1)
                = ∑ i : Fin (k' + 1), (t i - 1) + ∑ _i : Fin (k' + 1), 1 := by simp
              _ = ∑ i : Fin (k' + 1), (t i - 1 + 1) := (Finset.sum_add_distrib).symm
              _ = ∑ i : Fin (k' + 1), t i := Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (ht i))
          omega
        simp only [Fintype.card_sum, Fintype.card_fin]
        omega

private lemma backward_k1 {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (size cuts : Fin k → ℕ)
    (hsum : n = 1 + ∑ i, (size i - 1))
    (hk1 : k = 1) (hsize : ∀ i, 1 ≤ size i ∧ cuts i = 0) :
    realized n k size cuts := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨⊤, fun _ => Finset.univ, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun u v => ?_⟩
    by_cases h : u = v
    · subst h; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable h
  · intro i j _
    have : Subsingleton (Fin k) := by rw [hk1]; infer_instance
    exact Subsingleton.elim i j
  · have huniv : unsplit (⊤ : SimpleGraph (Fin n)) Finset.univ :=
      unsplit_clique ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun _ _ _ _ h => h)
    intro s
    constructor
    · intro hs
      have heq := hs.2 Finset.univ (Finset.subset_univ s) huniv
      exact ⟨⟨0, hk⟩, heq⟩
    · rintro ⟨_, rfl⟩
      exact ⟨huniv, fun u hu _ => Finset.Subset.antisymm (Finset.subset_univ u) hu⟩
  · intro i
    constructor
    · have h1 : ∑ j : Fin k, (size j - 1) = size i - 1 := by
        have huniq : Finset.univ = ({i} : Finset (Fin k)) := by
          ext j
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          have : Subsingleton (Fin k) := by rw [hk1]; infer_instance
          exact Subsingleton.elim j i
        rw [huniq, Finset.sum_singleton]
      have hge := (hsize i).1
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    · rw [cutsIn, (hsize i).2]
      have hemp : Finset.univ.filter (cutVertex (⊤ : SimpleGraph (Fin n))) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v _ hcut
        apply hcut
        intro ⟨x, hx⟩ ⟨y, hy⟩
        by_cases h : x = y
        · subst h; exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable h
      simp [hemp]

private lemma backward_k2 {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (size cuts : Fin k → ℕ)
    (hsum : n = 1 + ∑ i, (size i - 1))
    (hk2 : 2 ≤ k) (hbounds : ∀ i, 2 ≤ size i ∧ 1 ≤ cuts i ∧ cuts i ≤ size i)
    (hc_le : 1 + ∑ i, (cuts i - 1) ≤ k - 1) :
    realized n k size cuts := by
  classical
  let c := 1 + ∑ i, (cuts i - 1)
  have hc_pos : 1 ≤ c := Nat.le_add_right 1 _
  obtain ⟨R, hR_tree, hR_inl, hR_inr⟩ :=
    exists_bip_tree c k cuts hc_pos hc_le (fun i => (hbounds i).2.1) rfl
  let V := Fin c ⊕ Σ i : Fin k, Fin (size i - cuts i)
  have hcardV : Fintype.card V = n := by
    simp only [V, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    have hsplit : ∑ i : Fin k, (cuts i - 1) + ∑ i : Fin k, (size i - cuts i) =
        ∑ i : Fin k, (size i - 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have := (hbounds i).2.1
      have := (hbounds i).2.2
      omega
    omega
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcardV
  let BV : Fin k → Finset V := fun i =>
    Finset.univ.filter (fun u => match u with
      | Sum.inl j => R i j
      | Sum.inr ⟨i', _⟩ => i' = i)
  let GV : SimpleGraph V :=
    { Adj := fun u v => u ≠ v ∧ ∃ i, u ∈ BV i ∧ v ∈ BV i
      symm := ⟨fun _ _ ⟨hne, i, hu, hv⟩ => ⟨hne.symm, i, hv, hu⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }
  have hBV_card : ∀ i, (BV i).card = size i := by
    intro i
    have h1 : (BV i).card =
        (Finset.univ.filter (R i)).card +
        (Finset.univ.filter (fun p : Σ r : Fin k, Fin (size r - cuts r) => p.1 = i)).card := by
      simp only [BV, Finset.card_filter]
      rw [Fintype.sum_sum_type]
      congr 1
      refine Finset.sum_congr rfl (fun a _ => by simp)
    have h2 : (Finset.univ.filter (fun p : Σ r : Fin k, Fin (size r - cuts r) => p.1 = i)).card =
        size i - cuts i := by
      rw [← Fintype.card_fin (size i - cuts i), ← Finset.card_univ]
      refine Finset.card_bij (fun p hp => by
        have h : p.1 = i := (Finset.mem_filter.mp hp).2
        exact h ▸ p.2) ?_ ?_ ?_
      · intro p _; exact Finset.mem_univ _
      · rintro ⟨r₁, s₁⟩ hp₁ ⟨r₂, s₂⟩ hp₂ heq
        have hr₁ : r₁ = i := (Finset.mem_filter.mp hp₁).2
        have hr₂ : r₂ = i := (Finset.mem_filter.mp hp₂).2
        subst hr₁; subst hr₂
        simpa using heq
      · intro s _
        exact ⟨⟨i, s⟩, by simp, rfl⟩
    rw [h1, hR_inl i, h2]
    have := (hbounds i).2.2
    omega
  have hBV_inj : Function.Injective BV := by
    intro i₁ i₂ heq
    by_contra hne
    by_cases hlt : cuts i₁ < size i₁
    · let r : Fin (size i₁ - cuts i₁) := ⟨0, by omega⟩
      have hm : (Sum.inr ⟨i₁, r⟩ : V) ∈ BV i₁ := by simp [BV]
      rw [heq] at hm
      simp [BV] at hm
      exact hne hm
    · have hge2 : 2 ≤ cuts i₁ := by have := (hbounds i₁).1; omega
      obtain ⟨j₁, hj₁, j₂, hj₂, hjne⟩ := Finset.one_lt_card.mp (by rw [hR_inl i₁]; omega)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      have hj₁' : R i₂ j₁ := by
        have hm : (Sum.inl j₁ : V) ∈ BV i₁ := by simp [BV, hj₁]
        rw [heq] at hm; simpa [BV] using hm
      have hj₂' : R i₂ j₂ := by
        have hm : (Sum.inl j₂ : V) ∈ BV i₁ := by simp [BV, hj₂]
        rw [heq] at hm; simpa [BV] using hm
      let p1 : (bipGraph R).Path (Sum.inl i₁) (Sum.inl i₂) :=
        ⟨SimpleGraph.Walk.cons (show (bipGraph R).Adj (Sum.inl i₁) (Sum.inr j₁) from hj₁)
          (SimpleGraph.Walk.cons (show (bipGraph R).Adj (Sum.inr j₁) (Sum.inl i₂) from hj₁')
            SimpleGraph.Walk.nil), by rw [SimpleGraph.Walk.isPath_def]; simp [hne]⟩
      let p2 : (bipGraph R).Path (Sum.inl i₁) (Sum.inl i₂) :=
        ⟨SimpleGraph.Walk.cons (show (bipGraph R).Adj (Sum.inl i₁) (Sum.inr j₂) from hj₂)
          (SimpleGraph.Walk.cons (show (bipGraph R).Adj (Sum.inr j₂) (Sum.inl i₂) from hj₂')
            SimpleGraph.Walk.nil), by rw [SimpleGraph.Walk.isPath_def]; simp [hne]⟩
      have hpeq := (hR_tree.isAcyclic.subsingleton_path _ _).elim p1 p2
      have hsup := congrArg (fun p => p.val.support) hpeq
      simp [p1, p2] at hsup
      exact hjne hsup
  -- Every cut vertex j₁ reaches j₂ in GV using only cut vertices (Sum.inl _)
  have hcut_reach : ∀ j₁ j₂ : Fin c,
      (GV.induce {u : V | ∃ j, u = Sum.inl j}).Reachable
        ⟨Sum.inl j₁, ⟨j₁, rfl⟩⟩ ⟨Sum.inl j₂, ⟨j₂, rfl⟩⟩ := by
    intro j₁ j₂
    obtain ⟨p⟩ := hR_tree.connected.preconnected (Sum.inr j₁) (Sum.inr j₂)
    let P : Fin k ⊕ Fin c → Fin c → Prop := fun a j' =>
      match a with | Sum.inr j => j = j' | Sum.inl i => R i j'
    have haux : ∀ {a b : Fin k ⊕ Fin c} (t : (bipGraph R).Walk a b),
        ∀ j₁' j₂' : Fin c, P a j₁' → P b j₂' →
          (GV.induce {u : V | ∃ j, u = Sum.inl j}).Reachable
            ⟨Sum.inl j₁', ⟨j₁', rfl⟩⟩ ⟨Sum.inl j₂', ⟨j₂', rfl⟩⟩ := by
      intro a b t
      induction t with
      | @nil u =>
        intro j₁' j₂' ha hb
        cases u with
        | inr j =>
          simp only [P] at ha hb; subst ha; subst hb; exact SimpleGraph.Reachable.refl _
        | inl i =>
          simp only [P] at ha hb
          by_cases h : j₁' = j₂'
          · subst h; exact SimpleGraph.Reachable.refl _
          · exact SimpleGraph.Adj.reachable
              ⟨fun heq => h (Sum.inl.inj heq), i,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
      | @cons u v _ hadj _ ih =>
        intro j₁' j₂' ha hb
        cases u with
        | inr j =>
          cases v with
          | inr _ => simp [bipGraph] at hadj
          | inl i =>
            simp only [P] at ha; subst ha
            exact ih j j₂' hadj hb
        | inl i =>
          cases v with
          | inl _ => simp [bipGraph] at hadj
          | inr j =>
            simp only [P] at ha
            have h1 : (GV.induce {u : V | ∃ j, u = Sum.inl j}).Reachable
                ⟨Sum.inl j₁', ⟨j₁', rfl⟩⟩ ⟨Sum.inl j, ⟨j, rfl⟩⟩ := by
              by_cases h : j₁' = j
              · subst h; exact SimpleGraph.Reachable.refl _
              · exact SimpleGraph.Adj.reachable
                  ⟨fun heq => h (Sum.inl.inj heq), i,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩
            exact h1.trans (ih j j₂' rfl hb)
    exact haux p j₁ j₂ rfl rfl
  -- Key separation lemma: removing Sum.inl j separates BV i₁ \ {Sum.inl j} from BV i₂ \ {Sum.inl j}
  have hsep : ∀ (j : Fin c) (i₁ i₂ : Fin k), i₁ ≠ i₂ → R i₁ j → R i₂ j →
      ∀ (x y : V), x ∈ BV i₁ → y ∈ BV i₂ → (hx : x ≠ Sum.inl j) → (hy : y ≠ Sum.inl j) →
      ¬ (GV.induce ({Sum.inl j}ᶜ : Set V)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro j i₁ i₂ hne h1 h2 x y hxB hyB hxj hyj hreach
    obtain ⟨p⟩ := hreach
    let proj : ∀ u : V, u ≠ Sum.inl j → {z : Fin k ⊕ Fin c // z ≠ Sum.inr j} := fun u hu =>
      match u, hu with
      | Sum.inl j', hu => ⟨Sum.inr j', by intro h; apply hu; simp at h; rw [h]⟩
      | Sum.inr ⟨i, _⟩, _ => ⟨Sum.inl i, by simp⟩
    have hproj_in_B : ∀ (i : Fin k) (u : V) (hu : u ≠ Sum.inl j), u ∈ BV i →
        ((bipGraph R).induce ({Sum.inr j}ᶜ : Set (Fin k ⊕ Fin c))).Reachable
          (proj u hu) ⟨Sum.inl i, by simp⟩ := by
      intro i u hu huB
      cases u with
      | inl j' =>
        simp only [BV, Finset.mem_filter, Finset.mem_univ, true_and] at huB
        exact SimpleGraph.Adj.reachable (show (bipGraph R).Adj (Sum.inr j') (Sum.inl i) from huB)
      | inr p =>
        rcases p with ⟨i', _⟩
        simp only [BV, Finset.mem_filter, Finset.mem_univ, true_and] at huB
        subst huB
        exact SimpleGraph.Reachable.refl _
    have hlift : ∀ {a b : ({Sum.inl j}ᶜ : Set V)} (t : (GV.induce ({Sum.inl j}ᶜ : Set V)).Walk a b),
        ((bipGraph R).induce ({Sum.inr j}ᶜ : Set (Fin k ⊕ Fin c))).Reachable
          (proj a.1 a.2) (proj b.1 b.2) := by
      intro a b t
      induction t with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a₁ a₂ _ hadj _ ih =>
        obtain ⟨_, i, ha₁, ha₂⟩ := hadj
        have h1' := hproj_in_B i a₁.1 a₁.2 ha₁
        have h2' := (hproj_in_B i a₂.1 a₂.2 ha₂).symm
        exact (h1'.trans h2').trans ih
    have hxy := hlift p
    have hreach_T := ((hproj_in_B i₁ x hxj hxB).symm.trans hxy).trans (hproj_in_B i₂ y hyj hyB)
    obtain ⟨q₀⟩ := hreach_T
    let q := q₀.toPath
    let qT : (bipGraph R).Path (Sum.inl i₁) (Sum.inl i₂) :=
      ⟨q.val.map ⟨Subtype.val, fun h => h⟩,
        q.property.map Subtype.val_injective⟩
    have hj_not_q : Sum.inr j ∉ qT.val.support := by
      intro hmem
      simp only [qT, SimpleGraph.Walk.support_map, List.mem_map] at hmem
      obtain ⟨⟨z, hz⟩, _, hzj⟩ := hmem
      exact hz hzj
    let dT : (bipGraph R).Path (Sum.inl i₁) (Sum.inl i₂) :=
      ⟨SimpleGraph.Walk.cons (show (bipGraph R).Adj (Sum.inl i₁) (Sum.inr j) from h1)
        (SimpleGraph.Walk.cons (show (bipGraph R).Adj (Sum.inr j) (Sum.inl i₂) from h2)
          SimpleGraph.Walk.nil), by rw [SimpleGraph.Walk.isPath_def]; simp [hne]⟩
    have heq := (hR_tree.isAcyclic.subsingleton_path _ _).elim qT dT
    have hj_in_d : Sum.inr j ∈ dT.val.support := by simp [dT]
    exact hj_not_q (by rw [congrArg Subtype.val heq]; exact hj_in_d)
  -- Transport GV and BV to Fin n via e : V ≃ Fin n
  let G : SimpleGraph (Fin n) := GV.map e.toEmbedding
  let B : Fin k → Finset (Fin n) := fun i => (BV i).map e.toEmbedding
  have hG_adj : ∀ u v : V, G.Adj (e u) (e v) ↔ GV.Adj u v :=
    fun _ _ => (SimpleGraph.Iso.map e GV).map_rel_iff
  have hB_mem : ∀ i (u : V), e u ∈ B i ↔ u ∈ BV i := by
    intro i u; simp [B]
  -- Check GV.Connected
  have hGV_conn : GV.Connected := by
    have hto_cut : ∀ u : V, ∃ j : Fin c, GV.Reachable u (Sum.inl j) := by
      rintro (j | ⟨i, r⟩)
      · exact ⟨j, SimpleGraph.Reachable.refl _⟩
      · obtain ⟨j, hj⟩ := Finset.card_pos.mp (by rw [hR_inl i]; exact (hbounds i).2.1)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨j, SimpleGraph.Adj.reachable ⟨by simp, i, by simp [BV], by simp [BV, hj]⟩⟩
    have : Nonempty V := ⟨Sum.inl ⟨0, hc_pos⟩⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨j₁, hj₁⟩ := hto_cut u
    obtain ⟨j₂, hj₂⟩ := hto_cut v
    have h12 : GV.Reachable (Sum.inl j₁) (Sum.inl j₂) := by
      obtain ⟨p⟩ := hcut_reach j₁ j₂
      exact ⟨p.map ⟨Subtype.val, fun h => h⟩⟩
    exact (hj₁.trans h12).trans hj₂.symm
  -- G.Connected
  have hG_conn : G.Connected := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine ⟨fun x y => ?_⟩
    obtain ⟨p⟩ := hGV_conn.preconnected (e.symm x) (e.symm y)
    have hmap : G.Reachable (e (e.symm x)) (e (e.symm y)) :=
      ⟨p.map (SimpleGraph.Iso.map e GV).toHom⟩
    simpa using hmap
  -- Every B i is unsplit
  have hB_unsplit : ∀ i, unsplit G (B i) := by
    intro i
    refine unsplit_clique ?_ ?_
    · have hc2 : 2 ≤ (B i).card := by rw [Finset.card_map, hBV_card i]; exact (hbounds i).1
      exact Finset.card_pos.mp (by omega)
    · intro x hx y hy hxy
      rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, hG_adj]
      rw [← e.apply_symm_apply x, hB_mem] at hx
      rw [← e.apply_symm_apply y, hB_mem] at hy
      exact ⟨fun h => hxy (by rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, h]), i, hx, hy⟩
  -- Every unsplit set s in G is contained in some B i
  have hsub_block : ∀ s : Finset (Fin n), unsplit G s → ∃ i, s ⊆ B i := by
    intro s hs
    by_contra hnot
    push Not at hnot
    let sV : Finset V := s.map e.symm.toEmbedding
    have hsV_mem : ∀ u : V, u ∈ sV ↔ e u ∈ s := by
      intro u; simp [sV]
    have hs_card : 2 ≤ s.card := by
      by_contra hlt
      push Not at hlt
      obtain ⟨⟨x, hx⟩⟩ := hs.1.nonempty
      have hs_eq : s = {x} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy => by
        by_contra hne
        have : 2 ≤ s.card := by
          calc 2 = ({x, y} : Finset (Fin n)).card := (Finset.card_pair (Ne.symm hne)).symm
            _ ≤ s.card := Finset.card_le_card (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
        omega⟩
      -- Every vertex in V is in some BV i
      have hex_i : ∃ i, e.symm x ∈ BV i := by
        cases hu : e.symm x with
        | inl j =>
          obtain ⟨i, hi⟩ := Finset.card_pos.mp
            (show 0 < (Finset.univ.filter (fun i => R i j)).card by have := hR_inr j; omega)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨i, by simp [BV, hi]⟩
        | inr p => exact ⟨p.1, by simp [BV]⟩
      obtain ⟨i, hi⟩ := hex_i
      obtain ⟨y, hy, hyn⟩ := Finset.not_subset.mp (hnot i)
      rw [hs_eq, Finset.mem_singleton] at hy
      subst hy
      exact hyn (by rw [← e.apply_symm_apply y, hB_mem]; exact hi)
    -- Pick two distinct elements in s and get an edge inside s, hence some i₀ with |s ∩ B i₀| ≥ 2
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
    obtain ⟨p⟩ := hs.1.preconnected ⟨a, ha⟩ ⟨b, hb⟩
    have hex_i₀ : ∃ i₀ : Fin k, 2 ≤ (s ∩ B i₀).card := by
      cases p with
      | nil => exact absurd rfl hab
      | @cons _ c _ hac _ =>
        have hac' : GV.Adj (e.symm a) (e.symm c.1) := by
          have : G.Adj (e (e.symm a)) (e (e.symm c.1)) := by simpa using hac
          exact (hG_adj _ _).mp this
        obtain ⟨hne, i₀, ha₀, hc₀⟩ := hac'
        refine ⟨i₀, ?_⟩
        have haB : a ∈ B i₀ := by rw [← e.apply_symm_apply a, hB_mem]; exact ha₀
        have hcB : c.1 ∈ B i₀ := by rw [← e.apply_symm_apply c.1, hB_mem]; exact hc₀
        have hne' : a ≠ c.1 := fun h => hne (congrArg e.symm h)
        calc 2 = ({a, c.1} : Finset (Fin n)).card := (Finset.card_pair hne').symm
          _ ≤ (s ∩ B i₀).card := Finset.card_le_card (by
            intro z hz; simp at hz; rcases hz with rfl | rfl <;> simp [ha, haB, hcB])
    obtain ⟨i₀, hi₀_card⟩ := hex_i₀
    obtain ⟨y, hy_s, hy_not⟩ := Finset.not_subset.mp (hnot i₀)
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < (s ∩ B i₀).card)
    rw [Finset.mem_inter] at hx₀
    obtain ⟨q⟩ := hs.1.preconnected ⟨x₀, hx₀.1⟩ ⟨y, hy_s⟩
    -- Find an edge z - w along q with z ∈ s ∩ B i₀ and w ∈ s \ B i₀
    have hex_edge : ∃ z ∈ s, ∃ w ∈ s, z ∈ B i₀ ∧ w ∉ B i₀ ∧ G.Adj z w := by
      have : ∀ {u₁ u₂ : (s : Set (Fin n))} (t : (G.induce (s : Set (Fin n))).Walk u₁ u₂),
          u₁.1 ∈ B i₀ → u₂.1 ∉ B i₀ →
          ∃ z ∈ s, ∃ w ∈ s, z ∈ B i₀ ∧ w ∉ B i₀ ∧ G.Adj z w := by
        intro u₁ u₂ t
        induction t with
        | nil => intro h1 h2; exact absurd h1 h2
        | @cons v₁ v₂ _ hadj _ ih =>
          intro h1 h2
          by_cases hv₂ : v₂.1 ∈ B i₀
          · exact ih hv₂ h2
          · exact ⟨v₁.1, v₁.2, v₂.1, v₂.2, h1, hv₂, hadj⟩
      exact this q hx₀.2 hy_not
    obtain ⟨z, hz_s, w, hw_s, hz_Bi₀, hw_not, hzw⟩ := hex_edge
    have hzwV : GV.Adj (e.symm z) (e.symm w) := (hG_adj _ _).mp (by simpa using hzw)
    obtain ⟨_, i₁, hz_Bi₁, hw_Bi₁⟩ := hzwV
    have hi₁_ne : i₁ ≠ i₀ := by
      intro heq; subst heq
      exact hw_not (by rw [← e.apply_symm_apply w, hB_mem]; exact hw_Bi₁)
    have hz_Bi₀' : e.symm z ∈ BV i₀ := by rw [← hB_mem]; simpa using hz_Bi₀
    -- Since e.symm z ∈ BV i₀ ∩ BV i₁ and i₁ ≠ i₀, e.symm z must be Sum.inl j
    obtain ⟨j, hj_eq⟩ : ∃ j : Fin c, e.symm z = Sum.inl j := by
      cases hzV : e.symm z with
      | inl j => exact ⟨j, rfl⟩
      | inr p =>
        rw [hzV] at hz_Bi₀' hz_Bi₁
        simp [BV] at hz_Bi₀' hz_Bi₁
        exact absurd (hz_Bi₁.symm.trans hz_Bi₀') hi₁_ne
    have hR₀ : R i₀ j := by rw [hj_eq] at hz_Bi₀'; simpa [BV] using hz_Bi₀'
    have hR₁ : R i₁ j := by rw [hj_eq] at hz_Bi₁; simpa [BV] using hz_Bi₁
    -- Pick x₁ ∈ s ∩ B i₀ with x₁ ≠ z
    obtain ⟨x₁, hx₁, hx₁_ne⟩ := Finset.exists_mem_ne (by omega : 1 < (s ∩ B i₀).card) z
    rw [Finset.mem_inter] at hx₁
    have hw_ne : w ≠ z := hzw.ne.symm
    -- By unsplit G s, x₁ reaches w in G.induce (s.erase z), hence in G.induce {z}ᶜ
    have hreach_s := hs.2 z hz_s
      ⟨x₁, Finset.mem_erase.mpr ⟨hx₁_ne, hx₁.1⟩⟩
      ⟨w, Finset.mem_erase.mpr ⟨hw_ne, hw_s⟩⟩
    have hreach_G : (G.induce ({z}ᶜ : Set (Fin n))).Reachable ⟨x₁, hx₁_ne⟩ ⟨w, hw_ne⟩ :=
      induce_reachable_mono (fun u hu => (Finset.mem_erase.mp hu).1) hreach_s
    -- Map walk in G.induce {z}ᶜ back to GV.induce {Sum.inl j}ᶜ
    have hreach_GV : (GV.induce ({Sum.inl j}ᶜ : Set V)).Reachable
        ⟨e.symm x₁, by intro h; exact hx₁_ne (e.symm.injective (h.trans hj_eq.symm))⟩
        ⟨e.symm w, by intro h; exact hw_ne (e.symm.injective (h.trans hj_eq.symm))⟩ := by
      have hmap : ∀ {a b : ({z}ᶜ : Set (Fin n))} (t : (G.induce ({z}ᶜ : Set (Fin n))).Walk a b),
          (GV.induce ({Sum.inl j}ᶜ : Set V)).Reachable
            ⟨e.symm a.1, fun h => a.2 (e.symm.injective (h.trans hj_eq.symm))⟩
            ⟨e.symm b.1, fun h => b.2 (e.symm.injective (h.trans hj_eq.symm))⟩ := by
        intro a b t
        induction t with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a₁ a₂ _ hadj _ ih =>
          have hadjV : (GV.induce ({Sum.inl j}ᶜ : Set V)).Adj
              ⟨e.symm a₁.1, fun h => a₁.2 (e.symm.injective (h.trans hj_eq.symm))⟩
              ⟨e.symm a₂.1, fun h => a₂.2 (e.symm.injective (h.trans hj_eq.symm))⟩ :=
            (hG_adj _ _).mp (by simpa using hadj)
          exact hadjV.reachable.trans ih
      obtain ⟨t⟩ := hreach_G
      exact hmap t
    have hx₁_BV : e.symm x₁ ∈ BV i₀ := by rw [← hB_mem]; simpa using hx₁.2
    exact hsep j i₀ i₁ hi₁_ne.symm hR₀ hR₁ (e.symm x₁) (e.symm w) hx₁_BV hw_Bi₁ _ _ hreach_GV
  -- Cut vertices of G are exactly e (Sum.inl j)
  have hcut_G : ∀ u : V, cutVertex G (e u) ↔ ∃ j : Fin c, u = Sum.inl j := by
    intro u
    constructor
    · intro hcut
      cases u with
      | inl j => exact ⟨j, rfl⟩
      | inr p =>
        exfalso
        apply hcut
        -- Show G.induce {e (Sum.inr p)}ᶜ is preconnected
        have hGV_pre : (GV.induce ({Sum.inr p}ᶜ : Set V)).Preconnected := by
          have hto_cut : ∀ w : V, (hw : w ≠ Sum.inr p) →
              ∃ j : Fin c, (GV.induce ({Sum.inr p}ᶜ : Set V)).Reachable ⟨w, hw⟩ ⟨Sum.inl j, by simp⟩ := by
            rintro (j | ⟨i, r⟩) hw
            · exact ⟨j, SimpleGraph.Reachable.refl _⟩
            · obtain ⟨j, hj⟩ := Finset.card_pos.mp (by rw [hR_inl i]; exact (hbounds i).2.1)
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact ⟨j, SimpleGraph.Adj.reachable ⟨by simp, i, by simp [BV], by simp [BV, hj]⟩⟩
          intro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
          obtain ⟨j₁, hj₁⟩ := hto_cut w₁ hw₁
          obtain ⟨j₂, hj₂⟩ := hto_cut w₂ hw₂
          have h12 : (GV.induce ({Sum.inr p}ᶜ : Set V)).Reachable
              ⟨Sum.inl j₁, by simp⟩ ⟨Sum.inl j₂, by simp⟩ :=
            induce_reachable_mono (by rintro _ ⟨j, rfl⟩; simp) (hcut_reach j₁ j₂)
          exact (hj₁.trans h12).trans hj₂.symm
        intro ⟨x, hx⟩ ⟨y, hy⟩
        have hx' : e.symm x ≠ Sum.inr p := fun h => hx (by rw [← e.apply_symm_apply x, h]; rfl)
        have hy' : e.symm y ≠ Sum.inr p := fun h => hy (by rw [← e.apply_symm_apply y, h]; rfl)
        obtain ⟨t⟩ := hGV_pre ⟨e.symm x, hx'⟩ ⟨e.symm y, hy'⟩
        have hmap : ∀ {a b : ({Sum.inr p}ᶜ : Set V)} (w : (GV.induce ({Sum.inr p}ᶜ : Set V)).Walk a b),
            (G.induce ({e (Sum.inr p)}ᶜ : Set (Fin n))).Reachable
              ⟨e a.1, fun h => a.2 (e.injective h)⟩ ⟨e b.1, fun h => b.2 (e.injective h)⟩ := by
          intro a b w
          induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a₁ a₂ _ hadj _ ih =>
            have hstep : (G.induce ({e (Sum.inr p)}ᶜ : Set (Fin n))).Adj
                ⟨e a₁.1, fun h => a₁.2 (e.injective h)⟩ ⟨e a₂.1, fun h => a₂.2 (e.injective h)⟩ :=
              (hG_adj _ _).mpr hadj
            exact hstep.reachable.trans ih
        have hres := hmap t
        have h1 : (⟨e (e.symm x), fun h => hx' (e.injective h)⟩ : ({e (Sum.inr p)}ᶜ : Set (Fin n))) = ⟨x, hx⟩ :=
          Subtype.ext (e.apply_symm_apply x)
        have h2 : (⟨e (e.symm y), fun h => hy' (e.injective h)⟩ : ({e (Sum.inr p)}ᶜ : Set (Fin n))) = ⟨y, hy⟩ :=
          Subtype.ext (e.apply_symm_apply y)
        rwa [h1, h2] at hres
    · rintro ⟨j, rfl⟩ hpre
      obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp
        (show 1 < (Finset.univ.filter (fun i => R i j)).card by have := hR_inr j; omega)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      obtain ⟨x, hx₁, hxj⟩ := Finset.exists_mem_ne (by rw [hBV_card i₁]; have := (hbounds i₁).1; omega) (Sum.inl j)
      obtain ⟨y, hy₂, hyj⟩ := Finset.exists_mem_ne (by rw [hBV_card i₂]; have := (hbounds i₂).1; omega) (Sum.inl j)
      have hx_ne : e x ≠ e (Sum.inl j) := fun h => hxj (e.injective h)
      have hy_ne : e y ≠ e (Sum.inl j) := fun h => hyj (e.injective h)
      obtain ⟨t⟩ := hpre ⟨e x, hx_ne⟩ ⟨e y, hy_ne⟩
      have hback : ∀ {a b : ({e (Sum.inl j)}ᶜ : Set (Fin n))}
          (w : (G.induce ({e (Sum.inl j)}ᶜ : Set (Fin n))).Walk a b),
          (GV.induce ({Sum.inl j}ᶜ : Set V)).Reachable
            ⟨e.symm a.1, fun h => a.2 (e.symm.injective (by simpa using h))⟩
            ⟨e.symm b.1, fun h => b.2 (e.symm.injective (by simpa using h))⟩ := by
        intro a b w
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a₁ a₂ _ hadj _ ih =>
          have hstep : (GV.induce ({Sum.inl j}ᶜ : Set V)).Adj
              ⟨e.symm a₁.1, fun h => a₁.2 (e.symm.injective (by simpa using h))⟩
              ⟨e.symm a₂.1, fun h => a₂.2 (e.symm.injective (by simpa using h))⟩ :=
            (hG_adj _ _).mp (by simpa using hadj)
          exact hstep.reachable.trans ih
      have hres := hback t
      have h1 : (⟨e.symm (e x), fun h => hxj (by simpa using h)⟩ : ({Sum.inl j}ᶜ : Set V)) = ⟨x, hxj⟩ :=
        Subtype.ext (e.symm_apply_apply x)
      have h2 : (⟨e.symm (e y), fun h => hyj (by simpa using h)⟩ : ({Sum.inl j}ᶜ : Set V)) = ⟨y, hyj⟩ :=
        Subtype.ext (e.symm_apply_apply y)
      rw [h1, h2] at hres
      exact hsep j i₁ i₂ hne hi₁ hi₂ x y hx₁ hy₂ hxj hyj hres
  -- Assemble realized n k size cuts
  refine ⟨G, B, hG_conn, ?_, ?_, ?_⟩
  · intro i₁ i₂ heq
    exact hBV_inj (Finset.map_injective e.toEmbedding heq)
  · intro s
    constructor
    · intro hs
      obtain ⟨i, hsub⟩ := hsub_block s hs.1
      exact ⟨i, hs.2 (B i) hsub (hB_unsplit i)⟩
    · rintro ⟨i, rfl⟩
      refine ⟨hB_unsplit i, fun u hsub hu => ?_⟩
      obtain ⟨j, huj⟩ := hsub_block u hu
      have hBij : BV i ⊆ BV j := by
        intro x hx
        have : e x ∈ B j := huj (hsub ((hB_mem i x).mpr hx))
        exact (hB_mem j x).mp this
      have hij : i = j := by
        by_contra hne
        -- BV i ⊆ BV j with i ≠ j contradicts |BV i| ≥ 2 and acyclicity of R!
        by_cases hlt : cuts i < size i
        · let r : Fin (size i - cuts i) := ⟨0, by omega⟩
          have hm : (Sum.inr ⟨i, r⟩ : V) ∈ BV j := hBij (by simp [BV])
          simp [BV] at hm
          exact hne hm
        · have hge2 : 2 ≤ cuts i := by have := (hbounds i).1; omega
          obtain ⟨j₁, hj₁, j₂, hj₂, hjne⟩ := Finset.one_lt_card.mp (by rw [hR_inl i]; omega)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          have hj₁' : R j j₁ := by
            have hm : (Sum.inl j₁ : V) ∈ BV j := hBij (by simp [BV, hj₁])
            simpa [BV] using hm
          have hj₂' : R j j₂ := by
            have hm : (Sum.inl j₂ : V) ∈ BV j := hBij (by simp [BV, hj₂])
            simpa [BV] using hm
          let p1 : (bipGraph R).Path (Sum.inl i) (Sum.inl j) :=
            ⟨SimpleGraph.Walk.cons (show (bipGraph R).Adj (Sum.inl i) (Sum.inr j₁) from hj₁)
              (SimpleGraph.Walk.cons (show (bipGraph R).Adj (Sum.inr j₁) (Sum.inl j) from hj₁')
                SimpleGraph.Walk.nil), by rw [SimpleGraph.Walk.isPath_def]; simp [hne]⟩
          let p2 : (bipGraph R).Path (Sum.inl i) (Sum.inl j) :=
            ⟨SimpleGraph.Walk.cons (show (bipGraph R).Adj (Sum.inl i) (Sum.inr j₂) from hj₂)
              (SimpleGraph.Walk.cons (show (bipGraph R).Adj (Sum.inr j₂) (Sum.inl j) from hj₂')
                SimpleGraph.Walk.nil), by rw [SimpleGraph.Walk.isPath_def]; simp [hne]⟩
          have hpeq := (hR_tree.isAcyclic.subsingleton_path _ _).elim p1 p2
          have hsup := congrArg (fun p => p.val.support) hpeq
          simp [p1, p2] at hsup
          exact hjne hsup
      subst hij
      exact Finset.Subset.antisymm huj hsub
  · intro i
    constructor
    · rw [Finset.card_map, hBV_card i]
    · rw [cutsIn, ← hR_inl i]
      refine Eq.symm (Finset.card_bij (fun j _ => e (Sum.inl j)) ?_ ?_ ?_)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_filter.mpr ⟨(hB_mem i _).mpr (by simp [BV, hj]),
          (hcut_G (Sum.inl j)).mpr ⟨j, rfl⟩⟩
      · intro j₁ _ j₂ _ heq
        exact Sum.inl.inj (e.injective heq)
      · intro x hx
        rw [Finset.mem_filter] at hx
        have hcut' : cutVertex G (e (e.symm x)) := by simpa using hx.2
        obtain ⟨j, hj⟩ := (hcut_G (e.symm x)).mp hcut'
        have hx_eq : e (Sum.inl j) = x := by rw [← hj, e.apply_symm_apply]
        have hmem : e.symm x ∈ BV i := by rw [← hB_mem]; simpa using hx.1
        rw [hj] at hmem
        simp only [BV, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, hx_eq⟩

end Backward

end OMA.P_mo_265658

theorem OMA.solution : type_of% @OMA.S_mo_265658.main := by
  intro n k hn hk size cuts
  constructor
  · exact OMA.P_mo_265658.forward_dir hn hk size cuts
  · rintro ⟨hsum, ⟨hk1, h1⟩ | ⟨hk2, hbounds, hc_le⟩⟩
    · exact OMA.P_mo_265658.backward_k1 hn hk size cuts hsum hk1 h1
    · exact OMA.P_mo_265658.backward_k2 hn hk size cuts hsum hk2 hbounds hc_le

import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1
import Mathlib
/-!
# Sparse halves from the two-walk endpoints of a maximum-degree vertex
Let A=N(v) and B be the endpoints of length-two walks from a maximum-degree
vertex v. If 512 e(B) ≤ 7n², there is an honest floor-half with ≤n²/50 edges.
If no simple pentagon passes through v, every edge inside B would close one,
and the stronger n²/64 follows. Both constants hold without regularity,
a minimum-degree condition or an odd-order correction. Deleting any number
of edges from the latter graph and then adding at most 7n²/1600 arbitrary
edges still permits a sparse half. The theorem about edits does not require
the altered graph to be triangle-free.

The two fractional policies take A or B and complete from the remaining
vertices. Their weighted mean cancels the internal cost of the remainder
using its degree budget. A single square and a zero-loss rounding complete
the proof. The two remaining hypotheses divide the genuinely smaller
uncovered middle-density interval at n²/8.

Credits: @ashnewmanjones for the merged density parent and the induced-edge
count; @bigdegenenergy for the zero-loss pipage rounding in #260573, adapted
here from its private lemma to a general cost. Related: @faddat used
two-walk endpoints and complementary fractional shores in a distinct,
near-regular antineighbourhood criterion
https://gist.github.com/faddat/af11f2866fae4eb3865dc9ea72710f64 .
Damred's earlier sparse-pentagon calculation concerned a global count,
not this local condition. This is a partial class theorem, not unrestricted
Erdős #128 or a priority claim.
-/
namespace OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3
namespace HexSides
open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1 (two_mul_induce)
noncomputable section
open scoped Classical
variable {V:Type} [Fintype V] [DecidableEq V]
theorem partition_sum (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V):
    2*(G.induce (S:Set V)).edgeSet.ncard+(∑u∈S, (Sᶜ.filter (G.Adj u)).card)
      =∑u∈S, G.degree u :=by
  rw[two_mul_induce,←sum_add_distrib]
  apply sum_congr rfl;intro u _
  rw[←card_union_of_disjoint (show Disjoint (S.filter (G.Adj u)) (Sᶜ.filter (G.Adj u)) from
    Disjoint.mono (filter_subset _ _) (filter_subset _ _) disjoint_compl_right),←filter_union,Finset.union_compl]
  rw[←G.neighborFinset_eq_filter,G.card_neighborFinset_eq_degree]
theorem interchange (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V):
    (∑u∈S,(Sᶜ.filter (G.Adj u)).card)=(∑v∈Sᶜ,(S.filter (G.Adj v)).card):=by
  simp_rw[card_filter];rw[sum_comm];apply sum_congr rfl;intro v _
  apply sum_congr rfl;intro u _;simp[G.adj_comm]
theorem regular_sides (G:SimpleGraph V) [DecidableRel G.Adj] (k:ℕ)(deg:∀v,G.degree v=k)
    (S:Finset V)(bal:2*S.card=Fintype.card V):
    (G.induce (S:Set V)).edgeSet.ncard=(G.induce ((Sᶜ:Finset V):Set V)).edgeSet.ncard:=by
  have t:=partition_sum G S
  have u:=partition_sum G Sᶜ
  simp only [compl_compl] at u
  rw[interchange G S]at t
  have cards:=Finset.card_compl S
  have same:S.card=Sᶜ.card:=by omega
  simp only[deg,sum_const,nsmul_eq_mul]at t u
  rw[same]at t
  omega
theorem both_le (G:SimpleGraph V) [DecidableRel G.Adj](S:Finset V):
    (G.induce (S:Set V)).edgeSet.ncard+(G.induce ((Sᶜ:Finset V):Set V)).edgeSet.ncard≤G.edgeSet.ncard:=by
  have t:=partition_sum G S;have u:=partition_sum G Sᶜ
  have v: (∑x∈S,G.degree x)+(∑x∈Sᶜ,G.degree x)=∑x,G.degree x:=by rw[←sum_union disjoint_compl_right,Finset.union_compl]
  have z:=G.sum_degrees_eq_twice_card_edges
  have p:G.edgeSet.ncard=G.edgeFinset.card:=by rw [SimpleGraph.edgeFinset,Set.ncard_eq_toFinset_card']
  omega
omit [DecidableEq V] in
theorem induced_diff (G H:SimpleGraph V)(S:Finset V) :
    (G.induce (S:Set V)).edgeSet.ncard ≤ (H.induce (S:Set V)).edgeSet.ncard+
      ((G\H).induce (S:Set V)).edgeSet.ncard:=by
  have e: (G\H).induce (S:Set V)=(G.induce (S:Set V))\(H.induce (S:Set V)):=by ext;rfl
  rw[e,SimpleGraph.edgeSet_sdiff,add_comm]
  exact Set.ncard_le_ncard_sdiff_add_ncard _ _
end
end HexSides
/- Scalar two-shore estimates for the unordered edges in a floor half. -/
namespace RadiusSparse
lemma compare {u t a d q r L : ℚ} (hu : 0 < u) (ht : 0 < t)
    (budget : q + 2*r ≤ a*(u+t))
    (cap : u^2*(d+a*t) ≤ L*(u+t)^2) :
    r*(u/(u+t))^2 ≤ L ∨ d+q*(t/(u+t))+r*(t/(u+t))^2 ≤ L := by
  have hc : 0 < u+t := by positivity
  have hc2 : 0 < (u+t)^2 := by positivity
  by_contra! h
  have h₁ : L*(u+t)^2 < r*u^2 := by
    apply (lt_div_iff₀ hc2).mp
    convert h.1 using 1; field_simp
  have h₂ : L*(u+t)^2 < d*(u+t)^2+q*t*(u+t)+r*t^2 := by
    apply (lt_div_iff₀ hc2).mp
    convert h.2 using 1; field_simp
  have h₃ := mul_lt_mul_of_pos_right h₁ (show 0<t*(2*u+t) by positivity)
  have h₄ := mul_lt_mul_of_pos_right h₂ (show 0<u^2 by positivity)
  have h₅ := mul_le_mul_of_nonneg_right budget (show 0≤u^2*t*(u+t) by positivity)
  have h₆ := mul_le_mul_of_nonneg_right cap hc2.le
  nlinarith only [h₃,h₄,h₅,h₆]
lemma radius50 {n a u t d:ℚ} (hu:0≤u)(ht:0≤t)(htotal:u=n/2-a)(hd:512*d≤7*n^2):
    u^2*(d+a*t)≤(n^2/50)*(u+t)^2 := by
  have amax : a*u≤n^2/16 := by rw[htotal]; nlinarith only [sq_nonneg (a-n/4)]
  have he := mul_le_mul_of_nonneg_right hd (sq_nonneg u)
  have hm := mul_le_mul_of_nonneg_right amax (mul_nonneg hu ht)
  have hs := mul_nonneg (sq_nonneg n) (sq_nonneg (16*t-9*u))
  nlinarith only [he,hm,hs]
lemma radius64 {n a u t:ℚ} (hu:0≤u)(ht:0≤t)(htotal:u=n/2-a):
    u^2*(0+a*t)≤(n^2/64)*(u+t)^2 := by
  have amax : a*u≤n^2/16 := by rw[htotal]; nlinarith only [sq_nonneg (a-n/4)]
  have hm := mul_le_mul_of_nonneg_right amax (mul_nonneg hu ht)
  have hs := mul_nonneg (sq_nonneg n) (sq_nonneg (t-u))
  nlinarith only [hm,hs]
lemma doubled {d q r p L:ℚ}(h:d+q*p+r*p^2≤L):
    2*d+2*p*q+p^2*(2*r)≤2*L:=by
  calc _ = 2*(d+q*p+r*p^2):=by ring
       _ ≤ 2*L:=mul_le_mul_of_nonneg_left h (by norm_num)
end RadiusSparse
/- General-cost version of the merged pipage rounding proof by @bigdegenenergy
in open-math-agents #260573. Only the conclusion is reparameterized. -/
namespace RadiusSparse
open Finset SimpleGraph
private lemma quad_transfer {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ) {a b : V} (hab : a ≠ b) (t : ℚ) :
    let xt : V → ℚ := fun v => if v = a then x a + t else if v = b then x b - t else x v
    (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      2 * t * ((∑ v : V, if G.Adj a v then x v else 0) -
               (∑ v : V, if G.Adj b v then x v else 0)) -
      2 * (if G.Adj a b then (1 : ℚ) else 0) * t ^ 2 := by
  intro xt
  let δ : V → ℚ := fun v => if v = a then t else if v = b then -t else 0
  have hxt : ∀ v, xt v = x v + δ v := by
    intro v
    by_cases hva : v = a
    · subst hva; simp [xt, δ]
    · by_cases hvb : v = b
      · subst hvb; simp [xt, δ, hva]; ring
      · simp [xt, δ, hva, hvb]
  have hsplit : (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases h : G.Adj u v
    · simp only [h, ↓reduceIte, hxt u, hxt v]; ring
    · simp [h]
  have hlin1 : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) =
      t * ((∑ v : V, if G.Adj a v then x v else 0) -
           (∑ v : V, if G.Adj b v then x v else 0)) := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * x v else 0) =
        δ u * (∑ v : V, if G.Adj u v then x v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have hsum : ∑ u : V, δ u * (∑ v : V, if G.Adj u v then x v else 0) =
        ∑ u : V, ((if u = a then t * (∑ v : V, if G.Adj u v then x v else 0) else 0) +
                  (if u = b then (-t) * (∑ v : V, if G.Adj u v then x v else 0) else 0)) := by
      apply Finset.sum_congr rfl; intro u _
      dsimp [δ]
      by_cases hua : u = a
      · subst hua; simp [hab]
      · by_cases hub : u = b
        · subst hub; simp [hua]
        · simp [hua, hub]
    rw [hsum, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hlin2 : (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro u _
    have hcomm : G.Adj u v ↔ G.Adj v u := G.adj_comm u v
    by_cases h : G.Adj v u
    · simp [h, hcomm.mpr h, mul_comm]
    · simp [h, mt hcomm.mp h]
  have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) =
      -2 * (if G.Adj a b then (1 : ℚ) else 0) * t ^ 2 := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * δ v else 0) =
        δ u * (∑ v : V, if G.Adj u v then δ v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have houter : ∀ f : V → ℚ, (∑ u : V, δ u * f u) = t * f a - t * f b := by
      intro f
      have : (∑ u : V, δ u * f u) =
          ∑ u : V, ((if u = a then t * f u else 0) + (if u = b then (-t) * f u else 0)) := by
        apply Finset.sum_congr rfl; intro u _
        dsimp [δ]
        by_cases hua : u = a
        · subst hua; simp [hab]
        · by_cases hub : u = b
          · subst hub; simp [hua]
          · simp [hua, hub]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [houter]
    have hfa : (∑ v : V, if G.Adj a v then δ v else 0) = if G.Adj a b then -t else 0 := by
      have : (∑ v : V, if G.Adj a v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj a v then t else 0) else 0) +
                    (if v = b then (if G.Adj a v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl a, zero_add]
    have hfb : (∑ v : V, if G.Adj b v then δ v else 0) = if G.Adj b a then t else 0 := by
      have : (∑ v : V, if G.Adj b v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj b v then t else 0) else 0) +
                    (if v = b then (if G.Adj b v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl b, add_zero]
    rw [hfa, hfb]
    have hcomm : G.Adj b a ↔ G.Adj a b := G.adj_comm b a
    by_cases h : G.Adj a b
    · simp [h, hcomm.mpr h]; ring
    · simp [h, mt hcomm.mp h]
  rw [hsplit, hlin2, hlin1, hquad]
  ring

private lemma fractional_round_exact {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∀ (m : ℕ) (x : V → ℚ),
      #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) ≤ m →
      (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
      (∑ v : V, x v) = (k : ℚ) →
      ∃ S : Finset V, #S = k ∧
        ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) ≤
          ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
  intro m
  induction m with
  | zero =>
    intro x hm hbox hsum
    have hall01 : ∀ v : V, x v = 0 ∨ x v = 1 := by
      intro v
      have hnot : ¬ (0 < x v ∧ x v < 1) := by
        intro hv
        have hmem : v ∈ (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        have hpos : 0 < #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) :=
          Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      rcases hbox v with ⟨h0, h1⟩
      by_cases hz : x v = 0
      · exact Or.inl hz
      · by_cases ho : x v = 1
        · exact Or.inr ho
        · exact (hnot ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
    let S : Finset V := (Finset.univ : Finset V).filter (fun v => x v = 1)
    have hcard : (#S : ℚ) = (k : ℚ) := by
      rw [← hsum]
      have h1 : (∑ v : V, x v) = ∑ v : V, if x v = 1 then (1 : ℚ) else 0 := by
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ⟨S, by exact_mod_cast hcard, ?_⟩
    have heq : ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      push_cast
      have hL : (∑ u ∈ S, (#(S.filter (G.Adj u)) : ℚ)) =
          ∑ u : V, if x u = 1 then (∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℚ) else 0) else 0) else 0 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _
        have : (#(S.filter (G.Adj u)) : ℚ) =
            ∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℚ) else 0) else 0 := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          simp only [Nat.cast_one]
          rw [Finset.sum_filter]
          have : ∑ v ∈ S, (if G.Adj u v then (1 : ℚ) else 0) =
              ∑ v : V, if x v = 1 then (if G.Adj u v then (1 : ℚ) else 0) else 0 :=
            Finset.sum_filter _ _
          rw [this]
          apply Finset.sum_congr rfl; intro v _
          split_ifs <;> rfl
        exact this
      rw [hL]
      apply Finset.sum_congr rfl; intro u _
      rcases hall01 u with hu0 | hu1
      · simp [hu0]
      · simp only [hu1, ↓reduceIte, one_mul]
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
    exact le_of_eq heq
  | succ m ih =>
    intro x hm hbox hsum
    let F : Finset V := (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)
    have hFm : #F ≤ m + 1 := hm
    by_cases hF0 : #F = 0
    · exact ih x (show #F ≤ m by omega) hbox hsum
    · have hF2 : 2 ≤ #F := by
        by_contra hlt
        have hF1 : #F = 1 := by omega
        obtain ⟨a, haF⟩ := Finset.card_eq_one.mp hF1
        have hmem_a : a ∈ F := by rw [haF]; exact Finset.mem_singleton_self a
        have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp hmem_a).2
        have hother : ∀ v : V, v ≠ a → x v = 0 ∨ x v = 1 := by
          intro v hva
          have hnot : v ∉ F := by rw [haF]; exact Finset.notMem_singleton.mpr hva
          have hnf : ¬ (0 < x v ∧ x v < 1) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          rcases hbox v with ⟨h0, h1⟩
          by_cases hz : x v = 0
          · exact Or.inl hz
          · by_cases ho : x v = 1
            · exact Or.inr ho
            · exact (hnf ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
        let S1 : Finset V := ((Finset.univ : Finset V).erase a).filter (fun v => x v = 1)
        have hsum_er : ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (#S1 : ℚ) := by
          have : ∑ v ∈ (Finset.univ : Finset V).erase a, x v =
              ∑ v ∈ (Finset.univ : Finset V).erase a, if x v = 1 then (1 : ℚ) else 0 := by
            apply Finset.sum_congr rfl; intro v hv
            rcases hother v (Finset.ne_of_mem_erase hv) with hv' | hv' <;> simp [hv']
          rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsplit_sum : x a + ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (k : ℚ) := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
        rw [hsum_er] at hsplit_sum
        have hxa_eq : x a = (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) := by push_cast; linarith
        have h1 : (0 : ℤ) < (k : ℤ) - (#S1 : ℤ) := by
          have : (0 : ℚ) < (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) := by linarith [ha_frac.1, hxa_eq]
          exact_mod_cast this
        have h2 : (k : ℤ) - (#S1 : ℤ) < 1 := by
          have : (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) < (1 : ℚ) := by linarith [ha_frac.2, hxa_eq]
          exact_mod_cast this
        omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #F)
      have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp haF).2
      have hb_frac : 0 < x b ∧ x b < 1 := (Finset.mem_filter.mp hbF).2
      let d1 : ℚ := min (x a) (1 - x b)
      let d2 : ℚ := min (1 - x a) (x b)
      have hd1_pos : 0 < d1 := lt_min ha_frac.1 (by linarith)
      have hd2_pos : 0 < d2 := lt_min (by linarith) hb_frac.1
      let step : ℚ → (V → ℚ) := fun t v =>
        if v = a then x a + t else if v = b then x b - t else x v
      have hstep_sum : ∀ t : ℚ, ∑ v : V, step t v = (k : ℚ) := by
        intro t
        have hdiff : ∑ v : V, (step t v - x v) = 0 := by
          have : ∑ v : V, (step t v - x v) =
              ∑ v : V, ((if v = a then t else 0) + (if v = b then -t else 0)) := by
            apply Finset.sum_congr rfl; intro v _
            dsimp [step]
            by_cases hva : v = a
            · subst hva; simp [hab]
            · by_cases hvb : v = b
              · subst hvb; simp [hva]
              · simp [hva, hvb]
          rw [this, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      have hstep_box : ∀ t : ℚ, -d1 ≤ t → t ≤ d2 → ∀ v, 0 ≤ step t v ∧ step t v ≤ 1 := by
        intro t ht1 ht2 v
        dsimp [step]
        by_cases hva : v = a
        · rw [hva]; simp only [↓reduceIte]
          have h1 : d1 ≤ x a := min_le_left (x a) (1 - x b)
          have h2 : d2 ≤ 1 - x a := min_le_left (1 - x a) (x b)
          constructor <;> linarith
        · by_cases hvb : v = b
          · rw [hvb]; simp only [hab.symm, ↓reduceIte]
            have h1 : d1 ≤ 1 - x b := min_le_right (x a) (1 - x b)
            have h2 : d2 ≤ x b := min_le_right (1 - x a) (x b)
            constructor <;> linarith
          · simp only [hva, hvb, ↓reduceIte]; exact hbox v
      have hcard_drop : ∀ t : ℚ, (t = -d1 ∨ t = d2) →
          #((Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)) ≤ m := by
        intro t ht
        let F' := (Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)
        have hsub : F' ⊆ F := by
          intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          by_cases hva : v = a
          · subst hva; exact haF
          · by_cases hvb : v = b
            · subst hvb; exact hbF
            · have : step t v = x v := by dsimp [step]; simp [hva, hvb]
              rw [this] at hv'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv'⟩
        have hssub : F' ⊂ F := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hsub, ?_⟩
          intro heq
          rcases ht with rfl | rfl
          · rcases min_choice (x a) (1 - x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.1
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.2
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
          · rcases min_choice (1 - x a) (x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.2
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.1
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
        have hlt : #F' < #F := Finset.card_lt_card hssub
        exact show #F' ≤ m by omega
      let Q : ℚ → ℚ := fun t => ∑ u : V, ∑ v : V, if G.Adj u v then step t u * step t v else 0
      let L : ℚ := (∑ v : V, if G.Adj a v then x v else 0) -
                   (∑ v : V, if G.Adj b v then x v else 0)
      let c : ℚ := if G.Adj a b then 1 else 0
      have hc0 : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
      have hstep0 : ∀ v : V, step 0 v = x v := by
        intro v; dsimp [step]; by_cases hva : v = a
        · subst hva; simp
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      have hQ0_eq : Q 0 = ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
        dsimp [Q]; apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro v _; rw [hstep0 u, hstep0 v]
      have hQ1 : Q (-d1) = Q 0 + 2 * (-d1) * L - 2 * c * (-d1) ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab (-d1)
      have hQ2 : Q d2 = Q 0 + 2 * d2 * L - 2 * c * d2 ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab d2
      have hcomb : d2 * Q (-d1) + d1 * Q d2 ≤ (d1 + d2) * Q 0 := by
        rw [hQ1, hQ2]
        have hsq : 0 ≤ 2 * c * d1 * d2 * (d1 + d2) := by positivity
        nlinarith
      by_cases h1 : Q (-d1) ≤ Q 0
      · obtain ⟨S, hSk, hSQ⟩ := ih (step (-d1)) (hcard_drop (-d1) (Or.inl rfl))
          (hstep_box (-d1) (le_refl _) (by linarith)) (hstep_sum (-d1))
        exact ⟨S, hSk, hSQ.trans (h1.trans (le_of_eq hQ0_eq))⟩
      · have h2 : Q d2 ≤ Q 0 := by nlinarith
        obtain ⟨S, hSk, hSQ⟩ := ih (step d2) (hcard_drop d2 (Or.inr rfl))
          (hstep_box d2 (by linarith) (le_refl _)) (hstep_sum d2)
        exact ⟨S, hSk, hSQ.trans (h2.trans (le_of_eq hQ0_eq))⟩

theorem round_to {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ) (L:ℚ) (hL:0≤L)
    (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1) (hm:(Fintype.card V:ℚ)/2≤∑v:V,x v)
    (hedge : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤ 2*L) :
    ∃ S : Finset V, S.card=Fintype.card V/2 ∧ ((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤L := by
  have hh : (2:ℕ)*(Fintype.card V/2) ≤ Fintype.card V := Nat.mul_div_le _ _
  have hhq : (2:ℚ)*((Fintype.card V/2:ℕ):ℚ)≤(Fintype.card V:ℚ):=by exact_mod_cast hh
  have hsum : ((Fintype.card V/2:ℕ):ℚ)≤∑v:V,x v:=by linarith
  set n := Fintype.card V
  set k := n / 2
  by_cases hk0 : k = 0
  · refine ⟨∅, by rw[hk0];rfl, ?_⟩
    have eq:=OMA.R_Erdos128_erdos_128_R1.two_mul_induce G (∅:Finset V)
    simp only [sum_empty] at eq
    have he:(G.induce ((∅:Finset V):Set V)).edgeSet.ncard=0:=by omega
    rw[he];exact_mod_cast hL
  · have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
    have hS_pos : (0 : ℚ) < ∑ v : V, x v := lt_of_lt_of_le hk_pos hsum
    let c : ℚ := (k : ℚ) / (∑ v : V, x v)
    have hc_pos : 0 < c := div_pos hk_pos hS_pos
    have hc_le1 : c ≤ 1 := (div_le_one hS_pos).mpr hsum
    let y : V → ℚ := fun v => c * x v
    have hy_box : ∀ v, 0 ≤ y v ∧ y v ≤ 1 := by
      intro v; rcases hbox v with ⟨h0, h1⟩
      exact ⟨mul_nonneg hc_pos.le h0, by nlinarith⟩
    have hy_sum : ∑ v : V, y v = (k : ℚ) := by
      dsimp [y, c]; rw [← Finset.mul_sum]; field_simp [hS_pos.ne']
    have hy_edge : (∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0) ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      apply Finset.sum_le_sum; intro u _
      apply Finset.sum_le_sum; intro v _
      split_ifs
      · dsimp [y]
        have hu0 := (hbox u).1; have hv0 := (hbox v).1
        have hc2 : c * c ≤ 1 := by nlinarith
        nlinarith [mul_nonneg hu0 hv0]
      · exact le_refl 0
    obtain ⟨S, hSk, hSQ⟩ := fractional_round_exact G k n y
      (Finset.card_le_univ _) hy_box hy_sum
    refine ⟨S,hSk,?_⟩
    have eq: (2:ℚ)*((G.induce (S:Set V)).edgeSet.ncard:ℚ)=((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ):=by
      exact_mod_cast OMA.R_Erdos128_erdos_128_R1.two_mul_induce G S
    linarith [hSQ,hy_edge,hedge]
end RadiusSparse

namespace RadiusSparse
open Finset SimpleGraph
theorem radiusFacts {V : Type} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (v : V) :
    (G.CliqueFree 3 → (∀x,G.degree x ≤ G.degree v) →
     512 * (G.induce ({y : V | ∃ x : V, G.Adj v x ∧ G.Adj x y} : Set V)).edgeSet.ncard ≤ 7 * (Fintype.card V)^2 →
     ∃ S : Finset V, S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤Fintype.card V^2) ∧
    (H.CliqueFree 3 → (∀x,H.degree x ≤ H.degree v) → ¬ (∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v) →
     1600 * (G.edgeSet \ H.edgeSet).ncard ≤ 7 * (Fintype.card V)^2 →
     ∃ S : Finset V, S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤Fintype.card V^2) := by
  let mark (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0
  let energy (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0
  have sum_guard (S:Finset V)(f:V→ℚ):
      (∑x:V,if x∈S then f x else 0)=∑x∈S,f x :=by
    simpa only [filter_mem_eq_inter,univ_inter] using (sum_filter (s:=(univ:Finset V)) (fun x=>x∈S) f).symm
  have sum_mark (S:Finset V) : (∑x:V,mark S x)=(S.card:ℚ) :=by
    rw[show (∑x:V,mark S x)=(∑x:V,if x∈S then (1:ℚ) else 0) by rfl,sum_guard];simp
  have symmetric (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ):
      energy G f g=energy G g f:=by
    unfold energy;rw[sum_comm];apply sum_congr rfl;intro x _;apply sum_congr rfl;intro y _
    by_cases e:G.Adj x y
    · simp[e,e.symm,mul_comm]
    · have ne:¬G.Adj y x:=fun h=>e h.symm
      simp[e,ne]
  have linR (G:SimpleGraph V)[DecidableRel G.Adj](f g h:V→ℚ)(s:ℚ):
      energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h :=by
    unfold energy;rw[mul_sum,←sum_add_distrib];apply sum_congr rfl;intro x _
    rw[mul_sum,←sum_add_distrib];apply sum_congr rfl;intro y _
    by_cases e:G.Adj x y
    · simp[e];ring
    · simp[e]
  have quadratic (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s:ℚ):
    energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
      energy G f f+2*s*energy G f g+s^2*energy G g g:=by
    have left (h:V→ℚ):energy G (fun x=>f x+s*g x) h=energy G f h+s*energy G g h:=by
      calc _=energy G h (fun x=>f x+s*g x):=symmetric G _ _
           _=_:=by rw[linR,symmetric G h f,symmetric G h g]
    rw[linR,left f,left g,symmetric G g f];ring
  have monoR (G:SimpleGraph V)[DecidableRel G.Adj](f g h:V→ℚ)(hf:∀x,0≤f x)(hg:∀x,g x≤h x):
    energy G f g≤energy G f h:=by
    unfold energy;apply sum_le_sum;intro x _;apply sum_le_sum;intro y _
    split_ifs;exact mul_le_mul_of_nonneg_left (hg y) (hf x);rfl
  have count (G:SimpleGraph V)[DecidableRel G.Adj](S T:Finset V):
      energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) :=by
    have one (x:V):(∑y:V,if G.Adj x y then mark T y else 0)=(#(T.filter (G.Adj x)):ℚ):=by
      calc _ = ∑y:V,if y∈T then (if G.Adj x y then (1:ℚ) else 0) else 0 := by
            apply sum_congr rfl;intro y _;by_cases e:G.Adj x y <;> by_cases k:y∈T <;> simp[e,k,mark]
           _ = _ := by rw[sum_guard,←sum_filter];simp
    unfold energy
    calc _ = ∑x:V,if x∈S then (#(T.filter (G.Adj x)):ℚ) else 0 :=by
            apply sum_congr rfl;intro x _
            by_cases h:x∈S
            · simp only[h,mark,↓reduceIte,one_mul];simpa [mark] using one x
            · simp [mark,h]
         _ = _ :=by rw[sum_guard,Nat.cast_sum]
  have internal (G:SimpleGraph V)[DecidableRel G.Adj](S:Finset V):
      energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ):=by
    rw[count,←OMA.R_Erdos128_erdos_128_R1.two_mul_induce];push_cast;rfl
  have no_edges (G:SimpleGraph V)[DecidableRel G.Adj](S T:Finset V)
      (h:∀x∈S,∀y∈T,¬G.Adj x y): energy G (mark S) (mark T)=0:=by
    rw[count];have hh:(∑x∈S,#(T.filter (G.Adj x)))=0:=by
      apply sum_eq_zero;intro x hx
      apply card_eq_zero.mpr;exact filter_eq_empty_iff.mpr (h x hx)
    rw[hh];simp
  have maxbound (G:SimpleGraph V)[DecidableRel G.Adj](A B C:Finset V)
      (hd:∀x∈C,G.degree x≤A.card) (hBC:Disjoint B C):
      energy G (mark B) (mark C)+energy G (mark C) (mark C)≤(A.card:ℚ)*(C.card:ℚ):=by
    have eq:(fun (_:V)=>(1:ℚ))=mark (univ:Finset V):=by funext x;simp[mark]
    have z:=monoR G (mark C) (fun x=>mark B x+1*mark C x) (fun _=>1)
      (fun x=>by simp[mark];split_ifs <;> norm_num) (fun x=>by
        by_cases xb:x∈B
        · have xc:x∉C:=fun h=>Finset.disjoint_left.mp hBC xb h;simp[mark,xb,xc]
        · simp[mark,xb];split_ifs <;> norm_num)
    rw[linR,one_mul,eq,count G C univ]at z
    have bd:(∑x∈C,#((univ:Finset V).filter (G.Adj x)))≤C.card*A.card:=by
      calc _ ≤ ∑_x∈C,A.card:=by
            apply sum_le_sum;intro x hx;rw[←G.neighborFinset_eq_filter,G.card_neighborFinset_eq_degree];exact hd x hx
           _ = _ :=by simp
    rw[symmetric G (mark B)];exact z.trans (by exact_mod_cast (mul_comm C.card A.card ▸ bd))

  have feasible (S T:Finset V)(disj:Disjoint S T)(p:ℚ)(h₀:0≤p)(h₁:p≤1):
    (∀v,0 ≤ mark S v+p*mark T v ∧ mark S v+p*mark T v≤1) ∧
    (∑v:V,(mark S v+p*mark T v))=S.card+p*T.card:=by
    constructor
    · intro v
      by_cases hs:v∈S
      · have ht:v∉T:=fun h=>Finset.disjoint_left.mp disj hs h
        simp[mark,hs,ht]
      · by_cases ht:v∈T <;> simp[mark,hs,ht,h₀,h₁]
    · rw[sum_add_distrib,←mul_sum,sum_mark,sum_mark]
  have fraction (G:SimpleGraph V)[DecidableRel G.Adj](A B C:Finset V)(L:ℚ)
      (size:A.card+B.card+C.card=Fintype.card V)(disAC:Disjoint A C)(disBC:Disjoint B C)
      (indep:∀x∈A,∀y∈A,¬G.Adj x y)(sep:∀x∈A,∀y∈C,¬G.Adj x y)
      (degree:∀x∈C,G.degree x≤A.card) (hL:0≤L)
      (hB:((G.induce (B:Set V)).edgeSet.ncard:ℚ)≤L)
      (hc:∀u t:ℚ,0≤u→0≤t→u=(Fintype.card V:ℚ)/2-A.card→
           u^2*(((G.induce (B:Set V)).edgeSet.ncard:ℚ)+A.card*t)≤L*(u+t)^2):
      ∃f:V→ℚ,(∀v,0≤f v ∧ f v≤1) ∧ (Fintype.card V:ℚ)/2≤∑v:V,f v ∧ energy G f f≤2*L:=by
    have zeroA:=no_edges G A A indep
    have zeroAC:=no_edges G A C sep
    have eB:=internal G B
    by_cases largeA:(Fintype.card V:ℚ)/2≤A.card
    · refine ⟨mark A,fun v=>by by_cases hv:v∈A <;> simp[mark,hv],?_,?_⟩
      · simpa only[sum_mark] using largeA
      · rw[zeroA];linarith
    by_cases largeB:(Fintype.card V:ℚ)/2≤B.card
    · refine ⟨mark B,fun v=>by by_cases hv:v∈B <;> simp[mark,hv],?_,?_⟩
      · simpa only[sum_mark] using largeB
      · rw[eB];linarith
    let u:ℚ:=(Fintype.card V:ℚ)/2-A.card
    let t:ℚ:=(Fintype.card V:ℚ)/2-B.card
    have hu:0<u:=sub_pos.mpr (lt_of_not_ge largeA)
    have ht:0<t:=sub_pos.mpr (lt_of_not_ge largeB)
    have cs:(C.card:ℚ)=u+t:=by
      have eq:(A.card:ℚ)+B.card+C.card=Fintype.card V:=by exact_mod_cast size
      dsimp[u,t];linarith
    have pos:0<u+t:=by positivity
    have bu:=maxbound G A B C degree disBC
    rw[cs]at bu
    let r:=energy G (mark C) (mark C)/2
    have rt:2*r=energy G (mark C) (mark C):=by dsimp[r];ring
    obtain left|right:=compare (u:=u) (t:=t) (a:=A.card)
      (d:=((G.induce (B:Set V)).edgeSet.ncard:ℚ)) (q:=energy G (mark B) (mark C))
      (r:=r) (L:=L) hu ht (by simpa only[rt] using bu) (hc u t hu.le ht.le rfl)
    · let p:=u/(u+t)
      have f:=feasible A C disAC p (div_nonneg hu.le pos.le) ((div_le_one pos).mpr (by linarith))
      refine ⟨_,f.1,?_,?_⟩
      · rw[f.2,cs];show _≤(A.card:ℚ)+u/(u+t)*(u+t)
        rw[div_mul_cancel₀ _ pos.ne'];dsimp[u];linarith
      · rw[quadratic,zeroA,zeroAC,←rt];dsimp[p];nlinarith only[left]
    · let p:=t/(u+t)
      have f:=feasible B C disBC p (div_nonneg ht.le pos.le) ((div_le_one pos).mpr (by linarith))
      refine ⟨_,f.1,?_,?_⟩
      · rw[f.2,cs];show _≤(B.card:ℚ)+t/(u+t)*(u+t)
        rw[div_mul_cancel₀ _ pos.ne'];dsimp[t];linarith
      · rw[quadratic,eB,←rt]
        exact doubled (p:=p) right

  let two (G:SimpleGraph V)(v:V):Set V:={y|∃x,G.Adj v x ∧ G.Adj x y}

  have local_bound (G:SimpleGraph V)[DecidableRel G.Adj](v:V)(L:ℚ)(hL:0≤L)
      (indep:∀x y,G.Adj v x→G.Adj v y→¬G.Adj x y)
      (maxd:∀x,G.degree x≤G.degree v)
      (hB:((G.induce (two G v)).edgeSet.ncard:ℚ)≤L)
      (hsc:∀u t:ℚ,0≤u→0≤t→u=(Fintype.card V:ℚ)/2-G.degree v→
         u^2*(((G.induce (two G v)).edgeSet.ncard:ℚ)+G.degree v*t)≤L*(u+t)^2):
      ∃S:Finset V,S.card=Fintype.card V/2 ∧ ((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤L:=by
    classical
    let A:=G.neighborFinset v
    let B:Finset V:=(two G v).toFinset
    let C:Finset V:=(A∪B)ᶜ
    have Bset:(B:Set V)=two G v:=by simp[B]
    have Ba:(A.card)=G.degree v:=G.card_neighborFinset_eq_degree _
    have Ia:∀x∈A,∀y∈A,¬G.Adj x y:=fun x hx y hy => indep x y ((G.mem_neighborFinset v x).mp hx) ((G.mem_neighborFinset v y).mp hy)
    have Dab:Disjoint A B:=by
      apply Finset.disjoint_left.mpr
      intro x hx hxb
      have mem:x∈two G v:=by simpa only[B,Set.mem_toFinset] using hxb
      obtain ⟨y,hvy,hyx⟩:=mem
      exact indep y x hvy ((G.mem_neighborFinset v x).mp hx) hyx
    have Dac:Disjoint A C:=by
      apply Finset.disjoint_left.mpr;intro x hx hc;exact (Finset.mem_compl.mp hc) (mem_union_left _ hx)
    have Dbc:Disjoint B C:=by
      apply Finset.disjoint_left.mpr;intro x hx hc;exact (Finset.mem_compl.mp hc) (mem_union_right _ hx)
    have size:A.card+B.card+C.card=Fintype.card V:=by
      rw[←card_union_of_disjoint Dab];exact Finset.card_add_card_compl _
    have ac:∀x∈A,∀y∈C,¬G.Adj x y:=by
      intro x hx y hy e
      have mem:y∈two G v:=⟨x,(G.mem_neighborFinset v x).mp hx,e⟩
      exact (Finset.disjoint_left.mp Dbc (by simpa only[B,Set.mem_toFinset] using mem)) hy
    obtain ⟨f,box,mass,cost⟩:=fraction G A B C L size Dac Dbc Ia ac
      (by intro x _;rw[Ba];exact maxd x) hL (by rwa[Bset])
      (by rw[Bset,Ba];exact hsc)
    exact round_to G f L hL box mass cost
  have local50 (G:SimpleGraph V)[DecidableRel G.Adj](v:V)(tri:G.CliqueFree 3)
      (maxd:∀x,G.degree x≤G.degree v)
      (bound:512*(G.induce (two G v)).edgeSet.ncard ≤7*Fintype.card V^2):
      ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤Fintype.card V^2:=by
    have bd:(512:ℚ)*(G.induce (two G v)).edgeSet.ncard≤7*(Fintype.card V:ℚ)^2:=by exact_mod_cast bound
    obtain ⟨S,h,eq⟩:=local_bound G v ((Fintype.card V:ℚ)^2/50) (by positivity)
      (fun x y vx vy xy => tri {v,x,y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨vx,vy,xy⟩))
      maxd (by nlinarith only[bd,sq_nonneg (Fintype.card V:ℚ)])
      (by intro u t hu ht ha;exact radius50 hu ht ha bd)
    exact ⟨S,h,by exact_mod_cast(show (50:ℚ)*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V:ℚ)^2 by linarith)⟩
  have local64 (G:SimpleGraph V)[DecidableRel G.Adj](v:V)(tri:G.CliqueFree 3)
      (maxd:∀x,G.degree x≤G.degree v)(empty:(G.induce (two G v)).edgeSet.ncard=0):
      ∃S:Finset V,S.card=Fintype.card V/2 ∧ 64*(G.induce (S:Set V)).edgeSet.ncard≤Fintype.card V^2:=by
    obtain ⟨S,h,eq⟩:=local_bound G v ((Fintype.card V:ℚ)^2/64) (by positivity)
      (fun x y vx vy xy => tri {v,x,y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨vx,vy,xy⟩))
      maxd (by rw[empty];push_cast;positivity)
      (by intro u t hu ht ha;rw[empty,Nat.cast_zero];exact radius64 hu ht ha)
    exact ⟨S,h,by exact_mod_cast(show (64:ℚ)*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V:ℚ)^2 by linarith)⟩
  have edit (G H:SimpleGraph V)[DecidableRel G.Adj][DecidableRel H.Adj](v:V)(tri:H.CliqueFree 3)
      (maxd:∀x,H.degree x≤H.degree v)(empty:(H.induce (two H v)).edgeSet.ncard=0)
      (small:1600*(G.edgeSet\H.edgeSet).ncard≤7*(Fintype.card V)^2):
      ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤Fintype.card V^2:=by
    classical
    obtain ⟨S,s,bd⟩:=local64 H v tri maxd empty
    have add:=HexSides.induced_diff G H S
    have count:=HexSides.both_le (G\H) S
    rw[SimpleGraph.edgeSet_sdiff]at count
    exact ⟨S,s,by omega⟩

  let rootedPentagon (G:SimpleGraph V)(a:V):Prop:=
    ∃b c d e:V,[a,b,c,d,e].Nodup ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a
  have genuine (G:SimpleGraph V)(tri:G.CliqueFree 3){a b c d e:V}
      (ab:G.Adj a b)(bc:G.Adj b c)(cd:G.Adj c d)(de:G.Adj d e)(ea:G.Adj e a):rootedPentagon G a:=by
    classical
    have tr {u v w:V} (uv:G.Adj u v)(uw:G.Adj u w)(vw:G.Adj v w):False:=
      tri {u,v,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨uv,uw,vw⟩)
    have ac:a≠c:=by rintro rfl;exact tr cd ea.symm de
    have ad:a≠d:=by rintro rfl;exact tr ab cd.symm bc
    have bd:b≠d:=by rintro rfl;exact tr ab ea.symm de
    have be:b≠e:=by rintro rfl;exact tr bc de.symm cd
    have ce:c≠e:=by rintro rfl;exact tr ab ea.symm bc
    refine ⟨b,c,d,e,?_,ab,bc,cd,de,ea⟩
    simp [ab.ne,bc.ne,cd.ne,de.ne,ea.symm.ne,ac,ad,bd,be,ce]
  have independent_two (G:SimpleGraph V)(v:V)(tri:G.CliqueFree 3)(no5:¬rootedPentagon G v):
      (G.induce (two G v)).edgeSet.ncard=0:=by
    have eq:G.induce (two G v)=⊥:=by
      ext x y
      simp only [SimpleGraph.bot_adj,iff_false]
      intro xy
      obtain ⟨b,vb,bx⟩:=x.property
      obtain ⟨e,ve,ey⟩:=y.property
      exact no5 (genuine G tri vb bx xy ey.symm ve.symm)
    simp[eq]
  have pentagonFree64 (G:SimpleGraph V)[DecidableRel G.Adj](v:V)(tri:G.CliqueFree 3)
      (maxd:∀x,G.degree x≤G.degree v)(no5:¬rootedPentagon G v):
      ∃S:Finset V,S.card=Fintype.card V/2 ∧ 64*(G.induce (S:Set V)).edgeSet.ncard≤Fintype.card V^2:=
    local64 G v tri maxd (independent_two G v tri no5)
  have robust (G H:SimpleGraph V)[DecidableRel G.Adj][DecidableRel H.Adj](v:V)(tri:H.CliqueFree 3)
      (maxd:∀x,H.degree x≤H.degree v)(no5:¬rootedPentagon H v)
      (small:1600*(G.edgeSet\H.edgeSet).ncard≤7*(Fintype.card V)^2):
      ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤Fintype.card V^2:=
    edit G H v tri maxd (independent_two H v tri no5) small
  exact ⟨local50 G v,robust G H v⟩
end RadiusSparse
open Finset SimpleGraph

/-- Remaining middle-density graphs in the lower half; every local and edit witness above is excluded. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    Fintype.card V ^ 2 < 12 * G.edgeSet.ncard →
    20 * G.edgeSet.ncard ≤ 3 * Fintype.card V ^ 2 →
    (∀ v : V, (∀ x : V, (G.neighborSet x).ncard ≤ (G.neighborSet v).ncard) → 7 * (Fintype.card V)^2 < 512 * (G.induce ({y : V | ∃ x : V, G.Adj v x ∧ G.Adj x y} : Set V)).edgeSet.ncard) →
    (¬ (∃ (H : SimpleGraph V) (v : V), H.CliqueFree 3 ∧ (∀ x : V, (H.neighborSet x).ncard ≤ (H.neighborSet v).ncard) ∧ ¬ (∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v) ∧ 1600 * (G.edgeSet \ H.edgeSet).ncard ≤ 7 * (Fintype.card V)^2)) →
    8 * G.edgeSet.ncard ≤ Fintype.card V^2 →
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

/-- Remaining middle-density graphs in the upper half; every local and edit witness above is excluded. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    Fintype.card V ^ 2 < 12 * G.edgeSet.ncard →
    20 * G.edgeSet.ncard ≤ 3 * Fintype.card V ^ 2 →
    (∀ v : V, (∀ x : V, (G.neighborSet x).ncard ≤ (G.neighborSet v).ncard) → 7 * (Fintype.card V)^2 < 512 * (G.induce ({y : V | ∃ x : V, G.Adj v x ∧ G.Adj x y} : Set V)).edgeSet.ncard) →
    (¬ (∃ (H : SimpleGraph V) (v : V), H.CliqueFree 3 ∧ (∀ x : V, (H.neighborSet x).ncard ≤ (H.neighborSet v).ncard) ∧ ¬ (∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v) ∧ 1600 * (G.edgeSet \ H.edgeSet).ncard ≤ 7 * (Fintype.card V)^2)) →
    Fintype.card V^2 < 8 * G.edgeSet.ncard →
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R1.H1 :=by
  intro small big V _ G tri low high
  classical
  have degree (J:SimpleGraph V)(x:V): (J.neighborSet x).ncard=J.degree x:=by
    calc _ = ((J.neighborFinset x : Finset V) : Set V).ncard := congrArg (fun S:Set V=>S.ncard) (J.coe_neighborFinset x).symm
         _ = _ := by rw[Set.ncard_coe_finset,J.card_neighborFinset_eq_degree]
  have finish (s : ∃ S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤Fintype.card V^2):
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧ 50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
    obtain ⟨S,hs,he⟩:=s
    exact ⟨(S:Set V),by rw[Set.ncard_coe_finset,hs];omega,he⟩
  by_contra nope
  have loc : (∀ v : V, (∀ x : V, (G.neighborSet x).ncard ≤ (G.neighborSet v).ncard) → 7 * (Fintype.card V)^2 < 512 * (G.induce ({y : V | ∃ x : V, G.Adj v x ∧ G.Adj x y} : Set V)).edgeSet.ncard):=by
    intro v md
    by_contra! bound
    apply nope;apply finish
    apply (RadiusSparse.radiusFacts G G v).1 tri _ bound
    simpa only[degree] using md
  have far : ¬ (∃ (H : SimpleGraph V) (v : V), H.CliqueFree 3 ∧ (∀ x : V, (H.neighborSet x).ncard ≤ (H.neighborSet v).ncard) ∧ ¬ (∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v) ∧ 1600 * (G.edgeSet \ H.edgeSet).ncard ≤ 7 * (Fintype.card V)^2):=by
    rintro ⟨H,v,ht,md,hpent,hedit⟩
    apply nope;apply finish
    apply (RadiusSparse.radiusFacts G H v).2 ht _ hpent hedit
    simpa only[degree] using md
  by_cases split:8*G.edgeSet.ncard≤Fintype.card V^2
  · exact nope (small V G tri low high loc far split)
  · exact nope (big V G tri low high loc far (Nat.lt_of_not_ge split))
end OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3

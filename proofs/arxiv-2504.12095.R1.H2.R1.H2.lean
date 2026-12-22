import OMAReductions.R_arxiv_2504_12095_R1_H2_R1
import Mathlib

-- Credit: @mjkang-estrella
/-!
The three-edge cut in a cubic two-factor Hamiltonian bipartite graph.
We contract either shore, extend each two-factor by a complementary
choice on the opposite shore, and recover the graph as a star product.
The proof uses the small-cut lemma from @ArneDeutsch and the order
congruence argument of @bigdegenenergy reproduced below.
For background see Gorsky, Johanni and Wiederrecht, arXiv:2408.08128.
-/

namespace CutContraction

-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b75358ad42fa45ed47359f7af39c1631f9a46f8b/proofs/arxiv-2504.12095.R1.H1.lean
-- The matching and permutation-sign proof of the order congruence.
-- The first matching lemmas are already in the imported reduction.
open Classical in
noncomputable def matchingEquiv {n : ℕ} {G : SimpleGraph (Fin n)}
    {s t : Set (Fin n)} (hbip : G.IsBipartiteWith s t)
    {P : SimpleGraph (Fin n)} (hPG : P ≤ G) (hP : ∀ v, ∃! w, P.Adj v w) :
    {x : Fin n // x ∈ s} ≃ {y : Fin n // y ∈ t} where
  toFun x :=
    let w := Classical.choose (hP x.1)
    have hw : P.Adj x.1 w := (Classical.choose_spec (hP x.1)).1
    have hwt : w ∈ t := by
      rcases hbip.mem_of_adj (hPG hw) with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h (Set.disjoint_left.mp hbip.disjoint x.2)
    ⟨w, hwt⟩
  invFun y :=
    let v := Classical.choose (hP y.1)
    have hv : P.Adj y.1 v := (Classical.choose_spec (hP y.1)).1
    have hvs : v ∈ s := by
      rcases hbip.mem_of_adj (hPG hv) with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd h (Set.disjoint_right.mp hbip.disjoint y.2)
      · exact h
    ⟨v, hvs⟩
  left_inv x := by
    apply Subtype.ext
    set w := Classical.choose (hP x.1)
    have hw : P.Adj x.1 w := (Classical.choose_spec (hP x.1)).1
    exact ((Classical.choose_spec (hP w)).2 x.1 hw.symm).symm
  right_inv y := by
    apply Subtype.ext
    set v := Classical.choose (hP y.1)
    have hv : P.Adj y.1 v := (Classical.choose_spec (hP y.1)).1
    exact ((Classical.choose_spec (hP v)).2 y.1 hv.symm).symm

lemma matchingEquiv_adj {n : ℕ} {G : SimpleGraph (Fin n)}
    {s t : Set (Fin n)} (hbip : G.IsBipartiteWith s t)
    {P : SimpleGraph (Fin n)} (hPG : P ≤ G) (hP : ∀ v, ∃! w, P.Adj v w)
    (x : {x : Fin n // x ∈ s}) :
    P.Adj x.1 (matchingEquiv hbip hPG hP x).1 :=
  (Classical.choose_spec (hP x.1)).1

lemma matchingEquiv_eq_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    {s t : Set (Fin n)} (hbip : G.IsBipartiteWith s t)
    {P : SimpleGraph (Fin n)} (hPG : P ≤ G) (hP : ∀ v, ∃! w, P.Adj v w)
    (x : {x : Fin n // x ∈ s}) (y : {y : Fin n // y ∈ t}) :
    matchingEquiv hbip hPG hP x = y ↔ P.Adj x.1 y.1 := by
  constructor
  · rintro rfl
    exact matchingEquiv_adj hbip hPG hP x
  · intro hxy
    apply Subtype.ext
    have hadj := matchingEquiv_adj hbip hPG hP x
    exact (hP x.1).unique hadj hxy

open Classical in
lemma perm_sign_neg_one_of_connected {n : ℕ}
    {G P₁ P₂ : SimpleGraph (Fin n)} {s t : Set (Fin n)}
    (hbip : G.IsBipartiteWith s t)
    (hP₁G : P₁ ≤ G) (hP₂G : P₂ ≤ G)
    (hP₁ : ∀ v, ∃! w, P₁.Adj v w) (hP₂ : ∀ v, ∃! w, P₂.Adj v w)
    (hdisj : ∀ u v, ¬ (P₁.Adj u v ∧ P₂.Adj u v))
    (hconn : (P₁ ⊔ P₂).Connected)
    (heven : Even (Fintype.card {x : Fin n // x ∈ s})) :
    let f₁ := matchingEquiv hbip hP₁G hP₁
    let f₂ := matchingEquiv hbip hP₂G hP₂
    let τ : Equiv.Perm {x : Fin n // x ∈ s} := f₁.trans f₂.symm
    Equiv.Perm.sign τ = -1 := by
  intro f₁ f₂ τ
  have hno_fix : ∀ x : {x : Fin n // x ∈ s}, τ x ≠ x := by
    intro x hfix
    have hfx : f₁ x = f₂ x := by
      have := congrArg f₂ hfix
      simpa [τ] using this
    have hadj₁ : P₁.Adj x.1 (f₁ x).1 := matchingEquiv_adj hbip hP₁G hP₁ x
    have hadj₂ : P₂.Adj x.1 (f₂ x).1 := matchingEquiv_adj hbip hP₂G hP₂ x
    exact hdisj x.1 (f₁ x).1 ⟨hadj₁, hfx ▸ hadj₂⟩
  obtain ⟨v₀⟩ := hconn.nonempty
  have hs_ne : Nonempty {x : Fin n // x ∈ s} := by
    obtain ⟨w, hw, _⟩ := hP₁ v₀
    rcases hbip.mem_of_adj (hP₁G hw) with ⟨hvs, _⟩ | ⟨_, hws⟩
    · exact ⟨⟨v₀, hvs⟩⟩
    · exact ⟨⟨w, hws⟩⟩
  obtain ⟨x₀⟩ := hs_ne
  set A : Set {x : Fin n // x ∈ s} := {x | τ.SameCycle x₀ x}
  set B : Set {y : Fin n // y ∈ t} := f₁ '' A
  set C : Set (Fin n) := (Subtype.val '' A) ∪ (Subtype.val '' B)
  have hx₀_C : x₀.1 ∈ C := Or.inl ⟨x₀, Equiv.Perm.SameCycle.refl _ _, rfl⟩
  have hclosed : ∀ u v : Fin n, u ∈ C → (P₁ ⊔ P₂).Adj u v → v ∈ C := by
    intro u v hu hadj
    rcases hu with ⟨x, hxA, rfl⟩ | ⟨y, ⟨x, hxA, rfl⟩, rfl⟩
    · rcases hadj with h1 | h2
      · have hvt : v ∈ t := by
          rcases hbip.mem_of_adj (hP₁G h1) with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd h (Set.disjoint_left.mp hbip.disjoint x.2)
        have hfx : f₁ x = ⟨v, hvt⟩ := (matchingEquiv_eq_iff hbip hP₁G hP₁ x ⟨v, hvt⟩).mpr h1
        exact Or.inr ⟨⟨v, hvt⟩, ⟨x, hxA, hfx⟩, rfl⟩
      · have hvt : v ∈ t := by
          rcases hbip.mem_of_adj (hP₂G h2) with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd h (Set.disjoint_left.mp hbip.disjoint x.2)
        have hfx : f₂ x = ⟨v, hvt⟩ := (matchingEquiv_eq_iff hbip hP₂G hP₂ x ⟨v, hvt⟩).mpr h2
        have hinv_eq : f₁ (τ⁻¹ x) = ⟨v, hvt⟩ := by
          have : τ⁻¹ x = f₁.symm (f₂ x) := rfl
          rw [this, Equiv.apply_symm_apply, hfx]
        have hx'_A : τ⁻¹ x ∈ A := by
          have hsc : τ.SameCycle x (τ⁻¹ x) := ⟨-1, by simp⟩
          exact hxA.trans hsc
        exact Or.inr ⟨⟨v, hvt⟩, ⟨τ⁻¹ x, hx'_A, hinv_eq⟩, rfl⟩
    · rcases hadj with h1 | h2
      · have hvs : v ∈ s := by
          rcases hbip.mem_of_adj (hP₁G h1) with ⟨h, _⟩ | ⟨_, h⟩
          · exact absurd h (Set.disjoint_right.mp hbip.disjoint (f₁ x).2)
          · exact h
        have hfx : f₁ ⟨v, hvs⟩ = f₁ x :=
          (matchingEquiv_eq_iff hbip hP₁G hP₁ ⟨v, hvs⟩ (f₁ x)).mpr h1.symm
        have hvx : (⟨v, hvs⟩ : {x : Fin n // x ∈ s}) = x := f₁.injective hfx
        exact Or.inl ⟨⟨v, hvs⟩, hvx ▸ hxA, rfl⟩
      · have hvs : v ∈ s := by
          rcases hbip.mem_of_adj (hP₂G h2) with ⟨h, _⟩ | ⟨_, h⟩
          · exact absurd h (Set.disjoint_right.mp hbip.disjoint (f₁ x).2)
          · exact h
        have hfx : f₂ ⟨v, hvs⟩ = f₁ x :=
          (matchingEquiv_eq_iff hbip hP₂G hP₂ ⟨v, hvs⟩ (f₁ x)).mpr h2.symm
        have hv_eq : (⟨v, hvs⟩ : {x : Fin n // x ∈ s}) = τ x := by
          have := congrArg f₂.symm hfx
          simpa [τ] using this
        have hτx_A : τ x ∈ A := by
          have hsc : τ.SameCycle x (τ x) := ⟨1, by simp⟩
          exact hxA.trans hsc
        exact Or.inl ⟨⟨v, hvs⟩, hv_eq ▸ hτx_A, rfl⟩
  have hall_C : ∀ u : Fin n, u ∈ C := by
    intro u
    obtain ⟨w⟩ := hconn x₀.1 u
    have hwalk : ∀ {a b : Fin n} (p : (P₁ ⊔ P₂).Walk a b), a ∈ C → b ∈ C := by
      intro a b p ha
      induction p with
      | nil => exact ha
      | cons hadj _ ih => exact ih (hclosed _ _ ha hadj)
    exact hwalk w hx₀_C
  have hsame : ∀ y : {x : Fin n // x ∈ s}, τ.SameCycle x₀ y := by
    intro y
    rcases hall_C y.1 with ⟨x, hxA, hxy⟩ | ⟨z, _, hzy⟩
    · have : y = x := Subtype.ext hxy.symm
      exact this ▸ hxA
    · exact absurd (hzy ▸ z.2) (Set.disjoint_left.mp hbip.disjoint y.2)
  have hcyc : τ.IsCycle := by
    rw [Equiv.Perm.isCycle_iff_sameCycle (hno_fix x₀)]
    intro y
    exact ⟨fun _ => hno_fix y, fun _ => hsame y⟩
  have hsupp : τ.support = Finset.univ := by
    ext y
    simp [Equiv.Perm.mem_support, hno_fix y]
  rw [Equiv.Perm.IsCycle.sign hcyc, hsupp, Finset.card_univ]
  obtain ⟨r, hr⟩ := heven
  rw [hr, ← two_mul, pow_mul]
  simp

private theorem parity : OMA.R_arxiv_2504_12095_R1.H1 := by
  classical
  intro n k G hmod hk3 hbip_ex hreg hTFH
  obtain ⟨s, t, hbip⟩ := hbip_ex.exists_isBipartiteWith
  have hk1 : 1 ≤ k := by omega
  have hcard_st := hbip.card_eq_of_regular hk1 hreg
  have heven_s : Even (Fintype.card {x : Fin n // x ∈ s}) := by
    have hcard_eq : Fintype.card {x : Fin n // x ∈ s} = s.toFinset.card := by
      simp
    rw [hcard_eq]
    have h2 : n = 2 * s.toFinset.card := hcard_st.2
    have hne_mod : s.toFinset.card % 2 = 0 := by omega
    exact Nat.even_iff.mpr hne_mod
  obtain ⟨M₁, hM₁⟩ := exists_perfectMatching_of_regular_bipartite hbip hk1 hreg
  have hdel₁ := delete_matching_regular M₁ hM₁ hreg
  set G₁ : SimpleGraph (Fin n) :=
    { Adj := fun u v => G.Adj u v ∧ ¬ M₁.Adj u v
      symm := ⟨fun _ _ h => ⟨h.1.symm, fun hm => h.2 hm.symm⟩⟩
      loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }
  have hG₁G : G₁ ≤ G := hdel₁.1
  have hG₁reg : ∀ v, (G₁.neighborSet v).ncard = k - 1 := hdel₁.2.1
  have hdisj₁ : ∀ u v, ¬ (M₁.Adj u v ∧ G₁.Adj u v) := hdel₁.2.2
  have hG₁bip : G₁.IsBipartiteWith s t :=
    ⟨hbip.disjoint, fun _ _ hadj => hbip.mem_of_adj (hG₁G hadj)⟩
  obtain ⟨M₂, hM₂⟩ := exists_perfectMatching_of_regular_bipartite hG₁bip (by omega) hG₁reg
  have hdel₂ := delete_matching_regular M₂ hM₂ hG₁reg
  set G₂ : SimpleGraph (Fin n) :=
    { Adj := fun u v => G₁.Adj u v ∧ ¬ M₂.Adj u v
      symm := ⟨fun _ _ h => ⟨h.1.symm, fun hm => h.2 hm.symm⟩⟩
      loopless := ⟨fun _ h => G₁.loopless.irrefl _ h.1⟩ }
  have hG₂G₁ : G₂ ≤ G₁ := hdel₂.1
  have hG₂reg : ∀ v, (G₂.neighborSet v).ncard = k - 2 := hdel₂.2.1
  have hdisj₂ : ∀ u v, ¬ (M₂.Adj u v ∧ G₂.Adj u v) := hdel₂.2.2
  have hG₂bip : G₂.IsBipartiteWith s t :=
    ⟨hbip.disjoint, fun _ _ hadj => hG₁bip.mem_of_adj (hG₂G₁ hadj)⟩
  obtain ⟨M₃, hM₃⟩ := exists_perfectMatching_of_regular_bipartite hG₂bip (by omega) hG₂reg
  let P₁ := M₁.spanningCoe
  let P₂ := M₂.spanningCoe
  let P₃ := M₃.spanningCoe
  have hP₁G : P₁ ≤ G := fun _ _ h => M₁.adj_sub h
  have hP₂G : P₂ ≤ G := fun _ _ h => hG₁G (M₂.adj_sub h)
  have hP₃G : P₃ ≤ G := fun _ _ h => hG₁G (hG₂G₁ (M₃.adj_sub h))
  have hP₁ : ∀ v, ∃! w, P₁.Adj v w :=
    (SimpleGraph.Subgraph.isPerfectMatching_iff).mp hM₁
  have hP₂ : ∀ v, ∃! w, P₂.Adj v w :=
    (SimpleGraph.Subgraph.isPerfectMatching_iff).mp hM₂
  have hP₃ : ∀ v, ∃! w, P₃.Adj v w :=
    (SimpleGraph.Subgraph.isPerfectMatching_iff).mp hM₃
  have hd₁₂ : ∀ u v, ¬ (P₁.Adj u v ∧ P₂.Adj u v) :=
    fun u v ⟨h1, h2⟩ => hdisj₁ u v ⟨h1, M₂.adj_sub h2⟩
  have hd₂₃ : ∀ u v, ¬ (P₂.Adj u v ∧ P₃.Adj u v) :=
    fun u v ⟨h2, h3⟩ => hdisj₂ u v ⟨h2, M₃.adj_sub h3⟩
  have hd₁₃ : ∀ u v, ¬ (P₁.Adj u v ∧ P₃.Adj u v) :=
    fun u v ⟨h1, h3⟩ => hdisj₁ u v ⟨h1, hG₂G₁ (M₃.adj_sub h3)⟩
  have hconn₁₂ : (P₁ ⊔ P₂).Connected :=
    hTFH.2 (P₁ ⊔ P₂) (sup_le hP₁G hP₂G) (by convert sup_matchings_isRegularOfDegree_two hP₁ hP₂ hd₁₂)
  have hconn₂₃ : (P₂ ⊔ P₃).Connected :=
    hTFH.2 (P₂ ⊔ P₃) (sup_le hP₂G hP₃G) (by convert sup_matchings_isRegularOfDegree_two hP₂ hP₃ hd₂₃)
  have hconn₁₃ : (P₁ ⊔ P₃).Connected :=
    hTFH.2 (P₁ ⊔ P₃) (sup_le hP₁G hP₃G) (by convert sup_matchings_isRegularOfDegree_two hP₁ hP₃ hd₁₃)
  have hs₁₂ := perm_sign_neg_one_of_connected hbip hP₁G hP₂G hP₁ hP₂ hd₁₂ hconn₁₂ heven_s
  have hs₂₃ := perm_sign_neg_one_of_connected hbip hP₂G hP₃G hP₂ hP₃ hd₂₃ hconn₂₃ heven_s
  have hs₁₃ := perm_sign_neg_one_of_connected hbip hP₁G hP₃G hP₁ hP₃ hd₁₃ hconn₁₃ heven_s
  dsimp only at hs₁₂ hs₂₃ hs₁₃
  set f₁ := matchingEquiv hbip hP₁G hP₁
  set f₂ := matchingEquiv hbip hP₂G hP₂
  set f₃ := matchingEquiv hbip hP₃G hP₃
  have hmul_perm : (f₂.trans f₃.symm : Equiv.Perm {x : Fin n // x ∈ s}) *
      (f₁.trans f₂.symm : Equiv.Perm {x : Fin n // x ∈ s}) =
      (f₁.trans f₃.symm : Equiv.Perm {x : Fin n // x ∈ s}) := by
    ext x
    simp [Equiv.Perm.mul_apply]
  have hcontr : (-1 : ℤˣ) = 1 := by
    calc
      (-1 : ℤˣ) = Equiv.Perm.sign (f₁.trans f₃.symm : Equiv.Perm {x : Fin n // x ∈ s}) :=
        hs₁₃.symm
      _ = Equiv.Perm.sign ((f₂.trans f₃.symm : Equiv.Perm {x : Fin n // x ∈ s}) *
            (f₁.trans f₂.symm : Equiv.Perm {x : Fin n // x ∈ s})) := by rw [hmul_perm]
      _ = Equiv.Perm.sign (f₂.trans f₃.symm : Equiv.Perm {x : Fin n // x ∈ s}) *
            Equiv.Perm.sign (f₁.trans f₂.symm : Equiv.Perm {x : Fin n // x ∈ s}) :=
        Equiv.Perm.sign_mul _ _
      _ = (-1) * (-1) := by rw [hs₂₃, hs₁₂]
      _ = 1 := by norm_num
  exact absurd hcontr (by decide)
open SimpleGraph Finset OMA.S_arxiv_2504_12095
open Classical

variable {n m : ℕ} {G F : SimpleGraph (Fin n)} {S : Finset (Fin n)}

private noncomputable def out (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n) : ℕ :=
  (G.neighborSet x \ (S : Set (Fin n))).ncard

private noncomputable def cut (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℕ :=
  ∑ x ∈ S, out G S x

private noncomputable def edge (G : SimpleGraph (Fin n)) (x y : Fin n) : ℕ :=
  if G.Adj x y then 1 else 0

private lemma esymm (G : SimpleGraph (Fin n)) (x y : Fin n) : edge G x y = edge G y x := by
  unfold edge
  rw [G.adj_comm (u := x) (v := y)]

private lemma out_eq (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n) :
    out G S x = ∑ y ∈ Sᶜ, edge G x y := by
  have he : G.neighborSet x \ (S : Set (Fin n)) =
      ((Sᶜ.filter (fun y => G.Adj x y)) : Set (Fin n)) := by
    ext y
    simp [and_comm]
  unfold out
  rw [he, Set.ncard_coe_finset]
  simp only [edge, ← sum_filter, sum_const, smul_eq_mul, mul_one]

private lemma out_deg (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n) :
    (∑ y ∈ S, edge G x y) + out G S x = (G.neighborSet x).ncard := by
  rw [out_eq, sum_add_sum_compl]
  simpa [out] using (out_eq G ∅ x).symm

private lemma cut_compl (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    cut G Sᶜ = cut G S := by
  simp only [cut, out_eq, compl_compl]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => esymm G y x

private lemma cut_erase (G : SimpleGraph (Fin n)) {x : Fin n} (hx : x ∈ S) :
    cut G (S.erase x) + 2*out G S x = cut G S + (G.neighborSet x).ncard := by
  have hnot : x ∉ Sᶜ := by simpa
  have hcross : cut G (S.erase x) =
      (∑ y ∈ S.erase x, edge G x y) + ∑ y ∈ S.erase x, out G S y := by
    unfold cut
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro y hy
    rw [out_eq, compl_erase, sum_insert hnot, esymm G y x, out_eq]
  have hself : edge G x x = 0 := by simp [edge]
  have h1 := sum_erase_add S (edge G x) hx
  have h2 := sum_erase_add S (out G S) hx
  rw [hself, add_zero] at h1
  rw [hcross, h1, ← out_deg G S x, cut]
  omega

private def Separate (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).Subsingleton

private lemma separated (hb : G.IsBipartite)
    (hd : ∀ x, (G.neighborSet x).ncard = 3) (hf : TwoFactorHamiltonian G)
    (hs : 2 ≤ S.card) (hc : cut G S = 3) : Separate G S := by
  intro x hx
  apply Set.ncard_le_one_iff_subsingleton.mp
  change out G S x ≤ 1
  obtain ⟨y,hy,hne⟩ := exists_mem_ne hs x
  have hy' := mem_erase.mpr ⟨hne,hy⟩
  have he := cut_erase G hx
  rw [hd, hc] at he
  by_contra! h
  have hsmall : cut G (S.erase x) ≤ 3 := by omega
  have ht : cut G (S.erase x) = 3 :=
    (TourCuts.small_cut G (by decide) hb hd hf _ y x hy' (notMem_erase _ _) hsmall).1
  omega

private lemma Separate.mono (H : Separate G S) (h : F ≤ G) : Separate F S := by
  intro x hx y hy z hz
  exact H x hx ⟨h hy.1, hy.2⟩ ⟨h hz.1,hz.2⟩

private lemma exists_out {x : Fin n} :
    0 < out G S x ↔ ∃ y, G.Adj x y ∧ y ∉ S := by
  rw [out, Set.ncard_pos]
  rfl

/-- All three ends on a fixed shore have the same color. -/
private lemma commonColor (c : G.Coloring (Fin 2)) (hd : ∀ x, (G.neighborSet x).ncard = 3)
    (hc : cut G S = 3) {u v : Fin n} (hu : u ∈ S) (hv : v ∈ S)
    (hou : 0 < out G S u) (hov : 0 < out G S v) : c u = c v := by
  by_contra hne
  let w (x : Fin n) : ℕ := if c x = c u then 1 else 0
  let d (x : Fin n) := ∑ y ∈ S, edge G x y
  have hsplit (x : Fin n) : d x + out G S x = 3 := (out_deg G S x).trans (hd x)
  have he (x y : Fin n) : w x * edge G x y + w y * edge G y x = edge G x y := by
    rw [esymm G y x, ← add_mul]
    by_cases h : G.Adj x y
    · have hh := c.valid h
      have hw : w x + w y = 1 := by
        unfold w
        split_ifs <;> omega
      rw [hw, one_mul]
    · simp [edge, h]
  have hint : (∑ x ∈ S, w x * d x) + (∑ x ∈ S, w x * d x) = ∑ x ∈ S, d x := by
    have hh : ∑ x ∈ S, ∑ y ∈ S, w y * edge G y x = ∑ x ∈ S, w x * d x := by
      rw [sum_comm]
      simp only [d, mul_sum]
    calc
      _ = (∑ x ∈ S, ∑ y ∈ S, w x * edge G x y) + (∑ x ∈ S, ∑ y ∈ S, w y * edge G y x) := by
        rw [hh]
        simp only [d, mul_sum]
      _ = _ := by simp only [← sum_add_distrib, he, d]
  have ht : (∑ x ∈ S, d x) + cut G S = S.card * 3 := by
    simp only [cut, ← sum_add_distrib, hsplit, sum_const, smul_eq_mul]
  have hw : (∑ x ∈ S, w x * d x) + (∑ x ∈ S, w x * out G S x) =
      (∑ x ∈ S, w x) * 3 := by
    simp only [← sum_add_distrib, ← mul_add, hsplit, sum_mul]
  have hpos : 0 < ∑ x ∈ S, w x * out G S x := by
    apply lt_of_lt_of_le _ (single_le_sum (f := fun x => w x * out G S x) (fun _ _ => Nat.zero_le _) hu)
    simpa [w] using hou
  have hlt : (∑ x ∈ S, w x * out G S x) < cut G S := by
    apply sum_lt_sum
    · intro x _
      unfold w
      split <;> simp
    · exact ⟨v,hv,by simpa [w, Ne.symm hne] using hov⟩
  omega

/-- A contraction to a labeled graph. The complement of S is sent to one vertex. -/
private structure Fold (S : Finset (Fin n)) (m : ℕ) where
  tip : Fin m
  f : Fin n → Fin m
  mem : ∀ x, f x ≠ tip ↔ x ∈ S
  uniq : ∀ {x y}, x ∈ S → f x = f y → x = y
  covers : ∀ z, z ≠ tip → ∃ x, f x = z

private noncomputable def contract (S : Finset (Fin n)) : Fold S (S.card+1) := by
  let e : Option (↥S) ≃ Fin (S.card+1) := Fintype.equivFinOfCardEq (by simp)
  let f (x : Fin n) := if h : x ∈ S then e (some ⟨x,h⟩) else e none
  refine ⟨e none, f, ?_, ?_, ?_⟩
  · intro x
    by_cases h : x ∈ S <;> simp [f, h]
  · intro x y hx he
    by_cases hy : y ∈ S
    · simpa [f, hx, hy] using he
    · simp [f, hx, hy] at he
  · intro z hz
    obtain ⟨a,rfl⟩ := e.surjective z
    cases a with
    | none => exact (hz rfl).elim
    | some x => exact ⟨x.val, by simp [f,x.property]⟩

namespace Fold
variable (b : Fold S m)

private lemma outside {x : Fin n} (hx : x ∉ S) : b.f x = b.tip := by
  by_contra h
  exact hx ((b.mem x).mp h)

private lemma preimage {z : Fin m} (hz : z ≠ b.tip) : ∃ x ∈ S, b.f x = z := by
  obtain ⟨x,rfl⟩ := b.covers z hz
  exact ⟨x,(b.mem x).mp hz,rfl⟩

private noncomputable def core : (↥S) ≃ {v // v ≠ b.tip} :=
  Equiv.ofBijective (fun x => ⟨b.f x, (b.mem x).mpr x.property⟩) (by
    constructor
    · intro x y h
      exact Subtype.ext (b.uniq x.property (congrArg Subtype.val h))
    · intro v
      obtain ⟨x,hx,he⟩ := b.preimage v.property
      exact ⟨⟨x,hx⟩, Subtype.ext he⟩)

private def push (G : SimpleGraph (Fin n)) : SimpleGraph (Fin m) where
  Adj a c := a ≠ c ∧ ∃ x y, G.Adj x y ∧ b.f x = a ∧ b.f y = c
  symm := ⟨by rintro _ _ ⟨h,x,y,ha,rfl,rfl⟩; exact ⟨h.symm,y,x,ha.symm,rfl,rfl⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma push_mono (h : F ≤ G) : b.push F ≤ b.push G := by
  rintro _ _ ⟨hne,x,y,ha,hx,hy⟩
  exact ⟨hne,x,y,h ha,hx,hy⟩

private lemma adj_iff {x : Fin n} (hx : x ∈ S) {z : Fin m} :
    (b.push G).Adj (b.f x) z ↔ ∃ y, G.Adj x y ∧ b.f y = z := by
  constructor
  · rintro ⟨_,u,v,h,hx',hv⟩
    exact ⟨v, by rwa [b.uniq hx hx'.symm], hv⟩
  · rintro ⟨y,h,rfl⟩
    exact ⟨fun he => h.ne (b.uniq hx he),x,y,h,rfl,rfl⟩

private lemma inside_iff {x y : Fin n} (hx : x ∈ S) (hy : y ∈ S) :
    (b.push G).Adj (b.f x) (b.f y) ↔ G.Adj x y := by
  rw [b.adj_iff hx]
  constructor
  · rintro ⟨v,h,hv⟩
    rwa [b.uniq hy hv.symm]
  · exact fun h => ⟨y,h,rfl⟩

private lemma inj_neighbors (hp : Separate G S) {x : Fin n} (hx : x ∈ S) :
    Set.InjOn b.f (G.neighborSet x) := by
  intro y hy z hz he
  by_cases h : y ∈ S
  · exact b.uniq h he
  · have h' : z ∉ S := fun hm => h ((b.uniq hm he.symm) ▸ hm)
    exact hp x hx ⟨hy,h⟩ ⟨hz,h'⟩

private lemma degree_inside (G : SimpleGraph (Fin n)) (hp : Separate G S)
    {x : Fin n} (hx : x ∈ S) :
    ((b.push G).neighborSet (b.f x)).ncard = (G.neighborSet x).ncard := by
  have he : (b.push G).neighborSet (b.f x) = b.f '' (G.neighborSet x) := by
    ext z
    exact b.adj_iff hx
  rw [he, Set.InjOn.ncard_image (b.inj_neighbors hp hx)]

private lemma tip_adj {x : Fin n} (hx : x ∈ S) :
    (b.push G).Adj b.tip (b.f x) ↔ 0 < out G S x := by
  rw [SimpleGraph.adj_comm, b.adj_iff hx, exists_out]
  exact exists_congr fun y => and_congr_right fun _ =>
    ⟨fun he hy => (b.mem y).mpr hy he, fun hy => b.outside hy⟩

private lemma tip_degree (G : SimpleGraph (Fin n)) (hp : Separate G S) :
    ((b.push G).neighborSet b.tip).ncard = cut G S := by
  let U := S.filter (fun x => 0 < out G S x)
  have he : (b.push G).neighborSet b.tip = b.f '' (U : Set (Fin n)) := by
    ext z
    constructor
    · intro hz
      change (b.push G).Adj b.tip z at hz
      obtain ⟨x,hx,rfl⟩ := b.preimage (SimpleGraph.Adj.ne hz).symm
      exact ⟨x,mem_filter.mpr ⟨hx,(b.tip_adj hx).mp hz⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨h1,h2⟩ := mem_filter.mp hx
      exact (b.tip_adj h1).mpr h2
  have hi : Set.InjOn b.f (U : Set (Fin n)) :=
    fun _ hx _ _ h => b.uniq (mem_filter.mp hx).1 h
  rw [he, Set.InjOn.ncard_image hi, Set.ncard_coe_finset, cut]
  calc
    _ = ∑ _ ∈ U, 1 := by simp
    _ = _ := by
      unfold U
      rw [sum_filter]
      apply sum_congr rfl
      intro x hx
      have h : out G S x ≤ 1 := Set.ncard_le_one_iff_subsingleton.mpr (hp x hx)
      split <;> omega

end Fold

namespace Fold
variable (b : Fold S m)

private lemma push_reg (G : SimpleGraph (Fin n)) (hp : Separate G S)
    {k : ℕ} (hg : ∀ x, (G.neighborSet x).ncard = k) (hc : cut G S = k) :
    ∀ z, ((b.push G).neighborSet z).ncard = k := by
  intro z
  by_cases hz : z = b.tip
  · exact hz.symm ▸ (b.tip_degree G hp).trans hc
  · obtain ⟨x,hx,rfl⟩ := b.preimage hz
    exact (b.degree_inside G hp hx).trans (hg x)

private lemma push_bip (hb : G.IsBipartite)
    (hd : ∀ x, (G.neighborSet x).ncard = 3) (hc : cut G S = 3) :
    (b.push G).IsBipartite := by
  obtain ⟨c⟩ := hb
  have hex : ∃ u ∈ S, 0 < out G S u := by
    by_contra! h
    have hz : cut G S = 0 := sum_eq_zero (fun x hx => Nat.eq_zero_of_le_zero (h x hx))
    omega
  obtain ⟨u,hu,hou⟩ := hex
  obtain ⟨v,huv,_⟩ := exists_out.mp hou
  let d : Fin m → Fin 2 := fun z =>
    if h : z ≠ b.tip then c (b.core.symm ⟨z,h⟩) else c v
  have hin {x : Fin n} (hx : x ∈ S) : d (b.f x) = c x := by
    dsimp only [d]
    rw [dif_pos ((b.mem x).mpr hx)]
    change c (b.core.symm (b.core ⟨x,hx⟩)).val = c x
    rw [Equiv.symm_apply_apply]
  have hout {x : Fin n} (hx : x ∉ S) : d (b.f x) = c v := by
    simp [d,b.outside hx]
  have cross {x y : Fin n} (hx : x ∈ S) (hy : y ∉ S) (ha : G.Adj x y) :
      d (b.f x) ≠ d (b.f y) := by
    rw [hin hx, hout hy, ← commonColor c hd hc hu hx hou (exists_out.mpr ⟨y,ha,hy⟩)]
    exact c.valid huv
  refine ⟨Coloring.mk d ?_⟩
  rintro _ _ ⟨hne,x,y,ha,rfl,rfl⟩
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · rw [hin hx, hin hy]
      exact c.valid ha
    · exact cross hx hy ha
  · by_cases hy : y ∈ S
    · exact (cross hy hx ha.symm).symm
    · exact (hne ((b.outside hx).trans (b.outside hy).symm)).elim

end Fold


private def regular (G : SimpleGraph (Fin n)) (k : ℕ) := ∀ v, (G.neighborSet v).ncard = k

private lemma reg_iff {k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    regular G k ↔ G.IsRegularOfDegree k := by
  unfold regular IsRegularOfDegree
  simp only [OMA.R_arxiv_2504_12095_R1.ncard_neighborSet_eq_degree]

private lemma peel {k : ℕ} (hk : 1 ≤ k) (hb : G.IsBipartite) (hd : regular G k) :
    ∃ P Q : SimpleGraph (Fin n), P ≤ G ∧ Q ≤ G ∧ (∀ v, ∃! w, P.Adj v w) ∧
      regular Q (k-1) ∧ ∀ x y, ¬ (P.Adj x y ∧ Q.Adj x y) := by
  obtain ⟨s,t,hst⟩ := hb.exists_isBipartiteWith
  obtain ⟨M,hM⟩ := exists_perfectMatching_of_regular_bipartite hst hk hd
  let Q : SimpleGraph (Fin n) :=
    { Adj := fun x y => G.Adj x y ∧ ¬ M.Adj x y
      symm := ⟨fun _ _ h => ⟨h.1.symm, fun a => h.2 a.symm⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have h := delete_matching_regular M hM hd
  exact ⟨M.spanningCoe, Q, fun _ _ a => M.adj_sub a, h.1,
    Subgraph.isPerfectMatching_iff.mp hM, h.2.1, h.2.2⟩

/-- One of the three unions of matching pairs avoids the given edge. -/
private lemma avoid (hb : G.IsBipartite) (hd : regular G 3) (x y : Fin n) :
    ∃ F : SimpleGraph (Fin n), F ≤ G ∧ regular F 2 ∧ ¬ F.Adj x y := by
  obtain ⟨P,Q,hp,hq,rp,rq,hd1⟩ := peel (by decide) hb hd
  by_cases h : Q.Adj x y
  · have hbq : Q.IsBipartite := by
      obtain ⟨c⟩ := hb
      exact ⟨Coloring.mk c (fun a => c.valid (hq a))⟩
    obtain ⟨R,T,hr,ht,rr,rt,hd2⟩ := peel (by decide) hbq rq
    have hnp : ¬ P.Adj x y := fun a => hd1 x y ⟨a,h⟩
    by_cases h' : R.Adj x y
    · have hnt : ¬ T.Adj x y := fun a => hd2 x y ⟨h',a⟩
      have rt' : ∀ v, ∃! w, T.Adj v w := by
        intro v
        obtain ⟨w,hw⟩ := Set.ncard_eq_one.mp (show (T.neighborSet v).ncard = 1 from rt v)
        change ∃! z, z ∈ T.neighborSet v
        simp [hw]
      have hpt := sup_matchings_isRegularOfDegree_two rp rt'
        (fun u v a => hd1 u v ⟨a.1,ht a.2⟩)
      exact ⟨P ⊔ T, sup_le hp (ht.trans hq), (reg_iff _).mpr hpt,
        fun a => Or.elim a hnp hnt⟩
    · have hpr := sup_matchings_isRegularOfDegree_two rp rr
        (fun u v a => hd1 u v ⟨a.1,hr a.2⟩)
      exact ⟨P ⊔ R, sup_le hp (hr.trans hq), (reg_iff _).mpr hpr,
        fun a => Or.elim a hnp h'⟩
  · exact ⟨Q,hq,rq,h⟩

private def Exact (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :=
  ∀ F : SimpleGraph (Fin n), F ≤ G → regular F 2 → cut F S = 2

private lemma Exact.compl (h : Exact G S) : Exact G Sᶜ := by
  intro F hf hr
  rw [cut_compl]
  exact h F hf hr


namespace Fold
variable (b : Fold S m)

/-- At a cut edge no other edge can give the same incidence at the tip. -/
private lemma cross_iff (hp : Separate G S) (hfg : F ≤ G)
    {x y : Fin n} (hx : x ∈ S) (hy : y ∉ S) (hxy : G.Adj x y) :
    (b.push F).Adj b.tip (b.f x) ↔ F.Adj x y := by
  rw [b.tip_adj hx, exists_out]
  constructor
  · rintro ⟨v,hv,hv'⟩
    have he : y = v := hp x hx ⟨hxy,hy⟩ ⟨hfg hv,hv'⟩
    rwa [he]
  · exact fun h => ⟨y,h,hy⟩

/-- The choice of two of the three cut edges prescribed by a factor
    on the contracted graph can be realized on the original graph. -/
private lemma matchTip (hb : G.IsBipartite) (hd : regular G 3)
    (hc : cut G S = 3) (hp : Separate G S) (he : Exact G S)
    {D : SimpleGraph (Fin m)} (hD : D ≤ b.push G) (rd : regular D 2) :
    ∃ F : SimpleGraph (Fin n), F ≤ G ∧ regular F 2 ∧
      (b.push F).neighborSet b.tip = D.neighborSet b.tip := by
  let A := (b.push G).neighborSet b.tip
  let B := D.neighborSet b.tip
  have ha : A.ncard = 3 := (b.tip_degree G hp).trans hc
  have hbb : B.ncard = 2 := rd _
  have hex : ∃ z ∈ A, z ∉ B := by
    by_contra! h
    have hle : A.ncard ≤ B.ncard := Set.ncard_le_ncard h
    omega
  obtain ⟨z,hz,hz'⟩ := hex
  have hn : z ≠ b.tip := (show (b.push G).Adj b.tip z from hz).ne.symm
  have ha' : (A \ {z}).ncard = 2 := by
    rw [Set.ncard_sdiff_singleton_of_mem hz, ha]
  have heq : B = A \ {z} := by
    apply Set.eq_of_subset_of_ncard_le _ (by omega)
    exact fun x hx => ⟨hD hx, fun h => hz' ((show x = z from h) ▸ hx)⟩
  obtain ⟨x,hx,hfx⟩ := b.preimage hn
  have hs : (b.push G).Adj b.tip (b.f x) := by rw [hfx]; exact hz
  obtain ⟨y,hxy,hy⟩ := exists_out.mp ((b.tip_adj hx).mp hs)
  obtain ⟨F,hf,hr,hnf⟩ := avoid hb hd x y
  refine ⟨F,hf,hr,?_⟩
  have hout : z ∉ (b.push F).neighborSet b.tip := by
    rw [← hfx]
    exact fun hh => hnf ((b.cross_iff hp hf hx hy hxy).mp hh)
  change _ = B
  rw [heq]
  have hcard := (b.tip_degree F (hp.mono hf)).trans (he F hf hr)
  apply Set.eq_of_subset_of_ncard_le _ (by omega)
  exact fun v hv => ⟨b.push_mono hf hv, fun h => hout ((show v = z from h) ▸ hv)⟩

private def joinGraph (G F : SimpleGraph (Fin n)) (D : SimpleGraph (Fin m)) :
    SimpleGraph (Fin n) where
  Adj x y := (G.Adj x y ∧ D.Adj (b.f x) (b.f y)) ∨ (x ∉ S ∧ y ∉ S ∧ F.Adj x y)
  symm := ⟨by
    rintro x y (⟨h,h'⟩ | ⟨a,c,h⟩)
    · exact Or.inl ⟨h.symm,h'.symm⟩
    · exact Or.inr ⟨c,a,h.symm⟩⟩
  loopless := ⟨by
    rintro x (⟨h,_⟩ | ⟨_,_,h⟩) <;> exact h.ne rfl⟩

private lemma outside_neighbors {D : SimpleGraph (Fin m)} (hp : Separate G S)
    (hf : F ≤ G) (hm : (b.push F).neighborSet b.tip = D.neighborSet b.tip)
    {y : Fin n} (hy : y ∉ S) :
    (b.joinGraph G F D).neighborSet y = F.neighborSet y := by
  ext x
  change ((G.Adj y x ∧ D.Adj (b.f y) (b.f x)) ∨ (y ∉ S ∧ x ∉ S ∧ F.Adj y x)) ↔ F.Adj y x
  rw [b.outside hy]
  by_cases hx : x ∈ S
  · have he : D.Adj b.tip (b.f x) ↔ (b.push F).Adj b.tip (b.f x) := by
      change b.f x ∈ D.neighborSet b.tip ↔ b.f x ∈ (b.push F).neighborSet b.tip
      rw [hm]
    rw [he]
    constructor
    · rintro (⟨h,h'⟩ | ⟨_,a,_⟩)
      · exact ((b.cross_iff hp hf hx hy h.symm).mp h').symm
      · exact (a hx).elim
    · intro h
      exact Or.inl ⟨hf h,(b.cross_iff hp hf hx hy (hf h).symm).mpr h.symm⟩
  · simp [b.outside hx, hx, hy]

end Fold

namespace Fold
variable (b : Fold S m)

private lemma push_join (F : SimpleGraph (Fin n)) {D : SimpleGraph (Fin m)}
    (hD : D ≤ b.push G) : b.push (b.joinGraph G F D) = D := by
  ext u v
  constructor
  · rintro ⟨hne,x,y,ha,rfl,rfl⟩
    rcases ha with ⟨_,h⟩ | ⟨hx,hy,_⟩
    · exact h
    · exact (hne ((b.outside hx).trans (b.outside hy).symm)).elim
  · intro h
    obtain ⟨hne,x,y,ha,rfl,rfl⟩ := hD h
    exact ⟨hne,x,y,Or.inl ⟨ha,h⟩,rfl,rfl⟩

private lemma lift_factor (hb : G.IsBipartite) (hd : regular G 3)
    (hc : cut G S = 3) (hp : Separate G S) (he : Exact G S)
    {D : SimpleGraph (Fin m)} (hD : D ≤ b.push G) (rd : regular D 2) :
    ∃ J : SimpleGraph (Fin n), J ≤ G ∧ regular J 2 ∧ b.push J = D := by
  obtain ⟨F,hf,rf,hm⟩ := b.matchTip hb hd hc hp he hD rd
  let J := b.joinGraph G F D
  have hj : J ≤ G := by
    rintro x y (h | h)
    · exact h.1
    · exact hf h.2.2
  have hproj : b.push J = D := b.push_join F hD
  refine ⟨J,hj,?_,hproj⟩
  intro x
  by_cases hx : x ∈ S
  · rw [← b.degree_inside J (hp.mono hj) hx, hproj, rd]
  · exact (congrArg Set.ncard (b.outside_neighbors hp hf hm hx)).trans (rf x)

private lemma push_connected (ho : ∃ x, x ∉ S) (hf : F.Connected) :
    (b.push F).Connected := by
  obtain ⟨z,hz⟩ := ho
  have sur : Function.Surjective b.f := by
    intro w
    by_cases hw : w = b.tip
    · exact ⟨z,(b.outside hz).trans hw.symm⟩
    · exact b.covers w hw
  rw [connected_iff_exists_forall_reachable]
  refine ⟨b.f z, ?_⟩
  intro w
  obtain ⟨v,rfl⟩ := sur w
  obtain ⟨p⟩ := hf z v
  clear hz
  induction p with
  | nil => exact Reachable.rfl
  | @cons x y u h t ih =>
    by_cases hne : b.f x = b.f y
    · rw [hne]
      exact ih
    · have h' : (b.push F).Adj (b.f x) (b.f y) := ⟨hne,x,y,h,rfl,rfl⟩
      exact h'.reachable.trans ih

private lemma push_tf (hb : G.IsBipartite) (hd : regular G 3)
    (hc : cut G S = 3) (hp : Separate G S) (he : Exact G S)
    (ho : ∃ x, x ∉ S) (ht : TwoFactorHamiltonian G) :
    TwoFactorHamiltonian (b.push G) := by
  constructor
  · obtain ⟨F,hf,hr⟩ := ht.1
    have rf := (reg_iff F).mpr hr
    exact ⟨b.push F,b.push_mono hf,(reg_iff _).mp
      (b.push_reg F (hp.mono hf) rf (he F hf rf))⟩
  · intro D hD rd
    obtain ⟨J,hj,rj,hproj⟩ := b.lift_factor hb hd hc hp he hD ((reg_iff _).mpr rd)
    rw [← hproj]
    exact b.push_connected ho (ht.2 J hj ((reg_iff _).mp rj))

end Fold


namespace Fold
variable {r : ℕ} (b : Fold S m) (d : Fold Sᶜ r)

private lemma reaches (G : SimpleGraph (Fin n)) (a : (b.push G).neighborSet b.tip) :
    ∃ x ∈ S, ∃ y ∈ Sᶜ, G.Adj x y ∧ b.f x = a.val := by
  have ha : (b.push G).Adj b.tip a.val := a.property
  obtain ⟨x,hx,e⟩ := b.preimage ha.ne.symm
  obtain ⟨y,hxy,hy⟩ := exists_out.mp ((b.tip_adj hx).mp (e.symm ▸ ha))
  exact ⟨x,hx,y,mem_compl.mpr hy,hxy,e⟩

/-- The three actual cut edges pair the neighborhoods of the two new vertices. -/
private lemma pair (hp : Separate G S) (hq : Separate G Sᶜ) :
    ∃ e : (b.push G).neighborSet b.tip ≃ (d.push G).neighborSet d.tip,
      ∀ x ∈ S, ∀ y ∈ Sᶜ,
        G.Adj x y ↔ ∃ h : (b.push G).Adj b.tip (b.f x),
          (e ⟨b.f x,h⟩).val = d.f y := by
  have h : ∀ a : (b.push G).neighborSet b.tip, ∃ c : (d.push G).neighborSet d.tip,
      ∃ x ∈ S, ∃ y ∈ Sᶜ, G.Adj x y ∧ b.f x = a.val ∧ d.f y = c.val := by
    intro a
    obtain ⟨x,hx,y,hy,hxy,ex⟩ := b.reaches G a
    have hadj : (d.push G).Adj d.tip (d.f y) :=
      (d.tip_adj hy).mpr (exists_out.mpr ⟨x,hxy.symm,fun h => mem_compl.mp h hx⟩)
    exact ⟨⟨_,hadj⟩,x,hx,y,hy,hxy,ex,rfl⟩
  choose f hf using h
  have hmap : ∀ x ∈ S, ∀ y ∈ Sᶜ, G.Adj x y ↔
      ∃ h : (b.push G).Adj b.tip (b.f x), (f ⟨b.f x,h⟩).val = d.f y := by
    intro x hx y hy
    constructor
    · intro hxy
      have ha := (b.tip_adj hx).mpr (exists_out.mpr ⟨y,hxy,mem_compl.mp hy⟩)
      refine ⟨ha,?_⟩
      obtain ⟨u,hu,v,hv,h',eu,ev⟩ := hf ⟨_,ha⟩
      have hux : u = x := b.uniq hu eu
      subst u
      have hvy : v = y := hp x hx ⟨h',mem_compl.mp hv⟩ ⟨hxy,mem_compl.mp hy⟩
      exact ev.symm.trans (congrArg d.f hvy)
    · rintro ⟨ha,he⟩
      obtain ⟨u,hu,v,hv,h',eu,ev⟩ := hf ⟨_,ha⟩
      have hux : u = x := b.uniq hu eu
      have hvy : v = y := d.uniq hv (ev.trans he)
      rwa [← hux,← hvy]
  have hbij : Function.Bijective f := by
    constructor
    · intro a a' he
      obtain ⟨x,hx,y,hy,hxy,ex,ey⟩ := hf a
      obtain ⟨u,hu,v,hv,huv,eu,ev⟩ := hf a'
      have hyv := d.uniq hy (ey.trans ((congrArg Subtype.val he).trans ev.symm))
      subst v
      have hxu : x = u := hq y hy ⟨hxy.symm,fun h => mem_compl.mp h hx⟩
        ⟨huv.symm,fun h => mem_compl.mp h hu⟩
      exact Subtype.ext (ex.symm.trans ((congrArg b.f hxu).trans eu))
    · intro c
      obtain ⟨y,hy,x,hx,hxy,ey⟩ := d.reaches G c
      rw [compl_compl] at hx
      obtain ⟨ha,he⟩ := (hmap x hx y hy).mp hxy.symm
      exact ⟨⟨_,ha⟩, Subtype.ext (he.trans ey)⟩
  exact ⟨Equiv.ofBijective f hbij,hmap⟩

private noncomputable def reassemble :
    {v // v ≠ b.tip} ⊕ {w // w ≠ d.tip} ≃ Fin n :=
  let ec : (↥(Sᶜ : Finset (Fin n))) ≃ {x // x ∉ S} :=
    Equiv.subtypeEquivRight fun _ => mem_compl
  (Equiv.sumCongr b.core.symm (d.core.symm.trans ec)).trans (Equiv.sumCompl (· ∈ S))

private lemma left (x : ↥S) : b.reassemble d (.inl (b.core x)) = x.val := by
  simp [reassemble]

private lemma right (y : ↥(Sᶜ : Finset (Fin n))) : b.reassemble d (.inr (d.core y)) = y.val := by
  simp [reassemble]

end Fold

namespace Fold
variable {r : ℕ} (b : Fold S m) (d : Fold Sᶜ r)

private lemma reassemble_iso (hp : Separate G S) (hq : Separate G Sᶜ) :
    ∃ e : (b.push G).neighborSet b.tip ≃ (d.push G).neighborSet d.tip,
      Nonempty (starProduct (b.push G) (d.push G) b.tip d.tip e ≃g G) := by
  obtain ⟨e,he⟩ := b.pair d hp hq
  refine ⟨e,⟨⟨b.reassemble d,?_⟩⟩⟩
  rintro (u|u) (v|v)
  · obtain ⟨x,rfl⟩ := b.core.surjective u
    obtain ⟨y,rfl⟩ := b.core.surjective v
    rw [b.left, b.left, starProduct, fromRel_adj]
    change G.Adj x.val y.val ↔ _ ∧ ((b.push G).Adj (b.f x) (b.f y) ∨ (b.push G).Adj (b.f y) (b.f x))
    rw [b.inside_iff x.property y.property, b.inside_iff y.property x.property]
    constructor
    · intro h
      refine ⟨?_, Or.inl h⟩
      intro h'
      exact h.ne (congrArg Subtype.val (b.core.injective (Sum.inl.inj h')))
    · rintro ⟨_,a|a⟩
      · exact a
      · exact a.symm
  · obtain ⟨x,rfl⟩ := b.core.surjective u
    obtain ⟨y,rfl⟩ := d.core.surjective v
    rw [b.left, b.right, starProduct, fromRel_adj]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and, or_false]
    exact he x x.property y y.property
  · obtain ⟨x,rfl⟩ := d.core.surjective u
    obtain ⟨y,rfl⟩ := b.core.surjective v
    rw [b.right, b.left, starProduct, fromRel_adj, SimpleGraph.adj_comm]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and, false_or]
    exact he y y.property x x.property
  · obtain ⟨x,rfl⟩ := d.core.surjective u
    obtain ⟨y,rfl⟩ := d.core.surjective v
    rw [b.right, b.right, starProduct, fromRel_adj]
    change G.Adj x.val y.val ↔ _ ∧ ((d.push G).Adj (d.f x) (d.f y) ∨ (d.push G).Adj (d.f y) (d.f x))
    rw [d.inside_iff x.property y.property, d.inside_iff y.property x.property]
    constructor
    · intro h
      refine ⟨?_, Or.inl h⟩
      intro h'
      exact h.ne (congrArg Subtype.val (d.core.injective (Sum.inr.inj h')))
    · rintro ⟨_,a|a⟩
      · exact a
      · exact a.symm

end Fold

private theorem solve (parity_mod : OMA.R_arxiv_2504_12095_R1.H1) :
    OMA.R_arxiv_2504_12095_R1_H2_R1.H2 := by
  classical
  intro n G _ hb hd hf S hs ht hc cross
  have hco : Sᶜ.card = n - S.card := by rw [card_compl]; simp
  have hs' : 2 ≤ Sᶜ.card := by omega
  have hc' : cut G Sᶜ = 3 := (cut_compl G S).trans hc
  have hp := separated hb hd hf hs hc
  have hq := separated hb hd hf hs' hc'
  have he : Exact G S := fun F h r => cross F h ((reg_iff F).mp r)
  let b := contract S
  let d := contract Sᶜ
  have rb := b.push_reg G hp hd hc
  have rd := d.push_reg G hq hd hc'
  have bb := b.push_bip hb hd hc
  have bd := d.push_bip hb hd hc'
  have ho : ∃ x, x ∉ S := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Sᶜ.card by omega)
    exact ⟨x,mem_compl.mp hx⟩
  have ho' : ∃ x, x ∉ Sᶜ := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    exact ⟨x,fun h => mem_compl.mp h hx⟩
  have tb := b.push_tf hb hd hc hp he ho hf
  have td := d.push_tf hb hd hc' hq he.compl ho' hf
  refine ⟨S.card+1, Sᶜ.card+1,b.push G,d.push G,by omega,by omega,?_,?_,
    bb,bd,rb,rd,tb,td,b.tip,d.tip,b.reassemble_iso d hp hq⟩
  · by_contra h
    exact parity_mod _ 3 _ h (by decide) bb rb tb
  · by_contra h
    exact parity_mod _ 3 _ h (by decide) bd rd td

end CutContraction

open CutContraction in
theorem OMA.solution : OMA.R_arxiv_2504_12095_R1_H2_R1.H2 := by
  classical
  exact solve parity

import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R2_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith

/-!
# Reduction of Choi-Kwon-Park Corollary 6.2 (H1 of R1.H1.R2.H2.R1)

Every finite nonempty 3-uniform, 3-regular, linear, triangle-free hypergraph is 2-colorable.

In this reduction we prove completely in Lean:
1. Connected-component decomposition by strong induction on the number of hyperedges.
2. Hall's Marriage Theorem and 1-extendibility for cubic bipartite graphs (every edge lies in a
   perfect matching).
3. Seymour's easy direction via backward BFS on the contracted 2-regular Eulerian digraph: if two
   perfect matchings have opposite permutation signs, the resulting even directed cycle yields a
   proper 2-coloring of the hypergraph.
4. Minimal tight-cut contraction (bypassing Funk-Jackson-Labbate-Sheehan 2003): any connected
   det-extremal cubic bipartite graph of girth at least 8 either is already a cubic bipartite brace
   or contracts along a minimum-order tight cut to a simple cubic bipartite brace `K` with a
   distinguished vertex `z` such that `K - z` has girth at least 8 (forcing at least 8 vertices per
   part) and all perfect matchings using any fixed edge incident to `z` have the same sign.

This reduces the target cleanly to two standalone cubic-brace hypotheses:
- `H1`: McCuaig (2000), *Even dicycles*, Theorem 1 (every det-extremal simple cubic bipartite brace
  has 7 vertices per part, namely the Heawood graph).
- `H2`: Impossibility of a single-edge-flip Pfaffian signing on a simple cubic bipartite brace with
  at least 8 vertices per part whose vertex-deleted subgraph `G - z` has girth at least 8
  (a consequence of Robertson-Seymour-Thomas 1999 / McCuaig 2004, or of McCuaig 2000 via the
  double vertex-sum `K ⊕_z K^T`).
-/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R2_H2_R1_H1_R1

open Finset
open scoped Classical

/-- McCuaig (2000): every det-extremal simple cubic bipartite brace has 7 vertices per part. -/
def H1 : Prop :=
  ∀ (k : ℕ) (adj : Fin k → Fin k → Prop),
    3 ≤ k →
    (∀ i, (Finset.univ.filter (fun j => adj i j)).card = 3) →
    (∀ j, (Finset.univ.filter (fun i => adj i j)).card = 3) →
    (∀ S : Finset (Fin k), 1 ≤ S.card → S.card + 2 ≤ k →
      S.card + 2 ≤ (Finset.univ.filter (fun j => ∃ i ∈ S, adj i j)).card) →
    (∃ s : ℤ, ∀ σ : Equiv.Perm (Fin k), (∀ i, adj i (σ i)) → (Equiv.Perm.sign σ : ℤ) = s) →
    k = 7

/-- No simple cubic bipartite brace with at least 8 vertices per part and girth at least 8 outside a
vertex `z` admits a Pfaffian signing with a single negative edge `(z, b₀)`. -/
def H2 : Prop :=
  ∀ (k : ℕ) (adj : Fin k → Fin k → Prop) (z b₀ : Fin k),
    8 ≤ k → adj z b₀ →
    (∀ i, (Finset.univ.filter (fun j => adj i j)).card = 3) →
    (∀ j, (Finset.univ.filter (fun i => adj i j)).card = 3) →
    (∀ S : Finset (Fin k), 1 ≤ S.card → S.card + 2 ≤ k →
      S.card + 2 ≤ (Finset.univ.filter (fun j => ∃ i ∈ S, adj i j)).card) →
    (∀ a₁ a₂ b₁ b₂ : Fin k, a₁ ≠ z → a₂ ≠ z → a₁ ≠ a₂ → b₁ ≠ b₂ →
      adj a₁ b₁ → adj a₁ b₂ → adj a₂ b₁ → adj a₂ b₂ → False) →
    (∀ a₁ a₂ a₃ b₁ b₂ b₃ : Fin k, a₁ ≠ z → a₂ ≠ z → a₃ ≠ z →
      a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ → b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
      adj a₁ b₁ → adj a₁ b₂ → adj a₂ b₂ → adj a₂ b₃ → adj a₃ b₃ → adj a₃ b₁ → False) →
    (∃ s : ℤ, ∀ σ : Equiv.Perm (Fin k), (∀ i, adj i (σ i)) →
      (Equiv.Perm.sign σ : ℤ) * (if σ z = b₀ then (-1 : ℤ) else 1) = s) →
    False

section Helpers

/- ### 1. Double counting, Hall's theorem, and 1-extendibility for cubic bipartite graphs -/

private lemma sum_filter_comm {k : ℕ} (adj : Fin k → Fin k → Prop)
    (S T : Finset (Fin k)) :
    ∑ i ∈ S, (T.filter (fun j => adj i j)).card =
      ∑ j ∈ T, (S.filter (fun i => adj i j)).card := by
  simp_rw [Finset.card_filter]
  exact Finset.sum_comm

private lemma hall_le_of_cubic {k : ℕ} {adj : Fin k → Fin k → Prop}
    (hrow : ∀ i, (univ.filter (fun j => adj i j)).card = 3)
    (hcol : ∀ j, (univ.filter (fun i => adj i j)).card = 3)
    (S : Finset (Fin k)) :
    S.card ≤ (univ.filter (fun j => ∃ i ∈ S, adj i j)).card := by
  let N := univ.filter (fun j => ∃ i ∈ S, adj i j)
  have h1 : ∑ i ∈ S, (N.filter (fun j => adj i j)).card = 3 * S.card := by
    have heq : ∀ i ∈ S, N.filter (fun j => adj i j) = univ.filter (fun j => adj i j) := by
      intro i hi
      ext j
      simp only [N, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      exact fun hij => ⟨i, hi, hij⟩
    calc
      ∑ i ∈ S, (N.filter (fun j => adj i j)).card
          = ∑ i ∈ S, (univ.filter (fun j => adj i j)).card :=
            Finset.sum_congr rfl fun i hi => by rw [heq i hi]
      _ = ∑ _i ∈ S, 3 := Finset.sum_congr rfl fun i _ => hrow i
      _ = 3 * S.card := by simp [mul_comm]
  have h2 : ∑ j ∈ N, (S.filter (fun i => adj i j)).card ≤ 3 * N.card := by
    calc
      ∑ j ∈ N, (S.filter (fun i => adj i j)).card
          ≤ ∑ j ∈ N, (univ.filter (fun i => adj i j)).card :=
            Finset.sum_le_sum fun j _ =>
              Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))
      _ = ∑ _j ∈ N, 3 := Finset.sum_congr rfl fun j _ => hcol j
      _ = 3 * N.card := by simp [mul_comm]
  rw [← sum_filter_comm adj S N, h1] at h2
  change S.card ≤ N.card
  omega

private lemma exists_perm_of_cubic {k : ℕ} {adj : Fin k → Fin k → Prop}
    (hrow : ∀ i, (univ.filter (fun j => adj i j)).card = 3)
    (hcol : ∀ j, (univ.filter (fun i => adj i j)).card = 3) :
    ∃ σ : Equiv.Perm (Fin k), ∀ i, adj i (σ i) := by
  have hhall : ∀ A : Finset (Fin k), A.card ≤ (univ.filter (fun b => ∃ a ∈ A, adj a b)).card :=
    hall_le_of_cubic hrow hcol
  obtain ⟨f, hfinj, hfadj⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective adj).mp
    (fun A => by convert hhall A)
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hfinj), hfadj⟩

private lemma exists_perm_through_edge {k : ℕ} {adj : Fin k → Fin k → Prop}
    (hrow : ∀ i, (univ.filter (fun j => adj i j)).card = 3)
    (hcol : ∀ j, (univ.filter (fun i => adj i j)).card = 3)
    {a b : Fin k} (hab : adj a b) :
    ∃ σ : Equiv.Perm (Fin k), σ a = b ∧ ∀ i, adj i (σ i) := by
  let r : {i : Fin k // i ≠ a} → {j : Fin k // j ≠ b} → Prop := fun i j => adj i.1 j.1
  have hhall : ∀ U : Finset {i : Fin k // i ≠ a},
      U.card ≤ (univ.filter (fun j : {j : Fin k // j ≠ b} => ∃ i ∈ U, r i j)).card := by
    intro U
    let S : Finset (Fin k) := U.image Subtype.val
    let Nsub : Finset {j : Fin k // j ≠ b} := univ.filter (fun j => ∃ i ∈ U, r i j)
    let N : Finset (Fin k) := Nsub.image Subtype.val
    have hScard : S.card = U.card := Finset.card_image_of_injective U Subtype.val_injective
    have hNcard : N.card = Nsub.card := Finset.card_image_of_injective Nsub Subtype.val_injective
    have haS : a ∉ S := by
      simp only [S, mem_image, not_exists, not_and]
      intro x _ hx
      exact x.2 hx
    have hbN : b ∉ N := by
      simp only [N, mem_image, not_exists, not_and]
      intro y _ hy
      exact y.2 hy
    have hsub : univ.filter (fun j => ∃ i ∈ S, adj i j) ⊆ insert b N := by
      intro j hj
      obtain ⟨i, hiS, hij⟩ := (mem_filter.mp hj).2
      by_cases hjb : j = b
      · exact mem_insert.mpr (Or.inl hjb)
      · apply mem_insert_of_mem
        obtain ⟨x, hxU, rfl⟩ := mem_image.mp hiS
        exact mem_image.mpr ⟨⟨j, hjb⟩, mem_filter.mpr ⟨mem_univ _, ⟨x, hxU, hij⟩⟩, rfl⟩
    have h1 : ∑ i ∈ S, ((insert b N).filter (fun j => adj i j)).card = 3 * S.card := by
      have heq : ∀ i ∈ S, (insert b N).filter (fun j => adj i j) =
          univ.filter (fun j => adj i j) := by
        intro i hi
        ext j
        simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
        intro hij
        exact hsub (mem_filter.mpr ⟨mem_univ _, ⟨i, hi, hij⟩⟩)
      calc
        ∑ i ∈ S, ((insert b N).filter (fun j => adj i j)).card
            = ∑ i ∈ S, (univ.filter (fun j => adj i j)).card :=
              Finset.sum_congr rfl fun i hi => by rw [heq i hi]
        _ = ∑ _i ∈ S, 3 := Finset.sum_congr rfl fun i _ => hrow i
        _ = 3 * S.card := by simp [mul_comm]
    have hbdeg : (S.filter (fun i => adj i b)).card ≤ 2 := by
      have hsubb : S.filter (fun i => adj i b) ⊆ (univ.filter (fun i => adj i b)).erase a := by
        intro i hi
        obtain ⟨hiS, hib⟩ := mem_filter.mp hi
        exact mem_erase.mpr ⟨fun h => haS (h ▸ hiS), mem_filter.mpr ⟨mem_univ _, hib⟩⟩
      have ha_mem : a ∈ univ.filter (fun i => adj i b) := mem_filter.mpr ⟨mem_univ _, hab⟩
      have hcard := Finset.card_le_card hsubb
      rw [Finset.card_erase_of_mem ha_mem, hcol b] at hcard
      exact hcard
    have h2 : ∑ j ∈ insert b N, (S.filter (fun i => adj i j)).card ≤ 2 + 3 * N.card := by
      rw [Finset.sum_insert hbN]
      have hNsum : ∑ j ∈ N, (S.filter (fun i => adj i j)).card ≤ 3 * N.card := by
        calc
          ∑ j ∈ N, (S.filter (fun i => adj i j)).card
              ≤ ∑ j ∈ N, (univ.filter (fun i => adj i j)).card :=
                Finset.sum_le_sum fun j _ =>
                  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))
          _ = ∑ _j ∈ N, 3 := Finset.sum_congr rfl fun j _ => hcol j
          _ = 3 * N.card := by simp [mul_comm]
      omega
    rw [← sum_filter_comm adj S (insert b N), h1] at h2
    change U.card ≤ Nsub.card
    omega
  obtain ⟨f, hfinj, hfadj⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp
    (fun U => by convert hhall U)
  let g : Fin k → Fin k := fun i => if hi : i = a then b else (f ⟨i, hi⟩).1
  have hginj : Function.Injective g := by
    intro x y hxy
    by_cases hx : x = a <;> by_cases hy : y = a
    · exact hx.trans hy.symm
    · simp only [g, hx, hy, ↓reduceDIte] at hxy
      exact ((f ⟨y, hy⟩).2 hxy.symm).elim
    · simp only [g, hx, hy, ↓reduceDIte] at hxy
      exact ((f ⟨x, hx⟩).2 hxy).elim
    · simp only [g, hx, hy, ↓reduceDIte] at hxy
      have hfeq : f ⟨x, hx⟩ = f ⟨y, hy⟩ := Subtype.ext hxy
      exact congrArg Subtype.val (hfinj hfeq)
  refine ⟨Equiv.ofBijective g ((Finite.injective_iff_bijective).mp hginj), ?_, ?_⟩
  · simp [g]
  · intro i
    by_cases hi : i = a
    · subst hi; simp [g, hab]
    · simp only [Equiv.ofBijective_apply, g, hi, ↓reduceDIte]
      exact hfadj ⟨i, hi⟩

/- ### 2. Opposite-sign perfect matchings yield a 2-coloring via backward BFS -/

private lemma exists_odd_sign_cycle_factor {m : ℕ} {τ : Equiv.Perm (Fin m)}
    (hτ : Equiv.Perm.sign τ = -1) :
    ∃ γ : Equiv.Perm (Fin m), γ.IsCycle ∧ Equiv.Perm.sign γ = -1 ∧
      ∀ x ∈ γ.support, γ x = τ x := by
  have hprod : τ.cycleFactorsFinset.noncommProd id
      (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint τ |>.imp fun _ _ h => h.commute) = τ :=
    Equiv.Perm.cycleFactorsFinset_noncommProd τ _
  have hsign : (∏ γ ∈ τ.cycleFactorsFinset, Equiv.Perm.sign γ) = -1 := by
    calc
      ∏ γ ∈ τ.cycleFactorsFinset, Equiv.Perm.sign γ
          = Equiv.Perm.sign (τ.cycleFactorsFinset.noncommProd id
              (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint τ |>.imp fun _ _ h => h.commute)) := by
            rw [Finset.map_noncommProd, Finset.noncommProd_eq_prod]
            rfl
      _ = Equiv.Perm.sign τ := by rw [hprod]
      _ = -1 := hτ
  have hex : ∃ γ ∈ τ.cycleFactorsFinset, Equiv.Perm.sign γ ≠ 1 := by
    by_contra hall
    push Not at hall
    have h1 : (∏ γ ∈ τ.cycleFactorsFinset, Equiv.Perm.sign γ) = 1 :=
      Finset.prod_eq_one hall
    rw [h1] at hsign
    exact absurd hsign (by decide)
  obtain ⟨γ, hγmem, hγne⟩ := hex
  have hγsign : Equiv.Perm.sign γ = -1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign γ) with h | h
    · exact (hγne h).elim
    · exact h
  obtain ⟨hcyc, heq⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff).mp hγmem
  exact ⟨γ, hcyc, hγsign, heq⟩

private lemma color_of_even_cycle {m : ℕ} {R : Fin m → Fin m → Prop}
    {γ : Equiv.Perm (Fin m)} (hcyc : γ.IsCycle) (hsign : Equiv.Perm.sign γ = -1)
    (hR : ∀ x ∈ γ.support, R x (γ x))
    (hreach : ∀ x : Fin m, ∃ d : ℕ, ∃ f : Fin (d + 1) → Fin m,
      f 0 = x ∧ f ⟨d, Nat.lt_succ_self d⟩ ∈ γ.support ∧
      ∀ t : Fin d, R (f t.castSucc) (f t.succ)) :
    ∃ c : Fin m → Bool, ∀ x : Fin m, ∃ y : Fin m, R x y ∧ c x ≠ c y := by
  have heven : Even γ.support.card := by
    have hs := hcyc.sign
    rw [hsign] at hs
    have hpow : (-1 : ℤˣ) ^ γ.support.card = 1 := by
      have h1 : (-1 : ℤˣ) * (-1) = 1 := by decide
      calc
        (-1 : ℤˣ) ^ γ.support.card = (-1) * (-((-1 : ℤˣ) ^ γ.support.card)) := by
          simp
        _ = (-1) * (-1) := by rw [← hs]
        _ = 1 := h1
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    rw [hodd.neg_one_pow] at hpow
    exact absurd hpow (by decide)
  have hcyc' := hcyc
  obtain ⟨x₀, hx₀ne, _⟩ := hcyc'
  have hx₀ : x₀ ∈ γ.support := Equiv.Perm.mem_support.mpr hx₀ne
  have hidx_ex : ∀ x ∈ γ.support, ∃ i : ℕ, (γ ^ i) x₀ = x := fun x hx =>
    hcyc.exists_pow_eq hx₀ne (Equiv.Perm.mem_support.mp hx)
  let c₀ : Fin m → Bool := fun x =>
    if hx : x ∈ γ.support then decide (Nat.find (hidx_ex x hx) % 2 = 0) else false
  have hc₀ : ∀ x ∈ γ.support, c₀ x ≠ c₀ (γ x) := by
    intro x hx
    have hγx : γ x ∈ γ.support := by
      rw [Equiv.Perm.mem_support] at hx ⊢
      exact fun h => hx (γ.injective h)
    let a := Nat.find (hidx_ex x hx)
    let b := Nat.find (hidx_ex (γ x) hγx)
    have ha : (γ ^ a) x₀ = x := Nat.find_spec (hidx_ex x hx)
    have hb : (γ ^ b) x₀ = γ x := Nat.find_spec (hidx_ex (γ x) hγx)
    have ha1 : (γ ^ (a + 1)) x₀ = γ x := by
      rw [pow_succ', Equiv.Perm.mul_apply, ha]
    have hparity : a % 2 ≠ b % 2 := by
      have hdvd : ∀ p q : ℕ, p ≤ q → (γ ^ p) x₀ = (γ ^ q) x₀ → γ.support.card ∣ q - p := by
        intro p q hpq heq
        have hfix : (γ ^ (q - p)) ((γ ^ p) x₀) = (γ ^ p) x₀ := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hpq, heq]
        have hmemp : γ ((γ ^ p) x₀) ≠ (γ ^ p) x₀ := by
          intro h
          have h' : (γ ^ p) (γ x₀) = (γ ^ p) x₀ := by
            rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply, h]
          exact hx₀ne ((γ ^ p).injective h')
        have hpow1 : γ ^ (q - p) = 1 := hcyc.pow_eq_one_iff.mpr ⟨(γ ^ p) x₀, hmemp, hfix⟩
        rw [← hcyc.orderOf]
        exact orderOf_dvd_of_pow_eq_one hpow1
      obtain ⟨r, hr⟩ := heven
      have h2dvd : ∀ p q : ℕ, p ≤ q → (γ ^ p) x₀ = (γ ^ q) x₀ → 2 ∣ q - p := by
        intro p q hpq heq
        have h := hdvd p q hpq heq
        rw [hr] at h
        exact dvd_trans ⟨r, by omega⟩ h
      rcases le_total (a + 1) b with hle | hle
      · obtain ⟨t, ht⟩ := h2dvd (a + 1) b hle (ha1.trans hb.symm)
        omega
      · obtain ⟨t, ht⟩ := h2dvd b (a + 1) hle (hb.trans ha1.symm)
        omega
    simp only [c₀, hx, hγx, ↓reduceDIte]
    intro heq
    have hiff : (a % 2 = 0) ↔ (b % 2 = 0) := by
      simpa using congrArg (fun q : Bool => q = true) heq
    omega
  let dist : Fin m → ℕ := fun x => Nat.find (hreach x)
  have hdist0 : ∀ x, dist x = 0 → x ∈ γ.support := by
    intro x hx
    have hspec := Nat.find_spec (hreach x)
    rw [show Nat.find (hreach x) = 0 from hx] at hspec
    obtain ⟨f, hf0, hfd, _⟩ := hspec
    rwa [← hf0]
  have hdist_step : ∀ x d, dist x = d + 1 → ∃ y, R x y ∧ dist y ≤ d := by
    intro x d hx
    have hspec := Nat.find_spec (hreach x)
    rw [show Nat.find (hreach x) = d + 1 from hx] at hspec
    obtain ⟨f, hf0, hfd, hfR⟩ := hspec
    refine ⟨f 1, ?_, ?_⟩
    · have h0 := hfR ⟨0, Nat.zero_lt_succ d⟩
      simpa [hf0] using h0
    · apply Nat.find_min' (hreach (f 1))
      refine ⟨fun i => f i.succ, rfl, hfd, fun t => hfR t.succ⟩
  have hind : ∀ k : ℕ, ∃ c : Fin m → Bool,
      ∀ x : Fin m, dist x ≤ k → ∃ y : Fin m, R x y ∧ dist y ≤ k ∧ c x ≠ c y := by
    intro k
    induction k with
    | zero =>
      refine ⟨c₀, fun x hx => ?_⟩
      have hxC : x ∈ γ.support := hdist0 x (Nat.le_zero.mp hx)
      have hγxC : γ x ∈ γ.support := by
        rw [Equiv.Perm.mem_support] at hxC ⊢
        exact fun h => hxC (γ.injective h)
      have hdistγ : dist (γ x) = 0 := by
        apply Nat.eq_zero_of_le_zero
        apply Nat.find_min' (hreach (γ x))
        exact ⟨fun _ => γ x, rfl, hγxC, fun t => Fin.elim0 t⟩
      exact ⟨γ x, hR x hxC, by omega, hc₀ x hxC⟩
    | succ k ih =>
      obtain ⟨c, hc⟩ := ih
      let p : Fin m → Fin m := fun x =>
        if h : dist x = k + 1 then Classical.choose (hdist_step x k h) else x
      let c' : Fin m → Bool := fun x =>
        if dist x = k + 1 then !(c (p x)) else c x
      refine ⟨c', fun x hx => ?_⟩
      by_cases hxk : dist x = k + 1
      · have hspec := Classical.choose_spec (hdist_step x k hxk)
        have hpx_R : R x (p x) := by simpa [p, hxk] using hspec.1
        have hpx_le : dist (p x) ≤ k := by simpa [p, hxk] using hspec.2
        have hpx_ne : dist (p x) ≠ k + 1 := by omega
        refine ⟨p x, hpx_R, by omega, ?_⟩
        simp only [c', hxk, hpx_ne, ↓reduceIte]
        cases c (p x) <;> decide
      · have hxle : dist x ≤ k := by omega
        obtain ⟨y, hxy, hyle, hne⟩ := hc x hxle
        have hyne : dist y ≠ k + 1 := by omega
        refine ⟨y, hxy, by omega, ?_⟩
        simpa [c', hxk, hyne] using hne
  let M := (univ : Finset (Fin m)).sup dist
  obtain ⟨c, hc⟩ := hind M
  refine ⟨c, fun x => ?_⟩
  obtain ⟨y, hxy, _, hne⟩ := hc x (Finset.le_sup (f := dist) (mem_univ x))
  exact ⟨y, hxy, hne⟩

private lemma colorable_of_opposite_signs {m : ℕ} {adj : Fin m → Fin m → Prop}
    (hrow : ∀ i, (univ.filter (fun j => adj i j)).card = 3)
    (hcol : ∀ j, (univ.filter (fun i => adj i j)).card = 3)
    (hconn : ∀ S : Finset (Fin m), 1 ≤ S.card → S.card < m →
      S.card < (univ.filter (fun j => ∃ i ∈ S, adj i j)).card)
    {σ₁ σ₂ : Equiv.Perm (Fin m)}
    (hσ₁ : ∀ i, adj i (σ₁ i)) (hσ₂ : ∀ i, adj i (σ₂ i))
    (hneq : Equiv.Perm.sign σ₁ ≠ Equiv.Perm.sign σ₂) :
    ∃ c : Fin m → Bool, ∀ j : Fin m, ∃ i₁ i₂ : Fin m, adj i₁ j ∧ adj i₂ j ∧ c i₁ ≠ c i₂ := by
  let R : Fin m → Fin m → Prop := fun x y => y ≠ x ∧ adj y (σ₁ x)
  let τ : Equiv.Perm (Fin m) := σ₂⁻¹ * σ₁
  have hτsign : Equiv.Perm.sign τ = -1 := by
    rw [map_mul, map_inv]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ₁) with h1 | h1 <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ₂) with h2 | h2 <;>
      simp_all
  obtain ⟨γ, hcyc, hγsign, hγeq⟩ := exists_odd_sign_cycle_factor hτsign
  have hRγ : ∀ x ∈ γ.support, R x (γ x) := by
    intro x hx
    have hne : γ x ≠ x := Equiv.Perm.mem_support.mp hx
    have heq : γ x = τ x := hγeq x hx
    refine ⟨hne, ?_⟩
    rw [heq]
    have h := hσ₂ (τ x)
    simpa [τ] using h
  have hreach : ∀ x : Fin m, ∃ d : ℕ, ∃ f : Fin (d + 1) → Fin m,
      f 0 = x ∧ f ⟨d, Nat.lt_succ_self d⟩ ∈ γ.support ∧
      ∀ t : Fin d, R (f t.castSucc) (f t.succ) := by
    let T : Finset (Fin m) := univ.filter fun x =>
      ∃ d : ℕ, ∃ f : Fin (d + 1) → Fin m,
        f 0 = x ∧ f ⟨d, Nat.lt_succ_self d⟩ ∈ γ.support ∧
        ∀ t : Fin d, R (f t.castSucc) (f t.succ)
    have hTne : T.Nonempty := by
      obtain ⟨x₀, hx₀ne, _⟩ := hcyc
      have hx₀ : x₀ ∈ γ.support := Equiv.Perm.mem_support.mpr hx₀ne
      refine ⟨x₀, mem_filter.mpr ⟨mem_univ _, 0, fun _ => x₀, rfl, hx₀, fun t => Fin.elim0 t⟩⟩
    suffices hTall : T = univ by
      intro x
      have hxT : x ∈ T := hTall ▸ mem_univ x
      exact (mem_filter.mp hxT).2
    by_contra hne
    let U : Finset (Fin m) := Tᶜ
    have hUne : U.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hne
      ext x
      simp only [mem_univ, iff_true]
      by_contra hxT
      exact Finset.notMem_empty x (hempty ▸ mem_compl.mpr hxT)
    have hUpos : 1 ≤ U.card := Finset.card_pos.mpr hUne
    have hUlt : U.card < m := by
      have hTpos : 0 < T.card := Finset.card_pos.mpr hTne
      have hsum : U.card + T.card = m := by
        simp [U, Finset.card_compl_add_card]
      omega
    have hnoUT : ∀ u ∈ U, ∀ t ∈ T, ¬ R u t := by
      intro u hu t ht hRut
      obtain ⟨d, f, hf0, hfd, hfR⟩ := (mem_filter.mp ht).2
      have huT : u ∈ T := by
        refine mem_filter.mpr ⟨mem_univ _, d + 1, Fin.cons u f, rfl, hfd, ?_⟩
        intro i
        refine Fin.cases ?_ ?_ i
        · simpa [hf0] using hRut
        · intro j
          exact hfR j
      exact (mem_compl.mp hu) huT
    have hout : ∀ x : Fin m, (univ.filter (fun y => R x y)).card = 2 := by
      intro x
      have heq : univ.filter (fun y => R x y) =
          (univ.filter (fun y => adj y (σ₁ x))).erase x := by
        ext y
        simp [R]
      have hmem : x ∈ univ.filter (fun y => adj y (σ₁ x)) := mem_filter.mpr ⟨mem_univ _, hσ₁ x⟩
      rw [heq, Finset.card_erase_of_mem hmem, hcol (σ₁ x)]
    have hin : ∀ y : Fin m, (univ.filter (fun x => R x y)).card = 2 := by
      intro y
      have hcard : (univ.filter (fun x => R x y)).card =
          ((univ.filter (fun j => adj y j)).erase (σ₁ y)).card := by
        refine Finset.card_bij (fun x _ => σ₁ x) ?_ ?_ ?_
        · intro x hx
          obtain ⟨hxy, hadj⟩ := (mem_filter.mp hx).2
          exact mem_erase.mpr ⟨fun h => hxy (σ₁.injective h.symm), mem_filter.mpr ⟨mem_univ _, hadj⟩⟩
        · intro x₁ _ x₂ _ h
          exact σ₁.injective h
        · intro j hj
          obtain ⟨hjne, hjadj⟩ := mem_erase.mp hj
          refine ⟨σ₁.symm j, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, σ₁.apply_symm_apply j⟩
          · intro h
            exact hjne (by rw [h, σ₁.apply_symm_apply])
          · simpa using (mem_filter.mp hjadj).2
      have hmem : σ₁ y ∈ univ.filter (fun j => adj y j) := mem_filter.mpr ⟨mem_univ _, hσ₁ y⟩
      rw [hcard, Finset.card_erase_of_mem hmem, hrow y]
    have hUU_eq : ∑ u ∈ U, (U.filter (fun v => R u v)).card = 2 * U.card := by
      have heq : ∀ u ∈ U, U.filter (fun v => R u v) = univ.filter (fun v => R u v) := by
        intro u hu
        ext v
        simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
        intro huv
        by_contra hvU
        have hvT : v ∈ T := not_not.mp (fun hv => hvU (mem_compl.mpr hv))
        exact hnoUT u hu v hvT huv
      calc
        ∑ u ∈ U, (U.filter (fun v => R u v)).card
            = ∑ u ∈ U, (univ.filter (fun v => R u v)).card :=
              Finset.sum_congr rfl fun u hu => by rw [heq u hu]
        _ = ∑ _u ∈ U, 2 := Finset.sum_congr rfl fun u _ => hout u
        _ = 2 * U.card := by simp [mul_comm]
    have hnoTU : ∀ t ∈ T, ∀ u ∈ U, ¬ R t u := by
      by_contra hex
      push Not at hex
      obtain ⟨t₀, ht₀, u₀, hu₀, hRt₀u₀⟩ := hex
      have hstrict : (U.filter (fun x => R x u₀)).card < (univ.filter (fun x => R x u₀)).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset_filter _ (Finset.subset_univ U))]
        exact ⟨t₀, mem_filter.mpr ⟨mem_univ _, hRt₀u₀⟩, fun h => (mem_compl.mp (mem_filter.mp h).1) ht₀⟩
      have hlt : ∑ v ∈ U, (U.filter (fun x => R x v)).card <
          ∑ v ∈ U, (univ.filter (fun x => R x v)).card :=
        Finset.sum_lt_sum
          (fun v _ => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ U)))
          ⟨u₀, hu₀, hstrict⟩
      have h2U : ∑ v ∈ U, (univ.filter (fun x => R x v)).card = 2 * U.card := by
        calc
          ∑ v ∈ U, (univ.filter (fun x => R x v)).card = ∑ _v ∈ U, 2 :=
            Finset.sum_congr rfl fun v _ => hin v
          _ = 2 * U.card := by simp [mul_comm]
      have hcomm : ∑ v ∈ U, (U.filter (fun x => R x v)).card =
          ∑ u ∈ U, (U.filter (fun v => R u v)).card := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      rw [hcomm, hUU_eq, h2U] at hlt
      exact (lt_irrefl _) hlt
    have hNsub : univ.filter (fun j => ∃ i ∈ U, adj i j) ⊆ U.image σ₁ := by
      intro j hj
      obtain ⟨u, huU, huj⟩ := (mem_filter.mp hj).2
      let x := σ₁.symm j
      have hxj : σ₁ x = j := σ₁.apply_symm_apply j
      refine mem_image.mpr ⟨x, ?_, hxj⟩
      by_contra hxU
      have hxT : x ∈ T := not_not.mp (fun hx => hxU (mem_compl.mpr hx))
      have hux : u ≠ x := fun h => hxU (h ▸ huU)
      exact hnoTU x hxT u huU ⟨hux, hxj.symm ▸ huj⟩
    have hle := Finset.card_le_card hNsub
    rw [Finset.card_image_of_injective U σ₁.injective] at hle
    have hgt := hconn U hUpos hUlt
    omega
  obtain ⟨c, hc⟩ := color_of_even_cycle hcyc hγsign hRγ hreach
  refine ⟨c, fun j => ?_⟩
  let x := σ₁.symm j
  obtain ⟨y, ⟨_, hy⟩, hne⟩ := hc x
  have hxj : σ₁ x = j := σ₁.apply_symm_apply j
  exact ⟨x, y, hxj ▸ hσ₁ x, hxj ▸ hy, hne⟩

/- ### 3. Girth at least 8 outside a single vertex `z` forces `8 ≤ k` -/

private lemma eight_le_of_girth8_avoid_z {k : ℕ} {adj : Fin k → Fin k → Prop} {z : Fin k}
    (hk : 3 ≤ k)
    (hrow : ∀ i, (univ.filter (fun j => adj i j)).card = 3)
    (hcol : ∀ j, (univ.filter (fun i => adj i j)).card = 3)
    (hno4 : ∀ a₁ a₂ b₁ b₂ : Fin k, a₁ ≠ z → a₂ ≠ z → a₁ ≠ a₂ → b₁ ≠ b₂ →
      adj a₁ b₁ → adj a₁ b₂ → adj a₂ b₁ → adj a₂ b₂ → False)
    (hno6 : ∀ a₁ a₂ a₃ b₁ b₂ b₃ : Fin k, a₁ ≠ z → a₂ ≠ z → a₃ ≠ z →
      a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ → b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
      adj a₁ b₁ → adj a₁ b₂ → adj a₂ b₂ → adj a₂ b₃ → adj a₃ b₃ → adj a₃ b₁ → False) :
    8 ≤ k := by
  have hk4 : 4 ≤ k := by
    by_contra hlt
    have hk3 : k = 3 := by omega
    subst hk3
    have hall : ∀ i j : Fin 3, adj i j := by
      intro i j
      have hcard := hrow i
      have heq : univ.filter (fun b => adj i b) = univ :=
        Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hcard)
      exact (mem_filter.mp (heq ▸ mem_univ j)).2
    have hexA : ((univ : Finset (Fin 3)).erase z).card = 2 := by
      rw [Finset.card_erase_of_mem (mem_univ z), Finset.card_univ, Fintype.card_fin]
    obtain ⟨a₁, ha₁, a₂, ha₂, ha₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < ((univ : Finset (Fin 3)).erase z).card)
    exact hno4 a₁ a₂ 0 1 (ne_of_mem_erase ha₁) (ne_of_mem_erase ha₂) ha₁₂ (by decide)
      (hall a₁ 0) (hall a₁ 1) (hall a₂ 0) (hall a₂ 1)
  have hexu : ∃ u : Fin k, ¬ adj z u := by
    by_contra hall
    push Not at hall
    have heq : univ.filter (fun j => adj z j) = univ := by
      ext j; simp [hall j]
    have hcard := hrow z
    rw [heq, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨u, hzu⟩ := hexu
  let Au := univ.filter (fun a => adj a u)
  have hAucard : Au.card = 3 := hcol u
  have hzAu : z ∉ Au := fun h => hzu (mem_filter.mp h).2
  obtain ⟨a₁, a₂, a₃, ha₁₂, ha₁₃, ha₂₃, hAueq⟩ := Finset.card_eq_three.mp hAucard
  have ha₁Au : a₁ ∈ Au := by rw [hAueq]; simp
  have ha₂Au : a₂ ∈ Au := by rw [hAueq]; simp
  have ha₃Au : a₃ ∈ Au := by rw [hAueq]; simp
  have ha₁z : a₁ ≠ z := fun h => hzAu (h ▸ ha₁Au)
  have ha₂z : a₂ ≠ z := fun h => hzAu (h ▸ ha₂Au)
  have ha₃z : a₃ ≠ z := fun h => hzAu (h ▸ ha₃Au)
  have ha₁u : adj a₁ u := (mem_filter.mp ha₁Au).2
  have ha₂u : adj a₂ u := (mem_filter.mp ha₂Au).2
  have ha₃u : adj a₃ u := (mem_filter.mp ha₃Au).2
  let P₁ := (univ.filter (fun b => adj a₁ b)).erase u
  let P₂ := (univ.filter (fun b => adj a₂ b)).erase u
  let P₃ := (univ.filter (fun b => adj a₃ b)).erase u
  have hP₁ : P₁.card = 2 := by
    rw [Finset.card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, ha₁u⟩), hrow a₁]
  have hP₂ : P₂.card = 2 := by
    rw [Finset.card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, ha₂u⟩), hrow a₂]
  have hP₃ : P₃.card = 2 := by
    rw [Finset.card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, ha₃u⟩), hrow a₃]
  have hdisj : ∀ x y : Fin k, x ≠ z → y ≠ z → x ≠ y → adj x u → adj y u →
      Disjoint ((univ.filter (fun b => adj x b)).erase u)
               ((univ.filter (fun b => adj y b)).erase u) := by
    intro x y hxz hyz hxy hxu hyu
    rw [Finset.disjoint_left]
    intro b hbx hby
    exact hno4 x y u b hxz hyz hxy (ne_of_mem_erase hbx).symm hxu
      (mem_filter.mp (mem_of_mem_erase hbx)).2 hyu (mem_filter.mp (mem_of_mem_erase hby)).2
  have hd12 : Disjoint P₁ P₂ := hdisj a₁ a₂ ha₁z ha₂z ha₁₂ ha₁u ha₂u
  have hd13 : Disjoint P₁ P₃ := hdisj a₁ a₃ ha₁z ha₃z ha₁₃ ha₁u ha₃u
  have hd23 : Disjoint P₂ P₃ := hdisj a₂ a₃ ha₂z ha₃z ha₂₃ ha₂u ha₃u
  have huP : u ∉ P₁ ∪ P₂ ∪ P₃ := by simp [P₁, P₂, P₃]
  have hP123_card : (P₁ ∪ P₂ ∪ P₃).card = 6 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.card_union_of_disjoint hd12, hP₁, hP₂, hP₃]
  have hB_card : (insert u (P₁ ∪ P₂ ∪ P₃)).card = 7 := by
    rw [Finset.card_insert_of_notMem huP, hP123_card]
  have hk7 : 7 ≤ k := by
    have h := Finset.card_le_univ (insert u (P₁ ∪ P₂ ∪ P₃))
    rw [hB_card, Fintype.card_fin] at h
    exact h
  by_contra hlt8
  have hk_eq7 : k = 7 := by omega
  have hB_univ : insert u (P₁ ∪ P₂ ∪ P₃) = univ :=
    Finset.eq_univ_of_card _ (by rw [hB_card, Fintype.card_fin, hk_eq7])
  let Crows : Finset (Fin k) := (univ.erase z) \ Au
  have hAu_sub : Au ⊆ univ.erase z := fun a ha =>
    mem_erase.mpr ⟨fun h => hzAu (h ▸ ha), mem_univ a⟩
  have hCcard : Crows.card = 3 := by
    have huniv7 : (univ : Finset (Fin k)).card = 7 := by rw [Finset.card_univ, Fintype.card_fin, hk_eq7]
    rw [Finset.card_sdiff_of_subset hAu_sub, Finset.card_erase_of_mem (mem_univ z), huniv7, hAucard]
  have hC_hit : ∀ c ∈ Crows, (∃ b₁ ∈ P₁, adj c b₁) ∧ (∃ b₂ ∈ P₂, adj c b₂) := by
    intro c hc
    have hcz : c ≠ z := ne_of_mem_erase (mem_sdiff.mp hc).1
    have hcAu : c ∉ Au := (mem_sdiff.mp hc).2
    have hcu : ¬ adj c u := fun h => hcAu (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hNc_sub : univ.filter (fun b => adj c b) ⊆ P₁ ∪ P₂ ∪ P₃ := by
      intro b hb
      have hbu : b ≠ u := fun h => hcu (h ▸ (mem_filter.mp hb).2)
      have hmem : b ∈ insert u (P₁ ∪ P₂ ∪ P₃) := hB_univ ▸ mem_univ b
      exact (mem_insert.mp hmem).resolve_left hbu
    have hle1 : ∀ a : Fin k, a ∈ Au →
        ((univ.filter (fun b => adj c b)) ∩ ((univ.filter (fun b => adj a b)).erase u)).card ≤ 1 := by
      intro a ha
      apply Finset.card_le_one.mpr
      intro b₁ hb₁ b₂ hb₂
      by_contra hne
      have hca : c ≠ a := fun h => hcAu (h ▸ ha)
      have haz : a ≠ z := fun h => hzAu (h ▸ ha)
      exact hno4 c a b₁ b₂ hcz haz hca hne
        (mem_filter.mp (mem_inter.mp hb₁).1).2
        (mem_filter.mp (mem_inter.mp hb₂).1).2
        (mem_filter.mp (mem_of_mem_erase (mem_inter.mp hb₁).2)).2
        (mem_filter.mp (mem_of_mem_erase (mem_inter.mp hb₂).2)).2
    have h1 := hle1 a₁ ha₁Au
    have h2 := hle1 a₂ ha₂Au
    have h3 := hle1 a₃ ha₃Au
    let Nc := univ.filter (fun b => adj c b)
    have hsum : Nc.card = (Nc ∩ P₁).card + (Nc ∩ P₂).card + (Nc ∩ P₃).card := by
      have hunion : Nc = (Nc ∩ P₁) ∪ (Nc ∩ P₂) ∪ (Nc ∩ P₃) := by
        ext b
        simp only [mem_union, mem_inter]
        constructor
        · intro hb
          have := hNc_sub hb
          simp only [mem_union] at this
          tauto
        · tauto
      have h12 : Disjoint (Nc ∩ P₁) (Nc ∩ P₂) :=
        hd12.mono Finset.inter_subset_right Finset.inter_subset_right
      have h13 : Disjoint (Nc ∩ P₁) (Nc ∩ P₃) :=
        hd13.mono Finset.inter_subset_right Finset.inter_subset_right
      have h23 : Disjoint (Nc ∩ P₂) (Nc ∩ P₃) :=
        hd23.mono Finset.inter_subset_right Finset.inter_subset_right
      conv_lhs => rw [hunion]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
        Finset.card_union_of_disjoint h12]
    have hNc3 : Nc.card = 3 := hrow c
    change (Nc ∩ P₁).card ≤ 1 at h1
    change (Nc ∩ P₂).card ≤ 1 at h2
    change (Nc ∩ P₃).card ≤ 1 at h3
    have hpos1 : 0 < (Nc ∩ P₁).card := by omega
    have hpos2 : 0 < (Nc ∩ P₂).card := by omega
    obtain ⟨b₁, hb₁⟩ := Finset.card_pos.mp hpos1
    obtain ⟨b₂, hb₂⟩ := Finset.card_pos.mp hpos2
    exact ⟨⟨b₁, (mem_inter.mp hb₁).2, (mem_filter.mp (mem_inter.mp hb₁).1).2⟩,
           ⟨b₂, (mem_inter.mp hb₂).2, (mem_filter.mp (mem_inter.mp hb₂).1).2⟩⟩
  let f₁ : Fin k → Fin k := fun c =>
    if hc : c ∈ Crows then Classical.choose (hC_hit c hc).1 else u
  have hf₁_maps : Set.MapsTo f₁ (Crows : Set (Fin k)) (P₁ : Set (Fin k)) := by
    intro c hc
    have hc' : c ∈ Crows := hc
    simp only [f₁, hc', ↓reduceDIte]
    exact (Classical.choose_spec (hC_hit c hc').1).1
  have hnotinj : ¬ Set.InjOn f₁ (Crows : Set (Fin k)) := by
    intro hinj
    have hle := Finset.card_le_card_of_injOn f₁ hf₁_maps hinj
    omega
  simp only [Set.InjOn, not_forall] at hnotinj
  obtain ⟨c₁, hc₁, c₂, hc₂, hf₁eq, hc₁₂⟩ := hnotinj
  have hc₁' : c₁ ∈ Crows := hc₁
  have hc₂' : c₂ ∈ Crows := hc₂
  have hc₁z : c₁ ≠ z := ne_of_mem_erase (mem_sdiff.mp hc₁').1
  have hc₂z : c₂ ≠ z := ne_of_mem_erase (mem_sdiff.mp hc₂').1
  have hc₁a₂ : c₁ ≠ a₂ := fun h => (mem_sdiff.mp hc₁').2 (h ▸ ha₂Au)
  have hc₂a₂ : c₂ ≠ a₂ := fun h => (mem_sdiff.mp hc₂').2 (h ▸ ha₂Au)
  let b₁ := f₁ c₁
  have hb₁P₁ : b₁ ∈ P₁ := by
    simp only [b₁, f₁, hc₁', ↓reduceDIte]
    exact (Classical.choose_spec (hC_hit c₁ hc₁').1).1
  have hc₁b₁ : adj c₁ b₁ := by
    simp only [b₁, f₁, hc₁', ↓reduceDIte]
    exact (Classical.choose_spec (hC_hit c₁ hc₁').1).2
  have hc₂b₁ : adj c₂ b₁ := by
    rw [show b₁ = f₁ c₂ from hf₁eq]
    simp only [f₁, hc₂', ↓reduceDIte]
    exact (Classical.choose_spec (hC_hit c₂ hc₂').1).2
  obtain ⟨b₂, hb₂P₂, hc₁b₂⟩ := (hC_hit c₁ hc₁').2
  obtain ⟨b₂', hb₂'P₂, hc₂b₂'⟩ := (hC_hit c₂ hc₂').2
  have hb₁_ne_b₂ : b₁ ≠ b₂ := fun h => Finset.disjoint_left.mp hd12 hb₁P₁ (h ▸ hb₂P₂)
  have hb₁_ne_b₂' : b₁ ≠ b₂' := fun h => Finset.disjoint_left.mp hd12 hb₁P₁ (h ▸ hb₂'P₂)
  by_cases hbb : b₂ = b₂'
  · subst hbb
    exact hno4 c₁ c₂ b₁ b₂ hc₁z hc₂z hc₁₂ hb₁_ne_b₂ hc₁b₁ hc₁b₂ hc₂b₁ hc₂b₂'
  · exact hno6 c₁ c₂ a₂ b₂ b₁ b₂' hc₁z hc₂z ha₂z hc₁₂ hc₁a₂ hc₂a₂
      hb₁_ne_b₂.symm hbb hb₁_ne_b₂'
      hc₁b₂ hc₁b₁ hc₂b₁ hc₂b₂'
      (mem_filter.mp (mem_of_mem_erase hb₂'P₂)).2
      (mem_filter.mp (mem_of_mem_erase hb₂P₂)).2

/- ### 4. Minimal tight-cut contraction and sign preservation -/

private lemma tight_cut_contraction {m : ℕ} {adj : Fin m → Fin m → Prop}
    (hrow : ∀ i, (univ.filter (fun j => adj i j)).card = 3)
    (hcol : ∀ j, (univ.filter (fun i => adj i j)).card = 3)
    (hconn : ∀ S : Finset (Fin m), 1 ≤ S.card → S.card < m →
      S.card < (univ.filter (fun j => ∃ i ∈ S, adj i j)).card)
    (hno4 : ∀ a₁ a₂ b₁ b₂ : Fin m, a₁ ≠ a₂ → b₁ ≠ b₂ →
      adj a₁ b₁ → adj a₁ b₂ → adj a₂ b₁ → adj a₂ b₂ → False)
    (hno6 : ∀ a₁ a₂ a₃ b₁ b₂ b₃ : Fin m,
      a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ → b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
      adj a₁ b₁ → adj a₁ b₂ → adj a₂ b₂ → adj a₂ b₃ → adj a₃ b₃ → adj a₃ b₁ → False)
    (hdet : ∃ s : ℤ, ∀ σ : Equiv.Perm (Fin m), (∀ i, adj i (σ i)) → (Equiv.Perm.sign σ : ℤ) = s)
    (S : Finset (Fin m)) (hS1 : 1 ≤ S.card) (hS2 : S.card + 2 ≤ m)
    (hSN : (univ.filter (fun j => ∃ i ∈ S, adj i j)).card ≤ S.card + 1)
    (hminL : ∀ U : Finset (Fin m), 1 ≤ U.card → U.card < S.card →
      U.card + 2 ≤ (univ.filter (fun j => ∃ i ∈ U, adj i j)).card)
    (hminR : ∀ W : Finset (Fin m), 1 ≤ W.card → W.card < S.card →
      W.card + 2 ≤ (univ.filter (fun i => ∃ j ∈ W, adj i j)).card) :
    ∃ (k : ℕ) (adj₁ : Fin k → Fin k → Prop) (z : Fin k),
      8 ≤ k ∧
      (∀ i, (univ.filter (fun j => adj₁ i j)).card = 3) ∧
      (∀ j, (univ.filter (fun i => adj₁ i j)).card = 3) ∧
      (∀ U : Finset (Fin k), 1 ≤ U.card → U.card + 2 ≤ k →
        U.card + 2 ≤ (univ.filter (fun j => ∃ i ∈ U, adj₁ i j)).card) ∧
      (∀ a₁ a₂ b₁ b₂ : Fin k, a₁ ≠ z → a₂ ≠ z → a₁ ≠ a₂ → b₁ ≠ b₂ →
        adj₁ a₁ b₁ → adj₁ a₁ b₂ → adj₁ a₂ b₁ → adj₁ a₂ b₂ → False) ∧
      (∀ a₁ a₂ a₃ b₁ b₂ b₃ : Fin k, a₁ ≠ z → a₂ ≠ z → a₃ ≠ z →
        a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ → b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
        adj₁ a₁ b₁ → adj₁ a₁ b₂ → adj₁ a₂ b₂ → adj₁ a₂ b₃ → adj₁ a₃ b₃ → adj₁ a₃ b₁ → False) ∧
      (∀ σ₁ σ₂ : Equiv.Perm (Fin k), (∀ i, adj₁ i (σ₁ i)) → (∀ i, adj₁ i (σ₂ i)) →
        σ₁ z = σ₂ z → Equiv.Perm.sign σ₁ = Equiv.Perm.sign σ₂) := by
  let B₁ : Finset (Fin m) := univ.filter (fun j => ∃ i ∈ S, adj i j)
  have hB₁_gt : S.card < B₁.card := hconn S hS1 (by omega)
  change B₁.card ≤ S.card + 1 at hSN
  have hB₁_card : B₁.card = S.card + 1 := by omega
  have hS_ge2 : 2 ≤ S.card := by
    by_contra hlt
    have h1 : S.card = 1 := by omega
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    have heq : B₁ = univ.filter (fun j => adj a j) := by
      ext j; simp [B₁]
    rw [heq, hrow a] at hB₁_card
    simp at hB₁_card
  have hout_sum : ∑ b ∈ B₁, (Sᶜ.filter (fun a => adj a b)).card = 3 := by
    have hsplit : ∀ b ∈ B₁,
        (Sᶜ.filter (fun a => adj a b)).card + (S.filter (fun a => adj a b)).card = 3 := by
      intro b _
      have hunion : (Sᶜ.filter (fun a => adj a b)) ∪ (S.filter (fun a => adj a b)) =
          univ.filter (fun a => adj a b) := by
        ext a; simp only [mem_union, mem_filter, mem_compl, mem_univ, true_and]; tauto
      have hdisj : Disjoint (Sᶜ.filter (fun a => adj a b)) (S.filter (fun a => adj a b)) :=
        Finset.disjoint_left.mpr fun a h1 h2 => (mem_compl.mp (mem_filter.mp h1).1) (mem_filter.mp h2).1
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hcol b]
    have htot := Finset.sum_congr (s₁ := B₁) rfl hsplit
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hB₁_card] at htot
    have hSin : ∑ b ∈ B₁, (S.filter (fun a => adj a b)).card = 3 * S.card := by
      rw [← sum_filter_comm adj S B₁]
      have heq : ∀ i ∈ S, B₁.filter (fun j => adj i j) = univ.filter (fun j => adj i j) := by
        intro i hi
        ext j
        simp only [B₁, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
        exact fun hij => ⟨i, hi, hij⟩
      calc
        ∑ i ∈ S, (B₁.filter (fun j => adj i j)).card
            = ∑ i ∈ S, (univ.filter (fun j => adj i j)).card :=
              Finset.sum_congr rfl fun i hi => by rw [heq i hi]
        _ = ∑ _i ∈ S, 3 := Finset.sum_congr rfl fun i _ => hrow i
        _ = 3 * S.card := by simp [mul_comm]
    omega
  have hout_le1 : ∀ b ∈ B₁, (Sᶜ.filter (fun a => adj a b)).card ≤ 1 := by
    intro b hb
    by_contra hge2
    push Not at hge2
    have hsplit : (Sᶜ.filter (fun a => adj a b)).card + (S.filter (fun a => adj a b)).card = 3 := by
      have hunion : (Sᶜ.filter (fun a => adj a b)) ∪ (S.filter (fun a => adj a b)) =
          univ.filter (fun a => adj a b) := by
        ext a; simp only [mem_union, mem_filter, mem_compl, mem_univ, true_and]; tauto
      have hdisj : Disjoint (Sᶜ.filter (fun a => adj a b)) (S.filter (fun a => adj a b)) :=
        Finset.disjoint_left.mpr fun a h1 h2 => (mem_compl.mp (mem_filter.mp h1).1) (mem_filter.mp h2).1
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hcol b]
    obtain ⟨a, haS, hab⟩ := (mem_filter.mp hb).2
    have hSin_pos : 1 ≤ (S.filter (fun x => adj x b)).card :=
      Finset.card_pos.mpr ⟨a, mem_filter.mpr ⟨haS, hab⟩⟩
    have hSin1 : (S.filter (fun x => adj x b)).card = 1 := by omega
    let S' := S.erase a
    have hS'card : S'.card = S.card - 1 := Finset.card_erase_of_mem haS
    have hNsub : univ.filter (fun j => ∃ i ∈ S', adj i j) ⊆ B₁.erase b := by
      intro j hj
      obtain ⟨i, hiS', hij⟩ := (mem_filter.mp hj).2
      have hia : i ≠ a := ne_of_mem_erase hiS'
      have hiS : i ∈ S := mem_of_mem_erase hiS'
      refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨mem_univ _, ⟨i, hiS, hij⟩⟩⟩
      intro hjb
      subst hjb
      have heq := Finset.card_le_one.mp (le_of_eq hSin1) i (mem_filter.mpr ⟨hiS, hij⟩)
        a (mem_filter.mpr ⟨haS, hab⟩)
      exact hia heq
    have hle := Finset.card_le_card hNsub
    rw [Finset.card_erase_of_mem hb, hB₁_card] at hle
    have hmin := hminL S' (by omega) (by omega)
    omega
  let cutB : Finset (Fin m) := B₁.filter (fun b => (Sᶜ.filter (fun a => adj a b)).card = 1)
  have hcutB_card : cutB.card = 3 := by
    have hterm : ∀ b ∈ B₁, (Sᶜ.filter (fun a => adj a b)).card = if b ∈ cutB then 1 else 0 := by
      intro b hb
      have hle := hout_le1 b hb
      by_cases h1 : (Sᶜ.filter (fun a => adj a b)).card = 1
      · simp [cutB, hb, h1]
      · have h0 : (Sᶜ.filter (fun a => adj a b)).card = 0 := by omega
        simp [cutB, hb, h0]
    have hsum := Finset.sum_congr (s₁ := B₁) rfl hterm
    rw [hout_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
      mul_one] at hsum
    have hfilt : B₁.filter (fun b => b ∈ cutB) = cutB := by
      ext b; simp [cutB]
    rw [hfilt] at hsum
    exact hsum.symm
  let k : ℕ := S.card + 1
  have hk3 : 3 ≤ k := by omega
  have hcardA : Fintype.card (Option {a : Fin m // a ∈ S}) = k := by
    simp [k]
  have hcardB : Fintype.card {b : Fin m // b ∈ B₁} = k := by
    simp [k, hB₁_card]
  let eA : Fin k ≃ Option {a : Fin m // a ∈ S} := (Fintype.equivFinOfCardEq hcardA).symm
  let eB : Fin k ≃ {b : Fin m // b ∈ B₁} := (Fintype.equivFinOfCardEq hcardB).symm
  let z : Fin k := eA.symm none
  let adj₁ : Fin k → Fin k → Prop := fun i j =>
    match eA i with
    | none => (eB j).1 ∈ cutB
    | some a => adj a.1 (eB j).1
  have hadj₁_z : ∀ j, adj₁ z j ↔ (eB j).1 ∈ cutB := by
    intro j; simp [adj₁, z]
  have hadj₁_some : ∀ (a : {a : Fin m // a ∈ S}) (j : Fin k),
      adj₁ (eA.symm (some a)) j ↔ adj a.1 (eB j).1 := by
    intro a j; simp [adj₁]
  have hrow₁ : ∀ i, (univ.filter (fun j => adj₁ i j)).card = 3 := by
    intro i
    cases hi : eA i with
    | none =>
      have hcard : (univ.filter (fun j => adj₁ i j)).card = cutB.card := by
        refine Finset.card_bij (fun j _ => (eB j).1) ?_ ?_ ?_
        · intro j hj
          simpa [adj₁, hi] using (mem_filter.mp hj).2
        · intro j₁ _ j₂ _ h
          exact eB.injective (Subtype.ext h)
        · intro b hb
          have hbB₁ : b ∈ B₁ := (mem_filter.mp hb).1
          refine ⟨eB.symm ⟨b, hbB₁⟩, ?_, by simp⟩
          simp [adj₁, hi, hb]
      rw [hcard, hcutB_card]
    | some a =>
      have hcard : (univ.filter (fun j => adj₁ i j)).card =
          (univ.filter (fun b => adj a.1 b)).card := by
        refine Finset.card_bij (fun j _ => (eB j).1) ?_ ?_ ?_
        · intro j hj
          exact mem_filter.mpr ⟨mem_univ _, by simpa [adj₁, hi] using (mem_filter.mp hj).2⟩
        · intro j₁ _ j₂ _ h
          exact eB.injective (Subtype.ext h)
        · intro b hb
          have hab : adj a.1 b := (mem_filter.mp hb).2
          have hbB₁ : b ∈ B₁ := mem_filter.mpr ⟨mem_univ _, ⟨a.1, a.2, hab⟩⟩
          refine ⟨eB.symm ⟨b, hbB₁⟩, ?_, by simp⟩
          simp [adj₁, hi, hab]
      rw [hcard, hrow a.1]
  have hcol₁ : ∀ j, (univ.filter (fun i => adj₁ i j)).card = 3 := by
    intro j
    let b := (eB j).1
    have hbB₁ : b ∈ B₁ := (eB j).2
    have hsplit : (Sᶜ.filter (fun a => adj a b)).card + (S.filter (fun a => adj a b)).card = 3 := by
      have hunion : (Sᶜ.filter (fun a => adj a b)) ∪ (S.filter (fun a => adj a b)) =
          univ.filter (fun a => adj a b) := by
        ext a; simp only [mem_union, mem_filter, mem_compl, mem_univ, true_and]; tauto
      have hdisj : Disjoint (Sᶜ.filter (fun a => adj a b)) (S.filter (fun a => adj a b)) :=
        Finset.disjoint_left.mpr fun a h1 h2 => (mem_compl.mp (mem_filter.mp h1).1) (mem_filter.mp h2).1
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hcol b]
    have hSpart : (S.filter (fun a => adj a b)).card =
        ((univ.filter (fun i => adj₁ i j)).erase z).card := by
      refine Finset.card_bij (fun a ha => eA.symm (some ⟨a, (mem_filter.mp ha).1⟩)) ?_ ?_ ?_
      · intro a ha
        refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        · intro h
          have h' := congrArg eA h
          simp [z] at h'
        · exact (hadj₁_some ⟨a, (mem_filter.mp ha).1⟩ j).mpr (mem_filter.mp ha).2
      · intro a₁ _ a₂ _ h
        have h' := congrArg eA h
        simp at h'
        exact h'
      · intro i hi
        have hiz : i ≠ z := ne_of_mem_erase hi
        have hij : adj₁ i j := (mem_filter.mp (mem_of_mem_erase hi)).2
        cases he : eA i with
        | none =>
          exfalso
          exact hiz (eA.injective (by simp [z, he]))
        | some a =>
          refine ⟨a.1, mem_filter.mpr ⟨a.2, by simpa [adj₁, he] using hij⟩, ?_⟩
          exact eA.injective (by simp [he])
    have hle1 := hout_le1 b hbB₁
    by_cases hcut : b ∈ cutB
    · have hzmem : z ∈ univ.filter (fun i => adj₁ i j) :=
        mem_filter.mpr ⟨mem_univ _, (hadj₁_z j).mpr hcut⟩
      have hcard_er := Finset.card_erase_add_one hzmem
      have h1 : (Sᶜ.filter (fun a => adj a b)).card = 1 := (mem_filter.mp hcut).2
      omega
    · have hznot : z ∉ univ.filter (fun i => adj₁ i j) := fun h =>
        hcut ((hadj₁_z j).mp (mem_filter.mp h).2)
      have h0 : (Sᶜ.filter (fun a => adj a b)).card = 0 := by
        have hne1 : (Sᶜ.filter (fun a => adj a b)).card ≠ 1 := fun h =>
          hcut (mem_filter.mpr ⟨hbB₁, h⟩)
        omega
      rw [Finset.erase_eq_of_notMem hznot] at hSpart
      omega
  have hbrace₁ : ∀ U : Finset (Fin k), 1 ≤ U.card → U.card + 2 ≤ k →
      U.card + 2 ≤ (univ.filter (fun j => ∃ i ∈ U, adj₁ i j)).card := by
    intro U hU1 hU2
    by_contra hlt
    push Not at hlt
    by_cases hzU : z ∈ U
    · let NU := univ.filter (fun j => ∃ i ∈ U, adj₁ i j)
      let W : Finset (Fin m) := (NUᶜ).image (fun j => (eB j).1)
      have hNU_ge3 : 3 ≤ NU.card := by
        have hsub : univ.filter (fun j => adj₁ z j) ⊆ NU := by
          intro j hj
          exact mem_filter.mpr ⟨mem_univ _, ⟨z, hzU, (mem_filter.mp hj).2⟩⟩
        have hle := Finset.card_le_card hsub
        rw [hrow₁ z] at hle
        exact hle
      have hWcard : W.card = k - NU.card := by
        rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => eB.injective (Subtype.ext h)),
          Finset.card_compl, Fintype.card_fin]
      change NU.card < U.card + 2 at hlt
      have hWpos : 1 ≤ W.card := by omega
      have hWlt : W.card < S.card := by omega
      have hNW_sub : univ.filter (fun a => ∃ b ∈ W, adj a b) ⊆
          (Uᶜ).image (fun i => match eA i with | none => (eB ⟨0, by omega⟩).1 | some a => a.1) := by
        intro a ha
        obtain ⟨b, hbW, hab⟩ := (mem_filter.mp ha).2
        obtain ⟨j, hjNUc, rfl⟩ := mem_image.mp hbW
        have hjNU : j ∉ NU := mem_compl.mp hjNUc
        have hnotcut : (eB j).1 ∉ cutB := by
          intro hcut
          exact hjNU (mem_filter.mpr ⟨mem_univ _, ⟨z, hzU, (hadj₁_z j).mpr hcut⟩⟩)
        have haS : a ∈ S := by
          by_contra haSc
          have hpos : 1 ≤ (Sᶜ.filter (fun x => adj x (eB j).1)).card :=
            Finset.card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_compl.mpr haSc, hab⟩⟩
          have hle1 := hout_le1 (eB j).1 (eB j).2
          exact hnotcut (mem_filter.mpr ⟨(eB j).2, by omega⟩)
        let i := eA.symm (some ⟨a, haS⟩)
        have hiUc : i ∈ Uᶜ := by
          apply mem_compl.mpr
          intro hiU
          exact hjNU (mem_filter.mpr ⟨mem_univ _, ⟨i, hiU, (hadj₁_some ⟨a, haS⟩ j).mpr hab⟩⟩)
        exact mem_image.mpr ⟨i, hiUc, by simp [i]⟩
      have hNW_le : (univ.filter (fun a => ∃ b ∈ W, adj a b)).card ≤ Uᶜ.card :=
        (Finset.card_le_card hNW_sub).trans Finset.card_image_le
      rw [Finset.card_compl, Fintype.card_fin] at hNW_le
      have hmin := hminR W hWpos hWlt
      omega
    · let U' : Finset (Fin m) := S.filter (fun a => ∃ ha : a ∈ S, eA.symm (some ⟨a, ha⟩) ∈ U)
      have hU'card : U'.card = U.card := by
        symm
        refine Finset.card_bij (fun i hi => match eA i with
          | none => (eB ⟨0, by omega⟩).1
          | some a => a.1) ?_ ?_ ?_
        · intro i hi
          cases he : eA i with
          | none =>
            exfalso
            have hiz : i = z := eA.injective (by rw [he]; simp [z])
            exact hzU (hiz ▸ hi)
          | some a =>
            refine mem_filter.mpr ⟨a.2, a.2, ?_⟩
            have hi' : eA.symm (some a) = i := eA.injective (by simp [he])
            simpa [hi'] using hi
        · intro i₁ hi₁ i₂ hi₂ h
          cases he₁ : eA i₁ with
          | none =>
            have hiz : i₁ = z := eA.injective (by rw [he₁]; simp [z])
            exact (hzU (hiz ▸ hi₁)).elim
          | some a₁ =>
            cases he₂ : eA i₂ with
            | none =>
              have hiz : i₂ = z := eA.injective (by rw [he₂]; simp [z])
              exact (hzU (hiz ▸ hi₂)).elim
            | some a₂ =>
              simp only [he₁, he₂] at h
              exact eA.injective (by rw [he₁, he₂]; congr 1; exact Subtype.ext h)
        · intro a ha
          obtain ⟨haS, _, hmem⟩ := mem_filter.mp ha
          exact ⟨eA.symm (some ⟨a, haS⟩), hmem, by simp⟩
      have hNU'_le : (univ.filter (fun b => ∃ a ∈ U', adj a b)).card ≤
          (univ.filter (fun j => ∃ i ∈ U, adj₁ i j)).card := by
        have hsub : univ.filter (fun b => ∃ a ∈ U', adj a b) ⊆
            (univ.filter (fun j => ∃ i ∈ U, adj₁ i j)).image (fun j => (eB j).1) := by
          intro b hb
          obtain ⟨a, haU', hab⟩ := (mem_filter.mp hb).2
          obtain ⟨haS, _, hiU⟩ := mem_filter.mp haU'
          have hbB₁ : b ∈ B₁ := mem_filter.mpr ⟨mem_univ _, ⟨a, haS, hab⟩⟩
          refine mem_image.mpr ⟨eB.symm ⟨b, hbB₁⟩, ?_, by simp⟩
          refine mem_filter.mpr ⟨mem_univ _, ⟨eA.symm (some ⟨a, haS⟩), hiU, ?_⟩⟩
          exact (hadj₁_some ⟨a, haS⟩ _).mpr (by simpa using hab)
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      have hmin := hminL U' (by omega) (by omega)
      omega
  have hno4₁ : ∀ a₁ a₂ b₁ b₂ : Fin k, a₁ ≠ z → a₂ ≠ z → a₁ ≠ a₂ → b₁ ≠ b₂ →
      adj₁ a₁ b₁ → adj₁ a₁ b₂ → adj₁ a₂ b₁ → adj₁ a₂ b₂ → False := by
    intro a₁ a₂ b₁ b₂ ha₁z ha₂z ha₁₂ hb₁₂ h11 h12 h21 h22
    cases he₁ : eA a₁ with
    | none => exact ha₁z (eA.injective (by simp [z, he₁]))
    | some x₁ =>
      cases he₂ : eA a₂ with
      | none => exact ha₂z (eA.injective (by simp [z, he₂]))
      | some x₂ =>
        have hx₁₂ : x₁.1 ≠ x₂.1 := fun h =>
          ha₁₂ (eA.injective (by rw [he₁, he₂]; congr 1; exact Subtype.ext h))
        have hy₁₂ : (eB b₁).1 ≠ (eB b₂).1 := fun h => hb₁₂ (eB.injective (Subtype.ext h))
        exact hno4 x₁.1 x₂.1 (eB b₁).1 (eB b₂).1 hx₁₂ hy₁₂
          (by simpa [adj₁, he₁] using h11) (by simpa [adj₁, he₁] using h12)
          (by simpa [adj₁, he₂] using h21) (by simpa [adj₁, he₂] using h22)
  have hno6₁ : ∀ a₁ a₂ a₃ b₁ b₂ b₃ : Fin k, a₁ ≠ z → a₂ ≠ z → a₃ ≠ z →
      a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ → b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
      adj₁ a₁ b₁ → adj₁ a₁ b₂ → adj₁ a₂ b₂ → adj₁ a₂ b₃ → adj₁ a₃ b₃ → adj₁ a₃ b₁ → False := by
    intro a₁ a₂ a₃ b₁ b₂ b₃ ha₁z ha₂z ha₃z ha₁₂ ha₁₃ ha₂₃ hb₁₂ hb₁₃ hb₂₃ h11 h12 h22 h23 h33 h31
    cases he₁ : eA a₁ with
    | none => exact ha₁z (eA.injective (by simp [z, he₁]))
    | some x₁ =>
      cases he₂ : eA a₂ with
      | none => exact ha₂z (eA.injective (by simp [z, he₂]))
      | some x₂ =>
        cases he₃ : eA a₃ with
        | none => exact ha₃z (eA.injective (by simp [z, he₃]))
        | some x₃ =>
          have hx₁₂ : x₁.1 ≠ x₂.1 := fun h =>
            ha₁₂ (eA.injective (by rw [he₁, he₂]; congr 1; exact Subtype.ext h))
          have hx₁₃ : x₁.1 ≠ x₃.1 := fun h =>
            ha₁₃ (eA.injective (by rw [he₁, he₃]; congr 1; exact Subtype.ext h))
          have hx₂₃ : x₂.1 ≠ x₃.1 := fun h =>
            ha₂₃ (eA.injective (by rw [he₂, he₃]; congr 1; exact Subtype.ext h))
          have hy₁₂ : (eB b₁).1 ≠ (eB b₂).1 := fun h => hb₁₂ (eB.injective (Subtype.ext h))
          have hy₁₃ : (eB b₁).1 ≠ (eB b₃).1 := fun h => hb₁₃ (eB.injective (Subtype.ext h))
          have hy₂₃ : (eB b₂).1 ≠ (eB b₃).1 := fun h => hb₂₃ (eB.injective (Subtype.ext h))
          exact hno6 x₁.1 x₂.1 x₃.1 (eB b₁).1 (eB b₂).1 (eB b₃).1
            hx₁₂ hx₁₃ hx₂₃ hy₁₂ hy₁₃ hy₂₃
            (by simpa [adj₁, he₁] using h11) (by simpa [adj₁, he₁] using h12)
            (by simpa [adj₁, he₂] using h22) (by simpa [adj₁, he₂] using h23)
            (by simpa [adj₁, he₃] using h33) (by simpa [adj₁, he₃] using h31)
  have hk8 : 8 ≤ k := eight_le_of_girth8_avoid_z hk3 hrow₁ hcol₁ hno4₁ hno6₁
  have hsign_eq : ∀ σ₁ σ₂ : Equiv.Perm (Fin k),
      (∀ i, adj₁ i (σ₁ i)) → (∀ i, adj₁ i (σ₂ i)) →
      σ₁ z = σ₂ z → Equiv.Perm.sign σ₁ = Equiv.Perm.sign σ₂ := by
    intro σ₁ σ₂ hσ₁ hσ₂ hσz
    let j₀ := σ₁ z
    have hj₀_cut : (eB j₀).1 ∈ cutB := (hadj₁_z j₀).mp (hσ₁ z)
    have hpos : 0 < (Sᶜ.filter (fun a => adj a (eB j₀).1)).card := by
      have h1 := (mem_filter.mp hj₀_cut).2; omega
    obtain ⟨a₀, ha₀_mem⟩ := Finset.card_pos.mp hpos
    have ha₀Sc : a₀ ∉ S := mem_compl.mp (mem_filter.mp ha₀_mem).1
    have ha₀b₀ : adj a₀ (eB j₀).1 := (mem_filter.mp ha₀_mem).2
    obtain ⟨π, hπa₀, hπadj⟩ := exists_perm_through_edge hrow hcol ha₀b₀
    have hπ_maps_S : ∀ a ∈ S, π a ∈ B₁.erase (eB j₀).1 := by
      intro a haS
      refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨mem_univ _, ⟨a, haS, hπadj a⟩⟩⟩
      intro h
      exact ha₀Sc (π.injective (h.trans hπa₀.symm) ▸ haS)
    have hπ_outside : ∀ a : Fin m, a ∉ S → π a ∉ B₁.erase (eB j₀).1 := by
      intro a haSc hmem
      have himg : S.image π = B₁.erase (eB j₀).1 := by
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          obtain ⟨x, hxS, rfl⟩ := mem_image.mp hy
          exact hπ_maps_S x hxS
        · rw [Finset.card_image_of_injective S π.injective,
            Finset.card_erase_of_mem (eB j₀).2, hB₁_card]
          omega
      rw [← himg] at hmem
      obtain ⟨x, hxS, hxπ⟩ := mem_image.mp hmem
      exact haSc (π.injective hxπ ▸ hxS)
    let liftPM : ∀ (σ : Equiv.Perm (Fin k)), (∀ i, adj₁ i (σ i)) → σ z = j₀ →
        { Φ : Equiv.Perm (Fin m) // (∀ a, adj a (Φ a)) ∧
          (∀ a, a ∉ S → Φ a = π a) ∧
          (∀ (a : Fin m) (ha : a ∈ S), Φ a = (eB (σ (eA.symm (some ⟨a, ha⟩)))).1) } := by
      intro σ hσ hσz'
      let g : Fin m → Fin m := fun a =>
        if ha : a ∈ S then (eB (σ (eA.symm (some ⟨a, ha⟩)))).1 else π a
      have hg_in : ∀ (a : Fin m) (ha : a ∈ S), g a ∈ B₁.erase (eB j₀).1 := by
        intro a ha
        simp only [g, ha, ↓reduceDIte]
        refine mem_erase.mpr ⟨?_, (eB _).2⟩
        intro h
        have h1 : σ (eA.symm (some ⟨a, ha⟩)) = σ z := by
          rw [hσz']
          exact eB.injective (Subtype.ext h)
        have h2 := congrArg eA (σ.injective h1)
        simp [z] at h2
      have hginj : Function.Injective g := by
        intro x y hxy
        by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
        · simp only [g, hx, hy, ↓reduceDIte] at hxy
          have h1 := σ.injective (eB.injective (Subtype.ext hxy))
          have h2 := congrArg eA h1
          simp at h2
          exact h2
        · have hxB := hg_in x hx
          rw [hxy] at hxB
          simp only [g, hy, ↓reduceDIte] at hxB
          exact (hπ_outside y hy hxB).elim
        · have hyB := hg_in y hy
          rw [← hxy] at hyB
          simp only [g, hx, ↓reduceDIte] at hyB
          exact (hπ_outside x hx hyB).elim
        · simp only [g, hx, hy, ↓reduceDIte] at hxy
          exact π.injective hxy
      refine ⟨Equiv.ofBijective g ((Finite.injective_iff_bijective).mp hginj), ?_, ?_, ?_⟩
      · intro a
        by_cases ha : a ∈ S
        · simp only [Equiv.ofBijective_apply, g, ha, ↓reduceDIte]
          exact (hadj₁_some ⟨a, ha⟩ _).mp (hσ (eA.symm (some ⟨a, ha⟩)))
        · simp only [Equiv.ofBijective_apply, g, ha, ↓reduceDIte]
          exact hπadj a
      · intro a ha
        simp [g, ha]
      · intro a ha
        simp [g, ha]
    obtain ⟨Φ₁, hΦ₁adj, hΦ₁out, hΦ₁in⟩ := liftPM σ₁ hσ₁ rfl
    obtain ⟨Φ₂, hΦ₂adj, hΦ₂out, hΦ₂in⟩ := liftPM σ₂ hσ₂ hσz.symm
    obtain ⟨s, hs⟩ := hdet
    have hΦsign : Equiv.Perm.sign Φ₁ = Equiv.Perm.sign Φ₂ := by
      have h1 := hs Φ₁ hΦ₁adj
      have h2 := hs Φ₂ hΦ₂adj
      exact Units.ext (h1.trans h2.symm)
    let η : Equiv.Perm (Fin k) := σ₁⁻¹ * σ₂
    let δ : Equiv.Perm (Fin m) := Φ₁⁻¹ * Φ₂
    have hηz : η z = z := by
      change σ₁⁻¹ (σ₂ z) = z
      rw [← hσz]
      exact σ₁.symm_apply_apply z
    let ηsub : Equiv.Perm {i : Fin k // i ≠ z} :=
      Equiv.Perm.subtypePerm η (fun i => by
        constructor
        · intro hne h
          exact hne (by rw [h, hηz])
        · intro hne h
          exact hne (η.injective (h.trans hηz.symm)))
    let fS : {i : Fin k // i ≠ z} ≃ {a : Fin m // a ∈ S} :=
      { toFun := fun i =>
          match he : eA i.1 with
          | none => False.elim (i.2 (eA.injective (by rw [he]; simp [z])))
          | some a => a
        invFun := fun a =>
          ⟨eA.symm (some a), fun h => by
            have h' := congrArg eA h
            simp [z] at h'⟩
        left_inv := fun i => by
          apply Subtype.ext
          dsimp only
          split
          · rename_i he
            exact (i.2 (eA.injective (by rw [he]; simp [z]))).elim
          · rename_i a he
            exact eA.injective (by simp [he])
        right_inv := fun a => by
          dsimp only
          split
          · rename_i he
            simp at he
          · rename_i a' he
            simp at he
            exact he.symm }
    have hη_ext : η = ηsub.extendDomain (Equiv.refl {i : Fin k // i ≠ z}) := by
      apply Equiv.ext
      intro i
      by_cases hi : i = z
      · subst hi
        rw [hηz, Equiv.Perm.extendDomain_apply_not_subtype]
        simp
      · rw [Equiv.Perm.extendDomain_apply_subtype ηsub (Equiv.refl {i : Fin k // i ≠ z}) hi]
        rfl
    have hδ_ext : δ = ηsub.extendDomain fS := by
      apply Equiv.ext
      intro a
      by_cases ha : a ∈ S
      · rw [Equiv.Perm.extendDomain_apply_subtype ηsub fS ha]
        apply Φ₁.injective
        change Φ₁ ((Φ₁⁻¹ * Φ₂) a) = Φ₁ (fS (ηsub (fS.symm ⟨a, ha⟩))).1
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel_left]
        rw [hΦ₂in a ha]
        let a' := fS (ηsub (fS.symm ⟨a, ha⟩))
        rw [hΦ₁in a'.1 a'.2]
        congr 1
        have hstep : eA.symm (some a') = (ηsub (fS.symm ⟨a, ha⟩)).1 := by
          have h := fS.left_inv (ηsub (fS.symm ⟨a, ha⟩))
          exact congrArg Subtype.val h
        rw [hstep]
        congr 1
        change σ₂ (eA.symm (some ⟨a, ha⟩)) = σ₁ ((σ₁⁻¹ * σ₂) (eA.symm (some ⟨a, ha⟩)))
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel_left]
      · rw [Equiv.Perm.extendDomain_apply_not_subtype ηsub fS ha]
        apply Φ₁.injective
        change Φ₁ ((Φ₁⁻¹ * Φ₂) a) = Φ₁ a
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel_left, hΦ₂out a ha, hΦ₁out a ha]
    have hsign_ηδ : Equiv.Perm.sign δ = Equiv.Perm.sign η := by
      rw [hδ_ext, Equiv.Perm.sign_extendDomain, hη_ext, Equiv.Perm.sign_extendDomain]
    have hδ1 : Equiv.Perm.sign δ = 1 := by
      change Equiv.Perm.sign (Φ₁⁻¹ * Φ₂) = 1
      rw [map_mul, map_inv, hΦsign, inv_mul_cancel]
    have hη1 : Equiv.Perm.sign η = 1 := hsign_ηδ.symm.trans hδ1
    change Equiv.Perm.sign (σ₁⁻¹ * σ₂) = 1 at hη1
    rw [map_mul, map_inv] at hη1
    exact inv_mul_eq_one.mp hη1
  exact ⟨k, adj₁, z, hk8, hrow₁, hcol₁, hbrace₁, hno4₁, hno6₁, hsign_eq⟩

/- ### 5. Closing connected cubic bipartite girth-8 graphs from `H1` and `H2` -/

private lemma colorable_of_connected_cubic_girth8 (h1 : H1) (h2 : H2)
    {m : ℕ} (hm : 0 < m) (adj : Fin m → Fin m → Prop)
    (hrow : ∀ i, (univ.filter (fun j => adj i j)).card = 3)
    (hcol : ∀ j, (univ.filter (fun i => adj i j)).card = 3)
    (hconn : ∀ S : Finset (Fin m), 1 ≤ S.card → S.card < m →
      S.card < (univ.filter (fun j => ∃ i ∈ S, adj i j)).card)
    (hno4 : ∀ a₁ a₂ b₁ b₂ : Fin m, a₁ ≠ a₂ → b₁ ≠ b₂ →
      adj a₁ b₁ → adj a₁ b₂ → adj a₂ b₁ → adj a₂ b₂ → False)
    (hno6 : ∀ a₁ a₂ a₃ b₁ b₂ b₃ : Fin m,
      a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ → b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
      adj a₁ b₁ → adj a₁ b₂ → adj a₂ b₂ → adj a₂ b₃ → adj a₃ b₃ → adj a₃ b₁ → False) :
    ∃ c : Fin m → Bool, ∀ j : Fin m, ∃ i₁ i₂ : Fin m, adj i₁ j ∧ adj i₂ j ∧ c i₁ ≠ c i₂ := by
  have hm3 : 3 ≤ m := by
    have h := hrow ⟨0, hm⟩
    have hle := Finset.card_le_univ (univ.filter (fun j => adj ⟨0, hm⟩ j))
    simpa [Fintype.card_fin, h] using hle
  have hm8 : 8 ≤ m :=
    eight_le_of_girth8_avoid_z (z := ⟨0, hm⟩) hm3 hrow hcol
      (fun a₁ a₂ b₁ b₂ _ _ => hno4 a₁ a₂ b₁ b₂)
      (fun a₁ a₂ a₃ b₁ b₂ b₃ _ _ _ => hno6 a₁ a₂ a₃ b₁ b₂ b₃)
  by_cases hopp : ∃ σ₁ σ₂ : Equiv.Perm (Fin m),
      (∀ i, adj i (σ₁ i)) ∧ (∀ i, adj i (σ₂ i)) ∧ Equiv.Perm.sign σ₁ ≠ Equiv.Perm.sign σ₂
  · obtain ⟨σ₁, σ₂, hσ₁, hσ₂, hneq⟩ := hopp
    exact colorable_of_opposite_signs hrow hcol hconn hσ₁ hσ₂ hneq
  exfalso
  obtain ⟨σ₀, hσ₀⟩ := exists_perm_of_cubic hrow hcol
  have hdet : ∃ s : ℤ, ∀ σ : Equiv.Perm (Fin m), (∀ i, adj i (σ i)) →
      (Equiv.Perm.sign σ : ℤ) = s := by
    refine ⟨(Equiv.Perm.sign σ₀ : ℤ), fun σ hσ => ?_⟩
    by_contra hne
    exact hopp ⟨σ, σ₀, hσ, hσ₀, fun h => hne (congrArg Units.val h)⟩
  by_cases hbrace : ∀ S : Finset (Fin m), 1 ≤ S.card → S.card + 2 ≤ m →
      S.card + 2 ≤ (univ.filter (fun j => ∃ i ∈ S, adj i j)).card
  · have hm7 := h1 m adj hm3 hrow hcol hbrace hdet
    omega
  push Not at hbrace
  let hasTight (r : ℕ) : Prop :=
    1 ≤ r ∧ r + 2 ≤ m ∧
      ((∃ S : Finset (Fin m), S.card = r ∧
          (univ.filter (fun j => ∃ i ∈ S, adj i j)).card ≤ r + 1) ∨
       (∃ W : Finset (Fin m), W.card = r ∧
          (univ.filter (fun i => ∃ j ∈ W, adj i j)).card ≤ r + 1))
  have hexTight : ∃ r, hasTight r := by
    obtain ⟨S, hS1, hS2, hSlt⟩ := hbrace
    exact ⟨S.card, hS1, hS2, Or.inl ⟨S, rfl, by omega⟩⟩
  let r := Nat.find hexTight
  have hr : hasTight r := Nat.find_spec hexTight
  have hr_min : ∀ t < r, ¬ hasTight t := fun t ht => Nat.find_min hexTight ht
  have hclose_brace : ∀ (k : ℕ) (adj₁ : Fin k → Fin k → Prop) (z : Fin k),
      8 ≤ k →
      (∀ i, (univ.filter (fun j => adj₁ i j)).card = 3) →
      (∀ j, (univ.filter (fun i => adj₁ i j)).card = 3) →
      (∀ U : Finset (Fin k), 1 ≤ U.card → U.card + 2 ≤ k →
        U.card + 2 ≤ (univ.filter (fun j => ∃ i ∈ U, adj₁ i j)).card) →
      (∀ a₁ a₂ b₁ b₂ : Fin k, a₁ ≠ z → a₂ ≠ z → a₁ ≠ a₂ → b₁ ≠ b₂ →
        adj₁ a₁ b₁ → adj₁ a₁ b₂ → adj₁ a₂ b₁ → adj₁ a₂ b₂ → False) →
      (∀ a₁ a₂ a₃ b₁ b₂ b₃ : Fin k, a₁ ≠ z → a₂ ≠ z → a₃ ≠ z →
        a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ → b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
        adj₁ a₁ b₁ → adj₁ a₁ b₂ → adj₁ a₂ b₂ → adj₁ a₂ b₃ → adj₁ a₃ b₃ → adj₁ a₃ b₁ → False) →
      (∀ σ₁ σ₂ : Equiv.Perm (Fin k), (∀ i, adj₁ i (σ₁ i)) → (∀ i, adj₁ i (σ₂ i)) →
        σ₁ z = σ₂ z → Equiv.Perm.sign σ₁ = Equiv.Perm.sign σ₂) →
      False := by
    intro k adj₁ z hk8 hrow₁ hcol₁ hbrace₁ hno4₁ hno6₁ hsign_eq
    obtain ⟨b₀, b₁, b₂, hb₀₁, hb₀₂, hb₁₂, hNzeq⟩ := Finset.card_eq_three.mp (hrow₁ z)
    have hzb₀ : adj₁ z b₀ := (mem_filter.mp (by rw [hNzeq]; simp : b₀ ∈ univ.filter (fun j => adj₁ z j))).2
    have hzb₁ : adj₁ z b₁ := (mem_filter.mp (by rw [hNzeq]; simp : b₁ ∈ univ.filter (fun j => adj₁ z j))).2
    have hzb₂ : adj₁ z b₂ := (mem_filter.mp (by rw [hNzeq]; simp : b₂ ∈ univ.filter (fun j => adj₁ z j))).2
    obtain ⟨σ₀, hσ₀z, hσ₀adj⟩ := exists_perm_through_edge hrow₁ hcol₁ hzb₀
    obtain ⟨σ₁, hσ₁z, hσ₁adj⟩ := exists_perm_through_edge hrow₁ hcol₁ hzb₁
    obtain ⟨σ₂, hσ₂z, hσ₂adj⟩ := exists_perm_through_edge hrow₁ hcol₁ hzb₂
    let s₀ : ℤ := (Equiv.Perm.sign σ₀ : ℤ)
    let s₁ : ℤ := (Equiv.Perm.sign σ₁ : ℤ)
    let s₂ : ℤ := (Equiv.Perm.sign σ₂ : ℤ)
    have hσ_cases : ∀ σ : Equiv.Perm (Fin k), (∀ i, adj₁ i (σ i)) →
        (σ z = b₀ ∧ (Equiv.Perm.sign σ : ℤ) = s₀) ∨
        (σ z = b₁ ∧ (Equiv.Perm.sign σ : ℤ) = s₁) ∨
        (σ z = b₂ ∧ (Equiv.Perm.sign σ : ℤ) = s₂) := by
      intro σ hσ
      have hmem : σ z ∈ univ.filter (fun j => adj₁ z j) := mem_filter.mpr ⟨mem_univ _, hσ z⟩
      rw [hNzeq] at hmem
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with h | h | h
      · exact Or.inl ⟨h, congrArg Units.val (hsign_eq σ σ₀ hσ hσ₀adj (h.trans hσ₀z.symm))⟩
      · exact Or.inr (Or.inl ⟨h, congrArg Units.val (hsign_eq σ σ₁ hσ hσ₁adj (h.trans hσ₁z.symm))⟩)
      · exact Or.inr (Or.inr ⟨h, congrArg Units.val (hsign_eq σ σ₂ hσ hσ₂adj (h.trans hσ₂z.symm))⟩)
    have hs₀_pm : s₀ = 1 ∨ s₀ = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with h | h <;> simp [s₀, h]
    have hs₁_pm : s₁ = 1 ∨ s₁ = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ₁) with h | h <;> simp [s₁, h]
    have hs₂_pm : s₂ = 1 ∨ s₂ = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ₂) with h | h <;> simp [s₂, h]
    by_cases hall : s₀ = s₁ ∧ s₁ = s₂
    · have hk7 := h1 k adj₁ (by omega) hrow₁ hcol₁ hbrace₁ ⟨s₀, fun σ hσ => by
        rcases hσ_cases σ hσ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega⟩
      omega
    rcases hs₀_pm with h0 | h0 <;> rcases hs₁_pm with h1' | h1' <;> rcases hs₂_pm with h2' | h2'
    · exact hall ⟨by omega, by omega⟩
    · exact h2 k adj₁ z b₂ hk8 hzb₂ hrow₁ hcol₁ hbrace₁ hno4₁ hno6₁ ⟨1, fun σ hσ => by
        rcases hσ_cases σ hσ with ⟨hz, hs⟩ | ⟨hz, hs⟩ | ⟨hz, hs⟩ <;>
          simp [hz, hs, h0, h1', h2', hb₀₂, hb₁₂]⟩
    · exact h2 k adj₁ z b₁ hk8 hzb₁ hrow₁ hcol₁ hbrace₁ hno4₁ hno6₁ ⟨1, fun σ hσ => by
        rcases hσ_cases σ hσ with ⟨hz, hs⟩ | ⟨hz, hs⟩ | ⟨hz, hs⟩ <;>
          simp [hz, hs, h0, h1', h2', hb₀₁, hb₁₂.symm]⟩
    · exact h2 k adj₁ z b₀ hk8 hzb₀ hrow₁ hcol₁ hbrace₁ hno4₁ hno6₁ ⟨-1, fun σ hσ => by
        rcases hσ_cases σ hσ with ⟨hz, hs⟩ | ⟨hz, hs⟩ | ⟨hz, hs⟩ <;>
          simp [hz, hs, h0, h1', h2', hb₀₁.symm, hb₀₂.symm]⟩
    · exact h2 k adj₁ z b₀ hk8 hzb₀ hrow₁ hcol₁ hbrace₁ hno4₁ hno6₁ ⟨1, fun σ hσ => by
        rcases hσ_cases σ hσ with ⟨hz, hs⟩ | ⟨hz, hs⟩ | ⟨hz, hs⟩ <;>
          simp [hz, hs, h0, h1', h2', hb₀₁.symm, hb₀₂.symm]⟩
    · exact h2 k adj₁ z b₁ hk8 hzb₁ hrow₁ hcol₁ hbrace₁ hno4₁ hno6₁ ⟨-1, fun σ hσ => by
        rcases hσ_cases σ hσ with ⟨hz, hs⟩ | ⟨hz, hs⟩ | ⟨hz, hs⟩ <;>
          simp [hz, hs, h0, h1', h2', hb₀₁, hb₁₂.symm]⟩
    · exact h2 k adj₁ z b₂ hk8 hzb₂ hrow₁ hcol₁ hbrace₁ hno4₁ hno6₁ ⟨-1, fun σ hσ => by
        rcases hσ_cases σ hσ with ⟨hz, hs⟩ | ⟨hz, hs⟩ | ⟨hz, hs⟩ <;>
          simp [hz, hs, h0, h1', h2', hb₀₂, hb₁₂]⟩
    · exact hall ⟨by omega, by omega⟩
  rcases hr.2.2 with ⟨S, hScard, hSN⟩ | ⟨W, hWcard, hWN⟩
  · have hminL : ∀ U : Finset (Fin m), 1 ≤ U.card → U.card < S.card →
        U.card + 2 ≤ (univ.filter (fun j => ∃ i ∈ U, adj i j)).card := by
      intro U hU1 hUlt
      by_contra hlt
      exact hr_min U.card (by omega) ⟨hU1, by omega, Or.inl ⟨U, rfl, by omega⟩⟩
    have hminR : ∀ W : Finset (Fin m), 1 ≤ W.card → W.card < S.card →
        W.card + 2 ≤ (univ.filter (fun i => ∃ j ∈ W, adj i j)).card := by
      intro W hW1 hWlt
      by_contra hlt
      exact hr_min W.card (by omega) ⟨hW1, by omega, Or.inr ⟨W, rfl, by omega⟩⟩
    obtain ⟨k, adj₁, z, hk8, hrow₁, hcol₁, hbrace₁, hno4₁, hno6₁, hsign_eq⟩ :=
      tight_cut_contraction hrow hcol hconn hno4 hno6 hdet S
        (by omega) (by omega) (by omega) hminL hminR
    exact hclose_brace k adj₁ z hk8 hrow₁ hcol₁ hbrace₁ hno4₁ hno6₁ hsign_eq
  · let adjT : Fin m → Fin m → Prop := fun j i => adj i j
    have hconnT : ∀ T : Finset (Fin m), 1 ≤ T.card → T.card < m →
        T.card < (univ.filter (fun i => ∃ j ∈ T, adjT j i)).card := by
      intro T hT1 hTlt
      let NT := univ.filter (fun i => ∃ j ∈ T, adj i j)
      change T.card < NT.card
      have hge : T.card ≤ NT.card := hall_le_of_cubic hcol hrow T
      by_contra hnotlt
      have heq : NT.card = T.card := by omega
      let U : Finset (Fin m) := NTᶜ
      have hUcard : U.card = m - T.card := by
        rw [Finset.card_compl, Fintype.card_fin, heq]
      have hNU_sub : univ.filter (fun j => ∃ i ∈ U, adj i j) ⊆ Tᶜ := by
        intro j hj
        obtain ⟨i, hiU, hij⟩ := (mem_filter.mp hj).2
        exact mem_compl.mpr fun hjT => (mem_compl.mp hiU) (mem_filter.mpr ⟨mem_univ _, ⟨j, hjT, hij⟩⟩)
      have hle := Finset.card_le_card hNU_sub
      rw [Finset.card_compl, Fintype.card_fin] at hle
      have hgt := hconn U (by omega) (by omega)
      omega
    have hno4T : ∀ a₁ a₂ b₁ b₂ : Fin m, a₁ ≠ a₂ → b₁ ≠ b₂ →
        adjT a₁ b₁ → adjT a₁ b₂ → adjT a₂ b₁ → adjT a₂ b₂ → False :=
      fun a₁ a₂ b₁ b₂ ha hb h11 h12 h21 h22 => hno4 b₁ b₂ a₁ a₂ hb ha h11 h21 h12 h22
    have hno6T : ∀ a₁ a₂ a₃ b₁ b₂ b₃ : Fin m,
        a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ → b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
        adjT a₁ b₁ → adjT a₁ b₂ → adjT a₂ b₂ → adjT a₂ b₃ → adjT a₃ b₃ → adjT a₃ b₁ → False :=
      fun a₁ a₂ a₃ b₁ b₂ b₃ ha₁₂ ha₁₃ ha₂₃ hb₁₂ hb₁₃ hb₂₃ h11 h12 h22 h23 h33 h31 =>
        hno6 b₁ b₃ b₂ a₁ a₃ a₂ hb₁₃ hb₁₂ hb₂₃.symm ha₁₃ ha₁₂ ha₂₃.symm h11 h31 h33 h23 h22 h12
    have hdetT : ∃ s : ℤ, ∀ σ : Equiv.Perm (Fin m), (∀ j, adjT j (σ j)) →
        (Equiv.Perm.sign σ : ℤ) = s := by
      obtain ⟨s, hs⟩ := hdet
      refine ⟨s, fun σ hσ => ?_⟩
      have hinv : ∀ i, adj i (σ⁻¹ i) := fun i => by
        have h := hσ (σ⁻¹ i)
        simpa [adjT] using h
      have hsign_inv : Equiv.Perm.sign σ⁻¹ = Equiv.Perm.sign σ := by
        rw [map_inv]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [← hsign_inv]
      exact hs σ⁻¹ hinv
    have hminL : ∀ U : Finset (Fin m), 1 ≤ U.card → U.card < W.card →
        U.card + 2 ≤ (univ.filter (fun i => ∃ j ∈ U, adjT j i)).card := by
      intro U hU1 hUlt
      by_contra hlt
      dsimp only [adjT] at hlt
      have hr2 := hr.2.1
      exact hr_min U.card (by omega) ⟨hU1, by omega, Or.inr ⟨U, rfl, by omega⟩⟩
    have hminR : ∀ U : Finset (Fin m), 1 ≤ U.card → U.card < W.card →
        U.card + 2 ≤ (univ.filter (fun j => ∃ i ∈ U, adjT j i)).card := by
      intro U hU1 hUlt
      by_contra hlt
      dsimp only [adjT] at hlt
      have hr2 := hr.2.1
      exact hr_min U.card (by omega) ⟨hU1, by omega, Or.inl ⟨U, rfl, by omega⟩⟩
    obtain ⟨k, adj₁, z, hk8, hrow₁, hcol₁, hbrace₁, hno4₁, hno6₁, hsign_eq⟩ :=
      tight_cut_contraction hcol hrow hconnT hno4T hno6T hdetT W
        (by omega) (by omega) (by omega) hminL hminR
    exact hclose_brace k adj₁ z hk8 hrow₁ hcol₁ hbrace₁ hno4₁ hno6₁ hsign_eq

/- ### 6. Hypergraph component reduction by strong induction on `D.card` -/

private lemma colorable_hypergraph (h1 : H1) (h2 : H2)
    {E : Type} [DecidableEq E] :
    ∀ (N : ℕ) (D : Finset (Finset E)), D.card ≤ N → D.Nonempty →
      (∀ t ∈ D, t.card = 3) →
      (∀ e ∈ D.biUnion (fun t => t.image id), (D.filter fun t => e ∈ t).card = 3) →
      (∀ s ∈ D, ∀ t ∈ D, s ≠ t → ∀ e ∈ s, e ∈ t → ∀ f ∈ s, f ∈ t → e = f) →
      (∀ s ∈ D, ∀ t ∈ D, ∀ u ∈ D, s ≠ t → s ≠ u → t ≠ u →
        ∀ e ∈ s, e ∈ t → ∀ f ∈ s, f ∈ u → ∀ g ∈ t, g ∈ u → e ≠ f → e ≠ g → f ≠ g → False) →
      ∃ c : E → Bool, ∀ t ∈ D, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f := by
  intro N
  induction N with
  | zero =>
    intro D hle hne
    have hpos : 0 < D.card := Finset.card_pos.mpr hne
    omega
  | succ N ih =>
    intro D hle hne hunif hreg hlin htri
    let supp (A : Finset (Finset E)) : Finset E := A.biUnion (fun t => t.image id)
    have hmem_supp : ∀ (A : Finset (Finset E)) (e : E), e ∈ supp A ↔ ∃ t ∈ A, e ∈ t := by
      intro A e
      simp [supp]
    by_cases hsplit : ∃ D₁ : Finset (Finset E), D₁ ⊂ D ∧ D₁.Nonempty ∧
        Disjoint (supp D₁) (supp (D \ D₁))
    · obtain ⟨D₁, hssub, hD₁ne, hdisj⟩ := hsplit
      let D₂ := D \ D₁
      have hD₁sub : D₁ ⊆ D := hssub.subset
      have hD₂sub : D₂ ⊆ D := Finset.sdiff_subset
      have hD₁lt : D₁.card < D.card := Finset.card_lt_card hssub
      have hD₂card : D₂.card = D.card - D₁.card := Finset.card_sdiff_of_subset hD₁sub
      have hD₁pos : 0 < D₁.card := Finset.card_pos.mpr hD₁ne
      have hD₂ne : D₂.Nonempty := Finset.card_pos.mp (by omega)
      have hreg₁ : ∀ e ∈ supp D₁, (D₁.filter fun t => e ∈ t).card = 3 := by
        intro e he
        have heD : e ∈ supp D := by
          obtain ⟨t, ht, het⟩ := (hmem_supp D₁ e).mp he
          exact (hmem_supp D e).mpr ⟨t, hD₁sub ht, het⟩
        have hfilt : D₁.filter (fun t => e ∈ t) = D.filter (fun t => e ∈ t) := by
          ext t
          simp only [mem_filter]
          constructor
          · exact fun ⟨ht, het⟩ => ⟨hD₁sub ht, het⟩
          · intro ⟨htD, het⟩
            refine ⟨?_, het⟩
            by_contra htD₁
            have htD₂ : t ∈ D₂ := mem_sdiff.mpr ⟨htD, htD₁⟩
            exact Finset.disjoint_left.mp hdisj he ((hmem_supp D₂ e).mpr ⟨t, htD₂, het⟩)
        rw [hfilt]
        exact hreg e heD
      have hreg₂ : ∀ e ∈ supp D₂, (D₂.filter fun t => e ∈ t).card = 3 := by
        intro e he
        have heD : e ∈ supp D := by
          obtain ⟨t, ht, het⟩ := (hmem_supp D₂ e).mp he
          exact (hmem_supp D e).mpr ⟨t, hD₂sub ht, het⟩
        have hfilt : D₂.filter (fun t => e ∈ t) = D.filter (fun t => e ∈ t) := by
          ext t
          simp only [mem_filter]
          constructor
          · exact fun ⟨ht, het⟩ => ⟨hD₂sub ht, het⟩
          · intro ⟨htD, het⟩
            refine ⟨?_, het⟩
            by_contra htD₂
            have htD₁ : t ∈ D₁ := by
              by_contra hn
              exact htD₂ (mem_sdiff.mpr ⟨htD, hn⟩)
            exact Finset.disjoint_right.mp hdisj he ((hmem_supp D₁ e).mpr ⟨t, htD₁, het⟩)
        rw [hfilt]
        exact hreg e heD
      obtain ⟨c₁, hc₁⟩ := ih D₁ (by omega) hD₁ne
        (fun t ht => hunif t (hD₁sub ht)) hreg₁
        (fun s hs t ht => hlin s (hD₁sub hs) t (hD₁sub ht))
        (fun s hs t ht u hu => htri s (hD₁sub hs) t (hD₁sub ht) u (hD₁sub hu))
      obtain ⟨c₂, hc₂⟩ := ih D₂ (by omega) hD₂ne
        (fun t ht => hunif t (hD₂sub ht)) hreg₂
        (fun s hs t ht => hlin s (hD₂sub hs) t (hD₂sub ht))
        (fun s hs t ht u hu => htri s (hD₂sub hs) t (hD₂sub ht) u (hD₂sub hu))
      refine ⟨fun e => if e ∈ supp D₁ then c₁ e else c₂ e, fun t ht => ?_⟩
      by_cases ht₁ : t ∈ D₁
      · obtain ⟨e, he, f, hf, hne⟩ := hc₁ t ht₁
        have heS : e ∈ supp D₁ := (hmem_supp D₁ e).mpr ⟨t, ht₁, he⟩
        have hfS : f ∈ supp D₁ := (hmem_supp D₁ f).mpr ⟨t, ht₁, hf⟩
        exact ⟨e, he, f, hf, by simpa [heS, hfS] using hne⟩
      · have ht₂ : t ∈ D₂ := mem_sdiff.mpr ⟨ht, ht₁⟩
        obtain ⟨e, he, f, hf, hne⟩ := hc₂ t ht₂
        have heS : e ∉ supp D₁ := fun h =>
          Finset.disjoint_left.mp hdisj h ((hmem_supp D₂ e).mpr ⟨t, ht₂, he⟩)
        have hfS : f ∉ supp D₁ := fun h =>
          Finset.disjoint_left.mp hdisj h ((hmem_supp D₂ f).mpr ⟨t, ht₂, hf⟩)
        exact ⟨e, he, f, hf, by simpa [heS, hfS] using hne⟩
    let V : Finset E := supp D
    have hcard_eq : V.card = D.card := by
      have hsum1 : ∑ e ∈ V, (D.filter (fun t => e ∈ t)).card = 3 * V.card := by
        calc
          ∑ e ∈ V, (D.filter (fun t => e ∈ t)).card = ∑ _e ∈ V, 3 :=
            Finset.sum_congr rfl fun e he => hreg e he
          _ = 3 * V.card := by simp [mul_comm]
      have hsum2 : ∑ t ∈ D, (V.filter (fun e => e ∈ t)).card = 3 * D.card := by
        have heq : ∀ t ∈ D, V.filter (fun e => e ∈ t) = t := by
          intro t ht
          ext e
          simp only [mem_filter, and_iff_right_iff_imp]
          exact fun het => (hmem_supp D e).mpr ⟨t, ht, het⟩
        calc
          ∑ t ∈ D, (V.filter (fun e => e ∈ t)).card = ∑ t ∈ D, t.card :=
            Finset.sum_congr rfl fun t ht => by rw [heq t ht]
          _ = ∑ _t ∈ D, 3 := Finset.sum_congr rfl fun t ht => hunif t ht
          _ = 3 * D.card := by simp [mul_comm]
      have hcomm : ∑ e ∈ V, (D.filter (fun t => e ∈ t)).card =
          ∑ t ∈ D, (V.filter (fun e => e ∈ t)).card := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      omega
    let m := D.card
    have hm : 0 < m := Finset.card_pos.mpr hne
    have hVcard : Fintype.card {e : E // e ∈ V} = m := by simp [m, hcard_eq]
    have hDcard : Fintype.card {t : Finset E // t ∈ D} = m := by simp [m]
    let eV : Fin m ≃ {e : E // e ∈ V} := (Fintype.equivFinOfCardEq hVcard).symm
    let eD : Fin m ≃ {t : Finset E // t ∈ D} := (Fintype.equivFinOfCardEq hDcard).symm
    let adj : Fin m → Fin m → Prop := fun i j => (eV i).1 ∈ (eD j).1
    have hrow : ∀ i, (univ.filter (fun j => adj i j)).card = 3 := by
      intro i
      have hcard : (univ.filter (fun j => adj i j)).card =
          (D.filter (fun t => (eV i).1 ∈ t)).card := by
        refine Finset.card_bij (fun j _ => (eD j).1) ?_ ?_ ?_
        · intro j hj
          exact mem_filter.mpr ⟨(eD j).2, (mem_filter.mp hj).2⟩
        · intro j₁ _ j₂ _ h
          exact eD.injective (Subtype.ext h)
        · intro t ht
          obtain ⟨htD, hit⟩ := mem_filter.mp ht
          exact ⟨eD.symm ⟨t, htD⟩, mem_filter.mpr ⟨mem_univ _, by simpa [adj] using hit⟩, by simp⟩
      rw [hcard]
      exact hreg (eV i).1 (eV i).2
    have hcol : ∀ j, (univ.filter (fun i => adj i j)).card = 3 := by
      intro j
      have hcard : (univ.filter (fun i => adj i j)).card = (eD j).1.card := by
        refine Finset.card_bij (fun i _ => (eV i).1) ?_ ?_ ?_
        · intro i hi
          exact (mem_filter.mp hi).2
        · intro i₁ _ i₂ _ h
          exact eV.injective (Subtype.ext h)
        · intro e he
          have heV : e ∈ V := (hmem_supp D e).mpr ⟨(eD j).1, (eD j).2, he⟩
          exact ⟨eV.symm ⟨e, heV⟩, mem_filter.mpr ⟨mem_univ _, by simpa [adj] using he⟩, by simp⟩
      rw [hcard]
      exact hunif (eD j).1 (eD j).2
    have hconn : ∀ S : Finset (Fin m), 1 ≤ S.card → S.card < m →
        S.card < (univ.filter (fun j => ∃ i ∈ S, adj i j)).card := by
      intro S hS1 hSlt
      let N := univ.filter (fun j => ∃ i ∈ S, adj i j)
      have hge : S.card ≤ N.card := by
        convert hall_le_of_cubic (fun i => by convert hrow i) (fun j => by convert hcol j) S
      by_contra hnotlt
      change ¬ S.card < N.card at hnotlt
      have hNeq : N.card = S.card := by omega
      have hNall : ∀ j ∈ N, ∀ i : Fin m, adj i j → i ∈ S := by
        intro j₀ hj₀ i₀ hi₀j₀
        by_contra hi₀S
        have hstrict : (S.filter (fun i => adj i j₀)).card <
            (univ.filter (fun i => adj i j₀)).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset (Finset.filter_subset_filter _ (Finset.subset_univ S))]
          exact ⟨i₀, mem_filter.mpr ⟨mem_univ _, hi₀j₀⟩, fun h => hi₀S (mem_filter.mp h).1⟩
        have hlt : ∑ j ∈ N, (S.filter (fun i => adj i j)).card <
            ∑ j ∈ N, (univ.filter (fun i => adj i j)).card :=
          Finset.sum_lt_sum
            (fun j _ => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S)))
            ⟨j₀, hj₀, hstrict⟩
        have h1 : ∑ i ∈ S, (N.filter (fun j => adj i j)).card = 3 * S.card := by
          have heq : ∀ i ∈ S, N.filter (fun j => adj i j) = univ.filter (fun j => adj i j) := by
            intro i hi
            ext j
            simp only [N, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
            exact fun hij => ⟨i, hi, hij⟩
          calc
            ∑ i ∈ S, (N.filter (fun j => adj i j)).card
                = ∑ i ∈ S, (univ.filter (fun j => adj i j)).card :=
                  Finset.sum_congr rfl fun i hi => by rw [heq i hi]
            _ = ∑ _i ∈ S, 3 := Finset.sum_congr rfl fun i _ => hrow i
            _ = 3 * S.card := by simp [mul_comm]
        have h2 : ∑ j ∈ N, (univ.filter (fun i => adj i j)).card = 3 * N.card := by
          calc
            ∑ j ∈ N, (univ.filter (fun i => adj i j)).card = ∑ _j ∈ N, 3 :=
              Finset.sum_congr rfl fun j _ => hcol j
            _ = 3 * N.card := by simp [mul_comm]
        have hcomm : ∑ j ∈ N, (S.filter (fun i => adj i j)).card =
            ∑ i ∈ S, (N.filter (fun j => adj i j)).card := by
          simp_rw [Finset.card_filter]
          exact Finset.sum_comm
        rw [hcomm, h1, h2, hNeq] at hlt
        exact (lt_irrefl _) hlt
      let D₁ : Finset (Finset E) := N.image (fun j => (eD j).1)
      have hD₁sub : D₁ ⊆ D := by
        intro t ht
        obtain ⟨j, _, rfl⟩ := mem_image.mp ht
        exact (eD j).2
      have hD₁card : D₁.card = N.card :=
        Finset.card_image_of_injective N (fun j₁ j₂ h => eD.injective (Subtype.ext h))
      have hD₁ssub : D₁ ⊂ D := Finset.ssubset_iff_subset_ne.mpr ⟨hD₁sub, fun h => by
        have hc := congrArg Finset.card h
        omega⟩
      have hD₁ne : D₁.Nonempty := Finset.card_pos.mp (by omega)
      have hdisj : Disjoint (supp D₁) (supp (D \ D₁)) := by
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        obtain ⟨t₁, ht₁, het₁⟩ := (hmem_supp D₁ e).mp he₁
        obtain ⟨t₂, ht₂, het₂⟩ := (hmem_supp (D \ D₁) e).mp he₂
        obtain ⟨j₁, hj₁N, rfl⟩ := mem_image.mp ht₁
        have heV : e ∈ V := (hmem_supp D e).mpr ⟨(eD j₁).1, (eD j₁).2, het₁⟩
        let i := eV.symm ⟨e, heV⟩
        have hiS : i ∈ S := hNall j₁ hj₁N i (by simpa [adj, i] using het₁)
        have ht₂D : t₂ ∈ D := (mem_sdiff.mp ht₂).1
        have ht₂not : t₂ ∉ D₁ := (mem_sdiff.mp ht₂).2
        let j₂ := eD.symm ⟨t₂, ht₂D⟩
        have hj₂N : j₂ ∈ N := mem_filter.mpr ⟨mem_univ _, ⟨i, hiS, by simpa [adj, i, j₂] using het₂⟩⟩
        exact ht₂not (mem_image.mpr ⟨j₂, hj₂N, by simp [j₂]⟩)
      exact hsplit ⟨D₁, hD₁ssub, hD₁ne, hdisj⟩
    have hno4 : ∀ a₁ a₂ b₁ b₂ : Fin m, a₁ ≠ a₂ → b₁ ≠ b₂ →
        adj a₁ b₁ → adj a₁ b₂ → adj a₂ b₁ → adj a₂ b₂ → False := by
      intro a₁ a₂ b₁ b₂ ha hb h11 h12 h21 h22
      have htb : (eD b₁).1 ≠ (eD b₂).1 := fun h => hb (eD.injective (Subtype.ext h))
      have hea : (eV a₁).1 ≠ (eV a₂).1 := fun h => ha (eV.injective (Subtype.ext h))
      exact hea (hlin (eD b₁).1 (eD b₁).2 (eD b₂).1 (eD b₂).2 htb
        (eV a₁).1 h11 h12 (eV a₂).1 h21 h22)
    have hno6 : ∀ a₁ a₂ a₃ b₁ b₂ b₃ : Fin m,
        a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ → b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
        adj a₁ b₁ → adj a₁ b₂ → adj a₂ b₂ → adj a₂ b₃ → adj a₃ b₃ → adj a₃ b₁ → False := by
      intro a₁ a₂ a₃ b₁ b₂ b₃ ha₁₂ ha₁₃ ha₂₃ hb₁₂ hb₁₃ hb₂₃ h11 h12 h22 h23 h33 h31
      exact htri (eD b₁).1 (eD b₁).2 (eD b₂).1 (eD b₂).2 (eD b₃).1 (eD b₃).2
        (fun h => hb₁₂ (eD.injective (Subtype.ext h)))
        (fun h => hb₁₃ (eD.injective (Subtype.ext h)))
        (fun h => hb₂₃ (eD.injective (Subtype.ext h)))
        (eV a₁).1 h11 h12
        (eV a₃).1 h31 h33
        (eV a₂).1 h22 h23
        (fun h => ha₁₃ (eV.injective (Subtype.ext h)))
        (fun h => ha₁₂ (eV.injective (Subtype.ext h)))
        (fun h => ha₂₃.symm (eV.injective (Subtype.ext h)))
    obtain ⟨c, hc⟩ := colorable_of_connected_cubic_girth8 h1 h2 hm adj
      (fun i => by convert hrow i) (fun j => by convert hcol j)
      (fun S hS1 hSlt => by convert hconn S hS1 hSlt) hno4 hno6
    refine ⟨fun e => if he : e ∈ V then c (eV.symm ⟨e, he⟩) else false, fun t ht => ?_⟩
    obtain ⟨i₁, i₂, hi₁, hi₂, hne⟩ := hc (eD.symm ⟨t, ht⟩)
    have hi₁' : (eV i₁).1 ∈ t := by simpa [adj] using hi₁
    have hi₂' : (eV i₂).1 ∈ t := by simpa [adj] using hi₂
    refine ⟨(eV i₁).1, hi₁', (eV i₂).1, hi₂', ?_⟩
    simp only [(eV i₁).2, (eV i₂).2, ↓reduceDIte]
    simpa using hne

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R2_H2_R1.H1 := by
  intro h1 h2 n D hne hunif hreg hlin htri
  exact colorable_hypergraph h1 h2 D.card D le_rfl hne hunif hreg hlin htri

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R2_H2_R1_H1_R1


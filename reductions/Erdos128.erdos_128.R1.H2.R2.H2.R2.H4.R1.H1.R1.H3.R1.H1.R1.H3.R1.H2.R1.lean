import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1

/-!
Split the odd-girth ≥ 7 residual core into the exact C₇ case (`k = 7`) and the
long odd-cycle case (`k ≥ 9`). For both cases we expose distance-two
independence in `R`, the distance-two chord constraint for cycle attachments, a
cycle vertex of bounded `R`-degree (`≤ 2 * |R| / k`), and vertex-split
fractional cut-floor inequalities.
-/

open scoped BigOperators
open Finset
open scoped Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1

private lemma dist2_R_indep {V : Type} (G : SimpleGraph V) (R : Set V)
    (h5 : ¬ ∃ g : ℕ → R, ∀ i < 5, G.Adj (g i).1 (g ((i + 1) % 5)).1) (x : R) :
    G.IsIndepSet {y | y ∈ R ∧ ∃ z ∈ R, G.Adj x.1 z ∧ G.Adj z y} := by
  intro y₁ hy₁ y₂ hy₂ _ hadj
  rcases hy₁ with ⟨hy₁R, z₁, hz₁R, hxz₁, hz₁y₁⟩
  rcases hy₂ with ⟨hy₂R, z₂, hz₂R, hxz₂, hz₂y₂⟩
  refine h5 ⟨![x, ⟨z₁, hz₁R⟩, ⟨y₁, hy₁R⟩, ⟨y₂, hy₂R⟩, ⟨z₂, hz₂R⟩] ∘ Fin.ofNat 5, ?_⟩
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
  · exact hxz₁
  · exact hz₁y₁
  · exact hadj
  · exact hz₂y₂.symm
  · exact hxz₂.symm

private lemma cycle_adj_dist2_ordered {V : Type} (G : SimpleGraph V) (R : Set V)
    (k : ℕ) (hk7 : 7 ≤ k) (hkodd : Odd k) (f : ℕ → R)
    (hf : ∀ i < k, G.Adj (f i).1 (f ((i + 1) % k)).1)
    (hshort : ∀ l < k, Odd l → ¬ ∃ g : ℕ → R, ∀ i < l, G.Adj (g i).1 (g ((i + 1) % l)).1)
    (x : R) (i j : Fin k) (hij : i.1 < j.1)
    (hxi : G.Adj x.1 (f i.1).1) (hxj : G.Adj x.1 (f j.1).1) :
    (i.1 + 2) % k = j.1 ∨ (j.1 + 2) % k = i.1 := by
  have hkpos : 0 < k := by omega
  let d1 := j.1 - i.1
  let d2 := k - d1
  have hd12 : d1 + d2 = k := by omega
  rcases Nat.even_or_odd d1 with hd1even | hd1odd
  · have hd2odd : Odd d2 := by
      rcases hkodd with ⟨m, hm⟩
      rcases hd1even with ⟨r, hr⟩
      exact ⟨m - r, by omega⟩
    have hd2lt : d2 + 2 ≤ k := by
      rcases hd2odd with ⟨r, hr⟩
      rcases hkodd with ⟨m, hm⟩
      have : d2 < k := by omega
      omega
    have hd2ge : k ≤ d2 + 2 := by
      by_contra hlt
      push Not at hlt
      refine hshort (d2 + 2) hlt (hd2odd.add_even (by decide : Even 2)) ?_
      refine ⟨fun t => if t = 0 then x else f ((j.1 + (t - 1)) % k), ?_⟩
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0
        have h1 : 1 % (d2 + 2) = 1 := Nat.mod_eq_of_lt (by omega)
        dsimp only
        rw [if_pos rfl, h1, if_neg (by omega)]
        simpa [Nat.mod_eq_of_lt j.isLt] using hxj
      · by_cases htlast : t = d2 + 1
        · subst htlast
          have hwrap : (d2 + 1 + 1) % (d2 + 2) = 0 := by
            rw [show d2 + 1 + 1 = d2 + 2 by omega, Nat.mod_self]
          have hmod : (j.1 + (d2 + 1 - 1)) % k = i.1 := by
            have heq : j.1 + d2 = i.1 + k := by omega
            simp [show d2 + 1 - 1 = d2 by omega, heq, Nat.mod_eq_of_lt i.isLt]
          dsimp only
          rw [if_neg ht0, hwrap, if_pos rfl, hmod]
          exact hxi.symm
        · have ht1ne : t + 1 ≠ 0 := by omega
          have ht1lt : t + 1 < d2 + 2 := by omega
          dsimp only
          rw [if_neg ht0, Nat.mod_eq_of_lt ht1lt, if_neg ht1ne]
          have hadj := hf ((j.1 + (t - 1)) % k) (Nat.mod_lt _ hkpos)
          have hmod1 : ((j.1 + (t - 1)) % k + 1) % k = (j.1 + (t + 1 - 1)) % k := by
            have : t + 1 - 1 = (t - 1) + 1 := by omega
            rw [this, ← Nat.add_assoc, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rwa [hmod1] at hadj
    left
    have : d1 = 2 := by omega
    have : i.1 + 2 = j.1 := by omega
    rw [this, Nat.mod_eq_of_lt j.isLt]
  · have hd1lt : d1 + 2 ≤ k := by
      rcases hd1odd with ⟨r, hr⟩
      rcases hkodd with ⟨m, hm⟩
      have : d1 < k := by omega
      omega
    have hd1ge : k ≤ d1 + 2 := by
      by_contra hlt
      push Not at hlt
      refine hshort (d1 + 2) hlt (hd1odd.add_even (by decide : Even 2)) ?_
      refine ⟨fun t => if t = 0 then x else f (i.1 + (t - 1)), ?_⟩
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0
        have h1 : 1 % (d1 + 2) = 1 := Nat.mod_eq_of_lt (by omega)
        dsimp only
        rw [if_pos rfl, h1, if_neg (by omega)]
        simpa using hxi
      · by_cases htlast : t = d1 + 1
        · subst htlast
          have hwrap : (d1 + 1 + 1) % (d1 + 2) = 0 := by
            rw [show d1 + 1 + 1 = d1 + 2 by omega, Nat.mod_self]
          have hijeq : i.1 + (d1 + 1 - 1) = j.1 := by omega
          dsimp only
          rw [if_neg ht0, hwrap, if_pos rfl, hijeq]
          exact hxj.symm
        · have ht1ne : t + 1 ≠ 0 := by omega
          have ht1lt : t + 1 < d1 + 2 := by omega
          dsimp only
          rw [if_neg ht0, Nat.mod_eq_of_lt ht1lt, if_neg ht1ne]
          have hlt_k : i.1 + (t - 1) < k := by omega
          have hlt_k1 : i.1 + (t - 1) + 1 < k := by omega
          have hadj := hf (i.1 + (t - 1)) hlt_k
          rw [Nat.mod_eq_of_lt hlt_k1] at hadj
          have : i.1 + (t + 1 - 1) = i.1 + (t - 1) + 1 := by omega
          rwa [this]
    right
    have : d1 = k - 2 := by omega
    have heq : j.1 + 2 = i.1 + k := by omega
    simp [heq, Nat.mod_eq_of_lt i.isLt]

private lemma cycle_adj_dist2 {V : Type} (G : SimpleGraph V) (R : Set V)
    (k : ℕ) (hk7 : 7 ≤ k) (hkodd : Odd k) (f : ℕ → R)
    (hf : ∀ i < k, G.Adj (f i).1 (f ((i + 1) % k)).1)
    (hshort : ∀ l < k, Odd l → ¬ ∃ g : ℕ → R, ∀ i < l, G.Adj (g i).1 (g ((i + 1) % l)).1)
    (x : R) (i j : Fin k) (hij : i ≠ j)
    (hxi : G.Adj x.1 (f i.1).1) (hxj : G.Adj x.1 (f j.1).1) :
    (i.1 + 2) % k = j.1 ∨ (j.1 + 2) % k = i.1 := by
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · exact cycle_adj_dist2_ordered G R k hk7 hkodd f hf hshort x i j hlt hxi hxj
  · exact absurd (Fin.ext heq) hij
  · exact (cycle_adj_dist2_ordered G R k hk7 hkodd f hf hshort x j i hgt hxj hxi).symm

private lemma exists_cycle_vertex_deg_le {V : Type} [Fintype V] (G : SimpleGraph V)
    (R : Set V) (k : ℕ) (hk : 0 < k) (f : ℕ → R)
    (hdeg2 : ∀ x : R, (univ.filter fun i : Fin k => G.Adj x.1 (f i.1).1).card ≤ 2) :
    ∃ i : Fin k, k * (G.neighborSet (f i.1).1 ∩ R).ncard ≤ 2 * R.ncard := by
  have hdeg_sum :
      ∑ i : Fin k, (G.neighborSet (f i.1).1 ∩ R).ncard ≤ 2 * R.ncard := by
    have hncard_R : Fintype.card R = R.ncard := by
      rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ R]
      exact Set.ncard_congr (fun (x : R) _ => x.1) (fun x _ => x.2)
        (fun _ _ _ _ h => Subtype.ext h) (fun y hy => ⟨⟨y, hy⟩, Set.mem_univ _, rfl⟩)
    have hcard_eq : ∀ i : Fin k,
        (G.neighborSet (f i.1).1 ∩ R).ncard =
          (univ.filter fun x : R => G.Adj (f i.1).1 x.1).card := by
      intro i
      rw [← Set.ncard_coe_finset (univ.filter fun x : R => G.Adj (f i.1).1 x.1)]
      refine Set.ncard_congr (fun x (hx : x ∈ G.neighborSet (f i.1).1 ∩ R) => (⟨x, hx.2⟩ : R))
        ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hx.1
      · intro x y _ _ hxy
        exact congrArg Subtype.val hxy
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨x.1, ⟨hx, x.2⟩, Subtype.ext rfl⟩
    simp_rw [hcard_eq]
    have hswap :
        ∑ i : Fin k, (univ.filter fun x : R => G.Adj (f i.1).1 x.1).card =
          ∑ x : R, (univ.filter fun i : Fin k => G.Adj x.1 (f i.1).1).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
      simp [G.adj_comm]
    rw [hswap]
    calc ∑ x : R, (univ.filter fun i : Fin k => G.Adj x.1 (f i.1).1).card
        ≤ ∑ _x : R, 2 := Finset.sum_le_sum fun x _ => hdeg2 x
      _ = 2 * Fintype.card R := by simp [mul_comm]
      _ = 2 * R.ncard := by rw [hncard_R]
  by_contra hcon
  push Not at hcon
  have hlt : ∑ _i : Fin k, (2 * R.ncard) <
      ∑ i : Fin k, k * (G.neighborSet (f i.1).1 ∩ R).ncard := by
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    exact Finset.sum_lt_sum (fun i _ => le_of_lt (hcon i)) ⟨⟨0, hk⟩, Finset.mem_univ _, hcon _⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← Finset.mul_sum] at hlt
  have hkmul := Nat.mul_le_mul_left k hdeg_sum
  omega

private lemma refined_cut_z {V K : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → K)
    (hno : ¬ ∃ S : Set V, Fintype.card V ≤ 2 * S.ncard + 1 ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2) :
    ∀ w : K → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
      (Fintype.card V : ℚ) ^ 2 <
        25 * ∑ x, ∑ y, if G.Adj x y then w (p x) * w (p y) else 0 := by
  intro w hw hsum
  by_contra hle
  push Not at hle
  exact hno (by
    obtain ⟨S, hS1, hS2⟩ := fractional_sparse_half G (fun v => w (p v))
      (fun v => hw (p v)) hsum hle
    exact ⟨S, by omega, hS2⟩)

/-- Residual odd girth equals seven. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring (Fin 3)) (u v : V),
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d x := (N x).ncard
  let E S := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v)
  let q x := (c x, if x ∈ N u then (0 : Fin 3) else if x ∈ N v then 1 else 2)
  G.CliqueFree 3 → 36 ≤ n → G.Adj u v → d u ≤ d v → 41 * n < 250 * d u →
  3 * n ^ 2 < 25 * e → 8 * e ≤ n ^ 2 → 4 * e ≤ n * (d u + d v) → (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 25 * R.ncard < 13 * n →
  n ^ 2 < 50 * E R → 200 * E R < 9 * n ^ 2 → 2 * n ^ 2 < 125 * E (N u ∪ N v) →
  (∀ x, 10 * d x < 3 * n) → (∃ x, 4 * d x ≤ n) →
  (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) → (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
  (∀ x : R, G.IsIndepSet {y | y ∈ R ∧ ∃ z ∈ R, G.Adj x.1 z ∧ G.Adj z y}) →
  ∀ f : ℕ → R, (∀ i < 7, G.Adj (f i).1 (f ((i + 1) % 7)).1) →
  (∀ l < 7, Odd l → ¬ ∃ g : ℕ → R, ∀ i < l, G.Adj (g i).1 (g ((i + 1) % l)).1) →
  Function.Injective (fun i : Fin 7 => f i.1) →
  (∀ x : R, (univ.filter fun i : Fin 7 => G.Adj x.1 (f i.1).1).card ≤ 2) →
  (∀ x : R, ∀ i j : Fin 7, i ≠ j → G.Adj x.1 (f i.1).1 → G.Adj x.1 (f j.1).1 → (i.1 + 2) % 7 = j.1 ∨ (j.1 + 2) % 7 = i.1) →
  (∃ i : Fin 7, 7 * (N (f i.1).1 ∩ R).ncard ≤ 2 * R.ncard) →
  (∀ z : V, let p x := (q x, (fun i : Fin 7 => decide (G.Adj (f i.1).1 x)), decide (G.Adj z x))
  ∀ w : (Fin 3 × Fin 3) × (Fin 7 → Bool) × Bool → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
    ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w (p x) → (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (p x) * w (p y) else 0) →
  (∀ I : Set (Fin 3 × Fin 3), let S := {x | q x ∈ I}; ∀ T : Set V, Disjoint S T → G.IsIndepSet T →
    S.ncard ≤ n / 2 → n / 2 ≤ S.ncard + T.ncard →
    (n ^ 2 / 50 + 1) * T.ncard ≤ T.ncard * E S + (n / 2 - S.ncard) * (E (S ∪ T) - E S)) →
  ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

/-- Residual odd girth is at least nine. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring (Fin 3)) (u v : V),
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d x := (N x).ncard
  let E S := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v)
  let q x := (c x, if x ∈ N u then (0 : Fin 3) else if x ∈ N v then 1 else 2)
  G.CliqueFree 3 → 36 ≤ n → G.Adj u v → d u ≤ d v → 41 * n < 250 * d u →
  3 * n ^ 2 < 25 * e → 8 * e ≤ n ^ 2 → 4 * e ≤ n * (d u + d v) → (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 25 * R.ncard < 13 * n →
  n ^ 2 < 50 * E R → 200 * E R < 9 * n ^ 2 → 2 * n ^ 2 < 125 * E (N u ∪ N v) →
  (∀ x, 10 * d x < 3 * n) → (∃ x, 4 * d x ≤ n) →
  (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) → (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
  (∀ x : R, G.IsIndepSet {y | y ∈ R ∧ ∃ z ∈ R, G.Adj x.1 z ∧ G.Adj z y}) →
  ∀ k : ℕ, 9 ≤ k → Odd k → ∀ f : ℕ → R, (∀ i < k, G.Adj (f i).1 (f ((i + 1) % k)).1) →
  (∀ l < k, Odd l → ¬ ∃ g : ℕ → R, ∀ i < l, G.Adj (g i).1 (g ((i + 1) % l)).1) →
  Function.Injective (fun i : Fin k => f i.1) →
  (∀ x : R, (univ.filter fun i : Fin k => G.Adj x.1 (f i.1).1).card ≤ 2) →
  (∀ x : R, ∀ i j : Fin k, i ≠ j → G.Adj x.1 (f i.1).1 → G.Adj x.1 (f j.1).1 → (i.1 + 2) % k = j.1 ∨ (j.1 + 2) % k = i.1) →
  (∃ i : Fin k, k * (N (f i.1).1 ∩ R).ncard ≤ 2 * R.ncard) →
  (∀ z : V, let p x := (q x, (fun i : Fin k => decide (G.Adj (f i.1).1 x)), decide (G.Adj z x))
  ∀ w : (Fin 3 × Fin 3) × (Fin k → Bool) × Bool → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
    ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w (p x) → (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (p x) * w (p y) else 0) →
  (∀ I : Set (Fin 3 × Fin 3), let S := {x | q x ∈ I}; ∀ T : Set V, Disjoint S T → G.IsIndepSet T →
    S.ncard ≤ n / 2 → n / 2 ≤ S.ncard + T.ncard →
    (n ^ 2 / 50 + 1) * T.ncard ≤ T.ncard * E S + (n / 2 - S.ncard) * (E (S ∪ T) - E S)) →
  ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

theorem main :
    H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 V _ G _ c u v _n _e _N _d _E R _q hcf hn huv hduv h41 hlo hhi h4e hmax hsum
    hRhalf hRsize hRlo hRhi hUV hdeg hx4 _hc hα hpair _hc4
    k hk7 hkodd f hf hshort hinj hdeg2 _p _hcut hpairCut
  by_contra hno
  have h5 : ¬ ∃ g : ℕ → R, ∀ i < 5, G.Adj (g i).1 (g ((i + 1) % 5)).1 :=
    hshort 5 (by omega) (by decide : Odd 5)
  have hd2 : ∀ x : R, G.IsIndepSet {y | y ∈ R ∧ ∃ z ∈ R, G.Adj x.1 z ∧ G.Adj z y} :=
    dist2_R_indep G R h5
  have hcd2 : ∀ x : R, ∀ i j : Fin k, i ≠ j → G.Adj x.1 (f i.1).1 → G.Adj x.1 (f j.1).1 →
      (i.1 + 2) % k = j.1 ∨ (j.1 + 2) % k = i.1 :=
    cycle_adj_dist2 G R k hk7 hkodd f hf hshort
  have hmin_deg : ∃ i : Fin k, k * (G.neighborSet (f i.1).1 ∩ R).ncard ≤ 2 * R.ncard :=
    exists_cycle_vertex_deg_le G R k (by omega) f (by convert hdeg2)
  by_cases hk : k = 7
  · subst hk
    exact hno (h1 V G c u v hcf hn huv hduv h41 hlo hhi h4e hmax hsum
      hRhalf hRsize hRlo hRhi hUV hdeg hx4 hα hpair hd2 f hf hshort hinj hdeg2 hcd2 hmin_deg
      (fun z => refined_cut_z G _ hno) hpairCut)
  · have hk9 : 9 ≤ k := by
      rcases hkodd with ⟨m, hm⟩
      omega
    exact hno (h2 V G c u v hcf hn huv hduv h41 hlo hhi h4e hmax hsum
      hRhalf hRsize hRlo hRhi hUV hdeg hx4 hα hpair hd2 k hk9 hkodd f hf hshort hinj hdeg2
      hcd2 hmin_deg (fun z => refined_cut_z G _ hno) hpairCut)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1

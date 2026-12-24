import OMAStatements.S_max_minimal_dominating_sets
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Reduction R1 of max-minimal-dominating-sets: connected graphs without large modules

Reduces the conjecture `count G ^ 6 ≤ 15 ^ n` for all graphs `G` on `Fin n` to:
- `H1`: the small-order base cases `n ≤ 5` (which in particular yields `count G ≤ 9` at `n = 5`);
- `H2`: connected graphs on `n ≥ 6` vertices containing no proper module of size at least 5.

In `main`, strong induction on `n` eliminates disconnected graphs by component multiplicativity
`count G = count G₁ * count G₂`, and eliminates any connected graph with a proper module `M` of
size `m ≥ 5` (having `r = n - m ≥ 1` outside vertices, `t ≥ 1` of them adjacent to `M`, and
`U` the remaining `r - t` outside vertices) via the modular decomposition:
  `count G ≤ A + B * v_m + m * C`,
  `A + 6 * B + 4 * C ≤ count G_C4`,
where `G_C4` replaces `M` by a 4-cycle `C_4` on `r + 4 < n` vertices, `B = count G[U]`, and
`v_m = count G[M]`. Exact integer sixth-power arithmetic then closes both `m = 5` and `m ≥ 6`.
-/

namespace OMA.R_max_minimal_dominating_sets_R1

open OMA.S_max_minimal_dominating_sets

/-- Small-order base case: every graph on at most 5 vertices satisfies the 15^(n/6) bound. -/
def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 5 → ∀ (G : SimpleGraph (Fin n)),
    OMA.S_max_minimal_dominating_sets.count G ^ 6 ≤ 15 ^ n

/-- Connected module-free core: every connected graph on n ≥ 6 vertices with no proper
module of size at least 5 satisfies the 15^(n/6) bound. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 6 ≤ n → G.Connected →
    (∀ M : Finset (Fin n), 5 ≤ M.card → M.card < n →
      ∃ v : Fin n, v ∉ M ∧ (∃ u ∈ M, G.Adj v u) ∧ (∃ w ∈ M, ¬ G.Adj v w)) →
    OMA.S_max_minimal_dominating_sets.count G ^ 6 ≤ 15 ^ n

/-! ### Exact integer sixth-power arithmetic -/

theorem term_pow6_le {a b a' b' M : ℕ} (k : ℕ) (hk : k ≤ 6)
    (ha : a ^ 6 ≤ a' ^ 6 * M) (hb : b ^ 6 ≤ b' ^ 6 * M) :
    a ^ k * b ^ (6 - k) ≤ a' ^ k * b' ^ (6 - k) * M := by
  have h6 : (a ^ k * b ^ (6 - k)) ^ 6 ≤ (a' ^ k * b' ^ (6 - k) * M) ^ 6 := by
    have hL : (a ^ k * b ^ (6 - k)) ^ 6 = (a ^ 6) ^ k * (b ^ 6) ^ (6 - k) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 6, mul_comm (6 - k) 6, pow_mul, pow_mul]
    have hR : (a' ^ k * b' ^ (6 - k) * M) ^ 6 =
        (a' ^ 6 * M) ^ k * (b' ^ 6 * M) ^ (6 - k) := by
      have hk6 : k + (6 - k) = 6 := Nat.add_sub_of_le hk
      calc
        (a' ^ k * b' ^ (6 - k) * M) ^ 6
            = (a' ^ k) ^ 6 * (b' ^ (6 - k)) ^ 6 * M ^ 6 := by rw [mul_pow, mul_pow]
        _ = (a' ^ 6) ^ k * (b' ^ 6) ^ (6 - k) * (M ^ k * M ^ (6 - k)) := by
            rw [← pow_mul, ← pow_mul, mul_comm k 6, mul_comm (6 - k) 6,
                pow_mul, pow_mul, ← pow_add, hk6]
        _ = ((a' ^ 6) ^ k * M ^ k) * ((b' ^ 6) ^ (6 - k) * M ^ (6 - k)) := by ring
        _ = (a' ^ 6 * M) ^ k * (b' ^ 6 * M) ^ (6 - k) := by rw [mul_pow, mul_pow]
    rw [hL, hR]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left ha k) (Nat.pow_le_pow_left hb (6 - k))
  exact (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp h6

theorem pow6_add_le {x y x' y' M : ℕ}
    (hx : x ^ 6 ≤ x' ^ 6 * M) (hy : y ^ 6 ≤ y' ^ 6 * M) :
    (x + y) ^ 6 ≤ (x' + y') ^ 6 * M := by
  have h0 := term_pow6_le 0 (by decide) hx hy
  have h1 := term_pow6_le 1 (by decide) hx hy
  have h2 := term_pow6_le 2 (by decide) hx hy
  have h3 := term_pow6_le 3 (by decide) hx hy
  have h4 := term_pow6_le 4 (by decide) hx hy
  have h5 := term_pow6_le 5 (by decide) hx hy
  have h6 := term_pow6_le 6 (by decide) hx hy
  simp only [Nat.reduceSub] at h0 h1 h2 h3 h4 h5 h6
  have hexpL : (x + y) ^ 6 =
      x ^ 0 * y ^ 6 + 6 * (x ^ 1 * y ^ 5) + 15 * (x ^ 2 * y ^ 4) +
      20 * (x ^ 3 * y ^ 3) + 15 * (x ^ 4 * y ^ 2) + 6 * (x ^ 5 * y ^ 1) +
      x ^ 6 * y ^ 0 := by ring
  have hexpR : (x' + y') ^ 6 * M =
      (x' ^ 0 * y' ^ 6 * M) + 6 * (x' ^ 1 * y' ^ 5 * M) + 15 * (x' ^ 2 * y' ^ 4 * M) +
      20 * (x' ^ 3 * y' ^ 3 * M) + 15 * (x' ^ 4 * y' ^ 2 * M) + 6 * (x' ^ 5 * y' ^ 1 * M) +
      (x' ^ 6 * y' ^ 0 * M) := by ring
  rw [hexpL, hexpR]
  linarith

theorem pow6_add3_le {a b c a' b' c' M : ℕ}
    (ha : a ^ 6 ≤ a' ^ 6 * M) (hb : b ^ 6 ≤ b' ^ 6 * M) (hc : c ^ 6 ≤ c' ^ 6 * M) :
    (a + b + c) ^ 6 ≤ (a' + b' + c') ^ 6 * M :=
  pow6_add_le (pow6_add_le ha hb) hc

theorem jensen_3_1 (u v : ℕ) :
    243 * (u + v) ^ 6 ≤ 1024 * (u ^ 6 + 243 * v ^ 6) := by
  zify
  have hpos :
      0 ≤ ((u : ℤ) - 3 * (v : ℤ)) ^ 2 *
        (781 * (u : ℤ) ^ 4 + 3228 * (u : ℤ) ^ 3 * (v : ℤ) +
         8694 * (u : ℤ) ^ 2 * (v : ℤ) ^ 2 + 18252 * (u : ℤ) * (v : ℤ) ^ 3 +
         27621 * (v : ℤ) ^ 4) := by positivity
  linarith

theorem m_pow6_le {m : ℕ} (hm : 6 ≤ m) :
    (15 * m) ^ 6 ≤ 6 ^ 6 * 15 ^ m := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [mul_pow, mul_comm (15 ^ 6) (6 ^ 6)]
  | succ k hk ih =>
    have hstep : (k + 1) ^ 6 ≤ 15 * k ^ 6 := by
      have h23 : 2 * (k + 1) ≤ 3 * k := by omega
      have hpow : (2 * (k + 1)) ^ 6 ≤ (3 * k) ^ 6 := Nat.pow_le_pow_left h23 6
      have h64 : 64 * (k + 1) ^ 6 ≤ 729 * k ^ 6 := by
        simpa [mul_pow] using hpow
      have h960 : 729 * k ^ 6 ≤ 64 * (15 * k ^ 6) := by
        calc
          729 * k ^ 6 ≤ 960 * k ^ 6 := Nat.mul_le_mul_right _ (by decide)
          _ = 64 * (15 * k ^ 6) := by ring
      exact Nat.le_of_mul_le_mul_left (le_trans h64 h960) (by decide : 0 < 64)
    calc
      (15 * (k + 1)) ^ 6 = 15 ^ 6 * (k + 1) ^ 6 := by rw [mul_pow]
      _ ≤ 15 ^ 6 * (15 * k ^ 6) := Nat.mul_le_mul_left _ hstep
      _ = 15 * (15 * k) ^ 6 := by rw [mul_pow]; ring
      _ ≤ 15 * (6 ^ 6 * 15 ^ k) := Nat.mul_le_mul_left 15 ih
      _ = 6 ^ 6 * 15 ^ (k + 1) := by rw [pow_succ]; ring

theorem mod_arith_m5 {r F5 F4 A B C v5 : ℕ}
    (hF5 : F5 ≤ A + B * v5 + 5 * C)
    (hv5 : v5 ^ 6 ≤ 15 ^ 5)
    (hF4_lo : A + 6 * B + 4 * C ≤ F4)
    (hF4_hi : F4 ^ 6 ≤ 15 ^ (r + 4)) :
    F5 ^ 6 ≤ 15 ^ (r + 5) := by
  have hv5_le : v5 ≤ 9 := by
    by_contra h
    have h10 : 10 ≤ v5 := by omega
    have hpow : 10 ^ 6 ≤ v5 ^ 6 := Nat.pow_le_pow_left h10 6
    have : 10 ^ 6 ≤ 15 ^ 5 := le_trans hpow hv5
    omega
  have h23 : 2 * F5 ≤ 3 * F4 := by
    have h1 : B * v5 ≤ B * 9 := Nat.mul_le_mul_left B hv5_le
    linarith
  have hpow : (2 * F5) ^ 6 ≤ (3 * F4) ^ 6 := Nat.pow_le_pow_left h23 6
  have h64 : 64 * F5 ^ 6 ≤ 729 * F4 ^ 6 := by
    simpa [mul_pow] using hpow
  have hstep : 729 * F4 ^ 6 ≤ 64 * 15 ^ (r + 5) := by
    calc
      729 * F4 ^ 6 ≤ 729 * 15 ^ (r + 4) := Nat.mul_le_mul_left 729 hF4_hi
      _ ≤ 960 * 15 ^ (r + 4) := Nat.mul_le_mul_right _ (by decide)
      _ = 64 * 15 ^ (r + 5) := by rw [show r + 5 = (r + 4) + 1 by omega, pow_succ]; ring
  exact Nat.le_of_mul_le_mul_left (le_trans h64 hstep) (by decide : 0 < 64)

theorem mod_arith_m6 {r m Fm F4 A B C vm : ℕ}
    (hm : 6 ≤ m)
    (hFm : Fm ≤ A + B * vm + m * C)
    (hvm : vm ^ 6 ≤ 15 ^ m)
    (hF4_lo : A + 6 * B + 4 * C ≤ F4)
    (hF4_hi : F4 ^ 6 ≤ 15 ^ (r + 4))
    (hB : 15 * B ^ 6 ≤ 15 ^ r) :
    Fm ^ 6 ≤ 15 ^ (r + m) := by
  have h15_le : 15 ^ 6 ≤ 15 ^ m := Nat.pow_le_pow_right (by decide : 1 ≤ 15) hm
  have hA : (15 * A) ^ 6 ≤ A ^ 6 * 15 ^ m := by
    rw [mul_pow, mul_comm (15 ^ 6) (A ^ 6)]
    exact Nat.mul_le_mul_left _ h15_le
  have hBv : (15 * (B * vm)) ^ 6 ≤ (15 * B) ^ 6 * 15 ^ m := by
    calc
      (15 * (B * vm)) ^ 6 = (15 * B) ^ 6 * vm ^ 6 := by rw [← mul_assoc, mul_pow]
      _ ≤ (15 * B) ^ 6 * 15 ^ m := Nat.mul_le_mul_left _ hvm
  have hmC : (15 * (m * C)) ^ 6 ≤ (6 * C) ^ 6 * 15 ^ m := by
    calc
      (15 * (m * C)) ^ 6 = (15 * m) ^ 6 * C ^ 6 := by rw [← mul_assoc, mul_pow]
      _ ≤ (6 ^ 6 * 15 ^ m) * C ^ 6 := Nat.mul_le_mul_right _ (m_pow6_le hm)
      _ = (6 * C) ^ 6 * 15 ^ m := by rw [mul_pow]; ring
  have hpart1 : 15 ^ 6 * Fm ^ 6 ≤ (A + 15 * B + 6 * C) ^ 6 * 15 ^ m := by
    have hmul : 15 * Fm ≤ 15 * A + 15 * (B * vm) + 15 * (m * C) := by linarith
    calc
      15 ^ 6 * Fm ^ 6 = (15 * Fm) ^ 6 := by rw [mul_pow]
      _ ≤ (15 * A + 15 * (B * vm) + 15 * (m * C)) ^ 6 := Nat.pow_le_pow_left hmul 6
      _ ≤ (A + 15 * B + 6 * C) ^ 6 * 15 ^ m := pow6_add3_le hA hBv hmC
  have hpart2 : (A + 15 * B + 6 * C) ^ 6 ≤ 15 ^ 6 * 15 ^ r := by
    have hlin : 2 * (A + 15 * B + 6 * C) ≤ 3 * F4 + 12 * B := by linarith
    have hpow : (2 * (A + 15 * B + 6 * C)) ^ 6 ≤ (3 * F4 + 12 * B) ^ 6 :=
      Nat.pow_le_pow_left hlin 6
    have hj := jensen_3_1 (3 * F4) (12 * B)
    have hstep1 : 243 * (64 * (A + 15 * B + 6 * C) ^ 6) ≤
        1024 * ((3 * F4) ^ 6 + 243 * (12 * B) ^ 6) := by
      have : 243 * (2 * (A + 15 * B + 6 * C)) ^ 6 ≤ 243 * (3 * F4 + 12 * B) ^ 6 :=
        Nat.mul_le_mul_left 243 hpow
      have h64 : (2 * (A + 15 * B + 6 * C)) ^ 6 = 64 * (A + 15 * B + 6 * C) ^ 6 := by
        rw [mul_pow]; norm_num
      rw [h64] at this
      exact le_trans this hj
    have hu : (3 * F4) ^ 6 ≤ 36905625 * 15 ^ r := by
      calc
        (3 * F4) ^ 6 = 729 * F4 ^ 6 := by rw [mul_pow]; norm_num
        _ ≤ 729 * 15 ^ (r + 4) := Nat.mul_le_mul_left 729 hF4_hi
        _ = 36905625 * 15 ^ r := by rw [pow_add]; norm_num; ring
    have hv : 15 * (243 * (12 * B) ^ 6) ≤ 725594112 * 15 ^ r := by
      calc
        15 * (243 * (12 * B) ^ 6) = 725594112 * (15 * B ^ 6) := by rw [mul_pow]; norm_num; ring
        _ ≤ 725594112 * 15 ^ r := Nat.mul_le_mul_left 725594112 hB
    have hcomb : 15 * (243 * (64 * (A + 15 * B + 6 * C) ^ 6)) ≤
        15 * (243 * (64 * (15 ^ 6 * 15 ^ r))) := by
      calc
        15 * (243 * (64 * (A + 15 * B + 6 * C) ^ 6))
            ≤ 15 * (1024 * ((3 * F4) ^ 6 + 243 * (12 * B) ^ 6)) :=
              Nat.mul_le_mul_left 15 hstep1
        _ = 1024 * (15 * (3 * F4) ^ 6 + 15 * (243 * (12 * B) ^ 6)) := by ring
        _ ≤ 1024 * (15 * (36905625 * 15 ^ r) + 725594112 * 15 ^ r) := by
              exact Nat.mul_le_mul_left 1024 (Nat.add_le_add (Nat.mul_le_mul_left 15 hu) hv)
        _ = 1309878770688 * 15 ^ r := by ring
        _ ≤ 2657205000000 * 15 ^ r := Nat.mul_le_mul_right _ (by decide)
        _ = 15 * (243 * (64 * (15 ^ 6 * 15 ^ r))) := by norm_num; ring
    exact Nat.le_of_mul_le_mul_left
      (Nat.le_of_mul_le_mul_left
        (Nat.le_of_mul_le_mul_left hcomb (by decide : 0 < 15))
        (by decide : 0 < 243))
      (by decide : 0 < 64)
  have hfinal : 15 ^ 6 * Fm ^ 6 ≤ 15 ^ 6 * 15 ^ (r + m) := by
    calc
      15 ^ 6 * Fm ^ 6 ≤ (A + 15 * B + 6 * C) ^ 6 * 15 ^ m := hpart1
      _ ≤ (15 ^ 6 * 15 ^ r) * 15 ^ m := Nat.mul_le_mul_right _ hpart2
      _ = 15 ^ 6 * 15 ^ (r + m) := by rw [pow_add]; ring
  exact Nat.le_of_mul_le_mul_left hfinal (by decide : 0 < 15 ^ 6)

/-! ### Component multiplicativity for disconnected graphs -/

theorem not_connected_split {n : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin n)}
    (hnc : ¬ G.Connected) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ S.card < n ∧
      ∀ u ∈ S, ∀ v ∉ S, ¬ G.Adj u v := by
  classical
  let v0 : Fin n := ⟨0, hn⟩
  let S : Finset (Fin n) := Finset.univ.filter (fun u => G.Reachable v0 u)
  have hv0 : v0 ∈ S := by
    simp [S]
  have hlt : S.card < n := by
    by_contra hge
    have hfull : S = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ S) (by
      simpa using Nat.le_of_not_lt hge)
    apply hnc
    have : Nonempty (Fin n) := ⟨v0⟩
    refine ⟨fun a b => ?_⟩
    have ha : G.Reachable v0 a := by
      have : a ∈ S := hfull ▸ Finset.mem_univ a
      exact (Finset.mem_filter.mp this).2
    have hb : G.Reachable v0 b := by
      have : b ∈ S := hfull ▸ Finset.mem_univ b
      exact (Finset.mem_filter.mp this).2
    exact ha.symm.trans hb
  refine ⟨S, ⟨v0, hv0⟩, hlt, ?_⟩
  intro u hu v hv hadj
  have hru : G.Reachable v0 u := (Finset.mem_filter.mp hu).2
  have hrv : G.Reachable v0 v := hru.trans hadj.reachable
  exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hrv⟩)

theorem count_split_disjoint {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hcut : ∀ u ∈ S, ∀ v ∉ S, ¬ G.Adj u v) :
    ∃ (G₁ : SimpleGraph (Fin S.card)) (G₂ : SimpleGraph (Fin Sᶜ.card)),
      count G = count G₁ * count G₂ := by
  classical
  let e1 : Fin S.card ≃ {x : Fin n // x ∈ S} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let e2 : Fin Sᶜ.card ≃ {x : Fin n // x ∈ Sᶜ} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Sᶜ)).symm
  let f1 : Fin S.card ↪ Fin n :=
    ⟨fun i => (e1 i).1, fun a b h => e1.injective (Subtype.ext h)⟩
  let f2 : Fin Sᶜ.card ↪ Fin n :=
    ⟨fun j => (e2 j).1, fun a b h => e2.injective (Subtype.ext h)⟩
  let G1 : SimpleGraph (Fin S.card) := G.comap f1
  let G2 : SimpleGraph (Fin Sᶜ.card) := G.comap f2
  refine ⟨G1, G2, ?_⟩
  have hf1_mem : ∀ i, f1 i ∈ S := fun i => (e1 i).2
  have hf2_nmem : ∀ j, f2 j ∉ S := fun j => Finset.mem_compl.mp (e2 j).2
  have hno12 : ∀ i j, ¬ G.Adj (f1 i) (f2 j) := fun i j => hcut _ (hf1_mem i) _ (hf2_nmem j)
  have hno21 : ∀ j i, ¬ G.Adj (f2 j) (f1 i) := fun j i h => hno12 i j h.symm
  have hdom_iff : ∀ (D1 : Finset (Fin S.card)) (D2 : Finset (Fin Sᶜ.card)),
      Dominates G (D1.map f1 ∪ D2.map f2) ↔ Dominates G1 D1 ∧ Dominates G2 D2 := by
    intro D1 D2
    constructor
    · intro hD
      constructor
      · intro i
        rcases hD (f1 i) with hmem | ⟨u, hu, hadj⟩
        · rcases Finset.mem_union.mp hmem with h1 | h2
          · left
            rcases Finset.mem_map.mp h1 with ⟨i', hi', heq⟩
            exact f1.injective heq ▸ hi'
          · rcases Finset.mem_map.mp h2 with ⟨j', _, heq⟩
            exact absurd (heq ▸ hf1_mem i) (hf2_nmem j')
        · rcases Finset.mem_union.mp hu with h1 | h2
          · right
            rcases Finset.mem_map.mp h1 with ⟨i', hi', rfl⟩
            exact ⟨i', hi', hadj⟩
          · rcases Finset.mem_map.mp h2 with ⟨j', _, rfl⟩
            exact absurd hadj (hno21 j' i)
      · intro j
        rcases hD (f2 j) with hmem | ⟨u, hu, hadj⟩
        · rcases Finset.mem_union.mp hmem with h1 | h2
          · rcases Finset.mem_map.mp h1 with ⟨i', _, heq⟩
            exact absurd (heq.symm ▸ hf1_mem i') (hf2_nmem j)
          · left
            rcases Finset.mem_map.mp h2 with ⟨j', hj', heq⟩
            exact f2.injective heq ▸ hj'
        · rcases Finset.mem_union.mp hu with h1 | h2
          · rcases Finset.mem_map.mp h1 with ⟨i', _, rfl⟩
            exact absurd hadj (hno12 i' j)
          · right
            rcases Finset.mem_map.mp h2 with ⟨j', hj', rfl⟩
            exact ⟨j', hj', hadj⟩
    · rintro ⟨h1, h2⟩ v
      by_cases hv : v ∈ S
      · let i : Fin S.card := e1.symm ⟨v, hv⟩
        have hvi : f1 i = v := congrArg Subtype.val (e1.apply_symm_apply ⟨v, hv⟩)
        rcases h1 i with hi | ⟨i', hi', hadj⟩
        · left
          exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i, hi, hvi⟩)
        · right
          exact ⟨f1 i', Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i', hi', rfl⟩), hvi ▸ hadj⟩
      · have hvc : v ∈ Sᶜ := Finset.mem_compl.mpr hv
        let j : Fin Sᶜ.card := e2.symm ⟨v, hvc⟩
        have hvj : f2 j = v := congrArg Subtype.val (e2.apply_symm_apply ⟨v, hvc⟩)
        rcases h2 j with hj | ⟨j', hj', hadj⟩
        · left
          exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j, hj, hvj⟩)
        · right
          exact ⟨f2 j', Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j', hj', rfl⟩), hvj ▸ hadj⟩
  have hmin_iff : ∀ (D1 : Finset (Fin S.card)) (D2 : Finset (Fin Sᶜ.card)),
      Minimal G (D1.map f1 ∪ D2.map f2) ↔ Minimal G1 D1 ∧ Minimal G2 D2 := by
    intro D1 D2
    have hdisj : Disjoint (D1.map f1) (D2.map f2) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨i, _, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨j, _, heq⟩
      exact hf2_nmem j (heq ▸ hf1_mem i)
    have herase1 : ∀ i, (D1.map f1 ∪ D2.map f2).erase (f1 i) =
        (D1.erase i).map f1 ∪ D2.map f2 := by
      intro i
      ext x
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_map]
      constructor
      · rintro ⟨hne, ⟨i', hi', rfl⟩ | ⟨j', hj', rfl⟩⟩
        · left; exact ⟨i', ⟨fun h => hne (by rw [h]), hi'⟩, rfl⟩
        · right; exact ⟨j', hj', rfl⟩
      · rintro (⟨i', ⟨hne, hi'⟩, rfl⟩ | ⟨j', hj', rfl⟩)
        · exact ⟨fun h => hne (f1.injective h), Or.inl ⟨i', hi', rfl⟩⟩
        · exact ⟨fun h => hf2_nmem j' (h ▸ hf1_mem i), Or.inr ⟨j', hj', rfl⟩⟩
    have herase2 : ∀ j, (D1.map f1 ∪ D2.map f2).erase (f2 j) =
        D1.map f1 ∪ (D2.erase j).map f2 := by
      intro j
      ext x
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_map]
      constructor
      · rintro ⟨hne, ⟨i', hi', rfl⟩ | ⟨j', hj', rfl⟩⟩
        · left; exact ⟨i', hi', rfl⟩
        · right; exact ⟨j', ⟨fun h => hne (by rw [h]), hj'⟩, rfl⟩
      · rintro (⟨i', hi', rfl⟩ | ⟨j', ⟨hne, hj'⟩, rfl⟩)
        · exact ⟨fun h => hf2_nmem j (h.symm ▸ hf1_mem i'), Or.inl ⟨i', hi', rfl⟩⟩
        · exact ⟨fun h => hne (f2.injective h), Or.inr ⟨j', hj', rfl⟩⟩
    constructor
    · rintro ⟨hD, hmin⟩
      obtain ⟨hD1, hD2⟩ := (hdom_iff D1 D2).mp hD
      refine ⟨⟨hD1, ?_⟩, ⟨hD2, ?_⟩⟩
      · intro i hi hdom'
        apply hmin (f1 i) (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i, hi, rfl⟩))
        rw [herase1 i]
        exact (hdom_iff _ _).mpr ⟨hdom', hD2⟩
      · intro j hj hdom'
        apply hmin (f2 j) (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j, hj, rfl⟩))
        rw [herase2 j]
        exact (hdom_iff _ _).mpr ⟨hD1, hdom'⟩
    · rintro ⟨⟨hD1, hm1⟩, ⟨hD2, hm2⟩⟩
      refine ⟨(hdom_iff D1 D2).mpr ⟨hD1, hD2⟩, ?_⟩
      intro v hv hdom'
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · rcases Finset.mem_map.mp hv1 with ⟨i, hi, rfl⟩
        rw [herase1 i] at hdom'
        exact hm1 i hi ((hdom_iff _ _).mp hdom').1
      · rcases Finset.mem_map.mp hv2 with ⟨j, hj, rfl⟩
        rw [herase2 j] at hdom'
        exact hm2 j hj ((hdom_iff _ _).mp hdom').2
  unfold count
  rw [← Finset.card_product]
  refine Finset.card_bij (fun D _ =>
      (Finset.univ.filter (fun i : Fin S.card => f1 i ∈ D),
       Finset.univ.filter (fun j : Fin Sᶜ.card => f2 j ∈ D))) ?_ ?_ ?_
  · intro D hD
    have hDeq : D = (Finset.univ.filter (fun i : Fin S.card => f1 i ∈ D)).map f1 ∪
        (Finset.univ.filter (fun j : Fin Sᶜ.card => f2 j ∈ D)).map f2 := by
      ext v
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hv
        by_cases hS : v ∈ S
        · left
          refine ⟨e1.symm ⟨v, hS⟩, ?_, congrArg Subtype.val (e1.apply_symm_apply ⟨v, hS⟩)⟩
          rwa [show f1 (e1.symm ⟨v, hS⟩) = v from congrArg Subtype.val (e1.apply_symm_apply ⟨v, hS⟩)]
        · right
          have hSc : v ∈ Sᶜ := Finset.mem_compl.mpr hS
          refine ⟨e2.symm ⟨v, hSc⟩, ?_, congrArg Subtype.val (e2.apply_symm_apply ⟨v, hSc⟩)⟩
          rwa [show f2 (e2.symm ⟨v, hSc⟩) = v from congrArg Subtype.val (e2.apply_symm_apply ⟨v, hSc⟩)]
      · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) <;> assumption
    have hminD : Minimal G D := (Finset.mem_filter.mp hD).2
    rw [hDeq, hmin_iff] at hminD
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hminD.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hminD.2⟩⟩
  · intro D hD D' hD' heq
    rcases Prod.mk.inj heq with ⟨h1, h2⟩
    ext v
    by_cases hS : v ∈ S
    · let i := e1.symm ⟨v, hS⟩
      have hvi : f1 i = v := congrArg Subtype.val (e1.apply_symm_apply ⟨v, hS⟩)
      have hmem : i ∈ Finset.univ.filter (fun k => f1 k ∈ D) ↔
          i ∈ Finset.univ.filter (fun k => f1 k ∈ D') := by rw [h1]
      simpa [hvi] using hmem
    · have hSc : v ∈ Sᶜ := Finset.mem_compl.mpr hS
      let j := e2.symm ⟨v, hSc⟩
      have hvj : f2 j = v := congrArg Subtype.val (e2.apply_symm_apply ⟨v, hSc⟩)
      have hmem : j ∈ Finset.univ.filter (fun k => f2 k ∈ D) ↔
          j ∈ Finset.univ.filter (fun k => f2 k ∈ D') := by rw [h2]
      simpa [hvj] using hmem
  · rintro ⟨D1, D2⟩ hpair
    rcases Finset.mem_product.mp hpair with ⟨h1, h2⟩
    refine ⟨D1.map f1 ∪ D2.map f2, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmin_iff D1 D2).mpr ⟨?_, ?_⟩⟩
      · exact (Finset.mem_filter.mp h1).2
      · exact (Finset.mem_filter.mp h2).2
    · ext i
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map]
        constructor
        · rintro (⟨i', hi', heq⟩ | ⟨j', _, heq⟩)
          · exact f1.injective heq ▸ hi'
          · exact absurd (heq ▸ hf1_mem i) (hf2_nmem j')
        · intro hi; exact Or.inl ⟨i, hi, rfl⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map]
        constructor
        · rintro (⟨i', _, heq⟩ | ⟨j', hj', heq⟩)
          · exact absurd (heq.symm ▸ hf1_mem i') (hf2_nmem i)
          · exact f2.injective heq ▸ hj'
        · intro hj; exact Or.inr ⟨i, hj, rfl⟩

/-! ### Module decomposition and 4-cycle replacement -/

theorem module_bounds {n : ℕ} (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (M : Finset (Fin n)) (hM5 : 5 ≤ M.card) (hMlt : M.card < n)
    (hmod : ∀ v : Fin n, v ∉ M → (∀ u ∈ M, G.Adj v u) ∨ (∀ u ∈ M, ¬ G.Adj v u)) :
    ∃ (r m u_card A B C : ℕ)
      (G_M : SimpleGraph (Fin m)) (G_U : SimpleGraph (Fin u_card))
      (G_C4 : SimpleGraph (Fin (r + 4))),
      m = M.card ∧ r + m = n ∧ u_card + 1 ≤ r ∧
      B = count G_U ∧
      count G ≤ A + B * count G_M + m * C ∧
      A + 6 * B + 4 * C ≤ count G_C4 := by
  classical
  let m : ℕ := M.card
  let R : Finset (Fin n) := Mᶜ
  let r : ℕ := R.card
  have hrm : r + m = n := by
    simp [r, m, R, add_comm]
  have hMne : M.Nonempty := Finset.card_pos.mp (by omega)
  have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
  let T : Finset (Fin n) := R.filter (fun v => ∀ u ∈ M, G.Adj v u)
  let U : Finset (Fin n) := R \ T
  have hTU_disj : Disjoint T U := Finset.disjoint_sdiff
  have hTU_union : T ∪ U = R := Finset.union_sdiff_of_subset (Finset.filter_subset _ R)
  have hT_adj : ∀ v ∈ T, ∀ u ∈ M, G.Adj v u := fun v hv => (Finset.mem_filter.mp hv).2
  have hU_nadj : ∀ v ∈ U, ∀ u ∈ M, ¬ G.Adj v u := by
    intro v hv
    have hvR : v ∈ R := (Finset.mem_sdiff.mp hv).1
    have hvNT : v ∉ T := (Finset.mem_sdiff.mp hv).2
    rcases hmod v (Finset.mem_compl.mp hvR) with hall | hnone
    · exact absurd (Finset.mem_filter.mpr ⟨hvR, hall⟩) hvNT
    · exact hnone
  have hTne : T.Nonempty := by
    by_contra hTe
    have hTempty : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hTe
    have hcut : ∀ u ∈ M, ∀ v ∉ M, ¬ G.Adj u v := by
      intro u hu v hv hadj
      have hvR : v ∈ R := Finset.mem_compl.mpr hv
      rcases hmod v hv with hall | hnone
      · have : v ∈ T := Finset.mem_filter.mpr ⟨hvR, hall⟩
        simp [hTempty] at this
      · exact hnone u hu hadj.symm
    obtain ⟨u0, hu0⟩ := hMne
    obtain ⟨v0, hv0⟩ := hRne
    have hreach : G.Reachable u0 v0 := hconn u0 v0
    obtain ⟨p⟩ := hreach
    have hstay : ∀ {a b : Fin n} (q : G.Walk a b), a ∈ M → b ∈ M := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons x y z hxy _ ih =>
        intro hx
        by_cases hy : y ∈ M
        · exact ih hy
        · exact absurd hxy (hcut x hx y hy)
    exact Finset.mem_compl.mp hv0 (hstay p hu0)
  have hu_le : U.card + 1 ≤ r := by
    have hsum : T.card + U.card = r := by
      rw [← Finset.card_union_of_disjoint hTU_disj, hTU_union]
    have hTpos : 1 ≤ T.card := Finset.card_pos.mpr hTne
    omega
  -- Embeddings for M, R, U
  let eM : Fin m ≃ {x : Fin n // x ∈ M} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe M)).symm
  let eR : Fin r ≃ {x : Fin n // x ∈ R} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
  let eU : Fin U.card ≃ {x : Fin n // x ∈ U} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let fM : Fin m ↪ Fin n := ⟨fun i => (eM i).1, fun a b h => eM.injective (Subtype.ext h)⟩
  let fR : Fin r ↪ Fin n := ⟨fun i => (eR i).1, fun a b h => eR.injective (Subtype.ext h)⟩
  let fU : Fin U.card ↪ Fin n := ⟨fun i => (eU i).1, fun a b h => eU.injective (Subtype.ext h)⟩
  let G_M : SimpleGraph (Fin m) := G.comap fM
  let G_U : SimpleGraph (Fin U.card) := G.comap fU
  -- 4-cycle replacement graph on Fin (r + 4)
  let c4Adj : Fin 4 → Fin 4 → Prop :=
    fun a b => (a.val + 1) % 4 = b.val ∨ (b.val + 1) % 4 = a.val
  let G_C4_sum : SimpleGraph (Fin r ⊕ Fin 4) :=
    { Adj := fun x y => match x, y with
        | Sum.inl i, Sum.inl j => G.Adj (fR i) (fR j)
        | Sum.inl i, Sum.inr _ => fR i ∈ T
        | Sum.inr _, Sum.inl j => fR j ∈ T
        | Sum.inr a, Sum.inr b => c4Adj a b
      symm := ⟨by
        intro x y h
        cases x <;> cases y
        · exact h.symm
        · exact h
        · exact h
        · exact h.symm⟩
      loopless := ⟨by
        intro x
        cases x with
        | inl i => exact G.loopless.irrefl (fR i)
        | inr a =>
          simp only [c4Adj]
          omega⟩ }
  let G_C4 : SimpleGraph (Fin (r + 4)) := G_C4_sum.comap finSumFinEquiv.symm
  -- Families A and C (subsets of R)
  let FamA : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun DR =>
      DR ⊆ R ∧
      (DR ∩ T).Nonempty ∧
      (∀ x ∈ R, x ∈ DR ∨ ∃ y ∈ DR, G.Adj y x) ∧
      (∀ v ∈ DR,
        (∃ x ∈ R, x ∉ DR.erase v ∧ ∀ y ∈ DR.erase v, ¬ G.Adj y x) ∨
        (DR.erase v ∩ T = ∅))
  let FamC : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun DR =>
      DR ⊆ R ∧
      (DR ∩ T).Nonempty ∧
      (∀ x ∈ U, x ∈ DR ∨ ∃ y ∈ DR, G.Adj y x) ∧
      (∃ z ∈ T, z ∉ DR ∧ ∀ y ∈ DR, ¬ G.Adj y z) ∧
      (∀ v ∈ DR,
        (∃ x ∈ U, x ∉ DR.erase v ∧ ∀ y ∈ DR.erase v, ¬ G.Adj y x) ∨
        (DR.erase v ∩ T = ∅))
  refine ⟨r, m, U.card, FamA.card, count G_U, FamC.card, G_M, G_U, G_C4,
    rfl, hrm, hu_le, rfl, ?_, ?_⟩
  · -- Part 1: count G ≤ FamA.card + count G_U * count G_M + m * FamC.card
    let AllM : Finset (Finset (Fin n)) := Finset.univ.filter (Minimal G)
    let S1 := AllM.filter (fun D => Disjoint D M)
    let S2 := AllM.filter (fun D => ¬ Disjoint D M ∧ Disjoint D T)
    let S3 := AllM.filter (fun D => ¬ Disjoint D M ∧ ¬ Disjoint D T)
    have hpart : AllM = S1 ∪ (S2 ∪ S3) := by
      ext D
      simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter]
      tauto
    have hd1 : Disjoint S1 (S2 ∪ S3) := by
      rw [Finset.disjoint_left]
      intro D h1 h23
      simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter] at h1 h23
      rcases h23 with h2 | h3
      · exact h2.2.1 h1.2
      · exact h3.2.1 h1.2
    have hd2 : Disjoint S2 S3 := by
      rw [Finset.disjoint_left]
      intro D h2 h3
      simp only [S2, S3, Finset.mem_filter] at h2 h3
      exact h3.2.2 h2.2.2
    have hcount_eq : count G = S1.card + S2.card + S3.card := by
      change AllM.card = _
      rw [hpart, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, add_assoc]
    -- Bound 1: S1.card ≤ FamA.card
    have hS1 : S1.card ≤ FamA.card := by
      refine Finset.card_le_card ?_
      intro D hD
      rcases Finset.mem_filter.mp hD with ⟨hAll, hdisjM⟩
      rcases (Finset.mem_filter.mp hAll).2 with ⟨hdom, hmin⟩
      have hDR : D ⊆ R := by
        intro x hx
        exact Finset.mem_compl.mpr (Finset.disjoint_left.mp hdisjM hx)
      have hDT : (D ∩ T).Nonempty := by
        obtain ⟨u0, hu0⟩ := hMne
        rcases hdom u0 with hu0D | ⟨w, hwD, hwu0⟩
        · exact absurd hu0 (Finset.disjoint_left.mp hdisjM hu0D)
        · have hwR : w ∈ R := hDR hwD
          rcases hmod w (Finset.mem_compl.mp hwR) with hall | hnone
          · exact ⟨w, Finset.mem_inter.mpr ⟨hwD, Finset.mem_filter.mpr ⟨hwR, hall⟩⟩⟩
          · exact absurd hwu0 (hnone u0 hu0)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ D, hDR, hDT, ?_, ?_⟩
      · intro x _
        exact hdom x
      · intro v hv
        have hnd : ¬ Dominates G (D.erase v) := hmin v hv
        unfold Dominates at hnd
        push Not at hnd
        obtain ⟨x, hx1, hx2⟩ := hnd
        by_cases hxM : x ∈ M
        · right
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          rcases Finset.mem_inter.mp hw with ⟨hwD, hwT⟩
          exact hx2 w hwD (hT_adj w hwT x hxM)
        · left
          exact ⟨x, Finset.mem_compl.mpr hxM, hx1, hx2⟩
    -- Bound 2: S2.card ≤ count G_U * count G_M
    have hS2 : S2.card ≤ count G_U * count G_M := by
      unfold count
      rw [← Finset.card_product]
      refine Finset.card_le_card_of_injOn
        (fun D =>
          (Finset.univ.filter (fun i : Fin U.card => fU i ∈ D),
           Finset.univ.filter (fun j : Fin m => fM j ∈ D)))
        ?_ ?_
      · intro D hD
        rcases Finset.mem_filter.mp hD with ⟨hAll, hndM, hdisjT⟩
        rcases (Finset.mem_filter.mp hAll).2 with ⟨hdom, hmin⟩
        have hDMne : (D ∩ M).Nonempty := Finset.not_disjoint_iff.mp hndM |> fun ⟨u, huD, huM⟩ =>
          ⟨u, Finset.mem_inter.mpr ⟨huD, huM⟩⟩
        have hDsub : D ⊆ U ∪ M := by
          intro x hx
          by_cases hxM : x ∈ M
          · exact Finset.mem_union_right _ hxM
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hxM, Finset.disjoint_left.mp hdisjT hx⟩)
        let DU := Finset.univ.filter (fun i : Fin U.card => fU i ∈ D)
        let DM := Finset.univ.filter (fun j : Fin m => fM j ∈ D)
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        · -- Minimal G_U DU
          have hdomU : Dominates G_U DU := by
            intro i
            rcases hdom (fU i) with hmem | ⟨w, hwD, hadj⟩
            · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
            · rcases Finset.mem_union.mp (hDsub hwD) with hwU | hwM
              · right
                let i' := eU.symm ⟨w, hwU⟩
                have hwi' : fU i' = w := congrArg Subtype.val (eU.apply_symm_apply ⟨w, hwU⟩)
                refine ⟨i', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi'.symm ▸ hwD⟩, ?_⟩
                change G.Adj (fU i') (fU i)
                rwa [hwi']
              · exact absurd hadj.symm (hU_nadj (fU i) (eU i).2 w hwM)
          refine ⟨hdomU, ?_⟩
          intro i hi hdomU'
          have hfiD : fU i ∈ D := (Finset.mem_filter.mp hi).2
          apply hmin (fU i) hfiD
          intro v
          have hfiNM : fU i ∉ M := Finset.mem_compl.mp (Finset.mem_sdiff.mp (eU i).2).1
          by_cases hvM : v ∈ M
          · rcases hdom v with hvD | ⟨w, hwD, hadj⟩
            · left
              exact Finset.mem_erase.mpr ⟨fun h => hfiNM (h ▸ hvM), hvD⟩
            · rcases Finset.mem_union.mp (hDsub hwD) with hwU | hwM
              · exact absurd hadj (hU_nadj w hwU v hvM)
              · right
                refine ⟨w, Finset.mem_erase.mpr ⟨fun h => hfiNM (h ▸ hwM), hwD⟩, hadj⟩
          · have hvR : v ∈ R := Finset.mem_compl.mpr hvM
            by_cases hvT : v ∈ T
            · obtain ⟨u0, hu0⟩ := hDMne
              rcases Finset.mem_inter.mp hu0 with ⟨hu0D, hu0M⟩
              right
              refine ⟨u0, Finset.mem_erase.mpr ⟨fun h => hfiNM (h ▸ hu0M), hu0D⟩,
                (hT_adj v hvT u0 hu0M).symm⟩
            · have hvU : v ∈ U := Finset.mem_sdiff.mpr ⟨hvR, hvT⟩
              let k := eU.symm ⟨v, hvU⟩
              have hvk : fU k = v := congrArg Subtype.val (eU.apply_symm_apply ⟨v, hvU⟩)
              rcases hdomU' k with hk | ⟨k', hk', hadj⟩
              · left
                rcases Finset.mem_erase.mp hk with ⟨hkne, hkDU⟩
                exact Finset.mem_erase.mpr ⟨fun h => hkne (fU.injective (hvk.trans h)),
                  hvk ▸ (Finset.mem_filter.mp hkDU).2⟩
              · right
                rcases Finset.mem_erase.mp hk' with ⟨hkne, hkDU⟩
                exact ⟨fU k', Finset.mem_erase.mpr ⟨fun h => hkne (fU.injective h),
                  (Finset.mem_filter.mp hkDU).2⟩, hvk ▸ hadj⟩
        · -- Minimal G_M DM
          have hdomM : Dominates G_M DM := by
            intro j
            rcases hdom (fM j) with hmem | ⟨w, hwD, hadj⟩
            · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
            · rcases Finset.mem_union.mp (hDsub hwD) with hwU | hwM
              · exact absurd hadj (hU_nadj w hwU (fM j) (eM j).2)
              · right
                let j' := eM.symm ⟨w, hwM⟩
                have hwj' : fM j' = w := congrArg Subtype.val (eM.apply_symm_apply ⟨w, hwM⟩)
                refine ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwj'.symm ▸ hwD⟩, ?_⟩
                change G.Adj (fM j') (fM j)
                rwa [hwj']
          refine ⟨hdomM, ?_⟩
          intro j hj hdomM'
          have hfjD : fM j ∈ D := (Finset.mem_filter.mp hj).2
          apply hmin (fM j) hfjD
          intro v
          by_cases hvM : v ∈ M
          · let k := eM.symm ⟨v, hvM⟩
            have hvk : fM k = v := congrArg Subtype.val (eM.apply_symm_apply ⟨v, hvM⟩)
            rcases hdomM' k with hk | ⟨k', hk', hadj⟩
            · left
              rcases Finset.mem_erase.mp hk with ⟨hkne, hkDM⟩
              exact Finset.mem_erase.mpr ⟨fun h => hkne (fM.injective (hvk.trans h)),
                hvk ▸ (Finset.mem_filter.mp hkDM).2⟩
            · right
              rcases Finset.mem_erase.mp hk' with ⟨hkne, hkDM⟩
              exact ⟨fM k', Finset.mem_erase.mpr ⟨fun h => hkne (fM.injective h),
                (Finset.mem_filter.mp hkDM).2⟩, hvk ▸ hadj⟩
          · have hvR : v ∈ R := Finset.mem_compl.mpr hvM
            by_cases hvT : v ∈ T
            · -- DM.erase j dominates nonempty M, so DM.erase j is nonempty!
              obtain ⟨u0, hu0M⟩ := hMne
              let k0 := eM.symm ⟨u0, hu0M⟩
              have hex : ∃ j' ∈ DM.erase j, True := by
                rcases hdomM' k0 with hk | ⟨k', hk', _⟩
                · exact ⟨k0, hk, trivial⟩
                · exact ⟨k', hk', trivial⟩
              obtain ⟨j', hj', _⟩ := hex
              rcases Finset.mem_erase.mp hj' with ⟨hj'ne, hj'DM⟩
              right
              exact ⟨fM j', Finset.mem_erase.mpr ⟨fun h => hj'ne (fM.injective h),
                (Finset.mem_filter.mp hj'DM).2⟩, (hT_adj v hvT (fM j') (eM j').2).symm⟩
            · have hvU : v ∈ U := Finset.mem_sdiff.mpr ⟨hvR, hvT⟩
              rcases hdom v with hvD | ⟨w, hwD, hadj⟩
              · left
                exact Finset.mem_erase.mpr ⟨fun h => hvM (h ▸ (eM j).2), hvD⟩
              · rcases Finset.mem_union.mp (hDsub hwD) with hwU | hwM
                · right
                  exact ⟨w, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_compl.mp (Finset.mem_sdiff.mp hwU).1) (h ▸ (eM j).2), hwD⟩, hadj⟩
                · exact absurd hadj.symm (hU_nadj v hvU w hwM)
      · -- Injectivity on S2
        intro D hD D' hD' heq
        dsimp only at heq
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        have hDsub : D ⊆ U ∪ M := by
          intro x hx
          by_cases hxM : x ∈ M
          · exact Finset.mem_union_right _ hxM
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hxM,
              Finset.disjoint_left.mp (Finset.mem_filter.mp hD).2.2 hx⟩)
        have hD'sub : D' ⊆ U ∪ M := by
          intro x hx
          by_cases hxM : x ∈ M
          · exact Finset.mem_union_right _ hxM
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hxM,
              Finset.disjoint_left.mp (Finset.mem_filter.mp hD').2.2 hx⟩)
        ext x
        by_cases hxM : x ∈ M
        · let j := eM.symm ⟨x, hxM⟩
          have hxj : fM j = x := congrArg Subtype.val (eM.apply_symm_apply ⟨x, hxM⟩)
          have hmem : j ∈ Finset.univ.filter (fun k => fM k ∈ D) ↔
              j ∈ Finset.univ.filter (fun k => fM k ∈ D') := by rw [h2]
          simpa [hxj] using hmem
        · by_cases hxU : x ∈ U
          · let i := eU.symm ⟨x, hxU⟩
            have hxi : fU i = x := congrArg Subtype.val (eU.apply_symm_apply ⟨x, hxU⟩)
            have hmem : i ∈ Finset.univ.filter (fun k => fU k ∈ D) ↔
                i ∈ Finset.univ.filter (fun k => fU k ∈ D') := by rw [h1]
            simpa [hxi] using hmem
          · constructor
            · intro hx; exact absurd (hDsub hx) (by simp [hxU, hxM])
            · intro hx; exact absurd (hD'sub hx) (by simp [hxU, hxM])
    -- Bound 3: S3.card ≤ m * FamC.card
    have hS3_unique : ∀ D ∈ S3, ∃ u ∈ M, D ∩ M = {u} ∧ D ∩ R ∈ FamC := by
      intro D hD
      rcases Finset.mem_filter.mp hD with ⟨hAll, hndM, hndT⟩
      rcases (Finset.mem_filter.mp hAll).2 with ⟨hdom, hmin⟩
      obtain ⟨u, huD, huM⟩ := Finset.not_disjoint_iff.mp hndM
      obtain ⟨w0, hw0D, hw0T⟩ := Finset.not_disjoint_iff.mp hndT
      have huniq : ∀ u' ∈ D ∩ M, u' = u := by
        intro u' hu'
        rcases Finset.mem_inter.mp hu' with ⟨hu'D, hu'M⟩
        by_contra hne
        apply hmin u' hu'D
        intro v
        by_cases hvM : v ∈ M
        · right
          refine ⟨w0, Finset.mem_erase.mpr ⟨?_, hw0D⟩, hT_adj w0 hw0T v hvM⟩
          intro heq
          exact (Finset.mem_compl.mp (Finset.filter_subset _ R hw0T)) (heq ▸ hu'M)
        · have hvR : v ∈ R := Finset.mem_compl.mpr hvM
          by_cases hvT : v ∈ T
          · right
            refine ⟨u, Finset.mem_erase.mpr ⟨Ne.symm hne, huD⟩, (hT_adj v hvT u huM).symm⟩
          · have hvU : v ∈ U := Finset.mem_sdiff.mpr ⟨hvR, hvT⟩
            rcases hdom v with hvD | ⟨y, hyD, hadj⟩
            · left
              exact Finset.mem_erase.mpr ⟨fun h => hvM (h ▸ hu'M), hvD⟩
            · by_cases hyM : y ∈ M
              · exact absurd hadj.symm (hU_nadj v hvU y hyM)
              · right
                exact ⟨y, Finset.mem_erase.mpr ⟨fun h => hyM (h ▸ hu'M), hyD⟩, hadj⟩
      have hDM_eq : D ∩ M = {u} := by
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · exact huniq x
        · rintro rfl; exact Finset.mem_inter.mpr ⟨huD, huM⟩
      have hDR_eq : D.erase u = D ∩ R := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_inter, R, Finset.mem_compl]
        constructor
        · rintro ⟨hne, hxD⟩
          refine ⟨hxD, fun hxM => hne ?_⟩
          exact huniq x (Finset.mem_inter.mpr ⟨hxD, hxM⟩)
        · rintro ⟨hxD, hxNM⟩
          exact ⟨fun h => hxNM (h ▸ huM), hxD⟩
      refine ⟨u, huM, hDM_eq, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.inter_subset_right, ?_, ?_, ?_, ?_⟩
      · exact ⟨w0, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hw0D, Finset.filter_subset _ R hw0T⟩, hw0T⟩⟩
      · intro x hxU
        rcases hdom x with hxD | ⟨y, hyD, hadj⟩
        · left; exact Finset.mem_inter.mpr ⟨hxD, (Finset.mem_sdiff.mp hxU).1⟩
        · by_cases hyM : y ∈ M
          · exact absurd hadj.symm (hU_nadj x hxU y hyM)
          · right; exact ⟨y, Finset.mem_inter.mpr ⟨hyD, Finset.mem_compl.mpr hyM⟩, hadj⟩
      · have hnd : ¬ Dominates G (D.erase u) := hmin u huD
        rw [hDR_eq] at hnd
        unfold Dominates at hnd
        push Not at hnd
        obtain ⟨z, hz1, hz2⟩ := hnd
        by_cases hzM : z ∈ M
        · exact absurd (hT_adj w0 hw0T z hzM)
            (hz2 w0 (Finset.mem_inter.mpr ⟨hw0D, Finset.filter_subset _ R hw0T⟩))
        · have hzR : z ∈ R := Finset.mem_compl.mpr hzM
          by_cases hzT : z ∈ T
          · exact ⟨z, hzT, hz1, hz2⟩
          · have hzU : z ∈ U := Finset.mem_sdiff.mpr ⟨hzR, hzT⟩
            rcases hdom z with hzD | ⟨y, hyD, hadj⟩
            · exact absurd (Finset.mem_inter.mpr ⟨hzD, hzR⟩) hz1
            · by_cases hyM : y ∈ M
              · exact absurd hadj.symm (hU_nadj z hzU y hyM)
              · exact absurd hadj (hz2 y (Finset.mem_inter.mpr ⟨hyD, Finset.mem_compl.mpr hyM⟩))
      · intro v hv
        rcases Finset.mem_inter.mp hv with ⟨hvD, hvR⟩
        have hnd : ¬ Dominates G (D.erase v) := hmin v hvD
        unfold Dominates at hnd
        push Not at hnd
        obtain ⟨x, hx1, hx2⟩ := hnd
        by_cases hxM : x ∈ M
        · right
          rw [Finset.eq_empty_iff_forall_notMem]
          intro y hy
          rcases Finset.mem_inter.mp hy with ⟨hyE, hyT⟩
          rcases Finset.mem_erase.mp hyE with ⟨hyne, hyDR⟩
          exact hx2 y (Finset.mem_erase.mpr ⟨hyne, (Finset.mem_inter.mp hyDR).1⟩) (hT_adj y hyT x hxM)
        · have hxR : x ∈ R := Finset.mem_compl.mpr hxM
          by_cases hxT : x ∈ T
          · have hu_in : u ∈ D.erase v := Finset.mem_erase.mpr ⟨fun h => (Finset.mem_compl.mp hvR) (h ▸ huM), huD⟩
            exact absurd (hT_adj x hxT u huM).symm (hx2 u hu_in)
          · left
            refine ⟨x, Finset.mem_sdiff.mpr ⟨hxR, hxT⟩, ?_, ?_⟩
            · intro hmem
              rcases Finset.mem_erase.mp hmem with ⟨hne, hDR⟩
              exact hx1 (Finset.mem_erase.mpr ⟨hne, (Finset.mem_inter.mp hDR).1⟩)
            · intro y hy
              rcases Finset.mem_erase.mp hy with ⟨hne, hDR⟩
              exact hx2 y (Finset.mem_erase.mpr ⟨hne, (Finset.mem_inter.mp hDR).1⟩)
    have hS3 : S3.card ≤ m * FamC.card := by
      have hm_eq : m * FamC.card = (M ×ˢ FamC).card := by
        rw [Finset.card_product]
      rw [hm_eq]
      obtain ⟨u_def, _⟩ := hMne
      refine Finset.card_le_card_of_injOn
        (fun D => (if h : D ∈ S3 then (hS3_unique D h).choose else u_def, D ∩ R))
        ?_ ?_
      · intro D hD
        have hD' : D ∈ S3 := Finset.mem_coe.mp hD
        dsimp only
        rw [dif_pos hD']
        have hspec := (hS3_unique D hD').choose_spec
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hspec.1, hspec.2.2⟩)
      · intro D hD D' hD' heq
        have hDm : D ∈ S3 := Finset.mem_coe.mp hD
        have hD'm : D' ∈ S3 := Finset.mem_coe.mp hD'
        dsimp only at heq
        rw [dif_pos hDm, dif_pos hD'm] at heq
        rcases Prod.mk.inj heq with ⟨hu_eq, hR_eq⟩
        have hM_eq : D ∩ M = D' ∩ M := by
          rw [(hS3_unique D hDm).choose_spec.2.1, (hS3_unique D' hD'm).choose_spec.2.1, hu_eq]
        ext x
        by_cases hxM : x ∈ M
        · have : x ∈ D ∩ M ↔ x ∈ D' ∩ M := by rw [hM_eq]
          simpa [hxM] using this
        · have hxR : x ∈ R := Finset.mem_compl.mpr hxM
          have : x ∈ D ∩ R ↔ x ∈ D' ∩ R := by rw [hR_eq]
          simpa [hxR] using this
    omega
  · -- Part 2: FamA.card + 6 * count G_U + 4 * FamC.card ≤ count G_C4
    let inR : Fin r ↪ Fin (r + 4) :=
      ⟨fun i => finSumFinEquiv (Sum.inl i), fun _ _ h => Sum.inl.inj (finSumFinEquiv.injective h)⟩
    let inC : Fin 4 ↪ Fin (r + 4) :=
      ⟨fun a => finSumFinEquiv (Sum.inr a), fun _ _ h => Sum.inr.inj (finSumFinEquiv.injective h)⟩
    have hinRC_ne : ∀ i a, inR i ≠ inC a := fun i a h => by
      cases finSumFinEquiv.injective h
    have hadj_RR : ∀ i j, G_C4.Adj (inR i) (inR j) ↔ G.Adj (fR i) (fR j) := by
      intro i j
      change G_C4_sum.Adj (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)))
        (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j))) ↔ _
      simp [G_C4_sum]
    have hadj_RC : ∀ i a, G_C4.Adj (inR i) (inC a) ↔ fR i ∈ T := by
      intro i a
      change G_C4_sum.Adj (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)))
        (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr a))) ↔ _
      simp [G_C4_sum]
    have hadj_CR : ∀ a i, G_C4.Adj (inC a) (inR i) ↔ fR i ∈ T := by
      intro a i
      rw [SimpleGraph.adj_comm, hadj_RC]
    have hadj_CC : ∀ a b, G_C4.Adj (inC a) (inC b) ↔ c4Adj a b := by
      intro a b
      change G_C4_sum.Adj (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr a)))
        (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr b))) ↔ _
      simp [G_C4_sum]
    let liftR : Finset (Fin n) → Finset (Fin (r + 4)) :=
      fun DR => (Finset.univ.filter (fun i : Fin r => fR i ∈ DR)).map inR
    have hmem_liftR_inR : ∀ DR i, inR i ∈ liftR DR ↔ fR i ∈ DR := by
      intro DR i
      simp only [liftR, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i', hi', heq⟩; exact inR.injective heq ▸ hi'
      · intro hi; exact ⟨i, hi, rfl⟩
    have hmem_liftR_inC : ∀ DR a, inC a ∉ liftR DR := by
      intro DR a h
      rcases Finset.mem_map.mp h with ⟨i, _, heq⟩
      exact hinRC_ne i a heq
    have hliftR_erase : ∀ DR i, (liftR DR).erase (inR i) = liftR (DR.erase (fR i)) := by
      intro DR i
      ext v
      obtain ⟨j | a, rfl⟩ := finSumFinEquiv.surjective v
      · change inR j ∈ (liftR DR).erase (inR i) ↔ inR j ∈ liftR (DR.erase (fR i))
        simp only [Finset.mem_erase, hmem_liftR_inR]
        constructor
        · rintro ⟨hne, hj⟩; exact ⟨fun h => hne (by rw [fR.injective h]), hj⟩
        · rintro ⟨hne, hj⟩; exact ⟨fun h => hne (by rw [inR.injective h]), hj⟩
      · change inC a ∈ (liftR DR).erase (inR i) ↔ inC a ∈ liftR (DR.erase (fR i))
        simp [hmem_liftR_inC]
    have hliftR_inj : ∀ DR1 DR2, DR1 ⊆ R → DR2 ⊆ R → liftR DR1 = liftR DR2 → DR1 = DR2 := by
      intro DR1 DR2 h1 h2 heq
      ext x
      by_cases hxR : x ∈ R
      · let i := eR.symm ⟨x, hxR⟩
        have hxi : fR i = x := congrArg Subtype.val (eR.apply_symm_apply ⟨x, hxR⟩)
        have : inR i ∈ liftR DR1 ↔ inR i ∈ liftR DR2 := by rw [heq]
        rwa [hmem_liftR_inR, hmem_liftR_inR, hxi] at this
      · constructor
        · intro hx; exact absurd (h1 hx) hxR
        · intro hx; exact absurd (h2 hx) hxR
    -- Six explicit minimal dominating pairs of C_4
    let C4_pairs : Finset (Finset (Fin 4)) :=
      {{0, 1}, {1, 2}, {2, 3}, {3, 0}, {0, 2}, {1, 3}}
    have hC4_card : C4_pairs.card = 6 := by decide
    have hC4_ne : ∀ P ∈ C4_pairs, P.Nonempty := by decide
    have hC4_dom : ∀ P ∈ C4_pairs, ∀ a : Fin 4, a ∈ P ∨ ∃ b ∈ P, c4Adj b a := by decide
    have hC4_min : ∀ P ∈ C4_pairs, ∀ b ∈ P,
        ∃ a : Fin 4, a ∉ P.erase b ∧ ∀ c ∈ P.erase b, ¬ c4Adj c a := by decide
    have hC4_nonuniv : ∀ a : Fin 4, ∃ b : Fin 4, b ≠ a ∧ ¬ c4Adj a b := by decide
    -- Embedding of U into R
    let jU : Fin U.card ↪ Fin r :=
      ⟨fun k => eR.symm ⟨fU k, (Finset.mem_sdiff.mp (eU k).2).1⟩,
       fun a b h => fU.injective (congrArg (Subtype.val : {x : Fin n // x ∈ R} → Fin n) (eR.symm.injective h))⟩
    have hfRjU : ∀ k, fR (jU k) = fU k := fun k =>
      congrArg Subtype.val (eR.apply_symm_apply ⟨fU k, (Finset.mem_sdiff.mp (eU k).2).1⟩)
    -- Three maps into Finset (Fin (r + 4))
    let img1 : Finset (Finset (Fin (r + 4))) := FamA.image liftR
    let img2 : Finset (Finset (Fin (r + 4))) :=
      ((Finset.univ.filter (Minimal G_U)) ×ˢ C4_pairs).image
        (fun p => (p.1.map jU).map inR ∪ p.2.map inC)
    let img3 : Finset (Finset (Fin (r + 4))) :=
      ((Finset.univ : Finset (Fin 4)) ×ˢ FamC).image
        (fun p => liftR p.2 ∪ {inC p.1})
    -- Image 1 lands in Minimal G_C4 and has card = FamA.card
    have himg1_sub : img1 ⊆ Finset.univ.filter (Minimal G_C4) := by
      intro S hS
      rcases Finset.mem_image.mp hS with ⟨DR, hDR, rfl⟩
      rcases Finset.mem_filter.mp hDR with ⟨_, hsubR, hDT, hdomR, hminR⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro v
        obtain ⟨i | a, rfl⟩ := finSumFinEquiv.surjective v
        · change inR i ∈ liftR DR ∨ _
          rcases hdomR (fR i) (eR i).2 with hi | ⟨y, hyDR, hadj⟩
          · left; exact (hmem_liftR_inR DR i).mpr hi
          · right
            let j := eR.symm ⟨y, hsubR hyDR⟩
            have hyj : fR j = y := congrArg Subtype.val (eR.apply_symm_apply ⟨y, hsubR hyDR⟩)
            exact ⟨inR j, (hmem_liftR_inR DR j).mpr (hyj.symm ▸ hyDR), (hadj_RR j i).mpr (hyj.symm ▸ hadj)⟩
        · obtain ⟨w, hw⟩ := hDT
          rcases Finset.mem_inter.mp hw with ⟨hwDR, hwT⟩
          let j := eR.symm ⟨w, hsubR hwDR⟩
          have hwj : fR j = w := congrArg Subtype.val (eR.apply_symm_apply ⟨w, hsubR hwDR⟩)
          right
          exact ⟨inR j, (hmem_liftR_inR DR j).mpr (hwj.symm ▸ hwDR), (hadj_RC j a).mpr (hwj.symm ▸ hwT)⟩
      · intro v hv hdom'
        obtain ⟨i | a, rfl⟩ := finSumFinEquiv.surjective v
        · change inR i ∈ liftR DR at hv
          have hiDR : fR i ∈ DR := (hmem_liftR_inR DR i).mp hv
          change Dominates G_C4 ((liftR DR).erase (inR i)) at hdom'
          rw [hliftR_erase] at hdom'
          rcases hminR (fR i) hiDR with ⟨x, hxR, hx1, hx2⟩ | hemp
          · let j := eR.symm ⟨x, hxR⟩
            have hxj : fR j = x := congrArg Subtype.val (eR.apply_symm_apply ⟨x, hxR⟩)
            rcases hdom' (inR j) with hmem | ⟨u, hu, hadj⟩
            · exact hx1 (hxj ▸ (hmem_liftR_inR _ j).mp hmem)
            · obtain ⟨k | b, rfl⟩ := finSumFinEquiv.surjective u
              · exact hx2 (fR k) ((hmem_liftR_inR _ k).mp hu) (hxj ▸ (hadj_RR k j).mp hadj)
              · exact hmem_liftR_inC _ b hu
          · rcases hdom' (inC 0) with hmem | ⟨u, hu, hadj⟩
            · exact hmem_liftR_inC _ 0 hmem
            · obtain ⟨k | b, rfl⟩ := finSumFinEquiv.surjective u
              · have hkE : fR k ∈ DR.erase (fR i) := (hmem_liftR_inR _ k).mp hu
                have hkT : fR k ∈ T := (hadj_RC k 0).mp hadj
                have : fR k ∈ DR.erase (fR i) ∩ T := Finset.mem_inter.mpr ⟨hkE, hkT⟩
                simp [hemp] at this
              · exact hmem_liftR_inC _ b hu
        · exact hmem_liftR_inC DR a hv
    have himg1_card : img1.card = FamA.card := by
      refine Finset.card_image_of_injOn ?_
      intro DR1 h1 DR2 h2 heq
      exact hliftR_inj DR1 DR2 (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1 heq
    -- Image 2 lands in Minimal G_C4 and has card = 6 * count G_U
    have himg2_sub : img2 ⊆ Finset.univ.filter (Minimal G_C4) := by
      intro S hS
      rcases Finset.mem_image.mp hS with ⟨⟨DU, P⟩, hmem, rfl⟩
      rcases Finset.mem_product.mp hmem with ⟨hDU, hP⟩
      rcases (Finset.mem_filter.mp hDU).2 with ⟨hdomU, hminU⟩
      let S2 := (DU.map jU).map inR ∪ P.map inC
      have hS2_inR : ∀ i, inR i ∈ S2 ↔ ∃ k ∈ DU, jU k = i := by
        intro i
        simp only [S2, Finset.mem_union, Finset.mem_map]
        constructor
        · rintro (⟨i', ⟨k, hk, rfl⟩, heq⟩ | ⟨b, _, heq⟩)
          · exact ⟨k, hk, inR.injective heq⟩
          · exact absurd heq.symm (hinRC_ne i b)
        · rintro ⟨k, hk, rfl⟩
          exact Or.inl ⟨jU k, ⟨k, hk, rfl⟩, rfl⟩
      have hS2_inC : ∀ a, inC a ∈ S2 ↔ a ∈ P := by
        intro a
        simp only [S2, Finset.mem_union, Finset.mem_map]
        constructor
        · rintro (⟨i', _, heq⟩ | ⟨b, hb, heq⟩)
          · exact absurd heq (hinRC_ne i' a)
          · exact inC.injective heq ▸ hb
        · intro ha
          exact Or.inr ⟨a, ha, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · -- Dominates G_C4 S2
        intro v
        obtain ⟨i | a, rfl⟩ := finSumFinEquiv.surjective v
        · by_cases hiT : fR i ∈ T
          · obtain ⟨b, hb⟩ := hC4_ne P hP
            right
            exact ⟨inC b, (hS2_inC b).mpr hb, (hadj_CR b i).mpr hiT⟩
          · have hiU : fR i ∈ U := Finset.mem_sdiff.mpr ⟨(eR i).2, hiT⟩
            let k := eU.symm ⟨fR i, hiU⟩
            have hki : jU k = i := by
              apply fR.injective
              rw [hfRjU]
              exact congrArg Subtype.val (eU.apply_symm_apply ⟨fR i, hiU⟩)
            rcases hdomU k with hk | ⟨k', hk', hadj⟩
            · left; exact (hS2_inR i).mpr ⟨k, hk, hki⟩
            · right
              refine ⟨inR (jU k'), (hS2_inR _).mpr ⟨k', hk', rfl⟩, (hadj_RR _ i).mpr ?_⟩
              rw [hfRjU, ← hki, hfRjU]
              exact hadj
        · rcases hC4_dom P hP a with ha | ⟨b, hb, hadj⟩
          · left; exact (hS2_inC a).mpr ha
          · right; exact ⟨inC b, (hS2_inC b).mpr hb, (hadj_CC b a).mpr hadj⟩
      · -- Minimality of S2
        intro v hv hdom'
        obtain ⟨i | a, rfl⟩ := finSumFinEquiv.surjective v
        · obtain ⟨k, hkDU, rfl⟩ := (hS2_inR i).mp hv
          apply hminU k hkDU
          intro k0
          rcases hdom' (inR (jU k0)) with hmem | ⟨u, hu, hadj⟩
          · rcases Finset.mem_erase.mp hmem with ⟨hne, hS2m⟩
            obtain ⟨k1, hk1, heq⟩ := (hS2_inR _).mp hS2m
            have hk10 : k1 = k0 := jU.injective heq
            left
            exact Finset.mem_erase.mpr ⟨fun h => hne (congrArg (fun x => inR (jU x)) h), hk10 ▸ hk1⟩
          · rcases Finset.mem_erase.mp hu with ⟨hne, hS2m⟩
            obtain ⟨j | b, rfl⟩ := finSumFinEquiv.surjective u
            · obtain ⟨k1, hk1, rfl⟩ := (hS2_inR j).mp hS2m
              right
              refine ⟨k1, Finset.mem_erase.mpr ⟨fun h => hne (congrArg (fun x => inR (jU x)) h), hk1⟩, ?_⟩
              have hadj' := (hadj_RR (jU k1) (jU k0)).mp hadj
              rwa [hfRjU, hfRjU] at hadj'
            · have hT : fR (jU k0) ∈ T := (hadj_CR b (jU k0)).mp hadj
              rw [hfRjU] at hT
              exact False.elim ((Finset.mem_sdiff.mp (eU k0).2).2 hT)
        · have haP : a ∈ P := (hS2_inC a).mp hv
          obtain ⟨c, hc1, hc2⟩ := hC4_min P hP a haP
          rcases hdom' (inC c) with hmem | ⟨u, hu, hadj⟩
          · rcases Finset.mem_erase.mp hmem with ⟨hne, hS2m⟩
            exact hc1 (Finset.mem_erase.mpr ⟨fun h => hne (congrArg inC h), (hS2_inC c).mp hS2m⟩)
          · rcases Finset.mem_erase.mp hu with ⟨hne, hS2m⟩
            obtain ⟨j | b, rfl⟩ := finSumFinEquiv.surjective u
            · obtain ⟨k1, _, rfl⟩ := (hS2_inR j).mp hS2m
              have hT : fR (jU k1) ∈ T := (hadj_RC (jU k1) c).mp hadj
              rw [hfRjU] at hT
              exact (Finset.mem_sdiff.mp (eU k1).2).2 hT
            · exact hc2 b (Finset.mem_erase.mpr ⟨fun h => hne (congrArg inC h), (hS2_inC b).mp hS2m⟩)
                ((hadj_CC b c).mp hadj)
    have himg2_card : img2.card = 6 * count G_U := by
      have hinj : Set.InjOn (fun p : Finset (Fin U.card) × Finset (Fin 4) =>
          (p.1.map jU).map inR ∪ p.2.map inC)
          ↑((Finset.univ.filter (Minimal G_U)) ×ˢ C4_pairs) := by
        rintro ⟨D1, P1⟩ _ ⟨D2, P2⟩ _ heq
        dsimp only at heq
        have hD : D1 = D2 := by
          ext k
          have hmem : inR (jU k) ∈ (D1.map jU).map inR ∪ P1.map inC ↔
              inR (jU k) ∈ (D2.map jU).map inR ∪ P2.map inC := by rw [heq]
          simp only [Finset.mem_union, Finset.mem_map] at hmem
          constructor
          · intro hk
            rcases hmem.mp (Or.inl ⟨jU k, ⟨k, hk, rfl⟩, rfl⟩) with ⟨_, ⟨k', hk', h1⟩, h2⟩ | ⟨b, _, hb⟩
            · exact jU.injective (inR.injective h2 ▸ h1) ▸ hk'
            · exact absurd hb.symm (hinRC_ne (jU k) b)
          · intro hk
            rcases hmem.mpr (Or.inl ⟨jU k, ⟨k, hk, rfl⟩, rfl⟩) with ⟨_, ⟨k', hk', h1⟩, h2⟩ | ⟨b, _, hb⟩
            · exact jU.injective (inR.injective h2 ▸ h1) ▸ hk'
            · exact absurd hb.symm (hinRC_ne (jU k) b)
        have hP : P1 = P2 := by
          ext a
          have hmem : inC a ∈ (D1.map jU).map inR ∪ P1.map inC ↔
              inC a ∈ (D2.map jU).map inR ∪ P2.map inC := by rw [heq]
          simp only [Finset.mem_union, Finset.mem_map] at hmem
          constructor
          · intro ha
            rcases hmem.mp (Or.inr ⟨a, ha, rfl⟩) with ⟨i, _, hi⟩ | ⟨b, hb, he⟩
            · exact absurd hi (hinRC_ne i a)
            · exact inC.injective he ▸ hb
          · intro ha
            rcases hmem.mpr (Or.inr ⟨a, ha, rfl⟩) with ⟨i, _, hi⟩ | ⟨b, hb, he⟩
            · exact absurd hi (hinRC_ne i a)
            · exact inC.injective he ▸ hb
        exact Prod.ext hD hP
      rw [Finset.card_image_of_injOn hinj, Finset.card_product, hC4_card, mul_comm]
      rfl
    -- Image 3 lands in Minimal G_C4 and has card = 4 * FamC.card
    have himg3_sub : img3 ⊆ Finset.univ.filter (Minimal G_C4) := by
      intro S hS
      rcases Finset.mem_image.mp hS with ⟨⟨a, DR⟩, hmem, rfl⟩
      rcases Finset.mem_product.mp hmem with ⟨_, hDR⟩
      rcases Finset.mem_filter.mp hDR with ⟨_, hsubR, hDT, hdomU, hmissT, hminU⟩
      let S3 := liftR DR ∪ {inC a}
      have hS3_inR : ∀ i, inR i ∈ S3 ↔ fR i ∈ DR := by
        intro i
        simp only [S3, Finset.mem_union, hmem_liftR_inR, Finset.mem_singleton,
          hinRC_ne i a, or_false]
      have hS3_inC : ∀ b, inC b ∈ S3 ↔ b = a := by
        intro b
        simp only [S3, Finset.mem_union, hmem_liftR_inC, false_or, Finset.mem_singleton]
        exact ⟨fun h => inC.injective h, fun h => by rw [h]⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · -- Dominates G_C4 S3
        intro v
        obtain ⟨i | b, rfl⟩ := finSumFinEquiv.surjective v
        · by_cases hiT : fR i ∈ T
          · right
            exact ⟨inC a, (hS3_inC a).mpr rfl, (hadj_CR a i).mpr hiT⟩
          · have hiU : fR i ∈ U := Finset.mem_sdiff.mpr ⟨(eR i).2, hiT⟩
            rcases hdomU (fR i) hiU with hiDR | ⟨y, hyDR, hadj⟩
            · left; exact (hS3_inR i).mpr hiDR
            · right
              let j := eR.symm ⟨y, hsubR hyDR⟩
              have hyj : fR j = y := congrArg Subtype.val (eR.apply_symm_apply ⟨y, hsubR hyDR⟩)
              exact ⟨inR j, (hS3_inR j).mpr (hyj.symm ▸ hyDR), (hadj_RR j i).mpr (hyj.symm ▸ hadj)⟩
        · obtain ⟨w, hw⟩ := hDT
          rcases Finset.mem_inter.mp hw with ⟨hwDR, hwT⟩
          let j := eR.symm ⟨w, hsubR hwDR⟩
          have hwj : fR j = w := congrArg Subtype.val (eR.apply_symm_apply ⟨w, hsubR hwDR⟩)
          right
          exact ⟨inR j, (hS3_inR j).mpr (hwj.symm ▸ hwDR), (hadj_RC j b).mpr (hwj.symm ▸ hwT)⟩
      · -- Minimality of S3
        intro v hv hdom'
        obtain ⟨i | b, rfl⟩ := finSumFinEquiv.surjective v
        · have hiDR : fR i ∈ DR := (hS3_inR i).mp hv
          rcases hminU (fR i) hiDR with ⟨x, hxU, hx1, hx2⟩ | hemp
          · let j := eR.symm ⟨x, (Finset.mem_sdiff.mp hxU).1⟩
            have hxj : fR j = x := congrArg Subtype.val (eR.apply_symm_apply ⟨x, (Finset.mem_sdiff.mp hxU).1⟩)
            rcases hdom' (inR j) with hmem | ⟨u, hu, hadj⟩
            · rcases Finset.mem_erase.mp hmem with ⟨hne, hS3m⟩
              exact hx1 (Finset.mem_erase.mpr ⟨fun h => hne (congrArg inR (fR.injective (hxj.trans h))),
                hxj ▸ (hS3_inR j).mp hS3m⟩)
            · rcases Finset.mem_erase.mp hu with ⟨hne, hS3m⟩
              obtain ⟨k | c, rfl⟩ := finSumFinEquiv.surjective u
              · exact hx2 (fR k) (Finset.mem_erase.mpr ⟨fun h => hne (congrArg inR (fR.injective h)),
                  (hS3_inR k).mp hS3m⟩) (hxj ▸ (hadj_RR k j).mp hadj)
              · have hxT : fR j ∈ T := (hadj_CR c j).mp hadj
                rw [hxj] at hxT
                exact (Finset.mem_sdiff.mp hxU).2 hxT
          · -- DR.erase (fR i) ∩ T = ∅: antipode b of a in C_4 is undominated!
            obtain ⟨c, hca, hnc4⟩ := hC4_nonuniv a
            rcases hdom' (inC c) with hmem | ⟨u, hu, hadj⟩
            · rcases Finset.mem_erase.mp hmem with ⟨_, hS3m⟩
              exact hca ((hS3_inC c).mp hS3m)
            · rcases Finset.mem_erase.mp hu with ⟨hne, hS3m⟩
              obtain ⟨k | d, rfl⟩ := finSumFinEquiv.surjective u
              · have hkE : fR k ∈ DR.erase (fR i) :=
                  Finset.mem_erase.mpr ⟨fun h => hne (congrArg inR (fR.injective h)), (hS3_inR k).mp hS3m⟩
                have hkT : fR k ∈ T := (hadj_RC k c).mp hadj
                have : fR k ∈ DR.erase (fR i) ∩ T := Finset.mem_inter.mpr ⟨hkE, hkT⟩
                simp [hemp] at this
              · have hda : d = a := (hS3_inC d).mp hS3m
                exact hnc4 (hda ▸ (hadj_CC d c).mp hadj)
        · have hba : b = a := (hS3_inC b).mp hv
          subst hba
          obtain ⟨z, hzT, hz1, hz2⟩ := hmissT
          let j := eR.symm ⟨z, Finset.filter_subset _ R hzT⟩
          have hzj : fR j = z := congrArg Subtype.val (eR.apply_symm_apply ⟨z, Finset.filter_subset _ R hzT⟩)
          rcases hdom' (inR j) with hmem | ⟨u, hu, hadj⟩
          · rcases Finset.mem_erase.mp hmem with ⟨_, hS3m⟩
            exact hz1 (hzj ▸ (hS3_inR j).mp hS3m)
          · rcases Finset.mem_erase.mp hu with ⟨hne, hS3m⟩
            obtain ⟨k | c, rfl⟩ := finSumFinEquiv.surjective u
            · exact hz2 (fR k) ((hS3_inR k).mp hS3m) (hzj ▸ (hadj_RR k j).mp hadj)
            · exact hne (congrArg inC ((hS3_inC c).mp hS3m))
    have himg3_card : img3.card = 4 * FamC.card := by
      have hinj : Set.InjOn (fun p : Fin 4 × Finset (Fin n) => liftR p.2 ∪ {inC p.1})
          ↑((Finset.univ : Finset (Fin 4)) ×ˢ FamC) := by
        rintro ⟨a1, D1⟩ h1 ⟨a2, D2⟩ h2 heq
        dsimp only at heq
        have ha : a1 = a2 := by
          have hmem : inC a1 ∈ liftR D1 ∪ {inC a1} := Finset.mem_union_right _ (Finset.mem_singleton_self _)
          rw [heq] at hmem
          rcases Finset.mem_union.mp hmem with hl | hr
          · exact absurd hl (hmem_liftR_inC D2 a1)
          · exact inC.injective (Finset.mem_singleton.mp hr)
        have hD : D1 = D2 := by
          apply hliftR_inj D1 D2
            (Finset.mem_filter.mp (Finset.mem_product.mp h1).2).2.1
            (Finset.mem_filter.mp (Finset.mem_product.mp h2).2).2.1
          ext v
          obtain ⟨i | b, rfl⟩ := finSumFinEquiv.surjective v
          · change inR i ∈ liftR D1 ↔ inR i ∈ liftR D2
            have hmem : inR i ∈ liftR D1 ∪ {inC a1} ↔ inR i ∈ liftR D2 ∪ {inC a2} := by rw [heq]
            simpa [Finset.mem_union, Finset.mem_singleton, hinRC_ne i a1, hinRC_ne i a2] using hmem
          · change inC b ∈ liftR D1 ↔ inC b ∈ liftR D2
            simp [hmem_liftR_inC]
        exact Prod.ext ha hD
      rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_fin]
    -- Pairwise disjointness of img1, img2, img3
    have hdisj12 : Disjoint img1 img2 := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      rcases Finset.mem_image.mp h1 with ⟨DR, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨⟨DU, P⟩, hmem, heq⟩
      obtain ⟨a, ha⟩ := hC4_ne P (Finset.mem_product.mp hmem).2
      have hinca : inC a ∈ (DU.map jU).map inR ∪ P.map inC :=
        Finset.mem_union_right _ (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
      rw [heq] at hinca
      exact hmem_liftR_inC DR a hinca
    have hdisj13 : Disjoint img1 img3 := by
      rw [Finset.disjoint_left]
      intro S h1 h3
      rcases Finset.mem_image.mp h1 with ⟨DR, _, rfl⟩
      rcases Finset.mem_image.mp h3 with ⟨⟨a, DC⟩, _, heq⟩
      have hinca : inC a ∈ liftR DC ∪ {inC a} := Finset.mem_union_right _ (Finset.mem_singleton_self _)
      rw [heq] at hinca
      exact hmem_liftR_inC DR a hinca
    have hdisj23 : Disjoint img2 img3 := by
      rw [Finset.disjoint_left]
      intro S h2 h3
      rcases Finset.mem_image.mp h2 with ⟨⟨DU, P⟩, _, rfl⟩
      rcases Finset.mem_image.mp h3 with ⟨⟨a, DC⟩, hmem3, heq⟩
      rcases Finset.mem_filter.mp (Finset.mem_product.mp hmem3).2 with ⟨_, hsubR, hDT, _, _, _⟩
      obtain ⟨w, hw⟩ := hDT
      rcases Finset.mem_inter.mp hw with ⟨hwDC, hwT⟩
      let i := eR.symm ⟨w, hsubR hwDC⟩
      have hwi : fR i = w := congrArg Subtype.val (eR.apply_symm_apply ⟨w, hsubR hwDC⟩)
      have hinri : inR i ∈ liftR DC ∪ {inC a} :=
        Finset.mem_union_left _ ((hmem_liftR_inR DC i).mpr (hwi.symm ▸ hwDC))
      rw [heq] at hinri
      rcases Finset.mem_union.mp hinri with hL | hR
      · rcases Finset.mem_map.mp hL with ⟨i', hi', heqi⟩
        rcases Finset.mem_map.mp hi' with ⟨k, _, rfl⟩
        have hki : jU k = i := inR.injective heqi
        have hwU : w ∈ U := by
          rw [← hwi, ← hki, hfRjU]
          exact (eU k).2
        exact (Finset.mem_sdiff.mp hwU).2 hwT
      · rcases Finset.mem_map.mp hR with ⟨b, _, hb⟩
        exact hinRC_ne i b hb.symm
    have hall_sub : img1 ∪ (img2 ∪ img3) ⊆ Finset.univ.filter (Minimal G_C4) :=
      Finset.union_subset himg1_sub (Finset.union_subset himg2_sub himg3_sub)
    have hle := Finset.card_le_card hall_sub
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj12, hdisj13⟩),
        Finset.card_union_of_disjoint hdisj23, himg1_card, himg2_card, himg3_card] at hle
    change _ ≤ (Finset.univ.filter (Minimal G_C4)).card
    omega

/-! ### Main reduction theorem -/

theorem main : H1 → H2 → type_of% @OMA.S_max_minimal_dominating_sets.main := by
  intro h1 h2 n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G
    by_cases hn5 : n ≤ 5
    · exact h1 n hn5 G
    · have hn6 : 6 ≤ n := by omega
      by_cases hconn : G.Connected
      · by_cases hnomod : ∀ M : Finset (Fin n), 5 ≤ M.card → M.card < n →
            ∃ v : Fin n, v ∉ M ∧ (∃ u ∈ M, G.Adj v u) ∧ (∃ w ∈ M, ¬ G.Adj v w)
        · exact h2 n G hn6 hconn hnomod
        · push Not at hnomod
          obtain ⟨M, hM5, hMlt, hmod'⟩ := hnomod
          have hmod : ∀ v : Fin n, v ∉ M → (∀ u ∈ M, G.Adj v u) ∨ (∀ u ∈ M, ¬ G.Adj v u) := by
            intro v hv
            by_cases hall : ∀ u ∈ M, G.Adj v u
            · exact Or.inl hall
            · push Not at hall
              obtain ⟨w, hwM, hnw⟩ := hall
              right
              intro u huM hadj
              exact hnw (hmod' v hv ⟨u, huM, hadj⟩ w hwM)
          obtain ⟨r, m, u_card, A, B, C, G_M, G_U, G_C4, hm_eq, hrm, hu_le, hB_eq, hFm, hF4_lo⟩ :=
            module_bounds G hconn M hM5 hMlt hmod
          have hm5 : 5 ≤ m := hm_eq ▸ hM5
          have hmlt : m < n := hm_eq ▸ hMlt
          have hr4_lt : r + 4 < n := by omega
          have hu_lt : u_card < n := by omega
          have hvm : count G_M ^ 6 ≤ 15 ^ m := ih m hmlt G_M
          have hF4_hi : count G_C4 ^ 6 ≤ 15 ^ (r + 4) := ih (r + 4) hr4_lt G_C4
          have hB_pow : 15 * B ^ 6 ≤ 15 ^ r := by
            have hBU : count G_U ^ 6 ≤ 15 ^ u_card := ih u_card hu_lt G_U
            rw [hB_eq]
            calc
              15 * count G_U ^ 6 ≤ 15 * 15 ^ u_card := Nat.mul_le_mul_left 15 hBU
              _ = 15 ^ (u_card + 1) := by rw [pow_succ, mul_comm]
              _ ≤ 15 ^ r := Nat.pow_le_pow_right (by decide : 1 ≤ 15) hu_le
          have hbound : count G ^ 6 ≤ 15 ^ (r + m) := by
            by_cases hm_eq5 : m = 5
            · subst hm_eq5
              exact mod_arith_m5 hFm hvm hF4_lo hF4_hi
            · have hm6 : 6 ≤ m := by omega
              exact mod_arith_m6 hm6 hFm hvm hF4_lo hF4_hi hB_pow
          simpa [hrm] using hbound
      · obtain ⟨S, hSne, hSlt, hcut⟩ := not_connected_split (by omega) hconn
        obtain ⟨G1, G2, hmul⟩ := count_split_disjoint G S hcut
        have hSc_lt : Sᶜ.card < n := by
          have hsum := Finset.card_add_card_compl S
          have hpos : 0 < S.card := Finset.card_pos.mpr hSne
          simp only [Fintype.card_fin] at hsum
          omega
        have h1_bound : count G1 ^ 6 ≤ 15 ^ S.card := ih S.card hSlt G1
        have h2_bound : count G2 ^ 6 ≤ 15 ^ Sᶜ.card := ih Sᶜ.card hSc_lt G2
        have hsum : S.card + Sᶜ.card = n := by
          simp
        calc
          count G ^ 6 = (count G1 * count G2) ^ 6 := by rw [hmul]
          _ = count G1 ^ 6 * count G2 ^ 6 := by rw [mul_pow]
          _ ≤ 15 ^ S.card * 15 ^ Sᶜ.card := Nat.mul_le_mul h1_bound h2_bound
          _ = 15 ^ (S.card + Sᶜ.card) := by rw [pow_add]
          _ = 15 ^ n := by rw [hsum]

end OMA.R_max_minimal_dominating_sets_R1

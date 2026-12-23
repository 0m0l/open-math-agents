import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R1_H2_R1
import Mathlib

/-!
# Tree balance, Bernoulli tightness bound, and root-degree split

For each branching seed root `r` of a unitary perfect tree in `OMA.E1052.SeedTree`:
1. `trees_disjoint` & `tree_balance`: reachable subtrees `T(r)` are pairwise disjoint and satisfy
   `r * ∏_{t ∈ T(r)} (1 + t) = 2 ^ E(r) * ∏_{t ∈ T(r)} t` with `E(r) = ∑_{t ∈ T(r)} v₂(1 + t)`.
2. `global_tree_product` & `bernoulli_tight_bound`: `∏_{r ∈ G} 2 ^ E(r) < 2 * ∏_{r ∈ G} r` for all
   subsets `G ⊆ F`, which via Bernoulli's inequality bounds the number of roots failing
   `m * (2 ^ E(r) - r) < r` by strictly less than `m`.
3. `tight_implies_all_large`, `two_mersenne_leaves`, `card_add_four_le_E`: every vertex in an
   `m`-tight subtree exceeds `m`, and edge counting forces at least 2 Mersenne leaves and
   `|T(r)| + 4 ≤ E(r)`.

This decouples the cardinality bound into `m`-tight branching roots of root out-degree 1 (`H1`)
and root out-degree at least 2 (`H2`).

-- Credit: @AndreaCicca, using `OMA.E1052.SeedTree` from ancestor reductions
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R1_H2_R1_H2_R1

open Finset
open scoped Classical
open OMA.E1052.SeedTree (source_budget seed_source_exclusive source_parent_unique seed_roots_unique)

private lemma factor_u_split {a c : ℕ} (hc : Odd c) (ha : 5 ≤ a) :
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    let K := ∏ p ∈ b.primeFactors.erase 2, (1 + p ^ b.factorization p)
    b ≠ 0 ∧ K ≠ 0 ∧ u = (2 ^ a + 1) * K ∧ b < u := by
  intro b u K
  have hc0 : c ≠ 0 := hc.pos.ne'
  have hb0 : b ≠ 0 := Nat.mul_ne_zero (by positivity) hc0
  have h2mem : 2 ∈ b.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c, hb0⟩
  have hbf2 : b.factorization 2 = a := by
    rw [Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hc.not_two_dvd_nat, add_zero]
  have hu_eq : u = (2 ^ a + 1) * K := by
    dsimp [u, K]
    rw [← Finset.mul_prod_erase _ _ h2mem, hbf2, add_comm 1 (2 ^ a)]
  have hK0 : K ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by positivity)
  have hb_split : b = 2 ^ a * ∏ p ∈ b.primeFactors.erase 2, p ^ b.factorization p := by
    have hprod_b : (∏ p ∈ b.primeFactors, p ^ b.factorization p) = b := by
      rw [← Nat.prod_factorization_eq_prod_primeFactors, Nat.prod_factorization_pow_eq_self hb0]
    nth_rw 1 [← hprod_b]
    rw [← Finset.mul_prod_erase _ _ h2mem, hbf2]
  have hrem_le : ∏ p ∈ b.primeFactors.erase 2, p ^ b.factorization p ≤ K :=
    Finset.prod_le_prod' (fun p _ => Nat.le_add_left _ 1)
  have hKpos : 0 < K := Nat.pos_of_ne_zero hK0
  have hbu : b < u := by
    rw [hb_split, hu_eq]
    calc 2 ^ a * ∏ p ∈ b.primeFactors.erase 2, p ^ b.factorization p
        ≤ 2 ^ a * K := Nat.mul_le_mul_left (2 ^ a) hrem_le
      _ < (2 ^ a + 1) * K := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hKpos
  exact ⟨hb0, hK0, hu_eq, hbu⟩

private lemma reaches_mem_S {S : Finset ℕ} {r t : ℕ} (hr : r ∈ S)
    (h : Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p) r t) : t ∈ S := by
  induction h with
  | refl => exact hr
  | tail _ e _ => exact e.1

private lemma reaches_to_subtype {S : Finset ℕ} {r t : ℕ} (hr : r ∈ S)
    (h : Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p) r t) :
    Relation.ReflTransGen (fun p s : ↥S => s.val ∣ 1 + p.val) ⟨r, hr⟩ ⟨t, reaches_mem_S hr h⟩ := by
  induction h with
  | refl => exact .refl
  | @tail u v _ e ih => exact .tail ih e.2.2

private lemma trees_disjoint {a c K : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : c ≠ 0) (hK : K ≠ 0)
    (hpr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (bal : (2 ^ a + 1) * K * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * (∏ p ∈ S, p))
    {r₁ r₂ : ℕ} (hr₁ : r₁ ∈ S) (hr₂ : r₂ ∈ S)
    (hd₁ : r₁ ∣ 2 ^ a + 1) (hd₂ : r₂ ∣ 2 ^ a + 1) (hne : r₁ ≠ r₂) :
    Disjoint
      (S.filter (fun t => Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p) r₁ t))
      (S.filter (fun t => Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p) r₂ t)) := by
  rw [Finset.disjoint_left]
  intro t ht₁ ht₂
  have htS : t ∈ S := (Finset.mem_filter.mp ht₁).1
  have hreach₁ := (Finset.mem_filter.mp ht₁).2
  have hreach₂ := (Finset.mem_filter.mp ht₂).2
  have hunique : ∀ s ∈ S, ∀ p ∈ S, ∀ q ∈ S, s ∣ 1 + p → s ∣ 1 + q → p = q := by
    intro s hs p hp q hq hdp hdq
    have hbud := source_budget ha hc hK hs hpr bal
    exact source_parent_unique (by omega) (hpr s hs).1 hp hq hdp hdq
  have hexcl : ∀ s ∈ S, s ∣ 2 ^ a + 1 → ∀ p ∈ S, ¬ s ∣ 1 + p := fun s hs hds p hp =>
    (seed_source_exclusive ha hc hK hs hpr bal hds).2.2 p hp
  have heq := seed_roots_unique hunique hexcl (x := ⟨r₁, hr₁⟩) (y := ⟨r₂, hr₂⟩) (z := ⟨t, htS⟩)
    hd₁ hd₂ (reaches_to_subtype hr₁ hreach₁) (reaches_to_subtype hr₂ hreach₂)
  exact hne (congrArg Subtype.val heq)

private lemma tree_structure {a c K r : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : c ≠ 0) (hK : K ≠ 0)
    (hS_icc : S ⊆ Finset.Icc 3 (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)))
    (hpr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (bal : (2 ^ a + 1) * K * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * (∏ p ∈ S, p))
    (hr : r ∈ S) (hdr : r ∣ 2 ^ a + 1)
    (hvert : ∀ t ∈ S, Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p) r t →
      t % 3 = 1 ∧ Odd ((1 + t).factorization 2) ∧
      (1 + t = 2 ^ ((1 + t).factorization 2) * ∏ d ∈ (1 + t).primeFactors.erase 2, d) ∧
      (∀ d ∈ (1 + t).primeFactors.erase 2, d ∈ S ∧ d < t ∧ (1 + t).factorization d = 1)) :
    let T := S.filter (fun t => Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p) r t)
    let ch : ℕ → Finset ℕ := fun t => (1 + t).primeFactors.erase 2
    T.biUnion ch = T.erase r ∧
    Set.PairwiseDisjoint (T : Set ℕ) ch ∧
    r * (∏ t ∈ T, (1 + t)) = 2 ^ (∑ t ∈ T, (1 + t).factorization 2) * (∏ t ∈ T, t) := by
  intro T ch
  have hunique : ∀ s ∈ S, ∀ p ∈ S, ∀ q ∈ S, s ∣ 1 + p → s ∣ 1 + q → p = q := by
    intro s hs p hp q hq hdp hdq
    have hbud := source_budget ha hc hK hs hpr bal
    exact source_parent_unique (by omega) (hpr s hs).1 hp hq hdp hdq
  have hexcl : ∀ p ∈ S, ¬ r ∣ 1 + p :=
    (seed_source_exclusive ha hc hK hr hpr bal hdr).2.2
  have hbi : T.biUnion ch = T.erase r := by
    ext d
    simp only [Finset.mem_biUnion, Finset.mem_erase]
    constructor
    · rintro ⟨t, htT, hd_ch⟩
      obtain ⟨htS, hrt⟩ := Finset.mem_filter.mp htT
      have hd_props := (hvert t htS hrt).2.2.2 d hd_ch
      have hd_dvd : d ∣ 1 + t := Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp hd_ch).2
      have hne_r : d ≠ r := fun h => hexcl t htS (h ▸ hd_dvd)
      refine ⟨hne_r, Finset.mem_filter.mpr ⟨hd_props.1, ?_⟩⟩
      exact Relation.ReflTransGen.tail hrt ⟨hd_props.1, hd_props.2.1, hd_dvd⟩
    · rintro ⟨hdne, hdT⟩
      obtain ⟨hdS, hrd⟩ := Finset.mem_filter.mp hdT
      rcases hrd.cases_tail with heq | ⟨t, hrt, e⟩
      · exact (hdne heq).elim
      · have htS : t ∈ S := reaches_mem_S hr hrt
        have hd_ge3 : 3 ≤ d := (Finset.mem_Icc.mp (hS_icc hdS)).1
        have hd_ch : d ∈ ch t := Finset.mem_erase.mpr
          ⟨by omega, Nat.mem_primeFactors.mpr ⟨(hpr d hdS).1, e.2.2, by omega⟩⟩
        exact ⟨t, Finset.mem_filter.mpr ⟨htS, hrt⟩, hd_ch⟩
  have hpw : Set.PairwiseDisjoint (T : Set ℕ) ch := by
    intro t₁ ht₁ t₂ ht₂ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro d hd₁ hd₂
    have ht₁' := Finset.mem_filter.mp ht₁
    have ht₂' := Finset.mem_filter.mp ht₂
    have hdS : d ∈ S := ((hvert t₁ ht₁'.1 ht₁'.2).2.2.2 d hd₁).1
    have hdp₁ : d ∣ 1 + t₁ := Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp hd₁).2
    have hdp₂ : d ∣ 1 + t₂ := Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp hd₂).2
    exact hne (hunique d hdS t₁ ht₁'.1 t₂ ht₂'.1 hdp₁ hdp₂)
  have hrT : r ∈ T := Finset.mem_filter.mpr ⟨hr, .refl⟩
  have hprod_t : ∏ t ∈ T, (1 + t) =
      2 ^ (∑ t ∈ T, (1 + t).factorization 2) * (∏ d ∈ T.biUnion ch, d) := by
    have hcongr : ∏ t ∈ T, (1 + t) =
        ∏ t ∈ T, (2 ^ ((1 + t).factorization 2) * ∏ d ∈ ch t, d) :=
      Finset.prod_congr rfl (fun t ht => by
        have := Finset.mem_filter.mp ht
        exact (hvert t this.1 this.2).2.2.1)
    rw [hcongr, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_biUnion hpw]
  have hbal : r * (∏ t ∈ T, (1 + t)) = 2 ^ (∑ t ∈ T, (1 + t).factorization 2) * (∏ t ∈ T, t) := by
    rw [hprod_t, hbi, ← mul_assoc, mul_comm r (2 ^ _), mul_assoc, Finset.mul_prod_erase T (fun d => d) hrT]
  exact ⟨hbi, hpw, hbal⟩

private lemma global_tree_product {a c : ℕ} {S F : Finset ℕ}
    (hc : Odd c) (ha : 5 ≤ a) (hS_icc : S ⊆ Finset.Icc 3 (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)))
    (hpr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (bal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p)) =
      2 * (2 ^ a * c) * (∏ p ∈ S, p))
    (hF_sub : F ⊆ S)
    (hF_prop : ∀ r ∈ F, r ∣ 2 ^ a + 1 ∧
      ∀ t ∈ S, Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p) r t →
        t % 3 = 1 ∧ Odd ((1 + t).factorization 2) ∧
        (1 + t = 2 ^ ((1 + t).factorization 2) * ∏ d ∈ (1 + t).primeFactors.erase 2, d) ∧
        (∀ d ∈ (1 + t).primeFactors.erase 2, d ∈ S ∧ d < t ∧ (1 + t).factorization d = 1))
    {G : Finset ℕ} (hGF : G ⊆ F) :
    let T := fun r => S.filter (fun t => Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p) r t)
    let E := fun r => ∑ t ∈ T r, (1 + t).factorization 2
    ∏ r ∈ G, 2 ^ E r < 2 * ∏ r ∈ G, r := by
  intro T E
  obtain ⟨hb0, hK0, hu_eq, hbu⟩ := factor_u_split hc ha
  set b := 2 ^ a * c
  set u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
  set K := ∏ p ∈ b.primeFactors.erase 2, (1 + p ^ b.factorization p)
  have bal' : (2 ^ a + 1) * K * (∏ p ∈ S, (1 + p)) = 2 * b * (∏ p ∈ S, p) := by
    rw [← hu_eq]; exact bal
  have hpw : Set.PairwiseDisjoint (G : Set ℕ) T := by
    intro r₁ hr₁ r₂ hr₂ hne
    exact trees_disjoint (by omega) hc.pos.ne' hK0 hpr bal'
      (hF_sub (hGF hr₁)) (hF_sub (hGF hr₂))
      (hF_prop r₁ (hGF hr₁)).1 (hF_prop r₂ (hGF hr₂)).1 hne
  have hprod_bal : (∏ r ∈ G, r) * (∏ t ∈ G.biUnion T, (1 + t)) =
      (∏ r ∈ G, 2 ^ E r) * (∏ t ∈ G.biUnion T, t) := by
    rw [Finset.prod_biUnion hpw, Finset.prod_biUnion hpw,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun r hrG => ?_)
    have hrF := hGF hrG
    exact (tree_structure (by omega) hc.pos.ne' hK0 hS_icc hpr bal'
      (hF_sub hrF) (hF_prop r hrF).1 (hF_prop r hrF).2).2.2
  have hUS : G.biUnion T ⊆ S :=
    Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ _)
  let U := G.biUnion T
  have hprod_S : ∏ p ∈ S, p = (∏ t ∈ U, t) * (∏ p ∈ S \ U, p) := by
    rw [mul_comm, Finset.prod_sdiff hUS]
  have hprod_S1 : ∏ p ∈ S, (1 + p) = (∏ t ∈ U, (1 + t)) * (∏ p ∈ S \ U, (1 + p)) := by
    rw [mul_comm, Finset.prod_sdiff hUS]
  have hrest_le : ∏ p ∈ S \ U, p ≤ ∏ p ∈ S \ U, (1 + p) :=
    Finset.prod_le_prod' (fun p _ => Nat.le_add_left _ 1)
  have hU_pos : 0 < ∏ t ∈ U, t :=
    Finset.prod_pos (fun t ht => (hpr t (hUS ht)).1.pos)
  have hrest_pos : 0 < ∏ p ∈ S \ U, p :=
    Finset.prod_pos (fun p hp => (hpr p (Finset.sdiff_subset hp)).1.pos)
  have hmain : u * (∏ r ∈ G, 2 ^ E r) * ((∏ t ∈ U, t) * (∏ p ∈ S \ U, p)) ≤
      2 * b * (∏ r ∈ G, r) * ((∏ t ∈ U, t) * (∏ p ∈ S \ U, p)) := by
    calc u * (∏ r ∈ G, 2 ^ E r) * ((∏ t ∈ U, t) * (∏ p ∈ S \ U, p))
        = u * ((∏ r ∈ G, 2 ^ E r) * (∏ t ∈ U, t)) * (∏ p ∈ S \ U, p) := by ring
      _ ≤ u * ((∏ r ∈ G, 2 ^ E r) * (∏ t ∈ U, t)) * (∏ p ∈ S \ U, (1 + p)) :=
          Nat.mul_le_mul_left _ hrest_le
      _ = u * ((∏ r ∈ G, r) * (∏ t ∈ U, (1 + t))) * (∏ p ∈ S \ U, (1 + p)) := by
          rw [← hprod_bal]
      _ = (∏ r ∈ G, r) * (u * ((∏ t ∈ U, (1 + t)) * (∏ p ∈ S \ U, (1 + p)))) := by ring
      _ = (∏ r ∈ G, r) * (2 * b * (∏ p ∈ S, p)) := by rw [← hprod_S1, bal]
      _ = 2 * b * (∏ r ∈ G, r) * ((∏ t ∈ U, t) * (∏ p ∈ S \ U, p)) := by rw [hprod_S]; ring
  have hle_u : u * ∏ r ∈ G, 2 ^ E r ≤ 2 * b * ∏ r ∈ G, r :=
    Nat.le_of_mul_le_mul_right hmain (Nat.mul_pos hU_pos hrest_pos)
  have hlt_b : b * ∏ r ∈ G, 2 ^ E r < b * (2 * ∏ r ∈ G, r) := by
    calc b * ∏ r ∈ G, 2 ^ E r
        < u * ∏ r ∈ G, 2 ^ E r :=
          Nat.mul_lt_mul_of_pos_right hbu (Finset.prod_pos (fun _ _ => by positivity))
      _ ≤ 2 * b * ∏ r ∈ G, r := hle_u
      _ = b * (2 * ∏ r ∈ G, r) := by ring
  exact Nat.lt_of_mul_lt_mul_left hlt_b

private lemma bernoulli_nat (m k : ℕ) : (m + k) * m ^ k ≤ (m + 1) ^ k * m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : m ^ k ≤ (m + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ m) k
    calc (m + (k + 1)) * m ^ (k + 1)
        = (m + k) * m ^ k * m + m ^ k * m := by rw [pow_succ]; ring
      _ ≤ (m + 1) ^ k * m * m + (m + 1) ^ k * m :=
          Nat.add_le_add (Nat.mul_le_mul_right m ih) (Nat.mul_le_mul_right m hpow)
      _ = (m + 1) ^ (k + 1) * m := by rw [pow_succ]; ring

private lemma bernoulli_tight_bound {m : ℕ} (hm : 1 ≤ m) {G : Finset ℕ} {E : ℕ → ℕ}
    (hpos : ∀ r ∈ G, 0 < r)
    (hglob : ∏ r ∈ G, 2 ^ E r < 2 * ∏ r ∈ G, r)
    (htight : ∀ r ∈ G, r ≤ m * (2 ^ E r - r)) :
    G.card < m := by
  by_contra! hge
  have hstep : ∀ r ∈ G, (m + 1) * r ≤ m * 2 ^ E r := by
    intro r hr
    by_cases hre : r ≤ 2 ^ E r
    · calc (m + 1) * r = m * r + r := by ring
        _ ≤ m * r + m * (2 ^ E r - r) := Nat.add_le_add_left (htight r hr) _
        _ = m * (r + (2 ^ E r - r)) := by ring
        _ = m * 2 ^ E r := by rw [add_comm, Nat.sub_add_cancel hre]
    · have h0 : 2 ^ E r - r = 0 := Nat.sub_eq_zero_of_le (by omega)
      have hpos_r : 0 < r := hpos r hr
      have hr0 := htight r hr
      rw [h0, mul_zero] at hr0
      omega
  have hmul : (m + 1) ^ G.card * ∏ r ∈ G, r ≤ m ^ G.card * ∏ r ∈ G, 2 ^ E r := by
    calc (m + 1) ^ G.card * ∏ r ∈ G, r
        = (∏ _r ∈ G, (m + 1)) * ∏ r ∈ G, r := by rw [Finset.prod_const]
      _ = ∏ r ∈ G, ((m + 1) * r) := (Finset.prod_mul_distrib).symm
      _ ≤ ∏ r ∈ G, (m * 2 ^ E r) := Finset.prod_le_prod' hstep
      _ = (∏ _r ∈ G, m) * ∏ r ∈ G, 2 ^ E r := Finset.prod_mul_distrib
      _ = m ^ G.card * ∏ r ∈ G, 2 ^ E r := by rw [Finset.prod_const]
  have hprod_pos : 0 < ∏ r ∈ G, r := Finset.prod_pos hpos
  have hm_pos : 0 < m ^ G.card := pow_pos hm _
  have hstrict : (m + 1) ^ G.card * ∏ r ∈ G, r < (2 * m ^ G.card) * ∏ r ∈ G, r := by
    calc (m + 1) ^ G.card * ∏ r ∈ G, r
        ≤ m ^ G.card * ∏ r ∈ G, 2 ^ E r := hmul
      _ < m ^ G.card * (2 * ∏ r ∈ G, r) := Nat.mul_lt_mul_of_pos_left hglob hm_pos
      _ = 2 * m ^ G.card * ∏ r ∈ G, r := by ring
  have hpow_lt : (m + 1) ^ G.card < 2 * m ^ G.card := Nat.lt_of_mul_lt_mul_right hstrict
  have hbern : (2 * m ^ G.card) * m ≤ (m + 1) ^ G.card * m := by
    calc (2 * m ^ G.card) * m
        = (m + m) * m ^ G.card := by ring
      _ ≤ (m + G.card) * m ^ G.card :=
          Nat.mul_le_mul_right _ (Nat.add_le_add_left hge m)
      _ ≤ (m + 1) ^ G.card * m := bernoulli_nat m G.card
  have hbern' : 2 * m ^ G.card ≤ (m + 1) ^ G.card := Nat.le_of_mul_le_mul_right hbern hm
  omega

private lemma tight_implies_all_large {m r e : ℕ} {T : Finset ℕ}
    (hpr : ∀ t ∈ T, 0 < t)
    (hr : r ∈ T) (hbal : r * (∏ t ∈ T, (1 + t)) = 2 ^ e * (∏ t ∈ T, t))
    (htight : m * (2 ^ e - r) < r) :
    ∀ t ∈ T, m < t := by
  intro t ht
  have ht_pos : 0 < t := hpr t ht
  have hr_pos : 0 < r := hpr r hr
  have hrest_pos : 0 < ∏ s ∈ T.erase t, s :=
    Finset.prod_pos (fun s hs => hpr s (Finset.erase_subset _ _ hs))
  have hrest_le : ∏ s ∈ T.erase t, s ≤ ∏ s ∈ T.erase t, (1 + s) :=
    Finset.prod_le_prod' (fun s _ => Nat.le_add_left _ 1)
  have hbal_split : r * (1 + t) * (∏ s ∈ T.erase t, (1 + s)) =
      2 ^ e * t * (∏ s ∈ T.erase t, s) := by
    have hs1 : ∏ s ∈ T, (1 + s) = (1 + t) * ∏ s ∈ T.erase t, (1 + s) :=
      (Finset.mul_prod_erase T (fun s => 1 + s) ht).symm
    have hs2 : ∏ s ∈ T, s = t * ∏ s ∈ T.erase t, s :=
      (Finset.mul_prod_erase T (fun s => s) ht).symm
    rw [hs1, hs2] at hbal
    linarith
  have hstep : r * (1 + t) * (∏ s ∈ T.erase t, s) ≤ 2 ^ e * t * (∏ s ∈ T.erase t, s) :=
    calc r * (1 + t) * (∏ s ∈ T.erase t, s)
        ≤ r * (1 + t) * (∏ s ∈ T.erase t, (1 + s)) := Nat.mul_le_mul_left _ hrest_le
      _ = 2 ^ e * t * (∏ s ∈ T.erase t, s) := hbal_split
  have hpair : r * (1 + t) ≤ 2 ^ e * t := Nat.le_of_mul_le_mul_right hstep hrest_pos
  have hlt_pow : m * 2 ^ e < (m + 1) * r := by
    by_cases hre : r ≤ 2 ^ e
    · calc m * 2 ^ e = m * (r + (2 ^ e - r)) := by rw [add_comm, Nat.sub_add_cancel hre]
        _ = m * r + m * (2 ^ e - r) := by ring
        _ < m * r + r := Nat.add_lt_add_left htight _
        _ = (m + 1) * r := by ring
    · have : 2 ^ e < r := by omega
      nlinarith
  have hcomb : m * r * (1 + t) < (m + 1) * r * t := by
    calc m * r * (1 + t)
        = m * (r * (1 + t)) := by ring
      _ ≤ m * (2 ^ e * t) := Nat.mul_le_mul_left m hpair
      _ = (m * 2 ^ e) * t := by ring
      _ < ((m + 1) * r) * t := Nat.mul_lt_mul_of_pos_right hlt_pow ht_pos
      _ = (m + 1) * r * t := by ring
  have hm_cancel : m * (1 + t) < (m + 1) * t := by
    have : r * (m * (1 + t)) < r * ((m + 1) * t) := by linarith
    exact Nat.lt_of_mul_lt_mul_left this
  nlinarith

private lemma two_mersenne_and_E_lower {a c r : ℕ} {S T : Finset ℕ}
    (hS_icc : S ⊆ Finset.Icc 3 (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)))
    (hr : r ∈ T) (hTS : T ⊆ S)
    (hbi : T.biUnion (fun t => (1 + t).primeFactors.erase 2) = T.erase r)
    (hpw : Set.PairwiseDisjoint (T : Set ℕ) (fun t => (1 + t).primeFactors.erase 2))
    (hvert : ∀ t ∈ T, Odd ((1 + t).factorization 2) ∧
      (1 + t = 2 ^ ((1 + t).factorization 2) * ∏ d ∈ (1 + t).primeFactors.erase 2, d) ∧
      (∀ d ∈ (1 + t).primeFactors.erase 2, d ∈ S ∧ d < t ∧ (1 + t).factorization d = 1))
    (hfork : ∃ t ∈ T, 2 ≤ ((1 + t).primeFactors.erase 2).card) :
    2 ≤ (T.filter (fun q => ordCompl[2] (1 + q) = 1)).card ∧
    T.card + 4 ≤ ∑ t ∈ T, (1 + t).factorization 2 := by
  let ch : ℕ → Finset ℕ := fun t => (1 + t).primeFactors.erase 2
  let M := T.filter (fun q => ordCompl[2] (1 + q) = 1)
  have hord_eq : ∀ t ∈ T, ordCompl[2] (1 + t) = ∏ d ∈ ch t, d := by
    intro t ht
    have hcalc : 2 ^ (1 + t).factorization 2 * ordCompl[2] (1 + t) =
        2 ^ (1 + t).factorization 2 * ∏ d ∈ ch t, d :=
      (Nat.ordProj_mul_ordCompl_eq_self (1 + t) 2).trans (hvert t ht).2.1
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) hcalc
  have hm_iff : ∀ t ∈ T, t ∈ M ↔ ch t = ∅ := by
    intro t ht
    rw [Finset.mem_filter]
    constructor
    · intro ⟨_, h1⟩
      rw [hord_eq t ht] at h1
      by_contra hne
      obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hdS : d ∈ S := ((hvert t ht).2.2 d hd).1
      have hd3 : 3 ≤ d := (Finset.mem_Icc.mp (hS_icc hdS)).1
      have hprod_ge : d ≤ ∏ x ∈ ch t, x := by
        rw [← Finset.mul_prod_erase (ch t) (fun x => x) hd]
        exact Nat.le_mul_of_pos_right d (Finset.prod_pos (fun x hx => by
          have hxS := ((hvert t ht).2.2 x (Finset.erase_subset _ _ hx)).1
          have := (Finset.mem_Icc.mp (hS_icc hxS)).1
          omega))
      omega
    · intro hemp
      refine ⟨ht, ?_⟩
      rw [hord_eq t ht, hemp, Finset.prod_empty]
  have hsum_deg : ∑ t ∈ T, (ch t).card = T.card - 1 := by
    rw [← Finset.card_biUnion hpw, hbi, Finset.card_erase_of_mem hr]
  obtain ⟨t₀, ht₀, ht₀_deg⟩ := hfork
  have ht₀_notM : t₀ ∈ T \ M := by
    rw [Finset.mem_sdiff]
    refine ⟨ht₀, fun h => ?_⟩
    have hemp := (hm_iff t₀ ht₀).mp h
    change (1 + t₀).primeFactors.erase 2 = ∅ at hemp
    rw [hemp, Finset.card_empty] at ht₀_deg
    omega
  have hnonleaf : ∀ t ∈ T \ M, 1 ≤ (ch t).card := by
    intro t ht
    obtain ⟨htT, htnotM⟩ := Finset.mem_sdiff.mp ht
    have hne : ch t ≠ ∅ := fun h => htnotM ((hm_iff t htT).mpr h)
    exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  have hsum_lb : (T \ M).card + 1 ≤ ∑ t ∈ T, (ch t).card := by
    calc (T \ M).card + 1
        = (((T \ M).erase t₀).card + 1) + 1 := by rw [Finset.card_erase_add_one ht₀_notM]
      _ = ((T \ M).erase t₀).card + 2 := by ring
      _ ≤ (∑ t ∈ (T \ M).erase t₀, (ch t).card) + (ch t₀).card := by
          have h1 : ((T \ M).erase t₀).card ≤ ∑ t ∈ (T \ M).erase t₀, (ch t).card := by
            simpa using Finset.sum_le_sum (fun t ht => hnonleaf t (Finset.erase_subset _ _ ht))
          exact Nat.add_le_add h1 ht₀_deg
      _ = ∑ t ∈ T \ M, (ch t).card := by
          rw [add_comm, Finset.add_sum_erase (T \ M) (fun t => (ch t).card) ht₀_notM]
      _ ≤ ∑ t ∈ T, (ch t).card :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.zero_le _)
  have hMsub : M ⊆ T := Finset.filter_subset _ _
  have hcard_split : (T \ M).card + M.card = T.card := Finset.card_sdiff_add_card_eq_card hMsub
  have hM2 : 2 ≤ M.card := by omega
  have hM_val : ∀ q ∈ M, 3 ≤ (1 + q).factorization 2 := by
    intro q hq
    have hqT := hMsub hq
    have hq3 : 3 ≤ q := (Finset.mem_Icc.mp (hS_icc (hTS hqT))).1
    have hq1 : 1 + q = 2 ^ ((1 + q).factorization 2) := by
      have hemp := (hm_iff q hqT).mp hq
      change (1 + q).primeFactors.erase 2 = ∅ at hemp
      have heq := (hvert q hqT).2.1
      rw [hemp, Finset.prod_empty, mul_one] at heq
      exact heq
    have hpow_ge : 4 ≤ 2 ^ ((1 + q).factorization 2) := by omega
    have hge2 : 2 ≤ (1 + q).factorization 2 := by
      by_contra hlt
      have hle1 : (1 + q).factorization 2 ≤ 1 := by omega
      have : 2 ^ ((1 + q).factorization 2) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hle1
      omega
    have hodd := (hvert q hqT).1
    have := Nat.odd_iff.mp hodd
    omega
  have hE_split : ∑ t ∈ T, (1 + t).factorization 2 =
      (∑ q ∈ M, (1 + q).factorization 2) + ∑ t ∈ T \ M, (1 + t).factorization 2 :=
    (Finset.sum_sdiff hMsub).symm.trans (add_comm _ _)
  have hsum_M : 3 * M.card ≤ ∑ q ∈ M, (1 + q).factorization 2 := by
    calc 3 * M.card
        = ∑ _q ∈ M, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ q ∈ M, (1 + q).factorization 2 := Finset.sum_le_sum hM_val
  have hsum_rem : (T \ M).card ≤ ∑ t ∈ T \ M, (1 + t).factorization 2 := by
    have hge1 : ∀ t ∈ T \ M, 1 ≤ (1 + t).factorization 2 := fun t ht =>
      ((hvert t (Finset.sdiff_subset ht)).1).pos
    simpa using Finset.sum_le_sum hge1
  refine ⟨hM2, by omega⟩

private lemma root_deg_pos {r u : ℕ} (hr : 3 ≤ r) (hru : r ≤ u)
    (h2 : (1 + r).factorization 2 = 1)
    (hfac : 1 + r = 2 ^ ((1 + r).factorization 2) * ∏ d ∈ (1 + r).primeFactors.erase 2, d) :
    1 ≤ ((1 + r).primeFactors.erase 2).card := by
  let _ := hru
  rw [h2, pow_one] at hfac
  by_contra hlt
  have hemp : (1 + r).primeFactors.erase 2 = ∅ := Finset.card_eq_zero.mp (by omega)
  rw [hemp, Finset.prod_empty, mul_one] at hfac
  omega

private lemma filter_congr_inst {α : Type*} (s : Finset α) (p : α → Prop)
    (d₁ d₂ : DecidablePred p) :
    @Finset.filter α p d₁ s = @Finset.filter α p d₂ s := by
  ext x
  simp only [Finset.mem_filter]

private lemma filter_sub_of_imp {α : Type*} (s₁ s₂ : Finset α) (p : α → Prop)
    (d : DecidablePred p) (hsub : s₁ ⊆ s₂) (hp : ∀ x ∈ s₁, p x) :
    s₁ ⊆ @Finset.filter α p d s₂ := by
  intro x hx
  rw [Finset.mem_filter]
  exact ⟨hsub hx, hp x hx⟩

private lemma filter_card_le_of_forall {α : Type*} {s : Finset α} {p : α → Prop}
    {d : DecidablePred p} {N : ℕ}
    (h : ∀ F : Finset α, F ⊆ s → (∀ x ∈ F, p x) → F.card ≤ N) :
    (@Finset.filter α p d s).card ≤ N :=
  h (@Finset.filter α p d s) (@Finset.filter_subset α p d s) (fun _ hx => (Finset.mem_filter.mp hx).2)

/-- Ultra-tight branching seed roots with unbranched root (`((1 + r).primeFactors.erase 2).card = 1`). -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ m L : ℕ, 1 ≤ m ∧ ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = 2 * b * (∏ p ∈ S, p) →
      S.card ≤ a + 1 →
      let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p)
      let E := fun r : ℕ => ∑ t ∈ S.filter (reaches r), (1 + t).factorization 2
      (S.filter (fun r => r ∣ 2 ^ a + 1 ∧
        (∃ q ∈ S, ordCompl[2] (1 + q) = 1 ∧ reaches r q) ∧
        ((1 + r).factorization 2 = 1 ∧ ∀ t ∈ S, reaches r t →
          t % 3 = 1 ∧ Odd ((1 + t).factorization 2) ∧
          (1 + t = 2 ^ ((1 + t).factorization 2) * ∏ d ∈ (1 + t).primeFactors.erase 2, d) ∧
          (∀ d ∈ (1 + t).primeFactors.erase 2, d ∈ S ∧ d < t ∧ (1 + t).factorization d = 1)) ∧
        (∃ t ∈ S, reaches r t ∧ 2 ≤ ((1 + t).primeFactors.erase 2).card) ∧
        m * (2 ^ E r - r) < r ∧ (∀ t ∈ S, reaches r t → m < t) ∧
        ((1 + r).primeFactors.erase 2).card = 1 ∧
        (r * ∏ t ∈ S.filter (reaches r), (1 + t) = 2 ^ E r * ∏ t ∈ S.filter (reaches r), t) ∧
        2 ≤ ((S.filter (reaches r)).filter (fun q => ordCompl[2] (1 + q) = 1)).card ∧
        (S.filter (reaches r)).card + 4 ≤ E r)).card ≤ L

/-- Ultra-tight branching seed roots with directly branching root (`2 ≤ ((1 + r).primeFactors.erase 2).card`). -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ m L : ℕ, 1 ≤ m ∧ ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = 2 * b * (∏ p ∈ S, p) →
      S.card ≤ a + 1 →
      let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p)
      let E := fun r : ℕ => ∑ t ∈ S.filter (reaches r), (1 + t).factorization 2
      (S.filter (fun r => r ∣ 2 ^ a + 1 ∧
        (∃ q ∈ S, ordCompl[2] (1 + q) = 1 ∧ reaches r q) ∧
        ((1 + r).factorization 2 = 1 ∧ ∀ t ∈ S, reaches r t →
          t % 3 = 1 ∧ Odd ((1 + t).factorization 2) ∧
          (1 + t = 2 ^ ((1 + t).factorization 2) * ∏ d ∈ (1 + t).primeFactors.erase 2, d) ∧
          (∀ d ∈ (1 + t).primeFactors.erase 2, d ∈ S ∧ d < t ∧ (1 + t).factorization d = 1)) ∧
        (∃ t ∈ S, reaches r t ∧ 2 ≤ ((1 + t).primeFactors.erase 2).card) ∧
        m * (2 ^ E r - r) < r ∧ (∀ t ∈ S, reaches r t → m < t) ∧
        2 ≤ ((1 + r).primeFactors.erase 2).card ∧
        (r * ∏ t ∈ S.filter (reaches r), (1 + t) = 2 ^ E r * ∏ t ∈ S.filter (reaches r), t) ∧
        2 ≤ ((S.filter (reaches r)).filter (fun q => ordCompl[2] (1 + q) = 1)).card ∧
        (S.filter (reaches r)).card + 4 ≤ E r)).card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R1_H2_R1.H2 := by
  intro h1 h2 c hc_odd hc_pow
  obtain ⟨m₁, L₁, hm₁, h₁⟩ := h1 c hc_odd hc_pow
  obtain ⟨m₂, L₂, hm₂, h₂⟩ := h2 c hc_odd hc_pow
  let M := max m₁ m₂
  have hM_pos : 1 ≤ M := le_trans hm₁ (le_max_left _ _)
  refine ⟨M + L₁ + L₂, ?_⟩
  intro a S b u ha hS4 hS_icc hpr bal hScard
  have h1_bound := h₁ a S ha hS4 hS_icc hpr bal hScard
  have h2_bound := h₂ a S ha hS4 hS_icc hpr bal hScard
  obtain ⟨_, hK0, hu_eq, _⟩ := factor_u_split hc_odd ha
  have bal' : (2 ^ a + 1) * (∏ p ∈ (2 ^ a * c).primeFactors.erase 2, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * (∏ p ∈ S, p) := by
    rw [← hu_eq]; exact bal
  let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p)
  let T : ℕ → Finset ℕ := fun r => S.filter (reaches r)
  let E : ℕ → ℕ := fun r => ∑ t ∈ T r, (1 + t).factorization 2
  have hF_card_le : ∀ F : Finset ℕ, F ⊆ S →
      (∀ r ∈ F, r ∣ 2 ^ a + 1 ∧
        (∃ q ∈ S, ordCompl[2] (1 + q) = 1 ∧ reaches r q) ∧
        ((1 + r).factorization 2 = 1 ∧ ∀ t ∈ S, reaches r t →
          t % 3 = 1 ∧ Odd ((1 + t).factorization 2) ∧
          (1 + t = 2 ^ ((1 + t).factorization 2) * ∏ d ∈ (1 + t).primeFactors.erase 2, d) ∧
          (∀ d ∈ (1 + t).primeFactors.erase 2, d ∈ S ∧ d < t ∧ (1 + t).factorization d = 1)) ∧
        (∃ t ∈ S, reaches r t ∧ 2 ≤ ((1 + t).primeFactors.erase 2).card)) →
      F.card ≤ M + L₁ + L₂ := by
    intro F hF_sub hF_mem
    have hF_prop : ∀ r ∈ F, r ∣ 2 ^ a + 1 ∧
        ∀ t ∈ S, reaches r t →
          t % 3 = 1 ∧ Odd ((1 + t).factorization 2) ∧
          (1 + t = 2 ^ ((1 + t).factorization 2) * ∏ d ∈ (1 + t).primeFactors.erase 2, d) ∧
          (∀ d ∈ (1 + t).primeFactors.erase 2, d ∈ S ∧ d < t ∧ (1 + t).factorization d = 1) := by
      intro r hr
      have hr' := hF_mem r hr
      exact ⟨hr'.1, hr'.2.2.1.2⟩
    let G := F.filter (fun r => r ≤ M * (2 ^ E r - r))
    have hglob : ∏ r ∈ G, 2 ^ E r < 2 * ∏ r ∈ G, r :=
      global_tree_product hc_odd ha hS_icc hpr bal hF_sub hF_prop (Finset.filter_subset _ _)
    have hG_bound : G.card < M :=
      bernoulli_tight_bound hM_pos (fun r hr => (hpr r (hF_sub (Finset.filter_subset _ _ hr))).1.pos) hglob
        (fun r hr => (Finset.mem_filter.mp hr).2)
    let F₁ := (F \ G).filter (fun r => ((1 + r).primeFactors.erase 2).card = 1)
    let F₂ := (F \ G).filter (fun r => 2 ≤ ((1 + r).primeFactors.erase 2).card)
    have hF_cover : F ⊆ G ∪ (F₁ ∪ F₂) := by
      intro r hrF
      by_cases hrG : r ∈ G
      · exact Finset.mem_union_left _ hrG
      · refine Finset.mem_union_right _ ?_
        have hrFG : r ∈ F \ G := Finset.mem_sdiff.mpr ⟨hrF, hrG⟩
        have hrS := hF_sub hrF
        have hr' := hF_mem r hrF
        have hdeg := root_deg_pos (Finset.mem_Icc.mp (hS_icc hrS)).1 (Finset.mem_Icc.mp (hS_icc hrS)).2
          hr'.2.2.1.1 (hr'.2.2.1.2 r hrS .refl).2.2.1
        by_cases hdeg1 : ((1 + r).primeFactors.erase 2).card = 1
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hrFG, hdeg1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrFG, by omega⟩)
    have htight_info : ∀ r ∈ F \ G,
        (r * ∏ t ∈ T r, (1 + t) = 2 ^ E r * ∏ t ∈ T r, t) ∧
        (∀ t ∈ S, reaches r t → M < t) ∧
        2 ≤ ((T r).filter (fun q => ordCompl[2] (1 + q) = 1)).card ∧
        (T r).card + 4 ≤ E r := by
      intro r hrFG
      obtain ⟨hrF, hrG⟩ := Finset.mem_sdiff.mp hrFG
      have hrS := hF_sub hrF
      have hr' := hF_mem r hrF
      have hstruct := tree_structure (by omega) hc_odd.pos.ne' hK0 hS_icc hpr bal'
        hrS hr'.1 hr'.2.2.1.2
      have hnotG : M * (2 ^ E r - r) < r := by
        by_contra! hle
        exact hrG (Finset.mem_filter.mpr ⟨hrF, hle⟩)
      have hlarge : ∀ t ∈ S, reaches r t → M < t := by
        intro t htS hrt
        have htT : t ∈ T r := Finset.mem_filter.mpr ⟨htS, hrt⟩
        have hrT : r ∈ T r := Finset.mem_filter.mpr ⟨hrS, .refl⟩
        exact tight_implies_all_large (fun s hs => (hpr s (Finset.filter_subset _ _ hs)).1.pos)
          hrT hstruct.2.2 hnotG t htT
      obtain ⟨t₀, ht₀S, hrt₀, ht₀_deg⟩ := hr'.2.2.2
      have hmer := two_mersenne_and_E_lower hS_icc (Finset.mem_filter.mpr ⟨hrS, .refl⟩)
        (Finset.filter_subset _ _) hstruct.1 hstruct.2.1
        (fun t ht => (hr'.2.2.1.2 t (Finset.filter_subset _ _ ht) (Finset.mem_filter.mp ht).2).2)
        ⟨t₀, Finset.mem_filter.mpr ⟨ht₀S, hrt₀⟩, ht₀_deg⟩
      exact ⟨hstruct.2.2, hlarge, hmer.1, hmer.2⟩
    have hF1_sub : F₁.card ≤ L₁ := by
      refine le_trans (Finset.card_le_card (filter_sub_of_imp F₁ S _ _
        (fun _ hx => hF_sub (Finset.sdiff_subset (Finset.mem_filter.mp hx).1)) ?_)) h1_bound
      intro r hr1
      obtain ⟨hrFG, hdeg1⟩ := Finset.mem_filter.mp hr1
      have hrF := Finset.sdiff_subset hrFG
      have hr' := hF_mem r hrF
      have hti := htight_info r hrFG
      have hm1_tight : m₁ * (2 ^ E r - r) < r := by
        have : r ∉ G := (Finset.mem_sdiff.mp hrFG).2
        have hM_tight : M * (2 ^ E r - r) < r := by
          by_contra! hle
          exact this (Finset.mem_filter.mpr ⟨hrF, hle⟩)
        have hle_mul : m₁ * (2 ^ E r - r) ≤ M * (2 ^ E r - r) :=
          Nat.mul_le_mul_right _ (le_max_left _ _)
        omega
      have hm1_large : ∀ t ∈ S, reaches r t → m₁ < t := fun t htS hrt =>
        lt_of_le_of_lt (le_max_left _ _) (hti.2.1 t htS hrt)
      refine ⟨hr'.1, hr'.2.1, hr'.2.2.1, hr'.2.2.2, ?_, hm1_large, hdeg1, ?_, ?_, ?_⟩
      · simpa only [filter_congr_inst] using hm1_tight
      · simpa only [filter_congr_inst] using hti.1
      · simpa only [filter_congr_inst] using hti.2.2.1
      · simpa only [filter_congr_inst] using hti.2.2.2
    have hF2_sub : F₂.card ≤ L₂ := by
      refine le_trans (Finset.card_le_card (filter_sub_of_imp F₂ S _ _
        (fun _ hx => hF_sub (Finset.sdiff_subset (Finset.mem_filter.mp hx).1)) ?_)) h2_bound
      intro r hr2
      obtain ⟨hrFG, hdeg2⟩ := Finset.mem_filter.mp hr2
      have hrF := Finset.sdiff_subset hrFG
      have hr' := hF_mem r hrF
      have hti := htight_info r hrFG
      have hm2_tight : m₂ * (2 ^ E r - r) < r := by
        have : r ∉ G := (Finset.mem_sdiff.mp hrFG).2
        have hM_tight : M * (2 ^ E r - r) < r := by
          by_contra! hle
          exact this (Finset.mem_filter.mpr ⟨hrF, hle⟩)
        have hle_mul : m₂ * (2 ^ E r - r) ≤ M * (2 ^ E r - r) :=
          Nat.mul_le_mul_right _ (le_max_right _ _)
        omega
      have hm2_large : ∀ t ∈ S, reaches r t → m₂ < t := fun t htS hrt =>
        lt_of_le_of_lt (le_max_right _ _) (hti.2.1 t htS hrt)
      refine ⟨hr'.1, hr'.2.1, hr'.2.2.1, hr'.2.2.2, ?_, hm2_large, hdeg2, ?_, ?_, ?_⟩
      · simpa only [filter_congr_inst] using hm2_tight
      · simpa only [filter_congr_inst] using hti.1
      · simpa only [filter_congr_inst] using hti.2.2.1
      · simpa only [filter_congr_inst] using hti.2.2.2
    have hcard : F.card ≤ G.card + (F₁.card + F₂.card) :=
      (Finset.card_le_card hF_cover).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    omega
  exact filter_card_le_of_forall hF_card_le

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R1_H2_R1_H2_R1

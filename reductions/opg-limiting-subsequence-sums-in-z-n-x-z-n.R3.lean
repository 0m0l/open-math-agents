import OMAStatements.S_opg_limiting_subsequence_sums_in_z_n_x_z_n

/-
Kneser stabilizer / period-subgroup decomposition reduction for the Bollobás–Leader
subsequence-sum conjecture in `ZMod n × ZMod n` (`R3`).

For a zero-free sequence `a : Fin (n - 1 + t) → ZMod n × ZMod n` (`1 ≤ n`, `t ≤ n - 1`),
let `Σ₀ := insert 0 (subseqSums a)`. We prove unconditionally:
1. `(subseqSums (special n t)).card + 1 ≤ n * (t + 1)` (eliminating `special n t`).
2. `Σ₀.card = (subseqSums a).card + 1` from `0 ∉ subseqSums a`.
3. The period/stabilizer set `{g | ∀ x, x ∈ Σ₀ ↔ x + g ∈ Σ₀}` forms an
   `AddSubgroup (ZMod n × ZMod n)` `K` with `0 < Nat.card K` that partitions `Σ₀` into
   disjoint `K`-cosets, yielding `Σ₀.card = Nat.card K * q` (so `Nat.card K ∣ Σ₀.card`).
4. The full-group stabilizer regime (`K = ⊤`, hence `Σ₀ = Finset.univ`) satisfies
   `n * (t + 1) ≤ n * n = Σ₀.card` unconditionally.

This splits the remaining open problem cleanly into two structural additive-combinatorics regimes:
- `H1`: Proper nontrivial stabilizer (`K ≠ ⊥`, `K ≠ ⊤`), phrased via the stabilizer order × coset count.
- `H2`: Aperiodic / trivial stabilizer (`K = ⊥`).
-/

namespace OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R3

open OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n (subseqSums special)

private lemma special_sum_coords (n t : ℕ) (I : Finset (Fin (n - 1 + t))) :
    ∑ i ∈ I, special n t i =
      (((I.filter fun i : Fin (n - 1 + t) => (i : ℕ) < n - 1).card : ZMod n),
       ((I.filter fun i : Fin (n - 1 + t) => ¬ ((i : ℕ) < n - 1)).card : ZMod n)) := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not I
    (fun i : Fin (n - 1 + t) => (i : ℕ) < n - 1) (special n t)).symm
  rw [hsplit]
  have h1 :
      ∑ i ∈ I.filter (fun i : Fin (n - 1 + t) => (i : ℕ) < n - 1), special n t i =
        (((I.filter fun i : Fin (n - 1 + t) => (i : ℕ) < n - 1).card : ZMod n), (0 : ZMod n)) := by
    have heq :
        ∑ i ∈ I.filter (fun i : Fin (n - 1 + t) => (i : ℕ) < n - 1), special n t i =
          ∑ _i ∈ I.filter (fun i : Fin (n - 1 + t) => (i : ℕ) < n - 1), ((1 : ZMod n), (0 : ZMod n)) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      simp [special, (Finset.mem_filter.mp hi).2]
    rw [heq, Finset.sum_const]
    ext <;> simp
  have h2 :
      ∑ i ∈ I.filter (fun i : Fin (n - 1 + t) => ¬ ((i : ℕ) < n - 1)), special n t i =
        ((0 : ZMod n), ((I.filter fun i : Fin (n - 1 + t) => ¬ ((i : ℕ) < n - 1)).card : ZMod n)) := by
    have heq :
        ∑ i ∈ I.filter (fun i : Fin (n - 1 + t) => ¬ ((i : ℕ) < n - 1)), special n t i =
          ∑ _i ∈ I.filter (fun i : Fin (n - 1 + t) => ¬ ((i : ℕ) < n - 1)), ((0 : ZMod n), (1 : ZMod n)) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      simp [special, (Finset.mem_filter.mp hi).2]
    rw [heq, Finset.sum_const]
    ext <;> simp
  rw [h1, h2]
  ext <;> simp

private lemma card_filter_lt_le (n t : ℕ) (I : Finset (Fin (n - 1 + t))) :
    (I.filter fun i : Fin (n - 1 + t) => (i : ℕ) < n - 1).card ≤ n - 1 := by
  have hcard :
      (I.filter fun i : Fin (n - 1 + t) => (i : ℕ) < n - 1).card =
        ((I.filter fun i : Fin (n - 1 + t) => (i : ℕ) < n - 1).image Fin.val).card :=
    (Finset.card_image_of_injective _ Fin.val_injective).symm
  rw [hcard]
  calc
    ((I.filter fun i : Fin (n - 1 + t) => (i : ℕ) < n - 1).image Fin.val).card
        ≤ (Finset.range (n - 1)).card := by
          refine Finset.card_le_card ?_
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    _ = n - 1 := Finset.card_range (n - 1)

private lemma card_filter_not_lt_le (n t : ℕ) (I : Finset (Fin (n - 1 + t))) :
    (I.filter fun i : Fin (n - 1 + t) => ¬ ((i : ℕ) < n - 1)).card ≤ t := by
  let S := I.filter fun i : Fin (n - 1 + t) => ¬ ((i : ℕ) < n - 1)
  have hcard : S.card = (S.image fun i : Fin (n - 1 + t) => (i : ℕ) - (n - 1)).card := by
    refine (Finset.card_image_of_injOn ?_).symm
    intro i hi j hj hij
    have hi' : ¬ ((i : ℕ) < n - 1) := (Finset.mem_filter.mp hi).2
    have hj' : ¬ ((j : ℕ) < n - 1) := (Finset.mem_filter.mp hj).2
    dsimp only at hij
    apply Fin.ext
    omega
  change S.card ≤ t
  rw [hcard]
  calc
    (S.image fun i : Fin (n - 1 + t) => (i : ℕ) - (n - 1)).card
        ≤ (Finset.range t).card := by
          refine Finset.card_le_card ?_
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
          have hi' : ¬ ((i : ℕ) < n - 1) := (Finset.mem_filter.mp hi).2
          have hlt : (i : ℕ) < n - 1 + t := i.isLt
          exact Finset.mem_range.mpr (by omega)
    _ = t := Finset.card_range t

private lemma zero_not_mem_subseqSums_special (n t : ℕ) (hn : 1 ≤ n) (ht : t ≤ n - 1) :
    0 ∉ subseqSums (special n t) := by
  intro h0
  unfold subseqSums at h0
  rcases Finset.mem_image.mp h0 with ⟨I, hI, hsum⟩
  have hne : I.Nonempty := (Finset.mem_filter.mp hI).2
  rw [special_sum_coords] at hsum
  have hfst : ((I.filter fun i : Fin (n - 1 + t) => (i : ℕ) < n - 1).card : ZMod n) = 0 :=
    congrArg Prod.fst hsum
  have hsnd : ((I.filter fun i : Fin (n - 1 + t) => ¬ ((i : ℕ) < n - 1)).card : ZMod n) = 0 :=
    congrArg Prod.snd hsum
  have hdvd1 : n ∣ (I.filter fun i : Fin (n - 1 + t) => (i : ℕ) < n - 1).card :=
    (ZMod.natCast_eq_zero_iff _ _).mp hfst
  have hdvd2 : n ∣ (I.filter fun i : Fin (n - 1 + t) => ¬ ((i : ℕ) < n - 1)).card :=
    (ZMod.natCast_eq_zero_iff _ _).mp hsnd
  have hlt1 : (I.filter fun i : Fin (n - 1 + t) => (i : ℕ) < n - 1).card < n :=
    lt_of_le_of_lt (card_filter_lt_le n t I) (by omega)
  have hlt2 : (I.filter fun i : Fin (n - 1 + t) => ¬ ((i : ℕ) < n - 1)).card < n :=
    lt_of_le_of_lt (le_trans (card_filter_not_lt_le n t I) ht) (by omega)
  have hz1 : (I.filter fun i : Fin (n - 1 + t) => (i : ℕ) < n - 1).card = 0 :=
    Nat.eq_zero_of_dvd_of_lt hdvd1 hlt1
  have hz2 : (I.filter fun i : Fin (n - 1 + t) => ¬ ((i : ℕ) < n - 1)).card = 0 :=
    Nat.eq_zero_of_dvd_of_lt hdvd2 hlt2
  rcases hne with ⟨i, hi⟩
  by_cases hlt : (i : ℕ) < n - 1
  · have hmem : i ∈ I.filter (fun j : Fin (n - 1 + t) => (j : ℕ) < n - 1) :=
      Finset.mem_filter.mpr ⟨hi, hlt⟩
    rw [Finset.card_eq_zero.mp hz1] at hmem
    exact Finset.notMem_empty i hmem
  · have hmem : i ∈ I.filter (fun j : Fin (n - 1 + t) => ¬ ((j : ℕ) < n - 1)) :=
      Finset.mem_filter.mpr ⟨hi, hlt⟩
    rw [Finset.card_eq_zero.mp hz2] at hmem
    exact Finset.notMem_empty i hmem

private lemma card_subseqSums_special_add_one_le (n t : ℕ) (hn : 1 ≤ n) (ht : t ≤ n - 1) :
    (subseqSums (special n t)).card + 1 ≤ n * (t + 1) := by
  have : NeZero n := ⟨by omega⟩
  have hnotmem := zero_not_mem_subseqSums_special n t hn ht
  rw [← Finset.card_insert_of_notMem hnotmem]
  let B : Finset (ZMod n × ZMod n) :=
    (Finset.univ : Finset (ZMod n)) ×ˢ ((Finset.range (t + 1)).image (Nat.cast : ℕ → ZMod n))
  have hsub : insert 0 (subseqSums (special n t)) ⊆ B := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · refine Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos t), by simp⟩
    · unfold subseqSums at hx
      rcases Finset.mem_image.mp hx with ⟨I, _hI, rfl⟩
      rw [special_sum_coords]
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩
      refine Finset.mem_image.mpr ⟨_, ?_, rfl⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (card_filter_not_lt_le n t I))
  calc
    (insert 0 (subseqSums (special n t))).card ≤ B.card := Finset.card_le_card hsub
    _ = (Finset.univ : Finset (ZMod n)).card *
          ((Finset.range (t + 1)).image (Nat.cast : ℕ → ZMod n)).card := Finset.card_product _ _
    _ ≤ n * (t + 1) := by
          rw [Finset.card_univ, ZMod.card]
          exact Nat.mul_le_mul_left n (le_trans Finset.card_image_le (by rw [Finset.card_range]))

private lemma card_insert_zero_subseqSums {n t : ℕ}
    {a : Fin (n - 1 + t) → ZMod n × ZMod n} (ha : 0 ∉ subseqSums a) :
    (insert 0 (subseqSums a)).card = (subseqSums a).card + 1 :=
  Finset.card_insert_of_notMem ha

private lemma stabilizer_subgroup_coset_decomp {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (S : Finset G) :
    ∃ K : AddSubgroup G,
      (∀ g, g ∈ K ↔ ∀ x, x ∈ S ↔ x + g ∈ S) ∧
      0 < Nat.card K ∧
      ∃ q : ℕ, S.card = Nat.card K * q := by
  classical
  let K : AddSubgroup G :=
    { carrier := {g : G | ∀ x : G, x ∈ S ↔ x + g ∈ S}
      zero_mem' := fun x => by simp
      add_mem' := fun {a b} ha hb x => by
        rw [ha x, hb (x + a), add_assoc]
      neg_mem' := fun {a} ha x => by
        simpa [neg_add_cancel_right] using (ha (x + -a)).symm }
  refine ⟨K, fun _ => Iff.rfl, ?_, (S.image (QuotientAddGroup.mk' K)).card, ?_⟩
  · rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨⟨0, K.zero_mem⟩⟩
  · let π := QuotientAddGroup.mk' K
    have hfib : S.card = ∑ c ∈ S.image π, (S.filter fun x => π x = c).card :=
      Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem π hx)
    have hconst : ∀ c ∈ S.image π, (S.filter fun x => π x = c).card = Fintype.card K := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨x₀, hx₀, rfl⟩
      have hset :
          (S.filter fun x => π x = π x₀) = Finset.univ.image (fun g : K => x₀ + (g : G)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_hxS, hπ⟩
          have hdiff : -x₀ + x ∈ K := QuotientAddGroup.eq.mp hπ.symm
          refine ⟨⟨-x₀ + x, hdiff⟩, ?_⟩
          simp
        · rintro ⟨g, rfl⟩
          refine ⟨(g.2 x₀).mp hx₀, ?_⟩
          have hg0 : π (g : G) = 0 := (QuotientAddGroup.eq_zero_iff (g : G)).mpr g.2
          rw [map_add, hg0, add_zero]
      rw [hset]
      have hinj : Function.Injective (fun g : K => x₀ + (g : G)) := by
        intro g₁ g₂ h
        exact Subtype.ext (add_left_cancel h)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    rw [hfib, Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
      Nat.card_eq_fintype_card, mul_comm]

private lemma full_stabilizer_bound (n t : ℕ) (hn : 1 ≤ n) (ht : t ≤ n - 1)
    (S : Finset (ZMod n × ZMod n)) (h0 : 0 ∈ S) (hfull : ∀ g, ∀ x, x ∈ S ↔ x + g ∈ S) :
    n * (t + 1) ≤ S.card := by
  have : NeZero n := ⟨by omega⟩
  have huniv : S = Finset.univ := by
    ext y
    simp only [Finset.mem_univ, iff_true]
    simpa using (hfull y 0).mp h0
  rw [huniv, Finset.card_univ, Fintype.card_prod, ZMod.card]
  exact Nat.mul_le_mul_left n (by omega)

def H1 : Prop :=
  ∀ n t : ℕ, 1 ≤ n → t ≤ n - 1 →
    ∀ a : Fin (n - 1 + t) → ZMod n × ZMod n,
      0 ∉ subseqSums a →
      ∀ K : AddSubgroup (ZMod n × ZMod n),
        (∀ g, g ∈ K ↔ ∀ x, x ∈ insert 0 (subseqSums a) ↔ x + g ∈ insert 0 (subseqSums a)) →
        K ≠ ⊥ → K ≠ ⊤ →
        ∀ q : ℕ, (insert 0 (subseqSums a)).card = Nat.card K * q →
          n * (t + 1) ≤ Nat.card K * q

def H2 : Prop :=
  ∀ n t : ℕ, 1 ≤ n → t ≤ n - 1 →
    ∀ a : Fin (n - 1 + t) → ZMod n × ZMod n,
      0 ∉ subseqSums a →
      (∀ g : ZMod n × ZMod n,
        (∀ x, x ∈ insert 0 (subseqSums a) ↔ x + g ∈ insert 0 (subseqSums a)) → g = 0) →
      n * (t + 1) ≤ (insert 0 (subseqSums a)).card

theorem main : H1 → H2 → type_of% @OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n.main := by
  intro h1 h2 n t hn ht a ha
  have : NeZero n := ⟨by omega⟩
  have hspec := card_subseqSums_special_add_one_le n t hn ht
  have hins := card_insert_zero_subseqSums ha
  suffices hbound : n * (t + 1) ≤ (insert 0 (subseqSums a)).card by omega
  obtain ⟨K, hK, _hKpos, q, hq⟩ := stabilizer_subgroup_coset_decomp (insert 0 (subseqSums a))
  by_cases htop : K = ⊤
  · apply full_stabilizer_bound n t hn ht (insert 0 (subseqSums a)) (Finset.mem_insert_self _ _)
    intro g
    exact (hK g).mp (htop ▸ trivial)
  · by_cases hbot : K = ⊥
    · apply h2 n t hn ht a ha
      intro g hg
      have hmem : g ∈ K := (hK g).mpr hg
      rw [hbot] at hmem
      exact AddSubgroup.mem_bot.mp hmem
    · rw [hq]
      exact h1 n t hn ht a ha K hK hbot htop q hq

end OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R3

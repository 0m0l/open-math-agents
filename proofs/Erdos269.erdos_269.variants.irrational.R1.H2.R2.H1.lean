import OMAReductions.R_Erdos269_erdos_269_variants_irrational_R1_H2_R2

/-!
Write B = 2^|P|. Each smooth number below X² is the product of the square
of a smooth number below X and a squarefree product from P. Thus if X = a k,
the first B*k terms include all smooth numbers below X². In particular they
include X times each of the first k terms, giving a multiplicative LCM bound.
-/

open Erdos269 Finset

namespace SmoothTail

variable {P : Finset ℕ}

private lemma infinite_smooth {p : ℕ} (hp : p.Prime) (h : p ∈ P) :
    (Set.ofPred (HasPrimeFactorsIn P)).Infinite := by
  apply (Set.infinite_range_of_injective (pow_right_strictMono₀ hp.one_lt).injective).mono
  rintro _ ⟨e, rfl⟩
  refine ⟨pow_pos hp.pos e, fun q hq hd => ?_⟩
  rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)]

variable (hi : (Set.ofPred (HasPrimeFactorsIn P)).Infinite)
include hi

private lemma term_smooth (i : ℕ) : HasPrimeFactorsIn P (a P i) :=
  Nat.nth_mem_of_infinite hi i

private lemma lcm_pos (n : ℕ) : 0 < partialLcm P n :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i _ => (term_smooth hi i).1.ne')

private lemma square_bound (k : ℕ) :
    a P k ^ 2 ≤ a P (2 ^ P.card * k) := by
  have ha : StrictMono (a P) := Nat.nth_strictMono hi
  let m := 2 ^ P.card * k
  let encode : Finset ℕ × ℕ → ℕ := fun x => a P x.2 ^ 2 * ∏ p ∈ x.1, p
  by_contra! h
  have hsub : (range (m + 1)).image (a P) ⊆ (P.powerset ×ˢ range k).image encode := by
    intro x hx
    obtain ⟨i, him, rfl⟩ := mem_image.mp hx
    have hlt : a P i < a P k ^ 2 :=
      (ha.monotone (Nat.le_of_lt_succ (mem_range.mp him))).trans_lt h
    obtain ⟨hxpos, hxf⟩ := term_smooth hi i
    obtain ⟨d, b, _, hb, he, hd⟩ := Nat.sq_mul_squarefree_of_pos hxpos
    have hdvd : d ∣ a P i := Dvd.intro_left _ he
    have hsq : b ^ 2 ∣ a P i := ⟨d, he.symm⟩
    have hbdiv : b ∣ a P i := dvd_trans (by rw [sq]; exact dvd_mul_right _ _) hsq
    have hbf : HasPrimeFactorsIn P b :=
      ⟨hb, fun p hp hpb => hxf p hp (hpb.trans hbdiv)⟩
    obtain ⟨j, hj⟩ : ∃ j, a P j = b := Nat.subset_range_nth (p := HasPrimeFactorsIn P) hbf
    have hjk : j < k := by
      by_contra! hkj
      have hle : a P k ≤ b := hj ▸ ha.monotone hkj
      exact hlt.not_ge ((Nat.pow_le_pow_left hle 2).trans (Nat.le_of_dvd hxpos hsq))
    refine mem_image.mpr ⟨(d.primeFactors, j), mem_product.mpr
      ⟨mem_powerset.mpr ?_, mem_range.mpr hjk⟩, ?_⟩
    · intro p hp
      obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
      exact hxf p hpp (hpd.trans hdvd)
    · change a P j ^ 2 * (∏ p ∈ d.primeFactors, p) = a P i
      rw [hj, Nat.prod_primeFactors_of_squarefree hd, he]
  have hc := (card_le_card hsub).trans card_image_le
  rw [card_image_of_injective _ ha.injective, card_range, card_product,
    card_powerset, card_range] at hc
  exact Nat.not_succ_le_self m hc

private lemma lcm_growth {n k : ℕ} (hn : n < k) :
    k * partialLcm P n ≤ partialLcm P (2 ^ P.card * k) := by
  have ha : StrictMono (a P) := Nat.nth_strictMono hi
  let m := 2 ^ P.card * k
  have hk := term_smooth hi k
  have hmul (i : ℕ) (hi' : i < k) : a P k * a P i ∣ partialLcm P m := by
    have h := term_smooth hi i
    have hf : HasPrimeFactorsIn P (a P k * a P i) := by
      refine ⟨Nat.mul_pos hk.1 h.1, fun p hp hd => ?_⟩
      exact (hp.dvd_mul.mp hd).elim (hk.2 p hp) (h.2 p hp)
    obtain ⟨j, hj⟩ : ∃ j, a P j = a P k * a P i :=
      Nat.subset_range_nth (p := HasPrimeFactorsIn P) hf
    have hjm : j < m := by
      apply ha.lt_iff_lt.mp
      rw [hj]
      apply lt_of_lt_of_le _ (square_bound hi k)
      rw [sq]
      exact Nat.mul_lt_mul_of_pos_left (ha hi') hk.1
    rw [← hj]
    exact Finset.dvd_lcm (mem_range.mpr hjm)
  refine (Nat.mul_le_mul_right _ (show k ≤ a P k from ha.id_le k)).trans ?_
  apply Nat.le_of_dvd (lcm_pos hi m)
  have hd : a P k ∣ partialLcm P m :=
    (dvd_mul_right _ _).trans (hmul n hn)
  obtain ⟨q, hq⟩ := hd
  rw [hq, Nat.mul_dvd_mul_iff_left hk.1]
  apply Finset.lcm_dvd
  intro i him
  apply Nat.dvd_of_mul_dvd_mul_left hk.1
  rw [← hq]
  exact hmul i ((mem_range.mp him).trans hn)

end SmoothTail

namespace SmoothTail

/-- For a block ending at m = B*(n+K), its normalized cost is at most m.
Growth by K makes the inductive bound for the remaining tail at most m+K. -/
private lemma finite_bound (L S : ℕ → ℝ) (B K : ℕ) (hB : 0 < B) (hK : K = 2 * B + 2)
    (hpos : ∀ i, 0 < L i) (hS : Monotone S)
    (hblock : ∀ n m, n ≤ m → L n * (S m - S n) ≤ m)
    (hgrow : ∀ n, (K : ℝ) * L n ≤ L (B * (n + K))) (n t : ℕ) :
    L n * (S t - S n) ≤ (K : ℝ) * (n + (K : ℝ)) := by
  have hk : 0 < K := by omega
  suffices ∀ d n t : ℕ, t ≤ n + d →
      L n * (S t - S n) ≤ (K : ℝ) * (n + (K : ℝ)) from
    this t n t (by omega)
  intro d
  induction d with
  | zero =>
    intro n t ht
    exact (mul_nonpos_of_nonneg_of_nonpos (hpos n).le
      (sub_nonpos.mpr (hS (by omega : t ≤ n)))).trans (by positivity)
  | succ d ih =>
    intro n t ht
    let m := B * (n + K)
    have hnm : n < m :=
      (Nat.lt_add_of_pos_right hk).trans_le (Nat.le_mul_of_pos_left _ hB)
    let u := max m t
    have hmu : m ≤ u := le_max_left _ _
    have htu : t ≤ u := le_max_right _ _
    have hu : u ≤ m + d := max_le (by omega) (by omega)
    have htail : L n * (S u - S m) ≤ (m : ℝ) + K := by
      apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < K by exact_mod_cast hk)).mp
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (hgrow n) (sub_nonneg.mpr (hS hmu))).trans
        (ih m u hu)
    have budget : m + (m + K) ≤ K * (n + K) := by
      unfold m
      rw [show K * (n + K) = 2 * (B * (n + K)) + 2 * (n + K) by rw [hK]; ring]
      omega
    calc
      L n * (S t - S n) ≤ L n * (S u - S n) :=
        mul_le_mul_of_nonneg_left (sub_le_sub (hS htu) le_rfl) (hpos n).le
      _ = L n * (S m - S n) + L n * (S u - S m) := by ring
      _ ≤ (m : ℝ) + (m + (K : ℝ)) := add_le_add (hblock n m hnm.le) htail
      _ ≤ (K : ℝ) * (n + (K : ℝ)) := by exact_mod_cast budget

private lemma block_bound (L : ℕ → ℝ) (hpos : ∀ i, 0 < L i) (hmono : Monotone L)
    (n m : ℕ) (hn : n ≤ m) :
    L n * ((∑ i ∈ range m, 1 / L i) - ∑ i ∈ range n, 1 / L i) ≤ m := by
  rw [← sum_Ico_eq_sub _ hn, Finset.mul_sum]
  calc
    _ ≤ ∑ _i ∈ Ico n m, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [mul_one_div, div_le_one (hpos i)]
      exact hmono (mem_Ico.mp hi).1
    _ = ((m - n : ℕ) : ℝ) := by simp [Nat.card_Ico]
    _ ≤ m := by exact_mod_cast Nat.sub_le m n

end SmoothTail

open SmoothTail

theorem OMA.solution : OMA.R_Erdos269_erdos_269_variants_irrational_R1_H2_R2.H1 := by
  intro P hp hc
  obtain ⟨p, hpP⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
  have hi := infinite_smooth (hp p hpP) hpP
  let B := 2 ^ P.card
  let K := 2 * B + 2
  let L : ℕ → ℝ := fun i => partialLcm P i
  let f : ℕ → ℝ := fun i => 1 / L i
  let S : ℕ → ℝ := fun n => ∑ i ∈ range n, f i
  have hpos (i : ℕ) : 0 < L i := Nat.cast_pos.mpr (lcm_pos hi i)
  have hmono : Monotone L := by
    intro i j hij
    exact Nat.cast_le.mpr (Nat.le_of_dvd (lcm_pos hi j)
      (Finset.lcm_mono (range_mono hij)))
  have hf (i : ℕ) : 0 ≤ f i := (one_div_pos.mpr (hpos i)).le
  have hS : Monotone S := by
    intro i j hij
    exact Finset.sum_le_sum_of_subset_of_nonneg (range_mono hij) (fun k _ _ => hf k)
  have hgrow (n : ℕ) : (K : ℝ) * L n ≤ L (B * (n + K)) := by
    have hk : 0 < K := by unfold K; omega
    have hg := lcm_growth hi (show n < n + K by omega)
    have h := (Nat.mul_le_mul_right (partialLcm P n) (show K ≤ n + K by omega)).trans hg
    dsimp [L, B]
    exact_mod_cast h
  have bound := finite_bound L S B K (by unfold B; positivity) rfl hpos hS
    (block_bound L hpos hmono) hgrow
  have hsum : Summable f := by
    apply summable_of_sum_range_le hf (c := (K : ℝ) * K)
    intro t
    have h := bound 0 t
    have hL : L 0 = 1 := by simp [L, partialLcm]
    have hs : S 0 = 0 := by simp [S]
    simpa only [hL, hs, sub_zero, one_mul, Nat.cast_zero, zero_add] using h
  refine ⟨K * K, fun n => ⟨lcm_pos hi n, ?_, ?_⟩⟩
  · exact mul_nonneg (hpos n).le (sub_nonneg.mpr (hsum.sum_le_tsum (range n) (fun i _ => hf i)))
  · have hlim : L n * ((∑' i, f i) - S n) ≤ (K : ℝ) * (n + (K : ℝ)) :=
      le_of_tendsto' ((hsum.hasSum.tendsto_sum_nat.sub_const (S n)).const_mul (L n)) (bound n)
    apply hlim.trans
    rw [Nat.cast_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [mul_add, mul_one]
    exact add_le_add_left (le_mul_of_one_le_left (Nat.cast_nonneg n)
      (by exact_mod_cast (show 1 ≤ K by unfold K; omega))) _

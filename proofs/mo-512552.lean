import OMAStatements.S_mo_512552
import Mathlib

/-!
# Normal-subgroup density

The group is a product of a localized integer lattice and a generalized
dihedral group. The excluded primes separate its finite-index subgroups
into products. Triangular lattice bases and reflection cosets give
the two counting functions. A finite prefix of consecutive primes and
a sparse tail from Bertrand’s postulate realize every positive ratio
at most one. The infinite dihedral group gives the endpoint zero.
-/


open Filter
open scoped BigOperators Topology

namespace WeightedSelection

structure WeightSequence where
  weight : ℕ → ℝ
  pos : ∀ n, 0 < weight n
  le_one : ∀ n, weight n ≤ 1
  antitone : Antitone weight
  summable : Summable weight
  half : ∀ n, weight n / 2 ≤ weight (n + 1)

private theorem tail_ge (w : WeightSequence) (n : ℕ) :
    w.weight n ≤ ∑' k : ℕ, w.weight (n + 1 + k) := by
  have hterm (k : ℕ) :
      w.weight n / 2 * (1 / 2 : ℝ) ^ k ≤ w.weight (n + 1 + k) := by
    induction k with
    | zero => simpa using w.half n
    | succ k ih =>
      change w.weight n / 2 * (1 / 2 : ℝ) ^ (k + 1) ≤ w.weight (n + 1 + k + 1)
      calc
        _ = (w.weight n / 2 * (1 / 2 : ℝ) ^ k) / 2 := by rw [pow_succ]; ring
        _ ≤ w.weight (n + 1 + k) / 2 := div_le_div_of_nonneg_right ih (by norm_num)
        _ ≤ _ := w.half _
  have hg : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ k) 2 := by
    have hh := hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    rw [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] at hh
    exact hh
  have hs : HasSum (fun k : ℕ => w.weight n / 2 * (1 / 2 : ℝ) ^ k)
      (w.weight n) := by
    simpa only [div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
      hg.mul_left (w.weight n / 2)
  have ht := w.summable.comp_injective
    (i := fun k : ℕ => n + 1 + k) (fun _ _ h => Nat.add_left_cancel h)
  calc
    w.weight n = ∑' k : ℕ, w.weight n / 2 * (1 / 2 : ℝ) ^ k := hs.tsum_eq.symm
    _ ≤ _ := hs.summable.tsum_le_tsum hterm ht

noncomputable def masked (f : ℕ → ℝ) (S : Set ℕ) (n : ℕ) : ℝ := by
  classical
  exact if n ∈ S then f n else 0

private theorem masked_nonneg {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (S : Set ℕ) (n : ℕ) :
    0 ≤ masked f S n := by
  unfold masked
  split <;> simp [hf]

private theorem masked_le {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (S : Set ℕ) (n : ℕ) :
    masked f S n ≤ f n := by
  unfold masked
  split <;> simp [hf]

theorem summable_masked {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hs : Summable f) (S : Set ℕ) :
    Summable (masked f S) :=
  hs.of_nonneg_of_le (masked_nonneg hf S) (masked_le hf S)

noncomputable def factorProduct (f : ℕ → ℝ) (S : Set ℕ) : ℝ :=
  ∏' n : ℕ, (1 + masked f S n)

private theorem multipliable_factors {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hs : Summable f)
    (S : Set ℕ) : Multipliable fun n => 1 + masked f S n :=
  Real.multipliable_one_add_of_summable (summable_masked hf hs S)

private theorem factorProduct_limit {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hs : Summable f)
    (S : Set ℕ) : Tendsto (fun n : ℕ => ∏ k ∈ Finset.range n, (1 + masked f S k))
      atTop (𝓝 (factorProduct f S)) :=
  (multipliable_factors hf hs S).hasProd.tendsto_prod_nat

private theorem factorProduct_ge_one {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hs : Summable f)
    (S : Set ℕ) : 1 ≤ factorProduct f S :=
  ge_of_tendsto' (factorProduct_limit hf hs S) fun _ =>
    Finset.one_le_prod fun k _ => le_add_of_nonneg_right (masked_nonneg hf S k)

private theorem factorProduct_union {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hs : Summable f)
    {S T : Set ℕ} (hd : Disjoint S T) :
    factorProduct f (S ∪ T) = factorProduct f S * factorProduct f T := by
  classical
  unfold factorProduct
  rw [← (multipliable_factors hf hs S).tprod_mul (multipliable_factors hf hs T)]
  congr 1
  funext n
  by_cases hS : n ∈ S
  · have hT : n ∉ T := fun ht => Set.disjoint_left.mp hd hS ht
    simp [masked, hS, hT]
  · by_cases hT : n ∈ T <;> simp [masked, hS, hT]

private theorem factorProduct_finset (f : ℕ → ℝ) (s : Finset ℕ) :
    factorProduct f (s : Set ℕ) = ∏ n ∈ s, (1 + f n) := by
  classical
  unfold factorProduct
  rw [tprod_eq_prod (s := s) (fun n hn => by simp [masked, hn])]
  exact Finset.prod_congr rfl (fun n hn => by simp [masked, hn])

private theorem sum_le_prod_sub_one (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (s : Finset ℕ) :
    (∑ n ∈ s, f n) ≤ (∏ n ∈ s, (1 + f n)) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.prod_insert hk]
    have hone : 1 ≤ ∏ n ∈ s, (1 + f n) :=
      Finset.one_le_prod (fun n _ => le_add_of_nonneg_right (hf n))
    have hmul := mul_le_mul_of_nonneg_left hone (hf k)
    nlinarith

private theorem factorProduct_ge_sum {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hs : Summable f)
    (S : Set ℕ) : (∑' n : ℕ, masked f S n) ≤ factorProduct f S - 1 :=
  le_of_tendsto_of_tendsto' (summable_masked hf hs S).hasSum.tendsto_sum_nat
    ((factorProduct_limit hf hs S).sub tendsto_const_nhds)
    (fun _ => sum_le_prod_sub_one _ (masked_nonneg hf S) _)

private theorem prod_sq_factors_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hf' : ∀ n, f n ≤ 1) (s : Finset ℕ) :
    (∏ n ∈ s, (1 + f n ^ 2)) ≤ ∏ n ∈ s, (1 + f n) := by
  refine Finset.prod_le_prod (fun n _ => by positivity) (fun n _ => ?_)
  have hn := mul_le_mul_of_nonneg_left (hf' n) (hf n)
  nlinarith

private theorem square_product_deficit_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hf' : ∀ n, f n ≤ 1) {c : ℝ} (hc : ∀ n, f n ≤ c) (s : Finset ℕ) :
    (∏ n ∈ s, (1 + f n ^ 2)) - 1 ≤ c * ((∏ n ∈ s, (1 + f n)) - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.prod_insert hk]
    have hc0 := (hf k).trans (hc k)
    have hsq : f k ^ 2 ≤ c * f k := by
      simpa only [pow_two] using mul_le_mul_of_nonneg_right (hc k) (hf k)
    have hnonneg : 0 ≤ ∏ n ∈ s, (1 + f n) :=
      Finset.prod_nonneg fun n _ => add_nonneg zero_le_one (hf n)
    have hmul := mul_le_mul (prod_sq_factors_le f hf hf' s) hsq (sq_nonneg (f k)) hnonneg
    nlinarith

noncomputable def squared (w : WeightSequence) (n : ℕ) : ℝ := w.weight n ^ 2

private theorem summable_squared (w : WeightSequence) : Summable (squared w) := by
  apply w.summable.of_nonneg_of_le (fun n => sq_nonneg _)
  intro n
  have hm := mul_le_mul_of_nonneg_right (w.le_one n) (w.pos n).le
  simpa [squared, pow_two] using hm

noncomputable def Y (w : WeightSequence) (S : Set ℕ) := factorProduct w.weight S
noncomputable def X (w : WeightSequence) (S : Set ℕ) := factorProduct (squared w) S

private theorem x_ge_one (w : WeightSequence) (S : Set ℕ) : 1 ≤ X w S :=
  factorProduct_ge_one (fun n => sq_nonneg (w.weight n)) (summable_squared w) S

private theorem masked_square (w : WeightSequence) (S : Set ℕ) (n : ℕ) :
    masked (squared w) S n = masked w.weight S n ^ 2 := by
  classical
  by_cases h : n ∈ S <;> simp [masked, squared, h]

private theorem x_le_y (w : WeightSequence) (S : Set ℕ) : X w S ≤ Y w S := by
  apply le_of_tendsto_of_tendsto'
    (factorProduct_limit (f := squared w)
      (fun n => sq_nonneg (w.weight n)) (summable_squared w) S)
    (factorProduct_limit (fun n => (w.pos n).le) w.summable S)
  intro n
  simp_rw [masked_square]
  exact prod_sq_factors_le _ (masked_nonneg (fun k => (w.pos k).le) S)
    (fun k => (masked_le (fun j => (w.pos j).le) S k).trans (w.le_one k)) _

private theorem x_sub_one_le (w : WeightSequence) (S : Set ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ n ∈ S, w.weight n ≤ c) :
    X w S - 1 ≤ c * (Y w S - 1) := by
  classical
  apply le_of_tendsto_of_tendsto'
    ((factorProduct_limit (f := squared w)
      (fun n => sq_nonneg (w.weight n)) (summable_squared w) S).sub
      tendsto_const_nhds)
    ((factorProduct_limit (fun n => (w.pos n).le) w.summable S).sub
      tendsto_const_nhds |>.const_mul c)
  intro n
  simp_rw [masked_square]
  refine square_product_deficit_le _ (masked_nonneg (fun k => (w.pos k).le) S)
    (fun k => (masked_le (fun j => (w.pos j).le) S k).trans (w.le_one k))
    (fun k => ?_) _
  by_cases hk : k ∈ S <;> simp [masked, hk, hc, hbound]

private theorem y_tail_ge (w : WeightSequence) (n : ℕ) : w.weight n ≤ Y w (Set.Ici (n + 1)) - 1 := by
  have hs := w.summable.comp_injective
    (i := fun k : ℕ => n + 1 + k) (fun _ _ h => Nat.add_left_cancel h)
  calc
    w.weight n ≤ ∑' k : ℕ, w.weight (n + 1 + k) := tail_ge w n
    _ ≤ ∑' k : ℕ, masked w.weight (Set.Ici (n + 1)) k := by
      refine Summable.tsum_le_tsum_of_inj (fun k : ℕ => n + 1 + k)
        (fun _ _ h => Nat.add_left_cancel h)
        (fun k _ => masked_nonneg (fun j => (w.pos j).le) _ k) ?_ hs
        (summable_masked (fun j => (w.pos j).le) w.summable _)
      intro k
      simp [masked]
    _ ≤ Y w (Set.Ici (n + 1)) - 1 :=
      factorProduct_ge_sum (fun j => (w.pos j).le) w.summable _

private theorem factorProduct_family_limit {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hs : Summable f) {A : ℕ → Set ℕ} {S : Set ℕ}
    (hS : ∀ k, ∀ᶠ n in atTop, (k ∈ A n ↔ k ∈ S)) :
    Tendsto (fun n => factorProduct f (A n)) atTop (𝓝 (factorProduct f S)) := by
  classical
  unfold factorProduct
  apply tendsto_tprod_one_add_of_dominated_convergence hs
  · intro k
    apply tendsto_const_nhds.congr'
    filter_upwards [hS k] with n hn
    simp [masked, hn]
  · exact Eventually.of_forall (fun n k => by
      rw [Real.norm_eq_abs, abs_of_nonneg (masked_nonneg hf _ _)]
      exact masked_le hf _ _)


noncomputable def potential (w : WeightSequence) (q : ℝ) (S : Set ℕ) : ℝ := Y w S - q * X w S

private theorem potential_union_delta (w : WeightSequence) (q : ℝ) {S T : Set ℕ} (hST : Disjoint S T) :
    potential w q (S ∪ T) - potential w q S =
      Y w S * (Y w T - 1) - q * X w S * (X w T - 1) := by
  unfold potential X Y
  rw [factorProduct_union (fun n => (w.pos n).le) w.summable hST,
    factorProduct_union (f := squared w)
      (fun n => sq_nonneg (w.weight n)) (summable_squared w) hST]
  ring

theorem potential_mono (w : WeightSequence) {q : ℝ} (hq : 0 ≤ q)
    (hb : q * w.weight 0 ≤ 1) : Monotone (potential w q) := by
  intro S T hST
  let U := T \ S
  have hdisj : Disjoint S U := by
    rw [Set.disjoint_left]
    exact fun _ hx hu => hu.2 hx
  have heq : S ∪ U = T := Set.union_sdiff_cancel hST
  have hxS := x_ge_one w S
  have hxyS := x_le_y w S
  have hxU := x_ge_one w U
  have hxyU := x_le_y w U
  have hdy : 0 ≤ Y w U - 1 := by linarith
  have hqx : 0 ≤ q * X w S := mul_nonneg hq (by linarith)
  have hdeficit := x_sub_one_le w U (w.pos 0).le
    (fun k _ => w.antitone (Nat.zero_le k))
  have hmul := mul_le_mul_of_nonneg_left hdeficit hqx
  have hbd : q * X w S * w.weight 0 ≤ Y w S := by
    calc
      _ = (q * w.weight 0) * X w S := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hb (by linarith)).trans (by simpa)
  have hmul' := mul_le_mul_of_nonneg_right hbd hdy
  have hdelta := potential_union_delta w q hdisj
  rw [heq] at hdelta
  nlinarith only [hdelta, hmul, hmul']

private theorem prime_gap_filled (w : WeightSequence) {q : ℝ} (hq : 0 ≤ q)
    (hb : q * w.weight 0 ≤ 1) (n : ℕ) (A : Set ℕ) (hA : A ⊆ Set.Iio n) :
    potential w q (insert n A) ≤ potential w q (A ∪ Set.Ici (n + 1)) := by
  classical
  have hd : Disjoint A (Set.Ici (n + 1)) := by
    rw [Set.disjoint_left]
    intro k hk hkt
    have hkn : k < n := hA hk
    have hkn' : n + 1 ≤ k := hkt
    omega
  have hd' : Disjoint A ({n} : Set ℕ) := by
    rw [Set.disjoint_left]
    intro k hk hkt
    have hkn : k < n := hA hk
    have he : k = n := hkt
    omega
  let u := w.weight n
  have h0 : 0 ≤ u := (w.pos n).le
  have hx := x_ge_one w A
  have hxy := x_le_y w A
  have hqu : q * u ≤ 1 :=
    (mul_le_mul_of_nonneg_left (w.antitone (Nat.zero_le n)) hq).trans hb
  have hc : q * X w A * u ≤ Y w A := by
    calc
      _ = (q * u) * X w A := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hqu (by linarith)).trans (by simpa)
  have htailX : X w (Set.Ici (n + 1)) - 1 ≤ u * (Y w (Set.Ici (n + 1)) - 1) :=
    x_sub_one_le w _ h0 (fun k hk => w.antitone (by
      have : n + 1 ≤ k := hk
      omega))
  have htailY : u ≤ Y w (Set.Ici (n + 1)) - 1 := y_tail_ge w n
  have hmulX := mul_le_mul_of_nonneg_left htailX
    (mul_nonneg hq (by linarith : 0 ≤ X w A))
  have hmulY := mul_le_mul_of_nonneg_left htailY (sub_nonneg.mpr hc)
  have hsY : Y w ({n} : Set ℕ) = 1 + u := by
    simpa [Y, u] using factorProduct_finset w.weight {n}
  have hsX : X w ({n} : Set ℕ) = 1 + u ^ 2 := by
    simpa [X, squared, u] using factorProduct_finset (squared w) {n}
  have hincrement := potential_union_delta w q hd
  have hincrement' := potential_union_delta w q hd'
  rw [hsY, hsX, Set.union_singleton] at hincrement'
  nlinarith

private noncomputable def chosenPrefix (w : WeightSequence) (q target : ℝ) : ℕ → Set ℕ
  | 0 => ∅
  | n + 1 => by
      classical
      exact if potential w q (insert n (chosenPrefix w q target n)) ≤ target then
        insert n (chosenPrefix w q target n) else chosenPrefix w q target n

private theorem chosenPrefix_mono (w : WeightSequence) (q target : ℝ) : Monotone (chosenPrefix w q target) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [chosenPrefix]
  split
  · exact Set.subset_insert _ _
  · exact subset_rfl

private theorem chosenPrefix_below (w : WeightSequence) (q target : ℝ) (n : ℕ) : chosenPrefix w q target n ⊆ Set.Iio n := by
  induction n with
  | zero => exact Set.empty_subset _
  | succ n ih =>
    rw [chosenPrefix]
    split
    · intro k hk
      rcases Set.mem_insert_iff.mp hk with rfl | h
      · exact Nat.lt_succ_self _
      · exact (show k < n from ih h).trans (Nat.lt_succ_self _)
    · exact ih.trans (fun k hk => (show k < n from hk).trans (Nat.lt_succ_self _))

private theorem chosenPrefix_bounds (w : WeightSequence) {q target : ℝ} (hq : 0 ≤ q)
    (hb : q * w.weight 0 ≤ 1) (hlo : potential w q ∅ ≤ target)
    (hhi : target ≤ potential w q Set.univ) (n : ℕ) :
    potential w q (chosenPrefix w q target n) ≤ target ∧
      target ≤ potential w q (chosenPrefix w q target n ∪ Set.Ici n) := by
  induction n with
  | zero =>
    simpa [chosenPrefix] using And.intro hlo hhi
  | succ n ih =>
    rw [chosenPrefix]
    split
    · rename_i h
      refine ⟨h, ?_⟩
      have he : insert n (chosenPrefix w q target n) ∪ Set.Ici (n + 1) =
          chosenPrefix w q target n ∪ Set.Ici n := by
        ext k
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_Ici]
        have hnum : k = n ∨ n + 1 ≤ k ↔ n ≤ k := by omega
        tauto
      rw [he]
      exact ih.2
    · rename_i h
      exact ⟨ih.1, (lt_of_not_ge h).le.trans (prime_gap_filled w hq hb n _ (chosenPrefix_below w q target n))⟩

private theorem potential_family_limit (w : WeightSequence) (q : ℝ)
    {A : ℕ → Set ℕ} {S : Set ℕ}
    (hS : ∀ k, ∀ᶠ n in atTop, (k ∈ A n ↔ k ∈ S)) :
    Tendsto (fun n => potential w q (A n)) atTop (𝓝 (potential w q S)) :=
  (factorProduct_family_limit (fun n => (w.pos n).le) w.summable hS).sub
    ((factorProduct_family_limit (f := squared w) (fun n => sq_nonneg (w.weight n))
      (summable_squared w) hS).const_mul q)

theorem exists_selection (w : WeightSequence) {q target : ℝ} (hq : 0 ≤ q)
    (hb : q * w.weight 0 ≤ 1) (hlo : potential w q ∅ ≤ target)
    (hhi : target ≤ potential w q Set.univ) :
    ∃ S : Set ℕ, potential w q S = target := by
  let S := ⋃ n : ℕ, chosenPrefix w q target n
  have hp (k : ℕ) : ∀ᶠ n in atTop, (k ∈ chosenPrefix w q target n ↔ k ∈ S) := by
    by_cases hk : k ∈ S
    · obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hk
      filter_upwards [eventually_ge_atTop N] with n hn
      exact iff_of_true (chosenPrefix_mono w q target hn hN) hk
    · exact Eventually.of_forall (fun n => iff_of_false
        (fun hn => hk (Set.mem_iUnion.mpr ⟨n, hn⟩)) hk)
  have hu (k : ℕ) : ∀ᶠ n in atTop, (k ∈ chosenPrefix w q target n ∪ Set.Ici n ↔ k ∈ S) := by
    filter_upwards [hp k, eventually_gt_atTop k] with n hn hgt
    have hnot : k ∉ Set.Ici n := not_le.mpr hgt
    simpa [hnot] using hn
  have hl := le_of_tendsto' (potential_family_limit w q hp) (fun n => (chosenPrefix_bounds w hq hb hlo hhi n).1)
  have hh := ge_of_tendsto' (potential_family_limit w q hu) (fun n => (chosenPrefix_bounds w hq hb hlo hhi n).2)
  exact ⟨S, le_antisymm hl hh⟩



private noncomputable def primeAt : ℕ → ℕ := Nat.nth Nat.Prime

private theorem primeAt_prime (n : ℕ) : (primeAt n).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n

private theorem primeAt_mono : StrictMono primeAt :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem primeAt_step (n : ℕ) : primeAt (n + 1) < 2 * primeAt n := by
  have hn := primeAt_prime n
  obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul _ hn.ne_zero
  have hne : q ≠ 2 * primeAt n := by
    intro he
    exact Nat.not_prime_mul (by decide : 2 ≠ 1) hn.ne_one (he ▸ hq)
  by_contra! h
  have hqsmall := (lt_of_le_of_ne hle hne).trans_le h
  exact hlt.not_ge (Nat.le_nth_of_lt_nth_succ hqsmall hq)

private def nextLargePrime (p : ℕ) : ℕ := Nat.findGreatest Nat.Prime (2 * p)

private theorem nextLargePrime_spec {p : ℕ} (hp : p.Prime) :
    (nextLargePrime p).Prime ∧ p < nextLargePrime p ∧ nextLargePrime p < 2 * p := by
  obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have hqnext : q ≤ nextLargePrime p := Nat.le_findGreatest hle hq
  have hne : nextLargePrime p ≠ 0 := by omega
  have hprime : (nextLargePrime p).Prime := Nat.findGreatest_of_ne_zero rfl hne
  refine ⟨hprime, hlt.trans_le hqnext, lt_of_le_of_ne (Nat.findGreatest_le _) ?_⟩
  intro he
  exact Nat.not_prime_mul (by decide : 2 ≠ 1) hp.ne_one (he ▸ hprime)

private def bertrandChain (p : ℕ) : ℕ → ℕ
  | 0 => p
  | n + 1 => nextLargePrime (bertrandChain p n)

private theorem bertrand_prime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (bertrandChain p n).Prime := by
  induction n with
  | zero => exact hp
  | succ n ih => exact (nextLargePrime_spec ih).1

private theorem bertrand_increase {p : ℕ} (hp : p.Prime) (n : ℕ) :
    bertrandChain p n < bertrandChain p (n + 1) :=
  (nextLargePrime_spec (bertrand_prime hp n)).2.1

private theorem bertrand_double {p : ℕ} (hp : p.Prime) (n : ℕ) :
    2 * bertrandChain p n < bertrandChain p (n + 2) := by
  by_contra! h
  have hle : bertrandChain p (n + 2) ≤ bertrandChain p (n + 1) :=
    Nat.le_findGreatest h (bertrand_prime hp (n + 2))
  exact (bertrand_increase hp (n + 1)).not_ge hle

private theorem bertrand_lower {p : ℕ} (hp : p.Prime) (n : ℕ) :
    2 ^ n ≤ bertrandChain p (2 * n) := by
  induction n with
  | zero => exact hp.pos
  | succ n ih =>
    rw [Nat.mul_succ, pow_succ, Nat.mul_comm (2 ^ n) 2]
    exact (Nat.mul_le_mul_left 2 ih).trans (bertrand_double hp _).le

private theorem bertrand_summable {p : ℕ} (hp : p.Prime) :
    Summable fun n => (bertrandChain p n : ℝ)⁻¹ := by
  have hg : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have heven (n : ℕ) : (bertrandChain p (2 * n) : ℝ)⁻¹ ≤ (1 / 2 : ℝ) ^ n := by
    rw [one_div, inv_pow]
    refine inv_anti₀ (by positivity) ?_
    exact_mod_cast bertrand_lower hp n
  refine Summable.even_add_odd ?_ ?_
  · exact hg.of_nonneg_of_le (fun n => by positivity) heven
  · refine hg.of_nonneg_of_le (fun n => by positivity) fun n => ?_
    have hpos : (0 : ℝ) < bertrandChain p (2 * n) := by exact_mod_cast (bertrand_prime hp _).pos
    exact (inv_anti₀ hpos (by exact_mod_cast (bertrand_increase hp (2 * n)).le)).trans (heven n)

private noncomputable def hybridPrime (start cutoff n : ℕ) : ℕ :=
  if n < cutoff then primeAt (start + n)
  else bertrandChain (primeAt (start + cutoff)) (n - cutoff)

private theorem hybrid_initial (start : ℕ) {cutoff n : ℕ} (hn : n ≤ cutoff) :
    hybridPrime start cutoff n = primeAt (start + n) := by
  rcases lt_or_eq_of_le hn with hlt | rfl
  · simp [hybridPrime, hlt]
  · simp [hybridPrime, bertrandChain]

private theorem hybrid_tail (start cutoff j : ℕ) :
    hybridPrime start cutoff (cutoff + j) = bertrandChain (primeAt (start + cutoff)) j := by
  simp [hybridPrime]

private theorem hybrid_prime (start cutoff n : ℕ) : (hybridPrime start cutoff n).Prime := by
  unfold hybridPrime
  split
  · exact primeAt_prime _
  · exact bertrand_prime (primeAt_prime _) _

private theorem hybrid_increase (start cutoff n : ℕ) :
    hybridPrime start cutoff n < hybridPrime start cutoff (n + 1) := by
  rcases le_or_gt (n + 1) cutoff with h | h
  · rw [hybrid_initial start (by omega : n ≤ cutoff), hybrid_initial start h]
    apply primeAt_mono
    omega
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show cutoff ≤ n by omega)
    rw [Nat.add_assoc, hybrid_tail, hybrid_tail]
    exact bertrand_increase (primeAt_prime _) _

private theorem hybrid_step (start cutoff n : ℕ) :
    hybridPrime start cutoff (n + 1) < 2 * hybridPrime start cutoff n := by
  rcases le_or_gt (n + 1) cutoff with h | h
  · rw [hybrid_initial start (by omega : n ≤ cutoff), hybrid_initial start h, ← Nat.add_assoc]
    exact primeAt_step _
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show cutoff ≤ n by omega)
    rw [Nat.add_assoc, hybrid_tail, hybrid_tail]
    exact (nextLargePrime_spec (bertrand_prime (primeAt_prime _) j)).2.2

private noncomputable def hybridWeights (start cutoff : ℕ) : WeightSequence where
  weight n := (hybridPrime start cutoff n : ℝ)⁻¹
  pos n := by
    have h : 0 < (hybridPrime start cutoff n : ℝ) := by exact_mod_cast (hybrid_prime start cutoff n).pos
    positivity
  le_one n := inv_le_one_of_one_le₀ (by exact_mod_cast (hybrid_prime start cutoff n).one_lt.le)
  antitone := by
    intro m n hmn
    refine inv_anti₀ (by exact_mod_cast (hybrid_prime start cutoff m).pos) ?_
    exact_mod_cast (strictMono_nat_of_lt_succ (hybrid_increase start cutoff)).monotone hmn
  summable := by
    apply (summable_nat_add_iff cutoff).mp
    simpa only [Nat.add_comm _ cutoff, hybrid_tail] using bertrand_summable (primeAt_prime (start + cutoff))
  half n := by
    have hsteps : (hybridPrime start cutoff (n + 1) : ℝ) ≤ 2 * (hybridPrime start cutoff n : ℝ) := by
      exact_mod_cast (hybrid_step start cutoff n).le
    have hn : (0 : ℝ) < hybridPrime start cutoff (n + 1) := by
      exact_mod_cast (hybrid_prime start cutoff (n + 1)).pos
    simpa only [mul_inv, mul_comm (2 : ℝ)⁻¹, div_eq_mul_inv] using inv_anti₀ hn hsteps

private noncomputable def primeEquiv : ℕ ≃ Nat.Primes :=
  Equiv.ofBijective (fun n => ⟨primeAt n, primeAt_prime n⟩) <| by
    constructor
    · intro m n h
      exact primeAt_mono.injective (congrArg Subtype.val h)
    · intro p
      obtain ⟨n, hn⟩ := Nat.subset_range_nth p.property
      exact ⟨n, Subtype.ext hn⟩

private noncomputable def primeWeight (start n : ℕ) : ℝ := (primeAt (start + n) : ℝ)⁻¹

private theorem primeWeight_nonneg (start n : ℕ) : 0 ≤ primeWeight start n := by
  unfold primeWeight
  positivity

private theorem primeWeight_not_summable (start : ℕ) : ¬ Summable (primeWeight start) := by
  intro h
  have hs : Summable fun n => (primeAt n : ℝ)⁻¹ := by
    apply (summable_nat_add_iff start).mp
    have heq : (fun n : ℕ => (primeAt (n + start) : ℝ)⁻¹) = primeWeight start := by
      funext n
      simp only [primeWeight, Nat.add_comm n start]
    rw [heq]
    exact h
  apply Nat.Primes.not_summable_one_div
  apply primeEquiv.summable_iff.mp
  change Summable (fun n : ℕ => (1 : ℝ) / primeAt n)
  simpa only [one_div] using hs

private theorem primeWeight_square_summable (start : ℕ) :
    Summable fun n => primeWeight start n ^ 2 := by
  have hh := (Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ))).comp_injective
    (primeAt_mono.injective.comp (fun _ _ h => Nat.add_left_cancel h : Function.Injective (fun k => start + k)))
  change Summable (fun n : ℕ => ((primeAt (start + n) : ℝ) ^ 2)⁻¹) at hh
  simpa only [primeWeight, inv_pow] using hh

private theorem finite_prefix_crosses (start : ℕ) {q : ℝ} (hq : 0 ≤ q) (target : ℝ) :
    ∃ n : ℕ, target ≤ (∏ k ∈ Finset.range n, (1 + primeWeight start k)) -
      q * (∏ k ∈ Finset.range n, (1 + primeWeight start k ^ 2)) := by
  by_contra! h
  apply primeWeight_not_summable start
  let bound := Real.exp (∑' k, primeWeight start k ^ 2)
  refine summable_of_sum_range_le (primeWeight_nonneg start) (c := target + q * bound) fun n => ?_
  have hsq : (∏ k ∈ Finset.range n, (1 + primeWeight start k ^ 2)) ≤ bound := by
    calc
      _ ≤ ∏ k ∈ Finset.range n, Real.exp (primeWeight start k ^ 2) :=
        Finset.prod_le_prod (fun _ _ => by positivity) (fun k _ => by
          rw [add_comm (1 : ℝ)]
          exact Real.add_one_le_exp (primeWeight start k ^ 2))
      _ = Real.exp (∑ k ∈ Finset.range n, primeWeight start k ^ 2) := (Real.exp_sum _ _).symm
      _ ≤ bound := Real.exp_le_exp.mpr ((primeWeight_square_summable start).sum_le_tsum _
        (fun _ _ => sq_nonneg _))
  have hlinear := sum_le_prod_sub_one (primeWeight start) (primeWeight_nonneg start) (Finset.range n)
  have hbound := mul_le_mul_of_nonneg_left hsq hq
  linarith [h n]


/-- The number of factors from the dense prefix may vary with the target. Its
Bertrand tail provides the interval property and has summable reciprocals. -/
theorem exists_prime_potential {target : ℝ} (hT : 1 ≤ target) :
    ∃ (I : Type) (p : I → ℕ), (∀ i, (p i).Prime) ∧ Function.Injective p ∧ (∀ i, p i ≠ 2) ∧
      (Summable fun i => (p i : ℝ)⁻¹) ∧
      ((∏' i, (1 + (p i : ℝ)⁻¹)) -
        ((target - 1) / 4) * (∏' i, (1 + ((p i : ℝ)⁻¹) ^ 2)) = target) := by
  let q := (target - 1) / 4
  have hq : 0 ≤ q := by dsimp [q]; linarith
  obtain ⟨start, hstart⟩ := exists_nat_gt (max (2 : ℝ) q)
  obtain ⟨cutoff, hcutoff⟩ := finite_prefix_crosses start hq target
  let w := hybridWeights start cutoff
  have hval : start ≤ primeAt start := primeAt_mono.id_le _
  have hval' : (start : ℝ) ≤ primeAt start := by exact_mod_cast hval
  have hqval : q ≤ primeAt start :=
    (le_max_right (2 : ℝ) q).trans (hstart.le.trans hval')
  have hoddval : (2 : ℝ) < primeAt start :=
    (le_max_left (2 : ℝ) q).trans_lt (hstart.trans_le hval')
  have hbound : q * w.weight 0 ≤ 1 := by
    change q * (hybridPrime start cutoff 0 : ℝ)⁻¹ ≤ 1
    rw [hybrid_initial start (Nat.zero_le cutoff), Nat.add_zero, ← div_eq_mul_inv]
    exact (div_le_one (by linarith)).mpr hqval
  have hyempty : Y w ∅ = 1 := by
    simpa [Y] using factorProduct_finset w.weight (∅ : Finset ℕ)
  have hxempty : X w ∅ = 1 := by
    simpa [X] using factorProduct_finset (squared w) (∅ : Finset ℕ)
  have hlo : potential w q ∅ ≤ target := by
    rw [potential, hyempty, hxempty, mul_one]
    linarith
  have hprefix (k : ℕ) (hk : k ∈ Finset.range cutoff) :
      w.weight k = primeWeight start k := by
    change (hybridPrime start cutoff k : ℝ)⁻¹ = (primeAt (start + k) : ℝ)⁻¹
    rw [hybrid_initial start (Nat.le_of_lt (Finset.mem_range.mp hk))]
  have hcross : target ≤ potential w q (↑(Finset.range cutoff)) := by
    unfold potential X Y
    rw [factorProduct_finset, factorProduct_finset]
    have hy : (∏ k ∈ Finset.range cutoff, (1 + w.weight k)) =
        ∏ k ∈ Finset.range cutoff, (1 + primeWeight start k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [hprefix k hk]
    have hx : (∏ k ∈ Finset.range cutoff, (1 + squared w k)) =
        ∏ k ∈ Finset.range cutoff, (1 + primeWeight start k ^ 2) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [squared, hprefix k hk]
    rwa [hy, hx]
  have hhi : target ≤ potential w q Set.univ := hcross.trans
    (potential_mono w hq hbound (Set.subset_univ _))
  obtain ⟨S, hS⟩ := exists_selection w hq hbound hlo hhi
  let p : S → ℕ := fun i => hybridPrime start cutoff i.val
  have hp (i : S) : (p i).Prime := hybrid_prime start cutoff _
  have hmono := strictMono_nat_of_lt_succ (hybrid_increase start cutoff)
  have hodd (i : S) : p i ≠ 2 := by
    have hpi : hybridPrime start cutoff 0 ≤ p i := hmono.monotone (Nat.zero_le i.val)
    rw [hybrid_initial start (Nat.zero_le cutoff), Nat.add_zero] at hpi
    have hpi' : (primeAt start : ℝ) ≤ p i := by exact_mod_cast hpi
    intro he
    rw [he] at hpi'
    exact hoddval.not_ge hpi'
  have heuler (k : ℕ) :
      (∏' i : S, (1 + ((p i : ℝ)⁻¹) ^ k)) = factorProduct (fun n => w.weight n ^ k) S := by
    classical
    unfold factorProduct
    change (∏' i : S, (1 + w.weight i.val ^ k)) =
      ∏' n, (1 + masked (fun n => w.weight n ^ k) S n)
    rw [tprod_subtype S (fun n => 1 + w.weight n ^ k)]
    refine tprod_congr fun n => ?_
    by_cases hn : n ∈ S <;> simp [Set.mulIndicator, masked, hn]
  refine ⟨S, p, hp, hmono.injective.comp Subtype.val_injective, hodd, w.summable.subtype _, ?_⟩
  have hy : (∏' i : S, (1 + (p i : ℝ)⁻¹)) = Y w S := by simpa only [pow_one, Y] using heuler 1
  have hx : (∏' i : S, (1 + ((p i : ℝ)⁻¹) ^ 2)) = X w S := heuler 2
  rw [hy, hx]
  exact hS

end WeightedSelection



namespace NormalDensity

variable {B D : Type*} [CommGroup B] [Group D]

private theorem finiteIndex_comap {G G' : Type*} [Group G] [Group G'] (H : Subgroup G)
    [H.FiniteIndex] (f : G' →* G) : (H.comap f).FiniteIndex := by
  rw [Subgroup.finiteIndex_iff, Subgroup.index_comap]
  have : H.IsFiniteRelIndex f.range := Subgroup.isFiniteRelIndex_of_finiteIndex
  exact Subgroup.relIndex_ne_zero

private theorem prod_pow_components (b : B) (d : D) (n : ℕ) :
    (b, d) ^ n = (b ^ n, d ^ n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pow_succ, ih, Prod.mk_mul_mk]

/-- Divisibility in the first factor separates finite-index subgroups of the product. -/
theorem subgroup_split (h : ∀ d : D, ∃ m : ℕ, d ^ m = 1 ∧
    Function.Surjective (fun b : B => b ^ m)) (H : Subgroup (B × D)) [H.FiniteIndex] :
    H = (H.comap (MonoidHom.inl B D)).prod (H.comap (MonoidHom.inr B D)) := by
  let J := H.comap (MonoidHom.inl B D)
  let K := H.comap (MonoidHom.inr B D)
  have : J.FiniteIndex := finiteIndex_comap H _
  apply le_antisymm
  · rintro ⟨b, d⟩ hbd
    obtain ⟨m, hm, hsurj⟩ := h d
    have hbpow : b ^ m ∈ J := by
      have hstep := H.pow_mem hbd m
      rw [prod_pow_components, hm] at hstep
      exact hstep
    have hqsurj : Function.Surjective (fun q : B ⧸ J => q ^ m) := by
      intro q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨y, hy⟩ := hsurj x
      refine ⟨(y : B ⧸ J), ?_⟩
      change (y : B ⧸ J) ^ m = (x : B ⧸ J)
      rw [← QuotientGroup.mk_pow, show y ^ m = x from hy]
    have hqinj := Finite.injective_iff_surjective.mpr hqsurj
    have hq : (b : B ⧸ J) ^ m = (1 : B ⧸ J) ^ m := by
      rw [← QuotientGroup.mk_pow, one_pow]
      exact (QuotientGroup.eq_one_iff _).mpr hbpow
    have hb : b ∈ J := (QuotientGroup.eq_one_iff _).mp (hqinj hq)
    have hbH : (b, 1) ∈ H := hb
    have hdH : (1, d) ∈ H := by
      simpa using H.mul_mem (H.inv_mem hbH) hbd
    exact Subgroup.mem_prod.mpr ⟨hb, hdH⟩
  · rintro ⟨b, d⟩ hbd
    obtain ⟨hb, hd⟩ : b ∈ J ∧ d ∈ K := Subgroup.mem_prod.mp hbd
    have hbH : (b, 1) ∈ H := hb
    have hdH : (1, d) ∈ H := hd
    simpa using H.mul_mem hbH hdH

private theorem comap_prod_left (J : Subgroup B) (K : Subgroup D) :
    (J.prod K).comap (MonoidHom.inl B D) = J := by
  ext b
  simp [Subgroup.mem_prod]

private theorem comap_prod_right (J : Subgroup B) (K : Subgroup D) :
    (J.prod K).comap (MonoidHom.inr B D) = K := by
  ext d
  simp [Subgroup.mem_prod]

abbrev FiniteIndexSubgroup (G : Type*) [Group G] :=
  {H : Subgroup G // H.FiniteIndex}

def splitEquiv (h : ∀ d : D, ∃ m : ℕ, d ^ m = 1 ∧
    Function.Surjective (fun b : B => b ^ m)) :
    FiniteIndexSubgroup (B × D) ≃ FiniteIndexSubgroup B × FiniteIndexSubgroup D where
  toFun H := by
    haveI : H.val.FiniteIndex := H.property
    exact (⟨H.val.comap (MonoidHom.inl B D), finiteIndex_comap H.val _⟩,
      ⟨H.val.comap (MonoidHom.inr B D), finiteIndex_comap H.val _⟩)
  invFun H := by
    refine ⟨H.1.val.prod H.2.val, ⟨?_⟩⟩
    rw [Subgroup.index_prod]
    exact mul_ne_zero H.1.property.index_ne_zero H.2.property.index_ne_zero
  left_inv H := by
    have : H.val.FiniteIndex := H.property
    exact Subtype.ext (subgroup_split h H.val).symm
  right_inv H := by
    exact Prod.ext (Subtype.ext (comap_prod_left _ _)) (Subtype.ext (comap_prod_right _ _))

theorem prod_normal_iff (J : Subgroup B) (K : Subgroup D) : (J.prod K).Normal ↔ K.Normal := by
  constructor
  · intro h
    simpa only [comap_prod_right] using h.comap (MonoidHom.inr B D)
  · intro h
    infer_instance

end NormalDensity



namespace NormalDensity

/-- The positive integer denominators whose prime divisors belong to `R`. -/
def denominators (R : Set ℕ) : Submonoid ℤ where
  carrier := {s | 0 < s ∧ ∀ p : ℕ, p.Prime → p ∣ s.natAbs → p ∈ R}
  one_mem' := by
    refine ⟨by norm_num, ?_⟩
    intro p hp h
    exact (hp.ne_one (Nat.dvd_one.mp h)).elim
  mul_mem' := by
    intro s t hs ht
    refine ⟨mul_pos hs.1 ht.1, ?_⟩
    intro p hp h
    rw [Int.natAbs_mul] at h
    exact (hp.dvd_mul.mp h).elim (hs.2 p hp) (ht.2 p hp)

private theorem prime_mem_denominators {R : Set ℕ} {p : ℕ} (hp : p.Prime) (hR : p ∈ R) :
    (p : ℤ) ∈ denominators R := by
  refine ⟨by exact_mod_cast hp.pos, ?_⟩
  intro q hq hqdiv
  have hd : q ∣ p := by simpa using hqdiv
  exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hd ▸ hR

abbrev LocalInt (R : Set ℕ) := Localization (denominators R)
abbrev Lattice (R : Set ℕ) := LocalInt R × LocalInt R
abbrev LatticeGroup (R : Set ℕ) := Multiplicative (Lattice R)

private theorem localInt_algebraMap (R : Set ℕ) (a : ℤ) :
    (algebraMap ℤ (LocalInt R)) a = (a : LocalInt R) :=
  congrArg (fun f : ℤ →+* LocalInt R => f a) (Subsingleton.elim _ (Int.castRingHom _))

def allowedIndex (R : Set ℕ) (m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∈ R → ¬p ∣ m

private theorem denominator_unit_mod (R : Set ℕ) {m : ℕ} (hm : allowedIndex R m)
    (s : denominators R) : IsUnit ((s.val : ℤ) : ZMod m) := by
  have hs0 : 0 ≤ s.val := s.property.1.le
  rw [← Int.natAbs_of_nonneg hs0, Int.cast_natCast, ZMod.isUnit_iff_coprime]
  by_contra h
  obtain ⟨p, hp, hps, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact hm p hp (s.property.2 p hp hps) hpm

noncomputable def reduction (R : Set ℕ) (m : ℕ) (hm : allowedIndex R m) :
    LocalInt R →+* ZMod m :=
  IsLocalization.lift (g := Int.castRingHom (ZMod m)) (denominator_unit_mod R hm)

private theorem reduction_intCast (R : Set ℕ) (m : ℕ) (hm : allowedIndex R m) (a : ℤ) :
    reduction R m hm (a : LocalInt R) = (a : ZMod m) := by
  have h := IsLocalization.lift_eq (M := denominators R) (S := LocalInt R)
    (g := Int.castRingHom (ZMod m)) (denominator_unit_mod R hm) a
  simpa only [reduction, localInt_algebraMap, Int.coe_castRingHom] using h

theorem reduction_surjective (R : Set ℕ) (m : ℕ) (hm : allowedIndex R m) :
    Function.Surjective (reduction R m hm) := by
  intro x
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective x
  exact ⟨(a : LocalInt R), (reduction_intCast R m hm a).trans ha⟩

theorem reduction_eq_zero (R : Set ℕ) (m : ℕ) (hm : allowedIndex R m) (x : LocalInt R) :
    reduction R m hm x = 0 ↔ ∃ y : LocalInt R, x = (m : LocalInt R) * y := by
  constructor
  · intro hx
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (denominators R) x
    simp only [localInt_algebraMap] at hs
    have hred := congrArg (reduction R m hm) hs
    have ha : (a : ZMod m) = 0 := by
      rw [map_mul, hx, zero_mul] at hred
      exact (reduction_intCast R m hm a).symm.trans hred.symm
    obtain ⟨a', ha'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a m).mp ha
    obtain ⟨u, hu⟩ := IsLocalization.map_units (LocalInt R) s
    refine ⟨(a' : LocalInt R) * ↑u⁻¹, ?_⟩
    calc
      x = (x * (u : LocalInt R)) * ↑u⁻¹ := by simp [mul_assoc]
      _ = (a : LocalInt R) * ↑u⁻¹ := by
        rw [hu, localInt_algebraMap, hs]
      _ = _ := by rw [ha', Int.cast_mul, Int.cast_natCast, mul_assoc]
  · rintro ⟨y, rfl⟩
    rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]

private theorem unit_of_denominator (R : Set ℕ) (m : ℕ) (hm : (m : ℤ) ∈ denominators R) :
    IsUnit (m : LocalInt R) := by
  simpa using IsLocalization.map_units (LocalInt R) (⟨(m : ℤ), hm⟩ : denominators R)

theorem lattice_power_surjective (R : Set ℕ) (m : ℕ) (hm : (m : ℤ) ∈ denominators R) :
    Function.Surjective (fun b : LatticeGroup R => b ^ m) := by
  rintro ⟨x, y⟩
  obtain ⟨u, hu⟩ := unit_of_denominator R m hm
  refine ⟨(↑u⁻¹ * x, ↑u⁻¹ * y), ?_⟩
  change (m • (↑u⁻¹ * x), m • (↑u⁻¹ * y)) = (x, y)
  simp only [nsmul_eq_mul]
  rw [← hu]
  simp

theorem lattice_index_allowed (R : Set ℕ) (H : Subgroup (LatticeGroup R)) [H.FiniteIndex] :
    allowedIndex R H.index := by
  intro p hp hRp hdvd
  have : Fact p.Prime := ⟨hp⟩
  let Q := LatticeGroup R ⧸ H
  obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card' (G := Q) p hdvd
  have hsurj : Function.Surjective (fun q : Q => q ^ p) := by
    intro q
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨b', hb'⟩ := lattice_power_surjective R p (prime_mem_denominators hp hRp) b
    refine ⟨(b' : Q), ?_⟩
    change (b' : Q) ^ p = (b : Q)
    rw [← QuotientGroup.mk_pow, show b' ^ p = b from hb']
  have hinj := Finite.injective_iff_surjective.mpr hsurj
  have hpq : q ^ p = (1 : Q) ^ p := by rw [one_pow, ← hq, pow_orderOf_eq_one]
  exact hp.ne_one (hq.symm.trans (orderOf_eq_one_iff.mpr (hinj hpq)))

theorem lattice_infinite (R : Set ℕ) : Infinite (LatticeGroup R) := by
  have hinj : Function.Injective (algebraMap ℤ (LocalInt R)) := by
    apply IsLocalization.injectiveₛ (M := denominators R)
    exact fun a ha => IsRegular.of_ne_zero (ne_of_gt ha.1)
  exact Infinite.of_injective (fun a : ℤ =>
    Multiplicative.ofAdd (algebraMap ℤ (LocalInt R) a, 0))
    (fun _ _ h => hinj (congrArg (fun b : LatticeGroup R => b.toAdd.1) h))

abbrev SubgroupsOfIndex (G : Type*) [Group G] (m : ℕ) :=
  {H : Subgroup G // H.index = m}

private theorem index_ker_le {G Q : Type*} [CommGroup G] [Group Q] {m : ℕ}
    (f : G →* Q) (hker : ∀ x ∈ f.ker, ∃ a : G, x = a ^ m) (H : SubgroupsOfIndex G m) :
    f.ker ≤ H.val := by
  intro x hx
  obtain ⟨a, rfl⟩ := hker x hx
  simpa only [H.property] using H.val.pow_index_mem a

private def indexReductionEquiv {G Q : Type*} [CommGroup G] [Group Q] {m : ℕ}
    (f : G →* Q) (hf : Function.Surjective f)
    (hker : ∀ x ∈ f.ker, ∃ a : G, x = a ^ m) :
    SubgroupsOfIndex G m ≃ SubgroupsOfIndex Q m where
  toFun H :=
    ⟨H.val.map f, by
      rw [← (H.val.map f).index_comap_of_surjective hf,
        Subgroup.comap_map_eq_self (index_ker_le f hker H)]
      exact H.property⟩
  invFun H := ⟨H.val.comap f, (H.val.index_comap_of_surjective hf).trans H.property⟩
  left_inv H := Subtype.ext (Subgroup.comap_map_eq_self (index_ker_le f hker H))
  right_inv H := Subtype.ext (Subgroup.map_comap_eq_self_of_surjective hf H.val)

private abbrev ModularLattice (m : ℕ) := Multiplicative (ZMod m × ZMod m)

private noncomputable def latticeMod (R : Set ℕ) (m : ℕ) (hm : allowedIndex R m) :
    LatticeGroup R →* ModularLattice m :=
  ((reduction R m hm).toAddMonoidHom.prodMap (reduction R m hm).toAddMonoidHom).toMultiplicative

private theorem latticeMod_surjective (R : Set ℕ) (m : ℕ) (hm : allowedIndex R m) :
    Function.Surjective (latticeMod R m hm) := by
  rintro ⟨x, y⟩
  obtain ⟨a, ha⟩ := reduction_surjective R m hm x
  obtain ⟨b, hb⟩ := reduction_surjective R m hm y
  exact ⟨(a, b), Prod.ext ha hb⟩

private theorem latticeMod_kernel (R : Set ℕ) (m : ℕ) (hm : allowedIndex R m) :
    ∀ x ∈ (latticeMod R m hm).ker, ∃ y : LatticeGroup R, x = y ^ m := by
  rintro ⟨x₁, x₂⟩ hx
  have hred : (reduction R m hm x₁, reduction R m hm x₂) = (0, 0) := hx
  obtain ⟨y₁, hy₁⟩ := (reduction_eq_zero R m hm x₁).mp (congrArg Prod.fst hred)
  obtain ⟨y₂, hy₂⟩ := (reduction_eq_zero R m hm x₂).mp (congrArg Prod.snd hred)
  refine ⟨(y₁, y₂), ?_⟩
  change (x₁, x₂) = (m • y₁, m • y₂)
  exact Prod.ext (by simpa only [nsmul_eq_mul] using hy₁)
    (by simpa only [nsmul_eq_mul] using hy₂)

private abbrev IntegralLattice := Multiplicative (ℤ × ℤ)

private def integerMod (m : ℕ) : IntegralLattice →* ModularLattice m :=
  ((Int.castAddHom (ZMod m)).prodMap (Int.castAddHom (ZMod m))).toMultiplicative

private theorem integerMod_surjective (m : ℕ) : Function.Surjective (integerMod m) := by
  rintro ⟨x, y⟩
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective x
  obtain ⟨b, hb⟩ := ZMod.intCast_surjective y
  exact ⟨(a, b), Prod.ext ha hb⟩

private theorem integerMod_kernel (m : ℕ) :
    ∀ x ∈ (integerMod m).ker, ∃ y : IntegralLattice, x = y ^ m := by
  rintro ⟨x₁, x₂⟩ hx
  have hred : ((x₁ : ZMod m), (x₂ : ZMod m)) = (0, 0) := hx
  obtain ⟨y₁, hy₁⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x₁ m).mp (congrArg Prod.fst hred)
  obtain ⟨y₂, hy₂⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x₂ m).mp (congrArg Prod.snd hred)
  refine ⟨(y₁, y₂), ?_⟩
  change (x₁, x₂) = (m • y₁, m • y₂)
  exact Prod.ext (by simpa only [nsmul_eq_mul] using hy₁)
    (by simpa only [nsmul_eq_mul] using hy₂)

noncomputable def latticeIndexEquiv (R : Set ℕ) (m : ℕ) (hm : allowedIndex R m) :
    SubgroupsOfIndex (LatticeGroup R) m ≃ {H : AddSubgroup (ℤ × ℤ) // H.index = m} :=
  (indexReductionEquiv (latticeMod R m hm) (latticeMod_surjective R m hm)
    (latticeMod_kernel R m hm)).trans
    ((indexReductionEquiv (integerMod m) (integerMod_surjective m) (integerMod_kernel m)).symm.trans
      { toFun := fun H => ⟨H.val.toAddSubgroup, H.property⟩
        invFun := fun H => ⟨H.val.toSubgroup, H.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })

end NormalDensity



namespace NormalDensity

private def triangularMap (a b : ℕ) (h : ℤ) : (ℤ × ℤ) →+ (ℤ × ℤ) where
  toFun x := ((a : ℤ) * x.1, h * x.1 + (b : ℤ) * x.2)
  map_zero' := by simp
  map_add' x y := by
    change ((a : ℤ) * (x.1 + y.1), h * (x.1 + y.1) + (b : ℤ) * (x.2 + y.2)) =
      ((a : ℤ) * x.1 + (a : ℤ) * y.1, (h * x.1 + (b : ℤ) * x.2) + (h * y.1 + (b : ℤ) * y.2))
    congr 1 <;> ring

def triangular (a b : ℕ) (h : ℤ) : AddSubgroup (ℤ × ℤ) :=
  (triangularMap a b h).range

private theorem mem_triangular {a b : ℕ} {h : ℤ} {x : ℤ × ℤ} :
    x ∈ triangular a b h ↔ ∃ k l : ℤ, x.1 = (a : ℤ) * k ∧ x.2 = h * k + (b : ℤ) * l := by
  change (∃ y : ℤ × ℤ, triangularMap a b h y = x) ↔ _
  constructor
  · rintro ⟨⟨k, l⟩, hy⟩
    exact ⟨k, l, (congrArg Prod.fst hy).symm, (congrArg Prod.snd hy).symm⟩
  · rintro ⟨k, l, hk, hl⟩
    exact ⟨(k, l), Prod.ext hk.symm hl.symm⟩

private theorem generator_left_mem (a b : ℕ) (h : ℤ) :
    ((a : ℤ), h) ∈ triangular a b h :=
  mem_triangular.mpr ⟨1, 0, by simp, by simp⟩

private theorem generator_right_mem (a b : ℕ) (h : ℤ) :
    (0, (b : ℤ)) ∈ triangular a b h :=
  mem_triangular.mpr ⟨0, 1, by simp, by simp⟩

private theorem eq_of_mod_bounds {m x y : ℤ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x < m) (hy : y < m) (hd : m ∣ y - x) : x = y := by
  have hh : y % m = x % m := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    (Int.emod_eq_zero_of_dvd hd)
  rw [Int.emod_eq_of_lt hy0 hy, Int.emod_eq_of_lt hx0 hx] at hh
  exact hh.symm

private def triangularRep (a b : ℕ) (h : ℤ) (x : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 % a, (x.2 - h * (x.1 / a)) % b)

private theorem triangularRep_equiv (a b : ℕ) (h : ℤ) (x : ℤ × ℤ) :
    (x : (ℤ × ℤ) ⧸ triangular a b h) =
      (triangularRep a b h x : (ℤ × ℤ) ⧸ triangular a b h) := by
  apply QuotientAddGroup.eq.mpr
  let k := x.1 / (a : ℤ)
  let l := (x.2 - h * k) / (b : ℤ)
  have hk := Int.emod_add_mul_ediv x.1 (a : ℤ)
  have hl := Int.emod_add_mul_ediv (x.2 - h * k) (b : ℤ)
  refine mem_triangular.mpr ⟨-k, -l, ?_, ?_⟩
  · change -x.1 + x.1 % (a : ℤ) = (a : ℤ) * -k
    rw [mul_neg]
    dsimp only [k]
    linarith
  · change -x.2 + (x.2 - h * k) % (b : ℤ) = h * -k + (b : ℤ) * -l
    rw [mul_neg, mul_neg]
    dsimp only [l]
    linarith

private noncomputable def triangularQuotientEquiv {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : ℤ) : Fin a × Fin b ≃ (ℤ × ℤ) ⧸ triangular a b h := by
  let f : Fin a × Fin b → ((ℤ × ℤ) ⧸ triangular a b h) :=
    fun q => (((q.1.val : ℤ), (q.2.val : ℤ)) : ℤ × ℤ)
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y he
    obtain ⟨k, l, hk, hl⟩ := mem_triangular.mp (QuotientAddGroup.eq.mp he)
    change -(x.1.val : ℤ) + (y.1.val : ℤ) = (a : ℤ) * k at hk
    change -(x.2.val : ℤ) + (y.2.val : ℤ) = h * k + (b : ℤ) * l at hl
    have hfst : (x.1.val : ℤ) = y.1.val := by
      apply eq_of_mod_bounds (m := (a : ℤ)) (by positivity) (by positivity)
        (by exact_mod_cast x.1.isLt) (by exact_mod_cast y.1.isLt)
      exact ⟨k, by linarith⟩
    have hk0 : k = 0 := by
      have hprod : (a : ℤ) * k = 0 := by linarith
      exact (mul_eq_zero.mp hprod).resolve_left ha'.ne'
    have hsnd : (x.2.val : ℤ) = y.2.val := by
      apply eq_of_mod_bounds (m := (b : ℤ)) (by positivity) (by positivity)
        (by exact_mod_cast x.2.isLt) (by exact_mod_cast y.2.isLt)
      exact ⟨l, by simpa [hk0, sub_eq_add_neg, add_comm] using hl⟩
    exact Prod.ext (Fin.ext (by exact_mod_cast hfst)) (Fin.ext (by exact_mod_cast hsnd))
  · intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    let y := triangularRep a b h x
    have hy₁ : 0 ≤ y.1 := Int.emod_nonneg _ ha'.ne'
    have hy₂ : 0 ≤ y.2 := Int.emod_nonneg _ hb'.ne'
    have hy₁' : y.1 < (a : ℤ) := Int.emod_lt_of_pos _ ha'
    have hy₂' : y.2 < (b : ℤ) := Int.emod_lt_of_pos _ hb'
    have hf₁ : y.1.toNat < a := by omega
    have hf₂ : y.2.toNat < b := by omega
    refine ⟨(⟨y.1.toNat, hf₁⟩, ⟨y.2.toNat, hf₂⟩), ?_⟩
    change (((y.1.toNat : ℤ), (y.2.toNat : ℤ)) : (ℤ × ℤ) ⧸ triangular a b h) = _
    rw [Int.toNat_of_nonneg hy₁, Int.toNat_of_nonneg hy₂, Prod.mk.eta]
    exact (triangularRep_equiv a b h x).symm

theorem triangular_index {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : ℤ) :
    (triangular a b h).index = a * b := by
  rw [AddSubgroup.index, ← Nat.card_congr (triangularQuotientEquiv ha hb h),
    Nat.card_prod, Nat.card_fin, Nat.card_fin]

private theorem int_subgroup_generator (H : AddSubgroup ℤ)
    (h : ∃ n : ℕ, 0 < n ∧ (n : ℤ) ∈ H) :
    ∃ n : ℕ, 0 < n ∧ H = AddSubgroup.zmultiples (n : ℤ) := by
  let S := {n : ℕ | 0 < n ∧ (n : ℤ) ∈ H}
  obtain ⟨hn, hnH⟩ := Nat.sInf_mem (show S.Nonempty from h)
  let n := sInf S
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  refine ⟨n, hn, le_antisymm ?_ ?_⟩
  · intro x hx
    have hmod : x % (n : ℤ) ∈ H := by
      rw [Int.emod_def]
      exact H.sub_mem hx (by
        simpa [zsmul_eq_mul, mul_comm] using H.zsmul_mem hnH (x / (n : ℤ)))
    have h0 := Int.emod_nonneg x hn'.ne'
    have hlt := Int.emod_lt_of_pos x hn'
    have hzero : x % (n : ℤ) = 0 := by
      by_contra hne
      have hs : (x % (n : ℤ)).toNat ∈ S :=
        ⟨by omega, (Int.toNat_of_nonneg h0).symm ▸ hmod⟩
      have hle := Nat.sInf_le hs
      change n ≤ (x % (n : ℤ)).toNat at hle
      omega
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hzero
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by simpa [zsmul_eq_mul, mul_comm] using hk.symm⟩
  · intro x hx
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    exact H.zsmul_mem hnH k

structure LatticeBasis where
  a : ℕ
  b : ℕ
  a_pos : 0 < a
  b_pos : 0 < b
  offset : Fin b

def LatticeBasis.subgroup (q : LatticeBasis) : AddSubgroup (ℤ × ℤ) :=
  triangular q.a q.b (q.offset.val : ℤ)

theorem LatticeBasis.index_subgroup (q : LatticeBasis) : q.subgroup.index = q.a * q.b :=
  triangular_index q.a_pos q.b_pos _

private theorem triangular_projection (a b : ℕ) (h : ℤ) :
    (triangular a b h).map (AddMonoidHom.fst ℤ ℤ) = AddSubgroup.zmultiples (a : ℤ) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨k, _, hk, _⟩ := mem_triangular.mp hy
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by simpa [zsmul_eq_mul, mul_comm] using hk.symm⟩
  · intro hx
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    have hy : ((a : ℤ) * k, h * k) ∈ triangular a b h :=
      mem_triangular.mpr ⟨k, 0, rfl, by simp⟩
    exact ⟨_, hy, by simpa [zsmul_eq_mul, mul_comm] using hk⟩

private theorem triangular_vertical {a : ℕ} (ha : 0 < a) (b : ℕ) (h : ℤ) :
    (triangular a b h).comap (AddMonoidHom.inr ℤ ℤ) = AddSubgroup.zmultiples (b : ℤ) := by
  ext x
  change (0, x) ∈ triangular a b h ↔ x ∈ AddSubgroup.zmultiples (b : ℤ)
  constructor
  · intro hx
    obtain ⟨k, l, hk, hl⟩ := mem_triangular.mp hx
    have ha' : (a : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
    have hk0 := (mul_eq_zero.mp hk.symm).resolve_left ha'
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨l, by
      simpa [hk0, zsmul_eq_mul, mul_comm] using hl.symm⟩
  · intro hx
    obtain ⟨l, hl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    exact mem_triangular.mpr ⟨0, l, by simp, by
      simpa [zsmul_eq_mul, mul_comm] using hl.symm⟩

theorem LatticeBasis.subgroup_injective : Function.Injective LatticeBasis.subgroup := by
  intro u v he
  obtain ⟨a, b, ha, hb, h⟩ := u
  obtain ⟨a', b', ha', hb', h'⟩ := v
  change triangular a b (h.val : ℤ) = triangular a' b' (h'.val : ℤ) at he
  have hproj := congrArg (fun K : AddSubgroup (ℤ × ℤ) =>
    (K.map (AddMonoidHom.fst ℤ ℤ)).index) he
  simp only [triangular_projection, Int.index_zmultiples, Int.natAbs_natCast] at hproj
  subst a'
  have hvert := congrArg (fun K : AddSubgroup (ℤ × ℤ) =>
    (K.comap (AddMonoidHom.inr ℤ ℤ)).index) he
  simp only [triangular_vertical ha, Int.index_zmultiples, Int.natAbs_natCast] at hvert
  subst b'
  have hh : ((a : ℤ), (h.val : ℤ)) ∈ triangular a b (h'.val : ℤ) :=
    he ▸ generator_left_mem a b (h.val : ℤ)
  obtain ⟨k, l, hk, hl⟩ := mem_triangular.mp hh
  have ha0 : (a : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha
  have hk1 : k = 1 := by
    apply mul_left_cancel₀ ha0
    simpa using hk.symm
  have hhEq : (h'.val : ℤ) = h.val := by
    apply eq_of_mod_bounds (m := (b : ℤ)) (by positivity) (by positivity)
      (by exact_mod_cast h'.isLt) (by exact_mod_cast h.isLt)
    refine ⟨l, ?_⟩
    simp only [hk1, mul_one] at hl
    linarith
  have : h' = h := Fin.ext (by exact_mod_cast hhEq)
  subst h'
  rfl

theorem LatticeBasis.exists_of_finite_index (H : AddSubgroup (ℤ × ℤ)) [hH : H.FiniteIndex] :
    ∃ q : LatticeBasis, q.subgroup = H := by
  have hn : 0 < H.index := Nat.pos_of_ne_zero hH.index_ne_zero
  have hx0 : ((H.index : ℤ), 0) ∈ H := by
    simpa using H.nsmul_index_mem ((1, 0) : ℤ × ℤ)
  have hy0 : (0, (H.index : ℤ)) ∈ H := by
    simpa using H.nsmul_index_mem ((0, 1) : ℤ × ℤ)
  obtain ⟨a, ha, hproj⟩ := int_subgroup_generator (H.map (AddMonoidHom.fst ℤ ℤ))
    ⟨H.index, hn, ⟨((H.index : ℤ), 0), hx0, rfl⟩⟩
  obtain ⟨b, hb, hvert⟩ := int_subgroup_generator (H.comap (AddMonoidHom.inr ℤ ℤ))
    ⟨H.index, hn, hy0⟩
  have hva : (a : ℤ) ∈ H.map (AddMonoidHom.fst ℤ ℤ) := by
    rw [hproj]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by simp⟩
  obtain ⟨⟨x, z⟩, hz, hxa⟩ := hva
  change x = (a : ℤ) at hxa
  subst x
  have hright : (0, (b : ℤ)) ∈ H := by
    change (b : ℤ) ∈ H.comap (AddMonoidHom.inr ℤ ℤ)
    rw [hvert]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by simp⟩
  let t := z % (b : ℤ)
  have hleft : ((a : ℤ), t) ∈ H := by
    have hh := H.sub_mem hz (H.zsmul_mem hright (z / (b : ℤ)))
    change ((a : ℤ) - (z / (b : ℤ)) • (0 : ℤ), z - (z / (b : ℤ)) • (b : ℤ)) ∈ H at hh
    simpa [t, zsmul_eq_mul, Int.emod_def, mul_comm] using hh
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have ht0 : 0 ≤ t := Int.emod_nonneg _ hb'.ne'
  have ht : t < (b : ℤ) := Int.emod_lt_of_pos _ hb'
  let q : LatticeBasis := ⟨a, b, ha, hb, ⟨t.toNat, by omega⟩⟩
  refine ⟨q, ?_⟩
  change triangular a b (t.toNat : ℤ) = H
  rw [Int.toNat_of_nonneg ht0]
  apply le_antisymm
  · intro x hx
    obtain ⟨k, l, hk, hl⟩ := mem_triangular.mp hx
    have hsum := H.add_mem (H.zsmul_mem hleft k) (H.zsmul_mem hright l)
    convert hsum using 1
    apply Prod.ext
    · simpa [zsmul_eq_mul, mul_comm] using hk
    · simpa [zsmul_eq_mul, mul_comm] using hl
  · intro x hx
    have hp : x.1 ∈ H.map (AddMonoidHom.fst ℤ ℤ) := ⟨x, hx, rfl⟩
    rw [hproj] at hp
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hp
    have hk' : x.1 = (a : ℤ) * k := by simpa [zsmul_eq_mul, mul_comm] using hk.symm
    have hy : x.2 - t * k ∈ H.comap (AddMonoidHom.inr ℤ ℤ) := by
      have hsub := H.sub_mem hx (H.zsmul_mem hleft k)
      change (x.1 - k • (a : ℤ), x.2 - k • t) ∈ H at hsub
      change (0, x.2 - t * k) ∈ H
      simpa [hk', zsmul_eq_mul, mul_comm] using hsub
    rw [hvert] at hy
    obtain ⟨l, hl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    refine mem_triangular.mpr ⟨k, l, hk', ?_⟩
    rw [zsmul_eq_mul] at hl
    change l * (b : ℤ) = x.2 - t * k at hl
    calc
      x.2 = t * k + (x.2 - t * k) := by ring
      _ = _ := by rw [← hl, mul_comm l]

noncomputable def integralLatticeBasisEquiv :
    LatticeBasis ≃ {H : AddSubgroup (ℤ × ℤ) // H.FiniteIndex} :=
  Equiv.ofBijective
    (fun q => ⟨q.subgroup, ⟨by rw [q.index_subgroup]; exact mul_ne_zero q.a_pos.ne' q.b_pos.ne'⟩⟩)
    ⟨fun x y h => LatticeBasis.subgroup_injective (congrArg Subtype.val h), fun H => by
      have : H.val.FiniteIndex := H.property
      obtain ⟨q, hq⟩ := LatticeBasis.exists_of_finite_index H.val
      exact ⟨q, Subtype.ext hq⟩⟩

end NormalDensity



namespace NormalDensity

/-- The semidirect product of an additive abelian group by inversion. -/
inductive GeneralizedDihedral (V : Type*) where
  | r : V → GeneralizedDihedral V
  | s : V → GeneralizedDihedral V

namespace GeneralizedDihedral

variable {V : Type*} [AddCommGroup V]

private def mul : GeneralizedDihedral V → GeneralizedDihedral V → GeneralizedDihedral V
  | r a, r b => r (a + b)
  | r a, s b => s (a + b)
  | s a, r b => s (a - b)
  | s a, s b => r (a - b)

private def inv : GeneralizedDihedral V → GeneralizedDihedral V
  | r a => r (-a)
  | s a => s a

instance : Group (GeneralizedDihedral V) where
  one := r 0
  mul := mul
  inv := inv
  mul_assoc x y z := by
    change mul (mul x y) z = mul x (mul y z)
    cases x <;> cases y <;> cases z <;> simp [mul, sub_eq_add_neg, add_assoc] <;> abel
  one_mul x := by
    change mul (r 0) x = x
    cases x <;> simp [mul]
  mul_one x := by
    change mul x (r 0) = x
    cases x <;> simp [mul]
  inv_mul_cancel x := by
    change mul (inv x) x = r 0
    cases x <;> simp [mul, inv]

@[simp] theorem r_mul_r (a b : V) : r a * r b = r (a + b) := rfl
@[simp] theorem r_mul_s (a b : V) : r a * s b = s (a + b) := rfl
@[simp] theorem s_mul_r (a b : V) : s a * r b = s (a - b) := rfl
@[simp] theorem s_mul_s (a b : V) : s a * s b = r (a - b) := rfl
@[simp] theorem r_inv (a : V) : (r a)⁻¹ = r (-a) := rfl
@[simp] theorem s_inv (a : V) : (s a)⁻¹ = s a := rfl
@[simp] theorem r_zero : r (0 : V) = 1 := rfl

theorem r_pow (a : V) (n : ℕ) : r a ^ n = r (n • a) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, r_mul_r, succ_nsmul]

theorem s_sq (a : V) : s a ^ 2 = 1 := by
  simp [pow_two]

def rotations (H : Subgroup (GeneralizedDihedral V)) : AddSubgroup V where
  carrier := {a | r a ∈ H}
  zero_mem' := by change r 0 ∈ H; simp
  add_mem' {a b} ha hb := by
    change r (a + b) ∈ H
    rw [← r_mul_r]
    exact H.mul_mem ha hb
  neg_mem' {a} ha := by
    change r (-a) ∈ H
    rw [← r_inv]
    exact H.inv_mem ha

@[simp] theorem mem_rotations (H : Subgroup (GeneralizedDihedral V)) (a : V) :
    a ∈ rotations H ↔ r a ∈ H := Iff.rfl

private def subgroupCarrier (U : AddSubgroup V) (c : Option (V ⧸ U)) :
    Set (GeneralizedDihedral V)
  | r a => a ∈ U
  | s a => some ((a : V ⧸ U)) = c

/-- A rotational subgroup, with an optional coset of reflections. -/
def fromCoset (U : AddSubgroup V) (c : Option (V ⧸ U)) :
    Subgroup (GeneralizedDihedral V) where
  carrier := subgroupCarrier U c
  one_mem' := U.zero_mem
  mul_mem' := by
    intro a b ha hb
    cases a with
    | r a =>
      have ha' := (QuotientAddGroup.eq_zero_iff a).mpr ha
      cases b with
      | r b => exact U.add_mem ha hb
      | s b =>
        change some ((a + b : V) : V ⧸ U) = c
        rw [QuotientAddGroup.mk_add, ha', zero_add]
        exact hb
    | s a =>
      cases b with
      | r b =>
        have hb' := (QuotientAddGroup.eq_zero_iff b).mpr hb
        change some ((a - b : V) : V ⧸ U) = c
        rw [QuotientAddGroup.mk_sub, hb', sub_zero]
        exact ha
      | s b =>
        have heq : (a : V ⧸ U) = (b : V ⧸ U) := Option.some.inj (ha.trans hb.symm)
        exact (QuotientAddGroup.eq_zero_iff _).mp (by rw [QuotientAddGroup.mk_sub, heq, sub_self])
  inv_mem' := by
    rintro (a | a) ha
    · exact U.neg_mem ha
    · exact ha

@[simp] theorem r_mem_fromCoset (U : AddSubgroup V) (c : Option (V ⧸ U)) (a : V) :
    r a ∈ fromCoset U c ↔ a ∈ U := Iff.rfl

@[simp] theorem s_mem_fromCoset (U : AddSubgroup V) (c : Option (V ⧸ U)) (a : V) :
    s a ∈ fromCoset U c ↔ some ((a : V ⧸ U)) = c := Iff.rfl

theorem rotations_fromCoset (U : AddSubgroup V) (c : Option (V ⧸ U)) :
    rotations (fromCoset U c) = U := by
  ext a
  simp

private theorem same_reflection_coset {H : Subgroup (GeneralizedDihedral V)} {a b : V}
    (ha : s a ∈ H) :
    s b ∈ H ↔ (b : V ⧸ rotations H) = (a : V ⧸ rotations H) := by
  constructor
  · intro hb
    have hm : r (b - a) ∈ H := by simpa using H.mul_mem hb ha
    exact sub_eq_zero.mp (by
      rw [← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
      exact hm)
  · intro hab
    have hm : r (b - a) ∈ H := by
      change b - a ∈ rotations H
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, hab, sub_self]
    simpa using H.mul_mem hm ha

theorem eq_fromCoset (H : Subgroup (GeneralizedDihedral V)) :
    ∃ c : Option (V ⧸ rotations H), H = fromCoset (rotations H) c := by
  by_cases h : ∃ a, s a ∈ H
  · obtain ⟨a, ha⟩ := h
    refine ⟨some (a : V ⧸ rotations H), ?_⟩
    ext x
    cases x with
    | r b => simp
    | s b => simpa using same_reflection_coset ha (b := b)
  · refine ⟨none, ?_⟩
    ext x
    cases x with
    | r b => simp
    | s b => simpa using (fun hb => h ⟨b, hb⟩ : s b ∉ H)

theorem fromCoset_injective (U : AddSubgroup V) : Function.Injective (fromCoset U) := by
  intro c d h
  cases c with
  | none =>
    cases d with
    | none => rfl
    | some d =>
      obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective d
      have hm : s b ∈ fromCoset U (some (b : V ⧸ U)) := by simp
      rw [← h] at hm
      simp at hm
  | some c =>
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective c
    have hm : s a ∈ fromCoset U (some (a : V ⧸ U)) := by simp
    rwa [h, s_mem_fromCoset] at hm

noncomputable def quotient_fromCoset_none (U : AddSubgroup V) :
    (GeneralizedDihedral V ⧸ fromCoset U none) ≃ Sum (V ⧸ U) (V ⧸ U) := by
  let f : GeneralizedDihedral V → Sum (V ⧸ U) (V ⧸ U)
    | r a => Sum.inl (a : V ⧸ U)
    | s a => Sum.inr (a : V ⧸ U)
  have heq (x y : GeneralizedDihedral V) :
      QuotientGroup.leftRel (fromCoset U none) x y ↔ f x = f y := by
    rw [QuotientGroup.leftRel_apply]
    cases x <;> cases y <;>
      simp [f, QuotientAddGroup.eq, sub_eq_add_neg, add_comm]
    constructor <;> intro h <;> simpa [add_comm] using U.neg_mem h
  let map : (GeneralizedDihedral V ⧸ fromCoset U none) → Sum (V ⧸ U) (V ⧸ U) :=
    Quotient.lift f (fun x y h => (heq x y).mp h)
  refine Equiv.ofBijective map ⟨?_, ?_⟩
  · intro x y
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    exact fun h => Quotient.sound ((heq a b).mpr h)
  · rintro (a | a)
    · obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective a
      exact ⟨(r b : GeneralizedDihedral V), rfl⟩
    · obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective a
      exact ⟨(s b : GeneralizedDihedral V), rfl⟩

noncomputable def quotient_fromCoset_some (U : AddSubgroup V) (c : V ⧸ U) :
    (V ⧸ U) ≃ (GeneralizedDihedral V ⧸ fromCoset U (some c)) := by
  let H := fromCoset U (some c)
  let map : (V ⧸ U) → (GeneralizedDihedral V ⧸ H) :=
    Quotient.lift (fun a => (r a : GeneralizedDihedral V)) (by
      intro a b hab
      apply QuotientGroup.eq.mpr
      change -a + b ∈ U
      exact QuotientAddGroup.eq.mp (Quotient.sound hab))
  refine Equiv.ofBijective map ⟨?_, ?_⟩
  · intro x y
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
    intro he
    apply QuotientAddGroup.eq.mpr
    change r (-a + b) ∈ H
    exact QuotientGroup.eq.mp he
  · intro x
    obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective x
    cases d with
    | r a => exact ⟨(a : V ⧸ U), rfl⟩
    | s a =>
      obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective c
      refine ⟨((a - b : V) : V ⧸ U), ?_⟩
      apply QuotientGroup.eq.mpr
      change some ((-(a - b) + a : V) : V ⧸ U) = some c
      simpa [sub_eq_add_neg, add_comm, add_left_comm] using congrArg some hb

theorem normal_fromCoset_none (U : AddSubgroup V) : (fromCoset U none).Normal := by
  constructor
  rintro (a | a) ha (b | b)
  · simpa [sub_eq_add_neg, add_comm, add_left_comm] using ha
  · simpa [sub_eq_add_neg, add_comm, add_left_comm] using U.neg_mem ha
  · simp at ha
  · simp at ha

theorem normal_fromCoset_some_iff (U : AddSubgroup V) (c : V ⧸ U)
    (h2 : Function.Surjective (fun v : V => 2 • v)) :
    (fromCoset U (some c)).Normal ↔ U = ⊤ := by
  constructor
  · intro h
    apply top_unique
    intro x _
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨b, hb⟩ := h2 x
    have hs : s a ∈ fromCoset U (some c) := by simp [ha]
    have hc := h.conj_mem (s a) hs (r b)
    simp only [r_inv, r_mul_s, s_mul_r, s_mem_fromCoset, Option.some.injEq] at hc
    have hcalc : b + a - -b = 2 • b + a := by rw [two_nsmul]; abel
    rw [hcalc, show 2 • b = x from hb, QuotientAddGroup.mk_add, ha] at hc
    exact (QuotientAddGroup.eq_zero_iff x).mp (add_right_cancel (hc.trans (zero_add c).symm))
  · rintro rfl
    suffices fromCoset (⊤ : AddSubgroup V) (some c) = ⊤ by rw [this]; infer_instance
    ext x
    cases x with
    | r a => simp
    | s a =>
      obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective c
      have he : (a : V ⧸ (⊤ : AddSubgroup V)) = (b : V ⧸ (⊤ : AddSubgroup V)) :=
        QuotientAddGroup.eq.mpr (by simp)
      rw [hb] at he
      simp [he]

end GeneralizedDihedral

end NormalDensity



namespace NormalDensity

abbrev PrimeSum {ι : Type*} (p : ι → ℕ) := Π₀ i : ι, ZMod (p i)

section PrimeSum

variable {ι : Type*} [DecidableEq ι] (p : ι → ℕ) [hp : ∀ i, Fact (Nat.Prime (p i))]

omit [DecidableEq ι] in
private theorem prime_at (i : ι) : (p i).Prime := (hp i).out

omit [DecidableEq ι] in
private theorem coprime_at_ne (hinj : Function.Injective p) {i j : ι} (hij : i ≠ j) :
    (p i).Coprime (p j) :=
  (Nat.Prime.coprime_iff_not_dvd (prime_at p i)).mpr
    (fun h => hij (hinj ((Nat.prime_dvd_prime_iff_eq (prime_at p i) (prime_at p j)).mp h)))

/- The other primes in the support can be annihilated by one scalar. -/
theorem extract_coordinate (hinj : Function.Injective p) (x : PrimeSum p) (i : ι) :
    ∃ n : ℕ, n • x = (DFinsupp.single i (x i) : PrimeSum p) := by
  classical
  let k := ∏ j ∈ x.support.erase i, p j
  have hco : k.Coprime (p i) := Nat.Coprime.symm (Nat.Coprime.prod_right
    (fun j hj => coprime_at_ne p hinj (Finset.ne_of_mem_erase hj).symm))
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime k (p i)).mpr hco
  let n := (↑u⁻¹ : ZMod (p i)).val * k
  refine ⟨n, ?_⟩
  ext j
  by_cases hj : j = i
  · subst j
    rw [DFinsupp.nsmul_apply, DFinsupp.single_eq_same, nsmul_eq_mul]
    dsimp only [n]
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← hu]
    rw [u.inv_mul, one_mul]
  · rw [DFinsupp.nsmul_apply, DFinsupp.single_eq_of_ne hj, nsmul_eq_mul]
    by_cases hxj : x j = 0
    · simp [hxj]
    · have hdiv : p j ∣ k :=
        Finset.dvd_prod_of_mem p (Finset.mem_erase.mpr ⟨hj, DFinsupp.mem_support_iff.mpr hxj⟩)
      have hk : (k : ZMod (p j)) = 0 := (ZMod.natCast_eq_zero_iff k (p j)).mpr hdiv
      dsimp only [n]
      rw [Nat.cast_mul, hk, mul_zero, zero_mul]

private theorem single_mem_of_other_nezero (U : AddSubgroup (PrimeSum p)) (i : ι)
    {b : ZMod (p i)} (hb : b ≠ 0) (hm : DFinsupp.single i b ∈ U) (a : ZMod (p i)) :
    DFinsupp.single i a ∈ U := by
  classical
  let n := (a / b).val
  have hh := U.nsmul_mem hm n
  have heq : n • (DFinsupp.single i b : PrimeSum p) = DFinsupp.single i a := by
    ext j
    by_cases hj : j = i
    · subst j
      rw [DFinsupp.nsmul_apply, DFinsupp.single_eq_same, DFinsupp.single_eq_same,
        nsmul_eq_mul]
      dsimp only [n]
      rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hb]
    · simp [DFinsupp.single_eq_of_ne hj]
  rwa [heq] at hh

def omitted (U : AddSubgroup (PrimeSum p)) : Set ι :=
  {i | (DFinsupp.single i (1 : ZMod (p i)) : PrimeSum p) ∉ U}

private theorem coordinate_zero_of_omitted (hinj : Function.Injective p)
    {U : AddSubgroup (PrimeSum p)} {x : PrimeSum p} (hx : x ∈ U)
    {i : ι} (hi : i ∈ omitted p U) : x i = 0 := by
  by_contra hx0
  obtain ⟨n, hn⟩ := extract_coordinate p hinj x i
  have hm : DFinsupp.single i (x i) ∈ U := hn ▸ U.nsmul_mem hx n
  exact hi (single_mem_of_other_nezero p U i hx0 hm 1)

theorem mem_iff_omitted (hinj : Function.Injective p) (U : AddSubgroup (PrimeSum p))
    (x : PrimeSum p) : x ∈ U ↔ ∀ i ∈ omitted p U, x i = 0 := by
  classical
  refine ⟨fun hx i hi => coordinate_zero_of_omitted p hinj hx hi, ?_⟩
  intro h
  rw [← DFinsupp.sum_single (f := x)]
  apply U.sum_mem
  intro i _
  by_cases hi : i ∈ omitted p U
  · rw [h i hi, DFinsupp.single_zero]
    exact U.zero_mem
  · have hmem : (DFinsupp.single i (1 : ZMod (p i)) : PrimeSum p) ∈ U := by
      by_contra hne
      exact hi hne
    exact single_mem_of_other_nezero p U i one_ne_zero hmem (x i)

theorem omitted_finite (hinj : Function.Injective p) (U : AddSubgroup (PrimeSum p))
    [U.FiniteIndex] : (omitted p U).Finite := by
  classical
  let f : omitted p U → PrimeSum p ⧸ U :=
    fun i => (DFinsupp.single i.val (1 : ZMod (p i.val)) : PrimeSum p)
  have hf : Function.Injective f := by
    intro i j he
    by_contra hne
    have hne' : i.val ≠ j.val := fun h => hne (Subtype.ext h)
    have heq := QuotientAddGroup.eq.mp he
    have hz := coordinate_zero_of_omitted p hinj heq i.property
    simp [DFinsupp.single_eq_of_ne hne'] at hz
  have : Finite (omitted p U) := Finite.of_injective f hf
  exact Set.toFinite _

def sparseKernel (F : Finset ι) : AddSubgroup (PrimeSum p) where
  carrier := {x | ∀ i ∈ F, x i = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by intro i hi; simp [hx i hi, hy i hi]
  neg_mem' {x} hx := by intro i hi; simp [hx i hi]

theorem omitted_sparseKernel (F : Finset ι) :
    omitted p (sparseKernel p F) = (F : Set ι) := by
  classical
  ext i
  change ¬(∀ j ∈ F, (DFinsupp.single i 1 : PrimeSum p) j = 0) ↔ i ∈ F
  constructor
  · intro hn
    by_contra hi
    exact hn (fun j hj => DFinsupp.single_eq_of_ne (by
      intro he
      exact hi (he ▸ hj)))
  · intro hi hn
    exact one_ne_zero (DFinsupp.single_eq_same.symm.trans (hn i hi))

theorem sparseKernel_eq (hinj : Function.Injective p) (U : AddSubgroup (PrimeSum p))
    [U.FiniteIndex] : sparseKernel p (omitted_finite p hinj U).toFinset = U := by
  classical
  ext x
  change (∀ i ∈ (omitted_finite p hinj U).toFinset, x i = 0) ↔ x ∈ U
  rw [mem_iff_omitted p hinj U]
  simp

private def coordinateProjection (F : Finset ι) :
    PrimeSum p →+ ((i : F) → ZMod (p i.val)) where
  toFun x i := x i.val
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem coordinateProjection_surj (F : Finset ι) :
    Function.Surjective (coordinateProjection p F) := by
  classical
  intro a
  refine ⟨∑ i : F, DFinsupp.single i.val (a i), ?_⟩
  ext i
  change (∑ j : F, DFinsupp.single j.val (a j) : PrimeSum p) i.val = a i
  rw [DFinsupp.finsetSum_apply]
  exact (Finset.sum_eq_single i
    (fun j _ hji => DFinsupp.single_eq_of_ne (fun h => hji (Subtype.ext h.symm)))
    (fun h => (h (Finset.mem_univ i)).elim)).trans DFinsupp.single_eq_same

noncomputable def sparseKernelQuotient (F : Finset ι) :
    (PrimeSum p ⧸ sparseKernel p F) ≃ ((i : F) → ZMod (p i.val)) := by
  have he : (coordinateProjection p F).ker = sparseKernel p F := by
    ext x
    show coordinateProjection p F x = 0 ↔ ∀ i ∈ F, x i = 0
    constructor
    · intro h i hi
      exact congrFun h ⟨i, hi⟩
    · intro h
      funext i
      exact h i.val i.property
  rw [← he]
  exact (QuotientAddGroup.quotientKerEquivOfSurjective _
    (coordinateProjection_surj p F)).toEquiv

theorem sparseKernel_index (F : Finset ι) :
    (sparseKernel p F).index = ∏ i ∈ F, p i := by
  classical
  have hn : ∀ i : F, NeZero (p i.val) := fun i => ⟨(prime_at p i.val).ne_zero⟩
  rw [AddSubgroup.index, Nat.card_congr (sparseKernelQuotient p F), Nat.card_pi]
  simp [Nat.card_eq_fintype_card, ZMod.card, Finset.prod_attach]

omit [DecidableEq ι] in
theorem primeSum_two_surjective (hodd : ∀ i, p i ≠ 2) :
    Function.Surjective (fun x : PrimeSum p => 2 • x) := by
  intro x
  let y := DFinsupp.mapRange (fun i (a : ZMod (p i)) => (2 : ZMod (p i))⁻¹ * a)
    (fun _ => mul_zero _) x
  refine ⟨y, ?_⟩
  ext i
  have ht : (2 : ZMod (p i)) ≠ 0 := by
    change ((2 : ℕ) : ZMod (p i)) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h => hodd i (Nat.dvd_prime Nat.prime_two |>.mp h |>.resolve_left (prime_at p i).ne_one)
  change (2 • y : PrimeSum p) i = x i
  rw [DFinsupp.nsmul_apply, DFinsupp.mapRange_apply, nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc,
    mul_inv_cancel₀ ht, one_mul]

theorem primeSum_killed (x : PrimeSum p) :
    ∃ F : Finset ι, (∏ i ∈ F, p i) • x = 0 := by
  classical
  refine ⟨x.support, ?_⟩
  ext i
  rw [DFinsupp.nsmul_apply, nsmul_eq_mul, DFinsupp.zero_apply]
  by_cases hi : i ∈ x.support
  · have hd : p i ∣ ∏ j ∈ x.support, p j := Finset.dvd_prod_of_mem p hi
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_mul]
  · have hz : x i = 0 := by simpa [DFinsupp.mem_support_iff] using hi
    rw [hz, mul_zero]

end PrimeSum

end NormalDensity

namespace NormalDensity

open Filter
open scoped BigOperators Topology
open GeneralizedDihedral

section DihedralFactors

variable {ι : Type*} [DecidableEq ι] (p : ι → ℕ) [hp : ∀ i, Fact (Nat.Prime (p i))]

abbrev DihedralSpec :=
  Σ F : Finset ι, Option (PrimeSum p ⧸ sparseKernel p F)

private def dihedralSubgroup (a : DihedralSpec p) : Subgroup (GeneralizedDihedral (PrimeSum p)) :=
  fromCoset (sparseKernel p a.1) a.2

private def specSize (F : Finset ι) : ℕ := ∏ i ∈ F, p i

omit [DecidableEq ι] in
private theorem specSize_pos (F : Finset ι) : 0 < specSize p F :=
  Finset.prod_pos (fun i _ => (hp i).out.pos)

private theorem dihedralSubgroup_index (F : Finset ι) (c : Option (PrimeSum p ⧸ sparseKernel p F)) :
    (dihedralSubgroup p ⟨F, c⟩).index =
      c.elim (2 * specSize p F) (fun _ => specSize p F) := by
  have hidx : (sparseKernel p F).index = specSize p F := sparseKernel_index p F
  have : (sparseKernel p F).FiniteIndex := ⟨hidx.symm ▸ (specSize_pos p F).ne'⟩
  unfold dihedralSubgroup
  cases c with
  | none =>
    change Nat.card (GeneralizedDihedral (PrimeSum p) ⧸ fromCoset (sparseKernel p F) none) =
      2 * specSize p F
    rw [Nat.card_congr (quotient_fromCoset_none _), Nat.card_sum]
    change (sparseKernel p F).index + (sparseKernel p F).index = 2 * specSize p F
    rw [hidx, two_mul]
  | some a =>
    change Nat.card (GeneralizedDihedral (PrimeSum p) ⧸ fromCoset (sparseKernel p F) (some a)) =
      specSize p F
    exact (Nat.card_congr (quotient_fromCoset_some _ a).symm).trans hidx

private def dihedralSubgroupFinite (a : DihedralSpec p) :
    FiniteIndexSubgroup (GeneralizedDihedral (PrimeSum p)) :=
  ⟨dihedralSubgroup p a, ⟨by
    rcases a with ⟨F, c⟩
    rw [dihedralSubgroup_index]
    cases c <;> simp [(specSize_pos p F).ne']⟩⟩

private theorem dihedralSubgroup_injective : Function.Injective (dihedralSubgroupFinite p) := by
  rintro ⟨F, c⟩ ⟨G, d⟩ h
  have he : fromCoset (sparseKernel p F) c = fromCoset (sparseKernel p G) d := congrArg Subtype.val h
  have hr := congrArg rotations he
  simp only [rotations_fromCoset] at hr
  have hF := congrArg (omitted p) hr
  simp only [omitted_sparseKernel] at hF
  have hFG := Finset.coe_injective hF
  subst G
  have hcd := fromCoset_injective _ he
  subst d
  rfl

private theorem dihedralSubgroup_surjective (hinj : Function.Injective p) :
    Function.Surjective (dihedralSubgroupFinite p) := by
  intro H
  obtain ⟨c, hH⟩ := eq_fromCoset H.val
  have hfinH : Finite ((GeneralizedDihedral (PrimeSum p)) ⧸ H.val) :=
    Subgroup.finiteIndex_iff_finite_quotient.mp H.property
  have hfinU : (rotations H.val).FiniteIndex := by
    apply AddSubgroup.finiteIndex_iff_finite_quotient.mpr
    rw [hH] at hfinH
    cases c with
    | none =>
      let Q := PrimeSum p ⧸ rotations H.val
      have : Finite (Sum Q Q) := Finite.of_equiv _ (quotient_fromCoset_none (rotations H.val))
      exact Finite.of_injective (Sum.inl : Q → Sum Q Q) Sum.inl_injective
    | some a =>
      exact Finite.of_equiv _ (quotient_fromCoset_some (rotations H.val) a).symm
  let F := (omitted_finite p hinj (rotations H.val)).toFinset
  have hF : sparseKernel p F = rotations H.val := sparseKernel_eq p hinj _
  have hcast (U : AddSubgroup (PrimeSum p)) (he : sparseKernel p F = U)
      (d : Option (PrimeSum p ⧸ U)) : ∃ e, fromCoset (sparseKernel p F) e = fromCoset U d := by
    subst U
    exact ⟨d, rfl⟩
  obtain ⟨e, he⟩ := hcast (rotations H.val) hF c
  exact ⟨⟨F, e⟩, Subtype.ext (he.trans hH.symm)⟩

noncomputable def dihedralSpecEquiv (hinj : Function.Injective p) :
    DihedralSpec p ≃ FiniteIndexSubgroup (GeneralizedDihedral (PrimeSum p)) :=
  Equiv.ofBijective _ ⟨dihedralSubgroup_injective p, dihedralSubgroup_surjective p hinj⟩

private theorem sparseKernel_eq_top_iff (F : Finset ι) :
    sparseKernel p F = ⊤ ↔ F = ∅ := by
  constructor
  · intro h
    have hf := omitted_sparseKernel p F
    rw [h] at hf
    simpa [omitted] using hf.symm
  · rintro rfl
    ext x
    change (∀ i ∈ (∅ : Finset ι), x i = 0) ↔ True
    simp

private theorem normal_dihedralSubgroup_some (hodd : ∀ i, p i ≠ 2) (F : Finset ι)
    (a : PrimeSum p ⧸ sparseKernel p F) :
    (dihedralSubgroup p ⟨F, some a⟩).Normal ↔ F = ∅ :=
  (normal_fromCoset_some_iff (sparseKernel p F) a (primeSum_two_surjective p hodd)).trans
    (sparseKernel_eq_top_iff p F)

noncomputable def inverseSquare {G : Type*} [Group G] (H : FiniteIndexSubgroup G) : ℝ :=
  (((H.val.index : ℕ) : ℝ) ^ 2)⁻¹

private noncomputable def specWeight (F : Finset ι)
    (c : Option (PrimeSum p ⧸ sparseKernel p F)) : ℝ :=
  inverseSquare (dihedralSubgroupFinite p ⟨F, c⟩)

private theorem inverseSquare_nonneg {G : Type*} [Group G] (H : FiniteIndexSubgroup G) :
    0 ≤ inverseSquare H := by unfold inverseSquare; positivity

private theorem quotient_card_sparse (F : Finset ι) :
    Nat.card (PrimeSum p ⧸ sparseKernel p F) = specSize p F := sparseKernel_index p F

private theorem sparse_finite (F : Finset ι) : (sparseKernel p F).FiniteIndex :=
  ⟨by rw [sparseKernel_index]; exact (specSize_pos p F).ne'⟩

private theorem specWeight_none (F : Finset ι) :
    specWeight p F none = (1 / 4 : ℝ) * (((specSize p F : ℕ) : ℝ) ^ 2)⁻¹ := by
  unfold specWeight inverseSquare
  change (((dihedralSubgroup p ⟨F, none⟩).index : ℝ) ^ 2)⁻¹ = _
  rw [dihedralSubgroup_index]
  simp only [Option.elim_none, Nat.cast_mul, Nat.cast_ofNat, mul_pow, mul_inv]
  norm_num

private theorem specWeight_some (F : Finset ι) (c : PrimeSum p ⧸ sparseKernel p F) :
    specWeight p F (some c) = (((specSize p F : ℕ) : ℝ) ^ 2)⁻¹ := by
  unfold specWeight inverseSquare
  change (((dihedralSubgroup p ⟨F, some c⟩).index : ℝ) ^ 2)⁻¹ = _
  rw [dihedralSubgroup_index]
  rfl

private theorem specWeight_sum (F : Finset ι) :
    (∑' c, specWeight p F c) =
      (1 / 4 : ℝ) * (((specSize p F : ℕ) : ℝ) ^ 2)⁻¹ + ((specSize p F : ℕ) : ℝ)⁻¹ := by
  classical
  have := sparse_finite p F
  let _ := Fintype.ofFinite (PrimeSum p ⧸ sparseKernel p F)
  rw [tsum_fintype, Fintype.sum_option, specWeight_none]
  simp only [specWeight_some, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card, quotient_card_sparse]
  have hpos : (specSize p F : ℝ) ≠ 0 := by exact_mod_cast (specSize_pos p F).ne'
  field_simp

private noncomputable def normalSpecWeight (F : Finset ι)
    (c : Option (PrimeSum p ⧸ sparseKernel p F)) : ℝ := by
  classical
  exact if (dihedralSubgroup p ⟨F, c⟩).Normal then specWeight p F c else 0

private theorem normalSpecWeight_sum (hodd : ∀ i, p i ≠ 2) (F : Finset ι) :
    (∑' c, normalSpecWeight p F c) =
      (1 / 4 : ℝ) * (((specSize p F : ℕ) : ℝ) ^ 2)⁻¹ + (if F = ∅ then 1 else 0) := by
  classical
  have := sparse_finite p F
  let _ := Fintype.ofFinite (PrimeSum p ⧸ sparseKernel p F)
  rw [tsum_fintype, Fintype.sum_option]
  have hn : (dihedralSubgroup p ⟨F, none⟩).Normal := normal_fromCoset_none _
  have hs (a : PrimeSum p ⧸ sparseKernel p F) :=
    normal_dihedralSubgroup_some p hodd F a
  simp only [normalSpecWeight, hn, if_pos, specWeight_none, hs, specWeight_some]
  by_cases hF : F = ∅
  · subst F
    simp [specSize, ← Nat.card_eq_fintype_card, quotient_card_sparse]
  · simp [hF]

noncomputable def primeEuler (p : ι → ℕ) (k : ℕ) : ℝ :=
  ∏' i, (1 + ((p i : ℝ)⁻¹) ^ k)

omit [DecidableEq ι] hp in
private theorem inv_specSize_eq (F : Finset ι) (k : ℕ) :
    (((specSize p F : ℝ) ^ k)⁻¹) = ∏ i ∈ F, ((p i : ℝ)⁻¹) ^ k := by
  simp [specSize, ← Finset.prod_pow, ← inv_pow, ← Finset.prod_inv_distrib, Nat.cast_prod]

omit [DecidableEq ι] in
private theorem summable_prime_square (hs : Summable fun i => (p i : ℝ)⁻¹) :
    Summable fun i => ((p i : ℝ)⁻¹) ^ 2 := by
  apply hs.of_nonneg_of_le (fun _ => sq_nonneg _)
  intro i
  have h₁ : 1 ≤ (p i : ℝ) := by exact_mod_cast (hp i).out.one_lt.le
  have h₂ := inv_le_one_of_one_le₀ h₁
  simpa [pow_two] using mul_le_mul_of_nonneg_left h₂ (inv_nonneg.mpr (Nat.cast_nonneg _))

omit [DecidableEq ι] hp in
private theorem summable_inv_specSize {k : ℕ} (hs : Summable fun i => ((p i : ℝ)⁻¹) ^ k) :
    Summable fun F : Finset ι => ((specSize p F : ℝ) ^ k)⁻¹ := by
  simp_rw [inv_specSize_eq]
  exact summable_finsetProd_of_summable_nonneg (fun _ => by positivity) hs

omit [DecidableEq ι] hp in
private theorem tsum_inv_specSize {k : ℕ} (hs : Summable fun i => ((p i : ℝ)⁻¹) ^ k) :
    (∑' F : Finset ι, ((specSize p F : ℝ) ^ k)⁻¹) = primeEuler p k := by
  simp_rw [inv_specSize_eq, primeEuler]
  exact (tprod_one_add (summable_finsetProd_of_summable_nonneg (fun _ => by positivity) hs)).symm

private theorem summable_specWeight (hs : Summable fun i => (p i : ℝ)⁻¹) :
    Summable fun a : DihedralSpec p => specWeight p a.1 a.2 := by
  refine (summable_sigma_of_nonneg (f := fun a : DihedralSpec p => specWeight p a.1 a.2)
    (fun a => inverseSquare_nonneg (dihedralSubgroupFinite p a))).mpr
    ⟨?_, ?_⟩
  · intro F
    have := sparse_finite p F
    let _ := Fintype.ofFinite (Option (PrimeSum p ⧸ sparseKernel p F))
    exact (hasSum_fintype _).summable
  · simp_rw [specWeight_sum]
    refine ((summable_inv_specSize p (summable_prime_square p hs)).mul_left (1 / 4 : ℝ)).add ?_
    simpa only [pow_one] using (summable_inv_specSize p (k := 1) (by simpa only [pow_one] using hs))

private theorem summable_normalSpecWeight (hs : Summable fun i => (p i : ℝ)⁻¹) :
    Summable fun a : DihedralSpec p => normalSpecWeight p a.1 a.2 := by
  apply (summable_specWeight p hs).of_nonneg_of_le
  · intro a
    unfold normalSpecWeight
    split
    · exact inverseSquare_nonneg _
    · exact le_rfl
  · intro a
    unfold normalSpecWeight
    split
    · exact le_rfl
    · exact inverseSquare_nonneg _

theorem summable_dihedral_inverseSquare (hinj : Function.Injective p)
    (hs : Summable fun i => (p i : ℝ)⁻¹) :
    Summable (inverseSquare (G := GeneralizedDihedral (PrimeSum p))) :=
  (dihedralSpecEquiv p hinj).summable_iff.mp (summable_specWeight p hs)

theorem tsum_dihedral_inverseSquare (hinj : Function.Injective p)
    (hs : Summable fun i => (p i : ℝ)⁻¹) :
    (∑' H : FiniteIndexSubgroup (GeneralizedDihedral (PrimeSum p)), inverseSquare H) =
      primeEuler p 1 + primeEuler p 2 / 4 := by
  rw [← (dihedralSpecEquiv p hinj).tsum_eq]
  change (∑' a : DihedralSpec p, specWeight p a.1 a.2) = _
  rw [(summable_specWeight p hs).tsum_sigma']
  · simp_rw [specWeight_sum]
    have h1 : Summable fun F : Finset ι => (specSize p F : ℝ)⁻¹ := by
      simpa only [pow_one] using (summable_inv_specSize p (k := 1) (by simpa only [pow_one] using hs))
    have h2 := summable_inv_specSize p (summable_prime_square p hs)
    rw [(h2.mul_left (1 / 4 : ℝ)).tsum_add h1, tsum_mul_left,
      tsum_inv_specSize p (summable_prime_square p hs)]
    have he := tsum_inv_specSize p (k := 1) (by simpa using hs)
    simp only [pow_one] at he
    rw [he]
    ring
  · intro F
    have := sparse_finite p F
    let _ := Fintype.ofFinite (Option (PrimeSum p ⧸ sparseKernel p F))
    exact (hasSum_fintype _).summable

theorem tsum_dihedral_normal_inverseSquare (hinj : Function.Injective p) (hodd : ∀ i, p i ≠ 2)
    (hs : Summable fun i => (p i : ℝ)⁻¹) :
    (∑' H : {H : FiniteIndexSubgroup (GeneralizedDihedral (PrimeSum p)) // H.val.Normal},
      inverseSquare H.val) = 1 + primeEuler p 2 / 4 := by
  classical
  let S : Set (FiniteIndexSubgroup (GeneralizedDihedral (PrimeSum p))) := {H | H.val.Normal}
  change (∑' H : S, inverseSquare H.val) = _
  rw [tsum_subtype S inverseSquare, ← (dihedralSpecEquiv p hinj).tsum_eq]
  change (∑' a : DihedralSpec p, normalSpecWeight p a.1 a.2) = _
  rw [(summable_normalSpecWeight p hs).tsum_sigma']
  · simp_rw [normalSpecWeight_sum p hodd]
    have h2 := summable_inv_specSize p (summable_prime_square p hs)
    have hOne : Summable (fun F : Finset ι => if F = ∅ then (1 : ℝ) else 0) :=
      (hasSum_ite_eq (∅ : Finset ι) (1 : ℝ)).summable
    rw [(h2.mul_left (1 / 4 : ℝ)).tsum_add hOne, tsum_mul_left,
      tsum_inv_specSize p (summable_prime_square p hs), tsum_ite_eq]
    ring
  · intro F
    have := sparse_finite p F
    let _ := Fintype.ofFinite (Option (PrimeSum p ⧸ sparseKernel p F))
    exact (hasSum_fintype _).summable

end DihedralFactors

end NormalDensity



open Filter
open scoped BigOperators Topology

namespace NormalDensity

private theorem sum_integers (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (k : ℝ)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hs, Finset.sum_insert (by simp), ih, Nat.cast_succ]
    ring

private def weightedMultiples (m n : ℕ) : ℝ :=
  ∑ k ∈ (Finset.Icc 1 n).filter (fun k => m ∣ k), (k : ℝ)

private theorem weightedMultiples_formula {m : ℕ} (hm : 0 < m) (n : ℕ) :
    weightedMultiples m n =
      (m : ℝ) * (((n / m : ℕ) : ℝ) * (((n / m : ℕ) : ℝ) + 1) / 2) := by
  rw [← sum_integers, Finset.mul_sum]
  symm
  unfold weightedMultiples
  refine Finset.sum_bij (fun k _ => m * k) ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right _ _⟩
    · exact Nat.mul_pos hm (by omega)
    · exact Nat.mul_comm k m ▸ (Nat.le_div_iff_mul_le hm).mp hk2
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left hm h
  · intro k hk
    obtain ⟨hkn, q, rfl⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hkn
    have hq : 0 < q := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hk1
    exact ⟨q, Finset.mem_Icc.mpr ⟨hq, (Nat.le_div_iff_mul_le hm).mpr (by
      rwa [Nat.mul_comm])⟩, rfl⟩
  · intro k _
    exact (Nat.cast_mul m k).symm

private theorem nat_div_ratio {m : ℕ} (hm : 0 < m) :
    Tendsto (fun n : ℕ => ((n / m : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 ((m : ℝ)⁻¹)) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ => (m : ℝ)⁻¹ - (n : ℝ)⁻¹)
    (h := fun _ => (m : ℝ)⁻¹)
    (by simpa using tendsto_const_nhds.sub hinv) tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hbound : (n : ℝ) ≤ (((n / m : ℕ) : ℝ) + 1) * (m : ℝ) := by
      have hle : n ≤ (n / m + 1) * m := by
        rw [Nat.add_mul, one_mul, Nat.mul_comm (n / m) m]
        have := Nat.mod_add_div n m
        have := Nat.mod_lt n hm
        omega
      exact_mod_cast hle
    have hq : (n : ℝ) / m ≤ ((n / m : ℕ) : ℝ) + 1 := (div_le_iff₀ hmr).2 hbound
    have hh : (m : ℝ)⁻¹ - (n : ℝ)⁻¹ = ((n : ℝ) / m - 1) / n := by
      field_simp
    rw [hh]
    exact div_le_div_of_nonneg_right (by linarith) hnr.le
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hbound : ((n / m : ℕ) : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self n m
    rw [div_le_iff₀ hnr, inv_mul_eq_div, le_div_iff₀ hmr]
    exact hbound

private theorem weightedMultiples_limit {m : ℕ} (hm : 0 < m) :
    Tendsto (fun n : ℕ => weightedMultiples m n / (n : ℝ) ^ 2) atTop
      (𝓝 ((1 / 2 : ℝ) * (m : ℝ)⁻¹)) := by
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hr := nat_div_ratio hm
  have h := (hr.mul (hr.add hinv)).const_mul ((m : ℝ) / 2)
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hconstant : ((m : ℝ) / 2) * ((m : ℝ)⁻¹ * ((m : ℝ)⁻¹ + 0)) =
      (1 / 2 : ℝ) * (m : ℝ)⁻¹ := by simp only [add_zero]; field_simp
  rw [hconstant] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [weightedMultiples_formula hm]
  field_simp

private theorem weightedMultiples_nonneg (m n : ℕ) : 0 ≤ weightedMultiples m n :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem weightedMultiples_bound {m : ℕ} (hm : 0 < m) (n : ℕ) :
    weightedMultiples m n / (n : ℝ) ^ 2 ≤ (m : ℝ)⁻¹ := by
  let k : ℝ := ((n / m : ℕ) : ℝ)
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  rw [weightedMultiples_formula hm]
  change (m : ℝ) * (k * (k + 1) / 2) / (n : ℝ) ^ 2 ≤ (m : ℝ)⁻¹
  by_cases hk : k = 0
  · simp [hk, inv_nonneg.mpr hmr.le]
  · have hk1 : 1 ≤ k := by
      dsimp only [k] at *
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hk)
    have hkn : k * (m : ℝ) ≤ n := by
      dsimp only [k]
      exact_mod_cast Nat.div_mul_le_self n m
    have hnr : 0 < (n : ℝ) := (mul_pos (by linarith) hmr).trans_le hkn
    have hsq : (k * (m : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := by
      exact pow_le_pow_left₀ (by positivity) hkn _
    have hhalf : k * (k + 1) / 2 ≤ k ^ 2 := by nlinarith
    rw [div_le_iff₀ (sq_pos_of_pos hnr)]
    apply (mul_le_mul_of_nonneg_left hhalf hmr.le).trans
    calc
      (m : ℝ) * k ^ 2 = (m : ℝ)⁻¹ * (k * (m : ℝ)) ^ 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hmr.le)

section WeightedExclusion

variable {ι : Type*} [DecidableEq ι] (p : ι → ℕ)

def avoidsPrimes (n : ℕ) : Prop := ∀ i, ¬p i ∣ n

private noncomputable def allowedIndicator (k : ℕ) : ℝ := by
  classical
  exact if avoidsPrimes p k then 1 else 0

noncomputable def weightedAllowed (n : ℕ) : ℝ := by
  classical
  exact ∑ k ∈ Finset.Icc 1 n, allowedIndicator p k * k

private def primeProduct (F : Finset ι) : ℕ := ∏ i ∈ F, p i

omit [DecidableEq ι] in
private theorem primeProduct_pos (hp : ∀ i, (p i).Prime) (F : Finset ι) :
    0 < primeProduct p F := Finset.prod_pos fun i _ => (hp i).pos

private theorem primeProduct_dvd_iff (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (F : Finset ι) (n : ℕ) : primeProduct p F ∣ n ↔ ∀ i ∈ F, p i ∣ n := by
  constructor
  · intro hn i hi
    exact (Finset.dvd_prod_of_mem p hi).trans hn
  · intro h
    induction F using Finset.induction_on with
    | empty => simp [primeProduct]
    | insert i F hi ih =>
      have hc : (p i).Coprime (primeProduct p F) := Nat.Coprime.prod_right
        (fun j hj => (Nat.coprime_primes (hp i) (hp j)).mpr
          (hinj.ne (by intro he; exact hi (he ▸ hj))))
      rw [primeProduct, Finset.prod_insert hi]
      exact hc.mul_dvd_of_dvd_of_dvd (h i (Finset.mem_insert_self _ _))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private noncomputable def smallPrimes (hinj : Function.Injective p) (n : ℕ) : Finset ι :=
  ((Set.finite_Iic n).preimage hinj.injOn).toFinset

omit [DecidableEq ι] in
private theorem mem_smallPrimes (hinj : Function.Injective p) (n : ℕ) (i : ι) :
    i ∈ smallPrimes p hinj n ↔ p i ≤ n := by
  simp [smallPrimes]

omit [DecidableEq ι] in
private theorem primeProduct_subset_small (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) {F : Finset ι} {n : ℕ} (hn : primeProduct p F ≤ n) :
    F ⊆ smallPrimes p hinj n := by
  intro i hi
  rw [mem_smallPrimes]
  exact (Nat.le_of_dvd (primeProduct_pos p hp F) (Finset.dvd_prod_of_mem p hi)).trans hn

private theorem inclusion_exclusion_prime (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    (∑ F ∈ (smallPrimes p hinj n).powerset,
      (if primeProduct p F ∣ k then (-1 : ℝ) ^ F.card else 0)) =
      allowedIndicator p k := by
  classical
  let T := (smallPrimes p hinj n).filter fun i => p i ∣ k
  rw [← Finset.sum_filter]
  have hsets : ((smallPrimes p hinj n).powerset.filter
      (fun F => primeProduct p F ∣ k)) = T.powerset := by
    ext F
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset, primeProduct_dvd_iff p hp hinj]
    exact ⟨fun h i hi => Finset.mem_filter.mpr ⟨h.1 hi, h.2 i hi⟩,
      fun h => ⟨fun i hi => (Finset.mem_filter.mp (h hi)).1,
        fun i hi => (Finset.mem_filter.mp (h hi)).2⟩⟩
  rw [hsets]
  have hsum : (∑ F ∈ T.powerset, (-1 : ℝ) ^ F.card) = if T = ∅ then 1 else 0 := by
    exact_mod_cast (Finset.sum_powerset_neg_one_pow_card (x := T))
  rw [hsum]
  have hempty : T = ∅ ↔ avoidsPrimes p k := by
    rw [Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro h i hi
      have hpik : p i ≤ k := Nat.le_of_dvd hk hi
      exact h i (Finset.mem_filter.mpr ⟨(mem_smallPrimes p hinj n i).mpr (hpik.trans hkn), hi⟩)
    · intro h i hi
      exact h i (Finset.mem_filter.mp hi).2
  simp only [hempty, allowedIndicator]

private theorem weightedAllowed_tsum (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (n : ℕ) :
    weightedAllowed p n =
      ∑' F : Finset ι, (-1 : ℝ) ^ F.card * weightedMultiples (primeProduct p F) n := by
  classical
  rw [tsum_eq_sum (s := (smallPrimes p hinj n).powerset)]
  · unfold weightedAllowed weightedMultiples
    simp_rw [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    obtain ⟨hk0, hkn⟩ := Finset.mem_Icc.mp hk
    calc
      allowedIndicator p k * (k : ℝ) =
        (∑ F ∈ (smallPrimes p hinj n).powerset,
          (if primeProduct p F ∣ k then (-1 : ℝ) ^ F.card else 0)) * (k : ℝ) := by
        rw [inclusion_exclusion_prime p hp hinj hk0 hkn]
      _ = _ := by rw [Finset.sum_mul]; simp_rw [ite_mul, zero_mul]
  · intro F hF
    have hlt : n < primeProduct p F := by
      by_contra! h
      exact hF (Finset.mem_powerset.mpr (primeProduct_subset_small p hp hinj h))
    have hdiv : n / primeProduct p F = 0 := Nat.div_eq_of_lt hlt
    simp [weightedMultiples_formula (primeProduct_pos p hp F), hdiv]

omit [DecidableEq ι] in
theorem weightedAllowed_nonneg (n : ℕ) : 0 ≤ weightedAllowed p n := by
  classical
  unfold weightedAllowed
  exact Finset.sum_nonneg fun k _ => by unfold allowedIndicator; split <;> positivity

omit [DecidableEq ι] in
theorem weightedAllowed_bound (n : ℕ) : weightedAllowed p n ≤ (n : ℝ) ^ 2 := by
  classical
  have h0 : weightedAllowed p n ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) :=
    Finset.sum_le_sum fun k _ => by
      unfold allowedIndicator
      split <;> simp [Nat.cast_nonneg]
  rw [sum_integers] at h0
  cases n with
  | zero => simpa using h0
  | succ n =>
    have hn : 1 ≤ (n + 1 : ℕ) := Nat.succ_pos n
    have hnr : 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn
    nlinarith

omit [DecidableEq ι] in
private theorem inv_primeProduct_eq (F : Finset ι) :
    ((primeProduct p F : ℕ) : ℝ)⁻¹ = ∏ i ∈ F, (p i : ℝ)⁻¹ := by
  simp [primeProduct, Nat.cast_prod, Finset.prod_inv_distrib]

theorem weightedAllowed_limit (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hs : Summable fun i => (p i : ℝ)⁻¹) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => weightedAllowed p n / (n : ℝ) ^ 2)
      atTop (𝓝 c) := by
  classical
  let v : ι → ℝ := fun i => -(p i : ℝ)⁻¹
  let δ : ℝ := ∏' i, (1 + v i)
  have hpos (i : ι) : 0 < 1 + v i := by
    have hp2 : 1 < (p i : ℝ) := by exact_mod_cast (hp i).one_lt
    have hi := (inv_lt_one₀ (by linarith : 0 < (p i : ℝ))).mpr hp2
    dsimp only [v]
    linarith
  have hnorm : Summable (‖v ·‖) := by
    refine hs.congr (fun i => ?_)
    rw [Real.norm_eq_abs, show v i = -(p i : ℝ)⁻¹ from rfl, abs_neg]
    exact (abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))).symm
  have hm : Multipliable (fun i => 1 + v i) :=
    Real.multipliable_one_add_of_summable hs.neg
  have hd0 : 0 ≤ δ := le_hasProd_of_le_prod hm.hasProd
    (fun F => Finset.prod_nonneg fun i _ => (hpos i).le)
  have hdne : δ ≠ 0 := tprod_one_add_ne_zero_of_summable (fun i => (hpos i).ne') hnorm
  refine ⟨(1 / 2 : ℝ) * δ, mul_pos (by norm_num) (lt_of_le_of_ne hd0 hdne.symm), ?_⟩
  have hweights : Summable (fun F : Finset ι => ((primeProduct p F : ℕ) : ℝ)⁻¹) := by
    simp_rw [inv_primeProduct_eq]
    exact summable_finsetProd_of_summable_nonneg (fun _ => by positivity) hs
  have ht := tendsto_tsum_of_dominated_convergence hweights (f := fun n : ℕ => fun F : Finset ι =>
    (-1 : ℝ) ^ F.card * (weightedMultiples (primeProduct p F) n / (n : ℝ) ^ 2))
    (g := fun F => (-1 : ℝ) ^ F.card * ((1 / 2 : ℝ) * ((primeProduct p F : ℕ) : ℝ)⁻¹))
    (fun F => (weightedMultiples_limit (primeProduct_pos p hp F)).const_mul _)
    (Eventually.of_forall fun n F => by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (weightedMultiples_nonneg _ _) (sq_nonneg _))]
      exact weightedMultiples_bound (primeProduct_pos p hp F) n)
  have hvterm (F : Finset ι) :
      ∏ i ∈ F, v i = (-1 : ℝ) ^ F.card * ((primeProduct p F : ℕ) : ℝ)⁻¹ := by
    unfold v
    rw [inv_primeProduct_eq]
    simp [Finset.prod_neg]
  have hvprod := summable_finsetProd_of_summable_norm hnorm
  have hd : (∑' F : Finset ι, (-1 : ℝ) ^ F.card *
      ((1 / 2 : ℝ) * ((primeProduct p F : ℕ) : ℝ)⁻¹)) = (1 / 2 : ℝ) * δ := by
    calc
      _ = ∑' F : Finset ι, (1 / 2 : ℝ) * ∏ i ∈ F, v i := tsum_congr (fun F => by rw [hvterm]; ring)
      _ = _ := by rw [tsum_mul_left, ← tprod_one_add hvprod]
  rw [hd] at ht
  apply ht.congr
  intro n
  rw [weightedAllowed_tsum p hp hinj, ← tsum_div_const]
  exact tsum_congr (fun F => by ring)

end WeightedExclusion

private theorem nat_div_atTop {d : ℕ} (hd : 0 < d) :
    Tendsto (fun n : ℕ => n / d) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (k * d)] with n hn
  exact (Nat.le_div_iff_mul_le hd).mpr hn

private theorem quotient_count_ratio (A : ℕ → ℝ) {c : ℝ} (ha₀ : A 0 = 0)
    (ha : Tendsto (fun n : ℕ => A n / (n : ℝ) ^ 2) atTop (𝓝 c))
    {d : ℕ} (hd : 0 < d) :
    Tendsto (fun n : ℕ => A (n / d) / (n : ℝ) ^ 2) atTop
      (𝓝 (c * (((d : ℝ) ^ 2)⁻¹))) := by
  have hh := (ha.comp (nat_div_atTop hd)).mul ((nat_div_ratio hd).pow 2)
  rw [inv_pow] at hh
  refine hh.congr ?_
  intro n
  by_cases hn : n / d = 0
  · simp [hn, ha₀]
  · have hn0 : ((n / d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hn
    have hnn : (n : ℝ) ≠ 0 := by
      exact_mod_cast (show n ≠ 0 by intro h; subst n; exact hn (Nat.zero_div _))
    dsimp [Function.comp]
    field_simp

/-- Convolve a quadratic counting function with a list of positive indices of
summable inverse squares. Dividing the resulting counts by `n^2` commutes with
the infinite sum. -/
theorem quadratic_convolution_limit {β : Type*} (A : ℕ → ℝ) (d : β → ℕ) {c M : ℝ}
    (hM : 0 ≤ M) (hA : ∀ n, ‖A n‖ ≤ M * (n : ℝ) ^ 2) (hd : ∀ i, 0 < d i)
    (hs : Summable fun i => (((d i : ℕ) : ℝ) ^ 2)⁻¹)
    (ha : Tendsto (fun n : ℕ => A n / (n : ℝ) ^ 2) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (∑' i, A (n / d i)) / (n : ℝ) ^ 2) atTop
      (𝓝 (c * ∑' i, (((d i : ℕ) : ℝ) ^ 2)⁻¹)) := by
  have ha₀ : A 0 = 0 := norm_eq_zero.mp (le_antisymm (by simpa using hA 0) (norm_nonneg _))
  have hb := tendsto_tsum_of_dominated_convergence (hs.mul_left M)
    (f := fun n : ℕ => fun i => A (n / d i) / (n : ℝ) ^ 2)
    (g := fun i => c * (((d i : ℕ) : ℝ) ^ 2)⁻¹)
    (fun i => quotient_count_ratio A ha₀ ha (hd i))
    (Eventually.of_forall fun n i => by
      have hnr : 0 ≤ (n : ℝ) := by positivity
      have hdr : 0 < (d i : ℝ) := by exact_mod_cast hd i
      have hq : ((n / d i : ℕ) : ℝ) ≤ (n : ℝ) / (d i : ℝ) := (le_div_iff₀ hdr).mpr (by
        exact_mod_cast Nat.div_mul_le_self n (d i))
      rw [norm_div, Real.norm_eq_abs ((n : ℝ) ^ 2), abs_of_nonneg (sq_nonneg _)]
      by_cases hn : n = 0
      · simp only [hn, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), div_zero]
        exact mul_nonneg hM (inv_nonneg.mpr (sq_nonneg _))
      · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
        apply (div_le_div_of_nonneg_right (hA _) (sq_nonneg (n : ℝ))).trans
        apply (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq 2) hM)
          (sq_nonneg (n : ℝ))).trans
        rw [div_pow]
        field_simp
        exact le_rfl)
  rw [tsum_mul_left] at hb
  apply hb.congr
  intro n
  exact tsum_div_const

end NormalDensity

namespace NormalDensity

open Filter
open scoped BigOperators Topology

abbrev Cut {α : Type*} (w : α → ℕ) (n : ℕ) := {x : α // w x ≤ n}

noncomputable def count {α : Type*} (w : α → ℕ) (n : ℕ) : ℝ :=
  Nat.card (Cut w n)

def mixedWeight {α β : Type*} (a : α → ℕ) (b : β → ℕ) (x : α × β) : ℕ :=
  a x.1 * b x.2

private def mixedCutEquiv {α β : Type*} (a : α → ℕ) (b : β → ℕ)
    (ha : ∀ x, 0 < a x) (hb : ∀ x, 0 < b x) (n : ℕ) :
    Cut (mixedWeight a b) n ≃ Σ y : Cut b n, Cut a (n / b y.val) where
  toFun x := by
    have hmul : a x.val.1 * b x.val.2 ≤ n := x.property
    have hy : b x.val.2 ≤ n := by
      calc
        _ = 1 * b x.val.2 := (one_mul _).symm
        _ ≤ a x.val.1 * b x.val.2 := Nat.mul_le_mul_right _ (ha _)
        _ ≤ n := hmul
    exact ⟨⟨x.val.2, hy⟩, ⟨x.val.1, (Nat.le_div_iff_mul_le (hb _)).mpr hmul⟩⟩
  invFun x := ⟨(x.2.val, x.1.val), (Nat.le_div_iff_mul_le (hb _)).mp x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem mixedCut_finite {α β : Type*} (a : α → ℕ) (b : β → ℕ)
    (ha : ∀ x, 0 < a x) (hb : ∀ x, 0 < b x)
    (fa : ∀ n, Finite (Cut a n)) (fb : ∀ n, Finite (Cut b n)) (n : ℕ) :
    Finite (Cut (mixedWeight a b) n) := by
  have : Finite (Cut b n) := fb n
  have : ∀ y : Cut b n, Finite (Cut a (n / b y.val)) := fun y => fa (n / b y.val)
  exact Finite.of_equiv _ (mixedCutEquiv a b ha hb n).symm

private theorem zero_count {α : Type*} (a : α → ℕ) (ha : ∀ x, 0 < a x) :
    count a 0 = 0 := by
  have : IsEmpty (Cut a 0) := ⟨fun x => (not_le_of_gt (ha x.val)) x.property⟩
  simp [count]

theorem mixedCut_count {α β : Type*} (a : α → ℕ) (b : β → ℕ)
    (ha : ∀ x, 0 < a x) (hb : ∀ x, 0 < b x)
    (fa : ∀ n, Finite (Cut a n)) (fb : ∀ n, Finite (Cut b n)) (n : ℕ) :
    count (mixedWeight a b) n = ∑' y : β, count a (n / b y) := by
  classical
  have : Finite (Cut b n) := fb n
  have : ∀ y : Cut b n, Finite (Cut a (n / b y.val)) := fun y => fa _
  let _ := Fintype.ofFinite (Cut b n)
  unfold count
  rw [Nat.card_congr (mixedCutEquiv a b ha hb n), Nat.card_sigma, Nat.cast_sum]
  rw [← tsum_fintype (L := SummationFilter.unconditional (Cut b n))
    (fun y : Cut b n => (Nat.card (Cut a (n / b y.val)) : ℝ))]
  change (∑' y : Cut b n, count a (n / b y.val)) = _
  refine (tsum_subtype {y : β | b y ≤ n} (fun y => count a (n / b y))).trans ?_
  apply tsum_congr
  intro y
  change Set.indicator {y : β | b y ≤ n} (fun y => count a (n / b y)) y = count a (n / b y)
  by_cases hy : b y ≤ n
  · simp [Set.indicator, hy]
  · have hdiv := Nat.div_eq_of_lt (Nat.lt_of_not_ge hy)
    simp [Set.indicator, hy, hdiv, zero_count a ha]

theorem finite_cuts_of_inverse_square {β : Type*} (b : β → ℕ)
    (hb : ∀ y, 0 < b y) (hs : Summable fun y => ((b y : ℝ) ^ 2)⁻¹) (n : ℕ) :
    Finite (Cut b n) := by
  have hε : 0 < (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by positivity
  have hfar := hs.tendsto_cofinite_zero.eventually_lt_const hε
  have hfinite : {y : β | (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ ((b y : ℝ) ^ 2)⁻¹}.Finite := by
    simpa only [Filter.eventually_cofinite, not_lt] using hfar
  refine (hfinite.subset (show {y : β | b y ≤ n} ⊆ _ from ?_)).to_subtype
  intro y hy
  have hle : (b y : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.le_succ_of_le hy)
  change (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ ((b y : ℝ) ^ 2)⁻¹
  apply inv_anti₀
  · have hpos : (0 : ℝ) < b y := by exact_mod_cast hb y
    positivity
  · exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle _

private theorem count_congr {α β : Type*} (a : α → ℕ) (b : β → ℕ) (e : α ≃ β)
    (he : ∀ x, a x = b (e x)) (n : ℕ) : count a n = count b n := by
  unfold count
  exact congrArg (fun k : ℕ => (k : ℝ)) (Nat.card_congr
    (e.subtypeEquiv (fun x => by simp only [he x])))

noncomputable abbrev subgroupWeight (G : Type*) [Group G] (H : FiniteIndexSubgroup G) := H.val.index

theorem subgroupWeight_pos (G : Type*) [Group G] (H : FiniteIndexSubgroup G) :
    0 < subgroupWeight G H := Nat.pos_of_ne_zero H.property.index_ne_zero

abbrev NormalFiniteIndex (G : Type*) [Group G] :=
  {H : FiniteIndexSubgroup G // H.val.Normal}

noncomputable abbrev normalSubgroupWeight (G : Type*) [Group G] (H : NormalFiniteIndex G) :=
  subgroupWeight G H.val

section ProductCounts

variable {B D : Type*} [CommGroup B] [Group D]
variable (hsplit : ∀ d : D, ∃ m : ℕ, d ^ m = 1 ∧ Function.Surjective (fun b : B => b ^ m))
include hsplit

private def splitNormalEquiv :
    NormalFiniteIndex (B × D) ≃ FiniteIndexSubgroup B × NormalFiniteIndex D := by
  let e := splitEquiv hsplit
  have hn (x : FiniteIndexSubgroup (B × D)) : x.val.Normal ↔ (e x).2.val.Normal := by
    have h := prod_normal_iff (e x).1.val (e x).2.val
    have he : (e x).1.val.prod (e x).2.val = x.val := congrArg Subtype.val (e.left_inv x)
    rwa [he] at h
  let e' : {x : FiniteIndexSubgroup B × FiniteIndexSubgroup D // x.2.val.Normal} ≃
      FiniteIndexSubgroup B × NormalFiniteIndex D :=
    { toFun := fun x => (x.val.1, ⟨x.val.2, x.property⟩)
      invFun := fun x => ⟨(x.1, x.2.val), x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (e.subtypeEquiv hn).trans e'

private theorem index_split (H : FiniteIndexSubgroup (B × D)) :
    subgroupWeight (B × D) H =
      mixedWeight (subgroupWeight B) (subgroupWeight D) (splitEquiv hsplit H) := by
  have hx := congrArg Subtype.val ((splitEquiv hsplit).left_inv H)
  change ((splitEquiv hsplit H).1.val.prod (splitEquiv hsplit H).2.val) = H.val at hx
  rw [subgroupWeight, ← hx, Subgroup.index_prod]
  rfl

private theorem index_splitNormal (H : NormalFiniteIndex (B × D)) :
    normalSubgroupWeight (B × D) H =
      mixedWeight (subgroupWeight B) (normalSubgroupWeight D) (splitNormalEquiv hsplit H) :=
  by simpa [splitNormalEquiv, mixedWeight] using index_split hsplit H.val

theorem product_finite_cuts (fB : ∀ n, Finite (Cut (subgroupWeight B) n))
    (fD : ∀ n, Finite (Cut (subgroupWeight D) n)) (n : ℕ) :
    Finite (Cut (subgroupWeight (B × D)) n) := by
  have := mixedCut_finite (subgroupWeight B) (subgroupWeight D) (subgroupWeight_pos B)
    (subgroupWeight_pos D) fB fD n
  let e : Cut (subgroupWeight (B × D)) n ≃
      Cut (mixedWeight (subgroupWeight B) (subgroupWeight D)) n :=
    (splitEquiv hsplit).subtypeEquiv (fun H => by simp only [index_split hsplit H])
  exact Finite.of_equiv _ e.symm

theorem product_count (fB : ∀ n, Finite (Cut (subgroupWeight B) n))
    (fD : ∀ n, Finite (Cut (subgroupWeight D) n)) (n : ℕ) :
    count (subgroupWeight (B × D)) n =
      ∑' H : FiniteIndexSubgroup D, count (subgroupWeight B) (n / H.val.index) :=
  (count_congr _ _ (splitEquiv hsplit) (index_split hsplit) n).trans
    (mixedCut_count (subgroupWeight B) (subgroupWeight D) (subgroupWeight_pos B)
      (subgroupWeight_pos D) fB fD n)

theorem product_normal_count (fB : ∀ n, Finite (Cut (subgroupWeight B) n))
    (fD : ∀ n, Finite (Cut (subgroupWeight D) n)) (n : ℕ) :
    count (normalSubgroupWeight (B × D)) n =
      ∑' H : NormalFiniteIndex D, count (subgroupWeight B) (n / H.val.val.index) := by
  have fDN (k : ℕ) : Finite (Cut (normalSubgroupWeight D) k) := by
    have := fD k
    exact Finite.of_injective (fun x : Cut (normalSubgroupWeight D) k =>
      (⟨x.val.val, x.property⟩ : Cut (subgroupWeight D) k))
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : Cut (subgroupWeight D) k => z.val) h)))
  exact (count_congr _ _ (splitNormalEquiv hsplit) (index_splitNormal hsplit) n).trans
    (mixedCut_count (subgroupWeight B) (normalSubgroupWeight D) (subgroupWeight_pos B)
      (fun H => subgroupWeight_pos D H.val) fB fDN n)

end ProductCounts

end NormalDensity

namespace NormalDensity

open Filter
open scoped BigOperators Topology

private noncomputable def basisAtIndexEquiv (m : ℕ) (hm : 0 < m) :
    {q : LatticeBasis // q.a * q.b = m} ≃ {H : AddSubgroup (ℤ × ℤ) // H.index = m} where
  toFun q := ⟨q.val.subgroup, q.val.index_subgroup.trans q.property⟩
  invFun H := by
    let h : {K : AddSubgroup (ℤ × ℤ) // K.FiniteIndex} :=
      ⟨H.val, ⟨H.property.symm ▸ hm.ne'⟩⟩
    let q := integralLatticeBasisEquiv.symm h
    have he : q.subgroup = H.val := congrArg Subtype.val (integralLatticeBasisEquiv.apply_symm_apply h)
    exact ⟨q, q.index_subgroup.symm.trans (he ▸ H.property)⟩
  left_inv q := by
    apply Subtype.ext
    exact integralLatticeBasisEquiv.symm_apply_apply q.val
  right_inv H := by
    apply Subtype.ext
    let h : {K : AddSubgroup (ℤ × ℤ) // K.FiniteIndex} :=
      ⟨H.val, ⟨H.property.symm ▸ hm.ne'⟩⟩
    change (integralLatticeBasisEquiv.symm h).subgroup = H.val
    exact congrArg Subtype.val (integralLatticeBasisEquiv.apply_symm_apply h)

abbrev AllowedPositive (R : Set ℕ) := {n : ℕ // 0 < n ∧ allowedIndex R n}

private noncomputable def latticeIndexFibreEquiv (R : Set ℕ) :
    FiniteIndexSubgroup (LatticeGroup R) ≃
      Σ n : AllowedPositive R, SubgroupsOfIndex (LatticeGroup R) n.val where
  toFun H := by
    have : H.val.FiniteIndex := H.property
    exact ⟨⟨H.val.index, subgroupWeight_pos _ H, lattice_index_allowed R H.val⟩, ⟨H.val, rfl⟩⟩
  invFun x := ⟨x.2.val, ⟨x.2.property.symm ▸ x.1.property.1.ne'⟩⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨n, hp, ha⟩, ⟨H, hidx⟩⟩
    change H.index = n at hidx
    subst n
    rfl

private def basisIndexFibreEquiv (R : Set ℕ) :
    {q : LatticeBasis // allowedIndex R (q.a * q.b)} ≃
      Σ n : AllowedPositive R, {q : LatticeBasis // q.a * q.b = n.val} where
  toFun q :=
    ⟨⟨q.val.a * q.val.b, Nat.mul_pos q.val.a_pos q.val.b_pos, q.property⟩, ⟨q.val, rfl⟩⟩
  invFun x := ⟨x.2.val, x.2.property.symm ▸ x.1.property.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨n, hp, ha⟩, ⟨q, hidx⟩⟩
    change q.a * q.b = n at hidx
    subst n
    rfl

private noncomputable def localBasisEquiv (R : Set ℕ) :
    FiniteIndexSubgroup (LatticeGroup R) ≃
      {q : LatticeBasis // allowedIndex R (q.a * q.b)} :=
  (latticeIndexFibreEquiv R).trans
    ((Equiv.sigmaCongrRight fun n : AllowedPositive R =>
      (latticeIndexEquiv R n.val n.property.2).trans
        (basisAtIndexEquiv n.val n.property.1).symm).trans (basisIndexFibreEquiv R).symm)

private theorem localBasisWeight (R : Set ℕ) (H : FiniteIndexSubgroup (LatticeGroup R)) :
    subgroupWeight _ H = (localBasisEquiv R H).val.a * (localBasisEquiv R H).val.b :=
  ((Equiv.sigmaCongrRight fun n : AllowedPositive R =>
    (latticeIndexEquiv R n.val n.property.2).trans
      (basisAtIndexEquiv n.val n.property.1).symm) (latticeIndexFibreEquiv R H)).2.property.symm

private theorem allowedIndex_mul (R : Set ℕ) (a b : ℕ) :
    allowedIndex R (a * b) ↔ allowedIndex R a ∧ allowedIndex R b := by
  constructor
  · intro h
    exact ⟨fun p hp hr ha => h p hp hr (hp.dvd_mul.mpr (.inl ha)),
      fun p hp hr hb => h p hp hr (hp.dvd_mul.mpr (.inr hb))⟩
  · rintro ⟨ha, hb⟩ p hp hr h
    exact (hp.dvd_mul.mp h).elim (ha p hp hr) (hb p hp hr)

abbrev DecoratedIndex (R : Set ℕ) := Σ n : AllowedPositive R, Fin n.val

abbrev plainWeight (R : Set ℕ) (n : AllowedPositive R) := n.val
abbrev decoratedWeight (R : Set ℕ) (n : DecoratedIndex R) := n.1.val

private def basisProductEquiv (R : Set ℕ) :
    {q : LatticeBasis // allowedIndex R (q.a * q.b)} ≃ DecoratedIndex R × AllowedPositive R where
  toFun q := by
    have ha := (allowedIndex_mul R q.val.a q.val.b).mp q.property
    exact (⟨⟨q.val.b, q.val.b_pos, ha.2⟩, q.val.offset⟩, ⟨q.val.a, q.val.a_pos, ha.1⟩)
  invFun x :=
    ⟨⟨x.2.val, x.1.1.val, x.2.property.1, x.1.1.property.1, x.1.2⟩,
      (allowedIndex_mul R _ _).mpr ⟨x.2.property.2, x.1.1.property.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem plainCut_finite (R : Set ℕ) (n : ℕ) : Finite (Cut (plainWeight R) n) :=
  Finite.of_injective (fun x : Cut (plainWeight R) n => (⟨x.val.val, Nat.lt_succ_of_le x.property⟩ : Fin (n + 1)))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg Fin.val h)))

private def decoratedCutEquiv (R : Set ℕ) (n : ℕ) :
    Cut (decoratedWeight R) n ≃ Σ k : Cut (plainWeight R) n, Fin k.val.val where
  toFun x := ⟨⟨x.val.1, x.property⟩, x.val.2⟩
  invFun x := ⟨⟨x.1.val, x.2⟩, x.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem decoratedCut_finite (R : Set ℕ) (n : ℕ) : Finite (Cut (decoratedWeight R) n) := by
  have := plainCut_finite R n
  exact Finite.of_equiv _ (decoratedCutEquiv R n).symm

private theorem lattice_as_mixed (R : Set ℕ) (H : FiniteIndexSubgroup (LatticeGroup R)) :
    subgroupWeight _ H = mixedWeight (decoratedWeight R) (plainWeight R)
      (basisProductEquiv R (localBasisEquiv R H)) := by
  rw [localBasisWeight R H]
  exact Nat.mul_comm _ _

theorem lattice_finite_cuts (R : Set ℕ) (n : ℕ) : Finite (Cut (subgroupWeight (LatticeGroup R)) n) := by
  have := mixedCut_finite (decoratedWeight R) (plainWeight R)
    (fun x => x.1.property.1) (fun x => x.property.1)
    (decoratedCut_finite R) (plainCut_finite R) n
  let e := (localBasisEquiv R).trans (basisProductEquiv R)
  let e' : Cut (subgroupWeight (LatticeGroup R)) n ≃
      Cut (mixedWeight (decoratedWeight R) (plainWeight R)) n :=
    e.subtypeEquiv (fun H => by
      simp only [lattice_as_mixed R H, e, Equiv.trans_apply])
  exact Finite.of_equiv _ e'.symm

private theorem avoidsPrimes_iff_range {ι : Type*} (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (n : ℕ) :
    avoidsPrimes p n ↔ allowedIndex (Set.range p) n := by
  constructor
  · rintro h _ _ ⟨i, rfl⟩
    exact h i
  · intro h i
    exact h _ (hp i) ⟨i, rfl⟩

private theorem decorated_count_eq_weighted {ι : Type*} (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (n : ℕ) :
    count (decoratedWeight (Set.range p)) n = weightedAllowed p n := by
  classical
  let R := Set.range p
  let T := (Finset.Icc 1 n).filter fun k => avoidsPrimes p k
  let e : Cut (plainWeight R) n ≃ {k : ℕ // k ∈ T} :=
    { toFun := fun x => ⟨x.val.val, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨x.val.property.1, x.property⟩,
          (avoidsPrimes_iff_range p hp _).mpr x.val.property.2⟩⟩
      invFun := fun x =>
        ⟨⟨x.val, (Finset.mem_Icc.mp (Finset.mem_filter.mp x.property).1).1,
          (avoidsPrimes_iff_range p hp _).mp (Finset.mem_filter.mp x.property).2⟩,
          (Finset.mem_Icc.mp (Finset.mem_filter.mp x.property).1).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have := plainCut_finite R n
  let _ := Fintype.ofFinite (Cut (plainWeight R) n)
  unfold count
  rw [Nat.card_congr (decoratedCutEquiv R n), Nat.card_sigma]
  simp only [Nat.card_fin, Nat.cast_sum]
  rw [← tsum_fintype (L := SummationFilter.unconditional (Cut (plainWeight R) n))
    (fun k : Cut (plainWeight R) n => (k.val.val : ℝ)),
    ← e.symm.tsum_eq]
  change (∑' k : {k : ℕ // k ∈ T}, (k.val : ℝ)) = weightedAllowed p n
  refine (Finset.tsum_subtype' T (fun k : ℕ => (k : ℝ))).trans ?_
  unfold weightedAllowed allowedIndicator
  simp only [T, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  split_ifs <;> simp

theorem lattice_count_tsum {ι : Type*} (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (n : ℕ) :
    count (subgroupWeight (LatticeGroup (Set.range p))) n =
      ∑' b : AllowedPositive (Set.range p), weightedAllowed p (n / b.val) := by
  let R := Set.range p
  have he := count_congr _ _ ((localBasisEquiv R).trans (basisProductEquiv R)) (lattice_as_mixed R) n
  rw [he, mixedCut_count (decoratedWeight R) (plainWeight R) (fun x => x.1.property.1)
    (fun x => x.property.1) (decoratedCut_finite R) (plainCut_finite R)]
  exact tsum_congr (fun b => decorated_count_eq_weighted p hp (n / b.val))

private noncomputable def allowedWeightSum (R : Set ℕ) : ℝ :=
  ∑' b : AllowedPositive R, ((b.val : ℝ) ^ 2)⁻¹

private theorem allowedWeight_summable (R : Set ℕ) :
    Summable (fun b : AllowedPositive R => ((b.val : ℝ) ^ 2)⁻¹) :=
  (Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ))).comp_injective Subtype.val_injective

private theorem allowedWeightSum_pos (R : Set ℕ) : 0 < allowedWeightSum R := by
  let one : AllowedPositive R :=
    ⟨1, Nat.one_pos, fun p hp _ h => hp.ne_one (Nat.dvd_one.mp h)⟩
  exact (allowedWeight_summable R).tsum_pos (fun _ => by positivity) one (by simp [one])

theorem lattice_count_bound {ι : Type*} (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (n : ℕ) :
    ‖count (subgroupWeight (LatticeGroup (Set.range p))) n‖ ≤
      allowedWeightSum (Set.range p) * (n : ℝ) ^ 2 := by
  have hcount : 0 ≤ count (subgroupWeight (LatticeGroup (Set.range p))) n := by
    unfold count
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hcount, lattice_count_tsum p hp]
  have hbound (b : AllowedPositive (Set.range p)) :
      weightedAllowed p (n / b.val) ≤ (n : ℝ) ^ 2 * ((b.val : ℝ) ^ 2)⁻¹ := by
    have hb : (0 : ℝ) < b.val := by exact_mod_cast b.property.1
    have hfloor : ((n / b.val : ℕ) : ℝ) ≤ (n : ℝ) / b.val :=
      (le_div_iff₀ hb).mpr (by exact_mod_cast Nat.div_mul_le_self n b.val)
    calc
      _ ≤ ((n / b.val : ℕ) : ℝ) ^ 2 := weightedAllowed_bound p _
      _ ≤ ((n : ℝ) / b.val) ^ 2 := pow_le_pow_left₀ (by positivity) hfloor _
      _ = _ := by rw [div_pow, div_eq_mul_inv]
  have hs := (allowedWeight_summable (Set.range p)).mul_left ((n : ℝ) ^ 2)
  have ht := hs.of_nonneg_of_le (fun b => weightedAllowed_nonneg p (n / b.val)) hbound
  have hsum := ht.tsum_le_tsum hbound hs
  rw [tsum_mul_left] at hsum
  simpa [allowedWeightSum, mul_comm] using hsum

theorem lattice_count_limit {ι : Type*} [DecidableEq ι] (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hs : Summable fun i => (p i : ℝ)⁻¹) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => count (subgroupWeight (LatticeGroup (Set.range p))) n / (n : ℝ) ^ 2)
        atTop (𝓝 c) := by
  obtain ⟨c, hc, hl⟩ := weightedAllowed_limit p hp hinj hs
  let R := Set.range p
  have ht := quadratic_convolution_limit (weightedAllowed p) (fun b : AllowedPositive R => b.val)
    (M := 1) (by norm_num)
    (fun n => by simpa [Real.norm_eq_abs, abs_of_nonneg (weightedAllowed_nonneg p n)] using
      weightedAllowed_bound p n)
    (fun b => b.property.1) (allowedWeight_summable R) hl
  refine ⟨c * allowedWeightSum R, mul_pos hc (allowedWeightSum_pos R), ?_⟩
  apply ht.congr
  intro n
  rw [lattice_count_tsum p hp]

end NormalDensity

namespace NormalDensity

open Filter
open scoped BigOperators Topology
open GeneralizedDihedral

private def invertedPrime {I : Type} (p : I → ℕ) : Unit ⊕ I → ℕ :=
  Sum.elim (fun _ => 2) p

private theorem invertedPrime_prime {I : Type} (p : I → ℕ) (hp : ∀ i, (p i).Prime)
    (i : Unit ⊕ I) : (invertedPrime p i).Prime := by
  cases i with
  | inl _ => exact Nat.prime_two
  | inr i => exact hp i

private theorem invertedPrime_injective {I : Type} (p : I → ℕ)
    (hinj : Function.Injective p) (hodd : ∀ i, p i ≠ 2) :
    Function.Injective (invertedPrime p) := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (Subsingleton.elim a b)
    | inr b => exact (hodd b h.symm).elim
  | inr a =>
    cases b with
    | inl b => exact (hodd a h).elim
    | inr b => exact congrArg Sum.inr (hinj h)

private theorem invertedPrime_summable {I : Type} (p : I → ℕ)
    (hs : Summable fun i => (p i : ℝ)⁻¹) :
    Summable fun i : Unit ⊕ I => (invertedPrime p i : ℝ)⁻¹ := by
  apply Summable.sum
  · exact (hasSum_fintype _).summable
  · exact hs

private abbrev AbelianFactor {I : Type} (p : I → ℕ) :=
  LatticeGroup (Set.range (invertedPrime p))

private abbrev DihedralFactor {I : Type} (p : I → ℕ) :=
  GeneralizedDihedral (PrimeSum p)

private theorem split_for_primes {I : Type} (p : I → ℕ) (hp : ∀ i, (p i).Prime) :
    ∀ d : DihedralFactor p, ∃ m : ℕ, d ^ m = 1 ∧
      Function.Surjective (fun b : AbelianFactor p => b ^ m) := by
  classical
  let _ : ∀ i : I, Fact ((p i).Prime) := fun i => ⟨hp i⟩
  let R := Set.range (invertedPrime p)
  intro d
  cases d with
  | r a =>
    obtain ⟨F, hF⟩ := primeSum_killed p a
    let m := ∏ i ∈ F, p i
    have hm : (m : ℤ) ∈ denominators R := by
      dsimp only [m]
      rw [Nat.cast_prod]
      apply Submonoid.prod_mem
      intro i _
      exact prime_mem_denominators (hp i) (show p i ∈ R from
        ⟨Sum.inr i, rfl⟩)
    exact ⟨m, by rw [r_pow, hF, r_zero], lattice_power_surjective R m hm⟩
  | s a =>
    exact ⟨2, s_sq a, lattice_power_surjective R 2
      (prime_mem_denominators Nat.prime_two (show 2 ∈ R from ⟨Sum.inl (), rfl⟩))⟩

private def boundedIndexCutEquiv (G : Type*) [Group G] (k : ℕ) :
    OMA.S_mo_512552.BoundedIndex G k ≃ Cut (subgroupWeight G) k where
  toFun H := ⟨⟨H.val, H.property.1⟩, H.property.2⟩
  invFun H := ⟨H.val.val, H.val.property, H.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def normalIndexCutEquiv (G : Type*) [Group G] (k : ℕ) :
    {H : OMA.S_mo_512552.BoundedIndex G k // H.val.Normal} ≃ Cut (normalSubgroupWeight G) k where
  toFun H := ⟨⟨⟨H.val.val, H.val.property.1⟩, H.property⟩, H.val.property.2⟩
  invFun H := ⟨⟨H.val.val.val, H.val.val.property, H.property⟩, H.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem density_for_primes {I : Type} (p : I → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (hodd : ∀ i, p i ≠ 2)
    (hs : Summable fun i => (p i : ℝ)⁻¹) :
    let G := AbelianFactor p × DihedralFactor p
    Infinite G ∧ (∀ k : ℕ, Finite (OMA.S_mo_512552.BoundedIndex G k)) ∧
      Tendsto
        (fun k : ℕ =>
          (Nat.card {H : OMA.S_mo_512552.BoundedIndex G k // H.val.Normal} : ℝ) /
            (Nat.card (OMA.S_mo_512552.BoundedIndex G k) : ℝ))
        atTop (𝓝 ((1 + primeEuler p 2 / 4) / (primeEuler p 1 + primeEuler p 2 / 4))) := by
  classical
  let _ : ∀ i : I, Fact ((p i).Prime) := fun i => ⟨hp i⟩
  let B := AbelianFactor p
  let D := DihedralFactor p
  let G := B × D
  change Infinite G ∧ _ ∧ _
  have hB : Infinite B := lattice_infinite _
  have hG : Infinite G := Infinite.of_injective (fun b : B => (b, (1 : D))) (fun _ _ h =>
    congrArg Prod.fst h)
  have hsumD := summable_dihedral_inverseSquare p hinj
    hs
  have hbcut := lattice_finite_cuts (Set.range (invertedPrime p))
  have hdcut := finite_cuts_of_inverse_square (subgroupWeight D) (subgroupWeight_pos D) hsumD
  have hgcut := product_finite_cuts (split_for_primes p hp) hbcut hdcut
  refine ⟨hG, fun k => by have := hgcut k; exact Finite.of_equiv _ (boundedIndexCutEquiv G k).symm, ?_⟩
  obtain ⟨c, hc, hclim⟩ := lattice_count_limit (invertedPrime p) (invertedPrime_prime p hp)
    (invertedPrime_injective p hinj hodd) (invertedPrime_summable p hs)
  have hbound := lattice_count_bound (invertedPrime p) (invertedPrime_prime p hp)
  have hM : 0 ≤ allowedWeightSum (Set.range (invertedPrime p)) :=
    (allowedWeightSum_pos _).le
  have htotal := quadratic_convolution_limit (count (subgroupWeight B)) (subgroupWeight D)
    hM hbound (subgroupWeight_pos D) hsumD hclim
  have hnormal := quadratic_convolution_limit (count (subgroupWeight B)) (normalSubgroupWeight D)
    hM hbound (fun H => subgroupWeight_pos D H.val)
    (hsumD.subtype (fun H => H.val.Normal)) hclim
  have htweight := tsum_dihedral_inverseSquare p hinj
    hs
  have hnweight := tsum_dihedral_normal_inverseSquare p hinj
    hodd hs
  have htlim : Tendsto (fun n : ℕ => count (subgroupWeight G) n / (n : ℝ) ^ 2)
      atTop (𝓝 (c * (primeEuler p 1 + primeEuler p 2 / 4))) := by
    change Tendsto (fun n : ℕ =>
      (∑' H : FiniteIndexSubgroup D, count (subgroupWeight B) (n / H.val.index)) / (n : ℝ) ^ 2)
      atTop (𝓝 (c * ∑' H : FiniteIndexSubgroup D, inverseSquare H)) at htotal
    rw [htweight] at htotal
    apply htotal.congr
    intro n
    rw [product_count (split_for_primes p hp) hbcut hdcut]
  have hnlim : Tendsto (fun n : ℕ => count (normalSubgroupWeight G) n / (n : ℝ) ^ 2)
      atTop (𝓝 (c * (1 + primeEuler p 2 / 4))) := by
    change Tendsto (fun n : ℕ =>
      (∑' H : NormalFiniteIndex D, count (subgroupWeight B) (n / H.val.val.index)) / (n : ℝ) ^ 2)
      atTop (𝓝 (c * ∑' H : NormalFiniteIndex D, inverseSquare H.val)) at hnormal
    rw [hnweight] at hnormal
    apply hnormal.congr
    intro n
    rw [product_normal_count (split_for_primes p hp) hbcut hdcut]
  have hEuler (k : ℕ) (hk : Summable fun i => ((p i : ℝ)⁻¹) ^ k) :
      1 ≤ primeEuler p k := by
    exact ge_of_tendsto' (Real.multipliable_one_add_of_summable hk).hasProd
      (fun F => Finset.one_le_prod fun i _ => le_add_of_nonneg_right (by positivity))
  have h1 := hEuler 1 (by simpa only [pow_one] using hs)
  have h2 := hEuler 2 (summable_prime_square p hs)
  have hdpos : 0 < c * (primeEuler p 1 + primeEuler p 2 / 4) :=
    mul_pos hc (by linarith)
  have hratio := hnlim.div htlim hdpos.ne'
  have hvalue : c * (1 + primeEuler p 2 / 4) / (c * (primeEuler p 1 + primeEuler p 2 / 4)) =
      (1 + primeEuler p 2 / 4) / (primeEuler p 1 + primeEuler p 2 / 4) := by
    exact mul_div_mul_left _ _ hc.ne'
  rw [hvalue] at hratio
  apply hratio.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  change (count (normalSubgroupWeight G) n / (n : ℝ) ^ 2) /
    (count (subgroupWeight G) n / (n : ℝ) ^ 2) = _
  rw [div_div_div_cancel_right₀ (pow_ne_zero 2 hnr)]
  unfold count
  rw [← Nat.card_congr (normalIndexCutEquiv G n), ← Nat.card_congr (boundedIndexCutEquiv G n)]

theorem positive_normal_subgroup_density {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ (G : Type) (groupG : Group G),
      letI := groupG
      Infinite G ∧ (∀ k : ℕ, Finite (OMA.S_mo_512552.BoundedIndex G k)) ∧
        Tendsto
          (fun k : ℕ =>
            (Nat.card {H : OMA.S_mo_512552.BoundedIndex G k // H.val.Normal} : ℝ) /
              (Nat.card (OMA.S_mo_512552.BoundedIndex G k) : ℝ))
          atTop (𝓝 t) := by
  have hu : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr ht'
  obtain ⟨I, p, hp, hi, hodd, hs, hpotential⟩ := WeightedSelection.exists_prime_potential hu
  have h := density_for_primes p hp hi hodd hs
  let _ : ∀ i : I, Fact ((p i).Prime) := fun i => ⟨hp i⟩
  have hx : 1 ≤ primeEuler p 2 := by
    exact ge_of_tendsto' (Real.multipliable_one_add_of_summable (summable_prime_square p hs)).hasProd
      (fun F => Finset.one_le_prod fun i _ => le_add_of_nonneg_right (by positivity))
  have hnum : 0 < 1 + primeEuler p 2 / 4 := by linarith
  have hpotential' : primeEuler p 1 - ((t⁻¹ - 1) / 4) * primeEuler p 2 = t⁻¹ := by
    unfold primeEuler
    simpa only [pow_one] using hpotential
  have hden : primeEuler p 1 + primeEuler p 2 / 4 = t⁻¹ * (1 + primeEuler p 2 / 4) := by
    linarith only [hpotential']
  have hr : (1 + primeEuler p 2 / 4) / (primeEuler p 1 + primeEuler p 2 / 4) = t := by
    rw [hden]
    field_simp
  rw [hr] at h
  exact ⟨_, inferInstance, h⟩

end NormalDensity

namespace NormalDensity

open GeneralizedDihedral

private abbrev IntegerDihedral := GeneralizedDihedral ℤ

private abbrev periodGroup (m : ℕ) := AddSubgroup.zmultiples (m : ℤ)

private theorem period_index (m : ℕ) : (periodGroup m).index = m := by
  rw [Int.index_zmultiples, Int.natAbs_natCast]

private structure IntegerDihedralSpec where
  modulus : ℕ
  positive : 0 < modulus
  reflection : Option (ℤ ⧸ periodGroup modulus)

private def IntegerDihedralSpec.subgroup (a : IntegerDihedralSpec) :
    Subgroup IntegerDihedral :=
  fromCoset (periodGroup a.modulus) a.reflection

private theorem IntegerDihedralSpec.index_subgroup (a : IntegerDihedralSpec) :
    a.subgroup.index = a.reflection.elim (2 * a.modulus) (fun _ => a.modulus) := by
  rcases a with ⟨m, hm, c⟩
  have : (periodGroup m).FiniteIndex := ⟨(period_index m).symm ▸ hm.ne'⟩
  cases c with
  | none =>
    change Nat.card (IntegerDihedral ⧸ fromCoset (periodGroup m) none) = 2 * m
    rw [Nat.card_congr (quotient_fromCoset_none _), Nat.card_sum]
    change (periodGroup m).index + (periodGroup m).index = 2 * m
    rw [period_index, two_mul]
  | some c =>
    change Nat.card (IntegerDihedral ⧸ fromCoset (periodGroup m) (some c)) = m
    exact (Nat.card_congr (quotient_fromCoset_some _ c).symm).trans (period_index m)

private theorem IntegerDihedralSpec.modulus_le_index (a : IntegerDihedralSpec) :
    a.modulus ≤ a.subgroup.index := by
  rw [a.index_subgroup]
  cases a.reflection <;> simp [Nat.le_mul_of_pos_left]

private def IntegerDihedralSpec.finiteSubgroup (a : IntegerDihedralSpec) :
    FiniteIndexSubgroup IntegerDihedral :=
  ⟨a.subgroup, ⟨(a.positive.trans_le a.modulus_le_index).ne'⟩⟩

private theorem integerDihedral_injective :
    Function.Injective IntegerDihedralSpec.finiteSubgroup := by
  rintro ⟨m, hm, c⟩ ⟨n, hn, d⟩ h
  have he : fromCoset (periodGroup m) c = fromCoset (periodGroup n) d :=
    congrArg Subtype.val h
  have hr := congrArg rotations he
  simp only [rotations_fromCoset] at hr
  have hmn := congrArg AddSubgroup.index hr
  simp only [period_index] at hmn
  subst n
  have hcd := fromCoset_injective _ he
  subst d
  rfl

private theorem integerDihedral_surjective :
    Function.Surjective IntegerDihedralSpec.finiteSubgroup := by
  intro H
  obtain ⟨c, hH⟩ := eq_fromCoset H.val
  let U := rotations H.val
  have hfinH : Finite (IntegerDihedral ⧸ H.val) :=
    Subgroup.finiteIndex_iff_finite_quotient.mp H.property
  have hfinU : U.FiniteIndex := by
    apply AddSubgroup.finiteIndex_iff_finite_quotient.mpr
    rw [hH] at hfinH
    cases c with
    | none =>
      let Q := ℤ ⧸ U
      have : Finite (Sum Q Q) := Finite.of_equiv _ (quotient_fromCoset_none U)
      exact Finite.of_injective (Sum.inl : Q → Sum Q Q) Sum.inl_injective
    | some a =>
      exact Finite.of_equiv _ (quotient_fromCoset_some U a).symm
  have hpos := Nat.pos_of_ne_zero hfinU.index_ne_zero
  have hidx : (U.index : ℤ) ∈ U := by
    simpa using U.nsmul_index_mem (1 : ℤ)
  obtain ⟨m, hm, hU⟩ := int_subgroup_generator U ⟨U.index, hpos, hidx⟩
  have hcast (V : AddSubgroup ℤ) (he : periodGroup m = V)
      (d : Option (ℤ ⧸ V)) : ∃ e, fromCoset (periodGroup m) e = fromCoset V d := by
    subst V
    exact ⟨d, rfl⟩
  obtain ⟨d, hd⟩ := hcast U hU.symm c
  exact ⟨⟨m, hm, d⟩, Subtype.ext (hd.trans hH.symm)⟩

private noncomputable def integerDihedralEquiv :
    IntegerDihedralSpec ≃ FiniteIndexSubgroup IntegerDihedral :=
  Equiv.ofBijective _ ⟨integerDihedral_injective, integerDihedral_surjective⟩

private def IntegerDihedralSpec.code (a : IntegerDihedralSpec) : ℕ :=
  a.reflection.elim 0 (fun c => (Int.quotientZMultiplesNatEquivZMod a.modulus c).val + 1)

private theorem IntegerDihedralSpec.code_le (a : IntegerDihedralSpec) : a.code ≤ a.modulus := by
  have : NeZero a.modulus := ⟨a.positive.ne'⟩
  unfold code
  cases a.reflection with
  | none => exact Nat.zero_le _
  | some c => exact Nat.succ_le_of_lt (ZMod.val_lt _)

private theorem integerDihedral_code_injective :
    Function.Injective (fun a : IntegerDihedralSpec => (a.modulus, a.code)) := by
  rintro ⟨m, hm, c⟩ ⟨n, hn, d⟩ h
  have hmn : m = n := congrArg Prod.fst h
  subst n
  have hc := congrArg Prod.snd h
  have : NeZero m := ⟨hm.ne'⟩
  cases c <;> cases d <;> simp [IntegerDihedralSpec.code] at hc
  · rfl
  · rename_i c d
    have he := (Int.quotientZMultiplesNatEquivZMod m).injective (ZMod.val_injective m hc)
    subst d
    rfl

private theorem normal_reflection_modulus (m : ℕ) (c : ℤ ⧸ periodGroup m)
    (hn : (fromCoset (periodGroup m) (some c)).Normal) : m ∣ 2 := by
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective c
  have hs : s a ∈ fromCoset (periodGroup m) (some c) := by simp [ha]
  have hc := hn.conj_mem (s a) hs (r 1)
  simp only [r_inv, r_mul_s, s_mul_r, s_mem_fromCoset, Option.some.injEq] at hc
  have hcalc : (1 : ℤ) + a - -1 = 2 + a := by ring
  rw [hcalc, QuotientAddGroup.mk_add, ha] at hc
  have hmem : (2 : ℤ) ∈ periodGroup m := (QuotientAddGroup.eq_zero_iff _).mp
    (add_right_cancel (hc.trans (zero_add c).symm))
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
  have hdiv : (m : ℤ) ∣ (2 : ℤ) := ⟨k, by simpa [zsmul_eq_mul, mul_comm] using hk.symm⟩
  exact_mod_cast hdiv

private theorem IntegerDihedralSpec.normal_code_le (a : IntegerDihedralSpec)
    (hn : a.subgroup.Normal) : a.code ≤ 2 := by
  rcases a with ⟨m, hm, c⟩
  cases c with
  | none => exact Nat.zero_le _
  | some c =>
    exact (IntegerDihedralSpec.code_le ⟨m, hm, some c⟩).trans
      (Nat.le_of_dvd (by decide) (normal_reflection_modulus m c hn))

end NormalDensity

namespace NormalDensity

open GeneralizedDihedral

private abbrev BoundedDihedral (n : ℕ) := OMA.S_mo_512552.BoundedIndex IntegerDihedral n

private noncomputable def boundedSpec {n : ℕ} (H : BoundedDihedral n) : IntegerDihedralSpec :=
  integerDihedralEquiv.symm ⟨H.val, H.property.1⟩

private theorem boundedSpec_subgroup {n : ℕ} (H : BoundedDihedral n) :
    (boundedSpec H).subgroup = H.val :=
  congrArg Subtype.val (integerDihedralEquiv.apply_symm_apply ⟨H.val, H.property.1⟩)

private theorem boundedSpec_injective (n : ℕ) : Function.Injective (@boundedSpec n) := by
  intro A B h
  apply Subtype.ext
  rw [← boundedSpec_subgroup A, ← boundedSpec_subgroup B, h]

private theorem boundedSpec_modulus {n : ℕ} (H : BoundedDihedral n) :
    (boundedSpec H).modulus ≤ n := by
  have hh := (boundedSpec H).modulus_le_index
  rw [boundedSpec_subgroup H] at hh
  exact hh.trans H.property.2

private theorem boundedDihedral_finite (n : ℕ) : Finite (BoundedDihedral n) := by
  let f : BoundedDihedral n → Fin (n + 1) × Fin (n + 1) := fun H =>
    ⟨⟨(boundedSpec H).modulus, Nat.lt_succ_of_le (boundedSpec_modulus H)⟩,
      ⟨(boundedSpec H).code, Nat.lt_succ_of_le ((boundedSpec H).code_le.trans (boundedSpec_modulus H))⟩⟩
  apply Finite.of_injective f
  intro A B h
  apply boundedSpec_injective n
  apply integerDihedral_code_injective
  exact Prod.ext (congrArg (fun a => a.1.val) h) (congrArg (fun a => a.2.val) h)

private theorem boundedDihedral_normal_count (n : ℕ) :
    Nat.card {H : BoundedDihedral n // H.val.Normal} ≤ (n + 1) * 3 := by
  let f : {H : BoundedDihedral n // H.val.Normal} → Fin (n + 1) × Fin 3 := fun H =>
    ⟨⟨(boundedSpec H.val).modulus, Nat.lt_succ_of_le (boundedSpec_modulus H.val)⟩,
      ⟨(boundedSpec H.val).code, Nat.lt_succ_of_le ((boundedSpec H.val).normal_code_le
        ((boundedSpec_subgroup H.val).symm ▸ H.property))⟩⟩
  have hf : Function.Injective f := by
    intro A B h
    apply Subtype.ext
    apply boundedSpec_injective n
    apply integerDihedral_code_injective
    exact Prod.ext (congrArg (fun a => a.1.val) h) (congrArg (fun a => a.2.val) h)
  simpa only [Nat.card_prod, Nat.card_fin] using Nat.card_le_card_of_injective f hf

private def largeModulusSpec {k : ℕ} (i j : Fin k) : IntegerDihedralSpec :=
  let m := k + i.val + 1
  ⟨m, by omega, some ((Int.quotientZMultiplesNatEquivZMod m).symm (j.val : ZMod m))⟩

private theorem largeModulusSpec_code {k : ℕ} (i j : Fin k) :
    (largeModulusSpec i j).code = j.val + 1 := by
  let m := k + i.val + 1
  let e := Int.quotientZMultiplesNatEquivZMod m
  change (e (e.symm (j.val : ZMod m))).val + 1 = j.val + 1
  have hj := j.isLt
  have hjm : j.val < m := by dsimp only [m]; omega
  rw [AddEquiv.apply_symm_apply, ZMod.val_natCast_of_lt hjm]

private theorem boundedDihedral_total_count (n : ℕ) :
    (n / 2) ^ 2 ≤ Nat.card (BoundedDihedral n) := by
  let k := n / 2
  let f : Fin k × Fin k → BoundedDihedral n := fun i =>
    let a := largeModulusSpec i.1 i.2
    ⟨a.subgroup, a.finiteSubgroup.property, by
      rw [a.index_subgroup]
      have hi := i.1.isLt
      change k + i.1.val + 1 ≤ n
      dsimp only [k] at hi ⊢
      omega⟩
  have hf : Function.Injective f := by
    intro A B h
    have hh : (largeModulusSpec A.1 A.2).finiteSubgroup =
        (largeModulusSpec B.1 B.2).finiteSubgroup :=
      Subtype.ext (congrArg (fun K : BoundedDihedral n => K.val) h)
    have he := integerDihedral_injective hh
    apply Prod.ext
    · apply Fin.ext
      have hmod := congrArg IntegerDihedralSpec.modulus he
      change k + A.1.val + 1 = k + B.1.val + 1 at hmod
      omega
    · apply Fin.ext
      have hcode := congrArg IntegerDihedralSpec.code he
      rw [largeModulusSpec_code, largeModulusSpec_code] at hcode
      omega
  have := boundedDihedral_finite n
  simpa only [Nat.card_prod, Nat.card_fin, pow_two, k] using Nat.card_le_card_of_injective f hf

private theorem infinite_dihedral_density :
    ∃ (G : Type) (groupG : Group G),
      letI := groupG
      Infinite G ∧ (∀ k : ℕ, Finite (OMA.S_mo_512552.BoundedIndex G k)) ∧
        Tendsto
          (fun k : ℕ =>
            (Nat.card {H : OMA.S_mo_512552.BoundedIndex G k // H.val.Normal} : ℝ) /
              (Nat.card (OMA.S_mo_512552.BoundedIndex G k) : ℝ))
          atTop (𝓝 (0 : ℝ)) := by
  have hinf : Infinite IntegerDihedral :=
    Infinite.of_injective (r : ℤ → IntegerDihedral) (fun _ _ h => GeneralizedDihedral.r.inj h)
  refine ⟨IntegerDihedral, inferInstance, hinf, boundedDihedral_finite, ?_⟩
  have hdiv : Tendsto (fun n : ℕ => ((n / 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Nat.tendsto_div_const_atTop (by decide : 2 ≠ 0))
  have hlim : Tendsto (fun n : ℕ => (12 : ℝ) / ((n / 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hdiv)
  apply tendsto_const_nhds.squeeze' hlim
  · exact Eventually.of_forall (fun n => by positivity)
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    let k := n / 2
    have hk : 0 < k := by dsimp only [k]; omega
    have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
    have hm : (k : ℝ) ^ 2 ≤ Nat.card (BoundedDihedral n) := by
      exact_mod_cast boundedDihedral_total_count n
    have hN : (Nat.card {H : BoundedDihedral n // H.val.Normal} : ℝ) ≤ 12 * k := by
      have hupper := boundedDihedral_normal_count n
      have hkn : (n + 1) * 3 ≤ 12 * k := by dsimp only [k]; omega
      exact_mod_cast hupper.trans hkn
    have hT : 0 < (Nat.card (BoundedDihedral n) : ℝ) :=
      (sq_pos_of_pos hkR).trans_le hm
    change (Nat.card {H : BoundedDihedral n // H.val.Normal} : ℝ) /
      (Nat.card (BoundedDihedral n) : ℝ) ≤ 12 / (k : ℝ)
    calc
      _ ≤ (12 * (k : ℝ)) / (Nat.card (BoundedDihedral n) : ℝ) :=
        div_le_div_of_nonneg_right hN hT.le
      _ ≤ (12 * (k : ℝ)) / (k : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hkR) hm
      _ = 12 / (k : ℝ) := by field_simp

theorem normal_subgroup_density {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (G : Type) (groupG : Group G),
      letI := groupG
      Infinite G ∧ (∀ k : ℕ, Finite (OMA.S_mo_512552.BoundedIndex G k)) ∧
        Tendsto
          (fun k : ℕ =>
            (Nat.card {H : OMA.S_mo_512552.BoundedIndex G k // H.val.Normal} : ℝ) /
              (Nat.card (OMA.S_mo_512552.BoundedIndex G k) : ℝ))
          atTop (𝓝 t) := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h]
    exact infinite_dihedral_density
  · exact positive_normal_subgroup_density h ht.2

end NormalDensity

theorem OMA.solution : type_of% @OMA.S_mo_512552.main := by
  apply NormalDensity.normal_subgroup_density
  constructor
  · positivity
  · have h : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith

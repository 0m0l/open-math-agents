import OMAReductions.R_Erdos50_erdos_50_R3

-- Reduction Erdos50.erdos_50.R3.H1.R1 of step Erdos50.erdos_50.R3.H1
-- Credit: @Falcury

namespace OMA.R_Erdos50_erdos_50_R3_H1_R1

open Real Set
open scoped Classical

/- A deterministic covering argument for the super-light contribution.
A nonnegative mixture of short intervals may have arbitrary overlap.
The residual only needs a one-sided bound on the integer lattice.
The two losses are 3/2 from prime counting and 4/3 from the cover. -/

private lemma interval_charge {Q : Finset ℕ} (hQ : ∀ p ∈ Q, Nat.Prime p)
    (B : Finset ℕ) {w c : ℝ} (hw : 0 ≤ w)
    (hc : ((B.filter Nat.Prime).card : ℝ) ≤ 3 / 2 * c) :
    (∑ p ∈ Q, if p ∈ B then w else 0) ≤ 3 / 2 * (w * c) := by
  have sub : Q.filter (fun p => p ∈ B) ⊆ B.filter Nat.Prime := by
    intro p hp
    obtain ⟨hpq,hpb⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpb,hQ p hpq⟩
  have hcard : ((Q.filter (fun p => p ∈ B)).card : ℝ) ≤ (B.filter Nat.Prime).card :=
    by exact_mod_cast Finset.card_le_card sub
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (hcard.trans hc) hw).trans_eq (by ring)

private lemma cover_transfer (Q L S : Finset ℕ) (B : ℕ → Finset ℕ)
    (f w c : ℕ → ℝ) (I E : ℝ) (hQ : ∀ p ∈ Q, Nat.Prime p) (hL : Q ⊆ L)
    (hw : ∀ n ∈ S, 0 ≤ w n)
    (hc : ∀ n ∈ S, (((B n).filter Nat.Prime).card : ℝ) ≤ 3 / 2 * c n)
    (cost : (∑ n ∈ S, w n * c n) ≤ 4 / 3 * I)
    (err : (∑ k ∈ L, max 0 (f k - ∑ n ∈ S, if k ∈ B n then w n else 0)) ≤ E) :
    (∑ p ∈ Q, f p) ≤ 2 * I + E := by
  let A (p : ℕ) := ∑ n ∈ S, if p ∈ B n then w n else 0
  have mass : (∑ p ∈ Q, A p) ≤ 3 / 2 * ∑ n ∈ S, w n * c n := by
    unfold A
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun n hn => interval_charge hQ (B n) (hw n hn) (hc n hn)
  have excess : (∑ p ∈ Q, (f p - A p)) ≤ E := by
    calc
      _ ≤ ∑ p ∈ Q, max 0 (f p - A p) := Finset.sum_le_sum fun _ _ => le_max_right _ _
      _ ≤ ∑ p ∈ L, max 0 (f p - A p) :=
        Finset.sum_le_sum_of_subset_of_nonneg hL (fun _ _ _ => le_max_left _ _)
      _ ≤ E := err
  rw [Finset.sum_sub_distrib] at excess
  linarith

private lemma remove_small (K : ℕ) (L S : Finset ℕ) (B : ℕ → Finset ℕ)
    (f w : ℕ → ℝ) (hw : ∀ n ∈ S, 0 ≤ w n)
    (hz : ∀ n < K, ∀ k ∈ B n, f k = 0) :
    (∑ k ∈ L, max 0 (f k - ∑ n ∈ S.filter (K ≤ ·), if k ∈ B n then w n else 0)) ≤
      ∑ k ∈ L, max 0 (f k - ∑ n ∈ S, if k ∈ B n then w n else 0) := by
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : f k = 0
  · have hn : 0 ≤ ∑ n ∈ S.filter (K ≤ ·), if k ∈ B n then w n else 0 :=
      Finset.sum_nonneg fun n h => by split <;> [exact hw n (Finset.mem_filter.mp h).1; exact le_rfl]
    rw [hk, max_eq_left (sub_nonpos.mpr hn)]
    exact le_max_left _ _
  · have he : (∑ n ∈ S.filter (K ≤ ·), if k ∈ B n then w n else 0) =
        ∑ n ∈ S, if k ∈ B n then w n else 0 := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro n hn h
      have hlt : n < K := lt_of_not_ge fun hkn => h (Finset.mem_filter.mpr ⟨hn,hkn⟩)
      exact if_neg fun hmem => hk (hz n hlt k hmem)
    rw [he]

/-- A fixed-length specialization of Guth and Maynard, arXiv:2405.20552,
Corollary 1.3. The length exponent 0.57 is strictly above 17/30. -/
def H1 : Prop :=
  let h := fun n : ℕ => ⌈(n : ℝ) ^ (0.57 : ℝ)⌉₊
  ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
    (((Finset.Ioc n (n + h n)).filter Nat.Prime).card : ℝ) ≤
      3 / 2 * ((h n : ℝ) / log n)

/-- Approximate the scaled kernel on all integers by weighted intervals.
Only excess above the cover is penalized. Costs use lengths and logarithms,
with no prime counts in the objective. -/
def H2 : Prop :=
  let l : ℝ → ℝ := fun t => -log (1 - 1 / t)
  let F : Finset ℕ → ℝ := fun D => ∏ p ∈ D, ((p : ℝ) - 1)
  let a : Finset ℕ → ℝ := fun D => ∑ p ∈ D, l p
  let P : ℝ → Finset ℕ := fun z => Nat.primesBelow (⌊z⌋₊ + 1)
  let M : ℝ → ℝ := fun z => ∏ p ∈ P z, (1 - 1 / (p : ℝ))
  let ν : ℝ → Set ℝ → ℝ := fun z S => ∑ D ∈ (P z).powerset, if a D ∈ S then M z / F D else 0
  let g : ℝ → ℝ → Set ℝ → ℝ := fun Φ t B => ∑ D ∈ (Nat.primesBelow ⌈t⌉₊).powerset,
    if Φ ≤ F D * (t - 1) ∧ a D + l t ∈ B then 1 / (F D * (t - 1)) else 0
  ∀ m : ℝ, 1 ≤ m → ∀ D : ℝ, ∃ a₀ u₅ : ℝ, 0 < u₅ ∧ ∀ u : ℝ, 0 < u → u < u₅ → let Z := u⁻¹;
    ∀ x y : ℝ, m⁻¹ ≤ x → y ≤ m → u / 100 ≤ y - x → y - x ≤ 8 * u →
    (∀ v : ℝ, u ≤ v → v ≤ 1 / 30 → ∀ s t : ℝ, ∀ J ∈ ({Icc s t, Ico s t, Ioc s t, Ioo s t} : Set (Set ℝ)),
      J ⊆ Ioo ((x + y) / 2 - 20 * v) ((x + y) / 2 + 20 * v) → v / 100 ≤ t - s → t - s ≤ 40 * v →
      ν v⁻¹ J ≤ D * (t - s)) →
    ∀ W : ℤ, a₀ * log Z ≤ W → W ≤ 3 * log Z / log (log Z) * log Z →
      let h := fun n : ℕ => ⌈(n : ℝ) ^ (0.57 : ℝ)⌉₊
      ∃ (S : Finset ℕ) (w : ℕ → ℝ), (∀ n ∈ S, 0 ≤ w n) ∧
        (∑ n ∈ S, w n * ((h n : ℝ) / log n)) ≤
          4 / 3 * (M Z * ∫ t in (31 : ℝ)..(Z ^ (0.7 : ℝ) + log Z ^ 3),
            g (exp W) t (Icc (x - (y - x) / 20) (y + (y - x) / 20)) / log t) ∧
        (∑ k ∈ Finset.Icc 31 ⌊Z ^ (0.7 : ℝ)⌋₊,
          max 0 (M Z * g (exp W) k (Icc x y) -
            ∑ n ∈ S, if k ∈ Finset.Ioc n (n + h n) then w n else 0)) ≤ (y - x) / log Z

theorem main : H1 → H2 → OMA.R_Erdos50_erdos_50_R3.H1 := by
  intro count cover
  obtain ⟨K,hcount⟩ := count
  unfold OMA.R_Erdos50_erdos_50_R3.H1
  intro l F a P M ν g m hm D
  obtain ⟨a₀,u₅,hu₅,hcover⟩ := cover m hm D
  let h := fun n : ℕ => ⌈(n : ℝ) ^ (0.57 : ℝ)⌉₊
  let T := (Finset.range K).sup fun n => n + h n
  let A (p : ℕ) := ∑ d ∈ (Nat.primesBelow p).powerset, |F d * ((p : ℝ) - 1)|
  let R := ∑ p ∈ Finset.range (T+1), A p
  refine ⟨max 1 (max a₀ R), min u₅ (exp (-1)), lt_min hu₅ (exp_pos _), ?_⟩
  intro u hu hu' Z x y hx hy hd hd' regular W hlo hhi
  have hlog : 1 ≤ log Z := by
    change 1 ≤ log u⁻¹
    rw [log_inv]
    linarith [(log_lt_iff_lt_exp hu).mpr (lt_min_iff.mp hu').2]
  have hwgt : max a₀ R ≤ (W : ℝ) := calc
    _ ≤ max 1 (max a₀ R) := le_max_right _ _
    _ ≤ max 1 (max a₀ R) * log Z := le_mul_of_one_le_right (by positivity) hlog
    _ ≤ _ := hlo
  have hlow : a₀ * log Z ≤ (W : ℝ) :=
    (mul_le_mul_of_nonneg_right ((le_max_left a₀ R).trans (le_max_right 1 _))
      (by linarith : 0 ≤ log Z)).trans hlo
  obtain ⟨S,w,hw,cost,err⟩ :=
    hcover u hu (lt_min_iff.mp hu').1 x y hx hy hd hd' regular W hlow hhi
  have hz : ∀ n < K, ∀ p ∈ Finset.Ioc n (n + h n), M Z * g (exp W) p (Icc x y) = 0 := by
    intro n hn p hp
    have hpT : p ≤ T := (Finset.mem_Ioc.mp hp).2.trans
      (Finset.le_sup (f := fun i => i + h i) (Finset.mem_range.mpr hn))
    apply mul_eq_zero_of_right
    unfold g
    rw [Nat.ceil_natCast]
    refine Finset.sum_eq_zero fun d hd => if_neg fun he => ?_
    have hb : F d * ((p : ℝ) - 1) ≤ R := by
      apply (le_abs_self _).trans
      apply (Finset.single_le_sum (f := fun d => |F d * ((p : ℝ) - 1)|)
        (fun _ _ => abs_nonneg _) hd).trans
      exact Finset.single_le_sum (f := A) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hpT))
    have hr := (le_max_right a₀ R).trans hwgt
    linarith [he.1, add_one_le_exp (W : ℝ)]
  let Q := (P (Z ^ (0.7 : ℝ))).filter fun p => 31 ≤ p
  have hQ : ∀ p ∈ Q, Nat.Prime p := fun p hp =>
    Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1
  have hL : Q ⊆ Finset.Icc 31 ⌊Z ^ (0.7 : ℝ)⌋₊ := by
    intro p hp
    obtain ⟨hp',h31⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Icc.mpr ⟨h31, Nat.le_of_lt_succ (Nat.mem_primesBelow.mp hp').1⟩
  rw [Finset.mul_sum]
  refine cover_transfer Q _ (S.filter (K ≤ ·)) (fun n => Finset.Ioc n (n + h n))
    (fun p => M Z * g (exp W) p (Icc x y)) w (fun n => (h n : ℝ) / log n)
    _ _ hQ hL (fun n hn => hw n (Finset.mem_filter.mp hn).1)
    (fun n hn => hcount n (Finset.mem_filter.mp hn).2) ?_ ?_
  · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_) cost
    intro n hn _
    exact mul_nonneg (hw n hn) (div_nonneg (by positivity) (Real.log_natCast_nonneg n))
  · exact (remove_small K _ S (fun n => Finset.Ioc n (n + h n))
      (fun p => M Z * g (exp W) p (Icc x y)) w hw hz).trans err

end OMA.R_Erdos50_erdos_50_R3_H1_R1

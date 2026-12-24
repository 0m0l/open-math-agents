import OMAReductions.R_oeis_a385812_R1

open Filter
open scoped Topology

namespace OMA.R_oeis_a385812_R1_H1_R1

/-- Joint bin law at consecutive integers (Prop 2.2 of the joint Dickman preprint with finite
Fourier inversion). Fix `J ≥ 2`. Bin `k` (for `1 ≤ k < J`) holds the primes in
`(N^(k/J), N^((k+1)/J)]`. The label of `m` records, for each bin, the number of prime factors of `m`
in that bin with multiplicity, reduced mod `J+1`. As `N → ∞` the labels of `n` and `n+1` for `n`
uniform in `[1,N]` are asymptotically independent. -/
def H1 : Prop :=
  ∀ J : ℕ, 2 ≤ J → ∀ a b : Fin (J-1) → Fin (J+1),
    let v := fun (N m : ℕ) (k : Fin (J-1)) => Fin.ofNat (J+1) ((m.primeFactors.filter (fun p : ℕ =>
      (N:ℝ) ^ (((k:ℕ)+1:ℝ)/J) < p ∧ (p:ℝ) ≤ (N:ℝ) ^ (((k:ℕ)+2:ℝ)/J))).sum
        (fun p => m.factorization p))
    Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun n => v N n = a ∧ v N (n+1) = b)).card : ℝ) / N -
        ((((Finset.Icc 1 N).filter (fun n => v N n = a)).card : ℝ) / N) *
        ((((Finset.Icc 1 N).filter (fun n => v N n = b)).card : ℝ) / N))
      atTop (𝓝 0)

/-- One site: for some resolution `J`, the label of `m` (prime factor counts with multiplicity in the
bins `(N^(k/J), N^((k+1)/J)]`, `1 ≤ k < J`, reduced mod `J+1`) determines `log s(m) / log N` up to
`ε`, except on at most `ε N` of the integers in `[1,N]`. -/
def H2 : Prop :=
  let s := fun n : ℕ => Nat.findGreatest (fun d => d ∣ n) n.sqrt
  ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, 2 ≤ J ∧ ∃ g : (Fin (J-1) → Fin (J+1)) → ℝ,
    let v := fun (N m : ℕ) (k : Fin (J-1)) => Fin.ofNat (J+1) ((m.primeFactors.filter (fun p : ℕ =>
      (N:ℝ) ^ (((k:ℕ)+1:ℝ)/J) < p ∧ (p:ℝ) ≤ (N:ℝ) ^ (((k:ℕ)+2:ℝ)/J))).sum
        (fun p => m.factorization p))
    ∀ᶠ N : ℕ in atTop, (((Finset.Icc 1 N).filter (fun m =>
      ε ≤ |Real.log (s m) / Real.log N - g (v N m)|)).card : ℝ) ≤ ε * N

/-- One site: `log s(m) / log N` does not concentrate. No window of width `2η` holds more than
an `ε` share of `[1,N]`, uniformly in the window, for all large `N`. -/
def H3 : Prop :=
  let s := fun n : ℕ => Nat.findGreatest (fun d => d ∣ n) n.sqrt
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop, ∀ t : ℝ,
    (((Finset.Icc 1 N).filter (fun m =>
      |Real.log (s m) / Real.log N - t| < η)).card : ℝ) ≤ ε * N

/-- Pointwise asymptotic independence of a finite label at `n` and `n+1` extends to every
relation between the two labels. -/
theorem relation_independence {L : Type*} [Fintype L] [DecidableEq L] (v : ℕ → ℕ → L)
    (h : ∀ a b : L, Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun n => v N n = a ∧ v N (n+1) = b)).card : ℝ) / N -
        ((((Finset.Icc 1 N).filter (fun n => v N n = a)).card : ℝ) / N) *
        ((((Finset.Icc 1 N).filter (fun n => v N n = b)).card : ℝ) / N)) atTop (𝓝 0))
    (Q : L → L → Prop) [DecidableRel Q] :
    Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun n => Q (v N n) (v N (n+1)))).card : ℝ) / N -
      ((((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
        (fun nm => Q (v N nm.1) (v N nm.2))).card : ℝ) / (N : ℝ)^2) atTop (𝓝 0) := by
  let t : Finset (L × L) := Finset.univ.filter (fun ab => Q ab.1 ab.2)
  have key : ∀ N : ℕ,
      (((Finset.Icc 1 N).filter (fun n => Q (v N n) (v N (n+1)))).card : ℝ) / N -
      ((((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
        (fun nm => Q (v N nm.1) (v N nm.2))).card : ℝ) / (N : ℝ)^2 =
      ∑ ab ∈ t, ((((Finset.Icc 1 N).filter (fun n => v N n = ab.1 ∧ v N (n+1) = ab.2)).card : ℝ) / N -
        ((((Finset.Icc 1 N).filter (fun n => v N n = ab.1)).card : ℝ) / N) *
        ((((Finset.Icc 1 N).filter (fun n => v N n = ab.2)).card : ℝ) / N)) := by
    intro N
    set I := Finset.Icc 1 N
    have c1 : ((I.filter (fun n => Q (v N n) (v N (n+1)))).card : ℝ) =
        ∑ ab ∈ t, ((I.filter (fun n => v N n = ab.1 ∧ v N (n+1) = ab.2)).card : ℝ) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun n => (v N n, v N (n+1))) (t := t)]
      · push_cast
        apply Finset.sum_congr rfl
        intro ab hab
        have hq : Q ab.1 ab.2 := (Finset.mem_filter.mp hab).2
        congr 1
        rw [Finset.filter_filter]
        apply congrArg Finset.card
        apply Finset.filter_congr
        intro n _
        constructor
        · rintro ⟨_, e⟩
          rw [← e]; exact ⟨rfl, rfl⟩
        · rintro ⟨e1, e2⟩
          refine ⟨?_, ?_⟩
          · rw [e1, e2]; exact hq
          · rw [e1, e2]
      · intro n hn
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hn
        simp [t, hn.2]
    have c2 : ((((I ×ˢ I).filter (fun nm => Q (v N nm.1) (v N nm.2))).card : ℝ)) =
        ∑ ab ∈ t, ((I.filter (fun n => v N n = ab.1)).card : ℝ) *
          ((I.filter (fun n => v N n = ab.2)).card : ℝ) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun nm => (v N nm.1, v N nm.2)) (t := t)]
      · push_cast
        apply Finset.sum_congr rfl
        rintro ⟨a, b⟩ hab
        have hq : Q a b := (Finset.mem_filter.mp hab).2
        rw [← Nat.cast_mul, ← Finset.card_product, Finset.filter_filter]
        congr 2
        ext ⟨n, m⟩
        simp only [Finset.mem_filter, Finset.mem_product, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hn, hm⟩, _, e1, e2⟩
          exact ⟨⟨hn, e1⟩, hm, e2⟩
        · rintro ⟨⟨hn, e1⟩, hm, e2⟩
          refine ⟨⟨hn, hm⟩, ?_, e1, e2⟩
          rw [e1, e2]; exact hq
      · intro nm hnm
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hnm
        simp [t, hnm.2]
    rw [c1, c2, Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro ab _
    ring
  simp_rw [key]
  have := tendsto_finsetSum t (fun ab _ => h ab.1 ab.2)
  simpa using this

/-- Covering a filter by two filters. -/
theorem card_filter_le_two {α : Type*} [DecidableEq α] (S : Finset α) (p q r : α → Prop)
    [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (h : ∀ x ∈ S, p x → q x ∨ r x) :
    (S.filter p).card ≤ (S.filter q).card + (S.filter r).card := by
  apply le_trans (Finset.card_le_card _) (Finset.card_union_le _ _)
  intro x hx
  obtain ⟨hS, hp⟩ := Finset.mem_filter.mp hx
  rcases h x hS hp with hq | hr
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hS, hq⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hS, hr⟩)

/-- Changing a label on a set `D` changes a consecutive count by at most `2|D|`. -/
theorem consecutive_perturb (N : ℕ) (f g : ℕ → ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] :
    ((Finset.Icc 1 N).filter (fun n => P (f n) (f (n+1)))).card ≤
      ((Finset.Icc 1 N).filter (fun n => P (g n) (g (n+1)))).card +
      2 * ((Finset.Icc 1 (N+1)).filter (fun m => f m ≠ g m)).card := by
  have base := card_filter_le_two (Finset.Icc 1 N) (fun n => P (f n) (f (n+1)))
    (fun n => P (g n) (g (n+1))) (fun n => f n ≠ g n ∨ f (n+1) ≠ g (n+1)) (by
      intro n _ hp
      by_cases e1 : f n = g n
      · by_cases e2 : f (n+1) = g (n+1)
        · left; rw [← e1, ← e2]; exact hp
        · right; right; exact e2
      · right; left; exact e1)
  have split := card_filter_le_two (Finset.Icc 1 N)
    (fun n => f n ≠ g n ∨ f (n+1) ≠ g (n+1)) (fun n => f n ≠ g n) (fun n => f (n+1) ≠ g (n+1))
    (fun _ _ h => h)
  have d1 : ((Finset.Icc 1 N).filter (fun n => f n ≠ g n)).card ≤
      ((Finset.Icc 1 (N+1)).filter (fun m => f m ≠ g m)).card := by
    apply Finset.card_le_card
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨⟨hn.1.1, by omega⟩, hn.2⟩
  have d2 : ((Finset.Icc 1 N).filter (fun n => f (n+1) ≠ g (n+1))).card ≤
      ((Finset.Icc 1 (N+1)).filter (fun m => f m ≠ g m)).card := by
    rw [← Finset.card_image_of_injective _ (add_left_injective 1)]
    apply Finset.card_le_card
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨⟨by omega, by omega⟩, hn.2⟩
  omega

/-- Changing a label on a set `D ⊆ [1,N]` changes a pair count by at most `2N|D|`. -/
theorem pair_perturb (N : ℕ) (f g : ℕ → ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] :
    (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun nm => P (f nm.1) (f nm.2))).card ≤
      (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun nm => P (g nm.1) (g nm.2))).card +
      2 * (N * ((Finset.Icc 1 N).filter (fun m => f m ≠ g m)).card) := by
  set I := Finset.Icc 1 N
  set D := I.filter (fun m => f m ≠ g m)
  have base := card_filter_le_two (I ×ˢ I) (fun nm => P (f nm.1) (f nm.2))
    (fun nm => P (g nm.1) (g nm.2)) (fun nm => f nm.1 ≠ g nm.1 ∨ f nm.2 ≠ g nm.2) (by
      intro nm _ hp
      by_cases e1 : f nm.1 = g nm.1
      · by_cases e2 : f nm.2 = g nm.2
        · left; rw [← e1, ← e2]; exact hp
        · right; right; exact e2
      · right; left; exact e1)
  have split := card_filter_le_two (I ×ˢ I)
    (fun nm => f nm.1 ≠ g nm.1 ∨ f nm.2 ≠ g nm.2) (fun nm => f nm.1 ≠ g nm.1)
    (fun nm => f nm.2 ≠ g nm.2) (fun _ _ h => h)
  have d1 : ((I ×ˢ I).filter (fun nm => f nm.1 ≠ g nm.1)).card ≤ N * D.card := by
    have : (I ×ˢ I).filter (fun nm => f nm.1 ≠ g nm.1) = D ×ˢ I := by
      ext ⟨n, m⟩; simp [D, and_assoc, and_comm]
    rw [this, Finset.card_product, mul_comm]; simp [I]
  have d2 : ((I ×ˢ I).filter (fun nm => f nm.2 ≠ g nm.2)).card ≤ N * D.card := by
    have : (I ×ˢ I).filter (fun nm => f nm.2 ≠ g nm.2) = I ×ˢ D := by
      ext ⟨n, m⟩; simp [D, and_assoc]
    rw [this, Finset.card_product]; simp [I]
  omega

/-- If `T` stays `η` away from every grid point `j/K` and `T'`, `x` are within `δ ≤ η/2` of `T`,
then `K T'` and `K x` have the same floor. -/
theorem floor_agree (K : ℕ) (hK : 0 < K) {T T' x η δ : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hx : |T - x| < δ) (hT' : |T' - T| < δ) (hδη : 2 * δ ≤ η)
    (hw : ∀ j ∈ Finset.range (K+1), η ≤ |T - (j:ℝ)/K|) : ⌊(K:ℝ) * T'⌋₊ = ⌊(K:ℝ) * x⌋₊ := by
  have hKr : (0:ℝ) < K := by exact_mod_cast hK
  have hδ : 0 < δ := lt_of_le_of_lt (abs_nonneg _) hx
  have scale (j : ℕ) (hj : j ≤ K) : (K:ℝ) * η ≤ |(K:ℝ) * T - j| := by
    have h := hw j (Finset.mem_range.mpr (by omega))
    have e : (K:ℝ) * T - j = K * (T - j/K) := by field_simp
    rw [e, abs_mul, abs_of_pos hKr]
    exact mul_le_mul_of_nonneg_left h hKr.le
  set n := ⌊(K:ℝ) * T⌋₊ with hn
  have KT0 : 0 ≤ (K:ℝ) * T := mul_nonneg hKr.le hT0
  have lo : (n:ℝ) ≤ K * T := Nat.floor_le KT0
  have hi : (K:ℝ) * T < n + 1 := Nat.lt_floor_add_one _
  have nK : n < K := by
    have le : n ≤ K := Nat.floor_le_of_le (by nlinarith)
    rcases lt_or_eq_of_le le with h | h
    · exact h
    · exfalso
      have s1 := scale K le_rfl
      have : (K:ℝ) * T = K := by
        have : (K:ℝ) ≤ K * T := by have l := lo; rw [h] at l; exact l
        nlinarith
      rw [this, sub_self, abs_zero] at s1
      nlinarith
  have gap_lo : (n:ℝ) + K * η ≤ K * T := by
    have s1 := scale n nK.le
    rw [abs_of_nonneg (by linarith)] at s1
    linarith
  have gap_hi : (K:ℝ) * T + K * η ≤ n + 1 := by
    have s1 := scale (n+1) nK
    push_cast at s1
    rw [abs_of_nonpos (by linarith)] at s1
    linarith
  have near (y : ℝ) (hy : |y - T| < δ) : ⌊(K:ℝ) * y⌋₊ = n := by
    have hy' := abs_lt.mp hy
    have a1 : (K:ℝ) * (y - T) < K * δ := mul_lt_mul_of_pos_left hy'.2 hKr
    have a2 : -((K:ℝ) * δ) < K * (y - T) := by nlinarith [hy'.1]
    have b : (K:ℝ) * δ ≤ K * η := by nlinarith
    rw [Nat.floor_eq_iff (by nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])]
    constructor <;> nlinarith
  rw [near T' hT', near x (by rw [abs_sub_comm]; exact hx)]

/-- The label `Nat.log (N+2) (s^K)` as a floor. -/
theorem natLog_eq_floor (N s K : ℕ) :
    Nat.log (N+2) (s ^ K) = ⌊(K:ℝ) * (Real.log s / Real.log ((N:ℝ)+2))⌋₊ := by
  rw [← Real.natFloor_logb_natCast, Real.logb]
  push_cast
  rw [Real.log_pow, mul_div_assoc]

/-- Changing the base of the logarithm from `N` to `N+2` moves `log s / log N` by at most `2/N`. -/
theorem base_shift {N s : ℕ} (hN : 3 ≤ N) (hs : 1 ≤ s) (hsN : s ≤ N + 2) :
    |Real.log s / Real.log ((N:ℝ)+2) - Real.log s / Real.log N| ≤ 2 / N := by
  have hN' : (3:ℝ) ≤ N := by exact_mod_cast hN
  have l1 : 1 ≤ Real.log (N:ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have l2 : Real.log (N:ℝ) ≤ Real.log ((N:ℝ)+2) := Real.log_le_log (by linarith) (by linarith)
  have ls0 : 0 ≤ Real.log (s:ℝ) := Real.log_natCast_nonneg s
  have ls1 : Real.log (s:ℝ) ≤ Real.log ((N:ℝ)+2) :=
    Real.log_le_log (by exact_mod_cast hs) (by exact_mod_cast hsN)
  have dl : Real.log ((N:ℝ)+2) - Real.log N ≤ 2 / N := by
    rw [← Real.log_div (by linarith) (by linarith)]
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < ((N:ℝ)+2)/N by positivity)
    have e : ((N:ℝ)+2)/N - 1 = 2/N := by field_simp; ring
    linarith
  have dl0 : 0 ≤ Real.log ((N:ℝ)+2) - Real.log N := by linarith
  have pos1 : 0 < Real.log (N:ℝ) := by linarith
  have pos2 : 0 < Real.log ((N:ℝ)+2) := by linarith
  have e : Real.log s / Real.log ((N:ℝ)+2) - Real.log s / Real.log N =
      -(Real.log s * (Real.log ((N:ℝ)+2) - Real.log N) / (Real.log N * Real.log ((N:ℝ)+2))) := by
    field_simp; ring
  rw [e, abs_neg, abs_of_nonneg (by positivity)]
  rw [div_le_iff₀ (by positivity)]
  have h2N : 0 ≤ 2 / (N:ℝ) := by positivity
  calc Real.log s * (Real.log ((N:ℝ)+2) - Real.log N)
      ≤ Real.log ((N:ℝ)+2) * (2 / N) := mul_le_mul ls1 dl dl0 pos2.le
    _ ≤ 2 / N * (Real.log N * Real.log ((N:ℝ)+2)) := by
      nlinarith [mul_nonneg (mul_nonneg h2N pos2.le) (sub_nonneg.mpr l1)]

theorem side_pos {m : ℕ} (hm : 1 ≤ m) : 1 ≤ Nat.findGreatest (fun d => d ∣ m) m.sqrt :=
  Nat.le_findGreatest (Nat.le_sqrt.mpr (by omega)) (one_dvd m)

theorem side_sq (m : ℕ) :
    Nat.findGreatest (fun d => d ∣ m) m.sqrt * Nat.findGreatest (fun d => d ∣ m) m.sqrt ≤ m :=
  Nat.le_sqrt.mp (Nat.findGreatest_le _)

/-- Away from `N+1`, from the bad set of the label approximation, and from `K+1` windows around
the grid points `j/K`, the logarithmic label equals the floor of the approximation. -/
theorem labels_agree (K : ℕ) (hK : 0 < K) {L : Type*} (v : ℕ → ℕ → L) (g : L → ℝ) {δ η ε1 : ℝ}
    (hδ : 0 < δ) (hδη : 2*δ ≤ η)
    (h2 : ∀ᶠ N : ℕ in atTop, (((Finset.Icc 1 N).filter (fun m =>
      δ ≤ |Real.log (Nat.findGreatest (fun d => d ∣ m) m.sqrt) / Real.log N - g (v N m)|)).card : ℝ)
        ≤ δ * N)
    (h3 : ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, (((Finset.Icc 1 N).filter (fun m =>
      |Real.log (Nat.findGreatest (fun d => d ∣ m) m.sqrt) / Real.log N - t| < η)).card : ℝ)
        ≤ ε1 * N) :
    ∀ᶠ N : ℕ in atTop, (((Finset.Icc 1 (N+1)).filter (fun m =>
      Nat.log (N+2) ((Nat.findGreatest (fun d => d ∣ m) m.sqrt) ^ K) ≠
        ⌊(K:ℝ) * g (v N m)⌋₊)).card : ℝ) ≤ δ * N + (K+1) * (ε1 * N) + 1 := by
  filter_upwards [h2, h3, eventually_ge_atTop 3, eventually_gt_atTop ⌈2/δ⌉₊] with N hb hw hN3 hNδ
  have hNr : (3:ℝ) ≤ N := by exact_mod_cast hN3
  have small : 2 / (N:ℝ) < δ := by
    have c : 2/δ < N := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hNδ)
    rw [div_lt_iff₀ (by linarith)]
    rw [div_lt_iff₀ hδ] at c
    linarith
  have logN : 0 < Real.log (N:ℝ) := Real.log_pos (by linarith)
  let T := fun m : ℕ => Real.log (Nat.findGreatest (fun d => d ∣ m) m.sqrt) / Real.log N
  let Bad := (Finset.Icc 1 N).filter (fun m => δ ≤ |T m - g (v N m)|)
  let W := fun j : ℕ => (Finset.Icc 1 N).filter (fun m => |T m - (j:ℝ)/K| < η)
  have cover : (Finset.Icc 1 (N+1)).filter (fun m =>
      Nat.log (N+2) ((Nat.findGreatest (fun d => d ∣ m) m.sqrt) ^ K) ≠
        ⌊(K:ℝ) * g (v N m)⌋₊) ⊆ ({N+1} ∪ Bad) ∪ (Finset.range (K+1)).biUnion W := by
    intro m hm
    obtain ⟨hI, hne⟩ := Finset.mem_filter.mp hm
    obtain ⟨m1, mN⟩ := Finset.mem_Icc.mp hI
    by_cases e : m = N+1
    · simp [e]
    have mN' : m ≤ N := by omega
    have mI : m ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨m1, mN'⟩
    by_contra hout
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion, not_or, not_exists,
      not_and] at hout
    have good : |T m - g (v N m)| < δ := by
      by_contra h
      exact hout.1.2 (Finset.mem_filter.mpr ⟨mI, le_of_not_gt h⟩)
    have far : ∀ j ∈ Finset.range (K+1), η ≤ |T m - (j:ℝ)/K| := by
      intro j hj
      by_contra h
      exact hout.2 j hj (Finset.mem_filter.mpr ⟨mI, lt_of_not_ge h⟩)
    set sm := Nat.findGreatest (fun d => d ∣ m) m.sqrt with hsm
    have s1 : 1 ≤ sm := side_pos m1
    have sN : sm ≤ N := by
      have := side_sq m
      rw [← hsm] at this
      nlinarith
    have ls0 : 0 ≤ Real.log (sm:ℝ) := Real.log_natCast_nonneg _
    have ls1 : Real.log (sm:ℝ) ≤ Real.log N :=
      Real.log_le_log (by exact_mod_cast s1) (by exact_mod_cast sN)
    have T0 : 0 ≤ T m := div_nonneg ls0 logN.le
    have T1 : T m ≤ 1 := (div_le_one logN).mpr ls1
    have shift := base_shift hN3 s1 (by omega)
    have agree := floor_agree K hK T0 T1 good (lt_of_le_of_lt shift small) hδη far
    apply hne
    rw [natLog_eq_floor]
    exact agree
  have c1 := Finset.card_le_card cover
  have c2 := Finset.card_union_le ({N+1} ∪ Bad) ((Finset.range (K+1)).biUnion W)
  have c3 := Finset.card_union_le ({N+1} : Finset ℕ) Bad
  have c4 := Finset.card_biUnion_le (s := Finset.range (K+1)) (t := W)
  have cW : ∀ j ∈ Finset.range (K+1), ((W j).card : ℝ) ≤ ε1 * N := fun j _ => hw _
  have sumW : (((Finset.range (K+1)).sum (fun j => (W j).card) : ℕ) : ℝ) ≤ (K+1) * (ε1 * N) := by
    push_cast
    have := Finset.sum_le_sum cW
    simpa using this
  have hbad : (Bad.card : ℝ) ≤ δ * N := hb
  have total : ((((Finset.Icc 1 (N+1)).filter (fun m =>
      Nat.log (N+2) ((Nat.findGreatest (fun d => d ∣ m) m.sqrt) ^ K) ≠
        ⌊(K:ℝ) * g (v N m)⌋₊)).card : ℕ) : ℝ) ≤
      1 + (Bad.card : ℝ) + (((Finset.range (K+1)).sum (fun j => (W j).card) : ℕ) : ℝ) := by
    have := c1.trans (c2.trans (Nat.add_le_add_right c3 _ |>.trans (Nat.add_le_add_left c4 _)))
    rw [Finset.card_singleton] at this
    exact_mod_cast this
  linarith

-- independence_of_label_approximation: written by gpt (gpt/epsilon_transfer.lean), ne_comm step patched.
/-- Approximation on an arbitrarily large fraction of `[1,N]` preserves
    asymptotic independence for a fixed relation. -/
theorem independence_of_label_approximation (f : ℕ → ℕ → ℕ)
    (P : ℕ → ℕ → Prop) [DecidableRel P] :
    let joint := fun (g : ℕ → ℕ → ℕ) N =>
      (((Finset.Icc 1 N).filter (fun n => P (g N n) (g N (n+1)))).card : ℝ) / N
    let independent := fun (g : ℕ → ℕ → ℕ) N =>
      ((((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
        (fun nm => P (g N nm.1) (g N nm.2))).card : ℝ) / (N : ℝ)^2
    (∀ δ : ℝ, 0 < δ → ∃ g : ℕ → ℕ → ℕ,
      Tendsto (fun N => joint g N - independent g N) atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (((Finset.Icc 1 (N+1)).filter (fun m => f N m ≠ g N m)).card : ℝ) ≤ δ * N + 1) →
    Tendsto (fun N => joint f N - independent f N) atTop (𝓝 0) := by
  dsimp only
  intro approx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g, hg, herrors⟩ := approx (ε/8) (by positivity)
  have hsmall := Metric.tendsto_nhds.mp hg (ε/4) (by positivity)
  have htend : Tendsto (fun N : ℕ => (2:ℝ)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hboundary := Metric.tendsto_nhds.mp htend (ε/8) (by positivity)
  filter_upwards [herrors, hsmall, hboundary, eventually_ge_atTop (1 : ℕ)] with N herrors hsmall hboundary hN
  let I := Finset.Icc 1 N
  let D := I.filter (fun m => f N m ≠ g N m)
  let Dplus := (Finset.Icc 1 (N+1)).filter (fun m => f N m ≠ g N m)
  let A := fun u : ℕ → ℕ => (I.filter (fun n => P (u n) (u (n+1)))).card
  let B := fun u : ℕ → ℕ => ((I ×ˢ I).filter (fun nm => P (u nm.1) (u nm.2))).card
  let u := f N
  let v := g N
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hNsquare := pow_pos hNpos 2
  have hD : D.card ≤ Dplus.card := by
    apply Finset.card_le_card
    intro m hm
    obtain ⟨hmI, hmne⟩ := Finset.mem_filter.mp hm
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hmI
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo, by omega⟩, hmne⟩
  have hDcast : (D.card : ℝ) ≤ (Dplus.card : ℝ) := by exact_mod_cast hD
  change (Dplus.card : ℝ) ≤ ε/8 * N + 1 at herrors
  have hAuv : (A u : ℝ) ≤ (A v : ℝ) + 2 * Dplus.card := by
    exact_mod_cast consecutive_perturb N u v P
  have hAvu : (A v : ℝ) ≤ (A u : ℝ) + 2 * Dplus.card := by
    have h := consecutive_perturb N v u P
    have e : (Finset.Icc 1 (N+1)).filter (fun m => v m ≠ u m) = Dplus :=
      Finset.filter_congr (fun _ _ => ne_comm)
    rw [e] at h
    exact_mod_cast h
  have hBuv : (B u : ℝ) ≤ (B v : ℝ) + 2 * ((N : ℝ) * D.card) := by
    exact_mod_cast pair_perturb N u v P
  have hBvu : (B v : ℝ) ≤ (B u : ℝ) + 2 * ((N : ℝ) * D.card) := by
    have h := pair_perturb N v u P
    have e : I.filter (fun m => v m ≠ u m) = D :=
      Finset.filter_congr (fun _ _ => ne_comm)
    rw [e] at h
    exact_mod_cast h
  have hdiffA : |(A u : ℝ)/N - (A v : ℝ)/N| ≤ ε/4 + 2/N := by
    rw [← sub_div, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos, abs_le]
    have he : (ε/4 + 2/N) * N = ε/4 * N + 2 := by field_simp
    rw [he]
    constructor <;> linarith
  have hdiffB : |(B u : ℝ)/(N : ℝ)^2 - (B v : ℝ)/(N : ℝ)^2| ≤ ε/4 + 2/N := by
    rw [← sub_div, abs_div, abs_of_pos hNsquare, div_le_iff₀ hNsquare, abs_le]
    have hcap : (D.card : ℝ) ≤ ε/8 * N + 1 := hDcast.trans herrors
    have he := mul_le_mul_of_nonneg_left hcap hNpos.le
    have hscale : (ε/4 + 2/N) * (N : ℝ)^2 = ε/4 * (N : ℝ)^2 + 2*N := by field_simp
    rw [hscale]
    constructor <;> nlinarith only [he, hBuv, hBvu]
  change dist ((A v : ℝ)/N - (B v : ℝ)/(N : ℝ)^2) 0 < ε/4 at hsmall
  rw [Real.dist_eq, sub_zero] at hsmall hboundary
  rw [abs_of_pos (by positivity)] at hboundary
  change dist ((A u : ℝ)/N - (B u : ℝ)/(N : ℝ)^2) 0 < ε
  rw [Real.dist_eq, sub_zero]
  have hsum : (A u : ℝ)/N - (B u : ℝ)/(N : ℝ)^2 =
      ((A u : ℝ)/N - (A v : ℝ)/N) + ((A v : ℝ)/N - (B v : ℝ)/(N : ℝ)^2) -
      ((B u : ℝ)/(N : ℝ)^2 - (B v : ℝ)/(N : ℝ)^2) := by ring
  rw [hsum]
  have triangle := abs_add_le ((A u : ℝ)/N - (A v : ℝ)/N) ((A v : ℝ)/N - (B v : ℝ)/(N : ℝ)^2)
  have triangle' := abs_add_le
    (((A u : ℝ)/N - (A v : ℝ)/N) + ((A v : ℝ)/N - (B v : ℝ)/(N : ℝ)^2))
    (-((B u : ℝ)/(N : ℝ)^2 - (B v : ℝ)/(N : ℝ)^2))
  rw [abs_neg, ← sub_eq_add_neg] at triangle'
  linarith only [triangle, triangle', hdiffA, hdiffB, hsmall, hboundary]


theorem pair_count (I : Finset ℕ) (f : ℕ → ℕ) :
    2 * ((I ×ˢ I).filter (fun nm => f nm.1 < f nm.2)).card +
      ((I ×ˢ I).filter (fun nm => f nm.1 = f nm.2)).card = I.card^2 := by
  let S := I ×ˢ I
  let L : ℕ × ℕ → Prop := fun nm => f nm.1 < f nm.2
  let E : ℕ × ℕ → Prop := fun nm => f nm.1 = f nm.2
  let G : ℕ × ℕ → Prop := fun nm => f nm.2 < f nm.1
  have same : (S.filter L).card = (S.filter G).card := by
    apply Finset.card_bij (fun nm _ => nm.swap)
    · intro nm h
      rcases nm with ⟨a,b⟩
      simp only [S, Finset.mem_filter, L, G, Prod.swap_prod_mk] at h ⊢
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp h.1
      exact ⟨Finset.mem_product.mpr ⟨hb, ha⟩, h.2⟩
    · intro a _ b _ hab
      simpa using congrArg Prod.swap hab
    · intro nm h
      refine ⟨nm.swap, ?_, by simp⟩
      rcases nm with ⟨a,b⟩
      simp only [S, Finset.mem_filter, L, G, Prod.swap_prod_mk] at h ⊢
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp h.1
      exact ⟨Finset.mem_product.mpr ⟨hb, ha⟩, h.2⟩
  have all := Finset.card_filter_add_card_filter_not (s := S) L
  have rest := Finset.card_filter_add_card_filter_not (s := S.filter (fun nm => ¬ L nm)) E
  rw [Finset.filter_filter, Finset.filter_filter] at rest
  have eqE : S.filter (fun nm => ¬ L nm ∧ E nm) = S.filter E := by
    apply Finset.filter_congr
    intro nm _
    change (¬ f nm.1 < f nm.2 ∧ f nm.1 = f nm.2) ↔ f nm.1 = f nm.2
    omega
  have eqG : S.filter (fun nm => ¬ L nm ∧ ¬ E nm) = S.filter G := by
    apply Finset.filter_congr
    intro nm _
    change (¬ f nm.1 < f nm.2 ∧ ¬ f nm.1 = f nm.2) ↔ f nm.2 < f nm.1
    omega
  rw [eqE, eqG] at rest
  have cardS : S.card = I.card^2 := by simp [S, pow_two]
  change 2 * (S.filter L).card + (S.filter E).card = I.card^2
  omega

theorem ordering_bounds (I : Finset ℕ) (s f : ℕ → ℕ) (hf : Monotone f) :
    (I.filter (fun n => f (s n) < f (s (n+1)))).card ≤
      (I.filter (fun n => s n < s (n+1))).card ∧
    (I.filter (fun n => s n < s (n+1))).card ≤
      (I.filter (fun n => f (s n) < f (s (n+1)))).card +
        (I.filter (fun n => f (s n) = f (s (n+1)))).card := by
  refine ⟨Finset.card_le_card ?_, ?_⟩
  · intro n hn
    obtain ⟨hi, hlt⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hi, lt_of_not_ge (fun h => (not_le_of_gt hlt) (hf h))⟩
  · apply le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro n hn
    obtain ⟨hi, hlt⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_union.mpr ((hf hlt.le).lt_or_eq.imp
      (fun h => Finset.mem_filter.mpr ⟨hi, h⟩) (fun h => Finset.mem_filter.mpr ⟨hi, h⟩))

/-- gpt's final step: independence of the logarithmic labels at `n`, `n+1` plus a small collision
probability for independent samples gives density one half. -/
theorem half_of_labels (s : ℕ → ℕ)
    (h1 : ∀ (K : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P], Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun n =>
        P (Nat.log (N+2) (s n ^ K)) (Nat.log (N+2) (s (n+1) ^ K)))).card : ℝ) / N -
      ((((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun nm =>
        P (Nat.log (N+2) (s nm.1 ^ K)) (Nat.log (N+2) (s nm.2 ^ K)))).card : ℝ) / (N:ℝ)^2)
      atTop (𝓝 0))
    (h2 : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ᶠ N : ℕ in atTop,
      ((((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun nm =>
        Nat.log (N+2) (s nm.1 ^ K) = Nat.log (N+2) (s nm.2 ^ K))).card : ℝ) / (N:ℝ)^2 < ε) :
    Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter
      (fun n => s n < s (n+1))).card : ℝ) / N) atTop (𝓝 (1/2)) := by
  let f := fun K N n : ℕ => Nat.log (N + 2) (n ^ K)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K, hcollision⟩ := h2 (ε/4) (by positivity)
  have hless := Metric.tendsto_nhds.mp (h1 K (fun a b => a < b)) (ε/4) (by positivity)
  have htie := Metric.tendsto_nhds.mp (h1 K (fun a b => a = b)) (ε/4) (by positivity)
  filter_upwards [hcollision, hless, htie, eventually_ge_atTop (1 : ℕ)] with N hcollision hless htie hN
  let I := Finset.Icc 1 N
  let label := fun n => f K N (s n)
  let U : ℝ := ((I.filter (fun n => label n < label (n+1))).card : ℝ) / N
  let T : ℝ := ((I.filter (fun n => label n = label (n+1))).card : ℝ) / N
  let A : ℝ := (((I ×ˢ I).filter (fun nm => label nm.1 < label nm.2)).card : ℝ) / (N : ℝ)^2
  let B : ℝ := (((I ×ˢ I).filter (fun nm => label nm.1 = label nm.2)).card : ℝ) / (N : ℝ)^2
  let S : ℝ := ((I.filter (fun n => s n < s (n+1))).card : ℝ) / N
  change B < ε/4 at hcollision
  change dist (U - A) 0 < ε/4 at hless
  change dist (T - B) 0 < ε/4 at htie
  rw [Real.dist_eq, sub_zero, abs_lt] at hless htie
  have hBp : 0 ≤ B := by dsimp [B]; positivity
  have h1N : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hAB : 2*A+B = 1 := by
    have hc := pair_count I label
    have hcard : I.card = N := by simp [I, Nat.card_Icc]
    rw [hcard] at hc
    have hc' : (2 : ℝ) * ((I ×ˢ I).filter (fun nm => label nm.1 < label nm.2)).card +
        ((I ×ˢ I).filter (fun nm => label nm.1 = label nm.2)).card = (N : ℝ)^2 := by
      exact_mod_cast hc
    dsimp [A, B]
    field_simp
    exact hc'
  have hb : U ≤ S ∧ S ≤ U + T := by
    have hf : Monotone (f K N) := fun _ _ hle => Nat.log_mono_right (Nat.pow_le_pow_left hle K)
    obtain ⟨lo, hi⟩ := ordering_bounds I s (f K N) hf
    refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast lo) (by positivity), ?_⟩
    dsimp [S, U, T, label]
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hi) (by positivity)
  change dist S (1/2) < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hb.1, hb.2, hless.1, hless.2, htie.2]
theorem log_label_window {N K m k : ℕ} {η : ℝ}
    (hN : 2 ≤ N) (hK : 0 < K) (hm : 0 < m) (hηK : (2 : ℝ) < K * η)
    (hk : Nat.log (N + 2) (m^K) = k) :
    |Real.log (m : ℝ) / Real.log (N : ℝ) -
      (k : ℝ) * Real.log (↑(N + 2 : ℕ)) / ((K : ℝ) * Real.log (N : ℝ))| < η := by
  have hNreal : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hKreal : (0 : ℝ) < K := by exact_mod_cast hK
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hden := mul_pos hKreal hlogN
  have hloNat := Nat.pow_log_le_self (N + 2) (pow_ne_zero K hm.ne')
  have hhiNat := Nat.lt_pow_succ_log_self (show 1 < N + 2 by omega) (m^K)
  rw [hk] at hloNat hhiNat
  have hlo : (↑(N + 2 : ℕ) : ℝ)^k ≤ (m : ℝ)^K := by exact_mod_cast hloNat
  have hhi : (m : ℝ)^K < (↑(N + 2 : ℕ) : ℝ)^(k+1) := by exact_mod_cast hhiNat
  have hL := Real.log_le_log (by positivity) hlo
  have hU := Real.log_lt_log (by positivity) hhi
  simp only [Real.log_pow] at hL hU
  rw [show (↑(k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by simp] at hU
  have hbase : (↑(N + 2 : ℕ) : ℝ) ≤ (N : ℝ)^2 := by
    push_cast
    nlinarith [sq_nonneg ((N : ℝ) - 2)]
  have hlogbase := Real.log_le_log (by positivity) hbase
  rw [Real.log_pow] at hlogbase
  have hscale : Real.log (m : ℝ) / Real.log (N : ℝ) =
      (K : ℝ) * Real.log (m : ℝ) / ((K : ℝ) * Real.log (N : ℝ)) := by
    field_simp [hKreal.ne']
  rw [hscale, ← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hL) hden.le),
    div_lt_iff₀ hden]
  calc
    _ < Real.log (↑(N + 2 : ℕ)) := by nlinarith only [hU]
    _ ≤ 2 * Real.log (N : ℝ) := by simpa only [Nat.cast_ofNat] using hlogbase
    _ < η * ((K : ℝ) * Real.log (N : ℝ)) := by
      simpa only [mul_assoc, mul_comm, mul_left_comm] using
        mul_lt_mul_of_pos_right hηK hlogN


/-- gpt: no concentration of `log s / log N` gives few label collisions for independent samples. -/
theorem collision_small (h : H3) : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ᶠ N : ℕ in atTop,
    ((((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun nm =>
      Nat.log (N+2) (Nat.findGreatest (fun d => d ∣ nm.1) nm.1.sqrt ^ K) =
        Nat.log (N+2) (Nat.findGreatest (fun d => d ∣ nm.2) nm.2.sqrt ^ K))).card : ℝ) /
      (N:ℝ)^2 < ε := by
  classical
  intro ε hε
  obtain ⟨η, hη, hwindow⟩ := h (ε/2) (by positivity)
  obtain ⟨K, hK⟩ := exists_nat_gt ((2 : ℝ) / η)
  have hηK : (2 : ℝ) < K * η := (div_lt_iff₀ hη).mp hK
  have hKpos : 0 < K := by
    by_contra! hKzero
    have : K = 0 := by omega
    norm_num [this] at hηK
  refine ⟨K, ?_⟩
  filter_upwards [hwindow, eventually_ge_atTop (2 : ℕ)] with N hwindow hN
  let s := fun n : ℕ => Nat.findGreatest (fun d => d ∣ n) n.sqrt
  let I := Finset.Icc 1 N
  let label := fun n => Nat.log (N+2) (s n ^ K)
  let C := fun n => I.filter (fun m => label n = label m)
  have hbound (n : ℕ) : ((C n).card : ℝ) ≤ (ε/2) * N := by
    let t := (label n : ℝ) * Real.log (↑(N + 2 : ℕ)) / ((K : ℝ) * Real.log (N : ℝ))
    apply le_trans _ (hwindow t)
    gcongr
    intro m hm
    obtain ⟨hmI, hmlabel⟩ := Finset.mem_filter.mp hm
    refine Finset.mem_filter.mpr ⟨hmI, ?_⟩
    have hms : 0 < s m := Nat.le_findGreatest (Nat.le_sqrt.mpr (by
      simpa using (Finset.mem_Icc.mp hmI).1)) (one_dvd m)
    exact log_label_window hN hKpos hms hηK hmlabel.symm
  have hsum : ((I ×ˢ I).filter (fun nm => label nm.1 = label nm.2)).card =
      ∑ n ∈ I, (C n).card := by
    simp only [C, Finset.card_filter]
    exact Finset.sum_product _ _ _
  have hcard : I.card = N := by simp [I, Nat.card_Icc]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  change (((I ×ˢ I).filter (fun nm => label nm.1 = label nm.2)).card : ℝ) /
    (N : ℝ)^2 < ε
  rw [hsum, Nat.cast_sum]
  apply (div_lt_iff₀ (pow_pos hNpos 2)).mpr
  calc
    ∑ n ∈ I, ((C n).card : ℝ) ≤ ∑ _n ∈ I, (ε/2) * N := Finset.sum_le_sum (fun n _ => hbound n)
    _ = (ε/2) * (N : ℝ)^2 := by simp [hcard]; ring
    _ < ε * (N : ℝ)^2 := mul_lt_mul_of_pos_right (by linarith) (pow_pos hNpos 2)

/-- The transfer: the bin law and the two one-site facts give independence of the logarithmic
labels at `n` and `n+1`. -/
theorem label_independence (h1 : H1) (h2 : H2) (h3 : H3) :
    ∀ (K : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P], Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun n =>
        P (Nat.log (N+2) (Nat.findGreatest (fun d => d ∣ n) n.sqrt ^ K))
          (Nat.log (N+2) (Nat.findGreatest (fun d => d ∣ (n+1)) (n+1).sqrt ^ K)))).card : ℝ) / N -
      ((((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun nm =>
        P (Nat.log (N+2) (Nat.findGreatest (fun d => d ∣ nm.1) nm.1.sqrt ^ K))
          (Nat.log (N+2) (Nat.findGreatest (fun d => d ∣ nm.2) nm.2.sqrt ^ K)))).card : ℝ) /
        (N:ℝ)^2) atTop (𝓝 0) := by
  intro K P _
  let f := fun N n : ℕ => Nat.log (N + 2) (Nat.findGreatest (fun d => d ∣ n) n.sqrt ^ K)
  apply independence_of_label_approximation f P
  intro δ hδ
  by_cases hK : K = 0
  · refine ⟨f, ?_, ?_⟩
    · have h := relation_independence (fun _ _ : ℕ => (0 : Fin 1))
        (fun a b => by
          have ha : a = 0 := Subsingleton.elim _ _
          have hb : b = 0 := Subsingleton.elim _ _
          subst a
          subst b
          simp only [true_and, Finset.filter_true, Nat.card_Icc, Nat.add_sub_cancel]
          apply Tendsto.congr' _ tendsto_const_nhds
          filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
          have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
          simp [hn]) (fun _ _ => P 0 0)
      simpa only [f, hK, pow_zero, Nat.log_one_right] using h
    · exact Eventually.of_forall (fun N => by simp [f, hK]; positivity)
  have hKpos : 0 < K := Nat.pos_of_ne_zero hK
  let ε₁ := δ / (2 * ((K : ℝ) + 1))
  obtain ⟨η, hη, hw⟩ := h3 ε₁ (by dsimp [ε₁]; positivity)
  let τ := min (η/2) (δ/2)
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  have hτη : 2*τ ≤ η := by linarith [min_le_left (η/2) (δ/2)]
  have hτδ : τ ≤ δ/2 := min_le_right _ _
  obtain ⟨J, hJ, g, hg⟩ := h2 τ hτ
  let v := fun (N m : ℕ) (k : Fin (J-1)) => Fin.ofNat (J+1) ((m.primeFactors.filter (fun p : ℕ =>
      (N:ℝ) ^ (((k:ℕ)+1:ℝ)/J) < p ∧ (p:ℝ) ≤ (N:ℝ) ^ (((k:ℕ)+2:ℝ)/J))).sum
        (fun p => m.factorization p))
  let rank := fun a => ⌊(K : ℝ) * g a⌋₊
  refine ⟨fun N m => rank (v N m), relation_independence v (h1 J hJ)
    (fun a b => P (rank a) (rank b)), ?_⟩
  have hagree := labels_agree K hKpos v g hτ hτη hg hw
  filter_upwards [hagree] with N hN
  apply hN.trans
  have hscale : ((K : ℝ) + 1) * ε₁ = δ/2 := by
    dsimp [ε₁]
    have hp : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    field_simp
  have hτN := mul_le_mul_of_nonneg_right hτδ (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  calc
    τ * (N : ℝ) + ((K : ℝ) + 1) * (ε₁ * N) + 1 = τ * N + (δ/2) * N + 1 := by
      rw [← mul_assoc, hscale]
    _ ≤ δ * N + 1 := by linarith

theorem main : H1 → H2 → H3 → OMA.R_oeis_a385812_R1.H1 := by
  intro h1 h2 h3
  exact half_of_labels (fun n => Nat.findGreatest (fun d => d ∣ n) n.sqrt)
    (label_independence h1 h2 h3) (collision_small h3)

end OMA.R_oeis_a385812_R1_H1_R1

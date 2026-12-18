import OMAReductions.R_Erdos1062_erdos_1062_parts_ii_R2

-- Step Erdos1062.erdos_1062.parts.ii.R2.H2: hypothesis H2 of reduction Erdos1062.erdos_1062.parts.ii.R2
-- Credit: @yofabrick

/-!
# Proof of Erdos1062.erdos_1062.parts.ii.R2.H2

For fixed `M = m + 5`, we decompose `(n / M, n]` into disjoint fibers indexed by `M`-rough
integers `y` (coprime to `M!`). Because any proper divisor ratio inside `(n / M, n]` is
strictly less than `M` and hence `M`-smooth, no divisibility relation crosses between fibers,
and the fiber at `y` depends only on `n / y`. Grouping small quotients `n / y ≤ T` yields
a convergent head via periodic coprime counting, while the tail `n / y > T` is uniformly
controlled by the convergent reciprocal sum over `M`-smooth integers.
-/

namespace Erdos1062R2H2

open Erdos1062 Filter
open scoped Classical Topology

/- Part 1: M-smooth and M-rough factorization -/

private def IsSmooth (M s : ℕ) : Prop :=
  s ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ s → p ≤ M

private def IsRough (M y : ℕ) : Prop :=
  y ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ y → M < p

private lemma isSmooth_one (M : ℕ) : IsSmooth M 1 :=
  ⟨by omega, fun p hp hd => absurd (Nat.dvd_one.mp hd) hp.ne_one⟩

private lemma isRough_one (M : ℕ) : IsRough M 1 :=
  ⟨by omega, fun p hp hd => absurd (Nat.dvd_one.mp hd) hp.ne_one⟩

private lemma isSmooth_mul {M a b : ℕ} (ha : IsSmooth M a) (hb : IsSmooth M b) :
    IsSmooth M (a * b) :=
  ⟨Nat.mul_ne_zero ha.1 hb.1, fun p hp hd =>
    (hp.dvd_mul.mp hd).elim (ha.2 p hp) (hb.2 p hp)⟩

private lemma isRough_mul {M a b : ℕ} (ha : IsRough M a) (hb : IsRough M b) :
    IsRough M (a * b) :=
  ⟨Nat.mul_ne_zero ha.1 hb.1, fun p hp hd =>
    (hp.dvd_mul.mp hd).elim (ha.2 p hp) (hb.2 p hp)⟩

private lemma isRough_iff_coprime_factorial {M y : ℕ} :
    IsRough M y ↔ y ≠ 0 ∧ Nat.Coprime y (Nat.factorial M) := by
  constructor
  · rintro ⟨hy0, hrough⟩
    refine ⟨hy0, Nat.coprime_of_dvd fun p hp hdy hdf => ?_⟩
    have h1 := hrough p hp hdy
    have h2 := hp.dvd_factorial.mp hdf
    omega
  · rintro ⟨hy0, hcop⟩
    refine ⟨hy0, fun p hp hdy => ?_⟩
    by_contra hle
    push Not at hle
    have hdf : p ∣ Nat.factorial M := hp.dvd_factorial.mpr hle
    have hd1 : p ∣ Nat.gcd y (Nat.factorial M) := Nat.dvd_gcd hdy hdf
    rw [hcop] at hd1
    exact hp.not_dvd_one hd1

private lemma isRough_coprime_isSmooth {M y s : ℕ} (hy : IsRough M y) (hs : IsSmooth M s) :
    Nat.Coprime y s :=
  Nat.coprime_of_dvd fun p hp hdy hds => by
    have h1 := hy.2 p hp hdy
    have h2 := hs.2 p hp hds
    omega

private lemma smoothRough_exists (M : ℕ) :
    ∀ x : ℕ, 0 < x → ∃ y s : ℕ, IsRough M y ∧ IsSmooth M s ∧ x = y * s := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    by_cases hx1 : x = 1
    · subst hx1
      exact ⟨1, 1, isRough_one M, isSmooth_one M, rfl⟩
    · have hxgt : 1 < x := by omega
      set p := x.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpd : p ∣ x := Nat.minFac_dvd x
      have hdiv_pos : 0 < x / p := Nat.div_pos (Nat.le_of_dvd hx hpd) hp.pos
      have hdiv_lt : x / p < x := Nat.div_lt_self hx hp.one_lt
      obtain ⟨y, s, hy, hs, hxs⟩ := ih (x / p) hdiv_lt hdiv_pos
      have hxp : x = p * (x / p) := (Nat.mul_div_cancel' hpd).symm
      by_cases hpm : p ≤ M
      · refine ⟨y, p * s, hy, isSmooth_mul ⟨hp.ne_zero, fun q hq hqp => ?_⟩ hs, ?_⟩
        · have hqp' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
          omega
        · rw [hxp, hxs]; ring
      · refine ⟨p * y, s, isRough_mul ⟨hp.ne_zero, fun q hq hqp => ?_⟩ hy, hs, ?_⟩
        · have hqp' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
          omega
        · rw [hxp, hxs]; ring

private lemma smoothRough_unique {M y₁ s₁ y₂ s₂ : ℕ}
    (hy₁ : IsRough M y₁) (hs₁ : IsSmooth M s₁)
    (hy₂ : IsRough M y₂) (hs₂ : IsSmooth M s₂)
    (heq : y₁ * s₁ = y₂ * s₂) : y₁ = y₂ ∧ s₁ = s₂ := by
  have hc1 : Nat.Coprime y₁ s₂ := isRough_coprime_isSmooth hy₁ hs₂
  have hc2 : Nat.Coprime y₂ s₁ := isRough_coprime_isSmooth hy₂ hs₁
  have hd1 : y₁ ∣ y₂ := hc1.dvd_of_dvd_mul_right ⟨s₁, by rw [← heq]⟩
  have hd2 : y₂ ∣ y₁ := hc2.dvd_of_dvd_mul_right ⟨s₂, by rw [heq]⟩
  have hy : y₁ = y₂ := Nat.dvd_antisymm hd1 hd2
  have hs : s₁ = s₂ := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hy₁.1) (by rw [← hy] at heq; exact heq)
  exact ⟨hy, hs⟩

private noncomputable def roughPart (M x : ℕ) : ℕ :=
  if h : 0 < x then Classical.choose (smoothRough_exists M x h) else 0

private noncomputable def smoothPart (M x : ℕ) : ℕ :=
  if h : 0 < x then Classical.choose (Classical.choose_spec (smoothRough_exists M x h)) else 0

private lemma roughPart_spec {M x : ℕ} (hx : 0 < x) :
    IsRough M (roughPart M x) ∧ IsSmooth M (smoothPart M x) ∧
      x = roughPart M x * smoothPart M x := by
  unfold roughPart smoothPart
  rw [dif_pos hx, dif_pos hx]
  exact Classical.choose_spec (Classical.choose_spec (smoothRough_exists M x hx))

private lemma roughPart_mul_eq {M y s : ℕ} (hy : IsRough M y) (hs : IsSmooth M s) :
    roughPart M (y * s) = y ∧ smoothPart M (y * s) = s := by
  have hpos : 0 < y * s := Nat.mul_pos (Nat.pos_of_ne_zero hy.1) (Nat.pos_of_ne_zero hs.1)
  have hsp := roughPart_spec (M := M) hpos
  exact smoothRough_unique hsp.1 hsp.2.1 hy hs hsp.2.2.symm

/- Part 2: Exact ForkFree decomposition on (n / M, n] -/

private lemma dvd_same_rough {M n a b : ℕ} (hM : 0 < M)
    (ha : a ∈ Set.Ioc (n / M) n) (hb : b ∈ Set.Ioc (n / M) n) (hd : a ∣ b) :
    roughPart M a = roughPart M b ∧ smoothPart M a ∣ smoothPart M b := by
  have ha0 : 0 < a := lt_of_le_of_lt (Nat.zero_le _) ha.1
  have hb0 : 0 < b := lt_of_le_of_lt (Nat.zero_le _) hb.1
  obtain ⟨d, rfl⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_mul_pos_left hb0
  have hna : n < M * a := by
    have h1 := (Nat.div_lt_iff_lt_mul hM).mp ha.1
    linarith
  have hdM : d < M := by
    have h1 : a * d < a * M := by linarith [hb.2]
    exact Nat.lt_of_mul_lt_mul_left h1
  have hsd : IsSmooth M d := ⟨hd0.ne', fun p hp hpd => le_trans (Nat.le_of_dvd hd0 hpd) hdM.le⟩
  have hspa := roughPart_spec (M := M) ha0
  have hspb := roughPart_spec (M := M) hb0
  have heq : roughPart M a * (smoothPart M a * d) = roughPart M (a * d) * smoothPart M (a * d) := by
    calc roughPart M a * (smoothPart M a * d)
        = (roughPart M a * smoothPart M a) * d := by ring
      _ = a * d := by rw [← hspa.2.2]
      _ = roughPart M (a * d) * smoothPart M (a * d) := hspb.2.2
  obtain ⟨hr, hs⟩ := smoothRough_unique hspa.1 (isSmooth_mul hspa.2.1 hsd) hspb.1 hspb.2.1 heq
  exact ⟨hr, ⟨d, hs.symm⟩⟩

private lemma mem_Ioc_div_iff {M n y s : ℕ} (hM : 0 < M) (hy : 0 < y) :
    y * s ∈ Set.Ioc (n / M) n ↔ n / y < M * s ∧ s ≤ n / y := by
  simp only [Set.mem_Ioc]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : n < (M * s) * y := by
      have := (Nat.div_lt_iff_lt_mul hM).mp h1
      linarith
    exact ⟨(Nat.div_lt_iff_lt_mul hy).mpr h1', (Nat.le_div_iff_mul_le hy).mpr (by linarith)⟩
  · rintro ⟨h1, h2⟩
    have h1' : n < y * s * M := by
      have := (Nat.div_lt_iff_lt_mul hy).mp h1
      linarith
    have h2' : y * s ≤ n := by
      have := (Nat.le_div_iff_mul_le hy).mp h2
      linarith
    exact ⟨(Nat.div_lt_iff_lt_mul hM).mpr h1', h2'⟩

private def fiberSet (M q : ℕ) : Set ℕ :=
  { s : ℕ | IsSmooth M s ∧ q < M * s ∧ s ≤ q }

private noncomputable def gVal (M q : ℕ) : ℕ :=
  Nat.findGreatest (fun k => ∃ B ⊆ fiberSet M q, ForkFree B ∧ B.ncard = k) q

private noncomputable def FVal (M n : ℕ) : ℕ :=
  Nat.findGreatest (fun k => ∃ A ⊆ Set.Ioc (n / M) n, ForkFree A ∧ A.ncard = k) n

private lemma forkFree_empty : ForkFree (∅ : Set ℕ) :=
  fun _ h => absurd h (Set.notMem_empty _)

private lemma gVal_spec (M q : ℕ) :
    ∃ B ⊆ fiberSet M q, ForkFree B ∧ B.ncard = gVal M q := by
  unfold gVal
  have h0 : ∃ B ⊆ fiberSet M q, ForkFree B ∧ B.ncard = 0 :=
    ⟨∅, Set.empty_subset _, forkFree_empty, Set.ncard_empty ℕ⟩
  exact Nat.findGreatest_spec (P := fun k => ∃ B ⊆ fiberSet M q, ForkFree B ∧ B.ncard = k)
    (Nat.zero_le q) h0

private lemma FVal_spec (M n : ℕ) :
    ∃ A ⊆ Set.Ioc (n / M) n, ForkFree A ∧ A.ncard = FVal M n := by
  unfold FVal
  have h0 : ∃ A ⊆ Set.Ioc (n / M) n, ForkFree A ∧ A.ncard = 0 :=
    ⟨∅, Set.empty_subset _, forkFree_empty, Set.ncard_empty ℕ⟩
  exact Nat.findGreatest_spec (P := fun k => ∃ A ⊆ Set.Ioc (n / M) n, ForkFree A ∧ A.ncard = k)
    (Nat.zero_le n) h0

private lemma gVal_le_card_fiber (M q : ℕ) :
    gVal M q ≤ ((Finset.Icc 1 q).filter (fun s => IsSmooth M s ∧ q < M * s)).card := by
  obtain ⟨B, hBsub, _, hBcard⟩ := gVal_spec M q
  have hsub : B ⊆ (((Finset.Icc 1 q).filter (fun s => IsSmooth M s ∧ q < M * s) : Finset ℕ) : Set ℕ) := by
    intro s hs
    have hf := hBsub hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.pos_of_ne_zero hf.1.1, hf.2.2⟩, hf.1, hf.2.1⟩
  rw [← hBcard]
  calc B.ncard ≤ (((Finset.Icc 1 q).filter (fun s => IsSmooth M s ∧ q < M * s) : Finset ℕ) : Set ℕ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = ((Finset.Icc 1 q).filter (fun s => IsSmooth M s ∧ q < M * s)).card := Set.ncard_coe_finset _

private noncomputable def roughFinset (M n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun y => Nat.Coprime y (Nat.factorial M))

private lemma forkFree_preimage_mul {y : ℕ} (hy : 0 < y) {A : Set ℕ} (hA : ForkFree A)
    {B : Set ℕ} (hB : ∀ s ∈ B, y * s ∈ A) : ForkFree B := by
  intro a ha b₁ hb₁ b₂ hb₂
  have hya : y * a ∈ A := hB a ha
  have hyb₁ : y * b₁ ∈ A \ {y * a} ∧ y * a ∣ y * b₁ := by
    refine ⟨⟨hB b₁ hb₁.1.1, ?_⟩, Nat.mul_dvd_mul_left y hb₁.2⟩
    intro heq
    exact hb₁.1.2 (Nat.eq_of_mul_eq_mul_left hy heq)
  have hyb₂ : y * b₂ ∈ A \ {y * a} ∧ y * a ∣ y * b₂ := by
    refine ⟨⟨hB b₂ hb₂.1.1, ?_⟩, Nat.mul_dvd_mul_left y hb₂.2⟩
    intro heq
    exact hb₂.1.2 (Nat.eq_of_mul_eq_mul_left hy heq)
  have heq : y * b₁ = y * b₂ := hA (y * a) hya hyb₁ hyb₂
  exact Nat.eq_of_mul_eq_mul_left hy heq

private lemma FVal_eq_sum_gVal {M : ℕ} (hM : 0 < M) (n : ℕ) :
    FVal M n = ∑ y ∈ roughFinset M n, gVal M (n / y) := by
  apply le_antisymm
  · -- Upper bound: partition a maximal ForkFree set A by roughPart M
    obtain ⟨A, hAsub, hAfree, hAcard⟩ := FVal_spec M n
    have hAfin : A.Finite := (Set.finite_Ioc (n / M) n).subset hAsub
    let Af : Finset ℕ := hAfin.toFinset
    have hAf_card : Af.card = FVal M n := by
      rw [← hAcard, Set.ncard_eq_toFinset_card A hAfin]
    rw [← hAf_card]
    have hmaps : ∀ a ∈ Af, roughPart M a ∈ roughFinset M n := by
      intro a ha
      have haA : a ∈ A := hAfin.mem_toFinset.mp ha
      have haIoc := hAsub haA
      have ha0 : 0 < a := lt_of_le_of_lt (Nat.zero_le _) haIoc.1
      have hsp := roughPart_spec (M := M) ha0
      have hr0 : 0 < roughPart M a := Nat.pos_of_ne_zero hsp.1.1
      have hs0 : 0 < smoothPart M a := Nat.pos_of_ne_zero hsp.2.1.1
      have hr_le : roughPart M a ≤ n := by
        calc roughPart M a = roughPart M a * 1 := (mul_one _).symm
          _ ≤ roughPart M a * smoothPart M a := Nat.mul_le_mul_left _ hs0
          _ = a := hsp.2.2.symm
          _ ≤ n := haIoc.2
      simp only [roughFinset, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hr0, hr_le⟩, (isRough_iff_coprime_factorial.mp hsp.1).2⟩
    have hpart : Af.card = ∑ y ∈ roughFinset M n, (Af.filter (fun a => roughPart M a = y)).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
      congr 1; ext y; simp only [Finset.sum_const, smul_eq_mul, mul_one]
    rw [hpart]
    apply Finset.sum_le_sum
    intro y hy
    have hy_mem := hy
    simp only [roughFinset, Finset.mem_filter, Finset.mem_Icc] at hy_mem
    have hy0 : 0 < y := hy_mem.1.1
    have hy_rough : IsRough M y := isRough_iff_coprime_factorial.mpr ⟨hy0.ne', hy_mem.2⟩
    let Ay : Finset ℕ := Af.filter (fun a => roughPart M a = y)
    let By : Finset ℕ := Ay.image (smoothPart M)
    have hinj : Set.InjOn (smoothPart M) (Ay : Set ℕ) := by
      intro a₁ ha₁ a₂ ha₂ hseq
      simp only [Finset.mem_coe, Ay, Finset.mem_filter] at ha₁ ha₂
      have ha₁0 : 0 < a₁ := lt_of_le_of_lt (Nat.zero_le _) (hAsub (hAfin.mem_toFinset.mp ha₁.1)).1
      have ha₂0 : 0 < a₂ := lt_of_le_of_lt (Nat.zero_le _) (hAsub (hAfin.mem_toFinset.mp ha₂.1)).1
      have h1 := (roughPart_spec (M := M) ha₁0).2.2
      have h2 := (roughPart_spec (M := M) ha₂0).2.2
      rw [h1, h2, ha₁.2, ha₂.2, hseq]
    have hcard_eq : Ay.card = By.card := (Finset.card_image_of_injOn hinj).symm
    rw [hcard_eq]
    have hBy_sub : (By : Set ℕ) ⊆ fiberSet M (n / y) := by
      intro s hs
      simp only [Finset.mem_coe, By, Finset.mem_image, Ay, Finset.mem_filter] at hs
      obtain ⟨a, ⟨haAf, hra⟩, rfl⟩ := hs
      have haIoc := hAsub (hAfin.mem_toFinset.mp haAf)
      have ha0 : 0 < a := lt_of_le_of_lt (Nat.zero_le _) haIoc.1
      have hsp := roughPart_spec (M := M) ha0
      have hys : y * smoothPart M a ∈ Set.Ioc (n / M) n := by
        rw [← hra, ← hsp.2.2]; exact haIoc
      have hiff := (mem_Ioc_div_iff hM hy0).mp hys
      exact ⟨hsp.2.1, hiff.1, hiff.2⟩
    have hBy_mul : ∀ s ∈ (By : Set ℕ), y * s ∈ A := by
      intro s hs
      simp only [Finset.mem_coe, By, Finset.mem_image, Ay, Finset.mem_filter] at hs
      obtain ⟨a, ⟨haAf, hra⟩, rfl⟩ := hs
      have haA := hAfin.mem_toFinset.mp haAf
      have ha0 : 0 < a := lt_of_le_of_lt (Nat.zero_le _) (hAsub haA).1
      have hsp := roughPart_spec (M := M) ha0
      rw [← hra, ← hsp.2.2]
      exact haA
    have hBy_free : ForkFree (By : Set ℕ) := forkFree_preimage_mul hy0 hAfree hBy_mul
    have hBy_le : By.card ≤ n / y := by
      have hsub : By ⊆ Finset.Icc 1 (n / y) := by
        intro s hs
        have hf := hBy_sub (Finset.mem_coe.mpr hs)
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hf.1.1, hf.2.2⟩
      calc By.card ≤ (Finset.Icc 1 (n / y)).card := Finset.card_le_card hsub
        _ = n / y := by simp
    exact Nat.le_findGreatest hBy_le ⟨(By : Set ℕ), hBy_sub, hBy_free, Set.ncard_coe_finset By⟩
  · -- Lower bound: combine maximal ForkFree sets B_y across y ∈ roughFinset M n
    choose B hBsub hBfree hBcard using fun y : ℕ => gVal_spec M (n / y)
    have hBfin : ∀ y, (B y).Finite := fun y =>
      (Set.finite_Icc 1 (n / y)).subset fun s hs =>
        ⟨Nat.pos_of_ne_zero (hBsub y hs).1.1, (hBsub y hs).2.2⟩
    let Bf : ℕ → Finset ℕ := fun y => (hBfin y).toFinset
    let piece : ℕ → Finset ℕ := fun y => (Bf y).image (fun s => y * s)
    let Af : Finset ℕ := (roughFinset M n).biUnion piece
    have hpiece_card : ∀ y ∈ roughFinset M n, (piece y).card = gVal M (n / y) := by
      intro y hy
      simp only [roughFinset, Finset.mem_filter, Finset.mem_Icc] at hy
      have hy0 : 0 < y := hy.1.1
      rw [Finset.card_image_of_injective _ (mul_right_injective₀ hy0.ne')]
      rw [← hBcard y, Set.ncard_eq_toFinset_card (B y) (hBfin y)]
    have hdisj : Set.PairwiseDisjoint (roughFinset M n : Set ℕ) piece := by
      intro y₁ hy₁ y₂ hy₂ hne
      change Disjoint (piece y₁) (piece y₂)
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_coe, roughFinset, Finset.mem_filter, Finset.mem_Icc] at hy₁ hy₂
      have hr₁ : IsRough M y₁ := isRough_iff_coprime_factorial.mpr ⟨by omega, hy₁.2⟩
      have hr₂ : IsRough M y₂ := isRough_iff_coprime_factorial.mpr ⟨by omega, hy₂.2⟩
      simp only [piece, Finset.mem_image] at hx₁ hx₂
      obtain ⟨s₁, hs₁, rfl⟩ := hx₁
      obtain ⟨s₂, hs₂, heq⟩ := hx₂
      have hsm₁ : IsSmooth M s₁ := (hBsub y₁ ((hBfin y₁).mem_toFinset.mp hs₁)).1
      have hsm₂ : IsSmooth M s₂ := (hBsub y₂ ((hBfin y₂).mem_toFinset.mp hs₂)).1
      exact hne (smoothRough_unique hr₁ hsm₁ hr₂ hsm₂ heq.symm).1
    have hAf_card : Af.card = ∑ y ∈ roughFinset M n, gVal M (n / y) := by
      rw [Finset.card_biUnion hdisj]
      exact Finset.sum_congr rfl hpiece_card
    have hAf_sub : (Af : Set ℕ) ⊆ Set.Ioc (n / M) n := by
      intro x hx
      simp only [Finset.mem_coe, Af, Finset.mem_biUnion, piece, Finset.mem_image] at hx
      obtain ⟨y, hy, s, hs, rfl⟩ := hx
      simp only [roughFinset, Finset.mem_filter, Finset.mem_Icc] at hy
      have hf := hBsub y ((hBfin y).mem_toFinset.mp hs)
      exact (mem_Ioc_div_iff hM hy.1.1).mpr ⟨hf.2.1, hf.2.2⟩
    have hAf_free : ForkFree (Af : Set ℕ) := by
      intro a ha b₁ hb₁ b₂ hb₂
      have haIoc := hAf_sub ha
      have hb₁Ioc := hAf_sub hb₁.1.1
      have hb₂Ioc := hAf_sub hb₂.1.1
      obtain ⟨hra1, hsa1⟩ := dvd_same_rough hM haIoc hb₁Ioc hb₁.2
      obtain ⟨hra2, hsa2⟩ := dvd_same_rough hM haIoc hb₂Ioc hb₂.2
      simp only [Finset.mem_coe, Af, Finset.mem_biUnion, piece, Finset.mem_image] at ha
      obtain ⟨y, hy, sa, hsa, rfl⟩ := ha
      have hy_mem := hy
      simp only [roughFinset, Finset.mem_filter, Finset.mem_Icc] at hy_mem
      have hy_rough : IsRough M y := isRough_iff_coprime_factorial.mpr ⟨by omega, hy_mem.2⟩
      have hsaB : sa ∈ B y := (hBfin y).mem_toFinset.mp hsa
      have hsa_sm : IsSmooth M sa := (hBsub y hsaB).1
      have hpart_a := roughPart_mul_eq hy_rough hsa_sm
      have hmem_piece : ∀ x ∈ (Af : Set ℕ), roughPart M x = y → smoothPart M x ∈ B y ∧ x = y * smoothPart M x := by
        intro x hx hrx
        simp only [Finset.mem_coe, Af, Finset.mem_biUnion, piece, Finset.mem_image] at hx
        obtain ⟨y', hy', sx, hsx, rfl⟩ := hx
        simp only [roughFinset, Finset.mem_filter, Finset.mem_Icc] at hy'
        have hy'_rough : IsRough M y' := isRough_iff_coprime_factorial.mpr ⟨by omega, hy'.2⟩
        have hsxB : sx ∈ B y' := (hBfin y').mem_toFinset.mp hsx
        have hsx_sm : IsSmooth M sx := (hBsub y' hsxB).1
        have hpx := roughPart_mul_eq hy'_rough hsx_sm
        have hyy' : y' = y := by rw [← hpx.1, hrx]
        subst hyy'
        rw [hpx.2]
        exact ⟨hsxB, rfl⟩
      obtain ⟨hsb₁B, hb₁_eq⟩ := hmem_piece b₁ hb₁.1.1 (by rw [← hra1, hpart_a.1])
      obtain ⟨hsb₂B, hb₂_eq⟩ := hmem_piece b₂ hb₂.1.1 (by rw [← hra2, hpart_a.1])
      rw [hpart_a.2] at hsa1 hsa2
      have hsb₁_ne : smoothPart M b₁ ≠ sa := by
        intro heq; apply hb₁.1.2; rw [hb₁_eq, heq]; rfl
      have hsb₂_ne : smoothPart M b₂ ≠ sa := by
        intro heq; apply hb₂.1.2; rw [hb₂_eq, heq]; rfl
      have hseq : smoothPart M b₁ = smoothPart M b₂ :=
        hBfree y sa hsaB ⟨⟨hsb₁B, hsb₁_ne⟩, hsa1⟩ ⟨⟨hsb₂B, hsb₂_ne⟩, hsa2⟩
      rw [hb₁_eq, hb₂_eq, hseq]
    have hAf_le : Af.card ≤ n := by
      have hsub : Af ⊆ Finset.Icc 1 n := by
        intro x hx
        have hIoc := hAf_sub (Finset.mem_coe.mpr hx)
        exact Finset.mem_Icc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) hIoc.1, hIoc.2⟩
      calc Af.card ≤ (Finset.Icc 1 n).card := Finset.card_le_card hsub
        _ = n := by simp
    rw [← hAf_card]
    exact Nat.le_findGreatest hAf_le ⟨(Af : Set ℕ), hAf_sub, hAf_free, Set.ncard_coe_finset Af⟩

/- Part 3: Convergence of reciprocal smooth sum and tail bound -/

private noncomputable def smoothSum (M N : ℕ) : ℝ :=
  ∑ s ∈ (Finset.Icc 1 N).filter (fun s => IsSmooth M s), (1 : ℝ) / (s : ℝ)

private lemma smoothSum_zero_le_one (N : ℕ) : smoothSum 0 N ≤ 1 := by
  unfold smoothSum
  have hsub : (Finset.Icc 1 N).filter (fun s => IsSmooth 0 s) ⊆ {1} := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_Icc] at hs
    simp only [Finset.mem_singleton]
    by_contra hne
    have hgt : 1 < s := by omega
    have hp := Nat.minFac_prime (by omega : s ≠ 1)
    have hle := hs.2.2 s.minFac hp (Nat.minFac_dvd s)
    have := hp.two_le
    omega
  calc ∑ s ∈ (Finset.Icc 1 N).filter (fun s => IsSmooth 0 s), (1 : ℝ) / (s : ℝ)
      ≤ ∑ s ∈ ({1} : Finset ℕ), (1 : ℝ) / (s : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = 1 := by simp

private lemma prime_pow_extract {p : ℕ} (hp : p.Prime) :
    ∀ s : ℕ, 0 < s → ∃ e r : ℕ, r ≠ 0 ∧ ¬ (p ∣ r) ∧ s = p ^ e * r := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro hs
    by_cases hd : p ∣ s
    · have hdiv_pos : 0 < s / p := Nat.div_pos (Nat.le_of_dvd hs hd) hp.pos
      have hdiv_lt : s / p < s := Nat.div_lt_self hs hp.one_lt
      obtain ⟨e, r, hr0, hnd, hsr⟩ := ih (s / p) hdiv_lt hdiv_pos
      refine ⟨e + 1, r, hr0, hnd, ?_⟩
      have hsp : s = p * (s / p) := (Nat.mul_div_cancel' hd).symm
      rw [hsp, hsr, pow_succ]; ring
    · exact ⟨0, s, hs.ne', hd, by simp⟩

private lemma smoothSum_le_prod (M N : ℕ) :
    smoothSum M N ≤ ∏ p ∈ (Finset.Icc 1 M).filter Nat.Prime, (1 : ℝ) / (1 - 1 / (p : ℝ)) := by
  induction M with
  | zero =>
    have hempty : (Finset.Icc 1 0).filter Nat.Prime = ∅ := by simp
    rw [hempty, Finset.prod_empty]
    exact smoothSum_zero_le_one N
  | succ M ih =>
    by_cases hp : (M + 1).Prime
    · set p := M + 1
      have hnotmem : p ∉ (Finset.Icc 1 M).filter Nat.Prime := by
        simp only [Finset.mem_filter, Finset.mem_Icc, p]; omega
      have hfilt : (Finset.Icc 1 p).filter Nat.Prime = insert p ((Finset.Icc 1 M).filter Nat.Prime) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, p]
        constructor
        · rintro ⟨⟨h1, h2⟩, hq⟩
          rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨h1, by omega⟩, hq⟩
        · rintro (rfl | ⟨⟨h1, h2⟩, hq⟩)
          · exact ⟨⟨hp.pos, le_rfl⟩, hp⟩
          · exact ⟨⟨h1, by omega⟩, hq⟩
      rw [hfilt, Finset.prod_insert hnotmem]
      -- Embed (Icc 1 N).filter (IsSmooth p) into image of (range (N + 1)) ×ˢ ((Icc 1 N).filter (IsSmooth M))
      let S_M := (Finset.Icc 1 N).filter (fun r => IsSmooth M r)
      let S_p := (Finset.Icc 1 N).filter (fun s => IsSmooth p s)
      let dom := (Finset.range (N + 1)) ×ˢ S_M
      have hsub : S_p ⊆ dom.image (fun x : ℕ × ℕ => p ^ x.1 * x.2) := by
        intro s hs
        simp only [S_p, Finset.mem_filter, Finset.mem_Icc] at hs
        obtain ⟨e, r, hr0, hnd, hsr⟩ := prime_pow_extract hp s hs.1.1
        have hr_sm : IsSmooth M r := by
          refine ⟨hr0, fun q hq hqr => ?_⟩
          have hqs : q ∣ s := by rw [hsr]; exact dvd_mul_of_dvd_right hqr _
          have hle : q ≤ p := hs.2.2 q hq hqs
          have hne : q ≠ p := fun heq => hnd (heq ▸ hqr)
          omega
        have hr_le : r ≤ N := by
          have : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
          calc r = 1 * r := (one_mul _).symm
            _ ≤ p ^ e * r := Nat.mul_le_mul_right r this
            _ = s := hsr.symm
            _ ≤ N := hs.1.2
        have he_le : e < N + 1 := by
          have h1 : e < 2 ^ e := Nat.lt_two_pow_self
          have h2 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
          have h3 : p ^ e ≤ p ^ e * r := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hr0)
          omega
        simp only [Finset.mem_image, dom, Finset.mem_product, Finset.mem_range, S_M,
          Finset.mem_filter, Finset.mem_Icc]
        exact ⟨(e, r), ⟨he_le, ⟨Nat.pos_of_ne_zero hr0, hr_le⟩, hr_sm⟩, hsr.symm⟩
      have hinj : Set.InjOn (fun x : ℕ × ℕ => p ^ x.1 * x.2) (dom : Set (ℕ × ℕ)) := by
        intro ⟨e₁, r₁⟩ h₁ ⟨e₂, r₂⟩ h₂ heq
        dsimp only at heq
        simp only [Finset.mem_coe, dom, Finset.mem_product, S_M, Finset.mem_filter] at h₁ h₂
        have hnd₁ : ¬ p ∣ r₁ := fun hd => by have := h₁.2.2.2 p hp hd; omega
        have hnd₂ : ¬ p ∣ r₂ := fun hd => by have := h₂.2.2.2 p hp hd; omega
        have he_eq : e₁ = e₂ := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hsub_e : e₂ = e₁ + (e₂ - e₁) := by omega
            rw [hsub_e, pow_add, mul_assoc] at heq
            have hr_eq := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (pow_ne_zero e₁ hp.ne_zero)) heq
            have hpd : p ∣ r₁ := by
              rw [hr_eq]
              exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega : e₂ - e₁ ≠ 0)) r₂
            exact hnd₁ hpd
          · have hsub_e : e₁ = e₂ + (e₁ - e₂) := by omega
            rw [hsub_e, pow_add, mul_assoc] at heq
            have hr_eq := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (pow_ne_zero e₂ hp.ne_zero)) heq
            have hpd : p ∣ r₂ := by
              rw [← hr_eq]
              exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega : e₁ - e₂ ≠ 0)) r₁
            exact hnd₂ hpd
        subst he_eq
        have hr_eq := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (pow_ne_zero e₁ hp.ne_zero)) heq
        exact Prod.ext rfl hr_eq
      have hgeom : ∑ e ∈ Finset.range (N + 1), ((1 : ℝ) / (p : ℝ)) ^ e ≤ (1 : ℝ) / (1 - 1 / (p : ℝ)) := by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        have hr_lt : (1 : ℝ) / (p : ℝ) < 1 := by
          rw [div_lt_one (by linarith)]; linarith
        have hr_nn : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
        rw [geom_sum_eq hr_lt.ne]
        have h1 : (1 - (1 / (p : ℝ)) ^ (N + 1)) / (1 - 1 / (p : ℝ)) =
            ((1 / (p : ℝ)) ^ (N + 1) - 1) / (1 / (p : ℝ) - 1) := by
          rw [← neg_div_neg_eq]; congr 1 <;> ring
        rw [← h1]
        apply div_le_div_of_nonneg_right _ (by linarith)
        have : (0 : ℝ) ≤ (1 / (p : ℝ)) ^ (N + 1) := pow_nonneg hr_nn _
        linarith
      have hsum_le : smoothSum p N ≤ (∑ e ∈ Finset.range (N + 1), ((1 : ℝ) / (p : ℝ)) ^ e) * smoothSum M N := by
        unfold smoothSum
        calc ∑ s ∈ S_p, (1 : ℝ) / (s : ℝ)
            ≤ ∑ s ∈ dom.image (fun x : ℕ × ℕ => p ^ x.1 * x.2), (1 : ℝ) / (s : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ = ∑ x ∈ dom, (1 : ℝ) / ((p ^ x.1 * x.2 : ℕ) : ℝ) := Finset.sum_image hinj
          _ = ∑ x ∈ dom, ((1 : ℝ) / (p : ℝ)) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ)) := by
              apply Finset.sum_congr rfl
              intro ⟨e, r⟩ _
              push_cast
              rw [one_div_pow]
              ring
          _ = (∑ e ∈ Finset.range (N + 1), ((1 : ℝ) / (p : ℝ)) ^ e) * ∑ r ∈ S_M, (1 : ℝ) / (r : ℝ) := by
              rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]
      have hSM_nn : 0 ≤ smoothSum M N := Finset.sum_nonneg (fun _ _ => by positivity)
      have hprod_nn : 0 ≤ (1 : ℝ) / (1 - 1 / (p : ℝ)) := by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        have : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
        positivity
      exact hsum_le.trans (mul_le_mul hgeom ih hSM_nn hprod_nn)
    · have hfilt : (Finset.Icc 1 (M + 1)).filter Nat.Prime = (Finset.Icc 1 M).filter Nat.Prime := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hq⟩
          have hne : q ≠ M + 1 := fun heq => hp (heq ▸ hq)
          exact ⟨⟨h1, by omega⟩, hq⟩
        · rintro ⟨⟨h1, h2⟩, hq⟩
          exact ⟨⟨h1, by omega⟩, hq⟩
      have hsm_eq : ∀ s : ℕ, IsSmooth (M + 1) s ↔ IsSmooth M s := by
        intro s
        constructor
        · rintro ⟨hs0, h⟩
          refine ⟨hs0, fun q hq hqs => ?_⟩
          have hle := h q hq hqs
          have hne : q ≠ M + 1 := fun heq => hp (heq ▸ hq)
          omega
        · rintro ⟨hs0, h⟩
          exact ⟨hs0, fun q hq hqs => le_trans (h q hq hqs) (Nat.le_succ M)⟩
      rw [hfilt]
      have heq : smoothSum (M + 1) N = smoothSum M N := by
        unfold smoothSum
        congr 1; ext s; simp [hsm_eq]
      rw [heq]
      exact ih

private lemma smoothSum_tail_small (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ N : ℕ,
      ∑ s ∈ (Finset.Ioc K N).filter (fun s => IsSmooth M s), (1 : ℝ) / (s : ℝ) < ε := by
  have hmono : Monotone (smoothSum M) := by
    intro a b hab
    unfold smoothSum
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_Icc] at hs ⊢
      exact ⟨⟨hs.1.1, hs.1.2.trans hab⟩, hs.2⟩
    · intro _ _ _; positivity
  have hbdd : BddAbove (Set.range (smoothSum M)) :=
    ⟨∏ p ∈ (Finset.Icc 1 M).filter Nat.Prime, (1 : ℝ) / (1 - 1 / (p : ℝ)), by
      rintro _ ⟨N, rfl⟩; exact smoothSum_le_prod M N⟩
  have htend := tendsto_atTop_ciSup hmono hbdd
  have hcauchy := Metric.cauchySeq_iff.mp htend.cauchySeq
  obtain ⟨K0, hK0⟩ := hcauchy ε hε
  refine ⟨max K0 1, le_max_right K0 1, fun N => ?_⟩
  set K := max K0 1
  by_cases hKN : K ≤ N
  · have hdiff : ∑ s ∈ (Finset.Ioc K N).filter (fun s => IsSmooth M s), (1 : ℝ) / (s : ℝ) =
        smoothSum M N - smoothSum M K := by
      unfold smoothSum
      have hunion : (Finset.Icc 1 N).filter (fun s => IsSmooth M s) =
          (Finset.Icc 1 K).filter (fun s => IsSmooth M s) ∪
          (Finset.Ioc K N).filter (fun s => IsSmooth M s) := by
        ext s
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hs⟩
          by_cases hle : s ≤ K
          · exact Or.inl ⟨⟨h1, hle⟩, hs⟩
          · exact Or.inr ⟨⟨by omega, h2⟩, hs⟩
        · rintro (⟨⟨h1, h2⟩, hs⟩ | ⟨⟨h1, h2⟩, hs⟩)
          · exact ⟨⟨h1, h2.trans hKN⟩, hs⟩
          · exact ⟨⟨by omega, h2⟩, hs⟩
      have hdisj : Disjoint ((Finset.Icc 1 K).filter (fun s => IsSmooth M s))
          ((Finset.Ioc K N).filter (fun s => IsSmooth M s)) := by
        rw [Finset.disjoint_left]
        intro s h1 h2
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
        omega
      rw [hunion, Finset.sum_union hdisj]
      ring
    rw [hdiff]
    have hd := hK0 N (le_trans (le_max_left K0 1) hKN) K (le_max_left K0 1)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmono hKN))] at hd
    exact hd
  · have hempty : Finset.Ioc K N = ∅ := by
      ext s; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.filter_empty, Finset.sum_empty]
    exact hε

private lemma tail_sum_le {M K : ℕ} (n : ℕ) :
    (∑ y ∈ (roughFinset M n).filter (fun y => M * K < n / y), (gVal M (n / y) : ℝ)) ≤
      (n : ℝ) * ∑ s ∈ (Finset.Ioc K n).filter (fun s => IsSmooth M s), (1 : ℝ) / (s : ℝ) := by
  let Y := (roughFinset M n).filter (fun y => M * K < n / y)
  let S := (Finset.Ioc K n).filter (fun s => IsSmooth M s)
  have hstep1 : (∑ y ∈ Y, gVal M (n / y)) ≤
      ∑ y ∈ Y, ∑ s ∈ S, if s ≤ n / y then 1 else 0 := by
    apply Finset.sum_le_sum
    intro y hy
    have hle := gVal_le_card_fiber M (n / y)
    have hsub : (Finset.Icc 1 (n / y)).filter (fun s => IsSmooth M s ∧ n / y < M * s) ⊆
        S.filter (fun s => s ≤ n / y) := by
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_Icc] at hs
      simp only [Y, roughFinset, Finset.mem_filter, Finset.mem_Icc] at hy
      have hK_lt : K < s := by
        have : M * K < M * s := lt_trans hy.2 hs.2.2
        exact Nat.lt_of_mul_lt_mul_left this
      have hs_le_n : s ≤ n := le_trans hs.1.2 (Nat.div_le_self n y)
      simp only [Finset.mem_filter, S, Finset.mem_Ioc]
      exact ⟨⟨⟨hK_lt, hs_le_n⟩, hs.2.1⟩, hs.1.2⟩
    calc gVal M (n / y)
        ≤ ((Finset.Icc 1 (n / y)).filter (fun s => IsSmooth M s ∧ n / y < M * s)).card := hle
      _ ≤ (S.filter (fun s => s ≤ n / y)).card := Finset.card_le_card hsub
      _ = ∑ s ∈ S, if s ≤ n / y then 1 else 0 := by rw [Finset.card_filter]
  have hstep2 : (∑ y ∈ Y, ∑ s ∈ S, if s ≤ n / y then 1 else 0) ≤
      ∑ s ∈ S, n / s := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro s hs
    simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hs
    have hs0 : 0 < s := Nat.pos_of_ne_zero hs.2.1
    rw [← Finset.card_filter]
    have hsub : Y.filter (fun y => s ≤ n / y) ⊆ Finset.Icc 1 (n / s) := by
      intro y hy
      simp only [Finset.mem_filter, Y, roughFinset, Finset.mem_Icc] at hy
      have hy0 : 0 < y := hy.1.1.1.1
      have hmul : s * y ≤ n := (Nat.le_div_iff_mul_le hy0).mp hy.2
      have hyle : y ≤ n / s := (Nat.le_div_iff_mul_le hs0).mpr (by linarith)
      exact Finset.mem_Icc.mpr ⟨hy0, hyle⟩
    calc (Y.filter (fun y => s ≤ n / y)).card ≤ (Finset.Icc 1 (n / s)).card := Finset.card_le_card hsub
      _ = n / s := by simp
  have hnat : (∑ y ∈ Y, gVal M (n / y)) ≤ ∑ s ∈ S, n / s := hstep1.trans hstep2
  have hreal : (∑ y ∈ Y, (gVal M (n / y) : ℝ)) ≤ ∑ s ∈ S, ((n / s : ℕ) : ℝ) := by
    exact_mod_cast hnat
  refine hreal.trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s hs
  simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hs
  have hs0 : 0 < s := Nat.pos_of_ne_zero hs.2.1
  calc ((n / s : ℕ) : ℝ) ≤ (n : ℝ) / (s : ℝ) := Nat.cast_div_le
    _ = (n : ℝ) * ((1 : ℝ) / (s : ℝ)) := by ring

/- Part 4: Counting coprime integers in intervals and head limit -/

private lemma coprime_mod_left_iff {y P : ℕ} : Nat.Coprime (y % P) P ↔ Nat.Coprime y P := by
  simp only [Nat.coprime_iff_gcd_eq_one]
  rw [Nat.gcd_comm y P, Nat.gcd_rec P y]

private noncomputable def coprimeCount (P N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun y => Nat.Coprime y P)).card

private lemma coprime_block_card {P : ℕ} (hP : 0 < P) (a : ℕ) :
    ((Finset.Ioc a (a + P)).filter (fun y => Nat.Coprime y P)).card = Nat.totient P := by
  rw [Nat.totient]
  apply Finset.card_bij (fun y _ => y % P)
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hy
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt y hP, ?_⟩
    rw [Nat.coprime_comm]
    exact coprime_mod_left_iff.mpr hy.2
  · intro y₁ hy₁ y₂ hy₂ hmod
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hy₁ hy₂
    have h1 := Nat.div_add_mod y₁ P
    have h2 := Nat.div_add_mod y₂ P
    have hq : y₁ / P = y₂ / P := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : P * (y₁ / P) + P ≤ P * (y₂ / P) := by
          have : y₁ / P + 1 ≤ y₂ / P := hlt
          nlinarith
        omega
      · have hle : P * (y₂ / P) + P ≤ P * (y₁ / P) := by
          have : y₂ / P + 1 ≤ y₁ / P := hgt
          nlinarith
        omega
    rw [hq] at h1
    omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    let k := (r + P - (a + 1) % P) % P
    let y := a + 1 + k
    have hk_lt : k < P := Nat.mod_lt _ hP
    have hy_mod : y % P = r := by
      have h1 : (a + 1) % P < P := Nat.mod_lt _ hP
      have h3 : (a + 1) % P + (r + P - (a + 1) % P) = r + P := by omega
      calc y % P = ((a + 1) % P + k % P) % P := by dsimp only [y]; rw [Nat.add_mod]
        _ = ((a + 1) % P + (r + P - (a + 1) % P) % P) % P := by dsimp only [k]; rw [Nat.mod_mod]
        _ = ((a + 1) % P + (r + P - (a + 1) % P)) % P := by
          simp only [Nat.add_mod, Nat.mod_mod]
        _ = (r + P) % P := by rw [h3]
        _ = r := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr.1]
    refine ⟨y, ?_, hy_mod⟩
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [← coprime_mod_left_iff, hy_mod, Nat.coprime_comm]
    exact hr.2

private lemma coprimeCount_mul {P : ℕ} (hP : 0 < P) (q : ℕ) :
    coprimeCount P (P * q) = q * Nat.totient P := by
  induction q with
  | zero => simp [coprimeCount]
  | succ q ih =>
    unfold coprimeCount at ih ⊢
    have hsplit : (Finset.Icc 1 (P * (q + 1))).filter (fun y => Nat.Coprime y P) =
        (Finset.Icc 1 (P * q)).filter (fun y => Nat.Coprime y P) ∪
        (Finset.Ioc (P * q) (P * q + P)).filter (fun y => Nat.Coprime y P) := by
      ext y
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      have heq : P * (q + 1) = P * q + P := by ring
      rw [heq]
      constructor
      · rintro ⟨⟨h1, h2⟩, hc⟩
        by_cases hle : y ≤ P * q
        · exact Or.inl ⟨⟨h1, hle⟩, hc⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hc⟩
      · rintro (⟨⟨h1, h2⟩, hc⟩ | ⟨⟨h1, h2⟩, hc⟩)
        · exact ⟨⟨h1, by omega⟩, hc⟩
        · exact ⟨⟨by omega, h2⟩, hc⟩
    have hdisj : Disjoint ((Finset.Icc 1 (P * q)).filter (fun y => Nat.Coprime y P))
        ((Finset.Ioc (P * q) (P * q + P)).filter (fun y => Nat.Coprime y P)) := by
      rw [Finset.disjoint_left]
      intro y h1 h2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, coprime_block_card hP (P * q)]
    ring

private lemma coprimeCount_approx {P : ℕ} (hP : 0 < P) (N : ℕ) :
    |(coprimeCount P N : ℝ) - ((Nat.totient P : ℝ) / (P : ℝ)) * (N : ℝ)| ≤ (P : ℝ) := by
  set q := N / P
  have hlo : P * q ≤ N := Nat.mul_div_le N P
  have hhi : N ≤ P * (q + 1) := le_of_lt (Nat.lt_mul_div_succ N hP)
  have hmono : ∀ a b, a ≤ b → coprimeCount P a ≤ coprimeCount P b := by
    intro a b hab
    unfold coprimeCount
    apply Finset.card_le_card
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_Icc] at hy ⊢
    exact ⟨⟨hy.1.1, hy.1.2.trans hab⟩, hy.2⟩
  have hge : q * Nat.totient P ≤ coprimeCount P N := by
    rw [← coprimeCount_mul hP q]; exact hmono _ _ hlo
  have hle : coprimeCount P N ≤ (q + 1) * Nat.totient P := by
    rw [← coprimeCount_mul hP (q + 1)]; exact hmono _ _ hhi
  have hφ_le : Nat.totient P ≤ P := Nat.totient_le P
  have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hlo_r : (P : ℝ) * (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hlo
  have hhi_r : (N : ℝ) ≤ (P : ℝ) * ((q : ℝ) + 1) := by exact_mod_cast hhi
  have hge_r : (q : ℝ) * (Nat.totient P : ℝ) ≤ (coprimeCount P N : ℝ) := by exact_mod_cast hge
  have hle_r : (coprimeCount P N : ℝ) ≤ ((q : ℝ) + 1) * (Nat.totient P : ℝ) := by exact_mod_cast hle
  have hφ_r : (Nat.totient P : ℝ) ≤ (P : ℝ) := by exact_mod_cast hφ_le
  have hφ_nn : (0 : ℝ) ≤ (Nat.totient P : ℝ) := Nat.cast_nonneg _
  have hratio_lo : (q : ℝ) * (Nat.totient P : ℝ) ≤ ((Nat.totient P : ℝ) / (P : ℝ)) * (N : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hP0]
    nlinarith
  have hratio_hi : ((Nat.totient P : ℝ) / (P : ℝ)) * (N : ℝ) ≤ ((q : ℝ) + 1) * (Nat.totient P : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hP0]
    nlinarith
  rw [abs_le]
  constructor <;> linarith

private lemma tendsto_coprimeCount_div {P q : ℕ} (hP : 0 < P) (hq : 0 < q) :
    Tendsto (fun n : ℕ => (coprimeCount P (n / q) : ℝ) / (n : ℝ)) atTop
      (𝓝 (((Nat.totient P : ℝ) / (P : ℝ)) * (1 / (q : ℝ)))) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hφ_le : (Nat.totient P : ℝ) / (P : ℝ) ≤ 1 := by
    rw [div_le_one hP0]; exact_mod_cast Nat.totient_le P
  have hφ_nn : (0 : ℝ) ≤ (Nat.totient P : ℝ) / (P : ℝ) := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, hN0⟩ := exists_nat_gt (((P : ℝ) + 1) / ε)
  refine ⟨max N0 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N0 1) hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hdiv_le : ((n / q : ℕ) : ℝ) ≤ (n : ℝ) / (q : ℝ) := Nat.cast_div_le
  have hdiv_ge : (n : ℝ) / (q : ℝ) - 1 ≤ ((n / q : ℕ) : ℝ) := by
    have hlt : n < (n / q + 1) * q := by linarith [Nat.lt_mul_div_succ n hq]
    have hlt_r : (n : ℝ) < (((n / q : ℕ) : ℝ) + 1) * (q : ℝ) := by exact_mod_cast hlt
    rw [sub_le_iff_le_add, div_le_iff₀ hq0]
    linarith
  have h1 := coprimeCount_approx hP (n / q)
  have h2 : |((Nat.totient P : ℝ) / (P : ℝ)) * ((n / q : ℕ) : ℝ) -
      ((Nat.totient P : ℝ) / (P : ℝ)) * ((n : ℝ) / (q : ℝ))| ≤ 1 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hφ_nn]
    have habs : |((n / q : ℕ) : ℝ) - (n : ℝ) / (q : ℝ)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    nlinarith
  have h3 : |(coprimeCount P (n / q) : ℝ) - ((Nat.totient P : ℝ) / (P : ℝ)) * ((n : ℝ) / (q : ℝ))| ≤
      (P : ℝ) + 1 := by
    have htri := abs_sub_le (coprimeCount P (n / q) : ℝ)
      (((Nat.totient P : ℝ) / (P : ℝ)) * ((n / q : ℕ) : ℝ))
      (((Nat.totient P : ℝ) / (P : ℝ)) * ((n : ℝ) / (q : ℝ)))
    linarith
  rw [Real.dist_eq]
  have hrew : (coprimeCount P (n / q) : ℝ) / (n : ℝ) - ((Nat.totient P : ℝ) / (P : ℝ)) * (1 / (q : ℝ)) =
      ((coprimeCount P (n / q) : ℝ) - ((Nat.totient P : ℝ) / (P : ℝ)) * ((n : ℝ) / (q : ℝ))) / (n : ℝ) := by
    field_simp [hn0.ne', hq0.ne', hP0.ne']
  rw [hrew, abs_div, abs_of_pos hn0]
  have hN0_le : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left N0 1) hn
  have hlt_n : ((P : ℝ) + 1) / ε < (n : ℝ) := lt_of_lt_of_le hN0 hN0_le
  rw [div_lt_iff₀ hn0]
  have : (P : ℝ) + 1 < ε * (n : ℝ) := by
    have := (div_lt_iff₀ hε).mp hlt_n
    linarith
  linarith

private lemma coprime_Ioc_card (P a b : ℕ) (hab : a ≤ b) :
    (((Finset.Ioc a b).filter (fun y => Nat.Coprime y P)).card : ℝ) =
      (coprimeCount P b : ℝ) - (coprimeCount P a : ℝ) := by
  have hunion : (Finset.Icc 1 b).filter (fun y => Nat.Coprime y P) =
      (Finset.Icc 1 a).filter (fun y => Nat.Coprime y P) ∪
      (Finset.Ioc a b).filter (fun y => Nat.Coprime y P) := by
    ext y
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hc⟩
      by_cases hle : y ≤ a
      · exact Or.inl ⟨⟨h1, hle⟩, hc⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hc⟩
    · rintro (⟨⟨h1, h2⟩, hc⟩ | ⟨⟨h1, h2⟩, hc⟩)
      · exact ⟨⟨h1, h2.trans hab⟩, hc⟩
      · exact ⟨⟨by omega, h2⟩, hc⟩
  have hdisj : Disjoint ((Finset.Icc 1 a).filter (fun y => Nat.Coprime y P))
      ((Finset.Ioc a b).filter (fun y => Nat.Coprime y P)) := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  have hcard : coprimeCount P b = coprimeCount P a + ((Finset.Ioc a b).filter (fun y => Nat.Coprime y P)).card := by
    unfold coprimeCount
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hreal : (coprimeCount P b : ℝ) = (coprimeCount P a : ℝ) +
      (((Finset.Ioc a b).filter (fun y => Nat.Coprime y P)).card : ℝ) := by
    exact_mod_cast hcard
  linarith

private lemma head_sum_eq (M T n : ℕ) :
    (∑ y ∈ (roughFinset M n).filter (fun y => n / y ≤ T), (gVal M (n / y) : ℝ)) =
      ∑ q ∈ Finset.Icc 1 T,
        (gVal M q : ℝ) * (((Finset.Ioc (n / (q + 1)) (n / q)).filter
          (fun y => Nat.Coprime y (Nat.factorial M))).card : ℝ) := by
  let Y := (roughFinset M n).filter (fun y => n / y ≤ T)
  have hmaps : ∀ y ∈ Y, n / y ∈ Finset.Icc 1 T := by
    intro y hy
    simp only [Y, roughFinset, Finset.mem_filter, Finset.mem_Icc] at hy ⊢
    exact ⟨Nat.div_pos hy.1.1.2 hy.1.1.1, hy.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro q hq
  simp only [Finset.mem_Icc] at hq
  have hfiber : Y.filter (fun y => n / y = q) =
      (Finset.Ioc (n / (q + 1)) (n / q)).filter (fun y => Nat.Coprime y (Nat.factorial M)) := by
    ext y
    simp only [Finset.mem_filter, Y, roughFinset, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨⟨hy1, _⟩, hcop⟩, _⟩, hdiv⟩
      have h1 : q * y ≤ n := by rw [← hdiv]; exact Nat.div_mul_le_self n y
      have h2 : n < (q + 1) * y := by
        have := Nat.lt_mul_div_succ n hy1
        rw [hdiv] at this; linarith
      exact ⟨⟨(Nat.div_lt_iff_lt_mul (by omega : 0 < q + 1)).mpr (by linarith),
              (Nat.le_div_iff_mul_le hq.1).mpr (by linarith)⟩, hcop⟩
    · rintro ⟨⟨hlo, hhi⟩, hcop⟩
      have hy1 : 1 ≤ y := lt_of_le_of_lt (Nat.zero_le _) hlo
      have hyn : y ≤ n := le_trans hhi (Nat.div_le_self n q)
      have h1 : q * y ≤ n := by
        have := (Nat.le_div_iff_mul_le hq.1).mp hhi; linarith
      have h2 : n < (q + 1) * y := by
        have := (Nat.div_lt_iff_lt_mul (by omega : 0 < q + 1)).mp hlo; linarith
      have hdiv : n / y = q := by
        apply le_antisymm
        · have : n / y < q + 1 := (Nat.div_lt_iff_lt_mul hy1).mpr h2
          omega
        · exact (Nat.le_div_iff_mul_le hy1).mpr (by linarith)
      exact ⟨⟨⟨⟨hy1, hyn⟩, hcop⟩, by rw [hdiv]; exact hq.2⟩, hdiv⟩
  rw [hfiber]
  have hconst : ∀ y ∈ (Finset.Ioc (n / (q + 1)) (n / q)).filter
      (fun y => Nat.Coprime y (Nat.factorial M)), (gVal M (n / y) : ℝ) = (gVal M q : ℝ) := by
    intro y hy
    rw [← hfiber] at hy
    simp only [Finset.mem_filter] at hy
    rw [hy.2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma head_sum_tendsto (M T : ℕ) :
    ∃ L : ℝ, Tendsto (fun n : ℕ =>
      (∑ y ∈ (roughFinset M n).filter (fun y => n / y ≤ T), (gVal M (n / y) : ℝ)) / (n : ℝ))
      atTop (𝓝 L) := by
  set P := Nat.factorial M
  have hP : 0 < P := Nat.factorial_pos M
  let term : ℕ → ℝ := fun q =>
    (gVal M q : ℝ) * (((Nat.totient P : ℝ) / (P : ℝ)) * (1 / (q : ℝ)) -
      ((Nat.totient P : ℝ) / (P : ℝ)) * (1 / ((q + 1 : ℕ) : ℝ)))
  refine ⟨∑ q ∈ Finset.Icc 1 T, term q, ?_⟩
  have heq : (fun n : ℕ =>
      (∑ y ∈ (roughFinset M n).filter (fun y => n / y ≤ T), (gVal M (n / y) : ℝ)) / (n : ℝ)) =
      fun n : ℕ => ∑ q ∈ Finset.Icc 1 T,
        (gVal M q : ℝ) * ((coprimeCount P (n / q) : ℝ) / (n : ℝ) -
          (coprimeCount P (n / (q + 1)) : ℝ) / (n : ℝ)) := by
    funext n
    rw [head_sum_eq, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro q hq
    simp only [Finset.mem_Icc] at hq
    have hle : n / (q + 1) ≤ n / q := Nat.div_le_div_left (Nat.le_succ q) hq.1
    rw [coprime_Ioc_card P (n / (q + 1)) (n / q) hle]
    ring
  rw [heq]
  apply tendsto_finsetSum
  intro q hq
  simp only [Finset.mem_Icc] at hq
  exact ((tendsto_coprimeCount_div hP hq.1).sub
    (tendsto_coprimeCount_div hP (by omega : 0 < q + 1))).const_mul (gVal M q : ℝ)

/- Part 5: Cauchy sequence and existence of the limiting density -/

private theorem H2_proved : OMA.R_Erdos1062_erdos_1062_parts_ii_R2.H2 := by
  intro m
  set M := m + 5
  have hM : 0 < M := by omega
  suffices hcauchy : CauchySeq (fun n : ℕ => (FVal M n : ℝ) / (n : ℝ)) by
    exact cauchySeq_tendsto_of_complete hcauchy
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨K, hK1, hK⟩ := smoothSum_tail_small M (show (0 : ℝ) < ε / 3 by linarith)
  set T := M * K
  obtain ⟨L, hL⟩ := head_sum_tendsto M T
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hL (ε / 6) (by linarith)
  refine ⟨max N0 1, fun n₁ hn₁ n₂ hn₂ => ?_⟩
  have hsplit : ∀ n : ℕ, 1 ≤ n →
      (FVal M n : ℝ) / (n : ℝ) =
        (∑ y ∈ (roughFinset M n).filter (fun y => n / y ≤ T), (gVal M (n / y) : ℝ)) / (n : ℝ) +
        (∑ y ∈ (roughFinset M n).filter (fun y => T < n / y), (gVal M (n / y) : ℝ)) / (n : ℝ) := by
    intro n _
    rw [FVal_eq_sum_gVal hM n, Nat.cast_sum, ← add_div]
    congr 1
    have hcompl : (roughFinset M n).filter (fun y => T < n / y) =
        (roughFinset M n).filter (fun y => ¬ n / y ≤ T) := by
      ext y; simp only [Finset.mem_filter, not_le]
    rw [hcompl, Finset.sum_filter_add_sum_filter_not]
  have htail_bd : ∀ n : ℕ, 1 ≤ n →
      0 ≤ (∑ y ∈ (roughFinset M n).filter (fun y => T < n / y), (gVal M (n / y) : ℝ)) / (n : ℝ) ∧
      (∑ y ∈ (roughFinset M n).filter (fun y => T < n / y), (gVal M (n / y) : ℝ)) / (n : ℝ) < ε / 3 := by
    intro n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    constructor
    · apply div_nonneg (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) hn0.le
    · rw [div_lt_iff₀ hn0]
      have h1 := tail_sum_le (M := M) (K := K) n
      have h2 := hK n
      have h3 : (n : ℝ) * ∑ s ∈ (Finset.Ioc K n).filter (fun s => IsSmooth M s), (1 : ℝ) / (s : ℝ) <
          (n : ℝ) * (ε / 3) := mul_lt_mul_of_pos_left h2 hn0
      linarith
  have hn₁_1 : 1 ≤ n₁ := le_trans (le_max_right N0 1) hn₁
  have hn₂_1 : 1 ≤ n₂ := le_trans (le_max_right N0 1) hn₂
  have hd1 := hN0 n₁ (le_trans (le_max_left N0 1) hn₁)
  have hd2 := hN0 n₂ (le_trans (le_max_left N0 1) hn₂)
  rw [Real.dist_eq] at hd1 hd2 ⊢
  have ht1 := htail_bd n₁ hn₁_1
  have ht2 := htail_bd n₂ hn₂_1
  rw [hsplit n₁ hn₁_1, hsplit n₂ hn₂_1]
  have habs1 := abs_lt.mp hd1
  have habs2 := abs_lt.mp hd2
  rw [abs_lt]
  constructor <;> linarith

end Erdos1062R2H2

theorem OMA.solution : OMA.R_Erdos1062_erdos_1062_parts_ii_R2.H2 :=
  Erdos1062R2H2.H2_proved

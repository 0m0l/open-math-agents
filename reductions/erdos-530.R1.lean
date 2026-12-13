import OMAStatements.S_erdos_530

-- Reduction erdos-530.R1 of Erdős Problem 530
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The target is the conjunction of a lower bound (open) and an upper bound (known, from
-- `A = {0, ..., N - 1}`). This file proves the upper bound (Erdős–Turán window argument) and
-- reduces the lower bound to its integer version `H1` through a Freiman transfer `H2`.

namespace OMA.R_erdos_530_R1

open Filter

/-- The lower bound over the integers (the open core): for every `ε > 0` and all large `N`,
every `N`-element set of integers contains a Sidon subset with at least `(1 - ε) √N` elements. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℤ, A.card = N →
    ∃ S ⊆ A, (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a + b = c + d →
        (a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
      (1 - ε) * Real.sqrt N ≤ S.card

/-- Freiman transfer: every finite set of reals is Freiman 2-isomorphic to a set of integers. -/
def H2 : Prop :=
  ∀ A : Finset ℝ, ∃ f : ℝ → ℤ, ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    (a + b = c + d ↔ f a + f b = f c + f d)

/-- Erdős–Turán window count: a Sidon set `T ⊆ [0, N)` satisfies `|T|² u ≤ (N + u) (|T| + u)`
for every window length `u`. -/
theorem window_bound (N u : ℕ) (T : Finset ℕ) (hT : T ⊆ Finset.range N)
    (hS : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a + b = c + d →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c)) :
    T.card ^ 2 * u ≤ (N + u) * (T.card + u) := by
  classical
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp
  set W : ℕ → Finset ℕ := fun t => T.filter (fun x => x ≤ t ∧ t < x + u) with hW
  set R := Finset.range (N + u) with hR
  have hsum : ∑ t ∈ R, (W t).card = T.card * u := by
    have h1 : ∀ t, (W t).card = ∑ x ∈ T, if x ≤ t ∧ t < x + u then 1 else 0 := by
      intro t
      exact Finset.card_filter _ _
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hx : ∀ x ∈ T, (∑ t ∈ R, if x ≤ t ∧ t < x + u then 1 else 0) = u := by
      intro x hx
      have hxN : x < N := Finset.mem_range.mp (hT hx)
      have h2 := Finset.card_filter (fun t => x ≤ t ∧ t < x + u) R
      rw [← h2]
      have h3 : R.filter (fun t => x ≤ t ∧ t < x + u) = Finset.Ico x (x + u) := by
        ext t
        simp only [hR, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [h3, Nat.card_Ico]
      omega
    rw [Finset.sum_congr rfl hx, Finset.sum_const, smul_eq_mul]
  have hoff : ∑ t ∈ R, ((W t).offDiag).card ≤ u * u := by
    rw [show ∑ t ∈ R, ((W t).offDiag).card = (R.sigma fun t => (W t).offDiag).card from
      (Finset.card_sigma _ _).symm]
    have hmaps : Set.MapsTo (fun p : (Σ _ : ℕ, ℕ × ℕ) => (p.1 - p.2.1, p.1 - p.2.2))
        (R.sigma fun t => (W t).offDiag) (Finset.range u ×ˢ Finset.range u : Finset (ℕ × ℕ)) := by
      rintro ⟨t, x, y⟩ hp
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_offDiag, hW,
        Finset.mem_filter] at hp
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
      omega
    have hinj : Set.InjOn (fun p : (Σ _ : ℕ, ℕ × ℕ) => (p.1 - p.2.1, p.1 - p.2.2))
        (R.sigma fun t => (W t).offDiag) := by
      rintro ⟨t, x, y⟩ hp ⟨t', x', y'⟩ hq hfg
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_offDiag, hW,
        Finset.mem_filter] at hp hq
      simp only [Prod.mk.injEq] at hfg
      obtain ⟨-, ⟨hxT, hxt, hxu⟩, ⟨hyT, hyt, hyu⟩, hxy⟩ := hp
      obtain ⟨-, ⟨hx'T, hx't, hx'u⟩, ⟨hy'T, hy't, hy'u⟩, -⟩ := hq
      have hsum' : x + y' = x' + y := by omega
      rcases hS x hxT y' hy'T x' hx'T y hyT hsum' with h | h
      · obtain ⟨rfl, rfl⟩ := h
        have htt : t = t' := by omega
        subst htt
        rfl
      · exact absurd h.1 hxy
    have h4 := Finset.card_le_card_of_injOn _ hmaps hinj
    simpa [Finset.card_product] using h4
  have hsq : ∑ t ∈ R, (W t).card ^ 2 ≤ T.card * u + u * u := by
    have h5 : ∀ t, (W t).card ^ 2 = (W t).card + ((W t).offDiag).card := by
      intro t
      rw [Finset.offDiag_card, sq, Nat.add_sub_cancel' (Nat.le_mul_self _)]
    simp_rw [h5]
    rw [Finset.sum_add_distrib, hsum]
    exact Nat.add_le_add_left hoff _
  have hcs : (∑ t ∈ R, (W t).card) ^ 2 ≤ R.card * ∑ t ∈ R, (W t).card ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [hsum, hR, Finset.card_range, ← hR] at hcs
  have h6 : (T.card * u) ^ 2 ≤ (N + u) * (T.card * u + u * u) :=
    hcs.trans (Nat.mul_le_mul_left _ hsq)
  have h7 : u * (T.card ^ 2 * u) ≤ u * ((N + u) * (T.card + u)) := by
    have e1 : (T.card * u) ^ 2 = u * (T.card ^ 2 * u) := by ring
    have e2 : (N + u) * (T.card * u + u * u) = u * ((N + u) * (T.card + u)) := by ring
    rw [e1, e2] at h6
    exact h6
  exact Nat.le_of_mul_le_mul_left h7 hu

/-- Erdős–Turán: for large `N`, Sidon subsets of `[0, N)` have at most `(1 + ε) √N` elements. -/
theorem sidon_range_bound (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop,
    ∀ T : Finset ℕ, T ⊆ Finset.range N →
      (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a + b = c + d →
        (a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
      (T.card : ℝ) ≤ (1 + ε) * Real.sqrt N := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 4 / ε ≤ m := exists_nat_ge _
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (div_pos (by norm_num) hε) hm
  have hmε : 4 ≤ (m : ℝ) * ε := by
    rw [div_le_iff₀ hε] at hm
    exact hm
  filter_upwards [eventually_ge_atTop ((1 + m) ^ 4)] with N hN T hT hS
  have hNr : N ≤ (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := (Nat.lt_succ_sqrt N).le
  have hwin := window_bound N (m * (Nat.sqrt N + 1)) T hT hS
  have hkey : T.card ^ 2 * m ≤ (Nat.sqrt N + 1 + m) * (T.card + m * (Nat.sqrt N + 1)) := by
    have h1 : T.card ^ 2 * (m * (Nat.sqrt N + 1)) ≤
        ((Nat.sqrt N + 1) * (Nat.sqrt N + 1) + m * (Nat.sqrt N + 1)) *
          (T.card + m * (Nat.sqrt N + 1)) :=
      hwin.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hNr _))
    have h2 : (Nat.sqrt N + 1) * (T.card ^ 2 * m) ≤
        (Nat.sqrt N + 1) * ((Nat.sqrt N + 1 + m) * (T.card + m * (Nat.sqrt N + 1))) := by
      calc (Nat.sqrt N + 1) * (T.card ^ 2 * m) = T.card ^ 2 * (m * (Nat.sqrt N + 1)) := by ring
        _ ≤ ((Nat.sqrt N + 1) * (Nat.sqrt N + 1) + m * (Nat.sqrt N + 1)) *
            (T.card + m * (Nat.sqrt N + 1)) := h1
        _ = (Nat.sqrt N + 1) * ((Nat.sqrt N + 1 + m) * (T.card + m * (Nat.sqrt N + 1))) := by
          ring
    exact Nat.le_of_mul_le_mul_left h2 (Nat.succ_pos _)
  have hkeyR : (T.card : ℝ) ^ 2 * m ≤
      ((Nat.sqrt N : ℝ) + 1 + m) * (T.card + m * ((Nat.sqrt N : ℝ) + 1)) := by
    exact_mod_cast hkey
  have hs0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hrs : (Nat.sqrt N : ℝ) ≤ Real.sqrt N := Real.nat_sqrt_le_real_sqrt
  have hsbig : ((1 : ℝ) + m) ^ 2 ≤ Real.sqrt N := by
    have hN' : ((1 : ℝ) + m) ^ 4 ≤ N := by exact_mod_cast hN
    calc ((1 : ℝ) + m) ^ 2 = Real.sqrt ((((1 : ℝ) + m) ^ 2) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt N := Real.sqrt_le_sqrt (by nlinarith [hN'])
  by_contra hcon
  push Not at hcon
  set s := Real.sqrt N with hs
  set k : ℝ := (T.card : ℝ) with hk
  set r : ℝ := (Nat.sqrt N : ℝ) + 1 with hr
  have hr1 : (1 : ℝ) ≤ r := by
    have : (0 : ℝ) ≤ (Nat.sqrt N : ℝ) := Nat.cast_nonneg _
    linarith
  have hrs' : r ≤ s + 1 := by linarith
  have hsm : (m : ℝ) ≤ s := by nlinarith
  have hεs : 1 ≤ ε * s := by nlinarith [mul_le_mul_of_nonneg_left hsm hε.le]
  have hrk : r < k := by nlinarith
  have hk0 : 0 < k := by linarith
  have hmk : (m : ℝ) * k < (r + m) * (m + 1) := by
    have hd : (m : ℝ) * (r + m) * r < (m : ℝ) * (r + m) * k :=
      mul_lt_mul_of_pos_left hrk (by positivity)
    have h8 : (m : ℝ) * k * k < (r + m) * (m + 1) * k := by nlinarith
    exact lt_of_mul_lt_mul_right h8 hk0.le
  have hF1 : (m : ℝ) * ((1 + ε) * s) < (m : ℝ) * k := mul_lt_mul_of_pos_left hcon hm0
  have hF3 : r * ((m : ℝ) + 1) ≤ (s + 1) * ((m : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right hrs' (by positivity)
  have hF4 : 4 * s ≤ (m : ℝ) * ε * s := mul_le_mul_of_nonneg_right hmε hs0
  nlinarith

theorem main : H1 → H2 → type_of% @OMA.S_erdos_530.main := by
  intro h1 h2 ε hε
  filter_upwards [h1 ε hε, sidon_range_bound ε hε] with N hlow hup
  refine ⟨?_, ?_⟩
  · intro A hA
    obtain ⟨f, hf⟩ := h2 A
    have hinj : Set.InjOn f A := by
      intro a ha c hc hfac
      have h3 := (hf a ha a ha c hc c hc).2 (by rw [hfac])
      linarith
    obtain ⟨S', hS'A, hS'sid, hS'card⟩ :=
      hlow (A.image f) (by rw [Finset.card_image_of_injOn hinj, hA])
    refine ⟨A.filter (fun a => f a ∈ S'), Finset.filter_subset _ _, ?_, ?_⟩
    · intro a ha b hb c hc d hd habcd
      rw [Finset.mem_filter] at ha hb hc hd
      have hfe := (hf a ha.1 b hb.1 c hc.1 d hd.1).1 habcd
      rcases hS'sid _ ha.2 _ hb.2 _ hc.2 _ hd.2 hfe with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Or.inl ⟨hinj ha.1 hc.1 e1, hinj hb.1 hd.1 e2⟩
      · exact Or.inr ⟨hinj ha.1 hd.1 e1, hinj hb.1 hc.1 e2⟩
    · refine le_trans hS'card ?_
      have hsub : S' ⊆ (A.filter (fun a => f a ∈ S')).image f := by
        intro z hz
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hS'A hz)
        exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hz⟩, rfl⟩
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  · refine ⟨(Finset.range N).image (fun i : ℕ => (i : ℝ)), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    · intro S hS hsid
      have hT : (Finset.range N).filter (fun i : ℕ => (i : ℝ) ∈ S) ⊆ Finset.range N :=
        Finset.filter_subset _ _
      have hTsid : ∀ a ∈ (Finset.range N).filter (fun i : ℕ => (i : ℝ) ∈ S),
          ∀ b ∈ (Finset.range N).filter (fun i : ℕ => (i : ℝ) ∈ S),
          ∀ c ∈ (Finset.range N).filter (fun i : ℕ => (i : ℝ) ∈ S),
          ∀ d ∈ (Finset.range N).filter (fun i : ℕ => (i : ℝ) ∈ S),
          a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
        intro a ha b hb c hc d hd habcd
        rw [Finset.mem_filter] at ha hb hc hd
        have h4 := hsid _ ha.2 _ hb.2 _ hc.2 _ hd.2 (by exact_mod_cast habcd)
        simpa only [Nat.cast_inj] using h4
      have hST : S ⊆ ((Finset.range N).filter (fun i : ℕ => (i : ℝ) ∈ S)).image
          (fun i : ℕ => (i : ℝ)) := by
        intro y hy
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hS hy)
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hy⟩, rfl⟩
      have hcard : S.card ≤ ((Finset.range N).filter (fun i : ℕ => (i : ℝ) ∈ S)).card :=
        (Finset.card_le_card hST).trans Finset.card_image_le
      calc (S.card : ℝ) ≤ ((Finset.range N).filter (fun i : ℕ => (i : ℝ) ∈ S)).card := by
            exact_mod_cast hcard
        _ ≤ (1 + ε) * Real.sqrt N := hup _ hT hTsid

end OMA.R_erdos_530_R1

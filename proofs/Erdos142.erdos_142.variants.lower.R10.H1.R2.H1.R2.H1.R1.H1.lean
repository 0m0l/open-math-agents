import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R2_H1_R1
import Mathlib

/-!
Greedy covering by translates. Some translate covers a share `card S / card Tset` of any
uncovered set (double counting). So `q` translates with `card Tset ≤ q * card S` cover half of
it, and `(m + 1) * q` translates cover a set with fewer than `2 ^ (m + 1)` points.
-/

theorem OMA.Cov.greedy (S : Finset ℕ) (Tset : Finset ℤ) (U : Finset ℕ) (hS : S.Nonempty)
    (hfull : ∀ x ∈ U, ∀ y ∈ S, (y : ℤ) - x ∈ Tset)
    (R : Finset ℕ) (hR : R ⊆ U) (hRne : R.Nonempty) :
    ∃ t : ℤ, ∃ C : Finset ℕ, C ⊆ R ∧ (∀ x ∈ C, ∃ y ∈ S, (y : ℤ) = x + t) ∧
      R.card * S.card ≤ C.card * Tset.card := by
  classical
  by_contra hcon
  push Not at hcon
  have hTne : Tset.Nonempty := by
    obtain ⟨x, hx⟩ := hRne
    obtain ⟨y, hy⟩ := hS
    exact ⟨_, hfull x (hR hx) y hy⟩
  have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := R) (t := Tset)
    (r := fun (x : ℕ) (t : ℤ) => ∃ y ∈ S, (y : ℤ) = x + t)
  have hlow : R.card * S.card ≤
      ∑ x ∈ R, (Tset.bipartiteAbove (fun (x : ℕ) (t : ℤ) => ∃ y ∈ S, (y : ℤ) = x + t) x).card := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro x hx
    have himg : S.image (fun y : ℕ => (y : ℤ) - x) ⊆
        Tset.bipartiteAbove (fun (x : ℕ) (t : ℤ) => ∃ y ∈ S, (y : ℤ) = x + t) x := by
      intro t ht
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht
      rw [Finset.mem_bipartiteAbove]
      exact ⟨hfull x (hR hx) y hy, y, hy, by ring⟩
    calc S.card = (S.image (fun y : ℕ => (y : ℤ) - x)).card := by
          symm
          apply Finset.card_image_of_injective
          intro y z hyz
          have hyz' : (y : ℤ) - x = (z : ℤ) - x := hyz
          omega
      _ ≤ _ := Finset.card_le_card himg
  have hup : ∑ t ∈ Tset, (R.bipartiteBelow (fun (x : ℕ) (t : ℤ) => ∃ y ∈ S, (y : ℤ) = x + t) t).card
      * Tset.card < ∑ _t ∈ Tset, R.card * S.card := by
    apply Finset.sum_lt_sum_of_nonempty hTne
    intro t _
    refine hcon t _ (Finset.filter_subset _ _) ?_
    intro x hx
    rw [Finset.mem_bipartiteBelow] at hx
    exact hx.2
  rw [← Finset.sum_mul, ← hdc, Finset.sum_const, smul_eq_mul, Nat.mul_comm Tset.card] at hup
  exact absurd (Nat.mul_le_mul_right Tset.card hlow) (not_le.mpr hup)

theorem OMA.Cov.halve (S : Finset ℕ) (Tset : Finset ℤ) (U : Finset ℕ) (hS : S.Nonempty)
    (hfull : ∀ x ∈ U, ∀ y ∈ S, (y : ℤ) - x ∈ Tset) (q : ℕ) (hq : 0 < q)
    (hD : Tset.card ≤ q * S.card) (R : Finset ℕ) (hR : R ⊆ U) :
    ∃ L : List ℤ, L.length ≤ q ∧ ∃ R' : Finset ℕ, R' ⊆ R ∧ 2 * R'.card ≤ R.card ∧
      ∀ x ∈ R, x ∉ R' → ∃ t ∈ L, ∃ y ∈ S, (y : ℤ) = x + t := by
  classical
  have hs : 0 < S.card := Finset.card_pos.mpr hS
  have hstep : ∀ i : ℕ, ∃ L : List ℤ, L.length ≤ i ∧ ∃ R' : Finset ℕ, R' ⊆ R ∧
      (∀ x ∈ R, x ∉ R' → ∃ t ∈ L, ∃ y ∈ S, (y : ℤ) = x + t) ∧
      (2 * R'.card ≤ R.card ∨ i * (R.card * S.card) ≤ 2 * Tset.card * (R.card - R'.card)) := by
    intro i
    induction i with
    | zero => exact ⟨[], le_refl _, R, subset_refl _, fun x hx hx' => absurd hx hx', Or.inr (by simp)⟩
    | succ i ih =>
      obtain ⟨L, hL, R', hR', hcov, hpot⟩ := ih
      rcases hpot with hhalf | hpot
      · exact ⟨L, by omega, R', hR', hcov, Or.inl hhalf⟩
      · by_cases hhalf : 2 * R'.card ≤ R.card
        · exact ⟨L, by omega, R', hR', hcov, Or.inl hhalf⟩
        · push Not at hhalf
          have hne : R'.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨t, C, hC, hCcov, hCbig⟩ :=
            OMA.Cov.greedy S Tset U hS hfull R' (hR'.trans hR) hne
          refine ⟨t :: L, by simp; omega, R' \ C, Finset.sdiff_subset.trans hR', ?_, Or.inr ?_⟩
          · intro x hx hx'
            by_cases hxC : x ∈ C
            · exact ⟨t, by simp, hCcov x hxC⟩
            · have hxR' : x ∉ R' := fun h => hx' (Finset.mem_sdiff.mpr ⟨h, hxC⟩)
              obtain ⟨t', ht', hy⟩ := hcov x hx hxR'
              exact ⟨t', List.mem_cons_of_mem _ ht', hy⟩
          · have hcard : (R' \ C).card = R'.card - C.card := Finset.card_sdiff_of_subset hC
            have hCle : C.card ≤ R'.card := Finset.card_le_card hC
            have hR'le : R'.card ≤ R.card := Finset.card_le_card hR'
            have hsub : R.card - (R' \ C).card = (R.card - R'.card) + C.card := by omega
            have a2 : R.card * S.card ≤ 2 * (C.card * Tset.card) := by
              calc R.card * S.card ≤ (2 * R'.card) * S.card := Nat.mul_le_mul_right _ (by omega)
                _ = 2 * (R'.card * S.card) := by ring
                _ ≤ 2 * (C.card * Tset.card) := Nat.mul_le_mul_left _ hCbig
            calc (i + 1) * (R.card * S.card) = i * (R.card * S.card) + R.card * S.card := by ring
              _ ≤ 2 * Tset.card * (R.card - R'.card) + 2 * (C.card * Tset.card) :=
                  Nat.add_le_add hpot a2
              _ = 2 * Tset.card * (R.card - (R' \ C).card) := by rw [hsub]; ring
  obtain ⟨L, hL, R', hR', hcov, hpot⟩ := hstep q
  refine ⟨L, hL, R', hR', ?_, hcov⟩
  rcases hpot with hhalf | hpot
  · exact hhalf
  · have hR'le : R'.card ≤ R.card := Finset.card_le_card hR'
    have h1 : q * (R.card * S.card) ≤ 2 * (q * S.card) * (R.card - R'.card) :=
      hpot.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD))
    have h2 : (q * S.card) * R.card ≤ (q * S.card) * (2 * (R.card - R'.card)) := by
      calc (q * S.card) * R.card = q * (R.card * S.card) := by ring
        _ ≤ 2 * (q * S.card) * (R.card - R'.card) := h1
        _ = (q * S.card) * (2 * (R.card - R'.card)) := by ring
    have h3 := Nat.le_of_mul_le_mul_left h2 (Nat.mul_pos hq hs)
    omega

theorem OMA.Cov.cover (S : Finset ℕ) (Tset : Finset ℤ) (U : Finset ℕ) (hS : S.Nonempty)
    (hfull : ∀ x ∈ U, ∀ y ∈ S, (y : ℤ) - x ∈ Tset) (q : ℕ) (hq : 0 < q)
    (hD : Tset.card ≤ q * S.card) :
    ∀ n : ℕ, ∀ R : Finset ℕ, R ⊆ U → R.card < 2 ^ n →
      ∃ L : List ℤ, L.length ≤ n * q ∧ ∀ x ∈ R, ∃ t ∈ L, ∃ y ∈ S, (y : ℤ) = x + t := by
  intro n
  induction n with
  | zero =>
    intro R _ hcard
    have hR0 : R = ∅ := Finset.card_eq_zero.mp (by simpa using hcard)
    exact ⟨[], by simp, by simp [hR0]⟩
  | succ n ih =>
    intro R hR hcard
    obtain ⟨L1, hL1, R', hR', hhalf, hcov⟩ := OMA.Cov.halve S Tset U hS hfull q hq hD R hR
    obtain ⟨L2, hL2, hcov2⟩ := ih R' (hR'.trans hR) (by rw [pow_succ] at hcard; omega)
    refine ⟨L1 ++ L2, ?_, ?_⟩
    · rw [List.length_append, Nat.succ_mul]
      omega
    · intro x hx
      by_cases hx' : x ∈ R'
      · obtain ⟨t, ht, hy⟩ := hcov2 x hx'
        exact ⟨t, List.mem_append_right _ ht, hy⟩
      · obtain ⟨t, ht, hy⟩ := hcov x hx hx'
        exact ⟨t, List.mem_append_left _ ht, hy⟩

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R2_H1_R1.H1 := by
  intro m S hlog hSne
  have hSlt : ∀ y ∈ S, y < 2 * 2 ^ m := by
    intro y hy
    have h1 := hlog y hy
    rw [Nat.log2_eq_log_two] at h1
    have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) y
    rw [h1, pow_succ] at h2
    omega
  have hScard : S.card ≤ 2 * 2 ^ m := by
    have hsub : S ⊆ Finset.range (2 * 2 ^ m) := fun y hy => Finset.mem_range.mpr (hSlt y hy)
    simpa using Finset.card_le_card hsub
  have hs : 0 < S.card := Finset.card_pos.mpr hSne
  have hfull : ∀ x ∈ Finset.range (2 ^ m), ∀ y ∈ S, (y : ℤ) - x ∈
      (Finset.range (3 * 2 ^ m)).image (fun i : ℕ => (i : ℤ) - 2 ^ m) := by
    intro x hx y hy
    have hx' := Finset.mem_range.mp hx
    have hy' := hSlt y hy
    refine Finset.mem_image.mpr ⟨y + 2 ^ m - x, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hTcard : ((Finset.range (3 * 2 ^ m)).image (fun i : ℕ => (i : ℤ) - 2 ^ m)).card
      ≤ (3 * 2 ^ m / S.card + 1) * S.card := by
    have h1 : ((Finset.range (3 * 2 ^ m)).image (fun i : ℕ => (i : ℤ) - 2 ^ m)).card ≤ 3 * 2 ^ m := by
      simpa using Finset.card_image_le (s := Finset.range (3 * 2 ^ m))
        (f := fun i : ℕ => (i : ℤ) - 2 ^ m)
    have h2 := Nat.div_add_mod (3 * 2 ^ m) S.card
    have h3 := Nat.mod_lt (3 * 2 ^ m) hs
    have h4 : (3 * 2 ^ m / S.card + 1) * S.card = S.card * (3 * 2 ^ m / S.card) + S.card := by ring
    omega
  obtain ⟨L, hLlen, hcov⟩ := OMA.Cov.cover S _ (Finset.range (2 ^ m)) hSne hfull
    (3 * 2 ^ m / S.card + 1) (Nat.succ_pos _) hTcard (m + 1) (Finset.range (2 ^ m)) (subset_refl _)
    (by rw [Finset.card_range, pow_succ]; have := Nat.pos_of_ne_zero (pow_ne_zero m (by norm_num : (2:ℕ) ≠ 0)); omega)
  have hLpos : 0 < L.length := by
    obtain ⟨t, ht, _⟩ := hcov 0 (Finset.mem_range.mpr (by positivity))
    exact List.length_pos_of_mem ht
  have hcov' : ∀ x : ℕ, ∃ i : Fin L.length, x < 2 ^ m → ∃ y ∈ S, (y : ℤ) = x + L.get i := by
    intro x
    by_cases hx : x < 2 ^ m
    · obtain ⟨t, ht, hy⟩ := hcov x (Finset.mem_range.mpr hx)
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ht
      exact ⟨i, fun _ => hy⟩
    · exact ⟨⟨0, hLpos⟩, fun h => absurd h hx⟩
  choose c hc using hcov'
  refine ⟨L.length, c, fun i => L.get i, ?_, fun x hx => hc x hx⟩
  have hqs : (3 * 2 ^ m / S.card + 1) * S.card ≤ 5 * 2 ^ m := by
    have h2 := Nat.div_add_mod (3 * 2 ^ m) S.card
    have h4 : (3 * 2 ^ m / S.card + 1) * S.card = S.card * (3 * 2 ^ m / S.card) + S.card := by ring
    omega
  have hnat : L.length * S.card ≤ 5 * ((m + 1) * 2 ^ m) := by
    calc L.length * S.card ≤ ((m + 1) * (3 * 2 ^ m / S.card + 1)) * S.card :=
          Nat.mul_le_mul_right _ hLlen
      _ = (m + 1) * ((3 * 2 ^ m / S.card + 1) * S.card) := by ring
      _ ≤ (m + 1) * (5 * 2 ^ m) := Nat.mul_le_mul_left _ hqs
      _ = 5 * ((m + 1) * 2 ^ m) := by ring
  have hreal : ((L.length * S.card : ℕ) : ℝ) ≤ ((5 * ((m + 1) * 2 ^ m) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hreal
  have hpos : (0 : ℝ) ≤ ((m : ℝ) + 1) * 2 ^ m := by positivity
  nlinarith

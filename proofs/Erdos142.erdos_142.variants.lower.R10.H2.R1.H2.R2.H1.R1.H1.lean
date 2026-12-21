import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R2_H1_R1
import Mathlib

/-!
Greedy covering by translates. Some translate covers a share `card S / card Tset` of any
uncovered set (double counting). So `q` translates with `card Tset ≤ q * card S` cover half of
it, and `(log₂ N + 1) * q` translates cover `Icc 1 N`. Each colour class lies in one translate
of `A`, and a translate of a progression-free set is progression-free.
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

theorem OMA.Cov.translate_free (A : Set ℕ) (k : ℕ) (hA : A.IsAPOfLengthFree k) (t : ℤ)
    (B : Set ℕ) (hB : ∀ x ∈ B, ∃ y ∈ A, (y : ℤ) = x + t) : B.IsAPOfLengthFree k := by
  intro s hs hAP
  obtain ⟨a', d', hcard, heq⟩ := hAP
  by_contra hk1
  push Not at hk1
  have hval : ∀ x ∈ s, 0 ≤ (x : ℤ) + t ∧ ((x : ℤ) + t).toNat ∈ A := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hB x (hs hx)
    have h0 : 0 ≤ (x : ℤ) + t := by omega
    have h1 : ((x : ℤ) + t).toNat = y := by omega
    exact ⟨h0, h1 ▸ hy⟩
  have ha' : a' ∈ s := by
    rw [heq]
    exact ⟨0, by exact_mod_cast lt_trans zero_lt_one hk1, by simp⟩
  have hinj : Set.InjOn (fun x : ℕ => ((x : ℤ) + t).toNat) s := by
    intro x hx y hy hxy
    have h1 := (hval x hx).1
    have h2 := (hval y hy).1
    have h3 : ((x : ℤ) + t).toNat = ((y : ℤ) + t).toNat := hxy
    omega
  have hsub : (fun x : ℕ => ((x : ℤ) + t).toNat) '' s ⊆ A := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hval x hx).2
  have h0 := (hval a' ha').1
  have key : ∀ n : ℕ, (((a' + n • d' : ℕ) : ℤ) + t).toNat = ((a' : ℤ) + t).toNat + n • d' := by
    intro n
    rw [smul_eq_mul]
    generalize n * d' = w
    push_cast
    omega
  have hAP' : ((fun x : ℕ => ((x : ℤ) + t).toNat) '' s).IsAPOfLength k := by
    refine ⟨((a' : ℤ) + t).toNat, d', ?_, ?_⟩
    · rw [ENat.card_image_of_injOn hinj]
      exact hcard
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [heq] at hx
        obtain ⟨n, hn, rfl⟩ := hx
        exact ⟨n, hn, (key n).symm⟩
      · rintro ⟨n, hn, rfl⟩
        refine ⟨a' + n • d', ?_, key n⟩
        rw [heq]
        exact ⟨n, hn, rfl⟩
  exact absurd (hA _ hsub hAP') (not_le.mpr hk1)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R2_H1_R1.H1 := by
  intro k N A hN hAne hAsub hfree
  have hAb : ∀ y ∈ A, 1 ≤ y ∧ y ≤ N := fun y hy => Finset.mem_Icc.mp (hAsub hy)
  have hAcard : A.card ≤ N := by simpa using Finset.card_le_card hAsub
  have hs : 0 < A.card := Finset.card_pos.mpr hAne
  have hfull : ∀ x ∈ Finset.Icc 1 N, ∀ y ∈ A, (y : ℤ) - x ∈
      (Finset.range (2 * N)).image (fun i : ℕ => (i : ℤ) - N) := by
    intro x hx y hy
    have hx' := Finset.mem_Icc.mp hx
    have hy' := hAb y hy
    refine Finset.mem_image.mpr ⟨y + N - x, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have h2 := Nat.div_add_mod (2 * N + A.card - 1) A.card
  have h3 := Nat.mod_lt (2 * N + A.card - 1) hs
  have h4 : ((2 * N + A.card - 1) / A.card) * A.card = A.card * ((2 * N + A.card - 1) / A.card) :=
    Nat.mul_comm _ _
  have hTcard : ((Finset.range (2 * N)).image (fun i : ℕ => (i : ℤ) - N)).card
      ≤ ((2 * N + A.card - 1) / A.card) * A.card := by
    have h1 : ((Finset.range (2 * N)).image (fun i : ℕ => (i : ℤ) - N)).card ≤ 2 * N := by
      simpa using Finset.card_image_le (s := Finset.range (2 * N)) (f := fun i : ℕ => (i : ℤ) - N)
    omega
  have hqpos : 0 < (2 * N + A.card - 1) / A.card := by
    rcases Nat.eq_zero_or_pos ((2 * N + A.card - 1) / A.card) with h | h
    · rw [h, Nat.mul_zero] at h2
      omega
    · exact h
  have hpow := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have hlt := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) N
  have hLg : 1 ≤ Nat.log 2 N := Nat.log_pos (by norm_num) hN
  obtain ⟨L, hLlen, hcov⟩ := OMA.Cov.cover A _ (Finset.Icc 1 N) hAne hfull
    ((2 * N + A.card - 1) / A.card) hqpos hTcard (Nat.log 2 N + 1) (Finset.Icc 1 N) (subset_refl _)
    (by simpa using hlt)
  have hLpos : 0 < L.length := by
    obtain ⟨t, ht, _⟩ := hcov 1 (Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩)
    exact List.length_pos_of_mem ht
  have hcov' : ∀ x : ℕ, ∃ i : Fin L.length,
      x ∈ Finset.Icc 1 N → ∃ y ∈ A, (y : ℤ) = x + L.get i := by
    intro x
    by_cases hx : x ∈ Finset.Icc 1 N
    · obtain ⟨t, ht, hy⟩ := hcov x hx
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ht
      exact ⟨i, fun _ => hy⟩
    · exact ⟨⟨0, hLpos⟩, fun h => absurd h hx⟩
  choose c hc using hcov'
  refine ⟨L.length, c, ?_, ?_⟩
  · intro j
    apply OMA.Cov.translate_free (A : Set ℕ) k hfree (L.get j)
    rintro x ⟨hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hc x hx
    exact ⟨y, hy, hyx⟩
  · have hqs : ((2 * N + A.card - 1) / A.card) * A.card + 1 ≤ 3 * N := by omega
    have hnat : L.length * A.card + (Nat.log 2 N + 1) ≤ (Nat.log 2 N + 1) * (3 * N) := by
      calc L.length * A.card + (Nat.log 2 N + 1)
          ≤ ((Nat.log 2 N + 1) * ((2 * N + A.card - 1) / A.card)) * A.card + (Nat.log 2 N + 1) :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ hLlen) _
        _ = (Nat.log 2 N + 1) * (((2 * N + A.card - 1) / A.card) * A.card + 1) := by ring
        _ ≤ (Nat.log 2 N + 1) * (3 * N) := Nat.mul_le_mul_left _ hqs
    have hreal : ((L.length * A.card + (Nat.log 2 N + 1) : ℕ) : ℝ)
        ≤ (((Nat.log 2 N + 1) * (3 * N) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hreal
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hl2 := Real.log_two_gt_d9
    have hlogN : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
      rw [← Real.log_pow]
      apply Real.log_le_log (by positivity)
      exact_mod_cast hpow
    have hLg' : (1 : ℝ) ≤ (Nat.log 2 N : ℝ) := by exact_mod_cast hLg
    have hlogN' : (Nat.log 2 N : ℝ) * 0.693 ≤ Real.log N := by nlinarith
    rw [← mul_div_assoc, div_le_iff₀ hNpos]
    by_cases hL1 : Nat.log 2 N = 1
    · rw [hL1] at hlt hreal hlogN'
      have hN3 : (N : ℝ) ≤ 3 := by
        have : N ≤ 3 := by norm_num at hlt; omega
        exact_mod_cast this
      norm_num at hreal hlogN'
      have hprod : (N : ℝ) * 0.693 ≤ Real.log N * N := by nlinarith
      nlinarith
    · have hL2 : (2 : ℝ) ≤ (Nat.log 2 N : ℝ) := by
        have : 2 ≤ Nat.log 2 N := by omega
        exact_mod_cast this
      have h8 : 3 * (Nat.log 2 N : ℝ) + 3 ≤ 8 * Real.log N := by nlinarith
      have hprod := mul_le_mul_of_nonneg_right h8 hNpos.le
      nlinarith

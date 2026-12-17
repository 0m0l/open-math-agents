-- Credit: @longvvy
import OMAReductions.R_SteinerSystems_large_steiner_systems_R2

/-!
# Wilson–Graver–Jurkat Integral Signed `t`-Design Theorem

We prove `OMA.R_SteinerSystems_large_steiner_systems_R2.H1`: whenever `t < k`, `k + t ≤ n`, and
`∀ i ≤ t, (k - i).choose (t - i) ∣ (n - i).choose (t - i)`, there exists an integral weight
function `w : Finset (Fin n) → ℤ` whose sum over all `k`-subsets containing any fixed `t`-subset
equals `1`.

More generally, we prove Wilson's (1973) / Graver–Jurkat's (1973) characterization of the integer
image of the subset inclusion operator `W_{t, k}(X)` for any `X : Finset α` with `|X| = n`,
`t ≤ k`, and `k + t ≤ n`: an integral function `f` on `t`-subsets of `X` lies in the integer
image of `W_{t, k}(X)` whenever `((k - i).choose (t - i) : ℤ)` divides the sum of `f` over all
`t`-subsets containing `I`, for every `i ≤ t` and every `i`-subset `I ⊆ X`.

The proof proceeds by induction on `n = |X|`:
- Base cases `t = 0` and `t = k` are immediate.
- Boundary case `n = k + t` is solved directly by exact integer Möbius inversion on complements
  `u(S) = ∑_{J ⊆ S} (-1)^|J| · (F(J) / C(k - |J|, t - |J|))`, `w(B) = u(X \ B)`.
- Inductive step `k + t < n` removes an element `x₀ ∈ X`, solves the `(n - 1, k - 1, t - 1)`
  system for blocks containing `x₀`, subtracts its contribution from `f` on `X \ {x₀}`, verifies
  the divisibility conditions for `(n - 1, k, t)` via Pascal's identity, and solves the residual
  system for blocks avoiding `x₀`.
-/

open Finset

namespace WilsonSigned

/-- Alternating sum over the powerset of a finite set. -/
private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (A : Finset α) :
    (∑ J ∈ A.powerset, (-1 : ℤ) ^ J.card) = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have h1 : (∑ J ∈ s.powerset, (-1 : ℤ) ^ (insert a J).card) =
            - (∑ J ∈ s.powerset, (-1 : ℤ) ^ J.card) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro J hJ
          have haJ : a ∉ J := fun h => ha (Finset.mem_powerset.mp hJ h)
          rw [Finset.card_insert_of_notMem haJ, pow_succ]
          ring
        rw [h1, add_neg_cancel, if_neg (Finset.insert_ne_empty a s)]
      · intro J₁ hJ₁ J₂ hJ₂ hEq
        have ha1 : a ∉ J₁ := fun h => ha (Finset.mem_powerset.mp hJ₁ h)
        have ha2 : a ∉ J₂ := fun h => ha (Finset.mem_powerset.mp hJ₂ h)
        have := congrArg (fun t => t.erase a) hEq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    · rw [Finset.disjoint_left]
      intro J hJs hJimg
      rcases Finset.mem_image.mp hJimg with ⟨K, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hJs (Finset.mem_insert_self a K))

/-- Number of `m`-subsets of `S` containing a fixed subset `I ⊆ S` (`|I| ≤ m`). -/
private lemma card_powersetCard_filter_subset {α : Type*} [DecidableEq α]
    (S I : Finset α) (hI : I ⊆ S) (m : ℕ) (hm : I.card ≤ m) :
    ((S.powersetCard m).filter (I ⊆ ·)).card = (S.card - I.card).choose (m - I.card) := by
  rw [← Finset.card_sdiff_of_subset hI, ← Finset.card_powersetCard]
  apply Finset.card_bij (fun T _ => T \ I)
  · intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hTm, hIT⟩
    rcases Finset.mem_powersetCard.mp hTm with ⟨hTS, hTc⟩
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.sdiff_subset_sdiff hTS (Subset.refl I), ?_⟩
    rw [Finset.card_sdiff_of_subset hIT, hTc]
  · intro T₁ hT₁ T₂ hT₂ hEq
    have h1 : I ⊆ T₁ := (Finset.mem_filter.mp hT₁).2
    have h2 : I ⊆ T₂ := (Finset.mem_filter.mp hT₂).2
    rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, hEq]
  · intro U hU
    rcases Finset.mem_powersetCard.mp hU with ⟨hUS, hUc⟩
    have hdisj : Disjoint U I := Finset.disjoint_left.mpr fun a ha => (Finset.mem_sdiff.mp (hUS ha)).2
    refine ⟨U ∪ I, ?_, Finset.union_sdiff_cancel_right hdisj⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.union_subset (hUS.trans Finset.sdiff_subset) hI, ?_⟩, Finset.subset_union_right⟩
    rw [Finset.card_union_of_disjoint hdisj, hUc]
    omega

/-- Double-counting: summing `W_{m, r}(X) w` over all `m`-subsets containing `I` multiplies each
`r`-subset `B ⊇ I` by `C(r - |I|, m - |I|)`. -/
private lemma sum_inclusion_filter {α : Type*} [DecidableEq α]
    (X I : Finset α) (r m : ℕ) (hm : I.card ≤ m) (w : Finset α → ℤ) :
    (∑ R ∈ (X.powersetCard m).filter (I ⊆ ·),
        ∑ B ∈ (X.powersetCard r).filter (R ⊆ ·), w B) =
      ((r - I.card).choose (m - I.card) : ℤ) *
        ∑ B ∈ (X.powersetCard r).filter (I ⊆ ·), w B := by
  have hswap :
      (∑ R ∈ (X.powersetCard m).filter (I ⊆ ·),
          ∑ B ∈ (X.powersetCard r).filter (R ⊆ ·), w B) =
        ∑ B ∈ (X.powersetCard r).filter (I ⊆ ·),
          ∑ R ∈ (B.powersetCard m).filter (I ⊆ ·), w B := by
    trans (∑ R ∈ (X.powersetCard m).filter (I ⊆ ·),
        ∑ B ∈ (X.powersetCard r).filter (I ⊆ ·), if R ⊆ B then w B else 0)
    · apply Finset.sum_congr rfl
      intro R hR
      have hIR : I ⊆ R := (Finset.mem_filter.mp hR).2
      rw [Finset.sum_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro B _
      by_cases hRB : R ⊆ B
      · simp [hRB, hIR.trans hRB]
      · simp [hRB]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro B hB
      rcases Finset.mem_filter.mp hB with ⟨hBr, _⟩
      have hBX : B ⊆ X := (Finset.mem_powersetCard.mp hBr).1
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext R
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨⟨_, hRm⟩, hIR⟩, hRB⟩
        exact ⟨⟨hRB, hRm⟩, hIR⟩
      · rintro ⟨⟨hRB, hRm⟩, hIR⟩
        exact ⟨⟨⟨hRB.trans hBX, hRm⟩, hIR⟩, hRB⟩
  rw [hswap, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B hB
  rcases Finset.mem_filter.mp hB with ⟨hBr, hIB⟩
  have hBc : B.card = r := (Finset.mem_powersetCard.mp hBr).2
  rw [Finset.sum_const, nsmul_eq_mul, card_powersetCard_filter_subset B I hIB m hm, hBc]

/-- Sum over `m`-subsets of `X` containing `x₀` and `I'` (`x₀ ∉ I'`) equals sum over
`(m - 1)`-subsets of `X.erase x₀` containing `I'`. -/
private lemma sum_powersetCard_insert_mem {α : Type*} [DecidableEq α]
    (X I' : Finset α) (x₀ : α) (hx₀ : x₀ ∈ X) (hxI : x₀ ∉ I') (m : ℕ) (hm : 1 ≤ m)
    (g : Finset α → ℤ) :
    (∑ T ∈ (X.powersetCard m).filter (fun T => I' ⊆ T ∧ x₀ ∈ T), g T) =
      ∑ T' ∈ ((X.erase x₀).powersetCard (m - 1)).filter (I' ⊆ ·), g (insert x₀ T') := by
  symm
  apply Finset.sum_bij (fun T' _ => insert x₀ T')
  · intro T' hT'
    rcases Finset.mem_filter.mp hT' with ⟨hTm, hIT'⟩
    rcases Finset.mem_powersetCard.mp hTm with ⟨hTX', hTc⟩
    have hxT' : x₀ ∉ T' := fun h => (Finset.mem_erase.mp (hTX' h)).1 rfl
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.insert_subset hx₀ (hTX'.trans (Finset.erase_subset _ _)), ?_⟩,
      hIT'.trans (Finset.subset_insert _ _), Finset.mem_insert_self _ _⟩
    rw [Finset.card_insert_of_notMem hxT', hTc]
    omega
  · intro T₁ hT₁ T₂ hT₂ hEq
    have h1 : x₀ ∉ T₁ := fun h =>
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT₁).1).1 h)).1 rfl
    have h2 : x₀ ∉ T₂ := fun h =>
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT₂).1).1 h)).1 rfl
    have := congrArg (fun t => t.erase x₀) hEq
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  · intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hTm, hIT, hxT⟩
    rcases Finset.mem_powersetCard.mp hTm with ⟨hTX, hTc⟩
    refine ⟨T.erase x₀, ?_, Finset.insert_erase hxT⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.erase_subset_erase x₀ hTX, ?_⟩, ?_⟩
    · rw [Finset.card_erase_of_mem hxT, hTc]
    · intro a ha
      exact Finset.mem_erase.mpr ⟨fun h => hxI (h ▸ ha), hIT ha⟩
  · intro _ _; rfl

/-- Boundary case `n = k + t` of Wilson–Graver–Jurkat via exact integer Möbius inversion. -/
private lemma wilson_boundary {α : Type*} [DecidableEq α]
    (X : Finset α) (k t : ℕ) (hn : X.card = k + t)
    (f : Finset α → ℤ)
    (hdvd : ∀ i ≤ t, ∀ I ∈ X.powersetCard i,
      ((k - i).choose (t - i) : ℤ) ∣ ∑ R ∈ (X.powersetCard t).filter (I ⊆ ·), f R) :
    ∃ w : Finset α → ℤ, ∀ R ∈ X.powersetCard t,
      (∑ B ∈ (X.powersetCard k).filter (R ⊆ ·), w B) = f R := by
  let F : Finset α → ℤ := fun I => ∑ R ∈ (X.powersetCard t).filter (I ⊆ ·), f R
  let G : Finset α → ℤ := fun I => F I / ((k - I.card).choose (t - I.card) : ℤ)
  have hmulG : ∀ I ⊆ X, I.card ≤ t →
      ((k - I.card).choose (t - I.card) : ℤ) * G I = F I := by
    intro I hIX hIt
    exact Int.mul_ediv_cancel' (hdvd I.card hIt I (Finset.mem_powersetCard.mpr ⟨hIX, rfl⟩))
  let u : Finset α → ℤ := fun S => ∑ J ∈ S.powerset, (-1 : ℤ) ^ J.card * G J
  let w : Finset α → ℤ := fun B => u (X \ B)
  refine ⟨w, fun R hR => ?_⟩
  rcases Finset.mem_powersetCard.mp hR with ⟨hRX, hRc⟩
  -- Step 1: biject B ↦ X \ B from {B ∈ X.powersetCard k | R ⊆ B} to (X \ R).powersetCard t
  have hcomp :
      (∑ B ∈ (X.powersetCard k).filter (R ⊆ ·), w B) =
        ∑ S ∈ (X \ R).powersetCard t, u S := by
    apply Finset.sum_bij (fun B _ => X \ B)
    · intro B hB
      rcases Finset.mem_filter.mp hB with ⟨hBk, hRB⟩
      rcases Finset.mem_powersetCard.mp hBk with ⟨hBX, hBc⟩
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff (Subset.refl X) hRB, ?_⟩
      rw [Finset.card_sdiff_of_subset hBX, hn, hBc]
      omega
    · intro B₁ hB₁ B₂ hB₂ hEq
      have h1 : B₁ ⊆ X := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB₁).1).1
      have h2 : B₂ ⊆ X := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB₂).1).1
      rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, hEq]
    · intro S hS
      rcases Finset.mem_powersetCard.mp hS with ⟨hSXR, hSc⟩
      have hSX : S ⊆ X := hSXR.trans Finset.sdiff_subset
      refine ⟨X \ S, ?_, Finset.sdiff_sdiff_eq_self hSX⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.sdiff_subset, ?_⟩, ?_⟩
      · rw [Finset.card_sdiff_of_subset hSX, hn, hSc]; omega
      · intro a ha
        exact Finset.mem_sdiff.mpr ⟨hRX ha, fun haS => (Finset.mem_sdiff.mp (hSXR haS)).2 ha⟩
    · intro _ _; rfl
  rw [hcomp]
  -- Step 2: expand u S and swap sums over S ∈ (X \ R).powersetCard t and J ⊆ X \ R with |J| ≤ t
  have hXR_card : (X \ R).card = k := by
    rw [Finset.card_sdiff_of_subset hRX, hn, hRc]; omega
  have hstep2 :
      (∑ S ∈ (X \ R).powersetCard t, u S) =
        ∑ J ∈ (X \ R).powerset.filter (fun J => J.card ≤ t), (-1 : ℤ) ^ J.card * F J := by
    dsimp only [u]
    trans (∑ S ∈ (X \ R).powersetCard t,
        ∑ J ∈ (X \ R).powerset.filter (fun J => J.card ≤ t),
          if J ⊆ S then (-1 : ℤ) ^ J.card * G J else 0)
    · apply Finset.sum_congr rfl
      intro S hS
      rcases Finset.mem_powersetCard.mp hS with ⟨hSXR, hSc⟩
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext J
      simp only [Finset.mem_powerset, Finset.mem_filter]
      constructor
      · intro hJS
        exact ⟨⟨hJS.trans hSXR, (Finset.card_le_card hJS).trans_eq hSc⟩, hJS⟩
      · rintro ⟨_, hJS⟩
        exact hJS
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro J hJ
      rcases Finset.mem_filter.mp hJ with ⟨hJpow, hJt⟩
      have hJXR : J ⊆ X \ R := Finset.mem_powerset.mp hJpow
      have hJX : J ⊆ X := hJXR.trans Finset.sdiff_subset
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        card_powersetCard_filter_subset (X \ R) J hJXR t hJt, hXR_card]
      have hG := hmulG J hJX hJt
      calc
        ((k - J.card).choose (t - J.card) : ℤ) * ((-1 : ℤ) ^ J.card * G J)
            = (-1 : ℤ) ^ J.card * (((k - J.card).choose (t - J.card) : ℤ) * G J) := by ring
        _ = (-1 : ℤ) ^ J.card * F J := by rw [hG]
  rw [hstep2]
  -- Step 3: expand F J and swap sums over J and T ∈ X.powersetCard t
  have hstep3 :
      (∑ J ∈ (X \ R).powerset.filter (fun J => J.card ≤ t), (-1 : ℤ) ^ J.card * F J) =
        ∑ T ∈ X.powersetCard t, (∑ J ∈ (T \ R).powerset, (-1 : ℤ) ^ J.card) * f T := by
    dsimp only [F]
    trans (∑ J ∈ (X \ R).powerset.filter (fun J => J.card ≤ t),
        ∑ T ∈ X.powersetCard t, if J ⊆ T then (-1 : ℤ) ^ J.card * f T else 0)
    · apply Finset.sum_congr rfl
      intro J _
      rw [Finset.mul_sum, Finset.sum_filter]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro T hT
      rcases Finset.mem_powersetCard.mp hT with ⟨hTX, hTc⟩
      rw [Finset.sum_mul, ← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext J
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨hJXR, _⟩, hJT⟩
        intro a ha
        exact Finset.mem_sdiff.mpr ⟨hJT ha, (Finset.mem_sdiff.mp (hJXR ha)).2⟩
      · intro hJTR
        have hJT : J ⊆ T := hJTR.trans Finset.sdiff_subset
        refine ⟨⟨?_, (Finset.card_le_card hJT).trans_eq hTc⟩, hJT⟩
        exact Finset.sdiff_subset_sdiff hTX (Subset.refl R) |> hJTR.trans
  rw [hstep3]
  -- Step 4: collapse via sum_powerset_neg_one_pow
  have hcollapse :
      (∑ T ∈ X.powersetCard t, (∑ J ∈ (T \ R).powerset, (-1 : ℤ) ^ J.card) * f T) =
        ∑ T ∈ X.powersetCard t, if T = R then f T else 0 := by
    apply Finset.sum_congr rfl
    intro T hT
    rw [sum_powerset_neg_one_pow]
    have hTc : T.card = t := (Finset.mem_powersetCard.mp hT).2
    have hiff : T \ R = ∅ ↔ T = R := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun h => Finset.eq_of_subset_of_card_le h (by omega), fun h => h ▸ Subset.refl R⟩
    by_cases hTR : T = R
    · rw [if_pos (hiff.mpr hTR), if_pos hTR, one_mul]
    · rw [if_neg (mt hiff.mp hTR), if_neg hTR, zero_mul]
  rw [hcollapse, Finset.sum_ite_eq']
  simp [hR]

/-- Full Wilson–Graver–Jurkat theorem by induction on `n = |X|`. -/
private lemma wilson_signed {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (X : Finset α), X.card = n →
    ∀ (k t : ℕ), t ≤ k → k + t ≤ n →
    ∀ (f : Finset α → ℤ),
      (∀ i ≤ t, ∀ I ∈ X.powersetCard i,
        ((k - i).choose (t - i) : ℤ) ∣ ∑ R ∈ (X.powersetCard t).filter (I ⊆ ·), f R) →
      ∃ w : Finset α → ℤ, ∀ R ∈ X.powersetCard t,
        (∑ B ∈ (X.powersetCard k).filter (R ⊆ ·), w B) = f R := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X hXn k t htk hkt_le f hdvd
    -- Base case 1: t = 0
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · obtain ⟨B₀, hB₀X, hB₀c⟩ := Finset.exists_subset_card_eq (show k ≤ X.card by omega)
      have hB₀ : B₀ ∈ X.powersetCard k := Finset.mem_powersetCard.mpr ⟨hB₀X, hB₀c⟩
      refine ⟨fun B => if B = B₀ then f ∅ else 0, fun R hR => ?_⟩
      have hR0 : R = ∅ := Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp hR).2
      subst hR0
      have hfilt : (X.powersetCard k).filter ((∅ : Finset α) ⊆ ·) = X.powersetCard k := by
        ext B; simp
      rw [hfilt, Finset.sum_ite_eq', if_pos hB₀]
    -- Base case 2: t = k
    by_cases hteqk : t = k
    · subst hteqk
      refine ⟨f, fun R hR => ?_⟩
      have hfilt : (X.powersetCard t).filter (R ⊆ ·) = {R} := by
        ext B
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, hBc⟩, hRB⟩
          exact (Finset.eq_of_subset_of_card_le hRB (by rw [(Finset.mem_powersetCard.mp hR).2, hBc])).symm
        · rintro rfl
          exact ⟨Finset.mem_powersetCard.mp hR, Subset.refl _⟩
      rw [hfilt, Finset.sum_singleton]
    have ht_lt_k : t < k := lt_of_le_of_ne htk hteqk
    -- Boundary case: n = k + t
    by_cases hbd : n = k + t
    · exact wilson_boundary X k t (hXn.trans hbd) f hdvd
    have hkt_lt_n : k + t < n := lt_of_le_of_ne hkt_le (Ne.symm hbd)
    -- Inductive step: k + t < n, remove one element x₀ ∈ X
    have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x₀, hx₀⟩ := hXne
    let X' : Finset α := X.erase x₀
    have hX'c : X'.card = n - 1 := by rw [Finset.card_erase_of_mem hx₀, hXn]
    -- Subproblem 1: (n - 1, k - 1, t - 1) on X' for f₁(R') = f(insert x₀ R')
    let f₁ : Finset α → ℤ := fun R' => f (insert x₀ R')
    have hdvd₁ : ∀ i ≤ t - 1, ∀ I' ∈ X'.powersetCard i,
        (((k - 1) - i).choose ((t - 1) - i) : ℤ) ∣
          ∑ R' ∈ (X'.powersetCard (t - 1)).filter (I' ⊆ ·), f₁ R' := by
      intro i hi I' hI'
      rcases Finset.mem_powersetCard.mp hI' with ⟨hI'X', hI'c⟩
      have hxI' : x₀ ∉ I' := fun h => (Finset.mem_erase.mp (hI'X' h)).1 rfl
      let I : Finset α := insert x₀ I'
      have hI : I ∈ X.powersetCard (i + 1) := by
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.insert_subset hx₀ (hI'X'.trans (Finset.erase_subset _ _)), ?_⟩
        rw [Finset.card_insert_of_notMem hxI', hI'c]
      have hsum_eq :
          (∑ R' ∈ (X'.powersetCard (t - 1)).filter (I' ⊆ ·), f₁ R') =
            ∑ R ∈ (X.powersetCard t).filter (I ⊆ ·), f R := by
        rw [← sum_powersetCard_insert_mem X I' x₀ hx₀ hxI' t ht_pos f]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext R
        simp only [Finset.mem_filter, I, Finset.insert_subset_iff]
        tauto
      rw [hsum_eq]
      have hki : (k - 1) - i = k - (i + 1) := by omega
      have hti : (t - 1) - i = t - (i + 1) := by omega
      rw [hki, hti]
      exact hdvd (i + 1) (by omega) I hI
    obtain ⟨w₁, hw₁⟩ :=
      ih (n - 1) (by omega) X' hX'c (k - 1) (t - 1) (by omega) (by omega) f₁ hdvd₁
    -- Subproblem 2: (n - 1, k, t) on X' for residual f₀
    let f₀ : Finset α → ℤ := fun R =>
      f R - ∑ B' ∈ (X'.powersetCard (k - 1)).filter (R ⊆ ·), w₁ B'
    have hdvd₀ : ∀ i ≤ t, ∀ I ∈ X'.powersetCard i,
        ((k - i).choose (t - i) : ℤ) ∣
          ∑ R ∈ (X'.powersetCard t).filter (I ⊆ ·), f₀ R := by
      intro i hi I hI
      by_cases hit : i = t
      · subst hit; simp
      have hi_lt : i < t := lt_of_le_of_ne hi hit
      rcases Finset.mem_powersetCard.mp hI with ⟨hIX', hIc⟩
      have hxI : x₀ ∉ I := fun h => (Finset.mem_erase.mp (hIX' h)).1 rfl
      have hIX : I ⊆ X := hIX'.trans (Finset.erase_subset _ _)
      -- Split ∑_{R ⊆ X, I ⊆ R} f R by x₀ ∈ R vs x₀ ∉ R
      have hsplit :
          (∑ R ∈ (X.powersetCard t).filter (I ⊆ ·), f R) =
            (∑ R ∈ (X'.powersetCard t).filter (I ⊆ ·), f R) +
              (∑ R' ∈ (X'.powersetCard (t - 1)).filter (I ⊆ ·), f₁ R') := by
        rw [← Finset.sum_filter_add_sum_filter_not ((X.powersetCard t).filter (I ⊆ ·)) (fun R => x₀ ∈ R)]
        rw [add_comm]
        congr 1
        · apply Finset.sum_congr _ (fun _ _ => rfl)
          ext R
          simp only [Finset.mem_filter, Finset.mem_powersetCard, X']
          constructor
          · rintro ⟨⟨⟨hRX, hRc⟩, hIR⟩, hxR⟩
            refine ⟨⟨fun a ha => Finset.mem_erase.mpr ⟨fun h => hxR (h ▸ ha), hRX ha⟩, hRc⟩, hIR⟩
          · rintro ⟨⟨hRX', hRc⟩, hIR⟩
            refine ⟨⟨⟨hRX'.trans (Finset.erase_subset _ _), hRc⟩, hIR⟩, ?_⟩
            intro hxR
            exact (Finset.mem_erase.mp (hRX' hxR)).1 rfl
        · rw [← sum_powersetCard_insert_mem X I x₀ hx₀ hxI t ht_pos f]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext R
          simp only [Finset.mem_filter]
          tauto
      -- Evaluate ∑_{R' ∈ X'.powersetCard (t-1), I ⊆ R'} f₁ R' using hw₁ and sum_inclusion_filter
      have hsum1 :
          (∑ R' ∈ (X'.powersetCard (t - 1)).filter (I ⊆ ·), f₁ R') =
            (((k - 1) - i).choose ((t - 1) - i) : ℤ) *
              ∑ B' ∈ (X'.powersetCard (k - 1)).filter (I ⊆ ·), w₁ B' := by
        have h1 :
            (∑ R' ∈ (X'.powersetCard (t - 1)).filter (I ⊆ ·), f₁ R') =
              ∑ R' ∈ (X'.powersetCard (t - 1)).filter (I ⊆ ·),
                ∑ B' ∈ (X'.powersetCard (k - 1)).filter (R' ⊆ ·), w₁ B' := by
          apply Finset.sum_congr rfl
          intro R' hR'
          exact (hw₁ R' (Finset.mem_filter.mp hR').1).symm
        rw [h1, sum_inclusion_filter X' I (k - 1) (t - 1) (by omega) w₁, hIc]
      -- Evaluate ∑_{R ∈ X'.powersetCard t, I ⊆ R} ∑_{B' ⊇ R} w₁ B'
      have hsum2 :
          (∑ R ∈ (X'.powersetCard t).filter (I ⊆ ·),
              ∑ B' ∈ (X'.powersetCard (k - 1)).filter (R ⊆ ·), w₁ B') =
            (((k - 1) - i).choose (t - i) : ℤ) *
              ∑ B' ∈ (X'.powersetCard (k - 1)).filter (I ⊆ ·), w₁ B' := by
        rw [sum_inclusion_filter X' I (k - 1) t (by omega) w₁, hIc]
      -- Combine via Pascal's identity
      have hpascal :
          ((k - 1) - i).choose ((t - 1) - i) + ((k - 1) - i).choose (t - i) =
            (k - i).choose (t - i) := by
        have hk1 : k - i = ((k - 1) - i) + 1 := by omega
        have ht1 : t - i = ((t - 1) - i) + 1 := by omega
        rw [hk1, ht1, Nat.choose_succ_succ]
      have htot :
          (∑ R ∈ (X'.powersetCard t).filter (I ⊆ ·), f₀ R) =
            (∑ R ∈ (X.powersetCard t).filter (I ⊆ ·), f R) -
              ((k - i).choose (t - i) : ℤ) *
                ∑ B' ∈ (X'.powersetCard (k - 1)).filter (I ⊆ ·), w₁ B' := by
        dsimp only [f₀]
        have hfp : ((k - i).choose (t - i) : ℤ) =
            (((k - 1) - i).choose ((t - 1) - i) : ℤ) + (((k - 1) - i).choose (t - i) : ℤ) := by
          exact_mod_cast hpascal.symm
        rw [Finset.sum_sub_distrib, hsum2, hfp, hsplit, hsum1]
        ring
      rw [htot]
      exact dvd_sub (hdvd i hi I (Finset.mem_powersetCard.mpr ⟨hIX, hIc⟩)) (dvd_mul_right _ _)
    obtain ⟨w₀, hw₀⟩ :=
      ih (n - 1) (by omega) X' hX'c k t htk (by omega) f₀ hdvd₀
    -- Combine w₁ (for x₀ ∈ B) and w₀ (for x₀ ∉ B)
    let w : Finset α → ℤ := fun B => if x₀ ∈ B then w₁ (B.erase x₀) else w₀ B
    refine ⟨w, fun R hR => ?_⟩
    rcases Finset.mem_powersetCard.mp hR with ⟨hRX, hRc⟩
    by_cases hxR : x₀ ∈ R
    · -- R contains x₀: every B ⊇ R contains x₀
      let R' : Finset α := R.erase x₀
      have hR' : R' ∈ X'.powersetCard (t - 1) := by
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.erase_subset_erase x₀ hRX, by rw [Finset.card_erase_of_mem hxR, hRc]⟩
      have hxR' : x₀ ∉ R' := Finset.notMem_erase x₀ R
      have hfilt_eq :
          (X.powersetCard k).filter (R ⊆ ·) =
            (X.powersetCard k).filter (fun B => R' ⊆ B ∧ x₀ ∈ B) := by
        ext B
        simp only [Finset.mem_filter, R']
        constructor
        · rintro ⟨hBk, hRB⟩
          exact ⟨hBk, (Finset.erase_subset _ _).trans hRB, hRB hxR⟩
        · rintro ⟨hBk, hR'B, hxB⟩
          refine ⟨hBk, ?_⟩
          rw [← Finset.insert_erase hxR]
          exact Finset.insert_subset hxB hR'B
      rw [hfilt_eq, sum_powersetCard_insert_mem X R' x₀ hx₀ hxR' k (by omega) w]
      have hcongr :
          (∑ B' ∈ (X'.powersetCard (k - 1)).filter (R' ⊆ ·), w (insert x₀ B')) =
            ∑ B' ∈ (X'.powersetCard (k - 1)).filter (R' ⊆ ·), w₁ B' := by
        apply Finset.sum_congr rfl
        intro B' hB'
        have hxB' : x₀ ∉ B' := fun h =>
          (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB').1).1 h)).1 rfl
        simp [w, Finset.erase_insert hxB']
      rw [hcongr, hw₁ R' hR']
      dsimp only [f₁, R']
      rw [Finset.insert_erase hxR]
    · -- R avoids x₀: split B ⊇ R by x₀ ∈ B vs x₀ ∉ B
      have hRX' : R ⊆ X' := fun a ha => Finset.mem_erase.mpr ⟨fun h => hxR (h ▸ ha), hRX ha⟩
      have hR' : R ∈ X'.powersetCard t := Finset.mem_powersetCard.mpr ⟨hRX', hRc⟩
      rw [← Finset.sum_filter_add_sum_filter_not ((X.powersetCard k).filter (R ⊆ ·)) (fun B => x₀ ∈ B)]
      have hpart1 :
          (∑ B ∈ ((X.powersetCard k).filter (R ⊆ ·)).filter (fun B => x₀ ∈ B), w B) =
            ∑ B' ∈ (X'.powersetCard (k - 1)).filter (R ⊆ ·), w₁ B' := by
        have hfeq :
            ((X.powersetCard k).filter (R ⊆ ·)).filter (fun B => x₀ ∈ B) =
              (X.powersetCard k).filter (fun B => R ⊆ B ∧ x₀ ∈ B) := by
          ext B; simp only [Finset.mem_filter]; tauto
        rw [hfeq, sum_powersetCard_insert_mem X R x₀ hx₀ hxR k (by omega) w]
        apply Finset.sum_congr rfl
        intro B' hB'
        have hxB' : x₀ ∉ B' := fun h =>
          (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB').1).1 h)).1 rfl
        simp [w, Finset.erase_insert hxB']
      have hpart2 :
          (∑ B ∈ ((X.powersetCard k).filter (R ⊆ ·)).filter (fun B => ¬ x₀ ∈ B), w B) =
            ∑ B ∈ (X'.powersetCard k).filter (R ⊆ ·), w₀ B := by
        have hfeq :
            ((X.powersetCard k).filter (R ⊆ ·)).filter (fun B => ¬ x₀ ∈ B) =
              (X'.powersetCard k).filter (R ⊆ ·) := by
          ext B
          simp only [Finset.mem_filter, Finset.mem_powersetCard, X']
          constructor
          · rintro ⟨⟨⟨hBX, hBc⟩, hRB⟩, hxB⟩
            exact ⟨⟨fun a ha => Finset.mem_erase.mpr ⟨fun h => hxB (h ▸ ha), hBX ha⟩, hBc⟩, hRB⟩
          · rintro ⟨⟨hBX', hBc⟩, hRB⟩
            refine ⟨⟨⟨hBX'.trans (Finset.erase_subset _ _), hBc⟩, hRB⟩, ?_⟩
            intro hxB
            exact (Finset.mem_erase.mp (hBX' hxB)).1 rfl
        rw [hfeq]
        apply Finset.sum_congr rfl
        intro B hB
        have hxB : x₀ ∉ B := fun h =>
          (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).1 h)).1 rfl
        simp [w, hxB]
      rw [hpart1, hpart2, hw₀ R hR']
      dsimp only [f₀]
      ring

end WilsonSigned

theorem OMA.solution : OMA.R_SteinerSystems_large_steiner_systems_R2.H1 := by
  intro n k t htk hkt_le hdiv
  obtain ⟨w, hw⟩ := WilsonSigned.wilson_signed n (Finset.univ : Finset (Fin n))
    (by simp) k t htk.le hkt_le (fun _ => 1) (fun i hi I hI => by
      rcases Finset.mem_powersetCard.mp hI with ⟨hIU, hIc⟩
      rw [Finset.sum_const, nsmul_eq_mul, mul_one,
        WilsonSigned.card_powersetCard_filter_subset _ I hIU t (hIc.symm ▸ hi),
        Finset.card_univ, Fintype.card_fin, hIc]
      exact_mod_cast hdiv i hi)
  exact ⟨w, fun R hR => hw R (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ R, hR⟩)⟩

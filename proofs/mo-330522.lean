import OMAStatements.S_mo_330522
import Mathlib

namespace OMA.S_mo_330522.Solution

open OMA.S_mo_330522

private lemma fin3 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

set_option maxHeartbeats 800000 in
private theorem matrixPart :
    ((∀ X Y, isGPrimeC X → isGPrimeC Y → isGPrimeC (lieBracket3 X Y)) ∧
      (∀ X, isGPrimeC X → isGPrimeC (sigmaSu21 X)) ∧
      isGPrimeC Z0 ∧
      (∀ X, isKC X → lieBracket3 Z0 X = 0) ∧
      (isGPrimeC (Emat 1 2) ∧ isPPlus (Emat 1 2)) ∧
      (isGPrimeC (Emat 2 1) ∧ isPMinus (Emat 2 1))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y ⟨_, x01, x02, x10, x20⟩ ⟨_, y01, y02, y10, y20⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [isSl3, lieBracket3, matMul3, x01, x02, x10, x20, y01, y02, y10, y20]; ring
  · intro X ⟨ht, x01, x02, x10, x20⟩
    change X 0 0 + X 1 1 + X 2 2 = 0 at ht
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [isSl3, sigmaSu21, sigJ, x01, x02, x10, x20]
    have hc := congrArg (starRingEnd ℂ) ht
    simp only [map_add, map_zero] at hc
    linear_combination -hc
  · norm_num [isGPrimeC, isSl3, Z0, Fin.ext_iff]
  · intro X ⟨_, x02, x12, x20, x21⟩
    funext i j
    rcases fin3 i with rfl | rfl | rfl <;> rcases fin3 j with rfl | rfl | rfl <;>
      norm_num [lieBracket3, matMul3, Z0, x02, x12, x20, x21, Fin.ext_iff]; ring
  · norm_num [isGPrimeC, isPPlus, isSl3, Emat, Fin.ext_iff]
  · norm_num [isGPrimeC, isPMinus, isSl3, Emat, Fin.ext_iff]

private lemma τAct_add_right (X : Mat3) (u v : ℕ →₀ ℂ) :
    τAct X (u + v) = τAct X u + τAct X v := by
  simp only [τAct]
  exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

private lemma τAct_single (X : Mat3) (k : ℕ) (c : ℂ) :
    τAct X (Finsupp.single k c) = c • τBasisAct X k := by
  simp [τAct, Finsupp.sum_single_index]

private def diagonal (X : Mat3) (m : ℕ) : ℂ :=
  3 * X 0 0 + (-2 - (m : ℂ)) * X 1 1 + (-1 + (m : ℂ)) * X 2 2

private def prev (u : ℕ →₀ ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => u n

private lemma τBasis_apply (X : Mat3) (c : ℂ) (k m : ℕ) :
    (c • τBasisAct X k) m = diagonal X m * (Finsupp.single k c) m +
        X 2 1 * (m : ℂ) * prev (Finsupp.single k c) m -
        X 1 2 * ((m : ℂ) + 1) * (Finsupp.single k c) (m + 1) := by
  cases k <;> cases m <;>
    simp only [τBasisAct, prev, diagonal, Finsupp.single_apply, Finsupp.coe_smul,
      Finsupp.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, add_zero, zero_add,
      Nat.add_right_cancel_iff] <;>
    split_ifs <;> (try omega) <;> subst_vars <;>
    first | contradiction | (push_cast; ring)

private lemma τAct_apply (X : Mat3) (u : ℕ →₀ ℂ) (m : ℕ) :
    τAct X u m = diagonal X m * u m + X 2 1 * (m : ℂ) * prev u m -
      X 1 2 * ((m : ℂ) + 1) * u (m + 1) := by
  induction u using Finsupp.induction with
  | zero => cases m <;> simp [τAct, prev]
  | single_add k c f _ _ ih =>
    rw [τAct_add_right, Finsupp.add_apply, ih, τAct_single, τBasis_apply]
    have hp : prev (Finsupp.single k c + f) m = prev (Finsupp.single k c) m + prev f m := by
      cases m <;> simp [prev]
    rw [hp]
    simp only [Finsupp.add_apply]
    ring

private lemma τIp_add_right (u v w : ℕ →₀ ℂ) : τIp u (v + w) = τIp u v + τIp u w := by
  simp only [τIp, Finsupp.coe_add, Pi.add_apply, mul_add]
  exact Finsupp.sum_add

private lemma τIp_add_left (u v w : ℕ →₀ ℂ) : τIp (u + v) w = τIp u w + τIp v w := by
  simp only [τIp]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [map_add, add_mul])

private lemma τIp_conj_symm (u v : ℕ →₀ ℂ) : τIp v u = starRingEnd ℂ (τIp u v) := by
  simp only [τIp, Finsupp.sum]
  rw [map_sum]
  have h1 : ∑ k ∈ v.support, starRingEnd ℂ (v k) * u k =
      ∑ k ∈ u.support ∪ v.support, starRingEnd ℂ (v k) * u k :=
    Finset.sum_subset Finset.subset_union_right fun k _ hk => by
      simp [Finsupp.notMem_support_iff.mp hk]
  have h2 : ∑ k ∈ u.support, starRingEnd ℂ (starRingEnd ℂ (u k) * v k) =
      ∑ k ∈ u.support ∪ v.support, starRingEnd ℂ (starRingEnd ℂ (u k) * v k) :=
    Finset.sum_subset Finset.subset_union_left fun k _ hk => by
      simp [Finsupp.notMem_support_iff.mp hk]
  rw [h1, h2]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, starRingEnd_self_apply, mul_comm]

private lemma τIp_single_left (k : ℕ) (c : ℂ) (v : ℕ →₀ ℂ) :
    τIp (Finsupp.single k c) v = starRingEnd ℂ c * v k := by
  simp [τIp, Finsupp.sum_single_index]

private lemma τIp_single_right (u : ℕ →₀ ℂ) (k : ℕ) (c : ℂ) :
    τIp u (Finsupp.single k c) = c * starRingEnd ℂ (u k) := by
  rw [τIp_conj_symm, τIp_single_left, map_mul, starRingEnd_self_apply, mul_comm]

private lemma τAct_skew_basis {X : Mat3} (hX : isGPrime X) (j k : ℕ) (a b : ℂ) :
    τIp (τAct X (Finsupp.single j a)) (Finsupp.single k b) =
      -τIp (Finsupp.single j a) (τAct X (Finsupp.single k b)) := by
  rcases hX with ⟨_, hsig⟩
  have h00 : starRingEnd ℂ (X 0 0) = -X 0 0 := by
    have := congr_fun (congr_fun hsig 0) 0
    simp [sigmaSu21, sigJ] at this
    linear_combination -this
  have h11 : starRingEnd ℂ (X 1 1) = -X 1 1 := by
    have := congr_fun (congr_fun hsig 1) 1
    simp [sigmaSu21, sigJ] at this
    linear_combination -this
  have h22 : starRingEnd ℂ (X 2 2) = -X 2 2 := by
    have := congr_fun (congr_fun hsig 2) 2
    simp [sigmaSu21, sigJ] at this
    linear_combination -this
  have h12 : starRingEnd ℂ (X 2 1) = X 1 2 := by
    simpa [sigmaSu21, sigJ] using congr_fun (congr_fun hsig 1) 2
  have h21 : starRingEnd ℂ (X 1 2) = X 2 1 := by
    simpa [sigmaSu21, sigJ] using congr_fun (congr_fun hsig 2) 1
  rw [τIp_single_right, τIp_single_left, τAct_apply, τAct_apply]
  rcases j with _ | j <;> rcases k with _ | k <;>
    simp only [prev, diagonal, Finsupp.single_apply, Nat.add_right_cancel_iff] <;>
    split_ifs <;> (try omega) <;> (try contradiction) <;> subst_vars <;>
    simp only [map_add, map_sub, map_mul, map_neg, map_natCast, map_ofNat, map_one, map_zero,
      h00, h11, h22, h12, h21, Nat.cast_add, Nat.cast_one, Nat.cast_zero] <;> ring

private lemma τAct_skew_left {X : Mat3} (hX : isGPrime X) (j : ℕ) (a : ℂ) (v : ℕ →₀ ℂ) :
    τIp (τAct X (Finsupp.single j a)) v = -τIp (Finsupp.single j a) (τAct X v) := by
  induction v using Finsupp.induction with
  | zero => simp [τIp, τAct, Finsupp.sum]
  | single_add k b g _ _ hg =>
    rw [τIp_add_right, τAct_add_right, τIp_add_right, neg_add, hg, τAct_skew_basis hX]

private lemma τAct_skew {X : Mat3} (hX : isGPrime X) (u v : ℕ →₀ ℂ) :
    τIp (τAct X u) v = -τIp u (τAct X v) := by
  induction u using Finsupp.induction with
  | zero => simp [τAct, τIp, Finsupp.sum]
  | single_add j a f _ _ hf =>
    rw [τAct_add_right, τIp_add_left, τIp_add_left, neg_add, hf, τAct_skew_left hX]

private lemma τHermitian : isHermitianIP τIp := by
  refine ⟨τIp_add_right, ?_, τIp_conj_symm, ?_⟩
  · intro u c v
    simp only [τIp, Finsupp.sum, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  · intro u
    have hu : τIp u u = ((∑ k ∈ u.support, Complex.normSq (u k) : ℝ) : ℂ) := by
      simp only [τIp, Finsupp.sum, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun k _ => by
        rw [mul_comm]
        exact Complex.mul_conj (u k)
    rw [hu]
    refine ⟨Complex.ofReal_im _, ?_, ?_⟩
    · rw [Complex.ofReal_re]
      exact Finset.sum_nonneg fun k _ => Complex.normSq_nonneg (u k)
    · constructor
      · intro h
        have hsum : ∑ k ∈ u.support, Complex.normSq (u k) = 0 := by
          simpa using congrArg Complex.re h
        have hz := (Finset.sum_eq_zero_iff_of_nonneg
          (fun k _ => Complex.normSq_nonneg (u k))).mp hsum
        ext k
        by_cases hk : k ∈ u.support
        · simpa using Complex.normSq_eq_zero.mp (hz k hk)
        · simpa using Finsupp.notMem_support_iff.mp hk
      · intro h
        simp [h]

set_option maxHeartbeats 1500000 in
private lemma τLie : isLieRepOn isGPrimeC τAct := by
  refine ⟨?_, ?_, fun X _ => τAct_add_right X, ?_, ?_⟩
  · intro X Y _ _ u
    ext m
    simp only [Finsupp.add_apply, τAct_apply, diagonal, Pi.add_apply]
    ring
  · intro c X _ u
    ext m
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, τAct_apply, diagonal]
    ring
  · intro X _ c u
    ext m
    cases m <;>
      simp [τAct_apply, prev, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] <;> ring
  · intro X Y ⟨_, x01, x02, x10, x20⟩ ⟨_, y01, y02, y10, y20⟩ u
    ext m
    rcases m with _ | _ | m <;>
      simp [τAct_apply, prev, diagonal, lieBracket3, matMul3,
        x01, x02, x10, x20, y01, y02, y10, y20, Nat.cast_succ] <;> ring

private noncomputable def e (k : ℕ) : ℕ →₀ ℂ := Finsupp.single k 1

private lemma e_ne_zero (k : ℕ) : e k ≠ 0 := by
  intro h
  have he := congrArg (fun u : ℕ →₀ ℂ => u k) h
  simp [e] at he

private lemma τLower (u : ℕ →₀ ℂ) (m : ℕ) :
    τAct (Emat 1 2) u m = -((m : ℂ) + 1) * u (m + 1) := by
  norm_num [τAct_apply, diagonal, Emat, Fin.ext_iff]
  ring

private lemma τRaise (k : ℕ) :
    τAct (Emat 2 1) (e k) = ((k : ℂ) + 1) • e (k + 1) := by
  rw [e, τAct_single, one_smul]
  cases k <;>
    simp [τBasisAct, Emat, e, Finsupp.smul_single]

private lemma next_ne_zero (k : ℕ) : (k : ℂ) + 1 ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero k

private lemma τIrred : isIrredRepOn isGPrimeC τAct := by
  refine ⟨⟨e 0, e_ne_zero 0⟩, ?_⟩
  intro P P0 Padd Psmul Pinv ⟨w, hw, Pw⟩
  have lower := Pinv (Emat 1 2) matrixPart.2.2.2.2.1.1
  have upper := Pinv (Emat 2 1) matrixPart.2.2.2.2.2.1
  have of_single (u : ℕ →₀ ℂ) (hu : u ≠ 0) (Pu : P u)
      (hz : ∀ m : ℕ, 0 < m → u m = 0) : P (e 0) := by
    have he : u = u 0 • e 0 := by
      ext m
      cases m with
      | zero => simp [e]
      | succ m => simp [e, hz _ (Nat.zero_lt_succ _)]
    have hc : u 0 ≠ 0 := by
      intro h
      exact hu (by rw [he, h, zero_smul])
    have hs : (u 0)⁻¹ • u = e 0 := calc
      _ = (u 0)⁻¹ • (u 0 • e 0) := congrArg (fun v => (u 0)⁻¹ • v) he
      _ = _ := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    exact hs ▸ Psmul (u 0)⁻¹ u Pu
  have reduce (n : ℕ) (u : ℕ →₀ ℂ) (hu : u ≠ 0) (Pu : P u)
      (hz : ∀ m : ℕ, n < m → u m = 0) : P (e 0) := by
    induction n generalizing u with
    | zero => exact of_single u hu Pu hz
    | succ n ih =>
      by_cases hl : τAct (Emat 1 2) u = 0
      · apply of_single u hu Pu
        intro m hm
        cases m with
        | zero => omega
        | succ m =>
          have he := congrArg (fun f : ℕ →₀ ℂ => f m) hl
          change τAct (Emat 1 2) u m = 0 at he
          rw [τLower] at he
          exact (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr (next_ne_zero m))
      · apply ih _ hl (lower _ Pu)
        intro m hm
        rw [τLower, hz _ (by omega), mul_zero]
  have hs := Finsupp.support_nonempty_iff.mpr hw
  have Pbase : P (e 0) := by
    apply reduce (w.support.max' hs) w hw Pw
    intro m hm
    apply Finsupp.notMem_support_iff.mp
    exact fun h => (not_le_of_gt hm) (Finset.le_max' _ _ h)
  have Pb (n : ℕ) : P (e n) := by
    induction n with
    | zero => exact Pbase
    | succ k ih =>
      have h := Psmul ((k : ℂ) + 1)⁻¹ _ (upper _ ih)
      rwa [τRaise, smul_smul, inv_mul_cancel₀ (next_ne_zero k), one_smul] at h
  intro u
  induction u using Finsupp.induction with
  | zero => exact P0
  | single_add k c f _ _ ih =>
    apply Padd _ _ _ ih
    simpa [e, Finsupp.smul_single] using Psmul c _ (Pb k)

private lemma τHighest :
    τAct (Emat 1 2) (e 0) = 0 ∧ τAct Z0 (e 0) = (3 : ℂ) • e 0 := by
  constructor <;> rw [e, τAct_single, one_smul] <;>
    norm_num [τBasisAct, Emat, Z0, Finsupp.smul_single, Fin.ext_iff]

private lemma slEmat {i j : Fin 3} (h : i ≠ j) : isSl3 (Emat i j) := by
  rcases fin3 i with rfl | rfl | rfl <;> rcases fin3 j with rfl | rfl | rfl <;>
    norm_num [isSl3, Emat, Fin.ext_iff] at *

private lemma realPair {i : Fin 3} (hi : i = 0 ∨ i = 1) :
    isSu21 (Emat i 2 + Emat 2 i) ∧ isSu21 (Complex.I • (Emat i 2 - Emat 2 i)) := by
  rcases hi with rfl | rfl
  all_goals
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · norm_num [isSl3, Emat, Fin.ext_iff]
    · funext j k
      rcases fin3 j with rfl | rfl | rfl <;> rcases fin3 k with rfl | rfl | rfl <;>
        norm_num [sigmaSu21, sigJ, Emat, Fin.ext_iff]
    · norm_num [isSl3, Emat, Fin.ext_iff]
    · funext j k
      rcases fin3 j with rfl | rfl | rfl <;> rcases fin3 k with rfl | rfl | rfl <;>
        norm_num [sigmaSu21, sigJ, Emat, Fin.ext_iff, Complex.conj_I]

private lemma realZ : isSu21 (Complex.I • Z0) := by
  refine ⟨?_, ?_⟩
  · norm_num [isSl3, Z0, Fin.ext_iff]
    ring
  · funext j k
    rcases fin3 j with rfl | rfl | rfl <;> rcases fin3 k with rfl | rfl | rfl <;>
      norm_num [sigmaSu21, sigJ, Z0, Fin.ext_iff, Complex.conj_I, map_ofNat]

private lemma brackets :
    lieBracket3 (Emat 0 2) (Emat 2 0) = Hdiag 1 0 (-1) ∧
    lieBracket3 (Emat 1 2) (Emat 2 1) = Hdiag 0 1 (-1) ∧
    lieBracket3 Z0 (Emat 1 0) = (0 : ℂ) • Emat 1 0 ∧
    lieBracket3 Z0 (Emat 2 0) = (-3 : ℂ) • Emat 2 0 ∧
    lieBracket3 Z0 (Emat 2 1) = (-3 : ℂ) • Emat 2 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    funext j k <;> rcases fin3 j with rfl | rfl | rfl <;>
      rcases fin3 k with rfl | rfl | rfl <;>
        norm_num [lieBracket3, matMul3, Emat, Z0, Hdiag, Fin.ext_iff]

section Ambient

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {ip : V → V → ℂ} {ρ : Mat3 → V → V}

private lemma ipAddLeft (h : isHermitianIP ip) (u v w : V) :
    ip (u + v) w = ip u w + ip v w := by
  rw [h.2.2.1 w (u + v), h.1, map_add, ← h.2.2.1, ← h.2.2.1]

private lemma ipSmulLeft (h : isHermitianIP ip) (a : ℂ) (u v : V) :
    ip (a • u) v = starRingEnd ℂ a * ip u v := by
  rw [h.2.2.1 v (a • u), h.2.1, map_mul, ← h.2.2.1]

private lemma ipZeroRight (h : isHermitianIP ip) (u : V) : ip u 0 = 0 := by
  simpa using h.2.1 u 0 u

private lemma repZero (h : isLieRepOn isSl3 ρ) {X : Mat3} (hX : isSl3 X) :
    ρ X 0 = 0 := by
  simpa using h.2.2.2.1 X hX 0 (0 : V)

private lemma repSub (h : isLieRepOn isSl3 ρ) {X Y : Mat3}
    (hX : isSl3 X) (hY : isSl3 Y) (v : V) :
    ρ (X - Y) v = ρ X v - ρ Y v := by
  have hn : isSl3 ((-1 : ℂ) • Y) := by
    change Y 0 0 + Y 1 1 + Y 2 2 = 0 at hY
    simp only [isSl3, Pi.smul_apply, smul_eq_mul]
    linear_combination -hY
  rw [sub_eq_add_neg, ← neg_one_smul ℂ Y, h.1 _ _ hX hn, h.2.1 _ _ hY,
    neg_one_smul, ← sub_eq_add_neg]

private lemma noncompactAdjoint (h : isUnitaryRepOn isSl3 isSu21 ip ρ)
    {i : Fin 3} (hi : i = 0 ∨ i = 1) (u v : V) :
    ip (ρ (Emat 2 i) u) v = -ip u (ρ (Emat i 2) v) := by
  have hi2 : i ≠ 2 := by rcases hi with rfl | rfl <;> decide
  have he := slEmat hi2
  have hf := slEmat (Ne.symm hi2)
  have hsub : isSl3 (Emat i 2 - Emat 2 i) := by
    change Emat i 2 0 0 + Emat i 2 1 1 + Emat i 2 2 2 = 0 at he
    change Emat 2 i 0 0 + Emat 2 i 1 1 + Emat 2 i 2 2 = 0 at hf
    simp only [isSl3, Pi.sub_apply]
    linear_combination he - hf
  have hp := h.2.2 _ (realPair hi).1 u v
  rw [h.2.1.1 _ _ he hf, h.2.1.1 _ _ he hf, ipAddLeft h.1, h.1.1] at hp
  have hm := h.2.2 _ (realPair hi).2 u v
  rw [h.2.1.2.1 _ _ hsub, h.2.1.2.1 _ _ hsub, ipSmulLeft h.1, h.1.2.1,
    Complex.conj_I] at hm
  have hm' : ip (ρ (Emat i 2 - Emat 2 i) u) v =
      ip u (ρ (Emat i 2 - Emat 2 i) v) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination -hm
  rw [repSub h.2.1 he hf, repSub h.2.1 he hf, sub_eq_add_neg, sub_eq_add_neg,
    ipAddLeft h.1, h.1.1, ← neg_one_smul ℂ (ρ (Emat 2 i) u),
    ← neg_one_smul ℂ (ρ (Emat 2 i) v), ipSmulLeft h.1, h.1.2.1, map_neg, map_one] at hm'
  linear_combination (hp - hm') / 2

private lemma zSymm (h : isUnitaryRepOn isSl3 isSu21 ip ρ) (u v : V) :
    ip (ρ Z0 u) v = ip u (ρ Z0 v) := by
  have hz : isSl3 Z0 := matrixPart.2.2.1.1
  have hh := h.2.2 _ realZ u v
  rw [h.2.1.2.1 _ _ hz, h.2.1.2.1 _ _ hz, ipSmulLeft h.1, h.1.2.1,
    Complex.conj_I] at hh
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination -hh

private lemma highestBound (h : isUnitaryRepOn isSl3 isSu21 ip ρ)
    {i : Fin 3} (hi : i = 0 ∨ i = 1) {u : V} (hu : u ≠ 0) {a : ℝ}
    (he : ρ (Emat i 2) u = 0)
    (ha : ρ (lieBracket3 (Emat i 2) (Emat 2 i)) u = (a : ℂ) • u) :
    a ≤ 0 := by
  have hi2 : i ≠ 2 := by rcases hi with rfl | rfl <;> decide
  have hf := slEmat (Ne.symm hi2)
  have hbr := h.2.1.2.2.2.2 _ _ (slEmat hi2) hf u
  rw [ha, he, repZero h.2.1 hf, sub_zero] at hbr
  have hadj := noncompactAdjoint h hi u (ρ (Emat 2 i) u)
  rw [← hbr, h.1.2.1] at hadj
  have hnorm := (h.1.2.2.2 (ρ (Emat 2 i) u)).2.1
  have hpos : 0 < (ip u u).re := by
    obtain ⟨him, hre, hzero⟩ := h.1.2.2.2 u
    refine lt_of_le_of_ne hre (Ne.symm ?_)
    intro hz
    apply hu (hzero.mp ?_)
    exact Complex.ext hz him
  have hr := congrArg Complex.re hadj
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hr
  by_contra! hposA
  have hm := mul_pos hposA hpos
  linarith

private lemma weightBound (h : isUnitaryHoloSu21 ip ρ)
    (w : V) (c : ℝ) (hw : w ≠ 0) (heig : ρ Z0 w = (c : ℂ) • w) : c ≤ 0 := by
  obtain ⟨unitary, v, l0, l1, l2, hv, _, hdiag, _, h02, h12, gen⟩ := h
  have rep := unitary.2.1
  have hz : isSl3 Z0 := matrixPart.2.2.1.1
  have h0 : l0 - l2 ≤ 0 := by
    refine highestBound unitary (Or.inl rfl) hv h02 ?_
    rw [brackets.1, hdiag 1 0 (-1) (by norm_num)]
    push_cast
    congr 1
    ring
  have h1 : l1 - l2 ≤ 0 := by
    refine highestBound unitary (Or.inr rfl) hv h12 ?_
    rw [brackets.2.1, hdiag 0 1 (-1) (by norm_num)]
    push_cast
    congr 1
    ring
  let s : Set V := {u | ∃ a : ℝ, a ≤ 0 ∧ ρ Z0 u = (a : ℂ) • u}
  let S := Submodule.span ℂ s
  have vS : v ∈ S := by
    apply Submodule.subset_span
    refine ⟨l0 + l1 - 2 * l2, by linarith, ?_⟩
    change ρ (Hdiag 1 1 (-2)) v = _
    rw [hdiag 1 1 (-2) (by norm_num)]
    push_cast
    congr 1
    ring
  have move (X : Mat3) (d : ℝ) (hX : isSl3 X) (hd : d ≤ 0)
      (hbr : lieBracket3 Z0 X = (d : ℂ) • X) (u : V) (hu : u ∈ S) : ρ X u ∈ S := by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨a, ha, hea⟩ := hu
      apply Submodule.subset_span
      refine ⟨a + d, add_nonpos ha hd, ?_⟩
      have hh := rep.2.2.2.2 Z0 X hz hX u
      rw [hbr, rep.2.1 _ _ hX, hea, rep.2.2.2.1 _ hX] at hh
      rw [Complex.ofReal_add, add_smul, add_comm]
      exact eq_add_of_sub_eq hh.symm
    | zero =>
      rw [repZero rep hX]
      exact S.zero_mem
    | add x y _ _ hx hy =>
      rw [rep.2.2.1 X hX]
      exact S.add_mem hx hy
    | smul a x _ hx =>
      rw [rep.2.2.2.1 X hX]
      exact S.smul_mem a hx
  have allS : ∀ u : V, u ∈ S := by
    apply gen (fun u => u ∈ S) S.zero_mem (fun _ _ => S.add_mem) (fun a _ => S.smul_mem a) vS
    intro u hu
    refine ⟨move _ 0 (slEmat (by decide)) (by norm_num) ?_ u hu,
      move _ (-3) (slEmat (by decide)) (by norm_num) ?_ u hu,
      move _ (-3) (slEmat (by decide)) (by norm_num) ?_ u hu⟩
    · simpa only [Complex.ofReal_zero] using brackets.2.2.1
    · simpa only [Complex.ofReal_neg, Complex.ofReal_ofNat] using brackets.2.2.2.1
    · simpa only [Complex.ofReal_neg, Complex.ofReal_ofNat] using brackets.2.2.2.2
  by_contra! hc
  have orth (u : V) (hu : u ∈ S) : ip w u = 0 := by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨a, ha, hea⟩ := hu
      have hh := zSymm unitary w u
      rw [heig, hea, ipSmulLeft unitary.1, unitary.1.2.1, Complex.conj_ofReal] at hh
      have hp : (↑c - ↑a) * ip w u = 0 := by linear_combination hh
      have hne : (↑c - ↑a : ℂ) ≠ 0 := by
        exact sub_ne_zero.mpr (Complex.ofReal_inj.not.mpr (ne_of_gt (ha.trans_lt hc)))
      exact (mul_eq_zero.mp hp).resolve_left hne
    | zero => exact ipZeroRight unitary.1 w
    | add x y _ _ hx hy => rw [unitary.1.1, hx, hy, add_zero]
    | smul a x _ hx => rw [unitary.1.2.1, hx, mul_zero]
  exact hw ((unitary.1.2.2.2 w).2.2.mp (orth w (allS w)))

private lemma noIntertwiner (h : isUnitaryHoloSu21 ip ρ) (Φ : (ℕ →₀ ℂ) → V)
    (hadd : ∀ u v, Φ (u + v) = Φ u + Φ v)
    (hsmul : ∀ (c : ℂ) u, Φ (c • u) = c • Φ u)
    (hrep : ∀ X, isGPrimeC X → ∀ u, Φ (τAct X u) = ρ X (Φ u)) :
    ∀ u, Φ u = 0 := by
  have he : Φ (e 0) = 0 := by
    by_contra hne
    have hh := hrep Z0 matrixPart.2.2.1 (e 0)
    rw [τHighest.2, hsmul] at hh
    have hh' : ρ Z0 (Φ (e 0)) = ((3 : ℝ) : ℂ) • Φ (e 0) := by
      exact_mod_cast hh.symm
    have := weightBound h (Φ (e 0)) 3 hne hh'
    norm_num at this
  apply τIrred.2 (fun u => Φ u = 0)
  · simpa using hsmul 0 (e 0)
  · intro u v hu hv
    rw [hadd, hu, hv, add_zero]
  · intro c u hu
    rw [hsmul, hu, smul_zero]
  · intro X hX u hu
    rw [hrep X hX, hu, repZero h.1.2.1 hX.1]
  · exact ⟨e 0, e_ne_zero 0, he⟩

end Ambient

end OMA.S_mo_330522.Solution

open OMA.S_mo_330522.Solution in
theorem OMA.solution : type_of% @OMA.S_mo_330522.main := by
  refine ⟨matrixPart, ⟨⟨τHermitian, τLie, fun _ => τAct_skew⟩, τIrred, τHighest⟩, ?_, ?_⟩
  · intro V _ _ ip ρ h
    exact weightBound h
  · intro V _ _ ip ρ h
    exact noIntertwiner h

import OMAStatements.S_arxiv_1802_08097

-- Problem: binary words with a short rotation orbit (arXiv 1802.08097, lemma rkn)
-- Upstream: formal-conjectures statements/arxiv-1802.08097.lean
--   (declaration OMA.S_arxiv_1802_08097.main)
-- Credit: @yhay81
-- Let p(S) be the minimal period of S under the rotation S ↦ S + 1. Then
-- [p(S) = n] = ∑_{d ∣ n} μ(d) [S + n/d = S], and the k-subsets fixed by the rotation by n/d
-- are the preimages of (k/d)-subsets of Fin (n/d) under x ↦ x mod (n/d).

open Finset Fin.NatCast

namespace OMA.P1802_08097

/-! ### Sets fixed by the rotation by `t` in `Fin (d * t)` -/

section Fixed

variable {d t : ℕ} [NeZero (d * t)]

/-- The preimage of `T ⊆ Fin t` under `y ↦ y mod t`. -/
def Φ (T : Finset (Fin t)) : Finset (Fin (d * t)) := univ.filter fun y => y.modNat ∈ T

theorem t_lt (i : Fin t) : (i : ℕ) < d * t := by
  have hd : d ≠ 0 := by
    intro h; apply NeZero.ne (d * t); simp [h]
  calc (i : ℕ) < t := i.2
    _ ≤ d * t := Nat.le_mul_of_pos_left t (Nat.pos_of_ne_zero hd)

/-- The embedding `i ↦ i` of `Fin t` into `Fin (d * t)`. -/
def emb (i : Fin t) : Fin (d * t) := ⟨i, t_lt i⟩

theorem modNat_emb (i : Fin t) : (emb (d := d) i).modNat = i := by
  ext; simp [emb, Nat.mod_eq_of_lt i.2]

/-- The restriction of `S ⊆ Fin (d * t)` to `{0, …, t - 1}`. -/
def ψ (S : Finset (Fin (d * t))) : Finset (Fin t) := univ.filter fun i => emb i ∈ S

theorem ψ_Φ (T : Finset (Fin t)) : ψ (Φ (d := d) T) = T := by
  ext i; simp [ψ, Φ, modNat_emb]

theorem Φ_inj : Function.Injective (Φ (d := d) (t := t)) := by
  intro T T' h
  rw [← ψ_Φ (d := d) T, ← ψ_Φ (d := d) T', h]

theorem card_Φ (T : Finset (Fin t)) : (Φ (d := d) T).card = d * T.card := by
  have : Φ (d := d) T = (univ ×ˢ T).map finProdFinEquiv.toEmbedding := by
    ext y
    rw [Finset.mem_map_equiv]
    simp [Φ, finProdFinEquiv_symm_apply]
  rw [this, card_map, card_product, card_univ, Fintype.card_fin]

theorem modNat_add_t (y : Fin (d * t)) : (y + (t : Fin (d * t))).modNat = y.modNat := by
  ext
  simp only [Fin.coe_modNat, Fin.val_add, Fin.val_natCast]
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_left t d), Nat.add_mod,
    Nat.mod_mod_of_dvd _ (dvd_mul_left t d), Nat.mod_self, add_zero, Nat.mod_mod]

theorem Φ_fixed (T : Finset (Fin t)) :
    (Φ (d := d) T).image (fun x => x + (t : Fin (d * t))) = Φ T := by
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    simp only [Φ, mem_filter, mem_univ, true_and] at hy ⊢
    rw [modNat_add_t]; exact hy
  · rw [card_image_of_injective _ (add_left_injective _)]

theorem fixed_mem_iff (S : Finset (Fin (d * t)))
    (hS : S.image (fun x => x + (t : Fin (d * t))) = S) (z : Fin (d * t)) :
    z + (t : Fin (d * t)) ∈ S ↔ z ∈ S := by
  conv_lhs => rw [← hS]
  simp

theorem fixed_mem_iff_mul (S : Finset (Fin (d * t)))
    (hS : S.image (fun x => x + (t : Fin (d * t))) = S) (q : ℕ) (z : Fin (d * t)) :
    z + ((q * t : ℕ) : Fin (d * t)) ∈ S ↔ z ∈ S := by
  induction q generalizing z with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Nat.cast_add, ← add_assoc, fixed_mem_iff S hS, ih]

theorem decomp (y : Fin (d * t)) :
    y = emb y.modNat + (((y : ℕ) / t * t : ℕ) : Fin (d * t)) := by
  have hy := y.2
  have h1 : (y : ℕ) / t * t ≤ y := Nat.div_mul_le_self _ _
  have h2 : (y : ℕ) % t + (y : ℕ) / t * t = y := Nat.mod_add_div' _ _
  ext
  simp only [Fin.val_add, Fin.val_natCast, emb, Fin.coe_modNat]
  rw [Nat.mod_eq_of_lt (lt_of_le_of_lt h1 hy), h2, Nat.mod_eq_of_lt hy]

theorem Φ_ψ (S : Finset (Fin (d * t)))
    (hS : S.image (fun x => x + (t : Fin (d * t))) = S) : Φ (ψ S) = S := by
  ext y
  simp only [Φ, ψ, mem_filter, mem_univ, true_and]
  conv_rhs => rw [decomp y]
  rw [fixed_mem_iff_mul S hS]

theorem count_fixed (k : ℕ) :
    ((univ : Finset (Finset (Fin (d * t)))).filter fun S =>
        S.card = k ∧ S.image (fun x => x + (t : Fin (d * t))) = S).card =
      if d ∣ k then t.choose (k / d) else 0 := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · exfalso; apply NeZero.ne (d * t); simp [h]
    · exact h
  have : ((univ : Finset (Finset (Fin (d * t)))).filter fun S =>
        S.card = k ∧ S.image (fun x => x + (t : Fin (d * t))) = S) =
      ((univ : Finset (Finset (Fin t))).filter fun T => d * T.card = k).map
        ⟨Φ (d := d), Φ_inj⟩ := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hk, hS⟩
      refine ⟨ψ S, ?_, Φ_ψ S hS⟩
      rw [← card_Φ, Φ_ψ S hS, hk]
    · rintro ⟨T, hT, rfl⟩
      exact ⟨by rw [card_Φ, hT], Φ_fixed T⟩
  rw [this, card_map]
  split_ifs with hdk
  · obtain ⟨m, rfl⟩ := hdk
    rw [Nat.mul_div_cancel_left m hd]
    have : ((univ : Finset (Finset (Fin t))).filter fun T => d * T.card = d * m) =
        powersetCard m univ := by
      ext T
      simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
      exact ⟨fun h => Nat.eq_of_mul_eq_mul_left hd h, fun h => by rw [h]⟩
    rw [this, card_powersetCard, card_univ, Fintype.card_fin]
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro T _ hT
    exact hdk ⟨T.card, hT.symm⟩

end Fixed

/-! ### The rotation and its minimal period -/

section Rot

variable {n : ℕ} [NeZero n]

/-- The rotation `S ↦ S + 1`. -/
def rot (S : Finset (Fin n)) : Finset (Fin n) := S.image fun x => x + 1

theorem rot_iterate (j : ℕ) (S : Finset (Fin n)) :
    rot^[j] S = S.image fun x => x + (j : Fin n) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, rot, image_image]
    congr 1
    funext x
    simp [add_assoc]

theorem rot_periodic (S : Finset (Fin n)) : Function.IsPeriodicPt rot n S := by
  show rot^[n] S = S
  rw [rot_iterate]
  simp

theorem mp_pos (S : Finset (Fin n)) : 0 < Function.minimalPeriod rot S :=
  (rot_periodic S).minimalPeriod_pos (Nat.pos_of_ne_zero (NeZero.ne n))

theorem mp_dvd (S : Finset (Fin n)) : Function.minimalPeriod rot S ∣ n :=
  (rot_periodic S).minimalPeriod_dvd

theorem mp_le (S : Finset (Fin n)) : Function.minimalPeriod rot S ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) (mp_dvd S)

theorem exists_iff (S : Finset (Fin n)) :
    (∃ j : Fin n, 0 < (j : ℕ) ∧ S.image (fun x => x + j) = S) ↔
      Function.minimalPeriod rot S < n := by
  constructor
  · rintro ⟨j, hj, hS⟩
    have hp : Function.IsPeriodicPt rot (j : ℕ) S := by
      show rot^[(j : ℕ)] S = S
      rw [rot_iterate, Fin.cast_val_eq_self]; exact hS
    exact lt_of_le_of_lt (hp.minimalPeriod_le hj) j.2
  · intro h
    refine ⟨⟨_, h⟩, mp_pos S, ?_⟩
    have := Function.isPeriodicPt_minimalPeriod rot S
    have h' : rot^[Function.minimalPeriod rot S] S = S := this
    rw [rot_iterate] at h'
    have he : ((Function.minimalPeriod rot S : ℕ) : Fin n) = ⟨_, h⟩ :=
      Fin.ext (by rw [Fin.val_natCast, Nat.mod_eq_of_lt h])
    rw [he] at h'
    exact h'

theorem moebius_sum (m : ℕ) :
    ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) = if m = 1 then 1 else 0 := by
  have := congrArg (fun f : ArithmeticFunction ℤ => f m) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at this
  exact this

theorem indicator_mp (S : Finset (Fin n)) :
    (if Function.minimalPeriod rot S = n then (1 : ℤ) else 0) =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) *
        (if rot^[n / d] S = S then 1 else 0) := by
  set p := Function.minimalPeriod rot S
  have hp := mp_pos S
  obtain ⟨q, hq⟩ := mp_dvd S
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, mul_zero] at hq; omega
    · exact h
  have hiff : ∀ d ∈ n.divisors, (rot^[n / d] S = S ↔ d ∈ q.divisors) := by
    intro d hd
    rw [Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨c, hc⟩, -⟩ := hd
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · rw [h, zero_mul] at hc; omega
      · exact h
    have hnd : n / d = c := by rw [hc, Nat.mul_div_cancel_left c hd0]
    have : rot^[n / d] S = S ↔ p ∣ n / d := Function.isPeriodicPt_iff_minimalPeriod_dvd
    rw [this, hnd]
    constructor
    · rintro ⟨e, he⟩
      refine ⟨⟨e, ?_⟩, hq0.ne'⟩
      have : p * q = p * (d * e) := by rw [← hq, hc, he]; ring
      exact Nat.eq_of_mul_eq_mul_left hp this
    · rintro ⟨⟨e, he⟩, -⟩
      refine ⟨e, ?_⟩
      have : d * c = d * (p * e) := by rw [← hc, hq, he]; ring
      exact Nat.eq_of_mul_eq_mul_left hd0 this
  have hsub : q.divisors ⊆ n.divisors := Nat.divisors_subset_of_dvd hn.ne' ⟨p, by rw [hq]; ring⟩
  rw [show (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) *
        (if rot^[n / d] S = S then 1 else 0)) =
      ∑ d ∈ n.divisors, if d ∈ q.divisors then (ArithmeticFunction.moebius d : ℤ) else 0 from
    Finset.sum_congr rfl fun d hd => by rw [if_congr (hiff d hd) rfl rfl]; split_ifs <;> simp]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
    moebius_sum q]
  congr 1
  apply propext
  constructor
  · intro h
    have h' : Function.minimalPeriod rot S = n := h
    rw [h'] at hq
    have := Nat.eq_of_mul_eq_mul_left hn (hq.symm.trans (mul_one n).symm)
    exact this
  · intro h; rw [h, mul_one] at hq; exact hq.symm

end Rot

theorem final_sum (n k : ℕ) (hn : 0 < n) :
    (n.choose k : ℤ) - ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) *
        ((if d ∣ k then (n / d).choose (k / d) else 0 : ℕ) : ℤ) =
      - ∑ d ∈ (Nat.gcd k n).divisors with 1 < d,
          ArithmeticFunction.moebius d * ((n / d).choose (k / d) : ℤ) := by
  have hg : 0 < Nat.gcd k n := Nat.gcd_pos_of_pos_right k hn
  have h1 : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) *
        ((if d ∣ k then (n / d).choose (k / d) else 0 : ℕ) : ℤ) =
      ∑ d ∈ (Nat.gcd k n).divisors,
        (ArithmeticFunction.moebius d : ℤ) * ((n / d).choose (k / d) : ℤ) := by
    rw [show (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) *
        ((if d ∣ k then (n / d).choose (k / d) else 0 : ℕ) : ℤ)) =
        ∑ d ∈ n.divisors.filter (· ∣ k),
          (ArithmeticFunction.moebius d : ℤ) * ((n / d).choose (k / d) : ℤ) from by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs <;> simp]
    congr 1
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h3, h1⟩, hg.ne'⟩
    · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨⟨h2, hn.ne'⟩, h1⟩
  rw [h1, ← Finset.sum_filter_add_sum_filter_not (Nat.gcd k n).divisors (fun d => 1 < d)]
  have h2 : (Nat.gcd k n).divisors.filter (fun d => ¬ 1 < d) = {1} := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_singleton]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      have := Nat.pos_of_dvd_of_pos h1 hg
      omega
    · rintro rfl; exact ⟨⟨one_dvd _, hg.ne'⟩, by omega⟩
  rw [h2, Finset.sum_singleton]
  simp

end OMA.P1802_08097

open OMA.P1802_08097 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1802_08097.main := by
  intro n k hn
  have : NeZero n := ⟨hn.ne'⟩
  have hset : ((univ : Finset (Finset (Fin n))).filter fun S =>
        S.card = k ∧ ∃ j : Fin n, 0 < (j : ℕ) ∧ S.image (fun x => x + j) = S) =
      (univ : Finset (Finset (Fin n))).filter fun S =>
        S.card = k ∧ Function.minimalPeriod rot S < n := by
    ext S; simp only [mem_filter, mem_univ, true_and, exists_iff]
  rw [hset, ← final_sum n k hn, Finset.natCast_card_filter]
  -- the fixed-set counts
  have hc : ∀ d ∈ n.divisors,
      (∑ S : Finset (Fin n), (if S.card = k ∧ rot^[n / d] S = S then (1 : ℤ) else 0)) =
        ((if d ∣ k then (n / d).choose (k / d) else 0 : ℕ) : ℤ) := by
    intro d hd
    have hdn : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    rw [← Finset.natCast_card_filter]
    congr 1
    simp_rw [rot_iterate]
    revert hdn
    generalize n / d = t
    intro hdn
    subst hdn
    exact count_fixed k
  have hsplit : ∀ S : Finset (Fin n),
      (if S.card = k ∧ Function.minimalPeriod rot S < n then (1 : ℤ) else 0) =
        (if S.card = k then 1 else 0) -
          ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) *
            (if S.card = k ∧ rot^[n / d] S = S then 1 else 0) := by
    intro S
    have hlt : Function.minimalPeriod rot S < n ↔ ¬ Function.minimalPeriod rot S = n :=
      ⟨fun h => h.ne, fun h => lt_of_le_of_ne (mp_le S) h⟩
    by_cases hk : S.card = k
    · simp only [hk, true_and, if_true, hlt]
      rw [← indicator_mp S]
      split_ifs <;> simp
    · simp [hk]
  rw [Finset.sum_congr rfl fun S _ => hsplit S, Finset.sum_sub_distrib, Finset.sum_comm]
  congr 1
  · rw [← Finset.natCast_card_filter, ← Finset.powerset_univ, ← Finset.powersetCard_eq_filter,
      card_powersetCard, card_univ, Fintype.card_fin]
  · refine Finset.sum_congr rfl fun d hd => ?_
    rw [← Finset.mul_sum, hc d hd]

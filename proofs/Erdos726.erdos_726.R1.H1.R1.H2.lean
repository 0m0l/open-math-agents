import OMAReductions.R_Erdos726_erdos_726_R1_H1_R1

namespace Erdos726

private lemma harmonic_le_primeProduct (N : ℕ) :
    (harmonic N : ℝ) ≤ ∏ p ∈ N.primesLE, (1 - (p : ℝ)⁻¹)⁻¹ := by
  classical
  let f : ℕ →* ℝ := (invMonoidHom : ℝ →* ℝ).comp (Nat.castRingHom ℝ).toMonoidHom
  have hsmall {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hs := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := f) hsmall (N+1)).2
  let e : Fin N ↪ (N+1).smoothNumbers :=
    ⟨fun i => ⟨i.val+1, Nat.mem_smoothNumbers_of_lt (by omega) (by omega)⟩,
     fun i j h => Fin.ext (by simpa using congrArg Subtype.val h)⟩
  have h := hs.summable.sum_le_tsum (Finset.univ.map e) (fun i _ => by
    change 0 ≤ ((i.val : ℕ) : ℝ)⁻¹
    positivity)
  rw [hs.tsum_eq, Finset.sum_map] at h
  change (∑ i : Fin N, (((i.val+1 : ℕ) : ℝ)⁻¹)) ≤ _ at h
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ((i+1 : ℕ) : ℝ)⁻¹)] at h
  simpa [harmonic, f, Nat.primesLE] using h

private lemma primeProduct_log_bound (N : ℕ) (hN : 1 ≤ N) :
    ∑ p ∈ N.primesLE, Real.log (1 - (p : ℝ)⁻¹)⁻¹ ≤
      (∑ p ∈ N.primesLE, (p : ℝ)⁻¹) + 1 - (N : ℝ)⁻¹ := by
  induction N, hN using Nat.le_induction with
  | base => norm_num [Nat.primesLE]
  | succ n hn ih =>
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hsucc : 0 < (n : ℝ)+1 := by positivity
    have hdec : ((n : ℝ)+1)⁻¹ ≤ (n : ℝ)⁻¹ := by
      exact inv_anti₀ hnR (by linarith)
    rw [Nat.primesLE_succ]
    split
    next hp =>
      have hnot : n+1 ∉ n.primesLE := by simp [Nat.mem_primesLE]
      rw [Finset.sum_insert hnot, Finset.sum_insert hnot]
      push_cast
      have hid : (1 - ((n:ℝ)+1)⁻¹)⁻¹ = 1 + (n:ℝ)⁻¹ := by
        field_simp [ne_of_gt hnR, ne_of_gt hsucc]
        ring
      rw [hid]
      have hlog := Real.log_le_sub_one_of_pos (show 0 < 1+(n:ℝ)⁻¹ by positivity)
      linarith
    next =>
      push_cast
      linarith

/-- A finite lower bound for the sum of prime reciprocals. -/
theorem primeReciprocalLower (N : ℕ) (hN : 1 ≤ N) :
    Real.log (Real.log ((N+1 : ℕ) : ℝ)) - 1 ≤ ∑ p ∈ N.primesLE, (p : ℝ)⁻¹ := by
  have hl : 0 < Real.log ((N+1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N+1))
  have h := Real.log_le_log hl ((log_add_one_le_harmonic N).trans (harmonic_le_primeProduct N))
  rw [Real.log_prod] at h
  · have hu := primeProduct_log_bound N hN
    have hp : 0 ≤ (N:ℝ)⁻¹ := by positivity
    linarith
  · intro p hp
    have hprime := (Nat.mem_primesLE.mp hp).2
    have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hprime.one_lt)
    exact inv_ne_zero (by linarith)

end Erdos726

namespace Erdos726

private lemma log_cutoff (k : ℕ) (hk : 1 ≤ k) :
    let T : ℕ := 2^(k.sqrt.sqrt^3)
    2 ≤ T ∧ T ≤ 2^k ∧
      Real.log (Real.log 2) - 3*Real.log 2 + 3/4*Real.log (k:ℝ) ≤ Real.log (Real.log (T:ℝ)) ∧
      Real.log (Real.log (T:ℝ)) ≤ Real.log (Real.log 2) + 3/4*Real.log (k:ℝ) := by
  let r := k.sqrt.sqrt
  have hr₁ : r*r ≤ k.sqrt := Nat.sqrt_le k.sqrt
  have hr₂ : k.sqrt < (r+1)*(r+1) := Nat.lt_succ_sqrt k.sqrt
  have hl : r^4 ≤ k := calc
    _ = (r*r)*(r*r) := by ring
    _ ≤ k.sqrt*k.sqrt := Nat.mul_le_mul hr₁ hr₁
    _ ≤ k := Nat.sqrt_le k
  have hu : k < (r+1)^4 := calc
    _ < (k.sqrt+1)*(k.sqrt+1) := Nat.lt_succ_sqrt k
    _ ≤ ((r+1)*(r+1))*((r+1)*(r+1)) := Nat.mul_le_mul hr₂ hr₂
    _ = _ := by ring
  have hr : 1 ≤ r := by
    by_contra! h
    have hz : r = 0 := by omega
    rw [hz] at hu
    norm_num at hu
    omega
  have hu' : k ≤ (2*r)^4 := le_trans (le_of_lt hu) (Nat.pow_le_pow_left (by omega) 4)
  have hrR : 0 < (r:ℝ) := by exact_mod_cast hr
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  have hll := Real.log_le_log (show 0 < (r:ℝ)^4 by positivity)
    (show (r:ℝ)^4 ≤ (k:ℝ) by exact_mod_cast hl)
  have hlu := Real.log_le_log hkR (show (k:ℝ) ≤ (2*(r:ℝ))^4 by exact_mod_cast hu')
  rw [Real.log_pow] at hll
  rw [Real.log_pow, Real.log_mul (by norm_num) (ne_of_gt hrR)] at hlu
  norm_num at hll hlu
  let T : ℕ := 2^(r^3)
  have hlog : Real.log (Real.log (T:ℝ)) = 3*Real.log (r:ℝ) + Real.log (Real.log 2) := by
    dsimp [T]
    push_cast
    rw [Real.log_pow, Nat.cast_pow, Real.log_mul (by positivity)
        (ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2))), Real.log_pow]
    norm_num
  have hsmall : r^3 ≤ k := (Nat.pow_le_pow_right hr (by decide : 3 ≤ 4)).trans hl
  refine ⟨?_, Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hsmall, ?_, ?_⟩
  · change 2 ≤ 2^(r^3)
    exact le_self_pow₀ (by decide) (by positivity)
  · change _ ≤ Real.log (Real.log (T:ℝ))
    linarith
  · change Real.log (Real.log (T:ℝ)) ≤ _
    linarith

private lemma prime_band_bounds (B T x : ℕ) (hTx : T ≤ x) :
    let W := ∑ p ∈ (Finset.range (x+1)).filter (fun p : ℕ => p.Prime ∧ B<p ∧ p≤T), (1:ℝ)/p
    (∑ p ∈ T.primesLE, (1:ℝ)/p) - (∑ p ∈ B.primesLE, (1:ℝ)/p) ≤ W ∧
      W ≤ ∑ p ∈ T.primesLE, (1:ℝ)/p := by
  dsimp only
  have heq : (Finset.range (x+1)).filter (fun p : ℕ => p.Prime ∧ B<p ∧ p≤T) =
      T.primesLE.filter (fun p => B < p) := by
    ext p
    by_cases hp : p.Prime <;> simp [Nat.mem_primesLE, hp]
    omega
  rw [heq]
  have hrest : T.primesLE.filter (fun p => ¬ B < p) ⊆ B.primesLE := by
    intro p hp
    obtain ⟨hm, hb⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨by omega, (Nat.mem_primesLE.mp hm).2⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1:ℝ)/p)
    hrest (fun _ _ _ => by positivity)
  have hsum := Finset.sum_filter_add_sum_filter_not T.primesLE (fun p => B < p)
    (fun p => (1:ℝ)/p)
  constructor
  · linarith
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)

private lemma loglog_small_cutoff {k : ℕ} (hk : 3 ≤ k) :
    Real.log (Real.log (((k+3)^4 : ℕ):ℝ)) ≤ Real.log 8 + Real.log (Real.log (k:ℝ)) := by
  have hkR : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hpos : 0 < Real.log (k:ℝ) := Real.log_pos (by linarith)
  have h1 := Real.log_le_log (show 0 < (k:ℝ)+3 by positivity)
    (show (k:ℝ)+3 ≤ (k:ℝ)^2 by nlinarith)
  rw [Real.log_pow] at h1
  norm_num at h1
  push_cast
  rw [Real.log_pow, ← Real.log_mul (by norm_num) (ne_of_gt hpos)]
  apply Real.log_le_log
  · have hl := Real.log_pos (show (1:ℝ) < k+3 by linarith)
    positivity
  · norm_num
    linarith

open Filter Asymptotics

theorem bandMassOfUpper {C : ℝ} (upper : ∀ N : ℕ, 2 ≤ N →
    ∑ p ∈ N.primesLE, (1:ℝ)/p ≤ Real.log (Real.log (N:ℝ)) + C) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ j : ℕ,
      let x := 2^k + j*(k+1)^2
      let B := (k+3)^4
      let T := 2^(k.sqrt.sqrt^3)
      x < 2^(k+1) →
      |(∑ p ∈ (Finset.range (x+1)).filter (fun p : ℕ => p.Prime ∧ B<p ∧ p≤T),
        (1:ℝ)/p) - (3:ℝ)/4*Real.log (k:ℝ)| ≤ ε*Real.log (k:ℝ) := by
  intro ε hε
  let c₁ := Real.log (Real.log 2) + C
  let c₂ := C + Real.log 8 + 1 - Real.log (Real.log 2) + 3*Real.log 2
  have hc (c : ℝ) : (fun _ : ℕ => c) =o[atTop] fun k : ℕ => Real.log (k:ℝ) :=
    Real.isLittleO_const_log_atTop.comp_tendsto tendsto_natCast_atTop_atTop
  have hlog : (fun k : ℕ => Real.log (Real.log (k:ℝ))) =o[atTop] fun k : ℕ => Real.log (k:ℝ) :=
    Real.isLittleO_log_id_atTop.comp_tendsto (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply eventually_atTop.mp
  filter_upwards [(hc c₁).bound hε, (hlog.add (hc c₂)).bound hε,
    eventually_ge_atTop 3] with k h₁ h₂ hk
  intro j
  dsimp only
  intro _
  let x : ℕ := 2^k + j*(k+1)^2
  let T : ℕ := 2^(k.sqrt.sqrt^3)
  let B : ℕ := (k+3)^4
  obtain ⟨ht2, htk, htl, htu⟩ := log_cutoff k (by omega)
  change 2 ≤ T at ht2
  change T ≤ 2^k at htk
  change _ ≤ Real.log (Real.log (T:ℝ)) at htl
  change Real.log (Real.log (T:ℝ)) ≤ _ at htu
  have hb2 : 2 ≤ B := calc
    2 ≤ 3^4 := by decide
    _ ≤ (k+3)^4 := Nat.pow_le_pow_left (by omega) 4
  have hb := upper B hb2
  have hB := loglog_small_cutoff hk
  change Real.log (Real.log (B:ℝ)) ≤ _ at hB
  have hT := primeReciprocalLower T (by omega)
  simp only [← one_div] at hT
  have hmono : Real.log (Real.log (T:ℝ)) ≤ Real.log (Real.log ((T+1:ℕ):ℝ)) := by
    apply Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < T)))
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ T)
  have he := prime_band_bounds B T x (htk.trans (Nat.le_add_right _ _))
  let W := ∑ p ∈ (Finset.range (x+1)).filter (fun p : ℕ => p.Prime ∧ B<p ∧ p≤T), (1:ℝ)/p
  change _ ≤ W ∧ W ≤ _ at he
  change |W - 3/4*Real.log (k:ℝ)| ≤ _
  have hn := Real.log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast (by omega : 1 ≤ k))
  change ‖c₁‖ ≤ ε * ‖Real.log (k:ℝ)‖ at h₁
  change ‖Real.log (Real.log (k:ℝ))+c₂‖ ≤ ε * ‖Real.log (k:ℝ)‖ at h₂
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hn] at h₁ h₂
  have h₁' := (le_abs_self _).trans h₁
  have h₂' := (le_abs_self _).trans h₂
  dsimp only [c₁, c₂] at h₁' h₂'
  rw [abs_le]
  constructor
  · linarith only [he.1, hT, hmono, hb, hB, htl, h₂']
  · linarith only [he.2, upper T ht2, htu, h₁']

end Erdos726

theorem OMA.solution : OMA.R_Erdos726_erdos_726_R1_H1_R1.H2 :=
  Erdos726.bandMassOfUpper E726MertensUpper.sum_inv_primes_le

import OMAStatements.S_mo_453777
import Mathlib

/-- A form vanishing on the unit vectors vanishes on every vector supported below `k`. -/
theorem OMA.vanish_of_support {R : Type} [CommRing R] (μ : (ℕ → R) →ₗ[R] R)
    (h : ∀ i : ℕ, μ (Pi.single i 1) = 0) :
    ∀ (k : ℕ) (v : ℕ → R), (∀ n, k ≤ n → v n = 0) → μ v = 0 := by
  intro k
  induction k with
  | zero =>
    intro v hv
    have : v = 0 := by
      funext n
      exact hv n (Nat.zero_le n)
    rw [this, map_zero]
  | succ k ih =>
    intro v hv
    have hdec : v = Function.update v k 0 + v k • Pi.single k (1 : R) := by
      funext n
      by_cases hn : n = k
      · subst hn
        simp
      · simp [Function.update_of_ne hn, Pi.single_eq_of_ne hn]
    have h1 : μ (Function.update v k 0) = 0 := by
      apply ih
      intro n hn
      by_cases hnk : n = k
      · subst hnk
        simp
      · rw [Function.update_of_ne hnk]
        exact hv n (by omega)
    rw [hdec, map_add, map_smul, h1, h k]
    simp

/-- The value of such a form on a vector `n ↦ c ^ n * a n` is divisible by every power of `c`. -/
theorem OMA.dvd_of_geometric {R : Type} [CommRing R] (μ : (ℕ → R) →ₗ[R] R)
    (h : ∀ i : ℕ, μ (Pi.single i 1) = 0) (c : R) (a : ℕ → R) (k : ℕ) :
    ∃ r : R, μ (fun n => c ^ n * a n) = c ^ k * r := by
  refine ⟨μ (fun n => if n < k then 0 else c ^ (n - k) * a n), ?_⟩
  have h0 : μ ((fun n => c ^ n * a n) - c ^ k • (fun n => if n < k then 0 else c ^ (n - k) * a n))
      = 0 := by
    apply OMA.vanish_of_support μ h k
    intro n hn
    have hnk : ¬ n < k := by omega
    have hpow : c ^ n = c ^ k * c ^ (n - k) := by
      rw [← pow_add]
      congr 1
      omega
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, if_neg hnk]
    rw [hpow]
    ring
  rw [map_sub, map_smul, sub_eq_zero] at h0
  rw [h0, smul_eq_mul]

/-- An integer divisible by all powers of some `c ≥ 2` is zero. -/
theorem OMA.int_eq_zero_of_pow_dvd (c z : ℤ) (hc : 2 ≤ c) (h : ∀ k : ℕ, c ^ k ∣ z) : z = 0 := by
  apply Int.eq_zero_of_abs_lt_dvd (h z.natAbs)
  have h1 : (z.natAbs : ℤ) < (2 : ℤ) ^ z.natAbs := by
    exact_mod_cast Nat.lt_two_pow_self
  have h2 : (2 : ℤ) ^ z.natAbs ≤ c ^ z.natAbs := pow_le_pow_left₀ (by norm_num) hc _
  rw [Int.abs_eq_natAbs]
  omega

/-- If no nonzero element of `R` is divisible by all powers of `2`, nor by all powers of `3`,
then `R` is prespeckerian (Specker's argument). -/
theorem OMA.prespeckerian_of_sep {R : Type} [CommRing R]
    (h2 : ∀ z : R, (∀ k : ℕ, (2 : R) ^ k ∣ z) → z = 0)
    (h3 : ∀ z : R, (∀ k : ℕ, (3 : R) ^ k ∣ z) → z = 0) :
    OMA.S_mo_453777.Prespeckerian R := by
  intro μ h
  have hcop : ∀ n : ℕ, ∃ p : ℤ × ℤ, p.1 * 2 ^ n + p.2 * 3 ^ n = 1 := by
    intro n
    have h23 : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
    obtain ⟨x, y, hxy⟩ := (h23.pow : IsCoprime ((2 : ℤ) ^ n) ((3 : ℤ) ^ n))
    exact ⟨(x, y), hxy⟩
  choose p hp using hcop
  apply LinearMap.ext
  intro v
  have hv : v = (fun n => (2 : R) ^ n * (((p n).1 : R) * v n))
      + (fun n => (3 : R) ^ n * (((p n).2 : R) * v n)) := by
    funext n
    have hpn : (((p n).1 : ℤ) : R) * 2 ^ n + (((p n).2 : ℤ) : R) * 3 ^ n = 1 := by
      exact_mod_cast congrArg (Int.cast : ℤ → R) (hp n)
    simp only [Pi.add_apply]
    linear_combination (- v n) * hpn
  have k2 : μ (fun n => (2 : R) ^ n * (((p n).1 : R) * v n)) = 0 :=
    h2 _ (fun k => by
      obtain ⟨r, hr⟩ := OMA.dvd_of_geometric μ h 2 (fun n => ((p n).1 : R) * v n) k
      exact ⟨r, hr⟩)
  have k3 : μ (fun n => (3 : R) ^ n * (((p n).2 : R) * v n)) = 0 :=
    h3 _ (fun k => by
      obtain ⟨r, hr⟩ := OMA.dvd_of_geometric μ h 3 (fun n => ((p n).2 : R) * v n) k
      exact ⟨r, hr⟩)
  rw [hv, map_add, k2, k3]
  simp

/-- A form that is nonzero on every unit vector is not in the image of the biduality map. -/
theorem OMA.not_speckerian_of_form {R : Type} [CommRing R] (μ : (ℕ → R) →ₗ[R] R)
    (hμ : ∀ i : ℕ, μ (Pi.single i 1) ≠ 0) : ¬ OMA.S_mo_453777.Speckerian R := by
  intro hS
  obtain ⟨x, hx⟩ := hS μ
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset x.support
  apply hμ j
  rw [hx (Pi.single j 1)]
  apply Finset.sum_eq_zero
  intro i hi
  have hij : i ≠ j := fun hij => hj (hij ▸ hi)
  show (Pi.single j (1 : R) : ℕ → R) i * x i = 0
  rw [Pi.single_eq_of_ne hij, zero_mul]

theorem OMA.pi_sep (c : ℤ) (hc : 2 ≤ c) (z : ℕ → ℤ)
    (h : ∀ k : ℕ, (fun _ => c : ℕ → ℤ) ^ k ∣ z) : z = 0 := by
  funext m
  apply OMA.int_eq_zero_of_pow_dvd c _ hc
  intro k
  obtain ⟨r, hr⟩ := h k
  exact ⟨r m, by rw [hr]; simp⟩

theorem OMA.solution : type_of% @OMA.S_mo_453777.main :=
  ⟨ℕ → ℤ, inferInstance,
    OMA.prespeckerian_of_sep (OMA.pi_sep 2 (by norm_num)) (OMA.pi_sep 3 (by norm_num)),
    OMA.not_speckerian_of_form
      (@LinearMap.mk _ _ _ _ _ _ _ _ _ (Pi.Function.module ℕ (ℕ → ℤ) (ℕ → ℤ)) _
        ⟨fun v n => v n n, fun _ _ => rfl⟩ (fun _ _ => rfl))
      (fun i h => by
        have h1 : (Pi.single i (1 : ℕ → ℤ) : ℕ → ℕ → ℤ) i i = 0 := congrFun h i
        simp at h1)⟩

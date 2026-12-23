import OMAStatements.S_oeis_a147300

open OMA.S_oeis_a147300

namespace OMA.P_oeis_a147300

lemma rad_def (k : ℕ) : rad k = ∏ p ∈ k.primeFactors, p := rfl

lemma rad_eq_iff (x y : ℕ) : rad x = rad y ↔ x.primeFactors = y.primeFactors := by
  constructor
  · intro h
    have := congrArg Nat.primeFactors h
    rwa [rad_def, rad_def, Nat.primeFactors_prod_primeFactors,
      Nat.primeFactors_prod_primeFactors] at this
  · intro h
    rw [rad_def, rad_def, h]

lemma rad_le_of_dvd (x y : ℕ) (hxy : x ∣ y) (hy : y ≠ 0) : rad x ≤ rad y := by
  rw [rad_def, rad_def]
  apply Finset.prod_le_prod_of_subset_of_one_le' (Nat.primeFactors_mono hxy hy)
  intro i hi _
  exact (Nat.prime_of_mem_primeFactors hi).one_lt.le

lemma pf_triple (m n : ℕ) (hm : 0 < m) (hmn : m < n) :
    (m * n * (n - m)).primeFactors = m.primeFactors ∪ n.primeFactors ∪ (n - m).primeFactors := by
  rw [Nat.primeFactors_mul (Nat.mul_ne_zero (by omega) (by omega)) (by omega),
    Nat.primeFactors_mul (by omega) (by omega)]

lemma a_spec (n : ℕ) (hn : 2 ≤ n) : ∃ m0, 1 ≤ m0 ∧ m0 ≤ n - 1 ∧ a n = m0 ∧
    ∀ m, 1 ≤ m → m ≤ n - 1 → key n m0 ≤ key n m := by
  have hs : (Finset.Icc 1 (n - 1)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have ha : a n = ((Finset.Icc 1 (n - 1)).image (key n)).min' (hs.image (key n)) % n := by
    rw [a, dif_pos hn]
  have hK := Finset.min'_mem ((Finset.Icc 1 (n - 1)).image (key n)) (hs.image (key n))
  obtain ⟨m0, hm0, hkey⟩ := Finset.mem_image.mp hK
  rw [Finset.mem_Icc] at hm0
  refine ⟨m0, hm0.1, hm0.2, ?_, ?_⟩
  · rw [ha, ← hkey, key, Nat.mul_comm, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  · intro m h1 h2
    rw [hkey]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨h1, h2⟩))

lemma lex (n m0 m : ℕ) (h0 : m0 < n) (h : m < n)
    (hk : key n m0 ≤ key n m) :
    rad (m0 * n * (n - m0)) ≤ rad (m * n * (n - m)) ∧
    (rad (m * n * (n - m)) = rad (m0 * n * (n - m0)) → m0 ≤ m) := by
  unfold key at hk
  constructor
  · by_contra hc
    rw [Nat.not_le] at hc
    have : (rad (m * n * (n - m)) + 1) * n ≤ rad (m0 * n * (n - m0)) * n :=
      Nat.mul_le_mul_right _ hc
    rw [Nat.add_mul] at this
    omega
  · intro he
    rw [he] at hk
    omega

lemma sym (n m : ℕ) (h : m ≤ n) : rad ((n - m) * n * (n - (n - m))) = rad (m * n * (n - m)) := by
  rw [Nat.sub_sub_self h]
  congr 1
  ring

end OMA.P_oeis_a147300

open OMA.P_oeis_a147300 in
theorem OMA.solution : type_of% @OMA.S_oeis_a147300.main := by
  intro n hn
  obtain ⟨m0, h1, h2, ha, hmin⟩ := a_spec n hn
  rw [ha]
  have hlo : ∀ m, 0 < m → m < n →
      rad (m0 * n * (n - m0)) ≤ rad (m * n * (n - m)) ∧
      (rad (m * n * (n - m)) = rad (m0 * n * (n - m0)) → m0 ≤ m) := by
    intro m hm hmn
    exact lex n m0 m (by omega) hmn (hmin m (by omega) (by omega))
  have hhalf : m0 ≤ n / 2 := by
    by_contra hc
    have := (hlo (n - m0) (by omega) (by omega)).2 (sym n m0 (by omega))
    omega
  refine ⟨by omega, by omega, fun m hm hmn => (hlo m hm hmn).1,
    fun m hm hmn he => (hlo m hm hmn).2 he, hhalf, ?_⟩
  intro hev
  have hbound : ∀ m, 0 < m → m < n → rad n ≤ rad (m * n * (n - m)) := by
    intro m hm hmn
    apply rad_le_of_dvd
    · exact ⟨m * (n - m), by ring⟩
    · have : 0 < n - m := by omega
      positivity
  have hiff : ∀ m, 0 < m → m < n → (rad (m * n * (n - m)) = rad n ↔
      m.primeFactors ⊆ n.primeFactors ∧ (n - m).primeFactors ⊆ n.primeFactors) := by
    intro m hm hmn
    rw [rad_eq_iff, pf_triple m n hm hmn]
    constructor
    · intro h
      rw [← h]
      exact ⟨fun x hx => by simp [hx], fun x hx => by simp [hx]⟩
    · rintro ⟨ha, hb⟩
      apply Finset.Subset.antisymm
      · exact Finset.union_subset (Finset.union_subset ha le_rfl) hb
      · intro x hx
        simp [hx]
  obtain ⟨k, hk⟩ := hev
  have hk0 : 0 < k := by omega
  have hmid : rad (k * n * (n - k)) = rad n := by
    rw [hiff k hk0 (by omega)]
    have hkn : n - k = k := by omega
    rw [hkn]
    have : k.primeFactors ⊆ n.primeFactors :=
      Nat.primeFactors_mono ⟨2, by omega⟩ (by omega)
    exact ⟨this, this⟩
  have heq : rad (m0 * n * (n - m0)) = rad n := by
    apply le_antisymm
    · rw [← hmid]
      exact (hlo k hk0 (by omega)).1
    · exact hbound m0 (by omega) (by omega)
  refine ⟨heq, ?_⟩
  intro m hm hmn
  rw [heq]
  exact hiff m hm hmn

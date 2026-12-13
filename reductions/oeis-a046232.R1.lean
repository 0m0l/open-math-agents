import OMAStatements.S_oeis_a046232

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

open OMA.S_oeis_a046232

private lemma ofDigits4_replicate_zero (m : ℕ) :
    Nat.ofDigits 4 (List.replicate m 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih]

private def palDigits (m : ℕ) : List ℕ :=
  [1] ++ List.replicate m 0 ++ [3] ++ List.replicate m 0 ++ [3] ++ List.replicate m 0 ++ [1]

private lemma palDigits_reverse (m : ℕ) : (palDigits m).reverse = palDigits m := by
  unfold palDigits
  simp [List.reverse_append, List.append_assoc]

private lemma palDigits_ofDigits (m : ℕ) :
    Nat.ofDigits 4 (palDigits m) = (4 ^ (m + 1) + 1) ^ 3 := by
  unfold palDigits
  simp only [List.append_assoc, Nat.ofDigits_append, ofDigits4_replicate_zero,
    List.length_singleton, List.length_replicate]
  have h1 : Nat.ofDigits 4 [1] = 1 := rfl
  have h3 : Nat.ofDigits 4 [3] = 3 := rfl
  rw [h1, h3]
  simp only [pow_add, pow_one]
  ring

private lemma palDigits_lt4 (m : ℕ) : ∀ d ∈ palDigits m, d < 4 := by
  intro d hd
  unfold palDigits at hd
  simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hd
  rcases hd with (((((h | ⟨_, h⟩) | h) | ⟨_, h⟩) | h) | ⟨_, h⟩) | h <;> omega

private lemma palDigits_getLast_ne_zero (m : ℕ) (h : palDigits m ≠ []) :
    (palDigits m).getLast h ≠ 0 := by
  have hlast : (palDigits m).getLast h = 1 := by
    unfold palDigits
    simp
  rw [hlast]
  decide

private lemma propP_zero : P 0 := by
  refine ⟨⟨0, by ring⟩, ?_⟩
  decide

private lemma propP_one : P 1 := by
  refine ⟨⟨1, by ring⟩, ?_⟩
  decide

private lemma propP_binom_cube (n : ℕ) (hn : 0 < n) : P ((4 ^ n + 1) ^ 3) := by
  refine ⟨⟨4 ^ n + 1, rfl⟩, ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [← palDigits_ofDigits m,
      Nat.digits_ofDigits 4 (by decide) (palDigits m) (palDigits_lt4 m) (palDigits_getLast_ne_zero m)]
  exact palDigits_reverse m

private lemma not_pal_even_cube (k : ℕ) (hk0 : 0 < k) (hke : k % 2 = 0) :
    (Nat.digits 4 (k ^ 3)).reverse ≠ Nat.digits 4 (k ^ 3) := by
  intro hrev
  set m := k ^ 3
  have hm0 : m ≠ 0 := by positivity
  have hm4 : m % 4 = 0 := by
    obtain ⟨u, rfl⟩ : 2 ∣ k := Nat.dvd_of_mod_eq_zero hke
    have : m = 8 * u ^ 3 := by unfold m; ring
    omega
  have hcons := Nat.digits_eq_cons_digits_div (b := 4) (n := m) (by decide) hm0
  rw [hm4] at hcons
  have hne : Nat.digits 4 m ≠ [] := by
    rw [hcons]
    simp
  have hlast_ne : (Nat.digits 4 m).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero 4 hm0
  have hhead1 : ((Nat.digits 4 m).reverse).head? = some ((Nat.digits 4 m).getLast hne) := by
    rw [List.head?_reverse, List.getLast?_eq_some_getLast hne]
  have hhead2 : ((Nat.digits 4 m).reverse).head? = some 0 := by
    rw [hrev, hcons]
    rfl
  rw [hhead2] at hhead1
  exact hlast_ne (Option.some.inj hhead1).symm

private def cubeEnum (j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | 1 => 1
  | m + 2 => (4 ^ (m + 1) + 1) ^ 3

private lemma cubeEnum_step_lt (j : ℕ) : cubeEnum j < cubeEnum (j + 1) := by
  match j with
  | 0 => decide
  | 1 => decide
  | m + 2 =>
    simp only [cubeEnum]
    exact Nat.pow_lt_pow_left
      (Nat.add_lt_add_right (Nat.pow_lt_pow_right (by decide) (by omega)) 1) (by decide)

private lemma cubeEnum_strictMono : StrictMono cubeEnum :=
  strictMono_nat_of_lt_succ cubeEnum_step_lt

private lemma propP_iff_in_cubeEnum
    (h₁ : ∀ k : ℕ, 1 < k → k % 4 = 1 → (Nat.digits 4 (k ^ 3)).reverse = Nat.digits 4 (k ^ 3) →
      ∃ n : ℕ, 0 < n ∧ k = 4 ^ n + 1)
    (h₂ : ∀ k : ℕ, k % 4 = 3 → (Nat.digits 4 (k ^ 3)).reverse = Nat.digits 4 (k ^ 3) → False)
    (m : ℕ) :
    P m ↔ ∃ j : ℕ, cubeEnum j = m := by
  constructor
  · rintro ⟨⟨k, rfl⟩, hpal⟩
    by_cases hk0 : k = 0
    · subst hk0; exact ⟨0, rfl⟩
    · by_cases hk1 : k = 1
      · subst hk1; exact ⟨1, rfl⟩
      · have hmod : k % 2 = 0 ∨ k % 4 = 1 ∨ k % 4 = 3 := by omega
        rcases hmod with hev | h41 | h43
        · exact False.elim (not_pal_even_cube k (by omega) hev hpal)
        · obtain ⟨n, hn0, rfl⟩ := h₁ k (by omega) h41 hpal
          refine ⟨n + 1, ?_⟩
          obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
          rfl
        · exact False.elim (h₂ k h43 hpal)
  · rintro ⟨j, rfl⟩
    match j with
    | 0 => exact propP_zero
    | 1 => exact propP_one
    | u + 2 => exact propP_binom_cube (u + 1) (by omega)

private lemma strictMono_eq_of_same_pred {p : ℕ → Prop} {f : ℕ → ℕ}
    (hf : StrictMono f) (hp : ∀ m, p m ↔ ∃ k, f k = m) :
    ∀ k, Nat.nth p k = f k := by
  have hinf : (Set.ofPred p).Infinite := by
    refine Set.infinite_of_injective_forall_mem hf.injective ?_
    intro k
    exact (hp (f k)).mpr ⟨k, rfl⟩
  have hg_mono : StrictMono (Nat.nth p) := Nat.nth_strictMono hinf
  have hg_mem : ∀ k, p (Nat.nth p k) := Nat.nth_mem_of_infinite hinf
  have hg_surj : ∀ m, p m → ∃ j, Nat.nth p j = m := by
    let _ : DecidablePred p := Classical.decPred p
    intro m hm
    exact ⟨Nat.count p m, Nat.nth_count hm⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    obtain ⟨j₁, hj₁⟩ := (hp (Nat.nth p k)).mp (hg_mem k)
    have hkj₁ : k ≤ j₁ := by
      by_contra hlt
      have hlt' : j₁ < k := by omega
      have heq := ih j₁ hlt'
      rw [hj₁] at heq
      exact absurd (hg_mono.injective heq) (by omega)
    have hle₁ : f k ≤ Nat.nth p k := by
      rw [← hj₁]
      exact hf.monotone hkj₁
    obtain ⟨j₂, hj₂⟩ := hg_surj (f k) ((hp (f k)).mpr ⟨k, rfl⟩)
    have hkj₂ : k ≤ j₂ := by
      by_contra hlt
      have hlt' : j₂ < k := by omega
      have heq := ih j₂ hlt'
      rw [hj₂] at heq
      exact absurd (hf.injective heq) (by omega)
    have hle₂ : Nat.nth p k ≤ f k := by
      rw [← hj₂]
      exact hg_mono.monotone hkj₂
    omega

private lemma closed_form
    (h₁ : ∀ k : ℕ, 1 < k → k % 4 = 1 → (Nat.digits 4 (k ^ 3)).reverse = Nat.digits 4 (k ^ 3) →
      ∃ n : ℕ, 0 < n ∧ k = 4 ^ n + 1)
    (h₂ : ∀ k : ℕ, k % 4 = 3 → (Nat.digits 4 (k ^ 3)).reverse = Nat.digits 4 (k ^ 3) → False) :
    (a 1 = 0 ∧ a 2 = 1) ∧
    ∀ n : ℕ, 0 < n → a (n + 2) = 64 ^ n + 3 * 16 ^ n + 3 * 4 ^ n + 1 := by
  have hnth := strictMono_eq_of_same_pred cubeEnum_strictMono (propP_iff_in_cubeEnum h₁ h₂)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold a; exact hnth 0
  · unfold a; exact hnth 1
  · intro n hn
    unfold a
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    change Nat.nth P (u + 1 + 2 - 1) = 64 ^ (u + 1) + 3 * 16 ^ (u + 1) + 3 * 4 ^ (u + 1) + 1
    rw [show u + 1 + 2 - 1 = u + 2 by omega, hnth (u + 2)]
    simp only [cubeEnum]
    have h64 : (64 : ℕ) ^ (u + 1) = (4 ^ (u + 1)) ^ 3 := by
      rw [← pow_mul, show (64 : ℕ) = 4 ^ 3 by decide, ← pow_mul]
      congr 1; omega
    have h16 : (16 : ℕ) ^ (u + 1) = (4 ^ (u + 1)) ^ 2 := by
      rw [← pow_mul, show (16 : ℕ) = 4 ^ 2 by decide, ← pow_mul]
      congr 1; omega
    rw [h64, h16]
    ring

private def aSeqZ (n : ℕ) : ℤ :=
  match n with
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | m + 3 => 64 ^ (m + 1) + 3 * 16 ^ (m + 1) + 3 * 4 ^ (m + 1) + 1

private lemma aSeqZ_rec (k : ℕ) :
    aSeqZ (k + 7) - 85 * aSeqZ (k + 6) + 1428 * aSeqZ (k + 5) -
      5440 * aSeqZ (k + 4) + 4096 * aSeqZ (k + 3) = 0 := by
  simp only [aSeqZ, pow_add]
  norm_num
  ring

open PowerSeries in
private lemma gf_from_closed_form
    (h1 : a 1 = 0) (h2 : a 2 = 1)
    (hc : ∀ n : ℕ, 0 < n → a (n + 2) = 64 ^ n + 3 * 16 ^ n + 3 * 4 ^ n + 1) :
    (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) *
        ((1 - X) * (1 - 4 * X) * (1 - 16 * X) * (1 - 64 * X)) =
      X ^ 2 * (1 + 40 * X - 4284 * X ^ 2 + 30080 * X ^ 3 - 28672 * X ^ 4) := by
  have hF_eq :
      (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) =
      PowerSeries.mk aSeqZ := by
    ext n
    simp only [coeff_mk]
    match n with
    | 0 => rfl
    | 1 => simp [h1, aSeqZ]
    | 2 => simp [h2, aSeqZ]
    | m + 3 =>
      rw [if_neg (by omega), hc (m + 1) (by omega)]
      simp [aSeqZ]
  rw [hF_eq]
  set F : PowerSeries ℤ := PowerSeries.mk aSeqZ with hF
  have hlhs :
      F * ((1 - X) * (1 - 4 * X) * (1 - 16 * X) * (1 - 64 * X)) =
      F + (-85 : ℤ) • (F * X ^ 1) + (1428 : ℤ) • (F * X ^ 2) +
        (-5440 : ℤ) • (F * X ^ 3) + (4096 : ℤ) • (F * X ^ 4) := by
    simp only [zsmul_eq_mul]
    ring
  have hrhs :
      (X ^ 2 * (1 + 40 * X - 4284 * X ^ 2 + 30080 * X ^ 3 - 28672 * X ^ 4) : PowerSeries ℤ) =
      (1 : ℤ) • X ^ 2 + (40 : ℤ) • X ^ 3 + (-4284 : ℤ) • X ^ 4 +
        (30080 : ℤ) • X ^ 5 + (-28672 : ℤ) • X ^ 6 := by
    simp only [zsmul_eq_mul]
    ring
  rw [hlhs, hrhs]
  ext n
  simp only [map_add, map_zsmul, coeff_mul_X_pow', hF, coeff_mk, coeff_X_pow]
  simp only [zsmul_eq_mul]
  by_cases hn : 7 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
    simp only [show 1 ≤ k + 7 by omega, show 2 ≤ k + 7 by omega,
      show 3 ≤ k + 7 by omega, show 4 ≤ k + 7 by omega,
      show k + 7 ≠ 2 by omega, show k + 7 ≠ 3 by omega,
      show k + 7 ≠ 4 by omega, show k + 7 ≠ 5 by omega,
      show k + 7 ≠ 6 by omega, ite_true, ite_false]
    have hrec := aSeqZ_rec k
    rw [show k + 7 - 1 = k + 6 by omega, show k + 7 - 2 = k + 5 by omega,
        show k + 7 - 3 = k + 4 by omega, show k + 7 - 4 = k + 3 by omega]
    push_cast
    linarith
  · interval_cases n <;> decide

namespace OMA.R_oeis_a046232_R1

/-- Every cube greater than 1 with base-4 root congruent to 1 mod 4 that is a base-4 palindrome has root 4^n + 1. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 < k → k % 4 = 1 →
    (Nat.digits 4 (k ^ 3)).reverse = Nat.digits 4 (k ^ 3) →
    ∃ n : ℕ, 0 < n ∧ k = 4 ^ n + 1

/-- No integer congruent to 3 mod 4 has a cube whose base-4 representation is a palindrome. -/
def H2 : Prop :=
  ∀ k : ℕ, k % 4 = 3 →
    (Nat.digits 4 (k ^ 3)).reverse = Nat.digits 4 (k ^ 3) → False

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a046232.main := by
  intro h₁ h₂
  obtain ⟨⟨ha1, ha2⟩, hcf⟩ := closed_form h₁ h₂
  exact ⟨hcf, gf_from_closed_form ha1 ha2 hcf⟩

end OMA.R_oeis_a046232_R1

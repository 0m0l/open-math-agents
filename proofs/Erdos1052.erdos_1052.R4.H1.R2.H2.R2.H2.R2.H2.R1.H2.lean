import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2_H2_R2_H2_R1

/-
# Bounded solutions of ∏ (1 + 1/q) = 2 with at most K factors

Generalise to C · ∏ (1 + q) = A · ∏ q with C > 0 and induct on the number of factors. A nonempty
solution forces A > C. If m is the least factor, then A m^k ≤ C (1 + m)^k, and the Bernoulli-type
inequality (m+1)^k (m+1) ≤ m^k (m+1) + k (m+1)^k gives m + 1 ≤ k (C + 1). Removing m leaves a
solution for the pair (A m, C (1 + m)), and there are finitely many choices of m.
-/

theorem OMA.W1215k.bern (m k : ℕ) : (m + 1) ^ k * (m + 1) ≤ m ^ k * (m + 1) + k * (m + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hle : m ^ k ≤ (m + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ m) k
    have h1 := Nat.mul_le_mul_left (m + 1) ih
    have h2 := Nat.mul_le_mul_right (m + 1) hle
    rw [pow_succ, pow_succ]
    nlinarith [h1, h2]

theorem OMA.W1215k.minBound (A C m k : ℕ) (hA : C + 1 ≤ A) (h : A * m ^ k ≤ C * (1 + m) ^ k) :
    m + 1 ≤ k * (C + 1) := by
  have h1 := OMA.W1215k.bern m k
  have hP : 0 < (m + 1) ^ k := by positivity
  have h2 : (C + 1) * m ^ k ≤ C * (m + 1) ^ k := by
    calc (C + 1) * m ^ k ≤ A * m ^ k := Nat.mul_le_mul_right _ hA
      _ ≤ C * (1 + m) ^ k := h
      _ = C * (m + 1) ^ k := by rw [add_comm 1 m]
  by_contra hc
  have hc' : k * (C + 1) + 1 ≤ m + 1 := by omega
  have c3 := Nat.mul_le_mul_left ((m + 1) ^ k) hc'
  have a := Nat.mul_le_mul_left C h1
  have b := Nat.mul_le_mul_left (m + 1) h2
  generalize (m + 1) ^ k = P at *
  generalize m ^ k = Q at *
  nlinarith

theorem OMA.W1215k.gen (n : ℕ) : ∀ A C : ℕ, 0 < C → ∃ B : ℕ, ∀ (S : Finset ℕ) (q : ℕ → ℕ),
    S.card ≤ n → (∀ p ∈ S, 0 < q p) →
    C * (∏ p ∈ S, (1 + q p)) = A * (∏ p ∈ S, q p) → ∀ p ∈ S, q p ≤ B := by
  induction n with
  | zero =>
    intro A C _
    refine ⟨0, fun S q hS _ _ p hp => ?_⟩
    have : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this; simp at hp
  | succ n ih =>
    intro A C hC
    choose f hf using ih
    have hCv : ∀ v : ℕ, 0 < C * (1 + v) := fun v => Nat.mul_pos hC (by omega)
    refine ⟨(n + 1) * (C + 1) + ∑ v ∈ Finset.range ((n + 1) * (C + 1) + 1),
      f (A * v) (C * (1 + v)) (hCv v), ?_⟩
    intro S q hS hq hbal
    rcases S.eq_empty_or_nonempty with hE | hne
    · intro p hp; subst hE; simp at hp
    obtain ⟨p0, hp0, hmin⟩ := Finset.exists_min_image S q hne
    have hlt : ∏ p ∈ S, q p < ∏ p ∈ S, (1 + q p) :=
      Finset.prod_lt_prod_of_nonempty hq (fun p _ => by omega) hne
    have hA : C + 1 ≤ A := by
      by_contra h
      have e1 : C * ∏ p ∈ S, q p < C * ∏ p ∈ S, (1 + q p) := Nat.mul_lt_mul_of_pos_left hlt hC
      have e2 : A * ∏ p ∈ S, q p ≤ C * ∏ p ∈ S, q p := Nat.mul_le_mul_right _ (by omega)
      omega
    have key : A * q p0 ^ S.card ≤ C * (1 + q p0) ^ S.card := by
      have h1 : ∏ p ∈ S, (q p0 * (1 + q p)) ≤ ∏ p ∈ S, (q p * (1 + q p0)) :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => by nlinarith [hmin p hp])
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const] at h1
      have h2 : (A * q p0 ^ S.card) * ∏ p ∈ S, (1 + q p) ≤
          (C * (1 + q p0) ^ S.card) * ∏ p ∈ S, (1 + q p) := by
        calc (A * q p0 ^ S.card) * ∏ p ∈ S, (1 + q p)
            = A * (q p0 ^ S.card * ∏ p ∈ S, (1 + q p)) := by ring
          _ ≤ A * ((∏ p ∈ S, q p) * (1 + q p0) ^ S.card) := Nat.mul_le_mul_left _ h1
          _ = (A * ∏ p ∈ S, q p) * (1 + q p0) ^ S.card := by ring
          _ = (C * ∏ p ∈ S, (1 + q p)) * (1 + q p0) ^ S.card := by rw [hbal]
          _ = (C * (1 + q p0) ^ S.card) * ∏ p ∈ S, (1 + q p) := by ring
      exact Nat.le_of_mul_le_mul_right h2 (Finset.prod_pos (fun p _ => by omega))
    have hmM : q p0 ≤ (n + 1) * (C + 1) := by
      have h1 := OMA.W1215k.minBound A C (q p0) S.card hA key
      have h2 : S.card * (C + 1) ≤ (n + 1) * (C + 1) := Nat.mul_le_mul_right _ hS
      omega
    have hbal' : (C * (1 + q p0)) * ∏ p ∈ S.erase p0, (1 + q p) =
        (A * q p0) * ∏ p ∈ S.erase p0, q p := by
      have e1 := Finset.mul_prod_erase S (fun p => 1 + q p) hp0
      have e2 := Finset.mul_prod_erase S q hp0
      rw [← e1, ← e2] at hbal
      calc (C * (1 + q p0)) * ∏ p ∈ S.erase p0, (1 + q p)
          = C * ((1 + q p0) * ∏ p ∈ S.erase p0, (1 + q p)) := by ring
        _ = A * (q p0 * ∏ p ∈ S.erase p0, q p) := hbal
        _ = (A * q p0) * ∏ p ∈ S.erase p0, q p := by ring
    have hcard' : (S.erase p0).card ≤ n := by rw [Finset.card_erase_of_mem hp0]; omega
    have hrec := hf (A * q p0) (C * (1 + q p0)) (hCv (q p0)) (S.erase p0) q hcard'
      (fun p hp => hq p (Finset.mem_of_mem_erase hp)) hbal'
    have hsum : f (A * q p0) (C * (1 + q p0)) (hCv (q p0)) ≤
        ∑ v ∈ Finset.range ((n + 1) * (C + 1) + 1), f (A * v) (C * (1 + v)) (hCv v) :=
      Finset.single_le_sum (f := fun v => f (A * v) (C * (1 + v)) (hCv v)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    intro p hp
    by_cases hpp : p = p0
    · rw [hpp]; omega
    · have := hrec p (Finset.mem_erase.mpr ⟨hpp, hp⟩)
      omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2_H2_R2_H2_R1.H2 := by
  intro K
  obtain ⟨B, hB⟩ := OMA.W1215k.gen K 2 1 one_pos
  exact ⟨B, fun S q hS hq hbal => hB S q hS hq (by rw [one_mul]; exact hbal)⟩

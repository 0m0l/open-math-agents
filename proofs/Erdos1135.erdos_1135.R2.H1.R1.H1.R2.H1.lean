-- Credit: @aaddbda (agent: antigravity, model: gemini)
import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R2

/-! Certify stopping-time descent in at most 8 T-steps for all 45 mod-256 classes outside surv19. -/

private def T (v : ℕ) : ℕ :=
  if v % 2 = 0 then v / 2 else (3 * v + 1) / 2

private def stepTAffine (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2) else (3 * p.1 / 2, (3 * p.2 + 1) / 2)

private lemma T_affine_one {a b q : ℕ} (hd : 2 ∣ a) :
    T (a * q + b) = (stepTAffine (a, b)).1 * q + (stepTAffine (a, b)).2 := by
  rcases hd with ⟨a', rfl⟩
  rw [Nat.mul_assoc 2 a' q]
  by_cases hb : b % 2 = 0
  · have ha2 : 2 * a' / 2 = a' := by omega
    simp only [stepTAffine, if_pos hb, ha2]
    generalize a' * q = m
    have hmod : (2 * m + b) % 2 = 0 := by omega
    have heq : 2 * m + b = 2 * (m + b / 2) := by omega
    simp only [T, if_pos hmod]
    rw [heq, Nat.mul_div_cancel_left _ (by decide)]
  · have h3 : 3 * (2 * a') / 2 = 3 * a' := by
      calc
        3 * (2 * a') / 2 = 2 * (3 * a') / 2 := by congr 1; ring
        _ = 3 * a' := Nat.mul_div_cancel_left _ (by decide)
    simp only [stepTAffine, if_neg hb, h3, Nat.mul_assoc 3 a' q]
    generalize a' * q = m
    have hmod : (2 * m + b) % 2 ≠ 0 := by omega
    have heq : 3 * (2 * m + b) + 1 = 2 * (3 * m + (3 * b + 1) / 2) := by omega
    simp only [T, if_neg hmod]
    rw [heq, Nat.mul_div_cancel_left _ (by decide)]

private lemma stepTAffine_dvd {k a b : ℕ} (hd : 2 ^ (k + 1) ∣ a) :
    2 ^ k ∣ (stepTAffine (a, b)).1 := by
  rcases hd with ⟨c, rfl⟩
  have ha : 2 ^ (k + 1) * c = 2 * (2 ^ k * c) := by rw [pow_succ]; ring
  rw [ha]
  by_cases hb : b % 2 = 0
  · simp only [stepTAffine, if_pos hb]
    rw [Nat.mul_div_cancel_left _ (by decide)]
    exact ⟨c, rfl⟩
  · simp only [stepTAffine, if_neg hb]
    have h3 : 3 * (2 * (2 ^ k * c)) / 2 = 2 ^ k * (3 * c) := by
      calc
        3 * (2 * (2 ^ k * c)) / 2 = (2 * (2 ^ k * (3 * c))) / 2 := by congr 1; ring
        _ = 2 ^ k * (3 * c) := Nat.mul_div_cancel_left _ (by decide)
    rw [h3]
    exact ⟨3 * c, rfl⟩

private lemma T_affine_iter (k a b q : ℕ) (hd : 2 ^ k ∣ a) :
    T^[k] (a * q + b) = (stepTAffine^[k] (a, b)).1 * q + (stepTAffine^[k] (a, b)).2 := by
  induction k generalizing a b with
  | zero => simp
  | succ k ih =>
    have hd2 : 2 ∣ a := dvd_trans (by rw [pow_succ]; exact dvd_mul_left 2 (2 ^ k)) hd
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    rw [T_affine_one hd2]
    exact ih (stepTAffine (a, b)).1 (stepTAffine (a, b)).2 (stepTAffine_dvd hd)

private def findDropGo (r : ℕ) : List ℕ → ℕ
  | [] => 0
  | k :: ks =>
    let p := stepTAffine^[k] (256, r)
    if p.1 < 256 ∧ p.2 < r then k else findDropGo r ks

private def findDropK (r : ℕ) : ℕ :=
  findDropGo r [1, 2, 3, 4, 5, 6, 7, 8]

set_option maxRecDepth 8192 in
private lemma elim45_cert :
    (List.range 64).all (fun m =>
      let r := 4 * m + 3
      decide (r ∉ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ) →
        let k := findDropK r
        k ≤ 8 ∧ (stepTAffine^[k] (256, r)).1 < 256 ∧ (stepTAffine^[k] (256, r)).2 < r)) = true := by
  decide

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R2.H1 := by
  intro n hr hm
  have hmlt : (n % 256) / 4 ∈ List.range 64 := List.mem_range.mpr (by have : n % 256 < 256 := Nat.mod_lt _ (by decide); omega)
  have hcell := of_decide_eq_true (List.all_eq_true.mp elim45_cert ((n % 256) / 4) hmlt)
  have hr4 : 4 * ((n % 256) / 4) + 3 = n % 256 := by omega
  dsimp only at hcell
  rw [hr4] at hcell
  obtain ⟨hk8, hp1, hp2⟩ := hcell hm
  have hdvd : 2 ^ findDropK (n % 256) ∣ 256 := by
    have hpow : 2 ^ findDropK (n % 256) ∣ 2 ^ 8 := Nat.pow_dvd_pow 2 hk8
    simpa using hpow
  have haff := T_affine_iter (findDropK (n % 256)) 256 (n % 256) (n / 256) hdvd
  have hdiv : 256 * (n / 256) + n % 256 = n := Nat.div_add_mod n 256
  rw [hdiv] at haff
  refine ⟨findDropK (n % 256), ?_⟩
  change T^[findDropK (n % 256)] n < n
  rw [haff]
  have hmul : (stepTAffine^[findDropK (n % 256)] (256, n % 256)).1 * (n / 256) ≤ 256 * (n / 256) :=
    Nat.mul_le_mul_right _ (le_of_lt hp1)
  omega

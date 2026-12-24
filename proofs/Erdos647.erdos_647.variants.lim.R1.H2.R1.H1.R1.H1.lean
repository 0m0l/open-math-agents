import OMAReductions.R_Erdos647_erdos_647_variants_lim_R1_H2_R1_H1_R1
import Mathlib

/-! Even-predecessor divisor bound for `n ≥ 7` and `2882880` residue elimination for `n > 97368`. -/

-- Credit: @ava-huang-dev

private lemma four_le_even_divisors {q : ℕ} (hq : 3 ≤ q) :
    4 ≤ (2 * q).divisors.card := by
  have hne : 2 * q ≠ 0 := by omega
  have hsub : ({1, 2, q, 2 * q} : Finset ℕ) ⊆ (2 * q).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | hdq | hd2q
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, hne⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_mul_right 2 q, hne⟩
    · rw [hdq]; exact Nat.mem_divisors.mpr ⟨dvd_mul_left q 2, hne⟩
    · rw [hd2q]; exact Nat.mem_divisors.mpr ⟨dvd_refl (2 * q), hne⟩
  have hcard : ({1, 2, q, 2 * q} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp; omega
  exact hcard ▸ Finset.card_le_card hsub

private lemma sharpness_le_two (n : ℕ) (hn : 7 ≤ n) :
    ∃ m : ℕ, m < n ∧ n + 2 ≤ m + m.divisors.card := by
  let q := (n - 1) / 2
  have hdiv := four_le_even_divisors (q := q) (by dsimp [q]; omega)
  exact ⟨2 * q, by dsimp [q]; omega, by dsimp [q] at hdiv ⊢; omega⟩

private lemma divisor_pair_lower {m d : ℕ} (hdvd : d ∣ m) (hlarge : d * d < m) :
    2 * d.divisors.card ≤ m.divisors.card := by
  classical
  obtain ⟨q, rfl⟩ := hdvd
  have hd : 0 < d := by
    by_contra! hz
    have h0 : d = 0 := by omega
    simp [h0] at hlarge
  have hq : d < q := by
    by_contra! hle
    exact (not_lt_of_ge (Nat.mul_le_mul_left d hle)) hlarge
  have hqp : 0 < q := by omega
  let B := d.divisors.image (q * ·)
  have hdisj : Disjoint d.divisors B := by
    rw [Finset.disjoint_left]
    intro x hx hb
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have hu := Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors hx)
    have hl : q ≤ q * y := by simpa using Nat.mul_le_mul_left q (Nat.pos_of_mem_divisors hy)
    omega
  have hsub : d.divisors ∪ B ⊆ (d * q).divisors := by
    intro x hx
    refine Nat.mem_divisors.mpr ⟨?_, Nat.mul_ne_zero hd.ne' hqp.ne'⟩
    rcases Finset.mem_union.mp hx with h | h
    · exact (Nat.dvd_of_mem_divisors h).mul_right q
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      simpa only [Nat.mul_comm d q] using Nat.mul_dvd_mul_left q (Nat.dvd_of_mem_divisors hy)
  have hcardB : B.card = d.divisors.card :=
    Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hqp h)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hcardB] at hcard
  omega

private lemma residue_contradiction {n W P r b k d : ℕ} (hlarge : 97368 < n)
    (pass : ∀ k : ℕ, 0 < k → k < n → (n - k).divisors.card ≤ k + 2)
    (hrep : n = W * r + (W * P) * b)
    (hk : 0 < k) (hbefore : k ≤ W * r) (hsmall : d * d + k ≤ 97368)
    (hperiod : d ∣ W * P) (hoffset : d ∣ W * r - k)
    (hmany : k + 2 < 2 * d.divisors.card) : False := by
  have heqn : n - k = (W * r - k) + (W * P) * b := by omega
  have hdvd : d ∣ n - k := heqn ▸ dvd_add hoffset (hperiod.mul_right b)
  have hlower := divisor_pair_lower hdvd (by omega)
  exact (not_lt_of_ge (hlower.trans (pass k hk (by omega)))) hmany

private lemma lift_wheel {n W P : ℕ} (hP : 0 < P) (hlarge : 97368 < n)
    (pass : ∀ k : ℕ, 0 < k → k < n → (n - k).divisors.card ≤ k + 2)
    (hW : W ∣ n) (cert : Fin P → ℕ × ℕ)
    (hcert : ∀ j : Fin P, j.val ≠ 0 →
      0 < (cert j).1 ∧ (cert j).1 ≤ W * j.val ∧
      (cert j).2 * (cert j).2 + (cert j).1 ≤ 97368 ∧
      (cert j).2 ∣ W * P ∧ (cert j).2 ∣ W * j.val - (cert j).1 ∧
      (cert j).1 + 2 < 2 * (cert j).2.divisors.card) :
    W * P ∣ n := by
  obtain ⟨t, rfl⟩ := hW
  let r := t % P
  have hr : r < P := Nat.mod_lt t hP
  by_cases hr0 : r = 0
  · obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hr0
    exact ⟨q, by rw [hq, ← mul_assoc]⟩
  · exfalso
    obtain ⟨hk, hbefore, hsmall, hperiod, hoffset, hmany⟩ := hcert ⟨r, hr⟩ hr0
    have hrep : W * t = W * r + (W * P) * (t / P) := by
      calc
        W * t = W * (r + P * (t / P)) := congrArg (W * ·) (Nat.mod_add_div t P).symm
        _ = W * r + (W * P) * (t / P) := by ring
    exact residue_contradiction hlarge pass hrep hk hbefore hsmall hperiod hoffset hmany

private lemma two_class_wheel (n : ℕ) (hlarge : 97368 < n)
    (hbound : ∀ m : ℕ, m < n → m + m.divisors.card ≤ n + 2) :
    720720 ∣ n ∨ ∃ u : ℕ, n = 360360 * (8 * u + 3) := by
  have pass : ∀ k : ℕ, 0 < k → k < n → (n - k).divisors.card ≤ k + 2 := fun k _ hkn => by
    have := hbound (n - k) (by omega); omega
  have w2 : 1 * 2 ∣ n := lift_wheel (by decide) hlarge pass (one_dvd n)
    (fun _ => (1, 2)) (by decide)
  have w4 : 2 * 2 ∣ n := lift_wheel (by decide) hlarge pass (by simpa using w2)
    (fun _ => (2, 4)) (by decide)
  have w12 : 4 * 3 ∣ n := lift_wheel (by decide) hlarge pass (by simpa using w4)
    (fun j => if j.val = 1 then (1, 3) else (2, 6)) (by decide)
  have w24 : 12 * 2 ∣ n := lift_wheel (by decide) hlarge pass (by simpa using w12)
    (fun _ => (4, 8)) (by decide)
  have w120 : 24 * 5 ∣ n := lift_wheel (by decide) hlarge pass (by simpa using w24)
    (fun j => match j.val with | 1 => (4, 10) | 2 => (3, 15) | 3 => (2, 10) | _ => (1, 5))
    (by decide)
  have w360 : 120 * 3 ∣ n := lift_wheel (by decide) hlarge pass (by simpa using w120)
    (fun j => if j.val = 1 then (3, 9) else (6, 18)) (by decide)
  have w2520 : 360 * 7 ∣ n := lift_wheel (by decide) hlarge pass (by simpa using w360)
    (fun j => match j.val with
      | 1 => (3, 21) | 2 => (6, 42) | 3 => (2, 14) | 4 => (5, 35) | 5 => (1, 7) | _ => (4, 14))
    (by decide)
  have w27720 : 2520 * 11 ∣ n := lift_wheel (by decide) hlarge pass (by simpa using w2520)
    (fun j => match j.val with
      | 1 => (1, 11) | 2 => (2, 22) | 3 => (3, 33) | 4 => (4, 22) | 5 => (5, 55)
      | 6 => (6, 66) | 7 => (18, 198) | 8 => (8, 44) | 9 => (9, 99) | _ => (10, 110))
    (by decide)
  have w360360 : 27720 * 13 ∣ n := lift_wheel (by decide) hlarge pass (by simpa using w27720)
    (fun j => match j.val with
      | 1 => (4, 26) | 2 => (8, 52) | 3 => (12, 78) | 4 => (3, 39) | 5 => (20, 260)
      | 6 => (24, 312) | 7 => (2, 26) | 8 => (6, 78) | 9 => (10, 130) | 10 => (1, 13)
      | 11 => (5, 65) | _ => (9, 117))
    (by decide)
  have hbase : 360360 ∣ n := by simpa using w360360
  obtain ⟨t, rfl⟩ := hbase
  let r := t % 8
  have hr : r < 8 := Nat.mod_lt t (by decide)
  have hrep : 360360 * t = 360360 * r + (360360 * 8) * (t / 8) := by
    calc
      360360 * t = 360360 * (r + 8 * (t / 8)) := congrArg (360360 * ·) (Nat.mod_add_div t 8).symm
      _ = 360360 * r + (360360 * 8) * (t / 8) := by ring
  have hodd_cert : ∀ j : Fin 8, j.val ∈ ({1, 5, 7} : Finset ℕ) →
      let p := if j.val = 7 then (24, 192) else (8, 32)
      0 < p.1 ∧ p.1 ≤ 360360 * j.val ∧ p.2 * p.2 + p.1 ≤ 97368 ∧
      p.2 ∣ 360360 * 8 ∧ p.2 ∣ 360360 * j.val - p.1 ∧ p.1 + 2 < 2 * p.2.divisors.card := by
    decide
  interval_cases r
  · exact Or.inl ⟨t / 8 * 4, by omega⟩
  · exfalso
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hodd_cert ⟨1, by decide⟩ (by decide)
    exact residue_contradiction hlarge pass hrep h1 h2 h3 h4 h5 h6
  · exact Or.inl ⟨t / 8 * 4 + 1, by omega⟩
  · exact Or.inr ⟨t / 8, by omega⟩
  · exact Or.inl ⟨t / 8 * 4 + 2, by omega⟩
  · exfalso
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hodd_cert ⟨5, by decide⟩ (by decide)
    exact residue_contradiction hlarge pass hrep h1 h2 h3 h4 h5 h6
  · exact Or.inl ⟨t / 8 * 4 + 3, by omega⟩
  · exfalso
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hodd_cert ⟨7, by decide⟩ (by decide)
    exact residue_contradiction hlarge pass hrep h1 h2 h3 h4 h5 h6

theorem OMA.solution :
    OMA.R_Erdos647_erdos_647_variants_lim_R1_H2_R1_H1_R1.H1 :=
  ⟨sharpness_le_two, two_class_wheel⟩

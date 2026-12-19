import OMAStatements.S_oeis_a350606
import Mathlib

namespace OMA.Aux350606

open OMA.S_oeis_a350606

def L : ℕ → ℕ → Finset ℕ
  | 0, x => {x}
  | m + 1, x => L m (2 * x + 1) ∪ L m (3 * x + 1)

lemma row_succ (n : ℕ) : row (n + 1) =
    row n ∪ (row n).image (fun x => 2 * x + 1) ∪ (row n).image (fun x => 3 * x + 1) := by
  rw [row, Finset.image_id']

lemma row_mono (n : ℕ) : row n ⊆ row (n + 1) := by
  rw [row_succ]
  intro y hy
  simp [hy]

lemma mem_f {n x : ℕ} (h : x ∈ row n) : 2 * x + 1 ∈ row (n + 1) := by
  rw [row_succ]
  simp only [Finset.mem_union, Finset.mem_image]
  exact Or.inl (Or.inr ⟨x, h, rfl⟩)

lemma mem_g {n x : ℕ} (h : x ∈ row n) : 3 * x + 1 ∈ row (n + 1) := by
  rw [row_succ]
  simp only [Finset.mem_union, Finset.mem_image]
  exact Or.inr ⟨x, h, rfl⟩

lemma L_sub : ∀ m x k, x ∈ row k → L m x ⊆ row (k + m) := by
  intro m
  induction m with
  | zero =>
    intro x k hx
    simpa [L] using hx
  | succ m ih =>
    intro x k hx
    have h1 := ih (2 * x + 1) (k + 1) (mem_f hx)
    have h2 := ih (3 * x + 1) (k + 1) (mem_g hx)
    rw [show k + (m + 1) = k + 1 + m by omega]
    simp only [L]
    exact Finset.union_subset h1 h2

lemma L_bound : ∀ m x, 1 ≤ x → ∀ v ∈ L m x, ∃ p q : ℕ, p + q = m ∧
    2 ^ p * 3 ^ q * (2 * x + 1) < 2 * (v + 1) ∧ 2 * (v + 1) ≤ 2 ^ p * 3 ^ q * (2 * x + 2) := by
  intro m
  induction m with
  | zero =>
    intro x _ v hv
    simp only [L, Finset.mem_singleton] at hv
    subst hv
    exact ⟨0, 0, rfl, by simp only [pow_zero, one_mul]; omega, by simp only [pow_zero, one_mul]; omega⟩
  | succ m ih =>
    intro x hx v hv
    simp only [L, Finset.mem_union] at hv
    rcases hv with hv | hv
    · obtain ⟨p, q, hpq, h1, h2⟩ := ih (2 * x + 1) (by omega) v hv
      refine ⟨p + 1, q, by omega, ?_, ?_⟩
      · have hB : 0 < 2 ^ p * 3 ^ q := by positivity
        rw [pow_succ]
        nlinarith
      · rw [pow_succ]
        nlinarith
    · obtain ⟨p, q, hpq, h1, h2⟩ := ih (3 * x + 1) (by omega) v hv
      refine ⟨p, q + 1, by omega, ?_, ?_⟩
      · rw [pow_succ]
        nlinarith
      · have hB : 0 < 2 ^ p * 3 ^ q := by positivity
        rw [pow_succ]
        nlinarith

lemma L_disj (m x : ℕ) (hx : 1 ≤ x) : Disjoint (L m (2 * x + 1)) (L m (3 * x + 1)) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  obtain ⟨p, q, hpq, h1, h2⟩ := L_bound m (2 * x + 1) (by omega) v hv1
  obtain ⟨p', q', hpq', h3, h4⟩ := L_bound m (3 * x + 1) (by omega) v hv2
  rcases le_or_gt q q' with hq | hq
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
    have hp : p = p' + d := by omega
    subst hp
    have hd : 2 ^ d ≤ 3 ^ d := Nat.pow_le_pow_left (by norm_num) d
    have hle : 2 ^ (p' + d) * 3 ^ q ≤ 2 ^ p' * 3 ^ (q + d) := by
      rw [pow_add, pow_add]
      have : 0 < 2 ^ p' * 3 ^ q := by positivity
      calc 2 ^ p' * 2 ^ d * 3 ^ q = (2 ^ p' * 3 ^ q) * 2 ^ d := by ring
        _ ≤ (2 ^ p' * 3 ^ q) * 3 ^ d := Nat.mul_le_mul_left _ hd
        _ = 2 ^ p' * (3 ^ q * 3 ^ d) := by ring
    set B1 := 2 ^ (p' + d) * 3 ^ q
    set B2 := 2 ^ p' * 3 ^ (q + d)
    nlinarith
  · rcases Nat.lt_or_ge q (q' + 2) with hq2 | hq2
    · have hq3 : q = q' + 1 := by omega
      have hp : p' = p + 1 := by omega
      subst hq3 hp
      have hC : 0 < 2 ^ p * 3 ^ q' := by positivity
      rw [pow_succ] at h1 h2
      rw [pow_succ] at h3 h4
      nlinarith
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hq2
      have hp : p' = p + 2 + d := by omega
      subst hd hp
      have hd' : 2 ^ d ≤ 3 ^ d := Nat.pow_le_pow_left (by norm_num) d
      have hC : 0 < 2 ^ p * 3 ^ q' := by positivity
      have e1 : 2 ^ p * 3 ^ (q' + 2 + d) = (2 ^ p * 3 ^ q') * 9 * 3 ^ d := by
        rw [pow_add, pow_add]; ring
      have e2 : 2 ^ (p + 2 + d) * 3 ^ q' = (2 ^ p * 3 ^ q') * 4 * 2 ^ d := by
        rw [pow_add, pow_add]; ring
      rw [e1] at h1 h2
      rw [e2] at h3 h4
      set C := 2 ^ p * 3 ^ q'
      have h5 : C * 2 ^ d ≤ C * 3 ^ d := Nat.mul_le_mul_left _ hd'
      nlinarith

lemma L_card : ∀ m x, 1 ≤ x → (L m x).card = 2 ^ m := by
  intro m
  induction m with
  | zero => intro x _; simp [L]
  | succ m ih =>
    intro x hx
    simp only [L]
    rw [Finset.card_union_of_disjoint (L_disj m x hx), ih _ (by omega), ih _ (by omega)]
    ring

lemma row_card_ge (n : ℕ) : 2 ^ n ≤ (row n).card := by
  have h := L_sub n 1 0 (by simp [row])
  rw [Nat.zero_add] at h
  have := Finset.card_le_card h
  rwa [L_card n 1 le_rfl] at this

lemma row_rec (n : ℕ) : (row (n + 2)).card + 2 * (row n).card ≤ 3 * (row (n + 1)).card := by
  have hsub : row (n + 2) ⊆ row (n + 1) ∪ (row (n + 1) \ row n).image (fun x => 2 * x + 1) ∪
      (row (n + 1) \ row n).image (fun x => 3 * x + 1) := by
    intro y hy
    rw [row_succ (n + 1)] at hy
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_sdiff] at hy ⊢
    rcases hy with (hy | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
    · exact Or.inl (Or.inl hy)
    · by_cases hzn : z ∈ row n
      · exact Or.inl (Or.inl (mem_f hzn))
      · exact Or.inl (Or.inr ⟨z, ⟨hz, hzn⟩, rfl⟩)
    · by_cases hzn : z ∈ row n
      · exact Or.inl (Or.inl (mem_g hzn))
      · exact Or.inr ⟨z, ⟨hz, hzn⟩, rfl⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (row (n + 1) ∪ (row (n + 1) \ row n).image (fun x => 2 * x + 1))
    ((row (n + 1) \ row n).image (fun x => 3 * x + 1))
  have h3 := Finset.card_union_le (row (n + 1)) ((row (n + 1) \ row n).image (fun x => 2 * x + 1))
  have h4 : ((row (n + 1) \ row n).image (fun x => 2 * x + 1)).card ≤ (row (n + 1) \ row n).card :=
    Finset.card_image_le
  have h5 : ((row (n + 1) \ row n).image (fun x => 3 * x + 1)).card ≤ (row (n + 1) \ row n).card :=
    Finset.card_image_le
  have h6 := Finset.card_sdiff_add_card_eq_card (row_mono n)
  omega

lemma row3 : (row 3).card = 15 := by decide
lemma row4 : (row 4).card = 30 := by decide

lemma row_dbl : ∀ n, 3 ≤ n → (row (n + 1)).card ≤ 2 * (row n).card := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rw [row3, row4]
  | succ n hn ih =>
    have h := row_rec n
    rw [show n + 2 = n + 1 + 1 from rfl] at h
    omega

end OMA.Aux350606

open OMA.S_oeis_a350606 OMA.Aux350606

theorem OMA.solution : type_of% @OMA.S_oeis_a350606.main := by
  have hlow : ∀ n, (2 : ℝ) ≤ (a n : ℝ) / 2 ^ n := by
    intro n
    have h := row_card_ge (n + 1)
    have h' : ((2 : ℝ) ^ (n + 1)) ≤ (a n : ℝ) := by exact_mod_cast h
    rw [le_div_iff₀ (by positivity)]
    rw [pow_succ] at h'
    linarith
  have hanti : Antitone (fun n : ℕ => (a (n + 2) : ℝ) / 2 ^ (n + 2)) := by
    apply antitone_nat_of_succ_le
    intro n
    have h := row_dbl (n + 3) (by omega)
    have h' : (a (n + 3) : ℝ) ≤ 2 * (a (n + 2) : ℝ) := by
      show ((row (n + 3 + 1)).card : ℝ) ≤ 2 * ((row (n + 2 + 1)).card : ℝ)
      exact_mod_cast h
    show (a (n + 3) : ℝ) / 2 ^ (n + 3) ≤ (a (n + 2) : ℝ) / 2 ^ (n + 2)
    rw [show (2 : ℝ) ^ (n + 3) = 2 ^ (n + 2) * 2 by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0 : ℝ) < 2 ^ (n + 2) := by positivity
    nlinarith
  have hbdd : BddBelow (Set.range (fun n : ℕ => (a (n + 2) : ℝ) / 2 ^ (n + 2))) :=
    ⟨2, by rintro _ ⟨n, rfl⟩; exact hlow (n + 2)⟩
  have ht := tendsto_atTop_ciInf hanti hbdd
  set k := ⨅ n : ℕ, (a (n + 2) : ℝ) / 2 ^ (n + 2) with hk
  have hk2 : 2 ≤ k := le_ciInf (fun n => hlow (n + 2))
  have ht' : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / 2 ^ n) Filter.atTop (nhds k) :=
    (Filter.tendsto_add_atTop_iff_nat 2).mp ht
  refine ⟨k, by linarith, ?_⟩
  have hk0 : k ≠ 0 := by linarith
  have := ht'.div_const k
  rw [div_self hk0] at this
  refine this.congr (fun n => ?_)
  rw [div_div, mul_comm]

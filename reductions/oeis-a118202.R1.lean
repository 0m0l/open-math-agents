import OMAStatements.S_oeis_a118202

namespace OMA.R_oeis_a118202_R1

def H1 : Prop :=
  ∀ b : ℕ → ℕ, OMA.S_oeis_a118202.IsA118201 b →
    ∀ m : ℕ, 4 ≤ m → Even m → m ≠ 6 → m ≠ 12 → m ≠ 20 →
      ∃ n : ℕ, b n = m

def H2 : Prop :=
  ∀ b : ℕ → ℕ, OMA.S_oeis_a118202.IsA118201 b →
    ∀ m : ℕ, 5 ≤ m → Odd m → m ≠ 7 → m ≠ 13 →
      ∃ n : ℕ, b n = m

section Helpers

open OMA.S_oeis_a118202

private lemma isA118201_unique {b1 b2 : ℕ → ℕ} (h1 : IsA118201 b1) (h2 : IsA118201 b2) (n : ℕ) :
    b1 n = b2 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact h1.1.trans h2.1.symm
    | succ m =>
      have hagree : ∀ k ≤ m, b1 k = b2 k := fun k hk => ih k (by omega)
      have hadm_iff : ∀ d, Admissible b1 m d ↔ Admissible b2 m d := by
        intro d
        unfold Admissible
        have hdist : ∀ k < m, Nat.dist (b1 (k + 1)) (b1 k) = Nat.dist (b2 (k + 1)) (b2 k) := by
          intro k hk
          rw [hagree (k + 1) (by omega), hagree k (by omega)]
        have hbm : b1 m = b2 m := hagree m le_rfl
        have hsub : (∀ k ≤ m, b1 k ≠ b1 m - d) ↔ (∀ k ≤ m, b2 k ≠ b2 m - d) := by
          constructor <;> intro hh k hk <;> [rw [← hagree k hk, ← hbm]; rw [hagree k hk, hbm]] <;>
            exact hh k hk
        have hadd : (∀ k ≤ m, b1 k ≠ b1 m + d) ↔ (∀ k ≤ m, b2 k ≠ b2 m + d) := by
          constructor <;> intro hh k hk <;> [rw [← hagree k hk, ← hbm]; rw [hagree k hk, hbm]] <;>
            exact hh k hk
        constructor
        · rintro ⟨hd1, hne, hbranch⟩
          refine ⟨hd1, fun k hk => by rw [← hdist k hk]; exact hne k hk, ?_⟩
          rcases hbranch with ⟨hlt, hh⟩ | hh
          · exact Or.inl ⟨by rwa [← hbm], hsub.mp hh⟩
          · exact Or.inr (hadd.mp hh)
        · rintro ⟨hd1, hne, hbranch⟩
          refine ⟨hd1, fun k hk => by rw [hdist k hk]; exact hne k hk, ?_⟩
          rcases hbranch with ⟨hlt, hh⟩ | hh
          · exact Or.inl ⟨by rwa [hbm], hsub.mpr hh⟩
          · exact Or.inr (hadd.mpr hh)
      obtain ⟨d1, hd1, hstep1⟩ := h1.2 m
      obtain ⟨d2, hd2, hstep2⟩ := h2.2 m
      have hdeq : d1 = d2 := by
        apply le_antisymm
        · exact hd1.2 ((hadm_iff d2).mpr hd2.1)
        · exact hd2.2 ((hadm_iff d1).mp hd1.1)
      subst hdeq
      rw [hstep1, hstep2]
      have hcond : (d1 < b1 m ∧ ∀ k ≤ m, b1 k ≠ b1 m - d1) ↔
          (d1 < b2 m ∧ ∀ k ≤ m, b2 k ≠ b2 m - d1) := by
        have hbm : b1 m = b2 m := hagree m le_rfl
        rw [hbm]
        refine and_congr_right fun _ => ?_
        constructor <;> intro hh k hk <;> [rw [← hagree k hk]; rw [hagree k hk]] <;> exact hh k hk
      by_cases hc : d1 < b1 m ∧ ∀ k ≤ m, b1 k ≠ b1 m - d1
      · rw [if_pos hc, if_pos (hcond.mp hc), hagree m le_rfl]
      · rw [if_neg hc, if_neg (fun h => hc (hcond.mpr h)), hagree m le_rfl]

private lemma isA118201_injective {b : ℕ → ℕ} (hb : IsA118201 b) : Function.Injective b := by
  have hlt_ne : ∀ k n : ℕ, k < n → b k ≠ b n := by
    intro k n hkn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hkm : k ≤ m := by omega
    obtain ⟨d, hd, hstep⟩ := hb.2 m
    rw [hstep]
    by_cases hc : d < b m ∧ ∀ j ≤ m, b j ≠ b m - d
    · rw [if_pos hc]; exact hc.2 k hkm
    · rw [if_neg hc]
      rcases hd.1.2.2 with hsub | hadd
      · exact (hc hsub).elim
      · exact hadd k hkm
  intro i j hij
  rcases lt_trichotomy i j with h | h | h
  · exact (hlt_ne i j h hij).elim
  · exact h
  · exact (hlt_ne j i h hij.symm).elim

private lemma next_eq_add {b : ℕ → ℕ} (hb : IsA118201 b) {n d0 : ℕ}
    (hadm : Admissible b n d0) (hmin : ∀ d, Admissible b n d → d0 ≤ d)
    (hno : ¬ (d0 < b n ∧ ∀ k ≤ n, b k ≠ b n - d0)) :
    b (n + 1) = b n + d0 := by
  obtain ⟨d, hdl, hstep⟩ := hb.2 n
  have hd : d = d0 := le_antisymm (hdl.2 hadm) (hmin d hdl.1)
  subst hd
  rw [hstep, if_neg hno]

private lemma next_eq_sub {b : ℕ → ℕ} (hb : IsA118201 b) {n d0 : ℕ}
    (hadm : Admissible b n d0) (hmin : ∀ d, Admissible b n d → d0 ≤ d)
    (hyes : d0 < b n ∧ ∀ k ≤ n, b k ≠ b n - d0) :
    b (n + 1) = b n - d0 := by
  obtain ⟨d, hdl, hstep⟩ := hb.2 n
  have hd : d = d0 := le_antisymm (hdl.2 hadm) (hmin d hdl.1)
  subst hd
  rw [hstep, if_pos hyes]

private lemma init_vals {b : ℕ → ℕ} (hb : IsA118201 b) :
    b 0 = 0 ∧ b 1 = 1 ∧ b 2 = 3 ∧ b 3 = 6 ∧ b 4 = 2 ∧
    b 5 = 7 ∧ b 6 = 13 ∧ b 7 = 20 ∧ b 8 = 12 := by
  have h0 : b 0 = 0 := hb.1
  have h1 : b 1 = 1 := by
    have hs := next_eq_add hb (n := 0) (d0 := 1)
      ⟨by omega, fun k hk => by omega, Or.inr fun k hk => by interval_cases k; omega⟩
      (fun _ hd => hd.1)
      (by omega)
    rw [h0] at hs; exact hs
  have h2 : b 2 = 3 := by
    have hs := next_eq_add hb (n := 1) (d0 := 2)
      ⟨by omega, fun k hk => by interval_cases k; simp [Nat.dist, h0, h1],
        Or.inr fun k hk => by interval_cases k <;> omega⟩
      (fun d hd => by
        by_contra hlt; push Not at hlt
        have hd1 : d = 1 := by have := hd.1; omega
        exact hd.2.1 0 (by omega) (by simp [Nat.dist, h0, h1, hd1]))
      (by omega)
    rw [h1] at hs; exact hs
  have h3 : b 3 = 6 := by
    have hs := next_eq_add hb (n := 2) (d0 := 3)
      ⟨by omega, fun k hk => by interval_cases k <;> simp [Nat.dist, h0, h1, h2],
        Or.inr fun k hk => by interval_cases k <;> omega⟩
      (fun d hd => by
        by_contra hlt; push Not at hlt
        have h12 : d = 1 ∨ d = 2 := by have := hd.1; omega
        rcases h12 with rfl | rfl
        · exact hd.2.1 0 (by omega) (by simp [Nat.dist, h0, h1])
        · exact hd.2.1 1 (by omega) (by simp [Nat.dist, h1, h2]))
      (by omega)
    rw [h2] at hs; exact hs
  have h4 : b 4 = 2 := by
    have hs := next_eq_sub hb (n := 3) (d0 := 4)
      ⟨by omega, fun k hk => by interval_cases k <;> simp [Nat.dist, h0, h1, h2, h3],
        Or.inl ⟨by omega, fun k hk => by interval_cases k <;> omega⟩⟩
      (fun d hd => by
        by_contra hlt; push Not at hlt
        have h123 : d = 1 ∨ d = 2 ∨ d = 3 := by have := hd.1; omega
        rcases h123 with rfl | rfl | rfl
        · exact hd.2.1 0 (by omega) (by simp [Nat.dist, h0, h1])
        · exact hd.2.1 1 (by omega) (by simp [Nat.dist, h1, h2])
        · exact hd.2.1 2 (by omega) (by simp [Nat.dist, h2, h3]))
      ⟨by omega, fun k hk => by interval_cases k <;> omega⟩
    rw [h3] at hs; exact hs
  have h5 : b 5 = 7 := by
    have hs := next_eq_add hb (n := 4) (d0 := 5)
      ⟨by omega, fun k hk => by interval_cases k <;> simp [Nat.dist, h0, h1, h2, h3, h4],
        Or.inr fun k hk => by interval_cases k <;> omega⟩
      (fun d hd => by
        by_contra hlt; push Not at hlt
        have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by have := hd.1; omega
        rcases this with rfl | rfl | rfl | rfl
        · exact hd.2.1 0 (by omega) (by simp [Nat.dist, h0, h1])
        · exact hd.2.1 1 (by omega) (by simp [Nat.dist, h1, h2])
        · exact hd.2.1 2 (by omega) (by simp [Nat.dist, h2, h3])
        · exact hd.2.1 3 (by omega) (by simp [Nat.dist, h3, h4]))
      (by omega)
    rw [h4] at hs; exact hs
  have h6 : b 6 = 13 := by
    have hs := next_eq_add hb (n := 5) (d0 := 6)
      ⟨by omega, fun k hk => by interval_cases k <;> simp [Nat.dist, h0, h1, h2, h3, h4, h5],
        Or.inr fun k hk => by interval_cases k <;> omega⟩
      (fun d hd => by
        by_contra hlt; push Not at hlt
        have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by have := hd.1; omega
        rcases this with rfl | rfl | rfl | rfl | rfl
        · exact hd.2.1 0 (by omega) (by simp [Nat.dist, h0, h1])
        · exact hd.2.1 1 (by omega) (by simp [Nat.dist, h1, h2])
        · exact hd.2.1 2 (by omega) (by simp [Nat.dist, h2, h3])
        · exact hd.2.1 3 (by omega) (by simp [Nat.dist, h3, h4])
        · exact hd.2.1 4 (by omega) (by simp [Nat.dist, h4, h5]))
      (by rintro ⟨_, hh⟩; exact hh 1 (by omega) (by omega))
    rw [h5] at hs; exact hs
  have h7 : b 7 = 20 := by
    have hs := next_eq_add hb (n := 6) (d0 := 7)
      ⟨by omega, fun k hk => by interval_cases k <;> simp [Nat.dist, h0, h1, h2, h3, h4, h5, h6],
        Or.inr fun k hk => by interval_cases k <;> omega⟩
      (fun d hd => by
        by_contra hlt; push Not at hlt
        have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by have := hd.1; omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hd.2.1 0 (by omega) (by simp [Nat.dist, h0, h1])
        · exact hd.2.1 1 (by omega) (by simp [Nat.dist, h1, h2])
        · exact hd.2.1 2 (by omega) (by simp [Nat.dist, h2, h3])
        · exact hd.2.1 3 (by omega) (by simp [Nat.dist, h3, h4])
        · exact hd.2.1 4 (by omega) (by simp [Nat.dist, h4, h5])
        · exact hd.2.1 5 (by omega) (by simp [Nat.dist, h5, h6]))
      (by rintro ⟨_, hh⟩; exact hh 3 (by omega) (by omega))
    rw [h6] at hs; exact hs
  have h8 : b 8 = 12 := by
    have hs := next_eq_sub hb (n := 7) (d0 := 8)
      ⟨by omega, fun k hk => by interval_cases k <;> simp [Nat.dist, h0, h1, h2, h3, h4, h5, h6, h7],
        Or.inl ⟨by omega, fun k hk => by interval_cases k <;> omega⟩⟩
      (fun d hd => by
        by_contra hlt; push Not at hlt
        have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by have := hd.1; omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hd.2.1 0 (by omega) (by simp [Nat.dist, h0, h1])
        · exact hd.2.1 1 (by omega) (by simp [Nat.dist, h1, h2])
        · exact hd.2.1 2 (by omega) (by simp [Nat.dist, h2, h3])
        · exact hd.2.1 3 (by omega) (by simp [Nat.dist, h3, h4])
        · exact hd.2.1 4 (by omega) (by simp [Nat.dist, h4, h5])
        · exact hd.2.1 5 (by omega) (by simp [Nat.dist, h5, h6])
        · exact hd.2.1 6 (by omega) (by simp [Nat.dist, h6, h7]))
      ⟨by omega, fun k hk => by interval_cases k <;> omega⟩
    rw [h7] at hs; exact hs
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a118202.main := by
  intro h1 h2 b hb m
  have _ := @isA118201_unique
  have _ := @isA118201_injective
  obtain ⟨h0, h1v, h2v, h3v, h4v, h5v, h6v, h7v, h8v⟩ := init_vals hb
  by_cases hm0 : m = 0; · exact ⟨0, by rw [h0, hm0]⟩
  by_cases hm1 : m = 1; · exact ⟨1, by rw [h1v, hm1]⟩
  by_cases hm2 : m = 2; · exact ⟨4, by rw [h4v, hm2]⟩
  by_cases hm3 : m = 3; · exact ⟨2, by rw [h2v, hm3]⟩
  by_cases hm6 : m = 6; · exact ⟨3, by rw [h3v, hm6]⟩
  by_cases hm7 : m = 7; · exact ⟨5, by rw [h5v, hm7]⟩
  by_cases hm12 : m = 12; · exact ⟨8, by rw [h8v, hm12]⟩
  by_cases hm13 : m = 13; · exact ⟨6, by rw [h6v, hm13]⟩
  by_cases hm20 : m = 20; · exact ⟨7, by rw [h7v, hm20]⟩
  rcases Nat.even_or_odd m with he | ho
  · exact h1 b hb m (by omega) he hm6 hm12 hm20
  · exact h2 b hb m (by rcases ho with ⟨t, ht⟩; omega) ho hm7 hm13

end OMA.R_oeis_a118202_R1

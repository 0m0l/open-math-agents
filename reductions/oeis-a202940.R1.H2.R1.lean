import OMAReductions.R_oeis_a202940_R1
import Mathlib

namespace A202940Negative

set_option maxRecDepth 10000 in
private theorem only_final_digits :
    ∀ a b d : Fin 10, a.val ≠ 0 → b.val ≠ 0 → ((((a.val ^ 3 + 9) % 10) = 0 ∨ ((a.val ^ 3 + 9) % 10) = 9 ∨ ((a.val ^ 3 + 9) % 10) = d.val) ∧
    (((3 * a.val * b.val ^ 2 + 9) % 10) = 0 ∨ ((3 * a.val * b.val ^ 2 + 9) % 10) = 9 ∨ ((3 * a.val * b.val ^ 2 + 9) % 10) = d.val) ∧
    (((10 - b.val ^ 3 % 10) % 10) = 0 ∨ ((10 - b.val ^ 3 % 10) % 10) = 9 ∨ ((10 - b.val ^ 3 % 10) % 10) = d.val) ∧
    (((10 - (3 * a.val ^ 2 * b.val) % 10) % 10) = 0 ∨ ((10 - (3 * a.val ^ 2 * b.val) % 10) % 10) = 9 ∨ ((10 - (3 * a.val ^ 2 * b.val) % 10) % 10) = d.val)) →
      (a.val = 5 ∧ b.val = 6 ∧ d.val = 4) ∨
        (a.val = 6 ∧ b.val = 5 ∧ d.val = 5) := by decide

private theorem cube_ending_five :
    ∀ a : Fin 100, a.val % 10 = 5 → ¬ (let value : ℕ := a.val ^ 3 + 99;
      ((value % 10) = 0 ∨ (value % 10) = 9 ∨ (value % 10) = 4) ∧ ((value / 10 % 10) = 0 ∨ (value / 10 % 10) = 9 ∨ (value / 10 % 10) = 4)) := by decide

private theorem borrowed_cube_ending_five :
    ∀ b : Fin 100, b.val % 10 = 5 → ¬ (let value : ℕ := 100 - b.val ^ 3 % 100;
      ((value % 10) = 0 ∨ (value % 10) = 9 ∨ (value % 10) = 5) ∧ ((value / 10 % 10) = 0 ∨ (value / 10 % 10) = 9 ∨ (value / 10 % 10) = 5)) := by decide

private theorem no_endings (a b : Fin 100) (ha : a.val % 10 ≠ 0) (hb : b.val % 10 ≠ 0)
    (d : Fin 10) : ¬ ((let value : ℕ := a.val ^ 3 + 99;
      ((value % 10) = 0 ∨ (value % 10) = 9 ∨ (value % 10) = d.val) ∧ ((value / 10 % 10) = 0 ∨ (value / 10 % 10) = 9 ∨ (value / 10 % 10) = d.val)) ∧
    (let value : ℕ := 3 * a.val * b.val ^ 2 + 99;
      ((value % 10) = 0 ∨ (value % 10) = 9 ∨ (value % 10) = d.val) ∧ ((value / 10 % 10) = 0 ∨ (value / 10 % 10) = 9 ∨ (value / 10 % 10) = d.val)) ∧
    (let value : ℕ := 100 - b.val ^ 3 % 100;
      ((value % 10) = 0 ∨ (value % 10) = 9 ∨ (value % 10) = d.val) ∧ ((value / 10 % 10) = 0 ∨ (value / 10 % 10) = 9 ∨ (value / 10 % 10) = d.val)) ∧
    (let value : ℕ := 100 - (3 * a.val ^ 2 * b.val) % 100;
      ((value % 10) = 0 ∨ (value % 10) = 9 ∨ (value % 10) = d.val) ∧ ((value / 10 % 10) = 0 ∨ (value / 10 % 10) = 9 ∨ (value / 10 % 10) = d.val))) := by
  rintro ⟨h3,h1,h0,h2⟩
  let A : Fin 10 := ⟨a.val % 10, Nat.mod_lt _ (by decide)⟩
  let B : Fin 10 := ⟨b.val % 10, Nat.mod_lt _ (by decide)⟩
  have ma : a.val ≡ A.val [MOD 10] := (Nat.mod_modEq _ _).symm
  have mb : b.val ≡ B.val [MOD 10] := (Nat.mod_modEq _ _).symm
  have plus3 : (a.val ^ 3 + 99) % 10 = (A.val ^ 3 + 9) % 10 :=
    (ma.pow 3).add (by decide)
  have plus1 : (3 * a.val * b.val ^ 2 + 99) % 10 =
      (3 * A.val * B.val ^ 2 + 9) % 10 :=
    ((ma.mul_left 3).mul (mb.pow 2)).add (by decide)
  have minus (x y : ℕ) (m : x ≡ y [MOD 10]) :
      (100 - x % 100) % 10 = (10 - y % 10) % 10 := by
    unfold Nat.ModEq at m
    omega
  have hd : ((((A.val ^ 3 + 9) % 10) = 0 ∨ ((A.val ^ 3 + 9) % 10) = 9 ∨ ((A.val ^ 3 + 9) % 10) = d.val) ∧
    (((3 * A.val * B.val ^ 2 + 9) % 10) = 0 ∨ ((3 * A.val * B.val ^ 2 + 9) % 10) = 9 ∨ ((3 * A.val * B.val ^ 2 + 9) % 10) = d.val) ∧
    (((10 - B.val ^ 3 % 10) % 10) = 0 ∨ ((10 - B.val ^ 3 % 10) % 10) = 9 ∨ ((10 - B.val ^ 3 % 10) % 10) = d.val) ∧
    (((10 - (3 * A.val ^ 2 * B.val) % 10) % 10) = 0 ∨ ((10 - (3 * A.val ^ 2 * B.val) % 10) % 10) = 9 ∨ ((10 - (3 * A.val ^ 2 * B.val) % 10) % 10) = d.val)) :=
    ⟨plus3 ▸ h3.1, plus1 ▸ h1.1, minus _ _ (mb.pow 3) ▸ h0.1,
      minus _ _ (((ma.pow 2).mul_left 3).mul mb) ▸ h2.1⟩
  rcases only_final_digits A B d ha hb hd with ⟨eA,_,eD⟩ | ⟨_,eB,eD⟩
  · exact cube_ending_five a eA (eD ▸ h3)
  · exact borrowed_cube_ending_five b eB (eD ▸ h0)

private lemma allowedEnding_of_digits (d x : ℕ)
    (hd : ∀ t ∈ Nat.digits 10 x, (t = 0 ∨ t = 9 ∨ t = d)) : (let value : ℕ := x;
      ((value % 10) = 0 ∨ (value % 10) = 9 ∨ (value % 10) = d) ∧ ((value / 10 % 10) = 0 ∨ (value / 10 % 10) = 9 ∨ (value / 10 % 10) = d)) := by
  have digit (i : ℕ) : ((x / 10 ^ i % 10) = 0 ∨ (x / 10 ^ i % 10) = 9 ∨ (x / 10 ^ i % 10) = d) := by
    rw [← Nat.getD_digits x i (by decide : 2 ≤ 10)]
    by_cases hi : i < (Nat.digits 10 x).length
    · rw [List.getD_eq_getElem _ _ hi]
      exact hd _ (List.getElem_mem _)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]
      exact Or.inl rfl
  exact ⟨by simpa using digit 0, by simpa using digit 1⟩

private lemma endings_modEq {d x y : ℕ} (h : x ≡ y [MOD 100]) :
    (let value : ℕ := x;
      ((value % 10) = 0 ∨ (value % 10) = 9 ∨ (value % 10) = d) ∧ ((value / 10 % 10) = 0 ∨ (value / 10 % 10) = 9 ∨ (value / 10 % 10) = d)) ↔ (let value : ℕ := y;
      ((value % 10) = 0 ∨ (value % 10) = 9 ∨ (value % 10) = d) ∧ ((value / 10 % 10) = 0 ∨ (value / 10 % 10) = 9 ∨ (value / 10 % 10) = d)) := by
  have h' : x % 100 = y % 100 := h
  have hu : x % 10 = y % 10 := by omega
  have ht : x / 10 % 10 = y / 10 % 10 := by omega
  dsimp only
  rw [hu, ht]

private lemma pred_mod {x : ℕ} (hx : 0 < x) : x - 1 ≡ x + 99 [MOD 100] := by
  unfold Nat.ModEq
  omega

private lemma borrow_mod {R x y : ℕ} (hR : R % 100 = 0) (hx : x ≤ R)
    (h : x ≡ y [MOD 100]) :
    R - x ≡ 100 - y % 100 [MOD 100] := by
  unfold Nat.ModEq at *
  omega

theorem no_borrowed_endings (a b R : ℕ)
    (ha : 0 < a) (hb : 0 < b) (ha10 : ¬ 10 ∣ a) (hb10 : ¬ 10 ∣ b)
    (hR : 100 ∣ R) (h0 : b ^ 3 ≤ R) (h2 : 3 * a ^ 2 * b ≤ R) :
    ¬ ∃ d : Fin 10, (let value : ℕ := a ^ 3 - 1;
      ((value % 10) = 0 ∨ (value % 10) = 9 ∨ (value % 10) = d.val) ∧ ((value / 10 % 10) = 0 ∨ (value / 10 % 10) = 9 ∨ (value / 10 % 10) = d.val)) ∧
      (let value : ℕ := 3 * a * b ^ 2 - 1;
      ((value % 10) = 0 ∨ (value % 10) = 9 ∨ (value % 10) = d.val) ∧ ((value / 10 % 10) = 0 ∨ (value / 10 % 10) = 9 ∨ (value / 10 % 10) = d.val)) ∧
      (let value : ℕ := R - b ^ 3;
      ((value % 10) = 0 ∨ (value % 10) = 9 ∨ (value % 10) = d.val) ∧ ((value / 10 % 10) = 0 ∨ (value / 10 % 10) = 9 ∨ (value / 10 % 10) = d.val)) ∧
      (let value : ℕ := R - 3 * a ^ 2 * b;
      ((value % 10) = 0 ∨ (value % 10) = 9 ∨ (value % 10) = d.val) ∧ ((value / 10 % 10) = 0 ∨ (value / 10 % 10) = 9 ∨ (value / 10 % 10) = d.val)) := by
  rintro ⟨d, e3, e1, e0, e2⟩
  let A : Fin 100 := ⟨a % 100, Nat.mod_lt _ (by decide)⟩
  let B : Fin 100 := ⟨b % 100, Nat.mod_lt _ (by decide)⟩
  have ma : a ≡ A.val [MOD 100] := (Nat.mod_modEq _ _).symm
  have mb : b ≡ B.val [MOD 100] := (Nat.mod_modEq _ _).symm
  have ha' : A.val % 10 ≠ 0 := by
    change (a % 100) % 10 ≠ 0
    rw [Nat.mod_mod_of_dvd a (by decide : 10 ∣ 100)]
    exact mt Nat.dvd_iff_mod_eq_zero.mpr ha10
  have hb' : B.val % 10 ≠ 0 := by
    change (b % 100) % 10 ≠ 0
    rw [Nat.mod_mod_of_dvd b (by decide : 10 ∣ 100)]
    exact mt Nat.dvd_iff_mod_eq_zero.mpr hb10
  have r3 : a ^ 3 - 1 ≡ A.val ^ 3 + 99 [MOD 100] :=
    (pred_mod (by positivity)).trans ((ma.pow 3).add_right 99)
  have r1 : 3 * a * b ^ 2 - 1 ≡ 3 * A.val * B.val ^ 2 + 99 [MOD 100] :=
    (pred_mod (by positivity)).trans (((ma.mul_left 3).mul (mb.pow 2)).add_right 99)
  have hR' : R % 100 = 0 := Nat.dvd_iff_mod_eq_zero.mp hR
  have r0 := borrow_mod hR' h0 (mb.pow 3)
  have r2 := borrow_mod hR' h2 (((ma.pow 2).mul_left 3).mul mb)
  exact no_endings A B ha' hb' d
    ⟨(endings_modEq r3).mp e3, (endings_modEq r1).mp e1,
      (endings_modEq r0).mp e0, (endings_modEq r2).mp e2⟩

private lemma three_digits_allowance (L : List ℕ)
    (hdec : ∀ t ∈ L, t < 10) (hzero : 0 ∈ L) (hnine : 9 ∈ L)
    (hc : L.toFinset.card ≤ 3) : ∃ d : Fin 10, ∀ t ∈ L, (t = 0 ∨ t = 9 ∨ t = d.val) := by
  let rest := (L.toFinset.erase 0).erase 9
  have h0 : 0 ∈ L.toFinset := List.mem_toFinset.mpr hzero
  have h9 : 9 ∈ L.toFinset.erase 0 :=
    Finset.mem_erase.mpr ⟨by decide, List.mem_toFinset.mpr hnine⟩
  have hrest : rest.card ≤ 1 := by
    dsimp [rest]
    rw [Finset.card_erase_of_mem h9, Finset.card_erase_of_mem h0]
    omega
  by_cases he : rest.Nonempty
  · obtain ⟨d,hd⟩ := he
    have hdL : d ∈ L := List.mem_toFinset.mp
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd))
    refine ⟨⟨d,hdec d hdL⟩, ?_⟩
    intro t ht
    by_cases ht0 : t = 0
    · exact Or.inl ht0
    by_cases ht9 : t = 9
    · exact Or.inr (Or.inl ht9)
    have htrest : t ∈ rest := Finset.mem_erase.mpr
      ⟨ht9, Finset.mem_erase.mpr ⟨ht0, List.mem_toFinset.mpr ht⟩⟩
    exact Or.inr (Or.inr (Finset.card_le_one.mp hrest t htrest d hd))
  · refine ⟨0, ?_⟩
    intro t ht
    by_cases ht0 : t = 0
    · exact Or.inl ht0
    by_cases ht9 : t = 9
    · exact Or.inr (Or.inl ht9)
    exact False.elim (he ⟨t, Finset.mem_erase.mpr
      ⟨ht9, Finset.mem_erase.mpr ⟨ht0,List.mem_toFinset.mpr ht⟩⟩⟩)

theorem at_least_four_of_blocks (a b R : ℕ) (L : List ℕ)
    (ha : 0 < a) (hb : 0 < b) (ha10 : ¬ 10 ∣ a) (hb10 : ¬ 10 ∣ b)
    (hR : 100 ∣ R) (h0 : b ^ 3 ≤ R) (h2 : 3 * a ^ 2 * b ≤ R)
    (hdec : ∀ t ∈ L, t < 10) (hzero : 0 ∈ L) (hnine : 9 ∈ L)
    (s3 : (Nat.digits 10 (a ^ 3 - 1)).toFinset ⊆ L.toFinset)
    (s1 : (Nat.digits 10 (3 * a * b ^ 2 - 1)).toFinset ⊆ L.toFinset)
    (s0 : (Nat.digits 10 (R - b ^ 3)).toFinset ⊆ L.toFinset)
    (s2 : (Nat.digits 10 (R - 3 * a ^ 2 * b)).toFinset ⊆ L.toFinset) :
    4 ≤ L.toFinset.card := by
  by_contra! hc
  obtain ⟨d,hd⟩ := three_digits_allowance L hdec hzero hnine (by omega)
  have transfer (x : ℕ) (hs : (Nat.digits 10 x).toFinset ⊆ L.toFinset) :
      (let value : ℕ := x;
      ((value % 10) = 0 ∨ (value % 10) = 9 ∨ (value % 10) = d.val) ∧ ((value / 10 % 10) = 0 ∨ (value / 10 % 10) = 9 ∨ (value / 10 % 10) = d.val)) :=
    allowedEnding_of_digits _ _ (fun t ht =>
      hd t (List.mem_toFinset.mp (hs (List.mem_toFinset.mpr ht))))
  exact no_borrowed_endings a b R ha hb ha10 hb10 hR h0 h2
    ⟨d, transfer _ s3, transfer _ s1, transfer _ s0, transfer _ s2⟩

end A202940Negative

namespace A202940Negative

private theorem negative_digits_padded_block (x y k : ℕ)
    (hlen : (Nat.digits 10 x).length ≤ k) (hy : 0 < y) :
    Nat.digits 10 (x + 10 ^ k * y) =
      Nat.digits 10 x ++ List.replicate (k - (Nat.digits 10 x).length) 0 ++ Nat.digits 10 y := by
  have e : (Nat.digits 10 x).length + (k - (Nat.digits 10 x).length) = k := by omega
  simpa only [e] using
    (Nat.digits_append_zeroes_append_digits (k := k - (Nat.digits 10 x).length)
      (n := x) (by decide : 1 < 10) hy).symm

private theorem negative_digits_len {x k : ℕ} (hx : x < 10 ^ k) :
    (Nat.digits 10 x).length ≤ k := by
  by_cases hzero : x = 0
  · simp [hzero]
  by_contra! hlong
  have hpow := Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ))
    (show k + 1 ≤ (Nat.digits 10 x).length by omega)
  have hval := Nat.base_pow_length_digits_le 10 x (by decide) hzero
  rw [pow_succ] at hpow
  omega

private theorem negative_position_mem (k m : ℕ) (h : m / 10 ^ k ≠ 0) :
    m / 10 ^ k % 10 ∈ Nat.digits 10 m := by
  have hb : 1 < (10 : ℕ) := by decide
  induction k generalizing m with
  | zero =>
    simp only [pow_zero, Nat.div_one] at h ⊢
    rw [Nat.digits_eq_cons_digits_div hb h]
    exact List.mem_cons_self
  | succ k ih =>
    have split : m / 10 / 10 ^ k = m / 10 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ']
    have hm : m ≠ 0 := by
      intro heq
      simp [heq] at h
    rw [Nat.digits_eq_cons_digits_div hb hm]
    apply List.mem_cons_of_mem
    simpa only [split] using ih (m / 10) (by rwa [split])

theorem borrowed_digits (a b k : ℕ) (ha : 0 < a) (hb : 0 < b) (hk : 3 ≤ k)
    (h0 : b ^ 3 < 10 ^ (k - 1)) (h1 : 3 * a * b ^ 2 < 10 ^ (k - 1))
    (h2 : 3 * a ^ 2 * b < 10 ^ (k - 1)) :
    let digits := Nat.digits 10 ((a * 10 ^ k - b) ^ 3)
    0 ∈ digits ∧ 9 ∈ digits ∧
      (Nat.digits 10 (a ^ 3 - 1)).toFinset ⊆ digits.toFinset ∧
      (Nat.digits 10 (3 * a * b ^ 2 - 1)).toFinset ⊆ digits.toFinset ∧
      (Nat.digits 10 (10 ^ k - b ^ 3)).toFinset ⊆ digits.toFinset ∧
      (Nat.digits 10 (10 ^ k - 3 * a ^ 2 * b)).toFinset ⊆ digits.toFinset := by
  let B : ℕ := 10 ^ k
  let T : ℕ := 10 ^ (k - 1)
  let c0 := B - b ^ 3
  let c1 := 3 * a * b ^ 2 - 1
  let c2 := B - 3 * a ^ 2 * b
  let c3 := a ^ 3 - 1
  have hB : B = 10 * T := by
    change 10 ^ k = 10 * 10 ^ (k - 1)
    calc
      10 ^ k = 10 ^ ((k - 1) + 1) := congrArg (fun j : ℕ => 10 ^ j) (by omega)
      _ = 10 * 10 ^ (k - 1) := pow_succ' _ _
  have hT : 0 < T := by dsimp [T]; positivity
  have small0 : b ^ 3 < T := h0
  have small1 : 3 * a * b ^ 2 < T := h1
  have small2 : 3 * a ^ 2 * b < T := h2
  have lb : b ≤ b ^ 3 := by
    calc
      b = b * 1 := (Nat.mul_one _).symm
      _ ≤ b * b ^ 2 := Nat.mul_le_mul_left b (Nat.succ_le_of_lt (by positivity))
      _ = b ^ 3 := by ring
  have hroot : b ≤ a * B :=
    (show b ≤ B by omega).trans (by simpa using Nat.mul_le_mul_right B (show 1 ≤ a by omega))
  have sub0 : b ^ 3 ≤ B := by omega
  have sub1 : 1 ≤ 3 * a * b ^ 2 := Nat.succ_le_of_lt (by positivity)
  have sub2 : 3 * a ^ 2 * b ≤ B := by omega
  have sub3 : 1 ≤ a ^ 3 := Nat.succ_le_of_lt (by positivity)
  have cube : (a * B - b) ^ 3 = c0 + B * (c1 + B * (c2 + B * c3)) := by
    apply Int.ofNat_inj.mp
    dsimp only [c0, c1, c2, c3]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_sub hroot, Nat.cast_sub sub0, Nat.cast_sub sub1, Nat.cast_sub sub2,
      Nat.cast_sub sub3]
    ring
  have pos0 : 0 < c0 := by dsimp [c0]; omega
  have pos2 : 0 < c2 := by dsimp [c2]; omega
  have bound0 : c0 < B := Nat.sub_lt (by omega) (by positivity)
  have bound1 : c1 < T := by dsimp [c1]; omega
  have bound2 : c2 < B := Nat.sub_lt (by omega) (by positivity)
  have len0 : (Nat.digits 10 c0).length ≤ k := negative_digits_len bound0
  have len1 : (Nat.digits 10 c1).length ≤ k - 1 := negative_digits_len bound1
  have len2 : (Nat.digits 10 c2).length ≤ k := negative_digits_len bound2
  have list_eq : Nat.digits 10 ((a * B - b) ^ 3) =
      Nat.digits 10 c0 ++ List.replicate (k - (Nat.digits 10 c0).length) 0 ++
        (Nat.digits 10 c1 ++ List.replicate (k - (Nat.digits 10 c1).length) 0 ++
          Nat.digits 10 (c2 + B * c3)) := by
    rw [cube, negative_digits_padded_block c0 _ k len0 (by positivity),
      negative_digits_padded_block c1 _ k (by omega) (by positivity)]
  have tail_digits :
      (Nat.digits 10 c2).toFinset ⊆ (Nat.digits 10 (c2 + B * c3)).toFinset ∧
      (Nat.digits 10 c3).toFinset ⊆ (Nat.digits 10 (c2 + B * c3)).toFinset := by
    by_cases hzero : c3 = 0
    · simp [hzero]
    · rw [negative_digits_padded_block c2 c3 k len2 (by omega)]
      constructor <;> intro d hd <;> simp only [List.mem_toFinset, List.mem_append] at hd ⊢
      · exact Or.inl (Or.inl hd)
      · exact Or.inr hd
  have nine_div : c0 / T = 9 := by
    apply (Nat.div_eq_iff hT).2
    dsimp [c0] at *
    omega
  have nine : 9 ∈ Nat.digits 10 c0 := by
    have hq := negative_position_mem (k - 1) c0 (show c0 / T ≠ 0 by rw [nine_div]; decide)
    change c0 / T % 10 ∈ Nat.digits 10 c0 at hq
    simpa [nine_div] using hq
  have pad1 : 0 < k - (Nat.digits 10 c1).length := by omega
  change 0 ∈ Nat.digits 10 ((a * B - b) ^ 3) ∧
    9 ∈ Nat.digits 10 ((a * B - b) ^ 3) ∧
    (Nat.digits 10 c3).toFinset ⊆ (Nat.digits 10 ((a * B - b) ^ 3)).toFinset ∧
    (Nat.digits 10 c1).toFinset ⊆ (Nat.digits 10 ((a * B - b) ^ 3)).toFinset ∧
    (Nat.digits 10 c0).toFinset ⊆ (Nat.digits 10 ((a * B - b) ^ 3)).toFinset ∧
    (Nat.digits 10 c2).toFinset ⊆ (Nat.digits 10 ((a * B - b) ^ 3)).toFinset
  rw [list_eq]
  simp only [List.mem_append]
  refine ⟨Or.inr (Or.inl (Or.inr ?_)), Or.inl (Or.inl nine), ?_, ?_, ?_, ?_⟩
  · simp [List.mem_replicate, Nat.ne_of_gt pad1]
  · intro d hd
    simp only [List.mem_toFinset, List.mem_append]
    exact Or.inr (Or.inr (List.mem_toFinset.mp (tail_digits.2 hd)))
  · intro d hd
    simp only [List.mem_toFinset, List.mem_append] at hd ⊢
    exact Or.inr (Or.inl (Or.inl hd))
  · intro d hd
    simp only [List.mem_toFinset, List.mem_append] at hd ⊢
    exact Or.inl (Or.inl hd)
  · intro d hd
    simp only [List.mem_toFinset, List.mem_append]
    exact Or.inr (Or.inr (List.mem_toFinset.mp (tail_digits.1 hd)))

end A202940Negative

namespace A202940Negative

/-- The cube of a number formed by subtracting a separated short block has at
least four different decimal digits. -/
theorem separated_negative (a b k : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hk : 3 ≤ k) (ha10 : ¬ 10 ∣ a) (hb10 : ¬ 10 ∣ b)
    (h0 : b ^ 3 < 10 ^ (k-1)) (h1 : 3 * a * b ^ 2 < 10 ^ (k-1))
    (h2 : 3 * a ^ 2 * b < 10 ^ (k-1)) :
    4 ≤ (Nat.digits 10 ((a * 10 ^ k - b) ^ 3)).toFinset.card := by
  obtain ⟨hz,hn,s3,s1,s0,s2⟩ := borrowed_digits a b k ha hb hk h0 h1 h2
  have hpow : 10 ^ (k-1) ≤ (10 : ℕ) ^ k :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hdvd : 100 ∣ (10 : ℕ) ^ k := pow_dvd_pow 10 (by omega : 2 ≤ k)
  exact at_least_four_of_blocks a b _ _ ha hb ha10 hb10 hdvd
    (h0.le.trans hpow) (h2.le.trans hpow) (fun _ ht => Nat.digits_lt_base (by decide) ht)
    hz hn s3 s1 s0 s2

end A202940Negative

namespace OMA.R_oeis_a202940_R1_H2_R1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem small_block_candidates : ∀ a : Fin 1000, 0 < a.val →
    ((Nat.digits 10 (a.val ^ 3)).toFinset.erase 0).card ≤ 2 →
    a.val ∈ ({1, 2, 3, 4, 7, 10, 11, 20, 30, 40, 70, 100, 101, 110,
      192, 200, 300, 400, 700, 888} : Finset ℕ) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem compatible_block_pairs :
    ∀ a b : ({1, 2, 3, 4, 7, 10, 11, 20, 30, 40, 70, 100, 101, 110,
      192, 200, 300, 400, 700, 888} : Finset ℕ),
      ¬ 10 ∣ b.val →
      (((Nat.digits 10 (b.val ^ 3) ++ Nat.digits 10 (3 * a.val * b.val ^ 2) ++
         Nat.digits 10 (3 * a.val ^ 2 * b.val) ++ Nat.digits 10 (a.val ^ 3)).toFinset).erase 0).card ≤ 2 →
      (a.val = 1 ∨ a.val = 10 ∨ a.val = 100) ∧ b.val = 1 := by decide

private theorem digits_padded_block (x y k : ℕ) (hlen : (Nat.digits 10 x).length ≤ k)
    (hy : 0 < y) : Nat.digits 10 (x + 10 ^ k * y) =
      Nat.digits 10 x ++ List.replicate (k - (Nat.digits 10 x).length) 0 ++ Nat.digits 10 y := by
  have e : (Nat.digits 10 x).length + (k - (Nat.digits 10 x).length) = k := by omega
  simpa only [e] using
    (Nat.digits_append_zeroes_append_digits (k := k - (Nat.digits 10 x).length)
      (n := x) (by decide : 1 < 10) hy).symm

/-- For widely separated blocks of at most three root digits, the only roots
whose cubes use three or fewer digits are powers of ten plus one. -/
theorem two_block_family (a b k : ℕ) (ha : 0 < a) (ha' : a < 1000)
    (hb : 0 < b) (hb' : b < 1000) (hk : 11 ≤ k) (h10 : ¬ 10 ∣ b)
    (hcard : (Nat.digits 10 ((a * 10 ^ k + b) ^ 3)).toFinset.card ≤ 3) :
    ∃ j : ℕ, a * 10 ^ k + b = 10 ^ j + 1 := by
  let c0 := b ^ 3
  let c1 := 3 * a * b ^ 2
  let c2 := 3 * a ^ 2 * b
  let c3 := a ^ 3
  have ba : a ≤ 1000 := by omega
  have bb : b ≤ 1000 := by omega
  have ten_digits (x : ℕ) (hx : x ≤ 9999999999) : (Nat.digits 10 x).length ≤ 10 :=
    (Nat.le_length_digits_le 10 _ _ hx).trans (by decide)
  have len0 : (Nat.digits 10 c0).length ≤ 10 := ten_digits _ <|
    (Nat.pow_le_pow_left bb 3).trans (by decide)
  have len1 : (Nat.digits 10 c1).length ≤ 10 := ten_digits _ <|
    (Nat.mul_le_mul (Nat.mul_le_mul_left 3 ba) (Nat.pow_le_pow_left bb 2)).trans (by decide)
  have len2 : (Nat.digits 10 c2).length ≤ 10 := ten_digits _ <|
    (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left ba 2)) bb).trans (by decide)
  have hcubed : (a * 10 ^ k + b) ^ 3 = c0 + 10 ^ k * (c1 + 10 ^ k * (c2 + 10 ^ k * c3)) := by
    dsimp [c0, c1, c2, c3]
    ring
  have top : 0 < c3 := by dsimp [c3]; positivity
  let cubeDigits := (Nat.digits 10 ((a * 10 ^ k + b) ^ 3)).toFinset
  let blocks := Nat.digits 10 c0 ++ Nat.digits 10 c1 ++ Nat.digits 10 c2 ++ Nat.digits 10 c3
  have raw_sub : blocks.toFinset ⊆ cubeDigits := by
    intro d hd
    simp only [blocks, List.mem_toFinset, List.mem_append] at hd
    dsimp [cubeDigits]
    rw [hcubed, digits_padded_block _ _ _ (by omega) (by positivity),
      digits_padded_block c1 _ _ (by omega) (by positivity),
      digits_padded_block c2 _ _ (by omega) (by positivity)]
    simp only [List.mem_toFinset, List.mem_append]
    rcases hd with ((h0 | h1) | h2) | h3
    · exact Or.inl (Or.inl h0)
    · exact Or.inr (Or.inl (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inl (Or.inl h2)))
    · exact Or.inr (Or.inr (Or.inr h3))
  have zero_mem : 0 ∈ cubeDigits := by
    dsimp [cubeDigits]
    rw [hcubed, digits_padded_block _ _ _ (by omega) (by positivity)]
    have pad : 0 < k - (Nat.digits 10 c0).length := by omega
    simp [List.mem_replicate, Nat.ne_of_gt pad]
  have cube_nozero_card : (cubeDigits.erase 0).card ≤ 2 := by
    rw [Finset.card_erase_of_mem zero_mem]
    change cubeDigits.card ≤ 3 at hcard
    omega
  let nonzeroBlocks := blocks.toFinset.erase 0
  have block_sub : nonzeroBlocks ⊆ cubeDigits.erase 0 := by
    intro d hd
    obtain ⟨hnz, hm⟩ := Finset.mem_erase.mp hd
    exact Finset.mem_erase.mpr ⟨hnz, raw_sub hm⟩
  have block_small : nonzeroBlocks.card ≤ 2 := (Finset.card_le_card block_sub).trans cube_nozero_card
  have sub_a : ((Nat.digits 10 (a ^ 3)).toFinset.erase 0) ⊆ nonzeroBlocks := by
    intro d hd
    simp only [Finset.mem_erase, List.mem_toFinset] at hd
    simp only [nonzeroBlocks, blocks, Finset.mem_erase, List.mem_toFinset, List.mem_append]
    exact ⟨hd.1, Or.inr hd.2⟩
  have sub_b : ((Nat.digits 10 (b ^ 3)).toFinset.erase 0) ⊆ nonzeroBlocks := by
    intro d hd
    simp only [Finset.mem_erase, List.mem_toFinset] at hd
    simp only [nonzeroBlocks, blocks, Finset.mem_erase, List.mem_toFinset, List.mem_append]
    exact ⟨hd.1, Or.inl (Or.inl (Or.inl hd.2))⟩
  have a_mem := small_block_candidates ⟨a, ha'⟩ ha ((Finset.card_le_card sub_a).trans block_small)
  have b_mem := small_block_candidates ⟨b, hb'⟩ hb ((Finset.card_le_card sub_b).trans block_small)
  obtain ⟨ha_cases, heq⟩ := compatible_block_pairs ⟨a, a_mem⟩ ⟨b, b_mem⟩ h10 block_small
  change b = 1 at heq
  change a = 1 ∨ a = 10 ∨ a = 100 at ha_cases
  rcases ha_cases with h1 | h10' | h100
  · exact ⟨k, by simp [h1, heq]⟩
  · exact ⟨k + 1, by rw [h10', heq, pow_succ]; ring⟩
  · exact ⟨k + 2, by rw [h100, heq, pow_add]; norm_num; ring⟩

/-- With zero present, only the roots outside the two proven separated-block families remain. -/
def H1 : Prop := ∀ n : ℕ, 3000000 < n → ¬ 10 ∣ n →
  (Nat.digits 10 (n ^ 3)).toFinset.card ≤ 3 → 0 ∈ Nat.digits 10 (n ^ 3) →
  (¬ ∃ a b k : ℕ, 0 < a ∧ a < 1000 ∧ 0 < b ∧ b < 1000 ∧ 11 ≤ k ∧ n = a * 10 ^ k + b) →
  (¬ ∃ a b k : ℕ, 0 < a ∧ 0 < b ∧ ¬ 10 ∣ a ∧ ¬ 10 ∣ b ∧ 3 ≤ k ∧
      b ^ 3 < 10 ^ (k - 1) ∧ 3 * a * b ^ 2 < 10 ^ (k - 1) ∧
      3 * a ^ 2 * b < 10 ^ (k - 1) ∧ n = a * 10 ^ k - b) →
  ∃ k : ℕ, n = 10 ^ k + 1

/-- Cubes with three nonzero digits and no zero form a separate tail. -/
def H2 : Prop := ∀ n : ℕ, 3000000 < n → ¬ 10 ∣ n →
  (Nat.digits 10 (n ^ 3)).toFinset.card ≤ 3 → 0 ∉ Nat.digits 10 (n ^ 3) → False

theorem main : H1 → H2 → OMA.R_oeis_a202940_R1.H2 := by
  intro h1 h2 n hn h10 hd
  apply Or.inr
  by_cases sub : ∃ a b k : ℕ, 0 < a ∧ 0 < b ∧ ¬ 10 ∣ a ∧ ¬ 10 ∣ b ∧ 3 ≤ k ∧
      b ^ 3 < 10 ^ (k - 1) ∧ 3 * a * b ^ 2 < 10 ^ (k - 1) ∧
      3 * a ^ 2 * b < 10 ^ (k - 1) ∧ n = a * 10 ^ k - b
  · obtain ⟨a, b, k, ha, hb, ha10, hb10, hk, h0, h1, h2, rfl⟩ := sub
    have large := A202940Negative.separated_negative a b k ha hb hk ha10 hb10 h0 h1 h2
    exact False.elim ((by decide : ¬ 4 ≤ 3) (large.trans hd))
  by_cases two : ∃ a b k : ℕ, 0 < a ∧ a < 1000 ∧ 0 < b ∧ b < 1000 ∧ 11 ≤ k ∧
      n = a * 10 ^ k + b
  · obtain ⟨a, b, k, ha, ha', hb, hb', hk, rfl⟩ := two
    have base : 10 ∣ (10 : ℕ) ^ k := dvd_pow_self _ (by omega)
    have hb10 : ¬ 10 ∣ b := by
      intro hbd
      exact h10 (dvd_add (dvd_mul_of_dvd_right base a) hbd)
    exact two_block_family a b k ha ha' hb hb' hk hb10 hd
  · by_cases hz : 0 ∈ Nat.digits 10 (n ^ 3)
    · exact h1 n hn h10 hd hz two sub
    · exact (h2 n hn h10 hd hz).elim

end OMA.R_oeis_a202940_R1_H2_R1

import OMAReductions.R_oeis_a290815_R1

import Mathlib

open scoped BigOperators

theorem L1 : ∀ (T : Finset ℕ) (d : ℕ → ℕ) (u : ℕ → ℤ) (N : ℕ),
    0 < N →
    (∀ k ∈ T, 0 < d k) →
    (∀ k ∈ T, Int.ModEq (N : ℤ) ((d k : ℤ) * u k) 1) →
    let q : ℚ := ∑ k ∈ T, 1 / (d k : ℚ)
    Nat.Coprime q.den N ∧
      ((N : ℤ) ∣ q.num ↔ (N : ℤ) ∣ ∑ k ∈ T, u k) := by
  classical
  intro T d u N _ hd hu
  let q : ℚ := ∑ k ∈ T, 1 / (d k : ℚ)
  let D : ℕ := ∏ k ∈ T, d k
  let C : ℤ := ∑ k ∈ T, ((D / d k : ℕ) : ℤ)
  change Nat.Coprime q.den N ∧
    ((N : ℤ) ∣ q.num ↔ (N : ℤ) ∣ ∑ k ∈ T, u k)
  have hdc (k : ℕ) (hk : k ∈ T) : Nat.Coprime (d k) N := by
    have h := hu k hk
    rw [Int.modEq_iff_dvd] at h
    obtain ⟨v, hv⟩ := h
    have hc : IsCoprime (d k : ℤ) (N : ℤ) := by
      first
      | refine ⟨u k, v, ?_⟩
        linear_combination -hv
      | refine ⟨u k, -v, ?_⟩
        linear_combination hv
    simpa only [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast] using hc
  have prod_coprime (S : Finset ℕ) :
      (∀ k ∈ S, Nat.Coprime (d k) N) →
        Nat.Coprime (∏ k ∈ S, d k) N := by
    induction S using Finset.induction_on with
    | empty =>
        intro _
        simp
    | @insert k S hk ih =>
        intro h
        rw [Finset.prod_insert hk]
        have h₁ := h k (Finset.mem_insert_self _ _)
        have h₂ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
        exact (h₁.symm.mul_right h₂.symm).symm
  have hDN₀ : Nat.Coprime D N := prod_coprime T hdc
  have hDN : IsCoprime (D : ℤ) (N : ℤ) := by
    simpa only [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast] using hDN₀
  have hdiv (k : ℕ) (hk : k ∈ T) : d k ∣ D :=
    Finset.dvd_prod_of_mem d hk
  have hclear : (D : ℚ) * q = (C : ℚ) := by
    dsimp only [q, C]
    rw [Finset.mul_sum]
    calc
      _ = ∑ k ∈ T, (((D / d k : ℕ) : ℤ) : ℚ) := by
        refine Finset.sum_congr rfl ?_
        intro k hk
        have hk₀ : (d k : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (ne_of_gt (hd k hk))
        simp only [Int.cast_natCast, Nat.cast_div (hdiv k hk) hk₀,
          div_eq_mul_inv, one_mul]
      _ = _ :=
        (map_sum (Int.castRingHom ℚ) (fun k : ℕ => ((D / d k : ℕ) : ℤ)) T).symm
  have hcross : (D : ℤ) * q.num = C * (q.den : ℤ) := by
    have hden₀ : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hnum : q * (q.den : ℚ) = (q.num : ℚ) :=
      (eq_div_iff hden₀).mp (Rat.num_div_den q).symm
    have h : (D : ℚ) * (q.num : ℚ) = (C : ℚ) * (q.den : ℚ) := by
      calc
        (D : ℚ) * (q.num : ℚ) = ((D : ℚ) * q) * (q.den : ℚ) := by
          rw [mul_assoc, hnum]
        _ = (C : ℚ) * (q.den : ℚ) := by rw [hclear]
    exact_mod_cast h
  have hden : q.den ∣ D := by
    have hc : IsCoprime (q.den : ℤ) q.num := by
      rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
      exact q.reduced.symm
    have h : (q.den : ℤ) ∣ (D : ℤ) * q.num := by
      rw [hcross]
      exact dvd_mul_of_dvd_right (dvd_refl _) _
    have h' : (q.den : ℤ) ∣ (D : ℤ) := hc.dvd_of_dvd_mul_right h
    exact_mod_cast h'
  have hqN : IsCoprime (q.den : ℤ) (N : ℤ) := by
    obtain ⟨a, b, hab⟩ := hDN
    obtain ⟨e, he⟩ := hden
    have he' : (D : ℤ) = (q.den : ℤ) * (e : ℤ) := by exact_mod_cast he
    rw [he'] at hab
    refine ⟨a * (e : ℤ), b, ?_⟩
    linear_combination hab
  have hterm (k : ℕ) (hk : k ∈ T) :
      Int.ModEq (N : ℤ) ((D / d k : ℕ) : ℤ) ((D : ℤ) * u k) := by
    have hm : ((D / d k : ℕ) : ℤ) * (d k : ℤ) = (D : ℤ) := by
      exact_mod_cast (Nat.div_mul_cancel (hdiv k hk))
    have h : Int.ModEq (N : ℤ)
        (((D / d k : ℕ) : ℤ) * ((d k : ℤ) * u k))
        (((D / d k : ℕ) : ℤ) * 1) := by
      first
      | exact (hu k hk).mul_left _
      | exact (Int.ModEq.refl _).mul (hu k hk)
    simpa only [← mul_assoc, hm, mul_one] using h.symm
  have sum_mod (S : Finset ℕ) :
      (∀ k ∈ S, Int.ModEq (N : ℤ) ((D / d k : ℕ) : ℤ) ((D : ℤ) * u k)) →
      Int.ModEq (N : ℤ) (∑ k ∈ S, ((D / d k : ℕ) : ℤ))
        (∑ k ∈ S, (D : ℤ) * u k) := by
    induction S using Finset.induction_on with
    | empty =>
        intro _
        simp only [Finset.sum_empty]
        exact Int.ModEq.refl _
    | @insert k S hk ih =>
        intro h
        simp only [Finset.sum_insert hk]
        exact (h k (Finset.mem_insert_self _ _)).add
          (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
  have hsum : Int.ModEq (N : ℤ) C ((D : ℤ) * ∑ k ∈ T, u k) := by
    rw [Finset.mul_sum]
    exact sum_mod T hterm
  have mod_zero (a : ℤ) : Int.ModEq (N : ℤ) a 0 ↔ (N : ℤ) ∣ a := by
    simp [Int.modEq_iff_dvd]
  have hs : ((N : ℤ) ∣ C) ↔ ((N : ℤ) ∣ (D : ℤ) * ∑ k ∈ T, u k) := by
    constructor
    · intro h
      exact (mod_zero _).mp (hsum.symm.trans ((mod_zero _).mpr h))
    · intro h
      exact (mod_zero _).mp (hsum.trans ((mod_zero _).mpr h))
  have cancel (a b : ℤ) (ha : IsCoprime (N : ℤ) a) :
      ((N : ℤ) ∣ a * b) ↔ ((N : ℤ) ∣ b) := by
    constructor
    · intro h
      apply ha.dvd_of_dvd_mul_right
      simpa only [mul_comm] using h
    · intro h
      exact dvd_mul_of_dvd_right h a
  refine ⟨?_, ?_⟩
  · simpa only [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast] using hqN
  · calc
      ((N : ℤ) ∣ q.num) ↔ ((N : ℤ) ∣ (D : ℤ) * q.num) :=
        (cancel _ _ hDN.symm).symm
      _ ↔ ((N : ℤ) ∣ (q.den : ℤ) * C) := by rw [hcross, mul_comm C]
      _ ↔ ((N : ℤ) ∣ C) := cancel _ _ hqN.symm
      _ ↔ ((N : ℤ) ∣ (D : ℤ) * ∑ k ∈ T, u k) := hs
      _ ↔ ((N : ℤ) ∣ ∑ k ∈ T, u k) := cancel _ _ hDN.symm

theorem L2 : ∀ (N b k j : ℕ) (u v : ℤ),
  Int.ModEq (N : ℤ) ((k : ℤ) * u) 1 →
  Int.ModEq (N : ℤ) (((k : ℤ) + (j : ℤ) * (b : ℤ)) * v) 1 →
  (N : ℤ) ∣ (b : ℤ) ^ 3 →
  Int.ModEq (N : ℤ) v (u - (j : ℤ) * (b : ℤ) * u ^ 2 + (j : ℤ) ^ 2 * (b : ℤ) ^ 2 * u ^ 3) := by
  intro N b k j u v hk hv hb
  let x : ℤ := (j : ℤ) * (b : ℤ)
  let p : ℤ := 1 - x * u + x ^ 2 * u ^ 2
  let w : ℤ :=
    u - (j : ℤ) * (b : ℤ) * u ^ 2 + (j : ℤ) ^ 2 * (b : ℤ) ^ 2 * u ^ 3
  have hw : w = u * p := by
    dsimp [w, p, x]
    ring
  have he : Int.ModEq (N : ℤ) ((b : ℤ) ^ 3 * ((j : ℤ) ^ 3 * u ^ 3)) 0 :=
    Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hb _)
  have ha : Int.ModEq (N : ℤ) (((k : ℤ) + x) * w) 1 := by
    calc
      ((k : ℤ) + x) * w = ((k : ℤ) * u) * p + (x * u) * p := by
        rw [hw]
        ring
      _ ≡ 1 * p + (x * u) * p [ZMOD (N : ℤ)] :=
        (hk.mul (Int.ModEq.refl p)).add (Int.ModEq.refl _)
      _ = 1 + (b : ℤ) ^ 3 * ((j : ℤ) ^ 3 * u ^ 3) := by
        dsimp [p, x]
        ring
      _ ≡ 1 [ZMOD (N : ℤ)] := by
        simpa only [add_zero] using (Int.ModEq.refl (1 : ℤ)).add he
  change Int.ModEq (N : ℤ) (((k : ℤ) + x) * v) 1 at hv
  change Int.ModEq (N : ℤ) v w
  calc
    v = 1 * v := (one_mul v).symm
    _ ≡ (((k : ℤ) + x) * w) * v [ZMOD (N : ℤ)] :=
      ha.symm.mul (Int.ModEq.refl v)
    _ = (((k : ℤ) + x) * v) * w := by ring
    _ ≡ 1 * w [ZMOD (N : ℤ)] := hv.mul (Int.ModEq.refl w)
    _ = w := one_mul w

theorem L3_aux1 {α : Type*} (T : Finset α) (m : ℤ) (f g : α → ℤ) :
    (∀ k ∈ T, Int.ModEq m (f k) (g k)) →
    Int.ModEq m (∑ k ∈ T, f k) (∑ k ∈ T, g k) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      intro _
      simp [Int.ModEq]
  | @insert k T hk ih =>
      intro h
      simp only [Finset.sum_insert hk]
      exact (h k (Finset.mem_insert_self _ _)).add
        (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

theorem L3_aux2 (p s : ℕ) (u : ℕ → ℤ) (hp : Nat.Prime p)
    (hs : s = 2 ∨ s = 4)
    (hu : ∀ k : ℕ, ¬ p ∣ k → Int.ModEq (p : ℤ) ((k : ℤ) * u k) 1) :
    Int.ModEq (p : ℤ)
      (∑ k ∈ (Finset.Icc 1 p).filter (fun k => ¬ p ∣ k), u k ^ s)
      (if (p - 1) ∣ s then (p : ℤ) - 1 else 0) := by
  let T : Finset ℕ := (Finset.Icc 1 p).filter (fun k => ¬ p ∣ k)
  have hp2 := hp.two_le
  have hmem (k : ℕ) : k ∈ T ↔ 1 ≤ k ∧ k < p := by
    simp only [T, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hk1, hkp⟩, hknd⟩
      have hne : k ≠ p := by
        rintro rfl
        exact hknd (dvd_refl _)
      exact ⟨hk1, lt_of_le_of_ne hkp hne⟩
    · rintro ⟨hk1, hkp⟩
      exact ⟨⟨hk1, hkp.le⟩, fun h =>
        (not_le_of_gt hkp) (Nat.le_of_dvd (by omega) h)⟩
  have hex : (p - 1) ∣ s ↔ p = 2 ∨ p = 3 ∨ (p = 5 ∧ s = 4) := by
    constructor
    · intro hd
      have hle := Nat.le_of_dvd (show 0 < s by omega) hd
      have hp5 : p ≤ 5 := by omega
      interval_cases p <;> rcases hs with rfl | rfl <;>
        first
        | decide
        | exact ((by decide : ¬ Nat.Prime 4) hp).elim
        | exact ((by decide : ¬ (5 - 1 : ℕ) ∣ 2) hd).elim
    · rintro (rfl | rfl | ⟨rfl, rfl⟩)
      · exact one_dvd _
      · rcases hs with rfl | rfl <;> decide
      · decide
  change Int.ModEq (p : ℤ) (∑ k ∈ T, u k ^ s)
    (if (p - 1) ∣ s then (p : ℤ) - 1 else 0)
  by_cases he : p = 2 ∨ p = 3 ∨ (p = 5 ∧ s = 4)
  · rw [if_pos (hex.mpr he)]
    have hconst : (∑ k ∈ T, (1 : ℤ)) = (p : ℤ) - 1 := by
      rcases he with rfl | rfl | ⟨rfl, _⟩ <;> decide
    rw [← hconst]
    apply L3_aux1
    intro k hk
    obtain ⟨hk1, hkp⟩ := (hmem k).mp hk
    have hkpow : Int.ModEq (p : ℤ) ((k : ℤ) ^ s) 1 := by
      rcases he with rfl | rfl | ⟨rfl, rfl⟩
      · rcases hs with rfl | rfl <;> interval_cases k <;> decide
      · rcases hs with rfl | rfl <;> interval_cases k <;> decide
      · interval_cases k <;> decide
    have h := (hu k (Finset.mem_filter.mp hk).2).pow s
    rw [mul_pow, one_pow] at h
    simpa only [one_mul] using
      (hkpow.mul (Int.ModEq.refl (u k ^ s))).symm.trans h
  · rw [if_neg (fun h => he (hex.mp h))]
    have hpodd : p % 2 = 1 := by
      have hn : ¬ 2 ∣ p := by
        intro hd
        rcases (Nat.dvd_prime hp).mp hd with hd | hd
        · omega
        · exact he (Or.inl hd.symm)
      rw [Nat.dvd_iff_mod_eq_zero] at hn
      have hh := Nat.mod_lt p (by decide : 0 < 2)
      omega
    let f (k : ℕ) : ℕ := if 2 * k < p then 2 * k else 2 * k - p
    have hf (k : ℕ) (hk : k ∈ T) : f k ∈ T := by
      obtain ⟨hk1, hkp⟩ := (hmem k).mp hk
      apply (hmem _).mpr
      by_cases hh : 2 * k < p
      · simp only [f, if_pos hh]
        omega
      · simp only [f, if_neg hh]
        omega
    have hperm : (∑ k ∈ T, u (f k) ^ s) = ∑ k ∈ T, u k ^ s := by
      refine Finset.sum_bij (fun k _ => f k) hf ?_ ?_ ?_
      · intro x hx y hy hxy
        by_cases h₁ : 2 * x < p <;> by_cases h₂ : 2 * y < p <;>
          simp only [f, h₁, h₂, if_true, if_false] at hxy <;> omega
      · intro y hy
        obtain ⟨hy1, hyp⟩ := (hmem y).mp hy
        by_cases hh : y % 2 = 0
        · have hlt : 2 * (y / 2) < p := by omega
          refine ⟨y / 2, (hmem _).mpr (by omega), ?_⟩
          simp only [f, if_pos hlt]
          omega
        · have hlt : ¬ 2 * ((y + p) / 2) < p := by omega
          refine ⟨(y + p) / 2, (hmem _).mpr (by omega), ?_⟩
          simp only [f, if_neg hlt]
          omega
      · intro k hk
        rfl
    have hfmod (k : ℕ) : Int.ModEq (p : ℤ) (f k : ℤ) (2 * (k : ℤ)) := by
      by_cases hh : 2 * k < p
      · simp only [f, if_pos hh, Nat.cast_mul, Nat.cast_ofNat]
        exact Int.ModEq.refl _
      · have hle : p ≤ 2 * k := by omega
        rw [Int.modEq_iff_dvd]
        refine ⟨1, ?_⟩
        simp only [f, if_neg hh, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat]
        ring
    have hsum' : Int.ModEq (p : ℤ) (∑ k ∈ T, u k ^ s)
        ((2 : ℤ) ^ s * ∑ k ∈ T, u (f k) ^ s) := by
      rw [Finset.mul_sum]
      apply L3_aux1
      intro k hk
      have hfu : Int.ModEq (p : ℤ) ((k : ℤ) * (2 * u (f k))) 1 := by
        have h := ((hfmod k).symm.mul (Int.ModEq.refl (u (f k)))).trans
          (hu (f k) (Finset.mem_filter.mp (hf k hk)).2)
        convert h using 1 <;> ring
      have hl := (Int.ModEq.refl (u k)).mul hfu.symm
      have hr := (hu k (Finset.mem_filter.mp hk).2).mul (Int.ModEq.refl (2 * u (f k)))
      rw [mul_one, show u k * ((k : ℤ) * (2 * u (f k))) =
        ((k : ℤ) * u k) * (2 * u (f k)) by ring] at hl
      have h : Int.ModEq (p : ℤ) (u k) (2 * u (f k)) :=
        hl.trans (by simpa only [one_mul] using hr)
      simpa only [mul_pow] using h.pow s
    have hsum : Int.ModEq (p : ℤ) (∑ k ∈ T, u k ^ s)
        ((2 : ℤ) ^ s * ∑ k ∈ T, u k ^ s) := by
      simpa only [hperm] using hsum'
    have hn3 : ¬ p ∣ 3 := by
      intro hd
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with h | h
      · omega
      · exact he (Or.inr (Or.inl h))
    have hnd : ¬ p ∣ (2 ^ s - 1 : ℕ) := by
      rcases hs with rfl | rfl
      · exact hn3
      · change ¬ p ∣ 3 * 5
        intro hd
        rcases hp.dvd_mul.mp hd with h | h
        · exact hn3 h
        · rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp h with h' | h'
          · omega
          · exact he (Or.inr (Or.inr ⟨h', rfl⟩))
    have hcop : IsCoprime (p : ℤ) ((2 : ℤ) ^ s - 1) := by
      have habs : ((2 : ℤ) ^ s - 1).natAbs = 2 ^ s - 1 := by
        rcases hs with rfl | rfl <;> decide
      rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, habs]
      exact hp.coprime_iff_not_dvd.mpr hnd
    have hd : (p : ℤ) ∣ (∑ k ∈ T, u k ^ s) * ((2 : ℤ) ^ s - 1) := by
      convert Int.modEq_iff_dvd.mp hsum using 1 <;> ring
    rw [Int.modEq_iff_dvd, zero_sub, dvd_neg]
    exact hcop.dvd_of_dvd_mul_right hd

theorem L3 : ∀ (p a s : ℕ) (u : ℕ → ℤ), Nat.Prime p → 1 ≤ a → (s = 2 ∨ s = 4) →
  (∀ k : ℕ, ¬ p ∣ k → Int.ModEq ((p : ℤ) ^ a) ((k : ℤ) * u k) 1) →
  Int.ModEq ((p : ℤ) ^ a)
    (∑ k ∈ (Finset.Icc 1 (p ^ a)).filter (fun k => ¬ p ∣ k), u k ^ s)
    (if (p - 1) ∣ s then (p : ℤ) ^ (a - 1) * ((p : ℤ) - 1) else 0) := by
  intro p a s u hp
  induction a with
  | zero =>
      intro ha
      omega
  | succ a ih =>
      intro _ hs hu
      by_cases ha : a = 0
      · subst a
        simpa only [Nat.zero_add, Nat.zero_sub, Nat.reduceSub, pow_zero, pow_one,
          one_mul] using
          L3_aux2 p s u hp hs (fun k hk => by
            simpa only [Nat.zero_add, pow_one] using hu k hk)
      have ha' : 1 ≤ a := by omega
      let b : ℕ := p ^ a
      let m : ℤ := (p : ℤ) ^ (a + 1)
      let T : Finset ℕ := (Finset.Icc 1 b).filter (fun k => ¬ p ∣ k)
      let R : Finset ℕ := Finset.range p
      let U : Finset ℕ := (Finset.Icc 1 (b * p)).filter (fun k => ¬ p ∣ k)
      have hb : 0 < b := pow_pos hp.pos _
      have hpb : p ∣ b := dvd_pow_self p (by omega)
      have hbcast : (b : ℤ) = (p : ℤ) ^ a := by simp [b]
      have hm : m = (b : ℤ) * (p : ℤ) := by rw [hbcast]; exact pow_succ _ _
      have hshift (k j : ℕ) : p ∣ k + j * b ↔ p ∣ k := by
        have hj : p ∣ j * b := dvd_mul_of_dvd_right hpb j
        exact ⟨fun h => by simpa using Nat.dvd_sub h hj, fun h => dvd_add h hj⟩
      have hpartition :
          (∑ x ∈ T ×ˢ R, u (x.1 + x.2 * b) ^ s) = ∑ x ∈ U, u x ^ s := by
        refine Finset.sum_bij (fun x _ => x.1 + x.2 * b) ?_ ?_ ?_ ?_
        · intro x hx
          obtain ⟨hk, hj⟩ := Finset.mem_product.mp hx
          obtain ⟨⟨hk1, hkb⟩, hknd⟩ := (Finset.mem_filter.mp hk).imp_left
            (fun h => Finset.mem_Icc.mp h)
          have hjp : x.2 < p := Finset.mem_range.mp hj
          have hle : (x.2 + 1) * b ≤ p * b := Nat.mul_le_mul_right b (by omega)
          rw [Nat.add_mul, one_mul, Nat.mul_comm p b] at hle
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              fun hd => hknd ((hshift _ _).mp hd)⟩
        · intro x hx y hy hxy
          have hkx := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).1
          have hky := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hy).1).1
          have hj : x.2 = y.2 := by
            by_contra hn
            rcases lt_or_gt_of_ne hn with h | h
            · have hh : (x.2 + 1) * b ≤ y.2 * b := Nat.mul_le_mul_right b (by omega)
              rw [Nat.add_mul, one_mul] at hh
              omega
            · have hh : (y.2 + 1) * b ≤ x.2 * b := Nat.mul_le_mul_right b (by omega)
              rw [Nat.add_mul, one_mul] at hh
              omega
          apply Prod.ext
          · rw [hj] at hxy
            omega
          · exact hj
        · intro x hx
          obtain ⟨hxb, hxnd⟩ := Finset.mem_filter.mp hx
          obtain ⟨hx1, hxle⟩ := Finset.mem_Icc.mp hxb
          let k : ℕ := (x - 1) % b + 1
          let j : ℕ := (x - 1) / b
          have hk1 : 1 ≤ k := by dsimp [k]; omega
          have hkb : k ≤ b := by
            have h := Nat.mod_lt (x - 1) hb
            dsimp [k]
            omega
          have hjp : j < p := by
            change (x - 1) / b < p
            apply (Nat.div_lt_iff_lt_mul hb).mpr
            rw [Nat.mul_comm p b]
            omega
          have hkj : k + j * b = x := by
            have h := Nat.mod_add_div (x - 1) b
            rw [Nat.mul_comm b ((x - 1) / b)] at h
            dsimp [k, j]
            omega
          refine ⟨(k, j), Finset.mem_product.mpr ⟨?_, Finset.mem_range.mpr hjp⟩, hkj⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkb⟩, fun hd =>
            hxnd (hkj ▸ (hshift k j).mpr hd)⟩
        · intro x hx
          rfl
      have hd2 : m ∣ (b : ℤ) ^ 2 := by
        change (p : ℤ) ^ (a + 1) ∣ (b : ℤ) ^ 2
        rw [hbcast, ← pow_mul]
        exact pow_dvd_pow _ (by omega)
      have hd3 : m ∣ (b : ℤ) ^ 3 :=
        dvd_trans hd2 (pow_dvd_pow (b : ℤ) (by decide))
      -- The linear term contains u k ^ (s + 1), since the shift contains u k ^ 2.
      have hterm (k j : ℕ) (hknd : ¬ p ∣ k) :
          Int.ModEq m (u (k + j * b) ^ s)
            (u k ^ s - (s : ℤ) * (j : ℤ) * (b : ℤ) * u k ^ (s + 1)) := by
        have hu0 : Int.ModEq ((p ^ (a + 1) : ℕ) : ℤ) ((k : ℤ) * u k) 1 := by
          simpa only [Nat.cast_pow] using hu k hknd
        have hu1 : Int.ModEq ((p ^ (a + 1) : ℕ) : ℤ)
            (((k : ℤ) + (j : ℤ) * (b : ℤ)) * u (k + j * b)) 1 := by
          simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul] using
            hu (k + j * b) (fun h => hknd ((hshift k j).mp h))
        have hd3' : ((p ^ (a + 1) : ℕ) : ℤ) ∣ (b : ℤ) ^ 3 := by
          simpa only [Nat.cast_pow] using hd3
        have hL : Int.ModEq m (u (k + j * b))
            (u k - (j : ℤ) * (b : ℤ) * u k ^ 2 +
              (j : ℤ) ^ 2 * (b : ℤ) ^ 2 * u k ^ 3) := by
          simpa only [Nat.cast_pow] using
            L2 (p ^ (a + 1)) b k j (u k) (u (k + j * b)) hu0 hu1 hd3'
        let z : ℤ := u k
        let t : ℤ := (j : ℤ) * (b : ℤ) * z ^ 2
        have hlin : Int.ModEq m (u (k + j * b)) (z - t) := by
          refine hL.trans (Int.modEq_iff_dvd.mpr ?_)
          have hquad : m ∣ -((j : ℤ) ^ 2 * (b : ℤ) ^ 2 * u k ^ 3) :=
            dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd2 _) _)
          convert hquad using 1 <;> dsimp [t, z] <;> ring
        have ht : m ∣ t ^ 2 := by
          refine dvd_trans hd2 ⟨(j : ℤ) ^ 2 * z ^ 4, ?_⟩
          dsimp [t]
          ring
        refine (hlin.pow s).trans (Int.modEq_iff_dvd.mpr ?_)
        rcases hs with rfl | rfl
        · refine dvd_trans ht ⟨-1, ?_⟩
          norm_num <;> dsimp [t, z] <;> ring
        · refine dvd_trans ht ⟨-6 * z ^ 2 + 4 * z * t - t ^ 2, ?_⟩
          norm_num <;> dsimp [t, z] <;> ring
      have htri (n : ℕ) : (2 : ℤ) * (∑ j ∈ Finset.range n, (j : ℤ)) =
          (n : ℤ) * ((n : ℤ) - 1) := by
        induction n with
        | zero => simp
        | succ n ih =>
            rw [Finset.sum_range_succ, Nat.cast_succ]
            linear_combination ih
      have hst : (s : ℤ) * (∑ j ∈ R, (j : ℤ)) =
          (p : ℤ) * (((s / 2 : ℕ) : ℤ) * ((p : ℤ) - 1)) := by
        dsimp only [R]
        rcases hs with rfl | rfl
        · norm_num
          linear_combination htri p
        · norm_num
          linear_combination 2 * htri p
      have hrow (k : ℕ) (hk : k ∈ T) :
          Int.ModEq m (∑ j ∈ R, u (k + j * b) ^ s) ((p : ℤ) * u k ^ s) := by
        have h := L3_aux1 R m (fun j => u (k + j * b) ^ s)
          (fun j => u k ^ s - (s : ℤ) * (j : ℤ) * (b : ℤ) * u k ^ (s + 1))
          (fun j _ => hterm k j (Finset.mem_filter.mp hk).2)
        refine h.trans (Int.modEq_iff_dvd.mpr ?_)
        have hconst : (∑ j ∈ R, u k ^ s) = (p : ℤ) * u k ^ s := by
          simp [R, nsmul_eq_mul]
        have hcorr :
            (∑ j ∈ R, (s : ℤ) * (j : ℤ) * (b : ℤ) * u k ^ (s + 1)) =
            ((s : ℤ) * ∑ j ∈ R, (j : ℤ)) * ((b : ℤ) * u k ^ (s + 1)) := by
          calc
            _ = ∑ j ∈ R, (j : ℤ) * ((s : ℤ) * (b : ℤ) * u k ^ (s + 1)) := by
              apply Finset.sum_congr rfl
              intro j _
              ring
            _ = _ := by rw [← Finset.sum_mul]; ring
        rw [Finset.sum_sub_distrib, hconst, hcorr, hst, hm]
        refine ⟨((s / 2 : ℕ) : ℤ) * ((p : ℤ) - 1) * u k ^ (s + 1), ?_⟩
        ring
      have hlift : Int.ModEq m (∑ x ∈ U, u x ^ s) ((p : ℤ) * ∑ k ∈ T, u k ^ s) := by
        rw [← hpartition, Finset.sum_product, Finset.mul_sum]
        exact L3_aux1 T m _ _ hrow
      have huprev (k : ℕ) (hk : ¬ p ∣ k) :
          Int.ModEq ((p : ℤ) ^ a) ((k : ℤ) * u k) 1 := by
        rw [Int.modEq_iff_dvd]
        exact dvd_trans (pow_dvd_pow (p : ℤ) (by omega : a ≤ a + 1))
          (Int.modEq_iff_dvd.mp (hu k hk))
      have hi := ih ha' hs huprev
      let v : ℤ := if (p - 1) ∣ s then (p : ℤ) ^ (a - 1) * ((p : ℤ) - 1) else 0
      change Int.ModEq ((p : ℤ) ^ a) (∑ k ∈ T, u k ^ s) v at hi
      have hnext : Int.ModEq m ((p : ℤ) * ∑ k ∈ T, u k ^ s) ((p : ℤ) * v) := by
        obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hi
        refine Int.modEq_iff_dvd.mpr ⟨c, ?_⟩
        rw [hm, hbcast]
        linear_combination (p : ℤ) * hc
      have hv : (p : ℤ) * v =
          (if (p - 1) ∣ s then (p : ℤ) ^ (a + 1 - 1) * ((p : ℤ) - 1) else 0) := by
        dsimp only [v]
        split_ifs
        · rw [show a + 1 - 1 = (a - 1) + 1 by omega, pow_succ]
          ring
        · ring
      rw [hv] at hnext
      rw [show p ^ (a + 1) = b * p from pow_succ p a]
      exact hlift.trans hnext

theorem L4_aux1 (b d k : ℕ) (hd : 0 < d) (hc : Nat.Coprime d b) :
    ((Finset.range d).filter (fun j => Nat.Coprime (k + j * b) d)).card =
      d.totient := by
  classical
  let r (j : ℕ) := (k + j * b) % d
  have hr (j : ℕ) : r j ∈ Finset.range d :=
    Finset.mem_range.mpr (Nat.mod_lt _ hd)
  have hcZ : IsCoprime (d : ℤ) (b : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
    exact hc
  have hcalc (j : ℕ) :
      (r j : ℤ) + (d : ℤ) * (((k + j * b) / d : ℕ) : ℤ) =
        (k : ℤ) + (j : ℤ) * (b : ℤ) := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) (Nat.mod_add_div (k + j * b) d)
    push_cast at h
    exact h
  have hinj {i j : ℕ} (hi : i ∈ Finset.range d) (hj : j ∈ Finset.range d)
      (h : r i = r j) : i = j := by
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have hv : (d : ℤ) ∣ ((j : ℤ) - (i : ℤ)) * (b : ℤ) := by
      refine ⟨(((k + j * b) / d : ℕ) : ℤ) - (((k + i * b) / d : ℕ) : ℤ), ?_⟩
      have h₁ := hcalc i
      have h₂ := hcalc j
      rw [h] at h₁
      linear_combination h₁ - h₂
    have hm : Int.ModEq (d : ℤ) (i : ℤ) (j : ℤ) :=
      Int.modEq_iff_dvd.mpr (hcZ.dvd_of_dvd_mul_right hv)
    change (i : ℤ) % (d : ℤ) = (j : ℤ) % (d : ℤ) at hm
    have ei : (i : ℤ) % (d : ℤ) = (i : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    have ej : (j : ℤ) % (d : ℤ) = (j : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [ei, ej] at hm
    exact_mod_cast hm
  have himg : (Finset.range d).image r = Finset.range d := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      exact hr j
    · rw [Finset.card_image_of_injOn (fun _ hi _ hj h => hinj hi hj h)]
  have hgcd (x : ℕ) : Nat.gcd (x % d) d = Nat.gcd x d :=
    (Nat.gcd_rec d x).symm.trans (Nat.gcd_comm d x)
  have hcop (j : ℕ) : Nat.Coprime (r j) d ↔ Nat.Coprime (k + j * b) d := by
    change Nat.gcd ((k + j * b) % d) d = 1 ↔ Nat.gcd (k + j * b) d = 1
    rw [hgcd]
  let A := (Finset.range d).filter (fun j => Nat.Coprime (k + j * b) d)
  let B := (Finset.range d).filter (fun y => Nat.Coprime y d)
  have hAB : A.image r = B := by
    ext y
    constructor
    · intro hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_filter.mpr ⟨hr j, (hcop j).mpr (Finset.mem_filter.mp hj).2⟩
    · intro hy
      have hy' := Finset.mem_filter.mp hy
      have hy'' : y ∈ (Finset.range d).image r := by
        rw [himg]
        exact hy'.1
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy''
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, (hcop j).mp hy'.2⟩, rfl⟩
  change A.card = d.totient
  calc
    A.card = (A.image r).card :=
      (Finset.card_image_of_injOn (fun _ hi _ hj h =>
        hinj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 h)).symm
    _ = B.card := congrArg Finset.card hAB
    _ = d.totient := by
      first
      | rfl
      | simpa only [B, Nat.totient, Nat.coprime_comm]
      | exact?

theorem L4_aux2 {ι : Type*} (S : Finset ι) (N : ℤ) (f g : ι → ℤ)
    (h : ∀ i ∈ S, Int.ModEq N (f i) (g i)) :
    Int.ModEq N (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      rfl
  | @insert i S hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (h i (Finset.mem_insert_self _ _)).add
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem L4 : ∀ (p a d t s : ℕ) (u : ℕ → ℤ), Nat.Prime p → 1 ≤ a → 0 < d → ¬ p ∣ d → (t = 0 ∨ (t = 1 ∧ p = 2)) → (s = 2 ∨ s = 4) →
  (∀ k : ℕ, ¬ p ∣ k → Int.ModEq ((p : ℤ) ^ (a + t)) ((k : ℤ) * u k) 1) →
  Int.ModEq ((p : ℤ) ^ (a + t))
    (∑ k ∈ (Finset.Icc 1 (p ^ a * d)).filter (fun k => Nat.Coprime k (p ^ a * d)), u k ^ s)
    ((d.totient : ℤ) * ∑ k ∈ (Finset.Icc 1 (p ^ a)).filter (fun k => ¬ p ∣ k), u k ^ s) := by
  classical
  intro p a d t s u hp ha hd hpd ht hs hu
  let b := p ^ a
  let N : ℤ := (p : ℤ) ^ (a + t)
  let K := (Finset.Icc 1 b).filter (fun k => ¬ p ∣ k)
  let J (k : ℕ) := (Finset.range d).filter (fun j => Nat.Coprime (k + j * b) d)
  let S := (Finset.Icc 1 (b * d)).filter (fun x => Nat.Coprime x (b * d))
  change Int.ModEq N (∑ x ∈ S, u x ^ s) ((d.totient : ℤ) * ∑ k ∈ K, u k ^ s)
  have hb : 0 < b := pow_pos hp.pos _
  have hpb : p ∣ b := dvd_pow_self p (by omega : a ≠ 0)
  have hdb : Nat.Coprime d b := ((hp.coprime_iff_not_dvd.mpr hpd).pow_left a).symm
  have hpow (x : ℕ) : Nat.Coprime x b ↔ ¬ p ∣ x := by
    constructor
    · intro h hx
      change Nat.gcd x b = 1 at h
      have h₁ := Nat.dvd_gcd hx hpb
      rw [h] at h₁
      have h₂ := Nat.le_of_dvd (by decide : 0 < (1 : ℕ)) h₁
      have h₃ := hp.two_le
      omega
    · intro h
      exact ((hp.coprime_iff_not_dvd.mpr h).pow_left a).symm
  have hprod (x : ℕ) :
      Nat.Coprime x (b * d) ↔ Nat.Coprime x b ∧ Nat.Coprime x d := by
    have down {m n : ℕ} (hm : m ∣ n) (hh : Nat.Coprime x n) : Nat.Coprime x m := by
      change Nat.gcd x m = 1
      apply Nat.dvd_one.mp
      change Nat.gcd x n = 1 at hh
      rw [← hh]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_right _ _) hm)
    constructor
    · intro h
      exact ⟨down ⟨d, rfl⟩ h, down ⟨b, Nat.mul_comm b d⟩ h⟩
    · rintro ⟨h₁, h₂⟩
      exact h₁.mul_right h₂
  have hshift (k j : ℕ) : (¬ p ∣ k + j * b) ↔ (¬ p ∣ k) := by
    have hj : p ∣ j * b := dvd_mul_of_dvd_right hpb j
    apply not_congr
    constructor
    · intro h
      simpa using Nat.dvd_sub h hj
    · intro h
      exact dvd_add h hj
  have hcop (k j : ℕ) :
      Nat.Coprime (k + j * b) (b * d) ↔ (¬ p ∣ k) ∧ Nat.Coprime (k + j * b) d := by
    rw [hprod, hpow, hshift k j]
  have hK (k : ℕ) : k ∈ K ↔ (1 ≤ k ∧ k ≤ b) ∧ ¬ p ∣ k := by
    simp only [K, Finset.mem_filter, Finset.mem_Icc]
  have hJ (k j : ℕ) : j ∈ J k ↔ j < d ∧ Nat.Coprime (k + j * b) d := by
    simp only [J, Finset.mem_filter, Finset.mem_range]
  have hS (x : ℕ) : x ∈ S ↔ (1 ≤ x ∧ x ≤ b * d) ∧ Nat.Coprime x (b * d) := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
  have hstep {i j : ℕ} (h : i < j) : i * b + b ≤ j * b := by
    simpa only [Nat.add_mul, Nat.one_mul] using
      Nat.mul_le_mul_right b (show i + 1 ≤ j by omega)
  have hgroup : (∑ x ∈ S, u x ^ s) = ∑ k ∈ K, ∑ j ∈ J k, u (k + j * b) ^ s := by
    symm
    calc
      (∑ k ∈ K, ∑ j ∈ J k, u (k + j * b) ^ s) =
          ∑ z ∈ K.sigma J, u (z.1 + z.2 * b) ^ s := by
        first
        | simpa only [Finset.sum_sigma]
        | simpa only [Finset.sum_sigma']
        | exact?
      _ = ∑ x ∈ S, u x ^ s := by
        refine Finset.sum_bij (fun z _ => z.1 + z.2 * b) ?_ ?_ ?_ ?_
        · rintro ⟨k, j⟩ hz
          change k + j * b ∈ S
          obtain ⟨hk, hj⟩ := Finset.mem_sigma.mp hz
          obtain ⟨⟨hk₁, hk₂⟩, hk₃⟩ := (hK k).mp hk
          obtain ⟨hj₁, hj₂⟩ := (hJ k j).mp hj
          have hh := hstep hj₁
          rw [Nat.mul_comm d b] at hh
          exact (hS (k + j * b)).mpr
            ⟨⟨by omega, by omega⟩, (hcop k j).mpr ⟨hk₃, hj₂⟩⟩
        · rintro ⟨k, j⟩ hz ⟨l, i⟩ hw he
          change k + j * b = l + i * b at he
          obtain ⟨hk, _⟩ := Finset.mem_sigma.mp hz
          obtain ⟨hl, _⟩ := Finset.mem_sigma.mp hw
          obtain ⟨⟨hk₁, hk₂⟩, _⟩ := (hK k).mp hk
          obtain ⟨⟨hl₁, hl₂⟩, _⟩ := (hK l).mp hl
          have hji : j = i := by
            by_contra hn
            rcases lt_or_gt_of_ne hn with h | h
            · have hh := hstep h
              omega
            · have hh := hstep h
              omega
          subst i
          have hkl : k = l := by omega
          subst l
          rfl
        · intro x hx
          obtain ⟨⟨hx₁, hx₂⟩, hx₃⟩ := (hS x).mp hx
          let k := (x - 1) % b + 1
          let j := (x - 1) / b
          have hk₁ : 1 ≤ k := by dsimp [k]; omega
          have hk₂ : k ≤ b := by
            have hh := Nat.mod_lt (x - 1) hb
            dsimp [k]
            omega
          have he : k + j * b = x := by
            have hh : (x - 1) % b + j * b = x - 1 := by
              simpa only [j, Nat.mul_comm b ((x - 1) / b)] using Nat.mod_add_div (x - 1) b
            dsimp only [k]
            omega
          have hj : j < d := by
            by_contra hn
            have hh := Nat.mul_le_mul_right b (show d ≤ j by omega)
            rw [Nat.mul_comm d b] at hh
            omega
          have hc := (hcop k j).mp (he.symm ▸ hx₃)
          exact ⟨⟨k, j⟩, Finset.mem_sigma.mpr
            ⟨(hK k).mpr ⟨⟨hk₁, hk₂⟩, hc.1⟩, (hJ k j).mpr ⟨hj, hc.2⟩⟩, he⟩
        · intro z hz
          rfl
  have hbz : (b : ℤ) = (p : ℤ) ^ a := by simp [b]
  have hNcast : ((p ^ (a + t) : ℕ) : ℤ) = N := by simp [N]
  have hN₂ : N ∣ (b : ℤ) ^ 2 := by
    rw [hbz, ← pow_mul]
    change (p : ℤ) ^ (a + t) ∣ (p : ℤ) ^ (a * 2)
    apply pow_dvd_pow
    rcases ht with h | ⟨h, _⟩ <;> omega
  have hN₃ : N ∣ (b : ℤ) ^ 3 :=
    dvd_trans hN₂ (pow_dvd_pow _ (by decide : (2 : ℕ) ≤ 3))
  have hN₂b : N ∣ 2 * (b : ℤ) := by
    rcases ht with h | ⟨h, hp₂⟩
    · refine ⟨2, ?_⟩
      rw [show N = (b : ℤ) by simp [N, h, hbz]]
      ring
    · have hN' : N = (b : ℤ) * 2 := by simp [N, h, hbz, hp₂, pow_succ]
      refine ⟨1, ?_⟩
      rw [hN']
      ring
  have hpoint (k j : ℕ) (hk : ¬ p ∣ k) :
      Int.ModEq N (u (k + j * b) ^ s) (u k ^ s) := by
    have hi := L2 (p ^ (a + t)) b k j (u k) (u (k + j * b))
      (by rw [hNcast]; exact hu k hk)
      (by
        rw [hNcast]
        simpa only [Nat.cast_add, Nat.cast_mul] using
          hu (k + j * b) ((hshift k j).mpr hk))
      (by rw [hNcast]; exact hN₃)
    rw [hNcast] at hi
    let w : ℤ := u k - (j : ℤ) * (b : ℤ) * u k ^ 2
    have htr : Int.ModEq N (w + (j : ℤ) ^ 2 * (b : ℤ) ^ 2 * u k ^ 3) w := by
      apply Int.modEq_iff_dvd.mpr
      change N ∣ w - (w + (j : ℤ) ^ 2 * (b : ℤ) ^ 2 * u k ^ 3)
      have he : w - (w + (j : ℤ) ^ 2 * (b : ℤ) ^ 2 * u k ^ 3) =
          (b : ℤ) ^ 2 * (-((j : ℤ) ^ 2 * u k ^ 3)) := by
        ring
      rw [he]
      exact dvd_mul_of_dvd_left hN₂ (-((j : ℤ) ^ 2 * u k ^ 3))
    have hv : Int.ModEq N (u (k + j * b)) w := hi.trans htr
    have hw : Int.ModEq N (w ^ 2) (u k ^ 2) := by
      apply Int.modEq_iff_dvd.mpr
      change N ∣ u k ^ 2 - w ^ 2
      have he : u k ^ 2 - w ^ 2 =
          (2 * (b : ℤ)) * ((j : ℤ) * u k ^ 3) +
            (b : ℤ) ^ 2 * (-((j : ℤ) ^ 2 * u k ^ 4)) := by
        change u k ^ 2 - (u k - (j : ℤ) * (b : ℤ) * u k ^ 2) ^ 2 = _
        ring
      rw [he]
      exact dvd_add
        (dvd_mul_of_dvd_left hN₂b ((j : ℤ) * u k ^ 3))
        (dvd_mul_of_dvd_left hN₂ (-((j : ℤ) ^ 2 * u k ^ 4)))
    have hvsq : Int.ModEq N (u (k + j * b) ^ 2) (w ^ 2) := by
      simpa only [pow_two] using hv.mul hv
    have hsq : Int.ModEq N (u (k + j * b) ^ 2) (u k ^ 2) :=
      hvsq.trans hw
    rcases hs with rfl | rfl
    · exact hsq
    · have hfour (z : ℤ) : z ^ 2 * z ^ 2 = z ^ 4 := by ring
      simpa only [hfour] using hsq.mul hsq
  rw [hgroup, Finset.mul_sum]
  apply L4_aux2
  intro k hk
  have hh := L4_aux2 (J k) N (fun j => u (k + j * b) ^ s) (fun _ => u k ^ s)
    (fun j _ => hpoint k j ((hK k).mp hk).2)
  have hcard : (J k).card = d.totient := L4_aux1 b d k hd hdb
  simpa only [Finset.sum_const, nsmul_eq_mul, hcard] using hh

open scoped BigOperators

theorem L5_aux1 {α : Type*} (T : Finset α) (f g : α → ℤ) (n : ℤ)
    (h : ∀ k ∈ T, Int.ModEq n (f k) (g k)) :
    Int.ModEq n (∑ k ∈ T, f k) (∑ k ∈ T, g k) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Int.ModEq.refl _
  | @insert k T hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem L5_aux2 {n x y z : ℤ} (hy : Int.ModEq n (x * y) 1)
    (hz : Int.ModEq n (x * z) 1) : Int.ModEq n y z := by
  calc
    y ≡ 1 * y [ZMOD n] := by
      simpa only [one_mul] using (Int.ModEq.refl y : Int.ModEq n y y)
    _ ≡ (x * z) * y [ZMOD n] := hz.symm.mul (Int.ModEq.refl _)
    _ ≡ (x * y) * z [ZMOD n] := by
      rw [show (x * z) * y = (x * y) * z by ring] <;> exact Int.ModEq.refl _
    _ ≡ 1 * z [ZMOD n] := hy.mul (Int.ModEq.refl _)
    _ ≡ z [ZMOD n] := by
      simpa only [one_mul] using (Int.ModEq.refl z : Int.ModEq n z z)

theorem L5_aux3 {α β : Type*} (S : Finset α) (T : Finset β) (f : α → β → ℤ) :
    (∑ p ∈ S.product T, f p.1 p.2) = ∑ i ∈ S, ∑ j ∈ T, f i j := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have he : (∅ : Finset α).product T = ∅ := by
      ext p
      simp [Finset.mem_product]
    simp only [he, Finset.sum_empty]
  | @insert i S hi ih =>
    have hsplit : (insert i S).product T =
        (({i} : Finset α).product T) ∪ S.product T := by
      apply Finset.ext
      rintro ⟨x, y⟩
      constructor
      · intro hp
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
        rcases Finset.mem_insert.mp hx with he | hs
        · exact Finset.mem_union.mpr
            (Or.inl (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr he, hy⟩))
        · exact Finset.mem_union.mpr
            (Or.inr (Finset.mem_product.mpr ⟨hs, hy⟩))
      · intro hp
        rcases Finset.mem_union.mp hp with hp | hp
        · obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
          exact Finset.mem_product.mpr
            ⟨Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hx)), hy⟩
        · obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
          exact Finset.mem_product.mpr ⟨Finset.mem_insert_of_mem hx, hy⟩
    have hd : Disjoint (({i} : Finset α).product T) (S.product T) := by
      refine Finset.disjoint_left.mpr ?_
      intro p hp hq
      have he : p.1 = i := Finset.mem_singleton.mp (Finset.mem_product.mp hp).1
      have hs := (Finset.mem_product.mp hq).1
      rw [he] at hs
      exact hi hs
    have hrow : (∑ p ∈ ({i} : Finset α).product T, f p.1 p.2) =
        ∑ j ∈ T, f i j := by
      symm
      refine Finset.sum_bij (fun j _ => (i, j)) ?_ ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr rfl, hj⟩
      · intro j hj k hk he
        exact congrArg Prod.snd he
      · intro p hp
        obtain ⟨hpi, hpT⟩ := Finset.mem_product.mp hp
        have he : p.1 = i := Finset.mem_singleton.mp hpi
        exact ⟨p.2, hpT, Prod.ext he.symm rfl⟩
      · intro j hj
        rfl
    rw [hsplit, Finset.sum_union hd, hrow, ih, Finset.sum_insert hi]

theorem L5 : ∀ (a : ℕ) (u : ℕ → ℤ), 1 ≤ a →
    (∀ k : ℕ, ¬ 5 ∣ k → Int.ModEq ((5 : ℤ) ^ (a + 1)) ((k : ℤ) * u k) 1) →
    Int.ModEq ((5 : ℤ) ^ (a + 1))
      (∑ k ∈ (Finset.Icc 1 (5 ^ a)).filter (fun k => ¬ 5 ∣ k), u k ^ 2)
      (20 * (5 : ℤ) ^ (a - 1)) := by
  intro a
  induction a with
  | zero =>
    intro u ha
    omega
  | succ a ih =>
    intro u ha hu
    by_cases ha0 : a = 0
    · subst a
      change Int.ModEq 25
        (∑ k ∈ (Finset.Icc 1 5).filter (fun k : ℕ => ¬ 5 ∣ k), u k ^ 2) 20
      have hinv (k : ℕ) (v : ℤ) (hk : ¬ 5 ∣ k)
          (hv : Int.ModEq 25 ((k : ℤ) * v) 1) :
          Int.ModEq 25 (u k ^ 2) (v ^ 2) :=
        (L5_aux2 (hu k hk) hv).pow 2
      have h1 := hinv 1 1 (by decide) (by norm_num [Int.ModEq])
      have h2 := hinv 2 13 (by decide) (by norm_num [Int.ModEq])
      have h3 := hinv 3 17 (by decide) (by norm_num [Int.ModEq])
      have h4 := hinv 4 19 (by decide) (by norm_num [Int.ModEq])
      have ht : (Finset.Icc 1 5).filter (fun k : ℕ => ¬ 5 ∣ k) =
          ({1, 2, 3, 4} : Finset ℕ) := by decide
      rw [ht, Finset.sum_insert (by decide : 1 ∉ ({2, 3, 4} : Finset ℕ)),
        Finset.sum_insert (by decide : 2 ∉ ({3, 4} : Finset ℕ)),
        Finset.sum_insert (by decide : 3 ∉ ({4} : Finset ℕ)),
        Finset.sum_singleton]
      exact (h1.add (h2.add (h3.add h4))).trans (by norm_num [Int.ModEq])
    · have ha1 : 1 ≤ a := by omega
      let b : ℕ := 5 ^ a
      let B : ℤ := (b : ℤ)
      let N : ℤ := (5 : ℤ) ^ (a + 2)
      let T := (Finset.Icc 1 b).filter (fun k => ¬ 5 ∣ k)
      let U := (Finset.Icc 1 (5 ^ (a + 1))).filter (fun k : ℕ => ¬ 5 ∣ k)
      change Int.ModEq N (∑ k ∈ U, u k ^ 2) (20 * (5 : ℤ) ^ (a + 1 - 1))
      have hb : 0 < b := pow_pos (by decide : 0 < (5 : ℕ)) _
      have hb5 : 5 ∣ b := dvd_pow_self 5 (by omega : a ≠ 0)
      have hB : B = (5 : ℤ) ^ a := by simp [B, b, Nat.cast_pow]
      have hB5 : (5 : ℤ) ∣ B := by
        rw [hB]
        exact dvd_pow_self 5 (by omega : a ≠ 0)
      have hbnext : (5 : ℕ) ^ (a + 1) = b * 5 := pow_succ _ _
      have hN : N = B * 25 := by
        change (5 : ℤ) ^ (a + 2) = B * 25
        rw [hB, pow_add] <;> norm_num
      have hN' : N = 5 * (5 : ℤ) ^ (a + 1) := by
        change (5 : ℤ) ^ ((a + 1) + 1) = _
        rw [pow_succ, mul_comm]
      have hcastN : (((5 : ℕ) ^ (a + 2) : ℕ) : ℤ) = N := by
        simp [N, Nat.cast_pow]
      have hweak {m n x y : ℤ} (hmn : m ∣ n) (h : Int.ModEq n x y) :
          Int.ModEq m x y :=
        Int.modEq_iff_dvd.mpr (dvd_trans hmn (Int.modEq_iff_dvd.mp h))
      have ht (k : ℕ) (hk : k ∈ T) : 1 ≤ k ∧ k < b ∧ ¬ 5 ∣ k := by
        obtain ⟨hkI, hk5⟩ := Finset.mem_filter.mp hk
        obtain ⟨hk1, hkb⟩ := Finset.mem_Icc.mp hkI
        refine ⟨hk1, lt_of_le_of_ne hkb ?_, hk5⟩
        intro he
        exact hk5 (he.symm ▸ hb5)
      have hshift (k j : ℕ) : (¬ 5 ∣ k + j * b) ↔ ¬ 5 ∣ k := by
        have hj : 5 ∣ j * b := dvd_mul_of_dvd_right hb5 j
        constructor
        · intro h hk
          exact h (dvd_add hk hj)
        · intro h hkj
          apply h
          simpa using (Nat.dvd_sub hkj hj)
      have hmod (k j : ℕ) (hk : k < b) : (k + j * b) % b = k := by
        have hj : (j * b) % b = 0 :=
          Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (dvd_refl b) j)
        rw [Nat.add_mod, hj, Nat.mod_eq_of_lt hk, Nat.add_zero, Nat.mod_eq_of_lt hk]
      have hsplit :
          (∑ x ∈ U, u x ^ 2) =
            ∑ k ∈ T, ∑ j ∈ Finset.range 5, u (k + j * b) ^ 2 := by
        symm
        calc
          (∑ k ∈ T, ∑ j ∈ Finset.range 5, u (k + j * b) ^ 2) =
              ∑ x ∈ T.product (Finset.range 5), u (x.1 + x.2 * b) ^ 2 :=
            (L5_aux3 T (Finset.range 5) (fun k j => u (k + j * b) ^ 2)).symm
          _ = ∑ x ∈ U, u x ^ 2 := by
            refine Finset.sum_bij (fun x _ => x.1 + x.2 * b) ?_ ?_ ?_ ?_
            · intro x hx
              obtain ⟨hk, hj⟩ := Finset.mem_product.mp hx
              obtain ⟨hk1, hkb, hk5⟩ := ht x.1 hk
              have hj5 := Finset.mem_range.mp hj
              have hle : (x.2 + 1) * b ≤ 5 * b :=
                Nat.mul_le_mul_right b (by omega)
              rw [Nat.add_mul, one_mul, Nat.mul_comm 5 b] at hle
              refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩,
                (hshift x.1 x.2).mpr hk5⟩
              rw [hbnext]
              omega
            · intro x hx y hy he
              have hx' := (ht x.1 (Finset.mem_product.mp hx).1).2.1
              have hy' := (ht y.1 (Finset.mem_product.mp hy).1).2.1
              have hk : x.1 = y.1 := by
                have hh := congrArg (fun n : ℕ => n % b) he
                simpa only [hmod x.1 x.2 hx', hmod y.1 y.2 hy'] using hh
              have hj : x.2 * b = y.2 * b := by omega
              exact Prod.ext hk (mul_right_cancel₀ (ne_of_gt hb) hj)
            · intro x hx
              obtain ⟨hxI, hx5⟩ := Finset.mem_filter.mp hx
              have hxb := (Finset.mem_Icc.mp hxI).2
              rw [hbnext] at hxb
              have hxlt : x < b * 5 := by
                refine lt_of_le_of_ne hxb ?_
                intro he
                exact hx5 (he.symm ▸ dvd_mul_of_dvd_left hb5 5)
              have he : x % b + (x / b) * b = x := by
                simpa only [Nat.mul_comm (x / b) b] using Nat.mod_add_div x b
              have hr5 : ¬ 5 ∣ x % b := (hshift (x % b) (x / b)).mp (by rwa [he])
              have hr0 : 1 ≤ x % b := by
                by_contra h
                have hz : x % b = 0 := by omega
                exact hr5 (by rw [hz]; exact dvd_zero _)
              have hrb := Nat.mod_lt x hb
              have hq : x / b < 5 :=
                (Nat.div_lt_iff_lt_mul hb).mpr (by simpa only [Nat.mul_comm 5 b] using hxlt)
              exact ⟨(x % b, x / b), Finset.mem_product.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr0, hrb.le⟩, hr5⟩,
                  Finset.mem_range.mpr hq⟩, he⟩
            · intro x hx
              rfl
      have hu5 (k : ℕ) (hk : ¬ 5 ∣ k) : Int.ModEq 5 ((k : ℤ) * u k) 1 := by
        have hd : (5 : ℤ) ∣ N := by
          rw [hN']
          exact ⟨(5 : ℤ) ^ (a + 1), rfl⟩
        exact hweak hd (hu k hk)
      have href (k : ℕ) (hk : k ∈ T) : b - k ∈ T := by
        obtain ⟨hk1, hkb, hk5⟩ := ht k hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        intro hd
        have hh := Nat.dvd_sub hb5 hd
        rw [show b - (b - k) = k by omega] at hh
        exact hk5 hh
      have hcubic : (5 : ℤ) ∣ ∑ k ∈ T, u k ^ 3 := by
        have hpair (k : ℕ) (hk : k ∈ T) : Int.ModEq 5 (u (b - k)) (-u k) := by
          have hkb := (ht k hk).2.1
          have hk5 := (ht k hk).2.2
          have hr : Int.ModEq 5 ((b - k : ℕ) : ℤ) (-(k : ℤ)) := by
            rw [Nat.cast_sub hkb.le]
            simpa only [zero_sub, B] using
              (Int.modEq_zero_iff_dvd.mpr hB5).sub (Int.ModEq.refl (k : ℤ))
          apply L5_aux2 (hu5 (b - k) (ht _ (href k hk)).2.2)
          exact (hr.mul (Int.ModEq.refl (-u k))).trans
            (by simpa only [neg_mul_neg] using hu5 k hk5)
        have hperm : (∑ k ∈ T, u (b - k) ^ 3) = ∑ k ∈ T, u k ^ 3 := by
          refine Finset.sum_bij (fun k _ => b - k) ?_ ?_ ?_ ?_
          · exact href
          · intro i hi j hj he
            have hi' := (ht i hi).2.1
            have hj' := (ht j hj).2.1
            omega
          · intro k hk
            have hkb := (ht k hk).2.1
            exact ⟨b - k, href k hk, by omega⟩
          · intro k hk
            rfl
        have hneg : (∑ k ∈ T, (-u k) ^ 3) = -(∑ k ∈ T, u k ^ 3) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl (fun k _ => by ring)
        have hh := L5_aux1 T (fun k => u (b - k) ^ 3) (fun k => (-u k) ^ 3)
          5 (fun k hk => (hpair k hk).pow 3)
        rw [hperm, hneg, Int.modEq_iff_dvd] at hh
        obtain ⟨z, hz⟩ := hh
        exact ⟨(∑ k ∈ T, u k ^ 3) + 2 * z, by linarith only [hz]⟩
      have hcube : N ∣ B ^ 3 := by
        rw [hB, ← pow_mul]
        exact pow_dvd_pow (5 : ℤ) (by omega)
      let F (k j : ℕ) : ℤ :=
        u k ^ 2 - 2 * (j : ℤ) * B * u k ^ 3 + 3 * (j : ℤ) ^ 2 * B ^ 2 * u k ^ 4
      have hpoint (k j : ℕ) (hk : k ∈ T) :
          Int.ModEq N (u (k + j * b) ^ 2) (F k j) := by
        have hk5 := (ht k hk).2.2
        have hinv := hu (k + j * b) ((hshift k j).mpr hk5)
        have hh := L2 (5 ^ (a + 2)) b k j (u k) (u (k + j * b))
          (by simpa only [hcastN] using hu k hk5)
          (by simpa only [hcastN, Nat.cast_add, Nat.cast_mul] using hinv)
          (by simpa only [hcastN, B] using hcube)
        rw [hcastN] at hh
        apply (hh.pow 2).trans
        rw [Int.modEq_iff_dvd]
        apply dvd_trans hcube
        refine ⟨2 * (j : ℤ) ^ 3 * u k ^ 5 - (j : ℤ) ^ 4 * B * u k ^ 6, ?_⟩
        dsimp only [F, B]
        ring
      have hlift := L5_aux1 T
        (fun k => ∑ j ∈ Finset.range 5, u (k + j * b) ^ 2)
        (fun k => ∑ j ∈ Finset.range 5, F k j) N
        (fun k hk => L5_aux1 (Finset.range 5) _ _ N (fun j _ => hpoint k j hk))
      have hj1 : (∑ j ∈ Finset.range 5, (j : ℤ)) = 10 := by decide
      have hj2 : (∑ j ∈ Finset.range 5, (j : ℤ) ^ 2) = 30 := by decide
      have hF (k : ℕ) : (∑ j ∈ Finset.range 5, F k j) =
          5 * u k ^ 2 - 20 * B * u k ^ 3 + 90 * B ^ 2 * u k ^ 4 := by
        have he (j : ℕ) : F k j =
            u k ^ 2 - (j : ℤ) * (2 * B * u k ^ 3) +
              (j : ℤ) ^ 2 * (3 * B ^ 2 * u k ^ 4) := by
          dsimp only [F]
          ring
        simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, hj1, hj2, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, Nat.cast_ofNat] <;> ring
      have hlin : N ∣ 20 * B * (∑ k ∈ T, u k ^ 3) := by
        obtain ⟨z, hz⟩ := hcubic
        refine ⟨4 * z, ?_⟩
        rw [hN, hz]
        ring
      have hquad : N ∣ 90 * B ^ 2 * (∑ k ∈ T, u k ^ 4) := by
        have hp : N ∣ (5 : ℤ) ^ (a * 2 + 1) := pow_dvd_pow _ (by omega)
        have he : (5 : ℤ) ^ (a * 2 + 1) = B ^ 2 * 5 := by
          rw [pow_succ (5 : ℤ) (a * 2), pow_mul (5 : ℤ) a 2, hB]
        apply dvd_trans hp
        refine ⟨18 * (∑ k ∈ T, u k ^ 4), ?_⟩
        rw [he]
        ring
      have hdrop : Int.ModEq N (∑ k ∈ T, ∑ j ∈ Finset.range 5, F k j)
          (5 * ∑ k ∈ T, u k ^ 2) := by
        have hsum : (∑ k ∈ T, ∑ j ∈ Finset.range 5, F k j) =
            5 * (∑ k ∈ T, u k ^ 2) -
              20 * B * (∑ k ∈ T, u k ^ 3) +
              90 * B ^ 2 * (∑ k ∈ T, u k ^ 4) := by
          simp only [hF, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
        rw [Int.modEq_iff_dvd, hsum]
        obtain ⟨l, hl⟩ := hlin
        obtain ⟨q, hq⟩ := hquad
        refine ⟨l - q, ?_⟩
        rw [hl, hq]
        ring
      have hm : (5 : ℤ) ^ (a + 1) ∣ N := pow_dvd_pow _ (by omega)
      have hi := ih u ha1 (fun k hk => hweak hm (hu k hk))
      change Int.ModEq ((5 : ℤ) ^ (a + 1)) (∑ k ∈ T, u k ^ 2)
        (20 * (5 : ℤ) ^ (a - 1)) at hi
      have hlast : Int.ModEq N (5 * ∑ k ∈ T, u k ^ 2)
          (20 * (5 : ℤ) ^ (a + 1 - 1)) := by
        rw [Int.modEq_iff_dvd] at hi ⊢
        obtain ⟨z, hz⟩ := hi
        have hp : (5 : ℤ) ^ a = (5 : ℤ) ^ (a - 1) * 5 := by
          calc
            (5 : ℤ) ^ a = (5 : ℤ) ^ ((a - 1) + 1) :=
              congrArg (fun e : ℕ => (5 : ℤ) ^ e) (by omega)
            _ = _ := pow_succ _ _
        refine ⟨z, ?_⟩
        rw [hN', show a + 1 - 1 = a by omega, hp]
        calc
          20 * ((5 : ℤ) ^ (a - 1) * 5) - 5 * (∑ k ∈ T, u k ^ 2) =
              5 * (20 * (5 : ℤ) ^ (a - 1) - ∑ k ∈ T, u k ^ 2) := by ring
          _ = (5 * (5 : ℤ) ^ (a + 1)) * z := by rw [hz]; ring
      rw [hsplit]
      exact hlift.trans (hdrop.trans hlast)

theorem L6_aux1 (b j k : ℕ) (hb : 5 ∣ b) :
    5 ∣ k + j * b ↔ 5 ∣ k := by
  have hj : 5 ∣ j * b := dvd_mul_of_dvd_right hb j
  constructor
  · intro h
    simpa using Nat.dvd_sub h hj
  · intro h
    exact dvd_add h hj

theorem L6_aux2 {G : Type*} [AddCommMonoid G] (b d : ℕ)
    (hbpos : 0 < b) (hb5 : 5 ∣ b) (f : ℕ → G) :
    (∑ k ∈ (Finset.Icc 1 (b * d)).filter (fun k => ¬ 5 ∣ k), f k) =
      ∑ j ∈ Finset.range d,
        ∑ k ∈ (Finset.Icc 1 b).filter (fun k => ¬ 5 ∣ k), f (k + j * b) := by
  let T := (Finset.Icc 1 b).filter (fun k => ¬ 5 ∣ k)
  let U := (Finset.Icc 1 (b * d)).filter (fun k => ¬ 5 ∣ k)
  have hmem (k : ℕ) (hk : k ∈ T) : 1 ≤ k ∧ k ≤ b ∧ ¬ 5 ∣ k := by
    obtain ⟨hi, h5⟩ := Finset.mem_filter.mp hk
    exact ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2, h5⟩
  have hbij :
      (∑ x ∈ (Finset.range d).product T, f (x.2 + x.1 * b)) =
        ∑ k ∈ U, f k := by
    refine Finset.sum_bij (fun x _ => x.2 + x.1 * b) ?_ ?_ ?_ ?_
    · rintro ⟨j, k⟩ hx
      obtain ⟨hj, hk⟩ := Finset.mem_product.mp hx
      obtain ⟨hk1, hk2, hk5⟩ := hmem k hk
      have hj' := Finset.mem_range.mp hj
      have hle := Nat.mul_le_mul_right b (show j + 1 ≤ d by omega)
      rw [Nat.add_mul, one_mul, Nat.mul_comm d b] at hle
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
          fun h => hk5 ((L6_aux1 b j k hb5).mp h)⟩
    · rintro ⟨j, k⟩ hx ⟨l, r⟩ hy heq
      change k + j * b = r + l * b at heq
      obtain ⟨hk1, hk2, _⟩ := hmem k (Finset.mem_product.mp hx).2
      obtain ⟨hr1, hr2, _⟩ := hmem r (Finset.mem_product.mp hy).2
      have hstep (x y : ℕ) (h : x < y) : x * b + b ≤ y * b := by
        simpa only [Nat.add_mul, one_mul] using
          Nat.mul_le_mul_right b (show x + 1 ≤ y by omega)
      have hjl : j = l := by
        rcases lt_trichotomy j l with h | h | h
        · have hh := hstep j l h
          omega
        · exact h
        · have hh := hstep l j h
          omega
      have hkr : k = r := by
        rw [hjl] at heq
        omega
      exact Prod.ext hjl hkr
    · intro k hk
      obtain ⟨hi, hk5⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hi
      let j := (k - 1) / b
      let r := (k - 1) % b + 1
      have hr1 : 1 ≤ r := by dsimp [r]; omega
      have hr2 : r ≤ b := by
        have hh := Nat.mod_lt (k - 1) hbpos
        dsimp [r]
        omega
      have hkr : r + j * b = k := by
        have hh : (k - 1) % b + j * b = k - 1 := by
          dsimp [j]
          rw [Nat.mul_comm ((k - 1) / b) b]
          exact Nat.mod_add_div (k - 1) b
        dsimp [r]
        omega
      have hj : j < d := by
        by_contra! hh
        have hle := Nat.mul_le_mul_right b hh
        rw [Nat.mul_comm d b] at hle
        omega
      have hr5 : ¬ 5 ∣ r := by
        intro h
        apply hk5
        rw [← hkr]
        exact (L6_aux1 b j r hb5).mpr h
      exact ⟨(j, r), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hj,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, hr2⟩, hr5⟩⟩, hkr⟩
    · intros
      rfl
  change (∑ k ∈ U, f k) = ∑ j ∈ Finset.range d, ∑ k ∈ T, f (k + j * b)
  refine hbij.symm.trans ?_
  first
  | exact Finset.sum_product (Finset.range d) T
      (fun x : ℕ × ℕ => f (x.2 + x.1 * b))
  | exact Finset.sum_product ..
  | rw [Finset.sum_product]

theorem L6 : ∀ (a d : ℕ) (u : ℕ → ℤ), 1 ≤ a → 0 < d →
    (∀ k : ℕ, ¬ 5 ∣ k → Int.ModEq ((5 : ℤ) ^ (2 * a + 1)) ((k : ℤ) * u k) 1) →
    Int.ModEq ((5 : ℤ) ^ (2 * a + 1))
      (∑ k ∈ (Finset.Icc 1 (5 ^ a * d)).filter (fun k => ¬ 5 ∣ k), u k)
      (-2 * (5 : ℤ) ^ (2 * a) * (d : ℤ) ^ 2) := by
  intro a d u ha _hd hu
  classical
  let b : ℕ := 5 ^ a
  let n : ℕ := 5 ^ (2 * a + 1)
  let R := ZMod n
  let F : ℤ →+* R := Int.castRingHom R
  let T := (Finset.Icc 1 b).filter (fun k => ¬ 5 ∣ k)
  let B : R := (b : R)
  let f : ℕ → R := fun k => F (u k)
  let A : ℕ → R := fun s => ∑ k ∈ T, f k ^ s
  have hbpos : 0 < b := by dsimp [b]; positivity
  have hb5 : 5 ∣ b := dvd_pow_self 5 (by omega)
  have hbZ : (b : ℤ) = (5 : ℤ) ^ a := by simp [b]
  have hn : (n : ℤ) = (5 : ℤ) ^ (2 * a + 1) := by simp [n]
  have hcast (x y : ℤ) : F x = F y ↔ Int.ModEq (n : ℤ) x y := by
    change ((x : ZMod n) = (y : ZMod n)) ↔ _
    first
    | exact ZMod.intCast_eq_intCast_iff _ _ _
    | exact ZMod.intCast_eq_intCast_iff
    | exact?
  have hdvd0 (x : ℤ) (hx : (n : ℤ) ∣ x) : F x = 0 := by
    have hh : Int.ModEq (n : ℤ) x 0 := by
      apply Int.modEq_iff_dvd.mpr
      simpa only [zero_sub] using dvd_neg.mpr hx
    simpa only [map_zero] using (hcast x 0).mpr hh
  have hn0 : F (n : ℤ) = 0 := hdvd0 (n : ℤ) (dvd_refl _)
  have hb3 : (n : ℤ) ∣ (b : ℤ) ^ 3 := by
    rw [hn, hbZ, ← pow_mul]
    exact pow_dvd_pow _ (by omega)
  have hB3 : B ^ 3 = 0 := by
    simpa only [map_pow, map_natCast, B] using hdvd0 ((b : ℤ) ^ 3) hb3
  have hodd (m : ℕ) : ∃ c : ℤ, 2 * c + (5 : ℤ) ^ m = 1 := by
    induction m with
    | zero => exact ⟨0, by norm_num⟩
    | succ m ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨5 * c - 2, ?_⟩
      rw [pow_succ]
      linear_combination 5 * hc
  obtain ⟨c, hc⟩ := hodd (2 * a + 1)
  have htwo : (2 : R) * F c = 1 := by
    rw [← hn] at hc
    have hh : F (2 * c + (n : ℤ)) = F 1 := congrArg (fun z : ℤ => F z) hc
    simpa only [map_add, map_mul, map_ofNat, map_one, hn0, add_zero] using hh
  have cancelTwo (x : R) (hx : 2 * x = 0) : x = 0 := by
    linear_combination (F c) * hx - x * htwo
  have hmem (k : ℕ) (hk : k ∈ T) : 1 ≤ k ∧ k ≤ b ∧ ¬ 5 ∣ k := by
    obtain ⟨hi, h5⟩ := Finset.mem_filter.mp hk
    exact ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2, h5⟩
  have href (k : ℕ) (hk : k ∈ T) : b - k ∈ T := by
    obtain ⟨hk1, hk2, hk5⟩ := hmem k hk
    have hkb : k ≠ b := fun h => hk5 (h.symm ▸ hb5)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    intro h
    have hh := Nat.dvd_sub hb5 h
    rw [show b - (b - k) = k by omega] at hh
    exact hk5 hh
  have hrefsum (g : ℕ → R) :
      (∑ k ∈ T, g (b - k)) = ∑ k ∈ T, g k := by
    refine Finset.sum_bij (fun k _ => b - k) href ?_ ?_ ?_
    · intro k hk l hl hkl
      have hk' := (hmem k hk).2.1
      have hl' := (hmem l hl).2.1
      omega
    · intro k hk
      have hk' := (hmem k hk).2.1
      exact ⟨b - k, href k hk, by omega⟩
    · intros
      rfl
  have hinv (k : ℕ) (hk : k ∈ T) : (k : R) * f k = 1 := by
    have hh := hu k (hmem k hk).2.2
    rw [← hn] at hh
    simpa only [map_mul, map_natCast, map_one, f] using (hcast _ _).mpr hh
  have hpair (k : ℕ) (hk : k ∈ T) :
      f k + f (b - k) = B * f k * f (b - k) := by
    have h1 := hinv k hk
    have h2 := hinv (b - k) (href k hk)
    have hk' := (hmem k hk).2.1
    have hadd : (k : R) + ((b - k : ℕ) : R) = B := by
      have hh : k + (b - k) = b := by omega
      simpa only [Nat.cast_add, B] using congrArg (fun z : ℕ => (z : R)) hh
    linear_combination
      - f (b - k) * h1 - f k * h2 + f k * f (b - k) * hadd
  have hpair2 (k : ℕ) (hk : k ∈ T) :
      2 * (f k + f (b - k)) + B * (f k ^ 2 + f (b - k) ^ 2) = 0 := by
    linear_combination
      (2 + B * (f k + f (b - k) + B * f k * f (b - k))) * (hpair k hk) +
      (f k ^ 2 * f (b - k) ^ 2) * hB3
  have hpair3 (k : ℕ) (hk : k ∈ T) :
      B ^ 2 * (f k ^ 3 + f (b - k) ^ 3) = 0 := by
    linear_combination
      (B ^ 2 * (f k ^ 2 - f k * f (b - k) + f (b - k) ^ 2)) * (hpair k hk) +
      (f k * f (b - k) * (f k ^ 2 - f k * f (b - k) + f (b - k) ^ 2)) * hB3
  have hrel : 2 * A 1 + B * A 2 = 0 := by
    have hh :
        (∑ k ∈ T, (2 * (f k + f (b - k)) + B * (f k ^ 2 + f (b - k) ^ 2))) =
          ∑ _k ∈ T, (0 : R) := Finset.sum_congr rfl hpair2
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hrefsum f,
      hrefsum (fun k => f k ^ 2), Finset.sum_const_zero] at hh
    apply cancelTwo
    dsimp [A]
    simp only [pow_one]
    linear_combination hh
  have hA3 : B ^ 2 * A 3 = 0 := by
    have hh : (∑ k ∈ T, B ^ 2 * (f k ^ 3 + f (b - k) ^ 3)) =
        ∑ _k ∈ T, (0 : R) := Finset.sum_congr rfl hpair3
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
      hrefsum (fun k => f k ^ 3), Finset.sum_const_zero] at hh
    apply cancelTwo
    dsimp [A]
    linear_combination hh
  have h5 : Int.ModEq ((5 : ℤ) ^ (a + 1))
      (∑ k ∈ T, u k ^ 2) (20 * (5 : ℤ) ^ (a - 1)) := by
    apply L5 a u ha
    intro k hk
    apply Int.modEq_iff_dvd.mpr
    exact dvd_trans (pow_dvd_pow _ (show a + 1 ≤ 2 * a + 1 by omega))
      (Int.modEq_iff_dvd.mp (hu k hk))
  have hprod : (b : ℤ) * (5 : ℤ) ^ (a + 1) = (n : ℤ) := by
    rw [hbZ, hn, ← pow_add, show a + (a + 1) = 2 * a + 1 by omega]
  have hconst : (b : ℤ) * (20 * (5 : ℤ) ^ (a - 1)) = 4 * (5 : ℤ) ^ (2 * a) := by
    calc
      _ = 4 * ((b : ℤ) * ((5 : ℤ) ^ (a - 1) * 5)) := by ring
      _ = _ := by
        rw [← pow_succ, show a - 1 + 1 = a by omega, hbZ, ← pow_add,
          show a + a = 2 * a by omega]
  have hq : Int.ModEq (n : ℤ)
      ((b : ℤ) * ∑ k ∈ T, u k ^ 2) (4 * (5 : ℤ) ^ (2 * a)) := by
    apply Int.modEq_iff_dvd.mpr
    obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp h5
    refine ⟨z, ?_⟩
    rw [← hconst, ← hprod]
    linear_combination (b : ℤ) * hz
  have hA2 : B * A 2 = 4 * (5 : R) ^ (2 * a) := by
    simpa only [map_mul, map_sum, map_pow, map_natCast, map_ofNat, B, A, f]
      using (hcast _ _).mpr hq
  have hA1 : A 1 = -2 * (5 : R) ^ (2 * a) := by
    apply sub_eq_zero.mp
    apply cancelTwo
    linear_combination hrel - hA2
  have hshift (j k : ℕ) (hk : k ∈ T) :
      f (k + j * b) =
        f k - (j : R) * B * f k ^ 2 + (j : R) ^ 2 * B ^ 2 * f k ^ 3 := by
    have hk5 := (hmem k hk).2.2
    have h1 := hu k hk5
    have h2 := hu (k + j * b) (fun h => hk5 ((L6_aux1 b j k hb5).mp h))
    rw [← hn] at h1 h2
    have h2' : Int.ModEq (n : ℤ)
        (((k : ℤ) + (j : ℤ) * (b : ℤ)) * u (k + j * b)) 1 := by
      push_cast at h2
      exact h2
    simpa only [map_add, map_sub, map_mul, map_pow, map_natCast, f, B] using
      (hcast _ _).mpr (L2 n b k j (u k) (u (k + j * b)) h1 h2' hb3)
  have hsingle (j : ℕ) :
      (∑ k ∈ T, f (k + j * b)) = A 1 + (j : R) * (2 * A 1) := by
    calc
      _ = A 1 - ((j : R) * B) * A 2 + ((j : R) ^ 2 * B ^ 2) * A 3 := by
        have hh : (∑ k ∈ T, f (k + j * b)) =
            ∑ k ∈ T,
              (f k - (j : R) * B * f k ^ 2 + (j : R) ^ 2 * B ^ 2 * f k ^ 3) :=
          Finset.sum_congr rfl (hshift j)
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hh
        simpa only [A, pow_one] using hh
      _ = _ := by
        linear_combination -(j : R) * hrel + (j : R) ^ 2 * hA3
  have htotal (m : ℕ) :
      (∑ j ∈ Finset.range m, (A 1 + (j : R) * (2 * A 1))) =
        (m : R) ^ 2 * A 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      ring
  rw [← hn]
  apply (hcast _ _).mp
  simp only [map_sum, map_mul, map_neg, map_pow, map_ofNat, map_natCast]
  change (∑ k ∈ (Finset.Icc 1 (b * d)).filter (fun k => ¬ 5 ∣ k), f k) =
    -2 * (5 : R) ^ (2 * a) * (d : R) ^ 2
  rw [L6_aux2 b d hbpos hb5 f]
  change (∑ j ∈ Finset.range d, ∑ k ∈ T, f (k + j * b)) = _
  simp only [hsingle]
  rw [htotal, hA1]
  ring

theorem L7_aux1 (M : ℤ) (T : Finset ℕ) (f g : ℕ → ℤ)
    (h : ∀ k ∈ T, Int.ModEq M (f k) (g k)) :
    Int.ModEq M (∑ k ∈ T, f k) (∑ k ∈ T, g k) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [Int.ModEq]
  | @insert k T hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk]
      exact (h k (by simp)).add (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem L7_aux2 {q d : ℕ} (hq : Nat.Prime q) (hd : 0 < d) (hqd : q ∣ d) :
    q - 1 ∣ d.totient := by
  have hdecomp : ∀ n : ℕ, 0 < n → ∃ b e : ℕ, n = q ^ e * b ∧ ¬ q ∣ b := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro hn
        by_cases hnq : q ∣ n
        · obtain ⟨m, hm⟩ := hnq
          have hm0 : 0 < m := by
            by_contra! h
            have : m = 0 := by omega
            simp [hm, this] at hn
          have hmn : m < n := by
            rw [hm]
            simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt hm0
          obtain ⟨b, e, hmb, hb⟩ := ih m hmn hm0
          refine ⟨b, e + 1, ?_, hb⟩
          calc
            n = q * m := hm
            _ = q * (q ^ e * b) := by rw [← hmb]
            _ = q ^ (e + 1) * b := by rw [pow_succ]; ac_rfl
        · exact ⟨n, 0, by simp, hnq⟩
  obtain ⟨b, e, he, hb⟩ := hdecomp d hd
  cases e with
  | zero =>
      have hdb : d = b := by simpa using he
      exact (hb (hdb ▸ hqd)).elim
  | succ e =>
      have hc : Nat.Coprime (q ^ (e + 1)) b :=
        (hq.coprime_iff_not_dvd.mpr hb).pow_left _
      have ht : (q ^ (e + 1)).totient = q ^ e * (q - 1) := by
        first
        | exact Nat.totient_prime_pow_succ hq e
        | exact Nat.totient_prime_pow_succ e hq
        | exact?
      rw [he, Nat.totient_mul hc, ht]
      exact ⟨q ^ e * b.totient, by ac_rfl⟩

theorem L7 : ∀ (a d : ℕ) (u : ℕ → ℤ), 1 ≤ a → 0 < d → ¬ 5 ∣ d →
  (∀ k : ℕ, ¬ 5 ∣ k → Int.ModEq ((5 : ℤ) ^ (2 * a + 1)) ((k : ℤ) * u k) 1) →
  (5 : ℤ) ^ (2 * a + 1) ∣
    (∑ k ∈ (Finset.Icc 1 (5 ^ a * d)).filter (fun k => Nat.Coprime k (5 ^ a * d)), u k) →
  5 ∣ d.totient := by
  -- Compute the closed ZMod facts before introducing a local field instance.
  have hz5 : (5 : ZMod 5) = 0 := by decide
  have hcast5 : (Int.castRingHom (ZMod 5)) 5 = 0 := by decide
  have hcastNegTwo : (Int.castRingHom (ZMod 5)) (-2) ≠ 0 := by decide
  have hcastFin : ∀ r : Fin 5, (r.val : ZMod 5) = 0 → r.val = 0 := by
    decide
  have hcubeFin : ∀ x : Fin 5, (show ZMod 5 from x) ^ (3 : ℕ) = 1 →
      (show ZMod 5 from x) = 1 := by
    decide
  classical
  intro a d u ha hd hd5 hu hdiv
  have hp5 : Nat.Prime 5 := by decide
  let M : ℤ := 5 ^ (2 * a + 1)
  let C : ℤ := -2 * (5 : ℤ) ^ (2 * a)
  let F (T : Finset ℕ) (e : ℕ) : Finset ℕ :=
    (Finset.Icc 1 (5 ^ a * e)).filter (fun k => ¬ 5 ∣ k ∧ ∀ p ∈ T, ¬ p ∣ k)
  have huMul (q l : ℕ) (hq : ¬ 5 ∣ q) (hl : ¬ 5 ∣ l) :
      Int.ModEq M (u (q * l)) (u q * u l) := by
    have hql : ¬ 5 ∣ q * l := fun h => (hp5.dvd_mul.mp h).elim hq hl
    have hprod : Int.ModEq M (((q * l : ℕ) : ℤ) * (u q * u l)) 1 := by
      calc
        _ = ((q : ℤ) * u q) * ((l : ℤ) * u l) := by push_cast; ring
        _ ≡ 1 * 1 [ZMOD M] := (hu q hq).mul (hu l hl)
        _ = 1 := by ring
    calc
      u (q * l) = u (q * l) * 1 := by ring
      _ ≡ u (q * l) * (((q * l : ℕ) : ℤ) * (u q * u l)) [ZMOD M] :=
        (Int.ModEq.refl _).mul hprod.symm
      _ = (u q * u l) * (((q * l : ℕ) : ℤ) * u (q * l)) := by ring
      _ ≡ (u q * u l) * 1 [ZMOD M] := (Int.ModEq.refl _).mul (hu _ hql)
      _ = u q * u l := by ring
  have sieve (T : Finset ℕ) : ∀ e : ℕ, 0 < e → (¬ 5 ∣ e) →
      (∀ p ∈ T, Nat.Prime p ∧ p ∣ e) →
      Int.ModEq M (∑ k ∈ F T e, u k)
        (C * (e : ℤ) ^ 2 * ∏ p ∈ T, (1 - u p ^ 3)) := by
    induction T using Finset.induction_on with
    | empty =>
        intro e he _ _
        have hF : F ∅ e = (Finset.Icc 1 (5 ^ a * e)).filter (fun k => ¬ 5 ∣ k) := by
          ext k
          simp [F]
        rw [hF]
        simpa only [Finset.prod_empty, mul_one, M, C] using L6 a e u ha he hu
    | @insert q T hqT ih =>
        intro e he he5 hT
        have hq := (hT q (by simp)).1
        obtain ⟨b, rfl⟩ := (hT q (by simp)).2
        have hb : 0 < b := by
          by_contra! h
          have : b = 0 := by omega
          simp [this] at he
        have hb5 : ¬ 5 ∣ b := fun h => he5 (dvd_mul_of_dvd_right h q)
        have hq5 : ¬ 5 ∣ q := fun h => he5 (dvd_mul_of_dvd_left h b)
        have hpt (p : ℕ) (hp : p ∈ T) : Nat.Prime p ∧ p ∣ q * b :=
          hT p (Finset.mem_insert_of_mem hp)
        have hpq (p : ℕ) (hp : p ∈ T) : ¬ p ∣ q := by
          intro h
          rcases (Nat.dvd_prime hq).mp h with h1 | h2
          · exact (hpt p hp).1.ne_one h1
          · exact hqT (h2 ▸ hp)
        have hpb (p : ℕ) (hp : p ∈ T) : Nat.Prime p ∧ p ∣ b :=
          ⟨(hpt p hp).1, ((hpt p hp).1.dvd_mul.mp (hpt p hp).2).resolve_left (hpq p hp)⟩
        let A := F T (q * b)
        let B := A.filter (fun k => q ∣ k)
        let D := A.filter (fun k => ¬ q ∣ k)
        let P : ℤ := ∏ p ∈ T, (1 - u p ^ 3)
        have hD : F (insert q T) (q * b) = D := by
          ext k
          simp only [F, D, A, Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hk, hk5, hkT⟩
            exact ⟨⟨hk, hk5, fun p hp => hkT p (Or.inr hp)⟩, hkT q (Or.inl rfl)⟩
          · rintro ⟨⟨hk, hk5, hkT⟩, hkq⟩
            refine ⟨hk, hk5, ?_⟩
            intro p hp
            rcases hp with rfl | hp
            · exact hkq
            · exact hkT p hp
        have hmem (l : ℕ) : q * l ∈ B ↔ l ∈ F T b := by
          have hle : q * l ≤ 5 ^ a * (q * b) ↔ l ≤ 5 ^ a * b := by
            rw [show 5 ^ a * (q * b) = q * (5 ^ a * b) by ring]
            constructor
            · intro h
              by_contra! hn
              exact (not_lt_of_ge h) (Nat.mul_lt_mul_of_pos_left hn hq.pos)
            · exact Nat.mul_le_mul_left q
          have hlo : 1 ≤ q * l ↔ 1 ≤ l := by
            constructor
            · intro h
              by_contra! hn
              have : l = 0 := by omega
              simp [this] at h
            · intro h
              have := Nat.mul_pos hq.pos (show 0 < l by omega)
              omega
          have hnd (p : ℕ) (hp : Nat.Prime p) (hn : ¬ p ∣ q) :
              (¬ p ∣ q * l) ↔ (¬ p ∣ l) :=
            ⟨fun h hl => h (dvd_mul_of_dvd_right hl q),
              fun h hl => (hp.dvd_mul.mp hl).elim hn h⟩
          simp only [B, A, F, Finset.mem_filter, Finset.mem_Icc, hle, hlo, hnd 5 hp5 hq5]
          constructor
          · rintro ⟨⟨hl, hl5, hlT⟩, _⟩
            exact ⟨hl, hl5, fun p hp => (hnd p (hpt p hp).1 (hpq p hp)).mp (hlT p hp)⟩
          · rintro ⟨hl, hl5, hlT⟩
            exact ⟨⟨hl, hl5, fun p hp => (hnd p (hpt p hp).1 (hpq p hp)).mpr (hlT p hp)⟩,
              ⟨l, rfl⟩⟩
        have hreindex : (∑ l ∈ F T b, u (q * l)) = ∑ k ∈ B, u k := by
          refine Finset.sum_bij (fun l _ => q * l) ?_ ?_ ?_ ?_
          · intro l hl
            exact (hmem l).mpr hl
          · intro l _ r _ h
            exact mul_left_cancel₀ hq.ne_zero h
          · intro k hk
            obtain ⟨l, hl⟩ := (Finset.mem_filter.mp hk).2
            have hk' : q * l ∈ B := by rwa [← hl]
            exact ⟨l, (hmem l).mp hk', hl.symm⟩
          · intros
            rfl
        have hsplit : (∑ k ∈ A, u k) = (∑ k ∈ D, u k) + ∑ k ∈ B, u k := by
          simp only [D, B, Finset.sum_filter, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro k hk
          by_cases h : q ∣ k <;> simp [h]
        have hB : Int.ModEq M (∑ k ∈ B, u k) (u q * (C * (b : ℤ) ^ 2 * P)) := by
          have hs : Int.ModEq M (∑ k ∈ B, u k) (u q * ∑ l ∈ F T b, u l) := by
            rw [← hreindex, Finset.mul_sum]
            apply L7_aux1
            intro l hl
            exact huMul q l hq5 (Finset.mem_filter.mp hl).2.1
          exact hs.trans ((Int.ModEq.refl (u q)).mul (ih b hb hb5 hpb))
        have hinv : Int.ModEq M ((q : ℤ) ^ 2 * u q ^ 2) 1 := by
          simpa only [mul_pow, one_pow] using (hu q hq5).pow 2
        have hscale :
            Int.ModEq M (C * ((q * b : ℕ) : ℤ) ^ 2 * P * u q ^ 3)
              (u q * (C * (b : ℤ) ^ 2 * P)) := by
          calc
            _ = (C * (b : ℤ) ^ 2 * P * u q) * ((q : ℤ) ^ 2 * u q ^ 2) := by
              push_cast
              ring
            _ ≡ (C * (b : ℤ) ^ 2 * P * u q) * 1 [ZMOD M] :=
              (Int.ModEq.refl _).mul hinv
            _ = _ := by ring
        rw [hD, Finset.prod_insert hqT]
        change Int.ModEq M (∑ k ∈ D, u k)
          (C * ((q * b : ℕ) : ℤ) ^ 2 * ((1 - u q ^ 3) * P))
        calc
          (∑ k ∈ D, u k) = (∑ k ∈ A, u k) - ∑ k ∈ B, u k := by
            linarith only [hsplit]
          _ ≡ C * ((q * b : ℕ) : ℤ) ^ 2 * P - u q * (C * (b : ℤ) ^ 2 * P) [ZMOD M] :=
            (ih (q * b) he he5 hpt).sub hB
          _ ≡ C * ((q * b : ℕ) : ℤ) ^ 2 * P -
                C * ((q * b : ℕ) : ℤ) ^ 2 * P * u q ^ 3 [ZMOD M] :=
            (Int.ModEq.refl _).sub hscale.symm
          _ = _ := by ring
  have hpf (p : ℕ) : p ∈ d.primeFactors ↔ Nat.Prime p ∧ p ∣ d := by
    simp [Nat.mem_primeFactors, ne_of_gt hd, and_comm, and_left_comm, and_assoc]
  have hcop (k : ℕ) : Nat.Coprime k (5 ^ a * d) ↔
      (¬ 5 ∣ k ∧ ∀ p ∈ d.primeFactors, ¬ p ∣ k) := by
    constructor
    · intro h
      have hn (p : ℕ) (hp : Nat.Prime p) (hp' : p ∣ 5 ^ a * d) : ¬ p ∣ k := by
        intro hpk
        have hh := Nat.dvd_gcd hpk hp'
        rw [show Nat.gcd k (5 ^ a * d) = 1 from h] at hh
        exact hp.ne_one (Nat.dvd_one.mp hh)
      exact ⟨hn 5 hp5 (dvd_mul_of_dvd_left (dvd_pow_self 5 (by omega)) d),
        fun p hp => hn p ((hpf p).mp hp).1
          (dvd_mul_of_dvd_right ((hpf p).mp hp).2 _)⟩
    · rintro ⟨hk5, hkT⟩
      have hkd : Nat.Coprime k d := by
        change Nat.gcd k d = 1
        by_contra hg
        obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
        exact hkT p ((hpf p).mpr ⟨hp, dvd_trans hpg (Nat.gcd_dvd_right k d)⟩)
          (dvd_trans hpg (Nat.gcd_dvd_left k d))
      exact (((hp5.coprime_iff_not_dvd.mpr hk5).symm).pow_right a).mul_right hkd
  have hF : (Finset.Icc 1 (5 ^ a * d)).filter (fun k => Nat.Coprime k (5 ^ a * d)) =
      F d.primeFactors d := by
    ext k
    simp only [F, Finset.mem_filter, hcop]
  rw [hF] at hdiv
  let P : ℤ := ∏ p ∈ d.primeFactors, (1 - u p ^ 3)
  have hs := sieve d.primeFactors d hd hd5 (fun p hp => (hpf p).mp hp)
  have hzdiv : M ∣ C * (d : ℤ) ^ 2 * P :=
    Int.modEq_zero_iff_dvd.mp (hs.symm.trans (Int.modEq_zero_iff_dvd.mpr hdiv))
  obtain ⟨z, hz⟩ := hzdiv
  have hcancel : (-2 : ℤ) * (d : ℤ) ^ 2 * P = 5 * z := by
    apply mul_left_cancel₀ (show (5 : ℤ) ^ (2 * a) ≠ 0 by positivity)
    dsimp only [M, C] at hz
    rw [pow_succ (5 : ℤ) (2 * a)] at hz
    linear_combination hz
  let f : ℤ →+* ZMod 5 := Int.castRingHom _
  have hf5 : f 5 = 0 := hcast5
  have hfm2 : f (-2) ≠ 0 := hcastNegTwo
  have hzero (n : ℕ) (hn : (n : ZMod 5) = 0) : 5 ∣ n := by
    have hr := congrArg (fun x : ℕ => (x : ZMod 5)) (Nat.mod_add_div n 5)
    push_cast at hr
    have hrem : ((n % 5 : ℕ) : ZMod 5) = 0 := by
      simpa [hz5, hn] using hr
    have hlt : n % 5 < 5 := Nat.mod_lt n (by decide)
    have h0 : n % 5 = 0 := hcastFin ⟨n % 5, hlt⟩ hrem
    omega
  have hfd : f (d : ℤ) ≠ 0 := by
    intro h
    exact hd5 (hzero d (by simpa [f] using h))
  have hcast := congrArg f hcancel
  simp only [P, map_mul, map_pow, map_prod, hf5, zero_mul] at hcast
  letI : Fact (Nat.Prime 5) := ⟨hp5⟩
  have hprod : ∏ p ∈ d.primeFactors, f (1 - u p ^ 3) = 0 :=
    (mul_eq_zero.mp hcast).resolve_left (mul_ne_zero hfm2 (pow_ne_zero _ hfd))
  have hpick (T : Finset ℕ) :
      (∏ p ∈ T, f (1 - u p ^ 3)) = 0 → ∃ q ∈ T, f (1 - u q ^ 3) = 0 := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T hp ih =>
        rw [Finset.prod_insert hp]
        intro h
        rcases mul_eq_zero.mp h with h | h
        · exact ⟨p, by simp, h⟩
        · obtain ⟨q, hq, hq0⟩ := ih h
          exact ⟨q, Finset.mem_insert_of_mem hq, hq0⟩
  obtain ⟨q, hqT, hq0⟩ := hpick _ hprod
  obtain ⟨hq, hqd⟩ := (hpf q).mp hqT
  have huq3 : f (u q) ^ 3 = 1 := by
    rw [map_sub, map_one, map_pow] at hq0
    exact (sub_eq_zero.mp hq0).symm
  have hq5 : ¬ 5 ∣ q := fun h => hd5 (dvd_trans h hqd)
  have h5M : (5 : ℤ) ∣ M := dvd_pow_self 5 (by omega)
  have hh : M ∣ 1 - (q : ℤ) * u q := by
    first
    | exact Int.modEq_iff_dvd.mp (hu q hq5)
    | simpa only [neg_sub] using dvd_neg.mpr (Int.modEq_iff_dvd.mp (hu q hq5))
  obtain ⟨w, hw⟩ := dvd_trans h5M hh
  have hw' := congrArg f hw
  simp only [map_sub, map_one, map_mul, hf5, zero_mul] at hw'
  have hinvq : f (q : ℤ) * f (u q) = 1 := (sub_eq_zero.mp hw').symm
  have hq3 : f (q : ℤ) ^ 3 = 1 := by
    have hpw : (f (q : ℤ) * f (u q)) ^ 3 = (1 : ZMod 5) ^ 3 :=
      congrArg (fun x : ZMod 5 => x ^ 3) hinvq
    simpa only [mul_pow, one_pow, huq3, mul_one] using hpw
  have hsmall (x : ZMod 5) : x ^ 3 = 1 → x = 1 :=
    hcubeFin (show Fin 5 from x)
  have hq1 : (q : ZMod 5) = 1 := by
    simpa [f] using hsmall _ hq3
  have hqsub : 5 ∣ q - 1 := by
    apply hzero
    rw [Nat.cast_sub (show 1 ≤ q from hq.pos), Nat.cast_one, hq1, sub_self]
  exact dvd_trans hqsub (L7_aux2 hq hd hqd)

theorem L8 : ∀ (m p a d : ℕ) (u : ℕ → ℤ), 3 ≤ m → Nat.Prime p → 1 ≤ a → 0 < d → ¬ p ∣ d → m = p ^ a * d →
  (∀ k : ℕ, ¬ p ∣ k → Int.ModEq ((p : ℤ) ^ (4 * a)) ((k : ℤ) * u k) 1) →
  (m : ℤ) ^ 4 ∣ (OMA.S_oeis_a290815.H 1 m).num →
  (p : ℤ) ^ (a + if p = 2 then 1 else 0) ∣
    (∑ k ∈ (Finset.Icc 1 m).filter (fun k => Nat.Coprime k m), u k ^ 4) := by
  intro m p a d u hm hp ha hd hpd hmd hu hnum
  let t : ℕ := if p = 2 then 1 else 0
  let T : Finset ℕ := (Finset.Icc 1 m).filter (fun k => Nat.Coprime k m)
  let S (s : ℕ) : ℤ := ∑ k ∈ T, u k ^ s
  let B (s : ℕ) : ℤ :=
    ∑ k ∈ (Finset.Icc 1 (p ^ a)).filter (fun k => ¬ p ∣ k), u k ^ s
  change (p : ℤ) ^ (a + t) ∣ S 4
  have hp₂ : 2 ≤ p := hp.two_le
  have hp_pos : 0 < p := by omega
  have hpz : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp_pos)
  have ht : t = 0 ∨ (t = 1 ∧ p = 2) := by
    by_cases he : p = 2 <;> simp [t, he]
  have hta : t ≤ a := by
    rcases ht with h | ⟨h, _⟩ <;> omega
  have hpm : p ∣ m := by
    rw [hmd]
    exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) d
  have hkpos (k : ℕ) (hk : k ∈ T) : 0 < k := by
    have hk' : k ∈ Finset.Icc 1 m := (Finset.mem_filter.mp hk).1
    exact (Finset.mem_Icc.mp hk').1
  have hkp (k : ℕ) (hk : k ∈ T) : ¬ p ∣ k := by
    intro hpk
    have hc : Nat.Coprime k m := (Finset.mem_filter.mp hk).2
    change Nat.gcd k m = 1 at hc
    have hg := Nat.dvd_gcd hpk hpm
    rw [hc] at hg
    have hh := Nat.le_of_dvd (by decide : 0 < (1 : ℕ)) hg
    omega
  have hinv (r : ℕ) (hr : r ≤ 4 * a) (k : ℕ) (hk : ¬ p ∣ k) :
      Int.ModEq ((p : ℤ) ^ r) ((k : ℤ) * u k) 1 :=
    Int.modEq_iff_dvd.mpr
      (dvd_trans (pow_dvd_pow (p : ℤ) hr) (Int.modEq_iff_dvd.mp (hu k hk)))
  have hpowm {r e : ℕ} (hr : r ≤ a * e) : (p : ℤ) ^ r ∣ (m : ℤ) ^ e := by
    rw [hmd, Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hr) _
  have hsum (r s : ℕ) (hr : r ≤ 4 * a)
      (hn : (p : ℤ) ^ r ∣ (OMA.S_oeis_a290815.H s m).num) :
      (p : ℤ) ^ r ∣ S s := by
    have hi : ∀ k ∈ T, Int.ModEq ((p ^ r : ℕ) : ℤ)
        (((k ^ s : ℕ) : ℤ) * u k ^ s) 1 := by
      intro k hk
      have hpow (j : ℕ) :
          Int.ModEq ((p : ℤ) ^ r) (((k : ℤ) * u k) ^ j) 1 := by
        induction j with
        | zero => rw [pow_zero]
        | succ j ih =>
          simpa only [pow_succ, mul_one] using ih.mul (hinv r hr k (hkp k hk))
      simpa only [Nat.cast_pow, ← mul_pow] using hpow s
    have hL := (L1 T (fun k => k ^ s) (fun k => u k ^ s) (p ^ r)
      (pow_pos hp_pos r) (fun k hk => pow_pos (hkpos k hk) s) hi).2
    simp only [Nat.cast_pow] at hL
    exact hL.mp (by simpa only [OMA.S_oeis_a290815.H, T] using hn)
  have hbase (s : ℕ) (hs : s = 2 ∨ s = 4) :
      Int.ModEq ((p : ℤ) ^ a) (B s)
        (if (p - 1) ∣ s then (p : ℤ) ^ (a - 1) * ((p : ℤ) - 1) else 0) := by
    exact L3 p a s u hp ha hs (hinv a (by omega))
  have htransfer (s : ℕ) (hs : s = 2 ∨ s = 4) :
      ((p : ℤ) ^ (a + t) ∣ S s) ↔
        ((p : ℤ) ^ (a + t) ∣ (d.totient : ℤ) * B s) := by
    have hc : Int.ModEq ((p : ℤ) ^ (a + t)) (S s) ((d.totient : ℤ) * B s) := by
      simpa only [S, T, B, hmd] using
        (L4 p a d t s u hp ha hd hpd ht hs (hinv (a + t) (by omega)))
    constructor
    · intro h
      exact Int.modEq_zero_iff_dvd.mp
        (hc.symm.trans (Int.modEq_zero_iff_dvd.mpr h))
    · intro h
      exact Int.modEq_zero_iff_dvd.mp
        (hc.trans (Int.modEq_zero_iff_dvd.mpr h))
  have hfactor (s : ℕ) (hs : s = 2 ∨ s = 4) (hsd : (p - 1) ∣ s) :
      ∃ c : ℤ, B s = (p : ℤ) ^ (a - 1) * ((p : ℤ) - 1 + (p : ℤ) * c) := by
    have hc := hbase s hs
    rw [if_pos hsd] at hc
    obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hc.symm
    have he : (p : ℤ) ^ a = (p : ℤ) ^ (a - 1) * (p : ℤ) := by
      rw [← pow_succ, show (a - 1) + 1 = a by omega]
    rw [he] at hc
    refine ⟨c, ?_⟩
    linear_combination hc
  have hsplit : (p : ℤ) ^ (a + t) =
      (p : ℤ) ^ (a - 1) * (p : ℤ) ^ (t + 1) := by
    rw [← pow_add, show a + t = (a - 1) + (t + 1) by omega]
  have hfinish (h4 : (p - 1) ∣ 4) (hφ : (p : ℤ) ^ (t + 1) ∣ (d.totient : ℤ)) :
      (p : ℤ) ^ (a + t) ∣ S 4 := by
    obtain ⟨c, hc⟩ := hfactor 4 (Or.inr rfl) h4
    apply (htransfer 4 (Or.inr rfl)).mpr
    rw [hc, hsplit, mul_left_comm (d.totient : ℤ) ((p : ℤ) ^ (a - 1))]
    exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_left hφ _)
  by_cases hsmall : p = 2 ∨ p = 3
  · have h2 : (p - 1) ∣ 2 := by
      rcases hsmall with h | h <;> rw [h] <;> decide
    have hm3 : (m : ℤ) ^ 3 ∣ (OMA.S_oeis_a290815.H 1 m).num :=
      dvd_trans (pow_dvd_pow (m : ℤ) (by decide : (3 : ℕ) ≤ 4)) hnum
    have hH2 : (m : ℤ) ^ 2 ∣ (OMA.S_oeis_a290815.H 2 m).num :=
      OMA.R_oeis_a290815_R1.solve_le_three hm (by decide : 1 ≤ (3 : ℕ))
        (by decide) hm3
    have hsq : (p : ℤ) ^ (a + t) ∣ S 2 :=
      hsum (a + t) 2 (by omega)
        (dvd_trans (hpowm (e := 2) (by omega)) hH2)
    obtain ⟨c, hc⟩ := hfactor 2 (Or.inl rfl) h2
    let C : ℤ := (p : ℤ) - 1 + (p : ℤ) * c
    change B 2 = (p : ℤ) ^ (a - 1) * C at hc
    have hcop : IsCoprime ((p : ℤ) ^ (t + 1)) C := by
      rcases ht with ht0 | ⟨ht1, _⟩
      · rw [ht0, zero_add, pow_one]
        refine ⟨c + 1, -1, ?_⟩
        dsimp [C]
        ring
      · rw [ht1]
        refine ⟨(c + 1) ^ 2, C - 2 * (p : ℤ) * (c + 1), ?_⟩
        dsimp [C]
        ring
    have hprod := (htransfer 2 (Or.inl rfl)).mp hsq
    rw [hc, hsplit] at hprod
    have hcancel : (p : ℤ) ^ (t + 1) ∣ (d.totient : ℤ) * C := by
      obtain ⟨z, hz⟩ := hprod
      refine ⟨z, ?_⟩
      apply mul_left_cancel₀ (pow_ne_zero (a - 1) hpz)
      linear_combination hz
    exact hfinish (dvd_trans h2 (by decide : (2 : ℕ) ∣ 4))
      (hcop.dvd_of_dvd_mul_right hcancel)
  · by_cases hp5 : p = 5
    · subst p
      have ht0 : t = 0 := by norm_num [t]
      have hsum5 := hsum (2 * a + 1) 1 (by omega)
        (dvd_trans (hpowm (e := 4) (by omega)) hnum)
      have hcast : ((5 : ℕ) : ℤ) = (5 : ℤ) := by decide
      have hφ : 5 ∣ d.totient :=
        L7 a d u ha hd hpd (hinv (2 * a + 1) (by omega))
          (by simpa only [S, T, pow_one, hmd, hcast] using hsum5)
      apply hfinish (by decide)
      rw [ht0, zero_add, pow_one]
      exact_mod_cast hφ
    · have hn2 : p ≠ 2 := fun h => hsmall (Or.inl h)
      have hn3 : p ≠ 3 := fun h => hsmall (Or.inr h)
      have hn4 : p ≠ 4 := by
        intro h
        rw [h] at hp
        exact (by decide : ¬ Nat.Prime 4) hp
      have hpgt : 5 < p := by omega
      have ht0 : t = 0 := if_neg hn2
      have hnd : ¬ (p - 1) ∣ 4 := by
        intro h
        have hh := Nat.le_of_dvd (by decide : 0 < (4 : ℕ)) h
        omega
      have hzero : (p : ℤ) ^ a ∣ B 4 := by
        apply Int.modEq_zero_iff_dvd.mp
        simpa only [if_neg hnd] using hbase 4 (Or.inr rfl)
      apply (htransfer 4 (Or.inr rfl)).mpr
      rw [ht0, Nat.add_zero]
      exact dvd_mul_of_dvd_right hzero _

theorem L9_aux1 (n : ℕ) (f : ℕ → ℕ) :
    ∃ u : ℕ → ℤ, ∀ k, Nat.Coprime (f k) n →
      Int.ModEq (n : ℤ) ((f k : ℤ) * u k) 1 := by
  classical
  have h (k : ℕ) (hk : Nat.Coprime (f k) n) :
      ∃ x : ℤ, Int.ModEq (n : ℤ) ((f k : ℤ) * x) 1 := by
    have hc : IsCoprime (f k : ℤ) (n : ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
      exact hk
    obtain ⟨x, y, hxy⟩ := hc
    refine ⟨x, Int.modEq_iff_dvd.mpr ?_⟩
    first
    | exact ⟨y, by nlinarith only [hxy]⟩
    | exact ⟨-y, by nlinarith only [hxy]⟩
  refine ⟨fun k => if hk : Nat.Coprime (f k) n then Classical.choose (h k hk) else 0, ?_⟩
  intro k hk
  simpa only [dif_pos hk] using Classical.choose_spec (h k hk)

theorem L9_aux2 (m : ℕ) (hm : 3 ≤ m) :
    let T := (Finset.Icc 1 m).filter (fun k => Nat.Coprime k m)
    let U := T.filter (fun k => 2 * k < m)
    (∀ k ∈ T, 1 ≤ k ∧ k < m ∧ Nat.Coprime k m ∧ Nat.Coprime (m - k) m) ∧
      (∀ f : ℕ → ℤ, (∑ k ∈ T, f k) = ∑ k ∈ U, (f k + f (m - k))) := by
  let T := (Finset.Icc 1 m).filter (fun k => Nat.Coprime k m)
  let U := T.filter (fun k => 2 * k < m)
  let V := T.filter (fun k => m < 2 * k)
  change
    (∀ k ∈ T, 1 ≤ k ∧ k < m ∧ Nat.Coprime k m ∧ Nat.Coprime (m - k) m) ∧
      (∀ f : ℕ → ℤ, (∑ k ∈ T, f k) = ∑ k ∈ U, (f k + f (m - k)))
  have hg (k : ℕ) (hk : k ∈ T) :
      1 ≤ k ∧ k < m ∧ Nat.Coprime k m ∧ Nat.Coprime (m - k) m := by
    have ⟨hi, hc⟩ := Finset.mem_filter.mp hk
    have ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hi
    have hlt : k < m := by
      by_contra! hn
      have he : k = m := le_antisymm hkm hn
      have h1 : m = 1 := by simpa [he, Nat.Coprime] using hc
      omega
    refine ⟨hk1, hlt, hc, ?_⟩
    first
    | exact OMA.R_oeis_a290815_R1.coprime_sub_of_coprime hkm hc
    | exact?
  refine ⟨hg, ?_⟩
  intro f
  have hr (k : ℕ) (hk : k ∈ T) : m - k ∈ T := by
    obtain ⟨hk1, hkm, _, hc⟩ := hg k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hc⟩
  have hne (k : ℕ) (hk : k ∈ T) : 2 * k ≠ m := by
    intro he
    have hc := (hg k hk).2.2.1
    have hd : k ∣ m := ⟨2, by omega⟩
    have hdg : k ∣ k.gcd m := Nat.dvd_gcd (dvd_refl k) hd
    change k.gcd m = 1 at hc
    rw [hc] at hdg
    have h1 := Nat.dvd_one.mp hdg
    omega
  have huv : U ∪ V = T := by
    ext k
    simp only [U, V, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    · intro hk
      have hn := hne k hk
      by_cases hl : 2 * k < m
      · exact Or.inl ⟨hk, hl⟩
      · exact Or.inr ⟨hk, by omega⟩
  have hdj : Disjoint U V := by
    refine Finset.disjoint_left.mpr ?_
    intro k hk hl
    have h₁ : 2 * k < m := (Finset.mem_filter.mp hk).2
    have h₂ : m < 2 * k := (Finset.mem_filter.mp hl).2
    omega
  have hv : (∑ k ∈ U, f (m - k)) = ∑ k ∈ V, f k := by
    refine Finset.sum_bij (fun k _ => m - k) ?_ ?_ ?_ ?_
    · intro k hk
      have hkT : k ∈ T := (Finset.mem_filter.mp hk).1
      have hkl : 2 * k < m := (Finset.mem_filter.mp hk).2
      exact Finset.mem_filter.mpr ⟨hr k hkT, by omega⟩
    · intro k hk l hl he
      have hk' := (hg k (Finset.mem_filter.mp hk).1).2.1
      have hl' := (hg l (Finset.mem_filter.mp hl).1).2.1
      change m - k = m - l at he
      omega
    · intro k hk
      have hkT : k ∈ T := (Finset.mem_filter.mp hk).1
      have hkl : m < 2 * k := (Finset.mem_filter.mp hk).2
      have hkm := (hg k hkT).2.1
      refine ⟨m - k, Finset.mem_filter.mpr ⟨hr k hkT, by omega⟩, ?_⟩
      change m - (m - k) = k
      omega
    · intro k hk
      rfl
  rw [← huv, Finset.sum_union hdj, Finset.sum_add_distrib, hv]

theorem L9 : ∀ (m : ℕ), 3 ≤ m → (m : ℤ) ^ 4 ∣ (OMA.S_oeis_a290815.H 1 m).num →
  let q : ℚ := ∑ k ∈ ((Finset.Icc 1 m).filter (fun k => Nat.Coprime k m)).filter (fun k => 2 * k < m),
    1 / ((k : ℚ) ^ 2 * ((m - k : ℕ) : ℚ) ^ 2)
  Nat.Coprime q.den m ∧ (m : ℤ) ∣ q.num := by
  classical
  intro m hm hdvd
  let T := (Finset.Icc 1 m).filter (fun k => Nat.Coprime k m)
  let U := T.filter (fun k => 2 * k < m)
  let D (k : ℕ) : ℕ := k ^ 2 * (m - k) ^ 2
  let q : ℚ := ∑ k ∈ U, 1 / ((k : ℚ) ^ 2 * ((m - k : ℕ) : ℚ) ^ 2)
  change Nat.Coprime q.den m ∧ (m : ℤ) ∣ q.num
  have hq : (∑ k ∈ U, (1 : ℚ) / (D k : ℚ)) = q := by
    simp only [D, q, Nat.cast_mul, Nat.cast_pow]
  obtain ⟨hg, hsplit⟩ := L9_aux2 m hm
  have hpos (k : ℕ) (hk : k ∈ U) : 0 < D k := by
    obtain ⟨hk1, hkm, _, _⟩ := hg k (Finset.mem_filter.mp hk).1
    exact Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
  have hcop (k : ℕ) (hk : k ∈ U) : Nat.Coprime (D k) m := by
    obtain ⟨_, _, h₁, h₂⟩ := hg k (Finset.mem_filter.mp hk).1
    exact ((h₁.symm.pow_right 2).mul_right (h₂.symm.pow_right 2)).symm
  obtain ⟨v, hv⟩ := L9_aux1 m D
  refine ⟨?_, ?_⟩
  · rw [← hq]
    exact (L1 U D v m (by omega) hpos (fun k hk => hv k (hcop k hk))).1
  by_cases hz : q.num = 0
  · simp [hz]
  have hz' : q.num.natAbs ≠ 0 := by
    intro h
    exact hz (Int.natAbs_eq_zero.mp h)
  have hm0 : m ≠ 0 := by omega
  have hle : m.factorization ≤ q.num.natAbs.factorization := by
    intro p
    change m.factorization p ≤ q.num.natAbs.factorization p
    let a := m.factorization p
    change a ≤ q.num.natAbs.factorization p
    by_cases ha0 : a = 0
    · simp [ha0]
    have ha : 1 ≤ a := by omega
    have hp : Nat.Prime p := by
      by_contra hn
      apply ha0
      change m.factorization p = 0
      first
      | exact Nat.factorization_eq_zero_of_not_prime m hn
      | exact Nat.factorization_eq_zero_of_not_prime hn
      | exact?
    have hfac (n b : ℕ) (hn : n ≠ 0) : p ^ b ∣ n ↔ b ≤ n.factorization p := by
      first
      | exact hp.pow_dvd_iff_le_factorization hn
      | exact?
    have hpa : p ^ a ∣ m := (hfac m a hm0).2 le_rfl
    have hpm : p ∣ m := dvd_trans (dvd_pow_self p (by omega)) hpa
    obtain ⟨d, hmd⟩ : ∃ d : ℕ, m = p ^ a * d := hpa
    have hd : 0 < d := by
      apply Nat.pos_of_ne_zero
      intro he
      exact hm0 (by simpa [he] using hmd)
    have hnd : ¬ p ∣ d := by
      rintro ⟨c, hc⟩
      have hbig : p ^ (a + 1) ∣ m := by
        exact ⟨c, by rw [hmd, hc, pow_succ, mul_assoc]⟩
      have hbad := (hfac m (a + 1) hm0).1 hbig
      change a + 1 ≤ a at hbad
      omega
    obtain ⟨u, hu₀⟩ := L9_aux1 (p ^ (4 * a)) (fun k => k)
    have hu (k : ℕ) (hk : ¬ p ∣ k) :
        Int.ModEq ((p : ℤ) ^ (4 * a)) ((k : ℤ) * u k) 1 := by
      have hc : Nat.Coprime k (p ^ (4 * a)) :=
        (hp.coprime_iff_not_dvd.mpr hk).symm.pow_right _
      simpa only [Nat.cast_pow] using hu₀ k hc
    have hunit (k : ℕ) (hk : Nat.Coprime k m) : ¬ p ∣ k := by
      intro hpk
      have h := Nat.dvd_gcd hpk hpm
      change k.gcd m = 1 at hk
      rw [hk] at h
      exact hp.ne_one (Nat.dvd_one.mp h)
    let P : ℤ := (p : ℤ) ^ a
    let R : ℤ := (p : ℤ) ^ (a + if p = 2 then 1 else 0)
    let w (k : ℕ) : ℤ := u k ^ 2 * u (m - k) ^ 2
    have hPm : P ∣ (m : ℤ) := by
      refine ⟨(d : ℤ), ?_⟩
      change (m : ℤ) = (p : ℤ) ^ a * (d : ℤ)
      exact_mod_cast hmd
    have hsmall (k : ℕ) (hk : Nat.Coprime k m) :
        Int.ModEq P ((k : ℤ) * u k) 1 := by
      exact Int.modEq_iff_dvd.mpr
        (dvd_trans (pow_dvd_pow (p : ℤ) (by omega : a ≤ 4 * a))
          (Int.modEq_iff_dvd.mp (hu k (hunit k hk))))
    have hinv (k : ℕ) (hk : k ∈ U) :
        Int.ModEq ((p ^ a : ℕ) : ℤ) ((D k : ℤ) * w k) 1 := by
      obtain ⟨_, _, h₁, h₂⟩ := hg k (Finset.mem_filter.mp hk).1
      have hx := hsmall k h₁
      have hy := hsmall (m - k) h₂
      have he : (D k : ℤ) * w k =
          (((k : ℤ) * u k) * ((k : ℤ) * u k)) *
          ((((m - k : ℕ) : ℤ) * u (m - k)) * (((m - k : ℕ) : ℤ) * u (m - k))) := by
        simp only [D, w, Nat.cast_mul, Nat.cast_pow]
        ring
      rw [Nat.cast_pow, he]
      simpa only [mul_one] using (hx.mul hx).mul (hy.mul hy)
    have hplus (k : ℕ) (hk : k ∈ U) : P ∣ u k + u (m - k) := by
      obtain ⟨_, hkm, h₁, h₂⟩ := hg k (Finset.mem_filter.mp hk).1
      have hx := (Int.ModEq.refl (u (m - k))).mul (hsmall k h₁)
      have hy := (Int.ModEq.refl (u k)).mul (hsmall (m - k) h₂)
      have hs := hy.add hx
      have hkadd : (k : ℤ) + ((m - k : ℕ) : ℤ) = (m : ℤ) := by
        exact_mod_cast (Nat.add_sub_of_le (le_of_lt hkm))
      have he :
          u k * (((m - k : ℕ) : ℤ) * u (m - k)) +
            u (m - k) * ((k : ℤ) * u k) =
          (m : ℤ) * (u k * u (m - k)) := by
        rw [← hkadd]
        ring
      rw [he, mul_one, mul_one] at hs
      have hzero : Int.ModEq P ((m : ℤ) * (u k * u (m - k))) 0 :=
        Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hPm _)
      exact Int.modEq_zero_iff_dvd.mp (hs.symm.trans hzero)
    have hprec : R ∣ (p : ℤ) ^ (a * 2) := by
      change (p : ℤ) ^ (a + if p = 2 then 1 else 0) ∣ _
      apply pow_dvd_pow
      split <;> omega
    have hdiff : R ∣
        (∑ k ∈ U, (u k ^ 4 + u (m - k) ^ 4)) - 2 * (∑ k ∈ U, w k) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum ?_
      intro k hk
      obtain ⟨c, hc⟩ := hplus k hk
      change u k + u (m - k) = (p : ℤ) ^ a * c at hc
      have he : u k ^ 4 + u (m - k) ^ 4 - 2 * w k =
          (u k + u (m - k)) ^ 2 * (u k - u (m - k)) ^ 2 := by
        dsimp only [w]
        ring
      rw [he, hc, mul_pow, ← pow_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hprec _) _
    have hpair : R ∣ ∑ k ∈ U, (u k ^ 4 + u (m - k) ^ 4) := by
      rw [← hsplit (fun k => u k ^ 4)]
      exact L8 m p a d u hm hp ha hd hnd hmd hu hdvd
    let S : ℤ := ∑ k ∈ U, w k
    have htwice : R ∣ 2 * S := by
      have he : 2 * S = (∑ k ∈ U, (u k ^ 4 + u (m - k) ^ 4)) -
          ((∑ k ∈ U, (u k ^ 4 + u (m - k) ^ 4)) - 2 * S) := by ring
      rw [he]
      exact dvd_sub hpair hdiff
    have hhalf : P ∣ S := by
      by_cases hp2 : p = 2
      · have hh : (p : ℤ) ^ (a + 1) ∣ (p : ℤ) * S := by
          simpa [R, hp2] using htwice
        rw [pow_succ'] at hh
        obtain ⟨c, hc⟩ := hh
        have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
        refine ⟨c, mul_left_cancel₀ hp0 ?_⟩
        simpa only [P, mul_assoc] using hc
      · have hpodd : ¬ 2 ∣ p := by
          intro h
          have hh : (2 : ℕ) = 1 ∨ 2 = p := (Nat.dvd_prime hp).mp h
          omega
        have hc : Nat.Coprime (p ^ a) 2 :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr hpodd).symm.pow_left a
        have hcZ : IsCoprime ((p ^ a : ℕ) : ℤ) ((2 : ℕ) : ℤ) := by
          rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
          exact hc
        have htwo : ((2 : ℕ) : ℤ) = (2 : ℤ) := by decide
        have hcP : IsCoprime P (2 : ℤ) := by
          simpa only [P, Nat.cast_pow, htwo] using hcZ
        apply hcP.dvd_of_dvd_mul_right
        simpa only [R, P, hp2, if_false, Nat.add_zero, mul_comm (2 : ℤ) S] using htwice
    have hnum : ((p ^ a : ℕ) : ℤ) ∣ q.num := by
      rw [← hq]
      apply (L1 U D w (p ^ a) (pow_pos hp.pos _) hpos hinv).2.mpr
      simpa only [Nat.cast_pow] using hhalf
    apply (hfac q.num.natAbs a hz').1
    obtain ⟨c, hc⟩ := hnum
    exact ⟨c.natAbs, by
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hc⟩
  have hcrit : m.factorization ≤ q.num.natAbs.factorization ↔ m ∣ q.num.natAbs := by
    first
    | exact Nat.factorization_le_iff_dvd hm0 hz'
    | exact (Nat.dvd_iff_factorization_le hm0 hz').symm
    | exact?
  have hnat : (m : ℤ).natAbs ∣ q.num.natAbs := by
    simpa only [Int.natAbs_natCast] using hcrit.mp hle
  first
  | exact Int.natAbs_dvd_natAbs.mp hnat
  | exact?

theorem L10 : ∀ (m : ℕ), 3 ≤ m → (m : ℤ) ^ 4 ∣ (OMA.S_oeis_a290815.H 1 m).num → (m : ℤ) ^ 3 ∣ (OMA.S_oeis_a290815.H 2 m).num := by
  intro m hm hdvd
  let H := OMA.S_oeis_a290815.H
  let q : ℚ :=
    ∑ k ∈ ((Finset.Icc 1 m).filter (fun k => Nat.Coprime k m)).filter
      (fun k => 2 * k < m),
      1 / ((k : ℚ) ^ 2 * ((m - k : ℕ) : ℚ) ^ 2)
  let d1 : ℕ := (H 1 m).den
  let d2 : ℕ := (H 2 m).den
  let dq : ℕ := q.den
  have h9 : Nat.Coprime dq m ∧ (m : ℤ) ∣ q.num := L9 m hm hdvd
  have hd10 : (d1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (H 1 m).den_nz
  have hd20 : (d2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (H 2 m).den_nz
  have hdq0 : (dq : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hH1 : H 1 m = ((H 1 m).num : ℚ) / (d1 : ℚ) :=
    (Rat.num_div_den (H 1 m)).symm
  have hH2 : H 2 m = ((H 2 m).num : ℚ) / (d2 : ℚ) :=
    (Rat.num_div_den (H 2 m)).symm
  have hq : q = (q.num : ℚ) / (dq : ℚ) := (Rat.num_div_den q).symm
  have hid : 2 * H 1 m + (m : ℚ) * H 2 m = (m : ℚ) ^ 3 * q := by
    first
    | exact OMA.R_oeis_a290815_R1.pairing_identity hm
    | exact pairing_identity hm
  have hclear :
      2 * ((H 1 m).num : ℚ) * (d2 : ℚ) * (dq : ℚ) +
        (m : ℚ) * ((H 2 m).num : ℚ) * (d1 : ℚ) * (dq : ℚ) =
      (m : ℚ) ^ 3 * (q.num : ℚ) * (d1 : ℚ) * (d2 : ℚ) := by
    rw [hH1, hH2, hq] at hid
    field_simp [hd10, hd20, hdq0] at hid
    linear_combination hid
  have hz :
      2 * (H 1 m).num * (d2 : ℤ) * (dq : ℤ) +
        (m : ℤ) * (H 2 m).num * (d1 : ℤ) * (dq : ℤ) =
      (m : ℤ) ^ 3 * q.num * (d1 : ℤ) * (d2 : ℤ) := by
    exact_mod_cast hclear
  have hr : (m : ℤ) ^ 4 ∣ (m : ℤ) ^ 3 * q.num * (d1 : ℤ) * (d2 : ℤ) := by
    obtain ⟨c, hc⟩ := h9.2
    refine ⟨c * (d1 : ℤ) * (d2 : ℤ), ?_⟩
    rw [hc]
    ring
  have hl : (m : ℤ) ^ 4 ∣ 2 * (H 1 m).num * (d2 : ℤ) * (dq : ℤ) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd 2) _) _
  have ht : (m : ℤ) ^ 4 ∣ (m : ℤ) * (H 2 m).num * (d1 : ℤ) * (dq : ℤ) := by
    have hdiff :
        (m : ℤ) * (H 2 m).num * (d1 : ℤ) * (dq : ℤ) =
          (m : ℤ) ^ 3 * q.num * (d1 : ℤ) * (d2 : ℤ) -
            2 * (H 1 m).num * (d2 : ℤ) * (dq : ℤ) := by
      linear_combination hz
    rw [hdiff]
    exact dvd_sub hr hl
  have hcancel : (m : ℤ) ^ 3 ∣ (H 2 m).num * ((d1 * dq : ℕ) : ℤ) := by
    have hm0 : (m : ℤ) ≠ 0 := by omega
    obtain ⟨c, hc⟩ := ht
    refine ⟨c, ?_⟩
    apply mul_left_cancel₀ hm0
    push_cast
    linear_combination hc
  have h1 : Nat.Coprime d1 m := by
    first
    | exact OMA.R_oeis_a290815_R1.den_H1_coprime m
    | exact den_H1_coprime m
  have hcop_nat : Nat.Coprime (m ^ 3) (d1 * dq) :=
    (h1.symm.mul_right h9.1.symm).pow_left 3
  have hcop_int : IsCoprime ((m : ℤ) ^ 3) ((d1 * dq : ℕ) : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, ← Int.natCast_pow,
      Int.natAbs_natCast, Int.natAbs_natCast]
    exact hcop_nat
  exact hcop_int.dvd_of_dvd_mul_right hcancel

theorem OMA.solution : OMA.R_oeis_a290815_R1.H1 := by
  change ∀ m : ℕ, 3 ≤ m → (m : ℤ) ^ 4 ∣ (OMA.S_oeis_a290815.H 1 m).num → (m : ℤ) ^ 3 ∣ (OMA.S_oeis_a290815.H 2 m).num
  exact L10
